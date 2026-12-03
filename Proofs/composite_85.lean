import TargetSums.Statements

namespace KS85
abbrev Mask := Nat

def clear (left p : Nat) := left ^^^ (left &&& 2^p)

private theorem clear_at (left p i : Nat) :
    (clear left p).testBit i = (left.testBit i && decide (i ≠ p)) := by
  simp only [clear, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases same : i = p <;> simp_all <;> cases left.testBit i <;> simp_all <;> omega

def Supply (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (left mask : Nat) : Prop :=
  ∀ s, mask.testBit s = true → ∃ xs : List Nat,
    xs.Nodup ∧ xs.sum+s=n ∧ ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k ∧ left.testBit v=false

def Fits (n left a b c : Nat) : Prop :=
  (∀ x, left.testBit x=true → 0<x ∧ x<n) ∧
  ∃ (f : Nat → Fin 3) (i j k : Fin 3), (∀ z, z=i ∨ z=j ∨ z=k) ∧
    ¬TargetSums.Represented n f ∧ Supply n f i left a ∧ Supply n f j left b ∧ Supply n f k left c

private theorem sortedWitness {n : Nat} {f : Nat → Fin 3} {k : Fin 3} {xs : List Nat}
    (unique : xs.Nodup) (total : xs.sum=n) (ok : ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k) :
    TargetSums.Represented n f := by
  let cmp : Nat → Nat → Bool := fun u v => decide (u ≤ v)
  have perm := List.mergeSort_perm xs cmp
  have weak := List.pairwise_mergeSort (le:=cmp)
    (by intro a b c h t; exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true t)))
    (by intro a b; simp [cmp, Nat.le_total]) xs
  have nd := perm.symm.nodup unique
  refine ⟨k,_,List.Pairwise.imp₂ (fun a b ab neq => Nat.lt_of_le_of_ne (of_decide_eq_true ab) neq) weak nd,?_,?_⟩
  · exact fun v h => ok v (perm.mem_iff.mp h)
  · have sum_perm {l q : List Nat} (h : l.Perm q) : l.sum=q.sum := by
      induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ ih jh => exact ih.trans jh
    exact (sum_perm perm).trans total

private theorem idle {n f k left a} (h : Supply n f k left a) (p : Nat) :
    Supply n f k (clear left p) a := by
  intro s hs
  obtain ⟨xs,nd,sm,ok⟩ := h s hs
  refine ⟨xs,nd,sm,?_⟩
  intro v hv
  obtain ⟨pos,lt,col,un⟩ := ok v hv
  exact ⟨pos,lt,col,by simp [clear_at,un]⟩

private theorem update {n f k left a p} (h : Supply n f k left a)
    (hp : left.testBit p=true) (pos : 0<p) (lt : p<n) (color : f p=k) :
    Supply n f k (clear left p) (a ||| (a >>> p)) := by
  intro s hs
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hs
  rcases hs with old | add
  · exact idle h p s old
  · obtain ⟨xs,nd,sm,ok⟩ := h (p+s) add
    have unused : p ∉ xs := by intro hit; have := (ok p hit).2.2.2; simp_all
    refine ⟨p::xs,List.nodup_cons.mpr ⟨unused,nd⟩,by simp only [List.sum_cons]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨pos,lt,color,by simp [clear_at]⟩
    · obtain ⟨pos',lt',col,un⟩ := ok v hv
      exact ⟨pos',lt',col,by simp [clear_at,un]⟩

private theorem deny {n f k left a p} (h : Supply n f k left a)
    (hp : left.testBit p=true) (pos : 0<p) (lt : p<n) (color : f p=k)
    (blocked : a.testBit p=true) : TargetSums.Represented n f := by
  obtain ⟨xs,nd,sm,ok⟩ := h p blocked
  have unused : p ∉ xs := by intro hit; have := (ok p hit).2.2.2; simp_all
  apply sortedWitness (xs:=p::xs) (List.nodup_cons.mpr ⟨unused,nd⟩) (by simp only [List.sum_cons]; omega)
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨pos,lt,color⟩
  · obtain ⟨hp',hl,hc,_⟩:=ok v hv
    exact ⟨hp',hl,hc⟩

theorem conflict {n left a b c : Nat} (dead : left &&& a &&& b &&& c ≠ 0) : ¬Fits n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,ha,hb,hc⟩
  obtain ⟨p,hp⟩ := Nat.exists_testBit_of_ne_zero dead
  simp only [Nat.testBit_and,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hl,aa⟩,bb⟩,cc⟩ := hp
  obtain ⟨pos,lt⟩:=bounds p hl
  rcases all (f p) with first | second | third
  · exact no (deny ha hl pos lt first aa)
  · exact no (deny hb hl pos lt second bb)
  · exact no (deny hc hl pos lt third cc)

theorem branch {n left a b c p} (mem : left.testBit p=true)
    (h₁ : a.testBit p=false → ¬Fits n (clear left p) (a ||| (a >>> p)) b c)
    (h₂ : b.testBit p=false → ¬Fits n (clear left p) a (b ||| (b >>> p)) c)
    (h₃ : c.testBit p=false → ¬Fits n (clear left p) a b (c ||| (c >>> p))) :
    ¬Fits n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,ha,hb,hc⟩
  obtain ⟨pos,lt⟩:=bounds p mem
  have smaller : ∀ x, (clear left p).testBit x=true → 0<x ∧ x<n := by
    intro x hx; rw [clear_at,Bool.and_eq_true] at hx; exact bounds x hx.1
  rcases all (f p) with first | second | third
  · cases e : a.testBit p with
    | true => exact no (deny ha mem pos lt first e)
    | false => exact h₁ e ⟨smaller,f,i,j,k,all,no,update ha mem pos lt first,idle hb p,idle hc p⟩
  · cases e : b.testBit p with
    | true => exact no (deny hb mem pos lt second e)
    | false => exact h₂ e ⟨smaller,f,i,j,k,all,no,idle ha p,update hb mem pos lt second,idle hc p⟩
  · cases e : c.testBit p with
    | true => exact no (deny hc mem pos lt third e)
    | false => exact h₃ e ⟨smaller,f,i,j,k,all,no,idle ha p,idle hb p,update hc mem pos lt third⟩

def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
theorem initial {n} (closed : ¬Fits n (domain n) (2^n) (2^n) (2^n)) : ¬TargetSums.Avoidable n 3 := by
  rintro ⟨f,no⟩
  have supply (color : Fin 3) : Supply n f color (domain n) (2^n) := by
    intro x hx
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hx
    exact ⟨[],by simp,by simp_all,by simp⟩
  apply closed
  refine ⟨?_,f,0,1,2,by decide,no,supply 0,supply 1,supply 2⟩
  intro x h
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega
end KS85

namespace KS85

private theorem swapAB {n l a b c} : Fits n l a b c → Fits n l b a c := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,j,i,k,fun z => by rcases all z with h|h|h <;> simp_all,no,sb,sa,sc⟩
private theorem swapAC {n l a b c} : Fits n l a b c → Fits n l c b a := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,k,j,i,fun z => by rcases all z with h|h|h <;> simp_all,no,sc,sb,sa⟩
private theorem swapBC {n l a b c} : Fits n l a b c → Fits n l a c b := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,i,k,j,fun z => by rcases all z with h|h|h <;> simp_all,no,sa,sc,sb⟩

abbrev next (m p : Nat) := m ||| (m >>> p)
def pick (left a b c : Nat) : Nat :=
  let pair := left &&& ((a &&& b) ||| (b &&& c) ||| (a &&& c))
  let one := left &&& (a ||| b ||| c)
  let mask := if pair != 0 then pair else if one != 0 then one else left
  (mask ^^^ (mask-1)).log2

theorem split {n left a b c p} (mem : left.testBit p=true)
    (one : a.testBit p=false → ¬Fits n (clear left p) (next a p) b c)
    (two : b≠a → b.testBit p=false → ¬Fits n (clear left p) a (next b p) c)
    (three : c≠a → c≠b → c.testBit p=false → ¬Fits n (clear left p) a b (next c p)) :
    ¬Fits n left a b c := by
  have second : b.testBit p=false → ¬Fits n (clear left p) a (next b p) c := by
    by_cases eq : b=a
    · subst b; exact fun e h => one e (swapAB h)
    · exact two eq
  apply branch mem one second
  intro e h
  by_cases ea : c=a
  · subst c; exact one e (swapAC h)
  by_cases eb : c=b
  · subst c; exact second e (swapBC h)
  exact three ea eb e h

end KS85

namespace KS85

def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
def readPoint (mask tape : Nat) :=
  if mask=0 then (tape % 128, tape >>> 7) else ((mask ^^^ (mask-1)).log2, tape)

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0,_,_,_,_,_ => none
  | depth+1,left,a,b,c,tape =>
    if left &&& a &&& b &&& c != 0 then some tape else
    let slot := readPoint (forced left a b c) tape
    let p := slot.1
    let l := clear left p
    if left.testBit p then
      (if a.testBit p then some slot.2 else walk depth l (next a p) b c slot.2).bind fun u =>
        (if b==a || b.testBit p then some u else walk depth l a (next b p) c u).bind fun v =>
          if c==a || c==b || c.testBit p then some v else walk depth l a b (next c p) v
    else none

private theorem bind_ok {w : Option Nat} {f : Nat → Option Nat} {z}
    (h : w.bind f = some z) : ∃ v, w=some v ∧ f v=some z := by
  cases w with
  | none => contradiction
  | some v => exact ⟨v,rfl,h⟩

theorem walk_sound (depth l a b c tape out : Nat)
    (ok : walk depth l a b c tape=some out) (n : Nat) : ¬Fits n l a b c := by
  induction depth generalizing l a b c tape out with
  | zero => contradiction
  | succ d ih =>
    simp only [walk] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    split at ok
    · obtain ⟨u,au,rest⟩ := bind_ok ok
      obtain ⟨v,bv,cv⟩ := bind_ok rest
      apply split ‹Nat.testBit _ _ = true›
      · intro e
        apply ih
        simpa only [e,Bool.false_eq_true,ite_false] using au
      · intro neq e
        apply ih
        simpa [neq,e] using bv
      · intro neq other e
        apply ih
        simpa [neq,other,e] using cv
    · contradiction
end KS85

namespace KG85At85
open KS85
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 85 0x1fffffffffffffffffefb0 0x3fffffe000000000000000 0x2000000000000000000000 0x2000000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x80a133a48aa3501cfa244755111e853a2286951634554913a2d0a0224c9891465213088870f1c6cca34c88da2228c29f0e508135498a28527089526594a72e6c4a416485053c1d11c1e44c8842105990e20810468521b2c1c51b1c78528549870836703853648e8a3634f8a506c91d146c69e14a15264ea5298 0 (by decide +kernel) 85
private theorem h1 : ¬Fits 85 0x1ffdffffffffffffffe7b0 0x3fffffc000000000000000 0x2002000000000000000000 0x2000000000000000001000 := by
  exact walk_sound 78 _ _ _ _ 0x61411405491034a4989325ce0d449c8273650c962820c93369490720994192634faa523cf1946a0b072894e1e524841d1c5d49b4098a0934987133ea13a11a48a124680a8a 0 (by decide +kernel) 85
private theorem h2 : ¬Fits 85 0x1ffdffffffffffffffe7b0 0x3ffe000000000000000000 0x2006004000000000000000 0x2000000000000000001000 := by
  exact walk_sound 78 _ _ _ _ 0xa232054b0e265480f1a7c788084c8884c8d11b22a1398228550d3474f284244f9542a0517 0 (by decide +kernel) 85
private theorem h3 : ¬Fits 85 0x1ffdffffffffffffffe7b0 0x3ffe000000000000000000 0x2002000000000000000000 0x2004000000000000001002 := by
  exact walk_sound 78 _ _ _ _ 0x129b364098724914971e5c90e1a653a23058f124c6ca893e4ca903a9d1283e855291c608a1505cb28224cd0e0aa4a924c3c292444c2074e8c9153890a0938253113294987227500f544840a 0 (by decide +kernel) 85
private theorem h4 : ¬Fits 85 0x1ffdffffffffffffffefb0 0x3ffe000000000000000000 0x2002000000000000000000 0x2000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 85 0x1fffffffffffffffffefb0 0x3ffe000000000000000000 0x2002000000000000000000 0x2000000000000000000000 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 85 0x1fffffffffffffffffffb0 0x3ffe000000000000000000 0x2000000000000000000000 0x2000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 85 0x1f7ffffffffffffffffd80 0x3fffffe000000000000000 0x2080000000000000000000 0x2000000000000000000040 := by
  exact walk_sound 77 _ _ _ _ 0x390a01e5ca8e3034f180e70a0d227d5253c2ca0b3a2cd971a350911854826205cc910e7cd251e8141d4c603a13664d171e8d4934c5d012 0 (by decide +kernel) 85
private theorem h8 : ¬Fits 85 0x1f7ffffffffffffffffd80 0x3fffc00000000000000000 0x2090400000000000000000 0x2000000000000000000040 := by
  exact walk_sound 77 _ _ _ _ 0x8081c806881c9451816814294468ca23c60a9d463489b402081a4650d91406cba646a470f 0 (by decide +kernel) 85
private theorem h9 : ¬Fits 85 0x1f7ffffffffffffffffd80 0x3fffc00000000000000000 0x2080000000000000000000 0x2010000000000000000040 := by
  exact walk_sound 77 _ _ _ _ 0x163680e10344858f4450c0a2a6878e4a2861c1c3ca24142c69e2c60b0d329888b0e58a8f4a85014204c58d2660baa0e28d1d188550f1c78b9d2e28b114e403952638daa1c1cca92628d193070f0b2c64f18526c688 0 (by decide +kernel) 85
private theorem h10 : ¬Fits 85 0x1f7fffffffffffffffff80 0x3fffc00000000000000000 0x2080000000000000000000 0x2000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 85 0x1f7fffffffffffffffff80 0x3ffc000000000000000000 0x2288000000000000000000 0x2000000000000000000040 := by
  exact walk_sound 78 _ _ _ _ 0x121c1c58c911058b0c2e8c6883e50490425c9191e7ca091c1ce991240a89105d3094e2039930a11282838b9c128d49d2838f8e525080b48587165238491323150e1060b0d2a6c81d50443a026548a02a3c69f2e38e232454f9a4a5858a 0 (by decide +kernel) 85
private theorem h12 : ¬Fits 85 0x1d7fffffffffffffffff00 0x3ffff80000000000000000 0x2080000000000000000010 0x2200000000000000000044 := by
  exact walk_sound 76 _ _ _ _ 0x75525367091d1e6099028208932c704a032a480a367d4292e689132268c962028b913494f961474a1d24384192650e1632486963490c0c 0 (by decide +kernel) 85
private theorem h13 : ¬Fits 85 0x1d7fffffffffffffffff00 0x3ffc000000000000000000 0x20c1000000000000000010 0x2200000000000000000044 := by
  exact walk_sound 76 _ _ _ _ 0x505c6282e385a62c3c9a41e2c5263244c171828c0d2a30aa51828588266061c2c345142a30f241e2841a4e355243640a951055092182cb92285cd1032a45974c50689 0 (by decide +kernel) 85
private theorem h14 : ¬Fits 85 0x1d7fffffffffffffffff00 0x3ffc000000000000000000 0x2080000000000000000010 0x2244000000000000000044 := by
  exact walk_sound 76 _ _ _ _ 0x1b4ca0b8a3258508246c82432354151a208122c2090d2a2060a1c50a8d3e9480c1264616527449a543c40d2c5c41e1c544092e6442354246192c489894a5050b 0 (by decide +kernel) 85
private theorem h15 : ¬Fits 85 0x1d7fffffffffffffffff80 0x3ffc000000000000000000 0x2080000000000000000010 0x2200000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 85 0x1f7fffffffffffffffff80 0x3ffc000000000000000000 0x2080000000000000000000 0x2200000000000000000044 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 85 0x1f7fffffffffffffffff90 0x3ffc000000000000000000 0x2080000000000000000000 0x2000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 85 0x1e7ffffffffffffffff790 0x3f87f00000000000000000 0x2184000000000000000000 0x2000000000000000000060 := by
  exact walk_sound 77 _ _ _ _ 0x405c79448448172e685194e3840944608174a40513309d50c104ce0a289c7093c58f9a1a1d315204cc0c0e8891132784883444f8e146548a0e70991285118a103d197185528e1a6cc092e8868c0e98a943670607368550e1258b960e5c98e42a090830510942a690151e414922e7c7092474c974450504 0 (by decide +kernel) 85
private theorem h19 : ¬Fits 85 0x1e7ffffffffffffffff790 0x3f80000000000000000000 0x2184308000000000000000 0x2000000000000000000060 := by
  exact walk_sound 77 _ _ _ _ 0x546471b18686241c347952a8cc15227caa5265509b443cf2826988975244b10 0 (by decide +kernel) 85
private theorem h20 : ¬Fits 85 0x1e7ffffffffffffffff790 0x3f80000000000000000000 0x2184000000000000000000 0x2004000000000000000060 := by
  exact walk_sound 77 _ _ _ _ 0x6112a5090b8e147499232a068c1248b8d2e4c609305c8964e4460a1080c0f326868a30593121e20a944e4481750353a81028487 0 (by decide +kernel) 85
private theorem h21 : ¬Fits 85 0x1e7fffffffffffffffff90 0x3f80000000000000000000 0x2184000000000000000000 0x2000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 85 0x1f7fffffffffffffffff90 0x3f80000000000000000000 0x2184000000000000000000 0x2000000000000000000040 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 85 0x1e7fffffffffffffffff80 0x3ff8000000000000000000 0x2080000000000000000020 0x2100000000000000000042 := by
  exact walk_sound 77 _ _ _ _ 0xe9b305d1161858b0b1068aa71620393302caaa1a207223630d142038897185118e1a21299205528c1c50a8d2e9470c101d29b16504122838397542ca211a44a973c1c7894a686972a3c7242e348a4243c4223c58925203cb97187118e166548c1c2149b1c491101620394222c8212638a912621198206498c3c6458f426c695405861534913901624d94266861a2c1d31a26206951e90e943a9950f1264d974e7070a 0 (by decide +kernel) 85
private theorem h24 : ¬Fits 85 0x1e7fffffffffffffffff80 0x3f80000000000000000000 0x2288000000000000000022 0x2100000000000000000042 := by
  exact walk_sound 77 _ _ _ _ 0x94b9a2a94b904e5098b0e949913c34f19246060b0e20f112458b8c106129336986081c24f18166861920989081a70a134c7550948a0a28382c79f1e50c8b324cf0f16247263640a90224cf911c21415124d48d1055410181c9a32638daa183caaa2055510544458a 0 (by decide +kernel) 85
private theorem h25 : ¬Fits 85 0x1e7fffffffffffffffff80 0x3f80000000000000000000 0x2080000000000000000020 0x2310000000000000000046 := by
  exact walk_sound 77 _ _ _ _ 0x1a2474ba826607aa2e1cb990e285a84c647122c544194e2038d505c8181ca878a105c8aa1e2cb24242038c4a586962c345972c28d164c287084a50718187530f14552922e94d982898c9118203a8363cc9b163540b2040e072e9898d10912131c5cb8c16a8a8e2e9070c1058d88266059552353281630395524d49a1e5d20c1a8ce264040509 0 (by decide +kernel) 85
private theorem h26 : ¬Fits 85 0x1e7fffffffffffffffff90 0x3f80000000000000000000 0x2080000000000000000020 0x2100000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 85 0x1f7fffffffffffffffff90 0x3f80000000000000000000 0x2080000000000000000000 0x2100000000000000000042 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h28 : ¬Fits 85 0x1f7fffffffffffffffffb0 0x3f80000000000000000000 0x2080000000000000000000 0x2000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 85 0x1fffffffffffffffffffb0 0x3f80000000000000000000 0x2080000000000000000000 0x2000000000000000000000 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 85 0x1ffffffffffffffffffff0 0x3f80000000000000000000 0x2000000000000000000000 0x2000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h31 : ¬Fits 85 0x1bfffffffffffffffff760 0x3ffffff000000000000000 0x2400000000000000000000 0x2000000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x15288888f1a70a8c389880f2454a2a2660b8e247100c30991232e947a432506232e29214188c890429132852345250a99396 0 (by decide +kernel) 85
private theorem h32 : ¬Fits 85 0x1bfffffffffffffffff760 0x3fff800000000000000000 0x2404800000000000000000 0x2000000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x3c1448f44510a81e30d1d447089528506094a453943ca830a2c4cc104018413447868e 0 (by decide +kernel) 85
private theorem h33 : ¬Fits 85 0x1bfffffffffffffffff760 0x3fff800000000000000000 0x2400000000000000000000 0x2004000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x7132a3035518386068a283151f404ca98424c805403ca94523861744a0886485079c2a3451134a86945245193406c28c2468e1b2e5950c5050488 0 (by decide +kernel) 85
private theorem h34 : ¬Fits 85 0x1bffffffffffffffffff60 0x3fff800000000000000000 0x2400000000000000000000 0x2000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 85 0x1bbfffffffffffffffff20 0x3fff000000000000000000 0x2448000000000000000000 0x2000000000000000000088 := by
  exact walk_sound 77 _ _ _ _ 0xa8c912ca4a8b485c8081e58b9132a0a0d46706952c402955448728241459a4e3891450642893c789133c5879d1688a9b486060a 0 (by decide +kernel) 85
private theorem h36 : ¬Fits 85 0x1bbfffffffffffffffff20 0x3fc0000000000000000000 0x24d9200000000000000000 0x2000000000000000000088 := by
  exact walk_sound 77 _ _ _ _ 0x4a6c798185080b42508952a345991c306a8162840f286071c503869530313962c288880aa8c8e3220d134a404052e9c5912c9c585143cb933e6cc1e1e4ce192430f1614a0c8d3c74ba51434809 0 (by decide +kernel) 85
private theorem h37 : ¬Fits 85 0x1b3fffffffffffffffff00 0x3ffe000000000000000000 0x2448000000000000000048 0x208000000000000000008a := by
  exact walk_sound 75 _ _ _ _ 0xa152c246262654a0826953aa2c6440c286c4153e5070b4a54699342c493345110f16213961c4d1901a68b9b4a6060a 0 (by decide +kernel) 85
private theorem h38 : ¬Fits 85 0x1b3fffffffffffffffff00 0x3fc0000000000000000000 0x256a40000000000000004a 0x208000000000000000008a := by
  exact walk_sound 75 _ _ _ _ 0x282a3091c1e34b19145930c1a4d08f1638b981c7548f1a4d3114ea4b0b2090c112c58b8e12294991e5c72a2434517302cc2a1e30488 0 (by decide +kernel) 85
private theorem h39 : ¬Fits 85 0x1b3fffffffffffffffff00 0x3fc0000000000000000000 0x2448000000000000000048 0x218400000000000000008e := by
  exact walk_sound 75 _ _ _ _ 0x94a0b324921126587a82e445252044c9c1628a262030a9c2055110182541820552121a649242634da61aa058914249181e4920f122c99c1a5d20f1250ba2302c508 0 (by decide +kernel) 85
private theorem h40 : ¬Fits 85 0x1b3fffffffffffffffff20 0x3fc0000000000000000000 0x2448000000000000000048 0x208000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 85 0x1bbfffffffffffffffff20 0x3fc0000000000000000000 0x2448000000000000000000 0x208000000000000000008a := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h42 : ¬Fits 85 0x1bbfffffffffffffffff60 0x3fc0000000000000000000 0x2448000000000000000000 0x2000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 85 0x1bffffffffffffffffff60 0x3fc0000000000000000000 0x2448000000000000000000 0x2000000000000000000008 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 85 0x1bbfffffffffffffffff20 0x3fff000000000000000000 0x2400000000000000000090 0x2040000000000000000008 := by
  exact walk_sound 77 _ _ _ _ 0x6d39354686992c28aa0243462022348a11c40c122829016182502442a4c18122cc0f3e48518444048d4e6071e44a850c2e30a99165d50e126cd2432344154c5c49352406163468f121e20f1422709151450b8d465d2901c40b9a26554124a58585 0 (by decide +kernel) 85
private theorem h45 : ¬Fits 85 0x1b3fffffffffffffffff00 0x3ffe000000000000000000 0x2490000000000000000092 0x2040000000000000000048 := by
  exact walk_sound 75 _ _ _ _ 0x2726450101474e223e448113c205a8165caa91a2869d46a8588189ca0e348d50a1a646951a7450f3a5500e1620c974c60609 0 (by decide +kernel) 85
private theorem h46 : ¬Fits 85 0x1b3fffffffffffffffff00 0x3fc0000000000000000000 0x25b4800000000000000096 0x2040000000000000000048 := by
  exact walk_sound 75 _ _ _ _ 0x2a52a0c1918685a42c38c251a2cc0a4c5c80e3034c8c5434521144d08c1c2c4a62c6461b523869b2049329302ca1a143521e1c64b0c202509b1c6c62a20287972e28b261638488 0 (by decide +kernel) 85
private theorem h47 : ¬Fits 85 0x1b3fffffffffffffffff00 0x3fc0000000000000000000 0x2490000000000000000092 0x214200000000000000004a := by
  exact walk_sound 75 _ _ _ _ 0x234aa4b1b16a8a8b4a6850f484c7932a3c6a51c509251e30508485889a1a68c0d269478a103cb0e2a34b2518285a42c3cb9a164d30f1028b19146c9925440609 0 (by decide +kernel) 85
private theorem h48 : ¬Fits 85 0x1b3fffffffffffffffff20 0x3fc0000000000000000000 0x2490000000000000000092 0x2040000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 85 0x1bbfffffffffffffffff20 0x3fc0000000000000000000 0x2490000000000000000092 0x2040000000000000000008 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 85 0x1bbfffffffffffffffff20 0x3fc0000000000000000000 0x2400000000000000000090 0x20c1000000000000000008 := by
  exact walk_sound 77 _ _ _ _ 0x4e390112878b904a5459e4c4471f2444c2422386a43234c141c30f98222499016948113e9878e2aa87275230588426cd143440a9b3470fa2282c81c524468a 0 (by decide +kernel) 85
private theorem h51 : ¬Fits 85 0x1bbfffffffffffffffff60 0x3fc0000000000000000000 0x2400000000000000000090 0x2040000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 85 0x1bffffffffffffffffff60 0x3fc0000000000000000000 0x2400000000000000000000 0x2040000000000000000008 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 85 0x1bffffffffffffffffffe0 0x3fc0000000000000000000 0x2400000000000000000000 0x2000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 85 0x1bbfffffffffffffffff40 0x3dfbc00000000000000000 0x2640000000000000000000 0x2000000000000000000088 := by
  exact walk_sound 77 _ _ _ _ 0x12941e64615267c69014a87902c9c68c226148c16210151e64e8b1864b88327c80a1a58c1a1454e2a1621092224d1101a5cc253c3c497525c79d3230e131a2899a2239511329850d12688902c38aa82220d29228cf26342049f267ca0f4a4c80d229ca9b4a60606 0 (by decide +kernel) 85
private theorem h55 : ¬Fits 85 0x1bbfffffffffffffffff40 0x3c78000000000000000000 0x2772000000000000000000 0x2000000000000000000088 := by
  exact walk_sound 77 _ _ _ _ 0x6cda11a38b2054a4b19243d0992040f952420d9026705995050418309c7a04844e222820609 0 (by decide +kernel) 85
private theorem h56 : ¬Fits 85 0x1bbfffffffffffffffff40 0x3c78000000000000000000 0x2640000000000000000000 0x210000000000000000008c := by
  exact walk_sound 77 _ _ _ _ 0x4c389092e3d1141a5cc0c1230a1d1e2d19a1854a0c1a98d0c209098e1284812302cd2a1a304253440b15182cc971e9480e1258c161a5d48c16203242c409961a2111b248888d1650b88288888c2684c15524c918342c71d2434d0e28548193a4440c128cc0e5454a891854c0c2c9c48b0ca4a0e34605865270b1f1e2c4142a3151a484c68a 0 (by decide +kernel) 85
private theorem h57 : ¬Fits 85 0x1bbfffffffffffffffff60 0x3c78000000000000000000 0x2640000000000000000000 0x2000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 85 0x1bffffffffffffffffff60 0x3c78000000000000000000 0x2640000000000000000000 0x2000000000000000000008 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 85 0x1bffffffffffffffffff60 0x3c00000000000000000000 0x264c800000000000000000 0x2000000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x14941c94d92105881c24693921024b131e48913105d4923a98a1e10245101e3ca113864a172648824382131326a538d3a19309528c724329cb153a44f1146a04882898c0d1e552964c605211e9052644284051e3c8084628b92408cc221a3070b 0 (by decide +kernel) 85
private theorem h60 : ¬Fits 85 0x1bffffffffffffffffff60 0x3c00000000000000000000 0x2640000000000000000000 0x2040000000000000000008 := by
  exact walk_sound 79 _ _ _ _ 0x26a12aa52a49944a58519505048f5048896362069b286c91012a4b0e2a508092a547932c389a51e2848816214282c3ca0a30587a11650c8b344c58836946aa5224517542d50d18194161658c0d48787a7304050c446491a1c5060b107cc142a4478a2a6051c52305953428b9710a080a422d298268c5102e9c713228468a10304a03238b98123509a30a080f106d4292248b281e6c69c327878d1c2c305 0 (by decide +kernel) 85
private theorem h61 : ¬Fits 85 0x1bffffffffffffffffffe0 0x3c00000000000000000000 0x2640000000000000000000 0x2000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 85 0x1bfffffffffffffffffec0 0x3dfde00000000000000000 0x2400000000000000000000 0x2200000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x12152064d190e30aaa247128e0e2cf162058c0e165cc0b364c7891888a112e9478c2e5c6265434486285d5163044a2a4a98a8a 0 (by decide +kernel) 85
private theorem h63 : ¬Fits 85 0x1bfffffffffffffffffec0 0x3de0000000000000000000 0x2424000000000000000000 0x2200000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x4c90e8d1698892225090c12906914c5871b523058a485881a3a34ca520246181e8c90e2e9462916245064644726362c314302caa516186952c38aa31e2c9994e34986125cd86329878b2aa4e14506459b321848d52587162c6060928546953c487061488d0f125490c2e946891658b8d28586092c55219162911b1e58c0c1260d0c2e7c88d146c7113024b161e28f9c2428c222a2c307 0 (by decide +kernel) 85
private theorem h64 : ¬Fits 85 0x1bfffffffffffffffffec0 0x3de0000000000000000000 0x2400000000000000000000 0x2222000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x2aa0e2454985264e6479422348252c34c1816291961c605a33445212122831f2840d141c28ba82024628342cc9146487981c29212209cb8e2ca540f16253242c38b94164d20e14315171c4d28f16712114e2c516322cb2220344a6504ca101c9ca8e2c9070b144530e2e8882a1430486426c79d304071a1844b0b2ea070a0c70c16204469b3c4859b2e30487 0 (by decide +kernel) 85
private theorem h65 : ¬Fits 85 0x1bffffffffffffffffffc0 0x3de0000000000000000000 0x2400000000000000000000 0x2200000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 85 0x1bfffffffffffffffffec0 0x3c3c000000000000000000 0x2520000000000000000000 0x2200000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x264c584971a70a0e2a3c5152a3ccaa1a285a42648c0c364ce0f1a2ca991864d154a245aa1e283a93c506894e6870a3c5891a2828607465479240447152830caa1c2838b4e488991860a8c34a86090e64b892c9478c145141c2250991286538a0e30c17145d20e1264a0d5444586 0 (by decide +kernel) 85
private theorem h67 : ¬Fits 85 0x1bfffffffffffffffffec0 0x3c00000000000000000000 0x2525200000000000000000 0x2200000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x5268794342871b5240baa4e2858c2454d9720a0b16286142a302cb180c591120e28993245d50e0c3ccaa181c48d 0 (by decide +kernel) 85
private theorem h68 : ¬Fits 85 0x1bfffffffffffffffffec0 0x3c00000000000000000000 0x2520000000000000000000 0x2222000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x141c52487942a9ce0c2e548094e64699324460a526469830406153638da8543448a0ca4d0d3639218206479612283131858a9f203cb0d384048c32494091418587 0 (by decide +kernel) 85
private theorem h69 : ¬Fits 85 0x1bffffffffffffffffffc0 0x3c00000000000000000000 0x2520000000000000000000 0x2200000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 85 0x1bffffffffffffffffff80 0x3cf0000000000000000000 0x2400000000000000000000 0x2310000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x111c2e6521518a898c28a070710a881134286a630315171e5480c10292152660a8a1858c0d369878a101d21c207528e1e2cf14246140e1a58c8e327c80d1094892264880d22605924c3c608325d10e16592161a5ca24303051232207a3202d3192c9860a329150d1078f9f3838389 0 (by decide +kernel) 85
private theorem h71 : ¬Fits 85 0x1bffffffffffffffffff80 0x3c00000000000000000000 0x2490000000000000000000 0x2310000000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x149b545871354a0c8b2c5858a127cc0f385048d2e546194c3848a10a4e0e2a6078a306c497524060b286c61c4c3c599524ce0c2a24407 0 (by decide +kernel) 85
private theorem h72 : ¬Fits 85 0x1bffffffffffffffffff80 0x3c00000000000000000000 0x2400000000000000000000 0x239c400000000000000008 := by
  exact walk_sound 78 _ _ _ _ 0x9ca17346cc174a747182e3c5aa343cc980e294171e5c7900e2462a5054a0c1684a912ca460b1448b8f322c98f1464c0e34a468c0e2539c243849130385a32634b231c3c51d2248d141c2cd161a64f8f1630388 0 (by decide +kernel) 85
private theorem h73 : ¬Fits 85 0x1bffffffffffffffffffc0 0x3c00000000000000000000 0x2400000000000000000000 0x2310000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 85 0x1bffffffffffffffffffe0 0x3c00000000000000000000 0x2400000000000000000000 0x2200000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 85 0x1bfffffffffffffffffff0 0x3c00000000000000000000 0x2400000000000000000000 0x2000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 85 0x1ffffffffffffffffffff0 0x3c00000000000000000000 0x2400000000000000000000 0x2000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 85 0x1ffffffffffffffffffff8 0x3c00000000000000000000 0x2000000000000000000000 0x2000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h78 : ¬Fits 85 0x1ffffffffffffffffffbc0 0x37fffec000000000000000 0x2800000000000000000000 0x2000000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x8c78e3e2cea4206d28b4a4d38924748262e6d09a304489852383a632a94161e892134c4d410128cc971aa5514 0 (by decide +kernel) 85
private theorem h79 : ¬Fits 85 0x1ffffffffffffffffffbc0 0x37fb000000000000000000 0x280a000000000000000000 0x2000000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x138d12647a91a24414321c5880e54f8f4254e102e34d22303899a1264b09106928d1658c8b2aa09092e4069538a09062aa891a4c4c490343d1111254e974a4c38c 0 (by decide +kernel) 85
private theorem h80 : ¬Fits 85 0x1ffffffffffffffffffbc0 0x37fb000000000000000000 0x2800000000000000000000 0x2008000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x36703894a9d20d26789252e3499916589942c3860f36a9499183891930849100c74913287090722593931294e07303caa21e49494304519b0e34f95405c818323138e5058588 0 (by decide +kernel) 85
private theorem h81 : ¬Fits 85 0x1fffffffffffffffffffc0 0x37fb000000000000000000 0x2800000000000000000000 0x2000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 85 0x1ebfffffffffffffffff40 0x376ec00000000000000000 0x2940000000000000000000 0x20000000000000000000a0 := by
  exact walk_sound 77 _ _ _ _ 0x129b1a649aa1a28615343ce2a1c3049b1454a893c5459034389191264caa1430c17546868628a0b8f265088c28646974e3478a28644953e44729305cc09284ce1b1618c96328c9142a9cc1c4068688 0 (by decide +kernel) 85
private theorem h83 : ¬Fits 85 0x1ebfffffffffffffffff40 0x3760000000000000000000 0x2952800000000000000000 0x20000000000000000000a0 := by
  exact walk_sound 77 _ _ _ _ 0xe4e90d0d2c5c80a4a5cc0f325880e522c5094e5c7181ca478d165098f2e6950c1c2431b1c4ceaa1434c2a184918e142ca12265519338a880d4e6860e0c693244e3cc9e4ca49952080a11365868e126531d1a60f17182cc151c68a271c30488 0 (by decide +kernel) 85
private theorem h84 : ¬Fits 85 0x1ebfffffffffffffffffc0 0x3760000000000000000000 0x2940000000000000000000 0x20000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h85 : ¬Fits 85 0x1fbfffffffffffffffffc0 0x3760000000000000000000 0x2940000000000000000000 0x2000000000000000000080 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 85 0x1fffffffffffffffffffc0 0x3760000000000000000000 0x2940000000000000000000 0x2000000000000000000000 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 85 0x1efffffffffffffffffec0 0x3777600000000000000000 0x2800000000000000000028 0x2100000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x3658815284c51a2a5c9072e5c61952407093494c0c4e6471a405430a527481e26308183a90a861a49494505551854a4b0b 0 (by decide +kernel) 85
private theorem h88 : ¬Fits 85 0x1efffffffffffffffffec0 0x3760000000000000000000 0x2828000000000000000028 0x2100000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x233670a262e2ca1a1a39212204d50e18294a72e3cc98266c88f1480594342c515484c6064860796523c5192e3c506465508b3264595463830c26587964a886094a5489724247185258593462470c28647944840691464900f30247191e4caa61a386223034a961c24aa622305202c38b991e24b913c5078c284c49352247973238e911e749a93030507 0 (by decide +kernel) 85
private theorem h89 : ¬Fits 85 0x1efffffffffffffffffec0 0x3760000000000000000000 0x2800000000000000000028 0x2121000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0xd174c9481234354171e455181854a10148c88f265080a2c9098c0e6c7111e6851a544460b3098c0e3658c111254c132e58a213234586 0 (by decide +kernel) 85
private theorem h90 : ¬Fits 85 0x1effffffffffffffffffc0 0x3760000000000000000000 0x2800000000000000000028 0x2100000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 85 0x1fffffffffffffffffffc0 0x3760000000000000000000 0x2800000000000000000000 0x2100000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h92 : ¬Fits 85 0x1fffffffffffffffffffe0 0x3760000000000000000000 0x2800000000000000000000 0x2000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 85 0x1d7fffffffffffffffff20 0x36fdb00000000000000000 0x2a80000000000000000000 0x2000000000000000000050 := by
  exact walk_sound 77 _ _ _ _ 0x2930413993ca860a1064b8c38a060e12746132a28a272440a1a3230c88524c485425429a54a13151a4909c2c9c6913e3cc1d103860c32a48131e70c163684989449c90b 0 (by decide +kernel) 85
private theorem h94 : ¬Fits 85 0x1d7fffffffffffffffff20 0x36d8000000000000000000 0x2ad5000000000000000000 0x2000000000000000000050 := by
  exact walk_sound 77 _ _ _ _ 0x2c99a1e6140f18a4892345088c504c793463c6051080c95483c61b4a44999208cc11305078b14547a82c4d298522c4162240b291628689 0 (by decide +kernel) 85
private theorem h95 : ¬Fits 85 0x1d7fffffffffffffffff20 0x36d8000000000000000000 0x2a80000000000000000000 0x2040000000000000000050 := by
  exact walk_sound 77 _ _ _ _ 0x98f1934510931a6879e243c9aa242c5222a309141638c151c5d18e1628d90224c711146948e1624716164d1911e6928f4aa45895228b252e3cc0e384068b32a87963c8860a10a8a8d2e6860f325148c145948d122d4973028a9c1230e9a162cc2814307232c3caaa2630a11146d50b1a68ca54040405 0 (by decide +kernel) 85
private theorem h96 : ¬Fits 85 0x1d7fffffffffffffffffa0 0x36d8000000000000000000 0x2a80000000000000000000 0x2000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 85 0x1dffffffffffffffffffa0 0x36d8000000000000000000 0x2a80000000000000000000 0x2000000000000000000010 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 85 0x1dfffffffffffffffffea0 0x3636000000000000000000 0x2aaa000000000000000000 0x2000000000000000000010 := by
  exact walk_sound 78 _ _ _ _ 0xa489526a468b0a64c1d40a539d1e2c89f4a5cf1426792941424d14164120e144538d0a4510e4e145074c607932a345933c40b0d168099f542848c 0 (by decide +kernel) 85
private theorem h99 : ¬Fits 85 0x1dfffffffffffffffffea0 0x3600000000000000000000 0x2aaaaa0000000000000000 0x2000000000000000000010 := by
  exact walk_sound 78 _ _ _ _ 0x8941670c0d1278c1d1e3d40d185cd1b366cc8d4e4c9122288f1c2e8d02412553222444a10 0 (by decide +kernel) 85
private theorem h100 : ¬Fits 85 0x1dfffffffffffffffffea0 0x3600000000000000000000 0x2aaa000000000000000000 0x2020000000000000000010 := by
  exact walk_sound 78 _ _ _ _ 0xa0f141c2cc1516305942e28c1416384a22e40c981228d16126140b462450c0ea8c8e2a5c7092c4451a502c70c3c649954e506254e6101c1850d093654c091640385 0 (by decide +kernel) 85
private theorem h101 : ¬Fits 85 0x1dffffffffffffffffffa0 0x3600000000000000000000 0x2aaa000000000000000000 0x2000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 85 0x1d7fffffffffffffffff80 0x360000000000000000006c 0x2bd4000000000000000000 0x2080000000000000000010 := by
  exact walk_sound 77 _ _ _ _ 0x212e88c0b24546a732405134e5c7194ea870a1090e0e3a5458a34685281a312191a405263a40c262228c2918a46881624f951e64b8b1a48e0a38a088e106d40f4c948a754a091150687881a90b1026546895064c0928a8908143069332309a72224a15184101110a0999123ce0e1e704154e3860a4a6c61524286952640d13383c6083264513484441854311291a24587 0 (by decide +kernel) 85
private theorem h103 : ¬Fits 85 0x1d7fffffffffffffffff80 0x360000000000000000006c 0x2a80000000000000000000 0x2184000000000000000010 := by
  exact walk_sound 77 _ _ _ _ 0x139b38610151e60a881690d0e506c90818a0e0f2a6c7082a5881a4e3c40a54646962640597164ce0f309880a102539a1a60b0f1854b902e9c90c146c7102c30c0b3050689325869f2e8858a108521614586943034d8c26646883658b0d3038c9218205a43034c901e38d191a54526222c487 0 (by decide +kernel) 85
private theorem h104 : ¬Fits 85 0x1d7fffffffffffffffffa0 0x360000000000000000006c 0x2a80000000000000000000 0x2080000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 85 0x1dffffffffffffffffffa0 0x3600000000000000000000 0x2a80000000000000000000 0x2080000000000000000010 := by
  apply split (p:=79) (by decide)
  · intro bit; exact h104
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h106 : ¬Fits 85 0x1dffffffffffffffffffe0 0x3600000000000000000000 0x2a80000000000000000000 0x2000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 85 0x1fffffffffffffffffffe0 0x3600000000000000000000 0x2a80000000000000000000 0x2000000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 85 0x1dffffffffffffffffff80 0x37fec00000000000000000 0x2800000000000000000014 0x2200000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x19541d4294aa4d981c5cd98265080c3a4cb273640a132058ba51c30411429952736a149b28484133034a121c9cd9a3a40c141c4c8182a3891d2c206132e60996244caa8527cb1f1c889100e947a048a0a0a 0 (by decide +kernel) 85
private theorem h109 : ¬Fits 85 0x1dffffffffffffffffff80 0x37b0000000000000000000 0x28a0000000000000000014 0x2200000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x94b905454a0b2e88c8c349068b125cb8b2e3538b1270d91549ca9c306d51b249d09a2830aa01a8d29b344919f34907101498c8d302cd9414395112449410186928d161d495225ca0e1888b15268088d0e54c982670a0a3a59110181c9962640a214630a101454614326cc1b3838488 0 (by decide +kernel) 85
private theorem h110 : ¬Fits 85 0x1dffffffffffffffffff80 0x37b0000000000000000000 0x2800000000000000000014 0x2288000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x911971a649274e6480c4634a171e20d8f2464d0e1698e8d2c6480b2a5451548445880e9d196221c896323cd9a1a2d2131a607963034aa21c2c397484058a44a0d0f309888d5054695202c60d3089315163c5074850897382c697283ca2a243051550388a424a050b0e205993e809272a7861b3854516243080726593983268f12187ce982e38b1f3428409 0 (by decide +kernel) 85
private theorem h111 : ¬Fits 85 0x1dffffffffffffffffffc0 0x37b0000000000000000000 0x2800000000000000000014 0x2200000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 85 0x1dffffffffffffffffff40 0x366c000000000000000000 0x2940000000000000000014 0x2200000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x9549816508a64e4d3151c94d0b129488f2c5480c3655310162452a2044d8d4a6caa61e2c494524129d2aa8709523c5082c890272e3851a2c686194e3c50b405099b3024612443449a5238d241a285884c407181698d0d344c58c2c54615524c51a4834588446c716283459a262cb9f20305161a8880f2e547285248486 0 (by decide +kernel) 85
private theorem h113 : ¬Fits 85 0x1dffffffffffffffffff40 0x3600000000000000000000 0x2952800000000000000014 0x2200000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x149a1c58b0a1a607932e2ce0e344858a0c8cb913a3c70a26a06aa4e30589246871732283162818d261834915269d3152050d2654646132c48ca52018689369d1941e2d3161a4d09116310141c64d0d204c8a71c30488 0 (by decide +kernel) 85
private theorem h114 : ¬Fits 85 0x1dffffffffffffffffff40 0x3600000000000000000000 0x2940000000000000000014 0x2244000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x4ca15212e5cd8d183cb8c546c5901e608162e3059a2a40b2a4e3040946605972e247251a4139a186d31112205272a80a1c1a2ca941c60ca71c2450c26647981e7080d126090e309cd191628406 0 (by decide +kernel) 85
private theorem h115 : ¬Fits 85 0x1dffffffffffffffffffc0 0x3600000000000000000000 0x2940000000000000000014 0x2200000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 85 0x1dffffffffffffffffffc0 0x3600000000000000000000 0x2800000000000000000014 0x2310000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x188a7384cb98386ce191e6cc0c1a64b8a2e5920a182cb28247079b362d390183939c24443a82c405a22444b101a3c5202648c0c26386963230ea81e38388505881e52386963430b943c4058a0e5cb0c328480b34a13131851298165cc8d1c2840654646a5283cc161a2c4282a44c16503860a36289981e78d953a3c50b28a0b8e2aa468b266c617484059d3490a0614508941a5cc8b368c60a4c610aa1e20389 0 (by decide +kernel) 85
private theorem h117 : ¬Fits 85 0x1dffffffffffffffffffe0 0x3600000000000000000000 0x2800000000000000000014 0x2200000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 85 0x1fffffffffffffffffffe0 0x3600000000000000000000 0x2800000000000000000000 0x2200000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h119 : ¬Fits 85 0x1ffffffffffffffffffff0 0x3600000000000000000000 0x2800000000000000000000 0x2000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 85 0x1effffffffffffffffff10 0x31e78c0000000000000000 0x2d00000000000000000000 0x2000000000000000000020 := by
  exact walk_sound 78 _ _ _ _ 0xba93c4cb932238d8f5048b133688c091061219266ca224e347122e50c271824b242668b9c3e907a75254fa14ca870b 0 (by decide +kernel) 85
private theorem h121 : ¬Fits 85 0x1effffffffffffffffff10 0x31c6000000000000000000 0x2d5a000000000000000000 0x2000000000000000000020 := by
  exact walk_sound 78 _ _ _ _ 0x6d0902a886a908a090d1620e1d40854a2205c59f32509a12a2849e2c60b0f10115171a59213165088d2878d1f542848c 0 (by decide +kernel) 85
private theorem h122 : ¬Fits 85 0x1effffffffffffffffff10 0x31c6000000000000000000 0x2d00000000000000000000 0x2040000000000000000020 := by
  exact walk_sound 78 _ _ _ _ 0x13942e30c8c265868a323891a1a5d2291a284a22640c111c3cc0c304c6972aa0e0b1220ba63430a1b2220b9d1c4940e1a2d4991e4c990104550f269c70b1850c0a36a050b246889b1e7490b1060e283434484 0 (by decide +kernel) 85
private theorem h123 : ¬Fits 85 0x1effffffffffffffffff90 0x31c6000000000000000000 0x2d00000000000000000000 0x2000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 85 0x1e7ffffffffffffffffe90 0x31b1800000000000000000 0x2db4000000000000000000 0x2000000000000000000060 := by
  exact walk_sound 77 _ _ _ _ 0x1404522909b1a50a111670a8f4a50714383cb111a1cb991864a120e291941e38f131a6138c2ca8687346089b483c589 0 (by decide +kernel) 85
private theorem h125 : ¬Fits 85 0x1e7ffffffffffffffffe90 0x3180000000000000000000 0x2dbdb40000000000000000 0x2000000000000000000060 := by
  exact walk_sound 77 _ _ _ _ 0x693923038b174e6058736507924e70b871870c1032a461a409d4282e447a740390914e3898d 0 (by decide +kernel) 85
private theorem h126 : ¬Fits 85 0x1e7ffffffffffffffffe90 0x3180000000000000000000 0x2db4000000000000000000 0x2020000000000000000060 := by
  exact walk_sound 77 _ _ _ _ 0x509ca8c16652991c10818166950c1a8498c4a74597322c604129cb92305cc971c10a171a9948e126908d1628d9516648a63444d0420a46891858d8f4ea8b11289c88f344081b1a6100f182c507 0 (by decide +kernel) 85
private theorem h127 : ¬Fits 85 0x1e7fffffffffffffffff90 0x3180000000000000000000 0x2db4000000000000000000 0x2000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 85 0x1effffffffffffffffff90 0x3180000000000000000000 0x2db4000000000000000000 0x2000000000000000000020 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h127
private theorem h129 : ¬Fits 85 0x1e7fffffffffffffffff80 0x3398000000000000000000 0x2d0000000000000000005a 0x2080000000000000000020 := by
  exact walk_sound 77 _ _ _ _ 0x513a65288a913054609286860d466c7a62044595283ca26182c4981a44d8b30a858c1494b8c2e9860e2028e1516a4626142551b1e6cc981228c0d2a30a2a1a28588526948d4a6112a247c78c505061a542c6892e2ca1b1a6081d1e344175474a2a1620e1d443048a3a5c898342451a2e24daa1e2061e2640d141e34d161e611901028ca72c5cb8e4e48587 0 (by decide +kernel) 85
private theorem h130 : ¬Fits 85 0x1e7fffffffffffffffff80 0x3180000000000000000000 0x2d0000000000000000005a 0x2288000000000000000022 := by
  exact walk_sound 77 _ _ _ _ 0x254c4921b1e4499d1e3540f2460d12103cc1c202048d505081d322cd28523c48e4a486182c207123040c271c30398321cb2a1a20c26385d298206ca8f10384a63438b971230c172e30caa1e244172e38baa50344992658827282038a 0 (by decide +kernel) 85
private theorem h131 : ¬Fits 85 0x1e7fffffffffffffffff90 0x3180000000000000000000 0x2d0000000000000000005a 0x2080000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 85 0x1effffffffffffffffff90 0x3180000000000000000000 0x2d00000000000000000000 0x2080000000000000000020 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h131
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h133 : ¬Fits 85 0x1effffffffffffffffffd0 0x3180000000000000000000 0x2d00000000000000000000 0x2000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 85 0x1fffffffffffffffffffd0 0x3180000000000000000000 0x2d00000000000000000000 0x2000000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 85 0x1fffffffffffffffffff50 0x3060000000000000000000 0x2d68000000000000000000 0x2000000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x4c9cb04225878b389490c363c8132c814992c3c8892e6059338a068c2a3900d08a141d3850b1b5098e0b4a88d18529d30b2429417186c6aa2c34e291638219262d50d1450c0b3034a0b1880a8f54a068a263888f545059a30a8b0a08192931e7d31c3630d192e312a42240919248c7912a586a31e6cc222228488 0 (by decide +kernel) 85
private theorem h136 : ¬Fits 85 0x1fffffffffffffffffff50 0x3000000000000000000000 0x2d7ad00000000000000000 0x2000000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x164660215322ca20329cd041860e1b3a7540f2680a194e1932944582112034a9f4c50aa03e3c99f08792971a88d88345c5a546103192048a244e68d194258b953e6ce9c26888264e210141858586428510a4650d19304d098285c5094c204a64464d1e4e60e9216992a4224078e 0 (by decide +kernel) 85
private theorem h137 : ¬Fits 85 0x1fffffffffffffffffff50 0x3000000000000000000000 0x2d68000000000000000000 0x2040000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xe262e7c7252c41191242079f3840ba6203c4a11a40f9822454121c6d40d184cc083460409348c68c4640f141a21509182d3a646547142e248a626305a41a30b99185d38e1294d2a1a2c4041494b90306070f2e5c717464078838412983c608a12c7521a28555252c2cc1726346122668caa1630d254c70c122239415185130e1a9cb112a9870d0828486 0 (by decide +kernel) 85
private theorem h138 : ¬Fits 85 0x1fffffffffffffffffffd0 0x3000000000000000000000 0x2d68000000000000000000 0x2000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 85 0x1effffffffffffffffff80 0x30c0000000000000000030 0x2fd0000000000000000000 0x2100000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x14131664d0b186c8241e28915483840d284c61642386974e60eaa2c28d151a2c7a0303cd971840d181a5cf10182c4a92c35418209898b1c9898d2a5c50e3e348a9302cb2424284272e2cb2816308aa183d50d105cb8c3034c93102cc261c64b9610691a71a28487 0 (by decide +kernel) 85
private theorem h140 : ¬Fits 85 0x1effffffffffffffffff80 0x3000000000000000000030 0x2fff400000000000000000 0x2100000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x406c71a1838a8c2c8490d1060e0d3c8c78e125c91c304d3264aa8d1f48a10231e305912a40a29346480c0e7938c1064e95344cc122c548081a54e91384868732615261a3058a 0 (by decide +kernel) 85
private theorem h141 : ¬Fits 85 0x1effffffffffffffffff80 0x3000000000000000000030 0x2fd0000000000000000000 0x2184000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x404918e2444e8f20706242c3919120547871a81418186459b28286882ea8a0d348ca0e2c40aaa1e91023185ce0b14946171e58823284ce1322292921a6070b284879442446252648d8c3a5471b3e3c50b1058a211a3cd2536585a52e28d8d3a495192e8c88d1694e0c2070610523c6923630c15302948f1620389 0 (by decide +kernel) 85
private theorem h142 : ¬Fits 85 0x1effffffffffffffffffc0 0x3000000000000000000030 0x2fd0000000000000000000 0x2100000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 85 0x1effffffffffffffffffc0 0x3000000000000000000030 0x2d00000000000000000000 0x2310000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x2a404064aa8ca12254d11343919e1e74c2922312181660a151844b8a2c5878b366938f161c40d2aa8b8d2e4c70a2e70797444060b38509964c3081a405890c2a7d4a31e487261c4ca181618c1c2c2c38a1a213992c692aa2a3c4273238c2932205874e508924640714543cb184c34388149ca8e2a5050c2c4c698463850b2e64594223c5242030b93182ccaa1820d1a24293911a1c309 0 (by decide +kernel) 85
private theorem h144 : ¬Fits 85 0x1effffffffffffffffffd0 0x3000000000000000000030 0x2d00000000000000000000 0x2100000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 85 0x1fffffffffffffffffffd0 0x3000000000000000000000 0x2d00000000000000000000 0x2100000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h146 : ¬Fits 85 0x1ffffffffffffffffffff0 0x3000000000000000000000 0x2d00000000000000000000 0x2000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 85 0x1fffffffffffffffffff80 0x33de600000000000000000 0x2800000000000000000000 0x2400000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x74b1036a870d305879948447082e7079e36585882e546a4247140c141d5161a58d0d1890c10328480e0e64b970e6d391143d38c34a8a0b107c99238a87112c68512543c69b3878d1d3680809 0 (by decide +kernel) 85
private theorem h148 : ¬Fits 85 0x1fffffffffffffffffff80 0x3398000000000000000000 0x28a0000000000000000000 0x2400000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x90e1d288499232609894c5468f504048b483c8991a68929203448a4c7081b249478c1658b961a54c0d2a906892c552981828429244c92422388a3209cc121c454951864b0c10290942064a0a165cb0e368478a1824ba52824a9b1828e98145ce901634c103224e281c2ca19126538a1870c163234407 0 (by decide +kernel) 85
private theorem h149 : ¬Fits 85 0x1fffffffffffffffffff80 0x3398000000000000000000 0x2800000000000000000000 0x2490000000000000000000 := by
  exact walk_sound 79 _ _ _ _ 0x2aa4ba1545c69136305252a40d15182c49e2e40d8f3a706205438588405871b2c205962e2ca12203451854448991e5930c14a4ca44040487 0 (by decide +kernel) 85
private theorem h150 : ¬Fits 85 0x1fffffffffffffffffffc0 0x3398000000000000000000 0x2800000000000000000000 0x2400000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h148
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 85 0x1effffffffffffffffff40 0x3366000000000000000000 0x2940000000000000000000 0x2400000000000000000024 := by
  exact walk_sound 78 _ _ _ _ 0x119416a8a131498b0e2a7890d186859230389971aa860a30393141854ca6342c30950a06942a9c706166932428345a32e38a96202c4992e6471e2a9078a18987914e6049952445972444e241c243202a40b241844e141c9cd0b4c4c688 0 (by decide +kernel) 85
private theorem h152 : ¬Fits 85 0x1effffffffffffffffff40 0x3300000000000000000000 0x2952800000000000000000 0x2400000000000000000024 := by
  exact walk_sound 78 _ _ _ _ 0xa4a1420209972034c142834518263c3182e294a818205a4303cc18183499a0c9c68a2498a263658a9052686933034c291e1840b2c90e0e54706172c1840a2c644134244510544922a1818589 0 (by decide +kernel) 85
private theorem h153 : ¬Fits 85 0x1effffffffffffffffff40 0x3300000000000000000000 0x2940000000000000000000 0x2448000000000000000024 := by
  exact walk_sound 78 _ _ _ _ 0x98d1d32594a83230a181c213191c4c991102d39a1e58b181a28b16185950f16213981c6888f1850a912e9480816251931aa4c9b1230c8e226c5934c406082e5871552a07083498b1516504a42240c0c2a887a71634506 0 (by decide +kernel) 85
private theorem h154 : ¬Fits 85 0x1effffffffffffffffffc0 0x3300000000000000000000 0x2940000000000000000000 0x2400000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h151
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 85 0x1fffffffffffffffffffc0 0x3300000000000000000000 0x2940000000000000000000 0x2400000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 85 0x1efffffffffffffffffec0 0x3333000000000000000000 0x2800000000000000000028 0x2520000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x1c525cc8b1aa870f2880710148cb11325068a36a478b543848736a4d8f2c553901694a103234b1148388072c5879448405994e2d30c0e253a92a554935250506 0 (by decide +kernel) 85
private theorem h157 : ¬Fits 85 0x1efffffffffffffffffec0 0x3300000000000000000000 0x2828000000000000000028 0x2520000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x13162c6d31c1a194a83638c9816184a71e4ca140c34c9450389a31a393890c2c5282e38d961630c2630189a8222c4a9223069e2038da92a4d2132258b09183d29a1e94c980c2cb9716612091c30507 0 (by decide +kernel) 85
private theorem h158 : ¬Fits 85 0x1efffffffffffffffffec0 0x3300000000000000000000 0x2800000000000000000028 0x2525200000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x2a293a92e44d9b5450b263034c180e31494267510e22254a82e44b941c4d18a12303164e707162c305122830b22203848b 0 (by decide +kernel) 85
private theorem h159 : ¬Fits 85 0x1effffffffffffffffffc0 0x3300000000000000000000 0x2800000000000000000028 0x2520000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h158
private theorem h160 : ¬Fits 85 0x1fffffffffffffffffffc0 0x3300000000000000000000 0x2800000000000000000000 0x2520000000000000000000 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h161 : ¬Fits 85 0x1fffffffffffffffffffe0 0x3300000000000000000000 0x2800000000000000000000 0x2400000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 85 0x1f7fffffffffffffffff20 0x30e1800000000000000000 0x2a80000000000000000000 0x2400000000000000000048 := by
  exact walk_sound 78 _ _ _ _ 0x291a48a891858a0c3224b961e145273238a931e44e921a5d40c2c6d3970a245a52438b9b1c289181e61190122c9171e654101460b1030a870b12148171664b0518788291c24d93246c59c383948c146072914511115440688 0 (by decide +kernel) 85
private theorem h163 : ¬Fits 85 0x1f7fffffffffffffffff20 0x30c0000000000000000000 0x2ad5000000000000000000 0x2400000000000000000048 := by
  exact walk_sound 78 _ _ _ _ 0x529ca151660aa91a3c6292a24c8f1834ba7184d217341458a3c6c81b302461a2e9080d14450985068b0f2a7059a484060e38a0f191674d12404450c3e9098d389c50c3060c251a2c488 0 (by decide +kernel) 85
private theorem h164 : ¬Fits 85 0x1f7fffffffffffffffff20 0x30c0000000000000000000 0x2a80000000000000000000 0x2448000000000000000048 := by
  exact walk_sound 78 _ _ _ _ 0xa0b18165900e24a4a8c2888b0e4e646152e385894a5c6972c384953248da31e385a732313991ca0a0b145cc0c2c9468b122139c2048513263c6181e48e0c30a480d129d40b4c5c70c4e488922e3859a249c78b129091146648175238ea454390a81e28405 0 (by decide +kernel) 85
private theorem h165 : ¬Fits 85 0x1f7fffffffffffffffffa0 0x30c0000000000000000000 0x2a80000000000000000000 0x2400000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 85 0x1fffffffffffffffffffa0 0x30c0000000000000000000 0x2a80000000000000000000 0x2400000000000000000000 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 85 0x1fffffffffffffffffffa0 0x3000000000000000000000 0x2aaa000000000000000000 0x2400000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xb2a2c28a141e30b921c5d18f182c9181c5d3101864a8e3088ba15298e0d525869a101478a12685a83840d1614a4f0f1638e2234294152a58c262e3539226250112654a10125931010286162a2cba31e30da02e6549b1474a091634d962070c0a1a70a89308470a1820b0c5254e8f1a9c98d228480e14808922e9c68b36a058d222148a1824287 0 (by decide +kernel) 85
private theorem h168 : ¬Fits 85 0x1fffffffffffffffffffa0 0x3000000000000000000000 0x2a80000000000000000000 0x2490000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xf19245cd232a40e0e24312921698d931840ba72c2cd8c36485071235115164cc901a88a101e7c88e12849902a8c88c2c5c613443868a0e9d1131a685963038828323cd245438609526451354405a6324120f1484a26185538a16243883698f14262ce9222686091254d0f2c4d3901a28f14206cc8d146499a2238592544cc9f508cb8f384878b2224405 0 (by decide +kernel) 85
private theorem h169 : ¬Fits 85 0x1fffffffffffffffffffe0 0x3000000000000000000000 0x2a80000000000000000000 0x2400000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 85 0x1fbfffffffffffffffff40 0x31e3000000000000000000 0x28000000000000000000a0 0x2640000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x32a491430205172e6060d2a547154830e9a4e2868b4ca88a64a4c68a4a447a8322861a1c48d0c30a058d12907122e28ba71e2d115245d412186d3aa145d28f503068832488972068a1c20344aa4e647994aa478a30588165039228142441b2a5088a5258586 0 (by decide +kernel) 85
private theorem h171 : ¬Fits 85 0x1fbfffffffffffffffff40 0x3060000000000000000000 0x28000000000000000000a0 0x2772000000000000000000 := by
  exact walk_sound 78 _ _ _ _ 0x203070f272e38c9a1425517345c68f38a091a1ca4c8f324470916193292e40d973c4058d5454994203c5973034990282852a1824308 0 (by decide +kernel) 85
private theorem h172 : ¬Fits 85 0x1fbfffffffffffffffff60 0x3060000000000000000000 0x28000000000000000000a0 0x2640000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h170
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 85 0x1fffffffffffffffffff60 0x3060000000000000000000 0x2800000000000000000000 0x2640000000000000000000 := by
  apply split (p:=78) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h172
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h174 : ¬Fits 85 0x1fffffffffffffffffff60 0x3000000000000000000000 0x2850000000000000000000 0x2640000000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0x1b3a98c942494b8f5470a0a22695151e6ca901424b272c38d182c385173a58798369c98c142442834a4891203d01a506d48f1c8c7942a7891036789122051527344c48b305828f424050c1c55314488d526242cb8c1c8d4171c6950e162531a1a94a0c2c9470b125cb8c2e9c60b1414406 0 (by decide +kernel) 85
private theorem h175 : ¬Fits 85 0x1fffffffffffffffffff60 0x3000000000000000000000 0x2800000000000000000000 0x264c800000000000000000 := by
  exact walk_sound 80 _ _ _ _ 0xc50a848f446d08550993a92ca94aa2a4d0982c54f113c78e1b2648a1c3ca87191a30f952c5120e182d2972a8101528549182630c1652547154ca0686162509f4098c1112548932494889168cc10369490b26a481a289d50c162440a 0 (by decide +kernel) 85
private theorem h176 : ¬Fits 85 0x1fffffffffffffffffffe0 0x3000000000000000000000 0x2800000000000000000000 0x2640000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h174
  · intro e0 e1 bit; exact h175
private theorem h177 : ¬Fits 85 0x1ffffffffffffffffffff0 0x3000000000000000000000 0x2800000000000000000000 0x2400000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h161
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 85 0x1ffffffffffffffffffff8 0x3000000000000000000000 0x2800000000000000000000 0x2000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 85 0x1ffffffffffffffffffffc 0x3000000000000000000000 0x2000000000000000000000 0x2000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h180 : ¬Fits 85 0x1ffffffffffffffffffffe 0x2000000000000000000000 0x2000000000000000000000 0x2000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 85 3 := initial h180
end KG85At85

namespace KB85
theorem forced_85 : ¬TargetSums.Avoidable 85 3 := KG85At85.result
end KB85


theorem TargetSums.composite_85 : TargetSums.composite_85.Statement := KB85.forced_85
