import TargetSums.Statements

namespace KS135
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
end KS135

namespace KS135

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

end KS135

namespace KS135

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
end KS135

namespace KG135At45
open KS135
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 45 0x1fffffffffb0 0x3ffe00000000 0x200000000000 0x200000000000 := by
  exact walk_sound 41 _ _ _ _ 0x80f08387151a5040f265488d1c4820e2a3c6940e348941c4040a203c4942a3c8100854a0d1254787284838f26145091a3ca160e2448d1a2070a1434a942848493082080822585921a20705101c589283c488264820a141438822344082434284142c78b14383882258a8c 0 (by decide +kernel) 45
private theorem h1 : ¬Fits 45 0x1f7fffffff90 0x3ffc00000000 0x208000000000 0x200000000040 := by
  exact walk_sound 39 _ _ _ _ 0x20585111e2ca8b1a2c4102c3c6891a44711144468a1c3c6071a2480f1a549082c1c795162838b1a50991203858e1a5840e1454a161e207871a3c896182c81210289112c54484 0 (by decide +kernel) 45
private theorem h2 : ¬Fits 45 0x1f7fffffff90 0x3f8000000000 0x218400000000 0x200000000040 := by
  exact walk_sound 39 _ _ _ _ 0x30989122840a1028487102470d261c7890e304120844809184cb070e5090f1820a89223820b 0 (by decide +kernel) 45
private theorem h3 : ¬Fits 45 0x1f7fffffff90 0x3f8000000000 0x208000000000 0x210000000042 := by
  exact walk_sound 39 _ _ _ _ 0x4c78d182c7142c20515101c60e10303922a284921c207091c58a87284c788181c98f2c2c50d2440a911a303941a3c48d0e4058f28305891a1c8092c38504 0 (by decide +kernel) 45
private theorem h4 : ¬Fits 45 0x1f7fffffffb0 0x3f8000000000 0x208000000000 0x200000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 45 0x1fffffffffb0 0x3f8000000000 0x208000000000 0x200000000000 := by
  apply split (p:=39) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 45 0x1ffffffffff0 0x3f8000000000 0x200000000000 0x200000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 45 0x1bffffffffe0 0x3fc000000000 0x240000000000 0x200000000008 := by
  exact walk_sound 40 _ _ _ _ 0x91e14a132c2c60b101498f1a28a8d103060b1e20a9218246912a3078e12549911c384882a5460c2848485105468c1c48609204068c204440f2638a0b0a18a89203048a1658508224c711205850f122058f2c5078e202828c1a20613101450d2450689163099612347901a5850620285100a3030f18504880a40888104c70a10443110c4040e1244b151e4870d0c404132a50587 0 (by decide +kernel) 45
private theorem h8 : ¬Fits 45 0x1bffffffffe0 0x3c0000000000 0x264000000000 0x200000000008 := by
  exact walk_sound 40 _ _ _ _ 0x1612285081648b151230315162060b2a546091e5088e16182881e204931a58a8a0a2048822284942230a931854888243858e2a245880c34a931824788183450b2a404151e3048a1e208101a44b091e3448e20247911818287 0 (by decide +kernel) 45
private theorem h9 : ¬Fits 45 0x1bffffffffe0 0x3c0000000000 0x240000000000 0x220000000008 := by
  exact walk_sound 40 _ _ _ _ 0x58a282850b2854b15141c509223050c0e2080c123058a103460c2a2038c282868d16344111444b071218896282c60a0c3448b0e4860c1e58a8a0e24691142c691141ca0a163c78a204458610307102448589164458914304862828615121c90b142c90a0c50816242488e142cb0a123850d1618387184858d1e404862c28405 0 (by decide +kernel) 45
private theorem h10 : ¬Fits 45 0x1bfffffffff0 0x3c0000000000 0x240000000000 0x200000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 45 0x1ffffffffff0 0x3c0000000000 0x240000000000 0x200000000000 := by
  apply split (p:=42) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 45 0x1ffffffffff8 0x3c0000000000 0x200000000000 0x200000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h13 : ¬Fits 45 0x1fffffffffe0 0x376000000000 0x280000000000 0x200000000000 := by
  exact walk_sound 41 _ _ _ _ 0x80e243449516185152038615124848c185048c142478c2a2838a1e387951a58588222c6891638486144489320544881a5448d2c4830f1e287941640b080e3c596265468b20183891e3c69116205871a4498e2a1c90f2c506090e38909283c68f2a58505 0 (by decide +kernel) 45
private theorem h14 : ¬Fits 45 0x1fffffffffe0 0x360000000000 0x2a8000000000 0x200000000000 := by
  exact walk_sound 41 _ _ _ _ 0x162428613142048c1a3070a105050b18445890e585081a545891c4c68c2050996161c28c162480e181c70f182480e2a1c289124428c16244931624a94203c70928544872054608145060a1850508263c5912a38896101461414406941a2460a104c4851c4488c242c386 0 (by decide +kernel) 45
private theorem h15 : ¬Fits 45 0x1fffffffffe0 0x360000000000 0x280000000000 0x220000000000 := by
  exact walk_sound 41 _ _ _ _ 0x407224c60b1838a0f143478710408132820313162840b26403892c4848e182c40a282c50b1c28406283068c2c2470a2648b0f1834609104458a20445081e2858c202c40c1620616121838d263c38f2a406130e40507102c80f2820494123478e2c4c893182858b0e2c88c1e58488123470718206942a3c90c1a444902828305 0 (by decide +kernel) 45
private theorem h16 : ¬Fits 45 0x1ffffffffff0 0x360000000000 0x280000000000 0x200000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 45 0x1fffffffffd0 0x318000000000 0x2d0000000000 0x200000000000 := by
  exact walk_sound 41 _ _ _ _ 0x72450a931c5448c1a20b07142cb151a2860924445881c3448b222450e1834b0b0e1071026507141424990162838d1c4cb09184c90b20288961c34796122050b12488891034a961858a0908249112a3850a265469618389081a3c910282c386 0 (by decide +kernel) 45
private theorem h18 : ¬Fits 45 0x1fffffffffd0 0x300000000000 0x2d6800000000 0x200000000000 := by
  exact walk_sound 41 _ _ _ _ 0x34b111234615182c9911a105081c3480d242858d282ca8e1628486104c406182421226402111a44404223ca86164020c2418204184078e18489090c10a0f202c50c14349840c483111c409121424407 0 (by decide +kernel) 45
private theorem h19 : ¬Fits 45 0x1fffffffffd0 0x300000000000 0x2d0000000000 0x210000000000 := by
  exact walk_sound 41 _ _ _ _ 0x3c71318306081a2860b141c512101ca0b162050d2c1c30914585881c445131620b0d242c3891e2078924348962240a09264068c16289081a48b0a202c48c1628716121c304 0 (by decide +kernel) 45
private theorem h20 : ¬Fits 45 0x1ffffffffff0 0x300000000000 0x2d0000000000 0x200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 45 0x1fffffffffe0 0x330000000000 0x280000000000 0x240000000000 := by
  exact walk_sound 41 _ _ _ _ 0x243102a4868a1228309202c4941a3858a2a2cb0e244878c141c68e161c58c222488a0c204152850795102c48a1420412142430d102c414262c9161a18589204860b241848e122860d204840716545881628594121ca0d1434b0a1034a8c1234614101c70a0e2c511202c40a26584112824305 0 (by decide +kernel) 45
private theorem h22 : ¬Fits 45 0x1fffffffffe0 0x300000000000 0x2a8000000000 0x240000000000 := by
  exact walk_sound 41 _ _ _ _ 0xc1640b0b141c78a122cb14121c412162860a2c244051e2858c242848e164068d1430994243040a1a2c68a12143912058989163c58910486891428b10101468b185058a1c38a8f2838b1512206092a2c70d263828a2c20386 0 (by decide +kernel) 45
private theorem h23 : ¬Fits 45 0x1fffffffffe0 0x300000000000 0x280000000000 0x264000000000 := by
  exact walk_sound 41 _ _ _ _ 0x1850b090c34294244ca8c2c54b0b125070c16485921220515242478d26244142c386101834b161e2448b1414406164c78b0c4068b28243082a38b0b2450689185040e124c4141618287 0 (by decide +kernel) 45
private theorem h24 : ¬Fits 45 0x1ffffffffff0 0x300000000000 0x280000000000 0x240000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 45 0x1ffffffffff8 0x300000000000 0x280000000000 0x200000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 45 0x1ffffffffffc 0x300000000000 0x200000000000 0x200000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 45 0x1ffffffffffe 0x200000000000 0x200000000000 0x200000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 45 3 := initial h27
end KG135At45

namespace KB135
theorem forced_45 : ¬TargetSums.Avoidable 45 3 := KG135At45.result
end KB135


theorem TargetSums.composite_135 : TargetSums.composite_135.Statement := TargetSums.forced_multiple 3 (by decide) KB135.forced_45
