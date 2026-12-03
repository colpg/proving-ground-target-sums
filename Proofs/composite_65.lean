import TargetSums.Statements

namespace KS65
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
end KS65

namespace KS65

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

end KS65

namespace KS65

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
end KS65

namespace KG65At65
open KS65
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 65 0x1ffffffffffffefb0 0x3fffffe0000000000 0x20000000000000000 0x20000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x3840e4010291404c79a2c286853811011323841f207d0151464720283c40e1a50b0a0e50788123852008147960a8071c2440a9c284cb922858898 0 (by decide +kernel) 65
private theorem h1 : ¬Fits 65 0x1ffffffffffffefb0 0x3ffe0000000000000 0x20020000000000000 0x20000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x32407123c607941e348183278b9c2a24f202e547131e7c7a02c74919261ce143258a09083c911284040a40688141e3c4101e1ca1f2620f0e3c54e0a405c68f3c448102e4c48d1e4cc910e5c91a1234f953280b0e264c69228388920e6448e2a8050b 0 (by decide +kernel) 65
private theorem h2 : ¬Fits 65 0x1ffffffffffffffb0 0x3ffe0000000000000 0x20000000000000000 0x20000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 65 0x1f7ffffffffffff80 0x3fffc000000000000 0x20800000000000000 0x20000000000000040 := by
  exact walk_sound 58 _ _ _ _ 0x16344078f2230591362c691265088b0e40a962054d0f1c50b900e4cba01428b8a347468826705912238a20146071d0e64b0f28709971644f0d203c69f1c2c89d1840b191644d1734604191a5c909 0 (by decide +kernel) 65
private theorem h4 : ¬Fits 65 0x1f7ffffffffffff80 0x3ffc0000000000000 0x22880000000000000 0x20000000000000040 := by
  exact walk_sound 58 _ _ _ _ 0x3891b2448497243c80e0e4889b2634b1f202c7923a4840d2a78887267c789324869a3e5858a 0 (by decide +kernel) 65
private theorem h5 : ¬Fits 65 0x1f7ffffffffffff80 0x3ffc0000000000000 0x20800000000000000 0x22000000000000044 := by
  exact walk_sound 58 _ _ _ _ 0x103e748881c7060a1e406092a3c40f368060e366450b3648593282c5142e28997142c4142e28820142081d3880a92182c99938806892a70f8926504131c5480a2a80e9b2e4051120647081e587942660607 0 (by decide +kernel) 65
private theorem h6 : ¬Fits 65 0x1f7ffffffffffff90 0x3ffc0000000000000 0x20800000000000000 0x20000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 65 0x1f7ffffffffffff90 0x3f800000000000000 0x21840000000000000 0x20000000000000040 := by
  exact walk_sound 59 _ _ _ _ 0x1d1c28516182481a127090a1044d0a244c41138284871c6060a3c34a9b0e6cb9620746101a344092040c0c1048e8d0e4cd182444e0f28806963e30391304c4991834a921034a901e3899b302820b 0 (by decide +kernel) 65
private theorem h8 : ¬Fits 65 0x1e7ffffffffffff80 0x3ff80000000000000 0x20800000000000020 0x21000000000000042 := by
  exact walk_sound 57 _ _ _ _ 0x78d9f242088d101c90e3a5871e3a3441c2a3899e18203993c4900f126ca8e264c7883840a9a3c30a9016203923438f8e203c80d2230898202c494248068f205081c1e2439a0e8070a 0 (by decide +kernel) 65
private theorem h9 : ¬Fits 65 0x1e7ffffffffffff80 0x3f800000000000000 0x22880000000000022 0x21000000000000042 := by
  exact walk_sound 57 _ _ _ _ 0x7c5900e7070d201c4082640e081c2458f184c6923a80f941e5048e3230813104d00c0e4cf9d223cb122e4458a 0 (by decide +kernel) 65
private theorem h10 : ¬Fits 65 0x1e7ffffffffffff80 0x3f800000000000000 0x20800000000000020 0x23100000000000046 := by
  exact walk_sound 57 _ _ _ _ 0x9203c448121a3ca082a38407187898b2a4079d16284121c445172a684073c4068e403441f1e2c988284500c0e3cf923440509 0 (by decide +kernel) 65
private theorem h11 : ¬Fits 65 0x1e7ffffffffffff90 0x3f800000000000000 0x20800000000000020 0x21000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 65 0x1f7ffffffffffff90 0x3f800000000000000 0x20800000000000000 0x21000000000000042 := by
  apply split (p:=60) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 65 0x1f7ffffffffffffb0 0x3f800000000000000 0x20800000000000000 0x20000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 65 0x1ffffffffffffffb0 0x3f800000000000000 0x20800000000000000 0x20000000000000000 := by
  apply split (p:=59) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 65 0x1fffffffffffffff0 0x3f800000000000000 0x20000000000000000 0x20000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 65 0x1bfffffffffffff60 0x3fff8000000000000 0x24000000000000000 0x20000000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x343c6942a2899e3c4028f284430d1454b20184478c1c504882674890106889712645142054f181c2870d206898a10150172478794326cb0b 0 (by decide +kernel) 65
private theorem h17 : ¬Fits 65 0x1bfffffffffffff60 0x3fc00000000000000 0x24480000000000000 0x20000000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x123c707921838d8c124078d227048a1c44f89164ce8b1420c951844e0d303c7101e34d9d4040809147c88a2674609105460e3e3488e163c88d362c40f263501f182829a143c9101644d9f1420a111e30a1e3a202952e78515383cf92185050d145c6901244d1d205100f2e6ca0d225458b3038f051248f8f306c7993c30506 0 (by decide +kernel) 65
private theorem h18 : ¬Fits 65 0x1bfffffffffffff60 0x3fc00000000000000 0x24000000000000000 0x20400000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x285c99d383c88e228070d36546122a2ca181c38e8c162079d264080c2e345133c74d1124284102820a103a28595163c88a3e4ce0c1264d9f2228711206c68a1e5c78b1240f0d2c48e1b264049b183c9a01c244173c4059210307131a3c592106500c121471e3a8091b1a30813346d00c126488b1e8048d205060e1c24d201a20493185cc8f103488a1a50c0e204c7942c2c286 0 (by decide +kernel) 65
private theorem h19 : ¬Fits 65 0x1bfffffffffffffe0 0x3fc00000000000000 0x24000000000000000 0x20000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 65 0x1bfffffffffffff60 0x3c780000000000000 0x26400000000000000 0x20000000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x304cd1c2034594123c70c108070b262491a402c4063e447181a2c7931870b8e228088c123880c3070586222ca08368068a3060d103a48413202080e3a206093838613143c819402c418223081c1434a15107099b1e2490c1e485131e70689283488828784091e7c8123224b9e4030305 0 (by decide +kernel) 65
private theorem h21 : ¬Fits 65 0x1bfffffffffffff60 0x3c000000000000000 0x264c8000000000000 0x20000000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x34d931044908123c908267c4091440491386490520784931280e903218a162a54c063a644a00a4c810343070b 0 (by decide +kernel) 65
private theorem h22 : ¬Fits 65 0x1bfffffffffffff60 0x3c000000000000000 0x26400000000000000 0x20400000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x80a20242479024349162024f111248892122059b222490a2a24f0a265c68c0c4c9972254588285c5163c305953c2c7192048d0a103048a2e3489e1e2099e2058f0c1a30c0d1c2c305 0 (by decide +kernel) 65
private theorem h23 : ¬Fits 65 0x1bfffffffffffffe0 0x3c000000000000000 0x26400000000000000 0x20000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 65 0x1bfffffffffffffc0 0x3de00000000000000 0x24000000000000000 0x22000000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x1a44c1c167890a2840506285c9891870e111c288921624d101c40615187850a303449c1e3871e162882018243181e3879114189183c304873a484911a7460b142478f1840f0e3a24506342c714182c30b243cc8d0c24d9d167ca8d1e48494403830a18450091658e8b142c794124cd8d144490a1e64b8b0c1c70d1e3088e401c597202c79c12307961840e0d12189113c54508 0 (by decide +kernel) 65
private theorem h25 : ¬Fits 65 0x1bfffffffffffffc0 0x3c000000000000000 0x25200000000000000 0x22000000000000008 := by
  exact walk_sound 59 _ _ _ _ 0x3680f112024e16182859118509091418b0f1c4c88a0c3448f2a80506161c50f1c3850b1818a942860f10144c9a0181c48d3e40511185868a167080c222c914403c507403851024303903c38a9a141c59a224838f4030516224498c1848920222c308 0 (by decide +kernel) 65
private theorem h26 : ¬Fits 65 0x1bfffffffffffffc0 0x3c000000000000000 0x24000000000000000 0x23100000000000008 := by
  exact walk_sound 59 _ _ _ _ 0xa873880f091438a0b1c5450a2824618182c89616287931440d0c0e24e951630f0f148080b226c58c0e20f1c3e809131424d111a4c7091420d94145478c164470b3a38f2012203982870f15144c712142038d1c3c5a02a3478c1a20c0c1a3ce0c1040b1c1828992388041b1c1c486 0 (by decide +kernel) 65
private theorem h27 : ¬Fits 65 0x1bfffffffffffffe0 0x3c000000000000000 0x24000000000000000 0x22000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 65 0x1bffffffffffffff0 0x3c000000000000000 0x24000000000000000 0x20000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 65 0x1fffffffffffffff0 0x3c000000000000000 0x24000000000000000 0x20000000000000000 := by
  apply split (p:=62) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 65 0x1fffffffffffffff8 0x3c000000000000000 0x20000000000000000 0x20000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h31 : ¬Fits 65 0x1ffffffffffffffc0 0x37fb0000000000000 0x28000000000000000 0x20000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x1a64f203e74b8d3a4cb0c1a6501f2260f100c4091b2624c181e48f8d1a48a150c38996162098f0e2c41c324049e3a6c8981c44e8b26484953c189111270f092a44987182c39b3a40c0d3648710321c9952e2ce962a6ca0a 0 (by decide +kernel) 65
private theorem h32 : ¬Fits 65 0x1ffffffffffffffc0 0x37600000000000000 0x29400000000000000 0x20000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0xc8e1a3cf101444d8f226858a1268f8c242c99c1c243132a6c50b287090e0c48e1a22587092838694242c89c182441d1c34a8c1a3d00c124c99022806193e3431f3c44611383c511403889c16189192860b0c3a34407 0 (by decide +kernel) 65
private theorem h33 : ¬Fits 65 0x1ffffffffffffffc0 0x37600000000000000 0x28000000000000000 0x21000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x408963c7480a2440607205488c165c60e2c4c4953e34586382ca1f243051a1a3c9941e2859814386062644512322c98c227c60920407183e3860f323459a32506122c2471522305181c2491e1e306991e50e8f38305072e4c510241cb9d1c24d9218685123230d1f0c34a113e58588 0 (by decide +kernel) 65
private theorem h34 : ¬Fits 65 0x1ffffffffffffffe0 0x37600000000000000 0x28000000000000000 0x20000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 65 0x1dfffffffffffffa0 0x36d80000000000000 0x2a800000000000000 0x20000000000000010 := by
  exact walk_sound 59 _ _ _ _ 0x1b3c74d121c30f8b144878b124ca8f2e5c5891448a0b247c60a1030f941e40f09166468c227860e263ca20202028f1c30f0f1854b051050d971a4858a347098e2268b8d12449881e7c70926309102674e090a6098d3064691264471620249982c48587 0 (by decide +kernel) 65
private theorem h36 : ¬Fits 65 0x1dfffffffffffffa0 0x36000000000000000 0x2aaa0000000000000 0x20000000000000010 := by
  exact walk_sound 59 _ _ _ _ 0x7488c24507091a5050e34286073a5048f3a386143c4ca0b201c2981e344991e7868c14345932e149093444f1f1a7428b3274b8b2270b9a28407980a6ca0b2654a0930745163e283972a4c9191424608 0 (by decide +kernel) 65
private theorem h37 : ¬Fits 65 0x1dfffffffffffffa0 0x36000000000000000 0x2a800000000000000 0x20800000000000010 := by
  exact walk_sound 59 _ _ _ _ 0x10201c2c7121030e95104c9081470a0b2648508127498c263860a22384933a2c508287c90f102ca201c34c9816243972668793142080f144cc8d185c5173e286181a2058912586933a384113e787961234f881430898123cf1122305112234a8f103ce98122c385 0 (by decide +kernel) 65
private theorem h38 : ¬Fits 65 0x1dfffffffffffffe0 0x36000000000000000 0x2a800000000000000 0x20000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 65 0x1ffffffffffffffe0 0x36000000000000000 0x2a800000000000000 0x20000000000000000 := by
  apply split (p:=61) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 65 0x1dfffffffffffff80 0x37fec000000000000 0x28000000000000014 0x22000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x226ce93303879b2030792284471e1820695324841b266490e1638a0d2c34b9e1030e902e489952c54a0a 0 (by decide +kernel) 65
private theorem h41 : ¬Fits 65 0x1dfffffffffffff80 0x37b00000000000000 0x28a00000000000014 0x22000000000000000 := by
  exact walk_sound 58 _ _ _ _ 0xc12164c69d16248173c2499540746952830a9d1a4899e202890b1a5070e247cf0b0e7490c222c687224850c22649073438488 0 (by decide +kernel) 65
private theorem h42 : ¬Fits 65 0x1dfffffffffffff80 0x37b00000000000000 0x28000000000000014 0x22880000000000000 := by
  exact walk_sound 58 _ _ _ _ 0x4ce192630f92105059b1e2ca8f16203973c6901524705873448513144468d2830e8a0e4490d1c7460a24785871054e8d2454512203cc1418546963c28409 0 (by decide +kernel) 65
private theorem h43 : ¬Fits 65 0x1dfffffffffffffc0 0x37b00000000000000 0x28000000000000014 0x22000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 65 0x1dfffffffffffffc0 0x36000000000000000 0x29400000000000014 0x22000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x80a8e2840697164c888128078e2c30a91122051d242c89312288911238e8b14203191c3481224283131a5460b124851e1a4cf1b3e44f111a2491e26308953280609106cc1c223500b122888f242490e3c3c5083844513262858f26309162e2c41122308a016206141640f0c1458a1d2424307 0 (by decide +kernel) 65
private theorem h45 : ¬Fits 65 0x1dfffffffffffffc0 0x36000000000000000 0x28000000000000014 0x23100000000000000 := by
  exact walk_sound 59 _ _ _ _ 0xb2630c0c326c78a1a3cd0c163c90b244060e3a54591243c51e2634b8a1c1c40f2a34991141c7931668e9e383c70a1018b0e1a3088b105480c1450798142c7141644f8b40185122e4451a1e20389 0 (by decide +kernel) 65
private theorem h46 : ¬Fits 65 0x1dfffffffffffffe0 0x36000000000000000 0x28000000000000014 0x22000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 65 0x1ffffffffffffffe0 0x36000000000000000 0x28000000000000000 0x22000000000000000 := by
  apply split (p:=61) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h48 : ¬Fits 65 0x1fffffffffffffff0 0x36000000000000000 0x28000000000000000 0x20000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 65 0x1efffffffffffff90 0x31c60000000000000 0x2d000000000000000 0x20000000000000020 := by
  exact walk_sound 59 _ _ _ _ 0x44d90143c98a125050f248058910288141040d0d167cb881e7858c2a285914020d8d1210e9f1a2c418242cf9614249082678594382848c364c9911c48c1d1220a93246068e2a6c4903438587 0 (by decide +kernel) 65
private theorem h50 : ¬Fits 65 0x1efffffffffffff90 0x31800000000000000 0x2db40000000000000 0x20000000000000020 := by
  exact walk_sound 59 _ _ _ _ 0x3e6c60e085098d322c88c08248100854d8e127858a223488c26749143e48811363058a0e4c894161c99d0e30c1b186c911363d0131a40c943e64a0e1e40396221c5112c34a8e2e7c696402c488 0 (by decide +kernel) 65
private theorem h51 : ¬Fits 65 0x1efffffffffffff90 0x31800000000000000 0x2d000000000000000 0x20800000000000020 := by
  exact walk_sound 59 _ _ _ _ 0xc3a70f93103c694165048e32407153e3039236349881c24792183d00910449092878d880e28a1d3e6090b2a5048e243050f3e3850e2e30509204c51736285882c6cc9226344942420999302450f1a28b8e1030e901a408081458a1d242c384 0 (by decide +kernel) 65
private theorem h52 : ¬Fits 65 0x1efffffffffffffd0 0x31800000000000000 0x2d000000000000000 0x20000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 65 0x1ffffffffffffffd0 0x31800000000000000 0x2d000000000000000 0x20000000000000000 := by
  apply split (p:=60) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 65 0x1ffffffffffffff50 0x30600000000000000 0x2d680000000000000 0x20000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x1a24486102854791124ce092e510192270e9f3a4852020349911c1089a1a28a9f1844d0d1480a1d141030e2678f9120787911e2c8041c60fa03c28488 0 (by decide +kernel) 65
private theorem h55 : ¬Fits 65 0x1ffffffffffffff50 0x30000000000000000 0x2d7ad000000000000 0x20000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x3cd903e2c20a3024a0f146ca0b287c8901a30b152228b1b165c88d2a407941680f1b347c41d3874f8b0c205182e2430d1840d142c48c182e6c78e 0 (by decide +kernel) 65
private theorem h56 : ¬Fits 65 0x1ffffffffffffff50 0x30000000000000000 0x2d680000000000000 0x20400000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x3048c913e3c48b3c44a1e1a3079e1854c88182cc901c4859c183c9892a7c5880828c90344478e14807882044e932e2c6123050d911c2c6201a4d00d0828486 0 (by decide +kernel) 65
private theorem h57 : ¬Fits 65 0x1ffffffffffffffd0 0x30000000000000000 0x2d680000000000000 0x20000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 65 0x1efffffffffffffc0 0x30000000000000030 0x2fd00000000000000 0x21000000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x1e8099e281c6941c3078d1078a0e2a44e0b147098d242c81c187878c38485882a785992038d0a1a6c99c1a40d9d16203892a386121034e8e1248997382c814244841d243489c403058a3454611402069f2870a8f2c3c8123430589167478e384070f202841320706882e405a01424386 0 (by decide +kernel) 65
private theorem h59 : ¬Fits 65 0x1efffffffffffffc0 0x30000000000000030 0x2d000000000000000 0x23100000000000000 := by
  exact walk_sound 59 _ _ _ _ 0x191664a9a224460a406860f2640c8b0e2069b2428811182ca913444a9e385c7141c1c50d10787883a48587224071e1e80f071028d10185c60a1644b132020a1d1a1c309 0 (by decide +kernel) 65
private theorem h60 : ¬Fits 65 0x1efffffffffffffd0 0x30000000000000030 0x2d000000000000000 0x21000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 65 0x1ffffffffffffffd0 0x30000000000000000 0x2d000000000000000 0x21000000000000000 := by
  apply split (p:=60) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h62 : ¬Fits 65 0x1fffffffffffffff0 0x30000000000000000 0x2d000000000000000 0x20000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 65 0x1ffffffffffffffc0 0x33980000000000000 0x28000000000000000 0x24000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x6470a3c445892e307902c38588343c5923234511224851d20243993478d92264848a242488b2850d0c142079d1c58f90202051d262c898143049a1e289991634c10164d00d101cc961a58d8e1050a20141ce8f184450e0e34b0a2660f0b1048e11143100d3a40486 0 (by decide +kernel) 65
private theorem h64 : ¬Fits 65 0x1ffffffffffffffc0 0x33000000000000000 0x29400000000000000 0x24000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x1f3a447083628711102cf91144471e1620d1518450081624c95183c98c1048988267cf09207468a0c30e901a58886286c608167ca0e38345142438f9c1834614102ca8d1c3888a30509171818589345451814346113844513402c3091c2ca1f1c444911a5478a185088b2438486268089d4034407 0 (by decide +kernel) 65
private theorem h65 : ¬Fits 65 0x1ffffffffffffffc0 0x33000000000000000 0x28000000000000000 0x25200000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x64c122450b1b2430a892e4888f32246061c64510363848b3e48a861238a8d247830b1468a8c1e305892864d941e64b0b267070c141cc0e1a30690143860a1e5c7090e4469a202c90d241c81a1670f871248b172828308 0 (by decide +kernel) 65
private theorem h66 : ¬Fits 65 0x1ffffffffffffffe0 0x33000000000000000 0x28000000000000000 0x24000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 65 0x1ffffffffffffffa0 0x30c00000000000000 0x2a800000000000000 0x24000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x12407080e3e485893c4c490383859f222891b3c2c4883a4460f1e344982030510202498d2050e9a14202952a2cb111e3071d1a40d051628a91344451d34788921838d1416486112c390163c7c589108080c244828a2e3471224347173e2459b2428911122c712145470b121491c3c3848f2228e914074f113e34407 0 (by decide +kernel) 65
private theorem h68 : ¬Fits 65 0x1ffffffffffffffa0 0x30000000000000000 0x2aaa0000000000000 0x24000000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x343c60e263058f2630c14342848f3244c991638a162e58b181e6ca89284c40a1844f0c3a7c98b1a7070d246c50c105c98d223c70a264c51f1824287 0 (by decide +kernel) 65
private theorem h69 : ¬Fits 65 0x1ffffffffffffffa0 0x30000000000000000 0x2a800000000000000 0x24900000000000000 := by
  exact walk_sound 60 _ _ _ _ 0x2868f1f2430d99185048d2c3869020384941c5468a0e4cf0f1c3049f242c80b3c28487106870b284849322345132248590303ce0b2224405 0 (by decide +kernel) 65
private theorem h70 : ¬Fits 65 0x1ffffffffffffffe0 0x30000000000000000 0x2a800000000000000 0x24000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 65 0x1ffffffffffffffe0 0x30000000000000000 0x28000000000000000 0x26400000000000000 := by
  exact walk_sound 61 _ _ _ _ 0x112c4caa03c58a93104c98c346c9142c7c6152e2cb95286099616247a02624a8c122c992165c80d362c488146499c1e48a0a1244b911440e103a28488384079b363c70f3840a9e3248598262860e3c68e1b143880b126cf911254f0b14144063c40809283ca0f1c408891618a892038c8b1a3c80b2264b890c2079f2634a903a3458c3c4450f3c344901c2c920186900d1058610184068926485123478488205cb1e1618287 0 (by decide +kernel) 65
private theorem h72 : ¬Fits 65 0x1fffffffffffffff0 0x30000000000000000 0x28000000000000000 0x24000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 65 0x1fffffffffffffff8 0x30000000000000000 0x28000000000000000 0x20000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 65 0x1fffffffffffffffc 0x30000000000000000 0x20000000000000000 0x20000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h75 : ¬Fits 65 0x1fffffffffffffffe 0x20000000000000000 0x20000000000000000 0x20000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 65 3 := initial h75
end KG65At65

namespace KB65
theorem forced_65 : ¬TargetSums.Avoidable 65 3 := KG65At65.result
end KB65


theorem TargetSums.composite_65 : TargetSums.composite_65.Statement := KB65.forced_65
