import TargetSums.Statements

namespace KS80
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
end KS80

namespace KS80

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

end KS80

namespace KS80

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
end KS80

namespace KG80At80
open KS80
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 80 0xffffffffffffffffefb0 0x1ffffff00000000000000 0x100000000000000000000 0x100000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x8a7269491f4e54f233450414483888d3674d110a28d222854e243a4d2962234989269471026987081e14a124c9c812269448a2820e9f42389a51c7851228388164c88b92123cc842e24e050e485841c2c38d12702274295018 0 (by decide +kernel) 80
private theorem h1 : ¬Fits 80 0xffefffffffffffffe7b0 0x1fffffe00000000000000 0x100100000000000000000 0x100000000000000001000 := by
  exact walk_sound 73 _ _ _ _ 0x1a3cd1b449c8972440a9f2624d1a4c40a1c404839c1c4821a4c9081b2624fa52c4c3a04e74f0d26509973c493890a3839a3c847271068a8a 0 (by decide +kernel) 80
private theorem h2 : ¬Fits 80 0xffefffffffffffffe7b0 0x1fff00000000000000000 0x100300200000000000000 0x100000000000000001000 := by
  exact walk_sound 73 _ _ _ _ 0x242a4ca8e2a50ea81e34d961268c161488a18423481934490912860d894090517 0 (by decide +kernel) 80
private theorem h3 : ¬Fits 80 0xffefffffffffffffe7b0 0x1fff00000000000000000 0x100100000000000000000 0x100200000000000001002 := by
  exact walk_sound 73 _ _ _ _ 0x1a4880c142444b8f2c3c70d2679226369ca891c50e150e4d298446d1a3325d09040904231c84c164644c921c14f9544987851e7c9840e793953e44f141241091324c38f424840a 0 (by decide +kernel) 80
private theorem h4 : ¬Fits 80 0xffefffffffffffffefb0 0x1fff00000000000000000 0x100100000000000000000 0x100000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 80 0xffffffffffffffffefb0 0x1fff00000000000000000 0x100100000000000000000 0x100000000000000000000 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 80 0xffffffffffffffffffb0 0x1fff00000000000000000 0x100000000000000000000 0x100000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 80 0xfbfffffffffffffffd80 0x1ffffff00000000000000 0x104000000000000000000 0x100000000000000000040 := by
  exact walk_sound 72 _ _ _ _ 0xe7071710753a3283d3203028d8b3a74e973c7088c3850b1a147531c402878b4e6079b42345204e34a1b424071e489d312 0 (by decide +kernel) 80
private theorem h8 : ¬Fits 80 0xfbfffffffffffffffd80 0x1fffe0000000000000000 0x104820000000000000000 0x100000000000000000040 := by
  exact walk_sound 72 _ _ _ _ 0x4a1cb0d3268d90228cb0e3c7458d408cc153858b1f3820b1d2e44d932e9070f 0 (by decide +kernel) 80
private theorem h9 : ¬Fits 80 0xfbfffffffffffffffd80 0x1fffe0000000000000000 0x104000000000000000000 0x100800000000000000040 := by
  exact walk_sound 72 _ _ _ _ 0x3054d1a302c797245c5203a30c271e6d18a16349961a68f11161cd971e5501f4e7098b1a48c92145cea13a9878e2658517464039b2e40e872e8498a2050c150e44b98286c688 0 (by decide +kernel) 80
private theorem h10 : ¬Fits 80 0xfbffffffffffffffff80 0x1fffe0000000000000000 0x104000000000000000000 0x100000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 80 0xfbffffffffffffffff80 0x1ffe00000000000000000 0x114400000000000000000 0x100000000000000000040 := by
  exact walk_sound 73 _ _ _ _ 0x13121c91191104cb0c32906883e504a0204899d50247072c4c4912a208144420399468cc8e345871c284059f2238d121c24a93268460e1060a1520751910e6c895228ca8f1c8091a405858a 0 (by decide +kernel) 80
private theorem h12 : ¬Fits 80 0xfbffffffffffffffff80 0x1ffe00000000000000000 0x104000000000000000000 0x110000000000000000044 := by
  exact walk_sound 73 _ _ _ _ 0x485214a38997106c81f28351971a21313105860a1450b0d2c8880c1250b0934547882a604994a246183478a0a16986171c2d09a1e64f8f1629094225468c145c68c308460a1621194186060d1450c0c287c78a105078d2898c102a6040d3e4860b2430a1a204890b3678a0d12988122c58a08289c80a343891c244051a287890e1040b144e60607 0 (by decide +kernel) 80
private theorem h13 : ¬Fits 80 0xfbffffffffffffffff90 0x1ffe00000000000000000 0x104000000000000000000 0x100000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 80 0xf3fffffffffffffff790 0x1fc3f8000000000000000 0x10c200000000000000000 0x100000000000000000060 := by
  exact walk_sound 72 _ _ _ _ 0x2894d90305851640384092c545134a30417304908e1264e201a1cf912050c0c0e646913a644144c288a7141c922226518a103d215208070d205891f1a303991850c96181cca61c248972e9490846513142a68d951e30b974c384994e50504 0 (by decide +kernel) 80
private theorem h15 : ¬Fits 80 0xf3fffffffffffffff790 0x1fc000000000000000000 0x10c218400000000000000 0x100000000000000000060 := by
  exact walk_sound 72 _ _ _ _ 0x12931c6061848386a03a68ca02a692a02484d8d26648a4329cb10 0 (by decide +kernel) 80
private theorem h16 : ¬Fits 80 0xf3fffffffffffffff790 0x1fc000000000000000000 0x10c200000000000000000 0x100200000000000000060 := by
  exact walk_sound 72 _ _ _ _ 0x26467c90e146079232304a52034c092c4921118284242e3cc0a285898f104d29034946a31028487 0 (by decide +kernel) 80
private theorem h17 : ¬Fits 80 0xf3ffffffffffffffff90 0x1fc000000000000000000 0x10c200000000000000000 0x100000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 80 0xfbffffffffffffffff90 0x1fc000000000000000000 0x10c200000000000000000 0x100000000000000000040 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 80 0xf3ffffffffffffffff80 0x1ffc00000000000000000 0x104000000000000000020 0x108000000000000000042 := by
  exact walk_sound 72 _ _ _ _ 0x1d3881116189ca883248c0b101ce9830906881c90a8e38588a61c344152e38da51a6d00e18203a5302cf1e321ca96169d09d4e1c7891694b8e2858a0f1054a941ea0c133e3859648307082c4071648405880ea088b247098e2a991a55064a0b1e7090d2e586164c40589164ca8c3648e131034aa64a7c914204130f1254d97347070a 0 (by decide +kernel) 80
private theorem h20 : ¬Fits 80 0xf3ffffffffffffffff80 0x1fc000000000000000000 0x114400000000000000022 0x108000000000000000042 := by
  exact walk_sound 72 _ _ _ _ 0x11a742352a72e2c38b48646992a2c3883c3091b3630411384cb2518207091690e8c323119210350212664f94322c7a3506459b46a05891c84b10265c708425cc082a8080c0e8888e245460f2a5cb102c48821484458a 0 (by decide +kernel) 80
private theorem h21 : ¬Fits 80 0xf3ffffffffffffffff80 0x1fc000000000000000000 0x104000000000000000020 0x118800000000000000046 := by
  exact walk_sound 72 _ _ _ _ 0x234c9c723263d0970e98d0a1648c8e30408080e35192204cc8a1064a0b2a9c9080e312181a6898d1654b0a2a8450e102ca18185538f146d31230853a6424c88c101ce981e6498b1a48987247098d107d1131c64596249070c1050a97165520b181caa72674b1248306a14e40509 0 (by decide +kernel) 80
private theorem h22 : ¬Fits 80 0xf3ffffffffffffffff90 0x1fc000000000000000000 0x104000000000000000020 0x108000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 80 0xfbffffffffffffffff90 0x1fc000000000000000000 0x104000000000000000000 0x108000000000000000042 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h24 : ¬Fits 80 0xfbffffffffffffffffb0 0x1fc000000000000000000 0x104000000000000000000 0x100000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 80 0xffffffffffffffffffb0 0x1fc000000000000000000 0x104000000000000000000 0x100000000000000000000 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 80 0xfffffffffffffffffff0 0x1fc000000000000000000 0x100000000000000000000 0x100000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h27 : ¬Fits 80 0xdfffffffffffffffff60 0x1fffc0000000000000000 0x120000000000000000000 0x100000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0xc2134349981a2869a2a4cc1c264029c285c617504431f2a3cc901e3451444347a522591a20a30795383caa04a310141221109246468d40293a63e8ca98384499128248132c8451b4a40b242424f271a38aa0285d3154e34a084a4131d0a9098f28293912e8429e4c64c8e3c786271084b0b 0 (by decide +kernel) 80
private theorem h28 : ¬Fits 80 0xddffffffffffffffff20 0x1fff80000000000000000 0x122400000000000000000 0x100000000000000000088 := by
  exact walk_sound 72 _ _ _ _ 0xf1e227ca8b3a4511e2020ba22834b912814a8e364828b2e9c712284cc851248b1d2e5878f3a5889c3c6460a 0 (by decide +kernel) 80
private theorem h29 : ¬Fits 80 0xddffffffffffffffff20 0x1fe000000000000000000 0x126c90000000000000000 0x100000000000000000088 := by
  exact walk_sound 72 _ _ _ _ 0x94d8f243c80b2a54599462c508485c71a4a38696329491614444052e6441520504052e88597482c28a2454f9930712992430a263234d1a4634809 0 (by decide +kernel) 80
private theorem h30 : ¬Fits 80 0xddffffffffffffffff20 0x1fe000000000000000000 0x122400000000000000000 0x10400000000000000008a := by
  exact walk_sound 72 _ _ _ _ 0x119b22492961e99195222910b2260514244061a249880c1244910268890d363098d2a8c589143d11a1a807891698c91463c492228cc8b14213931254c121468c8a16986a716392951c6510f1a7d291484c88b2088991305c7091488c0f325468a304c5973c3c60910894171838a88448d425225440c244840d325070b40486971258fa71620f901c452901a6ca973030505 0 (by decide +kernel) 80
private theorem h31 : ¬Fits 80 0xddffffffffffffffff60 0x1fe000000000000000000 0x122400000000000000000 0x100000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 80 0xdfffffffffffffffff60 0x1fe000000000000000000 0x122400000000000000000 0x100000000000000000008 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 80 0xddffffffffffffffff20 0x1fff80000000000000000 0x120000000000000000090 0x102000000000000000008 := by
  exact walk_sound 72 _ _ _ _ 0x9ca1a1a5471924346152a4099b4c28d1618247a144a091d122cd16144d3101234a1d1c6c88a1854b8b2e90709325931a1a2091212611901850b96364878838488913228d171a5d0901c60a99343d2124858585 0 (by decide +kernel) 80
private theorem h34 : ¬Fits 80 0xddffffffffffffffff20 0x1fe000000000000000000 0x124800000000000000092 0x102000000000000000008 := by
  exact walk_sound 72 _ _ _ _ 0x12132a2cb1a143d2161a5c59418284243034c102a284174c34b2318285a42c3d09620887881450c9444493101824f274454c0b4e28a131a6110d14746271c2c4962c30c0f1c34c24249c594342869c2a38a2618404a52a38b14143c913146530b1c2440f1a4051444813962e5c40b285051636985881888b8e229050d28585161a9870b1050b222e30485 0 (by decide +kernel) 80
private theorem h35 : ¬Fits 80 0xddffffffffffffffff20 0x1fe000000000000000000 0x120000000000000000090 0x106080000000000000008 := by
  exact walk_sound 72 _ _ _ _ 0x9231e3c894285c8262e2ca2122388102278f111c352142e30c0d264059f1e44b0e2894724182c4054a9d226285c817386d40b4c4468a 0 (by decide +kernel) 80
private theorem h36 : ¬Fits 80 0xddffffffffffffffff60 0x1fe000000000000000000 0x120000000000000000090 0x102000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 80 0xdfffffffffffffffff60 0x1fe000000000000000000 0x120000000000000000000 0x102000000000000000008 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h38 : ¬Fits 80 0xdfffffffffffffffffe0 0x1fe000000000000000000 0x120000000000000000000 0x100000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 80 0xddffffffffffffffff40 0x1efde0000000000000000 0x132000000000000000000 0x100000000000000000088 := by
  exact walk_sound 72 _ _ _ _ 0x8cb8c285c80a2e5c61b4e30588304479a185cb08266880a1a44b0a2c545882e587272034b9830787892e94b8f2830c131a289a7225cd23143448b20587164a44416424498e46684094070a0f3a4c8131a8ca1a465c606 0 (by decide +kernel) 80
private theorem h40 : ¬Fits 80 0xddffffffffffffffff40 0x1e3c00000000000000000 0x13b900000000000000000 0x100000000000000000088 := by
  exact walk_sound 72 _ _ _ _ 0x2c343251c6d217324879e2e408182a48410265c5914650413443cba03c20609 0 (by decide +kernel) 80
private theorem h41 : ¬Fits 80 0xddffffffffffffffff40 0x1e3c00000000000000000 0x132000000000000000000 0x10800000000000000008c := by
  exact walk_sound 72 _ _ _ _ 0x429d4222834a1218252131e2d2961a5859f26384a4302cb261a304244a545962e384912634927182c4063e44818106c6131a2cc1c44446134699415262c70d265871342409982220609464c7104e246112830c25122c3201e38a981618d91383c588208c61a4e4c68a 0 (by decide +kernel) 80
private theorem h42 : ¬Fits 80 0xddffffffffffffffff60 0x1e3c00000000000000000 0x132000000000000000000 0x100000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 80 0xdfffffffffffffffff60 0x1e3c00000000000000000 0x132000000000000000000 0x100000000000000000008 := by
  apply split (p:=73) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 80 0xdfffffffffffffffff60 0x1e0000000000000000000 0x132640000000000000000 0x100000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x94d8e1e44e921084d12368c908124cc8f329098826809133c58f924c9c40914684182844a132c412921c60789208828e4a2531128946894a88b153644d914c2441d426c6a346605211a80527101531d26402993270e9a503070b 0 (by decide +kernel) 80
private theorem h45 : ¬Fits 80 0xdfffffffffffffffff60 0x1e0000000000000000000 0x132000000000000000000 0x102000000000000000008 := by
  exact walk_sound 74 _ _ _ _ 0x4c90b262880a8a4a20a091e747113034aa250404a43838b942024a901e6138a122059e38809971e745982a2ca961620c201a2d389142cba41a303262a2cb141a80c8f2c4880a1874a12324060b1068914289878a326938c1678c22408518b2c5900a205510e4e2840c126c98e2e34c943640788349909024593191a6538d1c2c305 0 (by decide +kernel) 80
private theorem h46 : ¬Fits 80 0xdfffffffffffffffffe0 0x1e0000000000000000000 0x132000000000000000000 0x100000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 80 0xdffffffffffffffffec0 0x1efef0000000000000000 0x120000000000000000000 0x110000000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0xd9a2058b07184c8922a987071644826306459824707891874791247c78c2c6938d1218c9224588a7289ca8a 0 (by decide +kernel) 80
private theorem h48 : ¬Fits 80 0xdffffffffffffffffec0 0x1ef000000000000000000 0x121200000000000000000 0x110000000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x2842585a11a4931618248981c5920c162919420690951230c8c2638b23188458914191951a60a86284c58c303918f165110d2e18499288478b2295427404c59812347971c58a8c126cc0b3e48706147c98f1258d0c248c689164ca8d1e8c6094a8d08b149cb0f2c6c6092a5c6151c4468a2a4c4961c3c51c2228a232a2c307 0 (by decide +kernel) 80
private theorem h49 : ¬Fits 80 0xdffffffffffffffffec0 0x1ef000000000000000000 0x120000000000000000000 0x111100000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x4e910a2263ca181a4101b1a6098b1434996165c5a32424506343c8181455310123132644309951c292931c6118f16250971c94aa12a2861742585974a2c5164e344954658724304528e16293982a7882514304863c587a73038896166918e14192182834d9e4030487 0 (by decide +kernel) 80
private theorem h50 : ¬Fits 80 0xdfffffffffffffffffc0 0x1ef000000000000000000 0x120000000000000000000 0x110000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 80 0xdffffffffffffffffec0 0x1e1e00000000000000000 0x129000000000000000000 0x110000000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x9129b125c690303c5262e3ca251a285a53630a271a2cc911868b8b4e3c50724253272a3851c1e48a9514303a7203c61b2238c141860e8e141c5a7487061630584872860495483c60a405c8972444ca2141c617385470928406a14c44586 0 (by decide +kernel) 80
private theorem h52 : ¬Fits 80 0xdffffffffffffffffec0 0x1e0000000000000000000 0x129290000000000000000 0x110000000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x1a2e3c5181c6480f142c6192c64b8e148109a30591141630c990e28811245118e0c64824181c48d 0 (by decide +kernel) 80
private theorem h53 : ¬Fits 80 0xdffffffffffffffffec0 0x1e0000000000000000000 0x129000000000000000000 0x111100000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x131c205ca223030aa520251171a9939118293151a4ca10185cb0e363c6891418b253438f962050b091418b11384079b28246261418587 0 (by decide +kernel) 80
private theorem h54 : ¬Fits 80 0xdfffffffffffffffffc0 0x1e0000000000000000000 0x129000000000000000000 0x110000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 80 0xdfffffffffffffffff80 0x1e7800000000000000000 0x120000000000000000000 0x118800000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x50ea646646172c1c41434286a62830b96303040a4038995184d30d2e8478a101d193205100e1e2ce8e244d20e1a54d0e287080d107061230354191a8478c1061115165138d468540c144cb0f3c405942c28ba21a20c1c4238389 0 (by decide +kernel) 80
private theorem h56 : ¬Fits 80 0xdfffffffffffffffff80 0x1e0000000000000000000 0x124800000000000000000 0x118800000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x48710941c4c898166cb0b1424d131e50b891a4cc0c30787091420e161c50c0f1460a09246480c1654a0c2c3878b32986982a24407 0 (by decide +kernel) 80
private theorem h57 : ¬Fits 80 0xdfffffffffffffffff80 0x1e0000000000000000000 0x120000000000000000000 0x11ce20000000000000008 := by
  exact walk_sound 73 _ _ _ _ 0x98d1a3090c0e2c5878b4260795261c512303c9a1201c48c308d417182ce10224d20c16290961e5518f1468a1c1a3038934953931c2d1101a44f0e1e28e8d24605952834c271630388 0 (by decide +kernel) 80
private theorem h58 : ¬Fits 80 0xdfffffffffffffffffc0 0x1e0000000000000000000 0x120000000000000000000 0x118800000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 80 0xdfffffffffffffffffe0 0x1e0000000000000000000 0x120000000000000000000 0x110000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 80 0xdffffffffffffffffff0 0x1e0000000000000000000 0x120000000000000000000 0x100000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 80 0xfffffffffffffffffff0 0x1e0000000000000000000 0x120000000000000000000 0x100000000000000000000 := by
  apply split (p:=77) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 80 0xfffffffffffffffffff8 0x1e0000000000000000000 0x100000000000000000000 0x100000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h63 : ¬Fits 80 0xfffffffffffffffffbc0 0x1bffff600000000000000 0x140000000000000000000 0x100000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x1a1c692101a88b951e3909f26593284e4841a30189a630907221e189a54690b0e4089211207d08d4698720444d2272478a904e99294 0 (by decide +kernel) 80
private theorem h64 : ¬Fits 80 0xfffffffffffffffffbc0 0x1bfd80000000000000000 0x140500000000000000000 0x100000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x6c3940e9c4882c8840d486082240607172898488309068b226c59038484932034a222418a152454d931248d141e6c8892864b95444c38c 0 (by decide +kernel) 80
private theorem h65 : ¬Fits 80 0xfffffffffffffffffbc0 0x1bfd80000000000000000 0x140000000000000000000 0x100400000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0xf9e3070ba140446942c3861c2c48c1c24403181e4cda7241ca9f262539a1e5ce0f2490a243e64e270e34914203110e4858588 0 (by decide +kernel) 80
private theorem h66 : ¬Fits 80 0xffffffffffffffffffc0 0x1bfd80000000000000000 0x140000000000000000000 0x100000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 80 0xffffffffffffffffffc0 0x1bb000000000000000000 0x14a000000000000000000 0x100000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x223034a172028b971e51410482c5094e547142c5c68b28707954a307090c58a0d323928a1641193428931528307062e9079a4c50e952074a112c5868e12310991a4c90c1654d0e2a8070c12213161a5ca8a1848d0f2e8870c1228996126d30b209ca092c9850c305111a1a18e171e3cc91186cc97443478a2a6c493444471330249a436890a81618b0f4c5089e30390a03434407 0 (by decide +kernel) 80
private theorem h68 : ¬Fits 80 0xf7fffffffffffffffec0 0x1bbbb0000000000000000 0x140000000000000000028 0x108000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x36448191454b920e5cc9542407092a80c0c266071b34185181c6498c3a60b982a18697246d1142a4c8981a80b0b 0 (by decide +kernel) 80
private theorem h69 : ¬Fits 80 0xf7fffffffffffffffec0 0x1bb000000000000000000 0x141400000000000000028 0x108000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x445cd94205098e3e3482332305222e3cc121e28e8b506050e3e4c6061a4c79a483c5142e18f224c2cb90164110e0c30c961e8d10c1288d912a4848e2c3d38e1864c8f289080d1e8c9272c3939b1c30e931a68c0e126511118293933024a121e30a9912551091e64b961e6c99f3030507 0 (by decide +kernel) 80
private theorem h70 : ¬Fits 80 0xf7fffffffffffffffec0 0x1bb000000000000000000 0x140000000000000000028 0x109080000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x19449c6133434c192294b8c2e4480a1a5098a2a7c98c0e6c6912e289a022305934c587133044495244ce9f4034586 0 (by decide +kernel) 80
private theorem h71 : ¬Fits 80 0xf7ffffffffffffffffc0 0x1bb000000000000000000 0x140000000000000000028 0x108000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 80 0xffffffffffffffffffc0 0x1bb000000000000000000 0x140000000000000000000 0x108000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h73 : ¬Fits 80 0xffffffffffffffffffe0 0x1bb000000000000000000 0x140000000000000000000 0x100000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 80 0xebffffffffffffffff20 0x1b7ed8000000000000000 0x154000000000000000000 0x100000000000000000050 := by
  exact walk_sound 72 _ _ _ _ 0x1f2c40c171420999186118c1c251131450c922070a1432210931214b8c428cb8d304128d225870c18908184858b094a8890b 0 (by decide +kernel) 80
private theorem h75 : ¬Fits 80 0xebffffffffffffffff20 0x1b6c00000000000000000 0x156a80000000000000000 0x100000000000000000050 := by
  exact walk_sound 72 _ _ _ _ 0x8ca0f268478c36389171898b913c3c60510606a418393192078811264878b14547a3344d0113a2c413424131f1628689 0 (by decide +kernel) 80
private theorem h76 : ¬Fits 80 0xebffffffffffffffff20 0x1b6c00000000000000000 0x154000000000000000000 0x102000000000000000050 := by
  exact walk_sound 72 _ _ _ _ 0x8cb2048587a4505858a485471626389201c2c51b1844b0a309070b12609141e4100f4c2c4a21494a8f2c4068b28947a344a060a108890d1a607982828b251a245a22228b9c1230c9a227450c1c34b95464c6262c4930b1a693174040405 0 (by decide +kernel) 80
private theorem h77 : ¬Fits 80 0xebffffffffffffffffa0 0x1b6c00000000000000000 0x154000000000000000000 0x100000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 80 0xefffffffffffffffffa0 0x1b6c00000000000000000 0x154000000000000000000 0x100000000000000000010 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 80 0xefffffffffffffffffa0 0x1b0000000000000000000 0x155500000000000000000 0x100000000000000000010 := by
  exact walk_sound 74 _ _ _ _ 0x9c90b305c58c1e6051a502c7093a48816322451a28244a7143039e3038a971c24b251c30c141838c2042914263224991122c8070a8088b3060689307478f4c8c68c2e6cb162a3511e3878b172aa02a52e58e282840a961614c144090b961e2ce1228389141424e16164d00e145cb0530847220a2839a305900d1648d162644a052c793251424608 0 (by decide +kernel) 80
private theorem h80 : ¬Fits 80 0xebffffffffffffffff80 0x1b000000000000000006c 0x15ea00000000000000000 0x104000000000000000010 := by
  exact walk_sound 72 _ _ _ _ 0x26752284a5069834405223038b0f1c284252c38a0e1628ca31a30f941a385122c4091e22289a718906881624d111e5c699206c88e105498f4e647914e607881a84d104e50689284c490384840a188cd0c1e888892c34f91108cb0f2a5c412443860a3c58b231434b12205c90c1048b0e42444132430d251a24587 0 (by decide +kernel) 80
private theorem h81 : ¬Fits 80 0xebffffffffffffffff80 0x1b000000000000000006c 0x154000000000000000000 0x10c200000000000000010 := by
  exact walk_sound 72 _ _ _ _ 0x4c5cd984c4079a1690a8e304c908189cb0f28487082450814403c40a48506962a405902e3cc2120284094c5c695383c621264099d24305152e30c101a24a8e1a9d30b1420e943e9098d26506882c546954c3040b3e50692463c7182c48521222c487 0 (by decide +kernel) 80
private theorem h82 : ¬Fits 80 0xebffffffffffffffffa0 0x1b000000000000000006c 0x154000000000000000000 0x104000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 80 0xefffffffffffffffffa0 0x1b0000000000000000000 0x154000000000000000000 0x104000000000000000010 := by
  apply split (p:=74) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h84 : ¬Fits 80 0xefffffffffffffffffe0 0x1b0000000000000000000 0x154000000000000000000 0x100000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 80 0xffffffffffffffffffe0 0x1b0000000000000000000 0x154000000000000000000 0x100000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 80 0xefffffffffffffffff80 0x1bff60000000000000000 0x140000000000000000014 0x110000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x452141c48a101840d142c4900e1820a223c58410444871848a070b2a890881840d162448b16244090e3e8ca0a 0 (by decide +kernel) 80
private theorem h87 : ¬Fits 80 0xefffffffffffffffff80 0x1bd800000000000000000 0x145000000000000000014 0x110000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x212641121282ca98185938d1624994166910b127859c46849122830f16246938e202909e1a611281438a102830d241a2c39b2044aa61c3130b2a54d111a1cc14464061a38585262890c205038488 0 (by decide +kernel) 80
private theorem h88 : ¬Fits 80 0xefffffffffffffffff80 0x1bd800000000000000000 0x140000000000000000014 0x114400000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x3a8880d3449115185098f10308a8303859d2434893202c9981454e1116203a244308874a5c798223458b2a4c7952434a221c2c3963c4058a46587974e446992e8458c309ca0f141d38c2c349121e3901218288201c38f1248285871088c0c30886102c38c121888c203428409 0 (by decide +kernel) 80
private theorem h89 : ¬Fits 80 0xefffffffffffffffffc0 0x1bd800000000000000000 0x140000000000000000014 0x110000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 80 0xefffffffffffffffff40 0x1b3600000000000000000 0x14a000000000000000014 0x110000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x88b2142449a62038b8b1254b8c2c4911016245263a34d8e363c58930908161c504a71e284244aa11264e5470a4a5c6144a3c50b323c996222460f38384954838c1c1a285885090b0b282898b1860916146918d1620e961c64b0d1668e0b246480c1458a0f20407234a48486 0 (by decide +kernel) 80
private theorem h91 : ¬Fits 80 0xefffffffffffffffff40 0x1b0000000000000000000 0x14a940000000000000014 0x110000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x9ce0e34353151654a0b1418f12224530e146108d4a9d20c16247931c58c8a0c44b2318347a726913152050b26323098f24510100c344974460b8b325cd171630a961a4c9a21c30488 0 (by decide +kernel) 80
private theorem h92 : ¬Fits 80 0xefffffffffffffffff40 0x1b0000000000000000000 0x14a000000000000000014 0x112200000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x8d2952c30f15186c590364481232305972440c2418204a42e2cc921238a1a185921112205113a9141434345952438c8f1c2450e2c3cb901a24b281c8d3a61628406 0 (by decide +kernel) 80
private theorem h93 : ¬Fits 80 0xefffffffffffffffffc0 0x1b0000000000000000000 0x14a000000000000000014 0x110000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 80 0xefffffffffffffffffc0 0x1b0000000000000000000 0x140000000000000000014 0x118800000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x183260d0d3068d9b223cc8d2a48517422860b1a4888f3c3511018393a44e5c80b3234891423478a40409122c3869828309a01e38388364481448386912a30a95462c507264c6144e405994a8cc144858599203470a1018a262a34e101e58588283c899403860a28607962a7c78a168cd0e344068b1c5c921202d2a144185132434e1b308460a465cf251e20389 0 (by decide +kernel) 80
private theorem h95 : ¬Fits 80 0xefffffffffffffffffe0 0x1b0000000000000000000 0x140000000000000000014 0x110000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 80 0xffffffffffffffffffe0 0x1b0000000000000000000 0x140000000000000000000 0x110000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h97 : ¬Fits 80 0xfffffffffffffffffff0 0x1b0000000000000000000 0x140000000000000000000 0x100000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h85
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 80 0xf7ffffffffffffffff90 0x18e300000000000000000 0x168000000000000000000 0x100000000000000000020 := by
  exact walk_sound 74 _ _ _ _ 0x252630a181a288981a6498d1424e8e2040f8e1e5498d488d40b1220aa12c30a962220c111c6d20e1a2d0981e48790106128f349c70b1850c1950285934c44c241620b9548686890858f90089518e1a2c41b22753a44658b8b3a38a0e38545093a4c88f10109921a58d13163d10d326928a1230e1926713111c511922a6d2181220a8d324c91f44347153c50a9e1824b1f2634f914838587 0 (by decide +kernel) 80
private theorem h99 : ¬Fits 80 0xf7ffffffffffffffff90 0x18c000000000000000000 0x16da00000000000000000 0x100000000000000000020 := by
  exact walk_sound 74 _ _ _ _ 0x232c2d3981c1139816606a02631017166130b18104a22c48b171c107954e38499403458a2e84a913448f8d1230b9b4a8c9112894b102058695363c60b141d1181c68918161c9a81e591182e1c617166120c348111c2c5c8a73638ca21c4c6a0089c51c4a5cc8b2c84a0e285079222343962c312990e28e16385868c2c5930d0e5ca251e2c488 0 (by decide +kernel) 80
private theorem h100 : ¬Fits 80 0xf3ffffffffffffffff80 0x19cc00000000000000000 0x16800000000000000005a 0x104000000000000000020 := by
  exact walk_sound 72 _ _ _ _ 0x12a440388a03024a1218350181e3c911164490f288c60b124cb8b304858c1454a8e2028b25169c626142531a1e64989145ca0c349068a16209a71a711255094c8f1884c8c2c9858d12913181a4c5951a20d172c21123489c6091478911246048a324c49b483c40c384c80c3434a261e5519010288932c5d30e4e48587 0 (by decide +kernel) 80
private theorem h101 : ¬Fits 80 0xf3ffffffffffffffff80 0x18c000000000000000000 0x16800000000000000005a 0x114400000000000000022 := by
  exact walk_sound 72 _ _ _ _ 0x3100b3e851961e4490f1a644923420ba24e246a55048b0b3430a0f123931618647212240d221c303942e1ca171a2109740809102a947881c252151c54909185ca0c2880789104cc0e2c906893088ca4282038a 0 (by decide +kernel) 80
private theorem h102 : ¬Fits 80 0xf3ffffffffffffffff90 0x18c000000000000000000 0x16800000000000000005a 0x104000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 80 0xf7ffffffffffffffff90 0x18c000000000000000000 0x168000000000000000000 0x104000000000000000020 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h104 : ¬Fits 80 0xf7ffffffffffffffffd0 0x18c000000000000000000 0x168000000000000000000 0x100000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 80 0xffffffffffffffffffd0 0x18c000000000000000000 0x168000000000000000000 0x100000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 80 0xffffffffffffffffff50 0x183000000000000000000 0x16b400000000000000000 0x100000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x9161c60f8f0c51392186922730587911258c0b3c64f0d186d1a43e64e143490a8b34686a1442c90a4c606a222345991c10895169868a445c593462c60e2e8c68a243888d30505a32c94b2214103261e6d2152630c17404481b2448f0f226469e4e3cca42228488 0 (by decide +kernel) 80
private theorem h107 : ¬Fits 80 0xffffffffffffffffff50 0x180000000000000000000 0x16bd68000000000000000 0x100000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x123478d09206458434106161e7489e445d21c4c2cc1408488901a3c3214618b8f3465304406c5162e7c2252e352922a40f963a70ba020904224a44586245d30d369cc17142508812810213e78fa0224078e 0 (by decide +kernel) 80
private theorem h108 : ¬Fits 80 0xffffffffffffffffff50 0x180000000000000000000 0x16b400000000000000000 0x102000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0xd213280b104a409081e808902c5880f1258e10324521e246128d1860c09248868c4438aa41a21308182d1161c54722263059f1c3cb93184530e126108d162020a428081530387953038ba0203c419206088f30792a52e2cf191a309152a3458c466d09d3ca0b9a2239398185d10e1a94d91287870d0828486 0 (by decide +kernel) 80
private theorem h109 : ¬Fits 80 0xffffffffffffffffffd0 0x180000000000000000000 0x16b400000000000000000 0x100000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 80 0xf7ffffffffffffffff80 0x186000000000000000030 0x17e800000000000000000 0x108000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x38c0b224858c2a58516483840d30386124e386924c8d2a1509088a245858f489cb902a70692344060b1290b8d345858e4c406902a287152a2cb272428416225c58c2a946884c5c61b4a9840b368871b26212221a28487 0 (by decide +kernel) 80
private theorem h111 : ¬Fits 80 0xf7ffffffffffffffff80 0x180000000000000000030 0x17ffa0000000000000000 0x108000000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x2a90a8c265cb8d104cb8d3c7878e12549192634f252a9ca902868c8720986083c80a9a4c5cb181034e98225c98d0e58b221a3058a 0 (by decide +kernel) 80
private theorem h112 : ¬Fits 80 0xf7ffffffffffffffff80 0x180000000000000000030 0x17e800000000000000000 0x10c200000000000000000 := by
  exact walk_sound 73 _ _ _ _ 0x1314348d4272a7062436392961e1c6904660619164d40a1a2101d1a54f141c54a8f465500b148122240389a232286132a385a62e3d09118885122c30c12443c50b104538f465500b4a506a62e490111a2d1931850b0d4c50618185520f1620389 0 (by decide +kernel) 80
private theorem h113 : ¬Fits 80 0xf7ffffffffffffffffc0 0x180000000000000000030 0x17e800000000000000000 0x108000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h110
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact h112
private theorem h114 : ¬Fits 80 0xf7ffffffffffffffffc0 0x180000000000000000030 0x168000000000000000000 0x118800000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x166c3244a6431c3664d12223cf1c42446232c2cb072a314162c2cc12323c587103509a1a5cb8e149088f367480c1658a1d2a40c1d42486154a74b8e2e64319262c38a1a211953ca13171e212131c64a88161d20f2260b8e2c4528f2e9c68710292141c3cc8c2e58697483850b4a50590503c5162e2cd251820d1520292111a1c309 0 (by decide +kernel) 80
private theorem h115 : ¬Fits 80 0xf7ffffffffffffffffd0 0x180000000000000000030 0x168000000000000000000 0x108000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 80 0xffffffffffffffffffd0 0x180000000000000000000 0x168000000000000000000 0x108000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h117 : ¬Fits 80 0xfffffffffffffffffff0 0x180000000000000000000 0x168000000000000000000 0x100000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 80 0xffffffffffffffffff80 0x19ef30000000000000000 0x140000000000000000000 0x120000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x60890364870d2e48d111c211941e7930b105110d2e9060a0e9ca0d385c68c4e4c8153640707285c3903a445211c30d19282c4152484a0e4c45392147cf8f1a4d2a624350a22a94b26509c809 0 (by decide +kernel) 80
private theorem h119 : ¬Fits 80 0xffffffffffffffffff80 0x19cc00000000000000000 0x145000000000000000000 0x120000000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0xba14038918128480d1c5c48b40a0b0d2e7130d1229096206d128182cb8e2234c1046344a140a060a105862022386a0209cc924858619223040a344c8152c285932038b1c1e28609404c4981458c8a247080b1a4ca89329070b2c5110a1860b9c3434407 0 (by decide +kernel) 80
private theorem h120 : ¬Fits 80 0xffffffffffffffffff80 0x19cc00000000000000000 0x140000000000000000000 0x124800000000000000000 := by
  exact walk_sound 74 _ _ _ _ 0x1238852a32c3051d2440b26182c48e2098a0f2c6530e1620d961c649081648b11324068a2498892383cb211828b9d4c40487 0 (by decide +kernel) 80
private theorem h121 : ¬Fits 80 0xffffffffffffffffffc0 0x19cc00000000000000000 0x140000000000000000000 0x120000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 80 0xf7ffffffffffffffff40 0x19b300000000000000000 0x14a000000000000000000 0x120000000000000000024 := by
  exact walk_sound 73 _ _ _ _ 0x254c74d93145088e287890d185490e2e9860a2834a0c4e8510b0c251a71a50da21c185954254b8b2e54c0b1250c8e289878a1830912124139116586112e807090c6c990247c611349871a4e4c688 0 (by decide +kernel) 80
private theorem h123 : ¬Fits 80 0xf7ffffffffffffffff40 0x198000000000000000000 0x14a940000000000000000 0x120000000000000000024 := by
  exact walk_sound 73 _ _ _ _ 0x1124325841a1e406942e28b271e18c2318205952e34a271a288153060b243434b931a5120f0c205a12638ba52e205273238e111468c261818589 0 (by decide +kernel) 80
private theorem h124 : ¬Fits 80 0xf7ffffffffffffffff40 0x198000000000000000000 0x14a000000000000000000 0x122400000000000000024 := by
  exact walk_sound 73 _ _ _ _ 0x4a64c16226861532384212e3899722205a52e3cd151a28b1a186138f16211191c58c8f185931126808081624f131a60c091824898164d2901820a941c6490e106d2a032504972e30c211634506 0 (by decide +kernel) 80
private theorem h125 : ¬Fits 80 0xf7ffffffffffffffffc0 0x198000000000000000000 0x14a000000000000000000 0x120000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h122
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 80 0xffffffffffffffffffc0 0x198000000000000000000 0x14a000000000000000000 0x120000000000000000000 := by
  apply split (p:=75) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 80 0xffffffffffffffffffc0 0x198000000000000000000 0x140000000000000000000 0x129000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x352272644d9b3050b2524606132a4448d205888f305120a123031f3238a171828b99367480e122ca1e46a13181a188161c6498b0c24c8c2664b0d2c8c7172c904861628d941c686253238e1116249a71c892a64438896183d29b1e5cd86164c80b1e7848e182838c485c6961e6c71014849912a9468a2e6528e121c8981e59110169cc8d2a548073231290165528c0e24d11404c4a42828308 0 (by decide +kernel) 80
private theorem h128 : ¬Fits 80 0xffffffffffffffffffe0 0x198000000000000000000 0x140000000000000000000 0x120000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h127
private theorem h129 : ¬Fits 80 0xfbffffffffffffffff20 0x1870c0000000000000000 0x154000000000000000000 0x120000000000000000048 := by
  exact walk_sound 73 _ _ _ _ 0x26484cb891850a092e907851488c8e2c312121a5d18c22611970a2459f3238a161c28b181e4cf10122d0121e5d1901448910386c70b1214a95186118e123c916166520c145920a2c9488c4c40688 0 (by decide +kernel) 80
private theorem h130 : ¬Fits 80 0xfbffffffffffffffff20 0x186000000000000000000 0x156a80000000000000000 0x120000000000000000048 := by
  exact walk_sound 73 _ _ _ _ 0x254868815165081d1a3c6172c252161a6d30c4654f851628c91205061a48345103090e16225c5943e4060e4e505971a6888a1874a181858c261a2c488 0 (by decide +kernel) 80
private theorem h131 : ¬Fits 80 0xfbffffffffffffffff20 0x186000000000000000000 0x154000000000000000000 0x122400000000000000048 := by
  exact walk_sound 73 _ _ _ _ 0x234a705992498b0c1a74b0e4a646162a3858946646942e384a41e48d241e385a53230a141628c12184d30d16244222c28a951e305922e309a520344a24e2c7181891418166112816253952074a8e3a907231e28405 0 (by decide +kernel) 80
private theorem h132 : ¬Fits 80 0xfbffffffffffffffffa0 0x186000000000000000000 0x154000000000000000000 0x120000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact h130
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 80 0xffffffffffffffffffa0 0x186000000000000000000 0x154000000000000000000 0x120000000000000000000 := by
  apply split (p:=74) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 80 0xffffffffffffffffffa0 0x180000000000000000000 0x155500000000000000000 0x120000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0xf931450d8f1858a8e267878c1634c8e269c80c306122332346952e2028f14248923240b12363c58e34752112658c1d2c346942624c97225c49c424040a1840e0b2a8878c2c78b9a4e70517322c68f4c586992a24a1c1c286082e908981e34b0c364070a3638917302c916166120a1824287 0 (by decide +kernel) 80
private theorem h135 : ¬Fits 80 0xffffffffffffffffffa0 0x180000000000000000000 0x154000000000000000000 0x124800000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x70c8f2a69194204cf92188d28b285c6172c2cb96141c48d3a485981a5851a223849c1c40b8c343920d141d293342ca191c412961e5520e18251a72e28a94202ca191470a9e422c48710592191a4c5981a44d0c128cc0f2a7880d14647902c28ba41c2c81026693a13a3cc8b2224405 0 (by decide +kernel) 80
private theorem h136 : ¬Fits 80 0xffffffffffffffffffe0 0x180000000000000000000 0x154000000000000000000 0x120000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 80 0xffffffffffffffffff60 0x183000000000000000000 0x140000000000000000000 0x132000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x152c650a74a5871324284952c3478d4c64713323c9a01c245862290c102c48c901634e94264108f1658c0d2c405194a304861080b9f244c60d2e587153a7868b3c94c233e64a0a1844c0c309c58d1224918144508f1674812268c90c30905123e3d38c1a206122a40c8f3c406892450793483c5134c40ba3142441d18488a12c2c305 0 (by decide +kernel) 80
private theorem h138 : ¬Fits 80 0xffffffffffffffffff60 0x180000000000000000000 0x142800000000000000000 0x132000000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x6132424690171e64511205c79a2840509445871a22385132c3cf9a40284882a90b0f2a8caa41e38b15205cf0d1240a222e2ca14143070f4a5129228307252438c0f22385894e606a71e30a8b124cd0c368860b1414406 0 (by decide +kernel) 80
private theorem h139 : ¬Fits 80 0xffffffffffffffffff60 0x180000000000000000000 0x140000000000000000000 0x132640000000000000000 := by
  exact walk_sound 75 _ _ _ _ 0x3cf934c38fa3501498e4c9c91b108ca8832782a64a8d3a41e453954a493933494fa62a9c8152c4c9142c88b0c2c5860b348d394244c7241884d1c2c4c686162481b2c81312344449e244ce9622245932640a94242c8a42050f0c162440a 0 (by decide +kernel) 80
private theorem h140 : ¬Fits 80 0xffffffffffffffffffe0 0x180000000000000000000 0x140000000000000000000 0x132000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h137
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 80 0xfffffffffffffffffff0 0x180000000000000000000 0x140000000000000000000 0x120000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h128
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 80 0xfffffffffffffffffff8 0x180000000000000000000 0x140000000000000000000 0x100000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 80 0xfffffffffffffffffffc 0x180000000000000000000 0x100000000000000000000 0x100000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h144 : ¬Fits 80 0xfffffffffffffffffffe 0x100000000000000000000 0x100000000000000000000 0x100000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h143
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 80 3 := initial h144
end KG80At80

namespace KB80
theorem forced_80 : ¬TargetSums.Avoidable 80 3 := KG80At80.result
end KB80


theorem TargetSums.composite_80 : TargetSums.composite_80.Statement := KB80.forced_80
