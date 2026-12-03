import TargetSums.Statements

namespace KS88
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
end KS88

namespace KS88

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

end KS88

namespace KS88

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
end KS88

namespace KG88At88
open KS88
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 88 0xffffffffffffffffffefb0 0x1ffffff0000000000000000 0x10000000000000000000000 0x10000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x44349213294a154aad0262270e10348ca1246a8e12384d1945658a903e4520b0a8d0a44674a0e1069387328931d224911c4e95491484449b229429c2448d932864aab522c8932aaca132aad4aa2e490a51e6c58f1e68c870a902101694c8b145528a3670d09481559b443510e488438e423c51e1e80287546908e3a44c85081cda21a3ca190a103aa56a5418 0 (by decide +kernel) 88
private theorem h1 : ¬Fits 88 0xffefffffffffffffffe7b0 0x1fffffe0000000000000000 0x10010000000000000000000 0x10000000000000000001000 := by
  exact walk_sound 81 _ _ _ _ 0x446d32b224ca972a40d292624e1f5640a141010f8e56483a220a55a01a70819467d2a05838c213e78ba35658b17447cda94a4889d32412164070a092e34b22569d09024392101088a8a 0 (by decide +kernel) 88
private theorem h2 : ¬Fits 88 0xffefffffffffffffffe7b0 0x1fff0000000000000000000 0x10030020000000000000000 0x10000000000000000001000 := by
  exact walk_sound 81 _ _ _ _ 0x5889e2c38b15203c69b4c4cd923c3c9903c7d2ab543cc1d46ac6ab3884699407d3212cac517 0 (by decide +kernel) 88
private theorem h3 : ¬Fits 88 0xffefffffffffffffffe7b0 0x1fff0000000000000000000 0x10010000000000000000000 0x10020000000000000001002 := by
  exact walk_sound 81 _ _ _ _ 0x2226915a838709950e493ac2e3cb91263869d34a519b404d59c2a2498e2e54b952e854ac0e78c21568cb965644b15423c7055254baa1e14d12544c2074c74a8e229ca091c40e975245099288898720711a4504840a 0 (by decide +kernel) 88
private theorem h4 : ¬Fits 88 0xffefffffffffffffffefb0 0x1fff0000000000000000000 0x10010000000000000000000 0x10000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 88 0xffffffffffffffffffefb0 0x1fff0000000000000000000 0x10010000000000000000000 0x10000000000000000000000 := by
  apply split (p:=76) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 88 0xffffffffffffffffffffb0 0x1fff0000000000000000000 0x10000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 88 0xfbfffffffffffffffffd80 0x1ffffff0000000000000000 0x10400000000000000000000 0x10000000000000000000040 := by
  exact walk_sound 80 _ _ _ _ 0x182e98a0d326898d0e4050e44a941e166cb0b3a3c8224874f17108442522307213e28722224140e445d49e506121e446871454316164c71012 0 (by decide +kernel) 88
private theorem h8 : ¬Fits 88 0xfbfffffffffffffffffd80 0x1fffe000000000000000000 0x10482000000000000000000 0x10000000000000000000040 := by
  exact walk_sound 80 _ _ _ _ 0x111039196283869f104512b149498b3260f1520a069e2e80b082674b942248d194090d974cb070f 0 (by decide +kernel) 88
private theorem h9 : ¬Fits 88 0xfbfffffffffffffffffd80 0x1fffe000000000000000000 0x10400000000000000000000 0x10080000000000000000040 := by
  exact walk_sound 80 _ _ _ _ 0x273488d1b302c7a63c2ce0a326878e5028617283c92618a850b1a647162e5070d2865411161cb9b1e692205270b1c1634e99304838a244ca0c44691993cb078e2c6859556385242e7cb2c201cb971c48b8e0e65293148cc9c3078a0b2a64f183a6c688 0 (by decide +kernel) 88
private theorem h10 : ¬Fits 88 0xfbffffffffffffffffff80 0x1fffe000000000000000000 0x10400000000000000000000 0x10000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 88 0xfbffffffffffffffffff80 0x1ffe0000000000000000000 0x11440000000000000000000 0x10000000000000000000040 := by
  exact walk_sound 81 _ _ _ _ 0x50c8e345c8882c5861c4c3442628255182470e882e80a091c1cf1312509931220d2912315080e6cc9744ad29528389162838c22284058c2a687192c38497383cd2518384192c6cb0d345ca90425502b221cf9e2a653951e80826246910e4e5858a 0 (by decide +kernel) 88
private theorem h12 : ¬Fits 88 0xebffffffffffffffffff00 0x1ffffc00000000000000000 0x10400000000000000000010 0x11000000000000000000044 := by
  exact walk_sound 79 _ _ _ _ 0x243048b102820a1c2c812194cb080a44589162c405143828a2024384122458b2b28acc0c 0 (by decide +kernel) 88
private theorem h13 : ¬Fits 88 0xebffffffffffffffffff00 0x1ffe0000000000000000000 0x10608000000000000000010 0x11000000000000000000044 := by
  exact walk_sound 79 _ _ _ _ 0x4c606173e38594263cca71e2c5253444b171828b0d2a30aa918285881c54c0c2838a0d14a4a95187138f1420d164c3c6a94e54e8c20605163020ba4243059a3e509a91e415993eb059a5250689 0 (by decide +kernel) 88
private theorem h14 : ¬Fits 88 0xebffffffffffffffffff00 0x1ffe0000000000000000000 0x10400000000000000000010 0x11220000000000000000044 := by
  exact walk_sound 79 _ _ _ _ 0xd155244b8a365c5082a645104e5468c2c64688483489a10a4a8d2a2060a1c4d49e1a5cb101824e102c6ca901274fab1e206963620a951024b0f2a20e2320246192c70b09565050b 0 (by decide +kernel) 88
private theorem h15 : ¬Fits 88 0xebffffffffffffffffff80 0x1ffe0000000000000000000 0x10400000000000000000010 0x11000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 88 0xfbffffffffffffffffff80 0x1ffe0000000000000000000 0x10400000000000000000000 0x11000000000000000000044 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 88 0xfbffffffffffffffffff90 0x1ffe0000000000000000000 0x10400000000000000000000 0x10000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 88 0xf3fffffffffffffffff790 0x1fc3f800000000000000000 0x10c20000000000000000000 0x10000000000000000000060 := by
  exact walk_sound 80 _ _ _ _ 0x159a1e65391207cd1246445164aac7081294b102c9880a26a871e48446082a6c51c26384912e690191a1d4982058d0c0e94b913060488305150e144150d562839a2e4449c287938a103d31a186150e1a6cc09328c68c0ea0b9428506073644e931c24c9d18443972e384a0544841f3e54f9f2a3caac245d58e126879a4a50504 0 (by decide +kernel) 88
private theorem h19 : ¬Fits 88 0xf3fffffffffffffffff790 0x1fc00000000000000000000 0x10c21840000000000000000 0x10000000000000000000060 := by
  exact walk_sound 80 _ _ _ _ 0xe212c38b9c18710a71c351932a94619305888e22886875048c274228b9d406d0a7227cb9c5644b10 0 (by decide +kernel) 88
private theorem h20 : ¬Fits 88 0xf3fffffffffffffffff790 0x1fc00000000000000000000 0x10c20000000000000000000 0x10020000000000000000060 := by
  exact walk_sound 80 _ _ _ _ 0x4ea9593303850d2a48f161a304914c606942c304973844d29223050856687982c345182a28c91243c41a2ca0890309d58d2e893ab1028487 0 (by decide +kernel) 88
private theorem h21 : ¬Fits 88 0xf3ffffffffffffffffff90 0x1fc00000000000000000000 0x10c20000000000000000000 0x10000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 88 0xfbffffffffffffffffff90 0x1fc00000000000000000000 0x10c20000000000000000000 0x10000000000000000000040 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 88 0xf3fffffffffffffffffb80 0x1fffff00000000000000000 0x10400000000000000000020 0x10800000000000000000042 := by
  exact walk_sound 79 _ _ _ _ 0x948933c6861a2a1c92826206921e9ce9430891141e24b122e94e0e 0 (by decide +kernel) 88
private theorem h24 : ¬Fits 88 0xf3fffffffffffffffffb80 0x1ffc0000000000000000000 0x10441000000000000000020 0x10800000000000000000042 := by
  exact walk_sound 79 _ _ _ _ 0x253034c1c1e3881d1a552921e212982c516101e50b8c26a070b3835212183841c585871a50405880e6081216509131c8089352acc102a586194e3858f486c69c4c5862434a53255440589 0 (by decide +kernel) 88
private theorem h25 : ¬Fits 88 0xf3fffffffffffffffffb80 0x1ffc0000000000000000000 0x10400000000000000000020 0x10842000000000000000042 := by
  exact walk_sound 79 _ _ _ _ 0x151b365d5191870d0b1058f0b3230b0b101ca9a1660d931a207253230e9c203899a185960e1a2141f206090c1c4cd0d249870c101d528362c998263839b4cb05954434c20441c789 0 (by decide +kernel) 88
private theorem h26 : ¬Fits 88 0xf3ffffffffffffffffff80 0x1ffc0000000000000000000 0x10400000000000000000020 0x10800000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 88 0xf3ffffffffffffffffff80 0x1fc00000000000000000000 0x11440000000000000000022 0x10800000000000000000042 := by
  exact walk_sound 80 _ _ _ _ 0x507101b2a9c8902c5098b0e9cb11383549c185480c161c4292e48c141820c8f266948c10384a13c2cd0c2a547a14e4840d2a449ab3c6069c163ce112870e881644a8c348878b12392a9344111322512911c20b1f1270c0d1071390181c9894c6872b3650f10183cba10e78e922068b10329cc22584458a 0 (by decide +kernel) 88
private theorem h28 : ¬Fits 88 0xf3ffffffffffffffffff80 0x1fc00000000000000000000 0x10400000000000000000020 0x11880000000000000000046 := by
  exact walk_sound 80 _ _ _ _ 0x3870e985268717344c79422a55180e64f07142d41a2090c8e3260c88346d40f101c6a84e7482b1e4c9ab1e2842a1a649ab1e2cca5242038c506869a20b0b0d1680b102c5c60a28685aa52287084e6471b362c61b54a478a32a091e4e40c2932446080e94d8f385858d4238810361cb2126344264e5871732305a73038d281c304293a20d2a1c2cc101a9158b181cc15262c99d1e6540c1a68b994040509 0 (by decide +kernel) 88
private theorem h29 : ¬Fits 88 0xf3ffffffffffffffffff90 0x1fc00000000000000000000 0x10400000000000000000020 0x10800000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 88 0xfbffffffffffffffffff90 0x1fc00000000000000000000 0x10400000000000000000000 0x10800000000000000000042 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h31 : ¬Fits 88 0xfbffffffffffffffffffb0 0x1fc00000000000000000000 0x10400000000000000000000 0x10000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 88 0xffffffffffffffffffffb0 0x1fc00000000000000000000 0x10400000000000000000000 0x10000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 88 0xfffffffffffffffffffff0 0x1fc00000000000000000000 0x10000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h34 : ¬Fits 88 0xdffffffffffffffffff760 0x1ffffff8000000000000000 0x12000000000000000000000 0x10000000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x1b22a07121a7cd0f3e9880f2440da03090a9b1e34c8f52b098e367501b3a80e0936a51261e352124e64a0f4698a0d489c8904290a2756a48a24aa0c880aa5516 0 (by decide +kernel) 88
private theorem h35 : ¬Fits 88 0xdffffffffffffffffff760 0x1fffc000000000000000000 0x12024000000000000000000 0x10000000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x150a0c30920248d1192a895923214d1f4a708972aa860950453945694fa03cb030a504cc104c8c7a84a6868e 0 (by decide +kernel) 88
private theorem h36 : ¬Fits 88 0xdffffffffffffffffff760 0x1fffc000000000000000000 0x12000000000000000000000 0x10020000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0xaaa58a4c9a18352131e4d0151a28a8d445499d30909900a749152ea470c2e70f9422193971e5558d1454d2b1a5d491307131b0a30e9832707971e70b8c5050488 0 (by decide +kernel) 88
private theorem h37 : ¬Fits 88 0xdfffffffffffffffffff60 0x1fffc000000000000000000 0x12000000000000000000000 0x10000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 88 0xddffffffffffffffffff20 0x1fff8000000000000000000 0x12240000000000000000000 0x10000000000000000000088 := by
  exact walk_sound 80 _ _ _ _ 0x5498c912e9cb8b4e688081864b984844a0d4c706983a4029a4c48a23241459a5638d9c3a64289426c9133e587921e3cb1c4e6460a 0 (by decide +kernel) 88
private theorem h39 : ¬Fits 88 0xddffffffffffffffffff20 0x1fe00000000000000000000 0x126c9000000000000000000 0x10000000000000000000088 := by
  exact walk_sound 80 _ _ _ _ 0x506c7ab305160a202d217226140d165890c309868b1420e941e7071b503869a30312aa525458b54585111014b181670d0b1070b27202028f363550b269c8a8161450f464d09b30747932a647921890d0a487469d28595a81434809 0 (by decide +kernel) 88
private theorem h40 : ¬Fits 88 0xd9ffffffffffffffffff00 0x1fff0000000000000000000 0x12240000000000000000048 0x1040000000000000000008a := by
  exact walk_sound 78 _ _ _ _ 0x423c9182c246252a40f2c1a20fa14484690322061e1e40d882a80a0e16a0c0d3a38b8b125c794125d00f16213991c593101a50d9b506060a 0 (by decide +kernel) 88
private theorem h41 : ¬Fits 88 0xd9ffffffffffffffffff00 0x1fe00000000000000000000 0x12b5200000000000000004a 0x1040000000000000000008a := by
  exact walk_sound 78 _ _ _ _ 0x525461b2e3c69b3428b291834da11e2c7173038e251e34b2622a8717362c82a3644c8b404470914a8c8f342cc8f404868a5428c1a362cba71e30488 0 (by decide +kernel) 88
private theorem h42 : ¬Fits 88 0xd9ffffffffffffffffff00 0x1fe00000000000000000000 0x12240000000000000000048 0x10c2000000000000000008e := by
  exact walk_sound 78 _ _ _ _ 0x131c4e5c5924e5499a1e9090f369881114989913a5458a2e7d6101854a10309880c1298d902a9c90d526caa62634e261aa05891424c181e6538f122cc181a6950f1258c27322c508 0 (by decide +kernel) 88
private theorem h43 : ¬Fits 88 0xd9ffffffffffffffffff20 0x1fe00000000000000000000 0x12240000000000000000048 0x1040000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 88 0xddffffffffffffffffff20 0x1fe00000000000000000000 0x12240000000000000000000 0x1040000000000000000008a := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 88 0xddffffffffffffffffff60 0x1fe00000000000000000000 0x12240000000000000000000 0x10000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 88 0xdfffffffffffffffffff60 0x1fe00000000000000000000 0x12240000000000000000000 0x10000000000000000000008 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 88 0xddffffffffffffffffff20 0x1fff8000000000000000000 0x12000000000000000000090 0x10200000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x9459614a0a15322c6973228a2224346232e348a61c40d14205052a2c3049328a5598188c88f226848b523cd14564851b544048d4c4091d1c3cc95504450c3438a8e362cb903654709327551a1a20f11246c49354406172c30d1f243c41b1a84c9138aca8a2eac6a73ca080e4e5d4132a655125058585 0 (by decide +kernel) 88
private theorem h48 : ¬Fits 88 0xd9ffffffffffffffffff00 0x1fff0000000000000000000 0x12480000000000000000092 0x10200000000000000000048 := by
  exact walk_sound 78 _ _ _ _ 0x2726349a32028aa7345110f2044f0816a859730a868a364851d3e4858818948123438d19444050d3834a972c345123a4918e1620c974c60609 0 (by decide +kernel) 88
private theorem h49 : ¬Fits 88 0xd9ffffffffffffffffff00 0x1fe00000000000000000000 0x12da4000000000000000096 0x10200000000000000000048 := by
  exact walk_sound 78 _ _ _ _ 0x2a4cacc1c18585a73238f281a2d09814a4d903aa060d1e6c62a1a2918a2a8c60e16250151e6461a4e38693284931c3e9532c3630a2938286a43a38e2558308094854719248480a1eac6972c5068a1eac92a1638488 0 (by decide +kernel) 88
private theorem h50 : ¬Fits 88 0xd9ffffffffffffffffff00 0x1fe00000000000000000000 0x12480000000000000000092 0x10a1000000000000000004a := by
  exact walk_sound 78 _ _ _ _ 0x1a469d6272438d0b4c605952a2c50f4c58796203c6ac2450aa81e305084c5089b1a54d8d32a078a1048a132c9870d20a07a518285a7265c796302cb2a1e2051c2c28a2a24510265840609 0 (by decide +kernel) 88
private theorem h51 : ¬Fits 88 0xd9ffffffffffffffffff20 0x1fe00000000000000000000 0x12480000000000000000092 0x10200000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 88 0xddffffffffffffffffff20 0x1fe00000000000000000000 0x12480000000000000000092 0x10200000000000000000008 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 88 0xddffffffffffffffffff20 0x1fe00000000000000000000 0x12000000000000000000090 0x10608000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x7522b244c8a7545c810506059812b088e44508984a4470d4c64698303861f22507ab264058d2444c101e38d151c5938d182c4213e809aa2e40aa92874e2244505a8544468a 0 (by decide +kernel) 88
private theorem h54 : ¬Fits 88 0xddffffffffffffffffff60 0x1fe00000000000000000000 0x12000000000000000000090 0x10200000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 88 0xdfffffffffffffffffff60 0x1fe00000000000000000000 0x12000000000000000000000 0x10200000000000000000008 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h56 : ¬Fits 88 0xdfffffffffffffffffffe0 0x1fe00000000000000000000 0x12000000000000000000000 0x10000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 88 0xddffffffffffffffffff40 0x1efde000000000000000000 0x13200000000000000000000 0x10000000000000000000088 := by
  exact walk_sound 80 _ _ _ _ 0x567879a3c2c6182c9c69014ac91032a868c30ac72c5630588486079b2e2c62a346cd082e9480a1a8081122645192a3888b1090b11268c80d2e60d9e1e252131c84e8f4244a0f3e4c68a2a5c8942e44e1844a4e2b143449d2640c8e2aa5591105882a224cea734204a44650b22264098d2894a9c5460606 0 (by decide +kernel) 88
private theorem h58 : ¬Fits 88 0xddffffffffffffffffff40 0x1e3c0000000000000000000 0x13b90000000000000000000 0x10000000000000000000088 := by
  exact walk_sound 80 _ _ _ _ 0x16342cca51a39123305cca3585ca921e90b903284a9210688133a2cc182820b103c5078e5044da42820609 0 (by decide +kernel) 88
private theorem h59 : ¬Fits 88 0xddffffffffffffffffff40 0x1e3c0000000000000000000 0x13200000000000000000000 0x1080000000000000000008c := by
  exact walk_sound 80 _ _ _ _ 0xa5396125c7a52c34a941825091205c78b4c686163230691363092326384ab264939c1664baa1c346084e4881a32305992c3092920384ab1e44d9a1a5d58d52305880c98d102e64688566ca28223459a3420aa422313975660aab2a48e97102c7203434d0e386481a564440c1298a8e58608291e246163230c2b122c3282e38b9c1618d1a0c6918f1620a15185cb8e564c68a 0 (by decide +kernel) 88
private theorem h60 : ¬Fits 88 0xddffffffffffffffffff60 0x1e3c0000000000000000000 0x13200000000000000000000 0x10000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 88 0xdfffffffffffffffffff60 0x1e3c0000000000000000000 0x13200000000000000000000 0x10000000000000000000008 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 88 0xdfffffffffffffffffff60 0x1e000000000000000000000 0x13264000000000000000000 0x10000000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0x612193838b942270908325c81a24549921024b9a1e64a1310612924c9d01e102450f403ca11489d29324188a3489d40d543c69f2eb0c2928ad5162a7c9232294c0d1220ca54a606920aa159930291924e29425142029e363c99028a938a305d2a31a3070b 0 (by decide +kernel) 88
private theorem h63 : ¬Fits 88 0xddffffffffffffffffff40 0x1e0000000000000000000f0 0x13b90000000000000000000 0x10200000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x2a3a5c59738354161e58c1014312962468b1f1c305884454a15243c51c3228caa1a305962e28b0d2c20d261a545221690a8f309851034a8710443d10d1420609466471a34246972e30faa203c41b284d5292848b292630c1b1034e1c105500f1a38586 0 (by decide +kernel) 88
private theorem h64 : ¬Fits 88 0xddffffffffffffffffff40 0x1e0000000000000000000f0 0x13200000000000000000000 0x10a10000000000000000008 := by
  exact walk_sound 80 _ _ _ _ 0x36792aa5840b1828314171460b94123cf952270c081a84d9654488094e3ce0e4e4479a202548e20607945638aa91e2848816a8d9420215991e5c5123034a21203d20b2c7059852b0588345468d2aa85891468b8b5634606 0 (by decide +kernel) 88
private theorem h65 : ¬Fits 88 0xddffffffffffffffffff60 0x1e0000000000000000000f0 0x13200000000000000000000 0x10200000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 88 0xdfffffffffffffffffff60 0x1e000000000000000000000 0x13200000000000000000000 0x10200000000000000000008 := by
  apply split (p:=81) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h67 : ¬Fits 88 0xdfffffffffffffffffffe0 0x1e000000000000000000000 0x13200000000000000000000 0x10000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 88 0xdffffffffffffffffffec0 0x1efef000000000000000000 0x12000000000000000000000 0x11000000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x174e608141c4ce24241c6252c38c952448e2b1c1c5ab3240b1b1c2cd19166148f1231294227940f1860d0c4c4941c44b06890c5d5962e595944ea13a44aa4a8a 0 (by decide +kernel) 88
private theorem h69 : ¬Fits 88 0xdefffffffffffffffffe40 0x1efde000000000000000000 0x12120000000000000000000 0x11000000000000000000118 := by
  exact walk_sound 79 _ _ _ _ 0x2b303c4953230ca81a245962634bab1824b164a6458a56707ab1a5092422304963c30d27223451e244491d1268992583c5162e585185654586 0 (by decide +kernel) 88
private theorem h70 : ¬Fits 88 0xdefffffffffffffffffe40 0x1ef00000000000000000000 0x12362400000000000000000 0x11000000000000000000118 := by
  exact walk_sound 79 _ _ _ _ 0x103a349171618e1c521858c3278716563c59a4e4072a1a5c3093450d06329478b2260f1328a0c0b30643091a5d4991c6469d28304953834c23243830a 0 (by decide +kernel) 88
private theorem h71 : ¬Fits 88 0xdefffffffffffffffffe40 0x1ef00000000000000000000 0x12120000000000000000000 0x1122000000000000000011a := by
  exact walk_sound 79 _ _ _ _ 0x14ab3e345a52848d9424304a71e44b2c223931b329c68c162939f205cb0d329480918b0c11229490e38a06291624506 0 (by decide +kernel) 88
private theorem h72 : ¬Fits 88 0xdefffffffffffffffffec0 0x1ef00000000000000000000 0x12120000000000000000000 0x11000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 88 0xdffffffffffffffffffec0 0x1ef00000000000000000000 0x12120000000000000000000 0x11000000000000000000008 := by
  apply split (p:=80) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 88 0xdffffffffffffffffffec0 0x1ef00000000000000000000 0x12000000000000000000000 0x11110000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x615ac22a472a383cc181a4141238355151c4d29216294991c9cd8b2e60714504848a0c88b903c5470a3850d93202462636a890d22a0a8f2e6080e1494a902c5c78e34592911e2c48d525ca0a1c5cd0b2c9c70a1860d0e2cb078b28a88a2542c51d322cb2420344a42a2ca9820395181c6938e1628c2c1c6931056286090ca4a0f32ac80e3a3c89c165889b24385062a6451630446982c3c5a22e30487 0 (by decide +kernel) 88
private theorem h75 : ¬Fits 88 0xdfffffffffffffffffffc0 0x1ef00000000000000000000 0x12000000000000000000000 0x11000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 88 0xdffffffffffffffffffec0 0x1e1e0000000000000000000 0x12900000000000000000000 0x11000000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0xb149a12ac9111a98b8e323c5281c40c0f36ac68a1698b123c5c68c345940f1a2cc0d5448624346d5891680da82c3c5075084b8d125551c1c29099247469f24286074c6079446447182e6061756385071698a912a6048c54606192430487325498d126940f182959a2254b1130387aa141c61a3228a901c24c942c3542a5644586 0 (by decide +kernel) 88
private theorem h77 : ¬Fits 88 0xdffffffffffffffffffec0 0x1e000000000000000000000 0x12929000000000000000000 0x11000000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x78c0f2c6050e26648162c9c50b182caa42ead5265054a94307882a206c5983a18ca5241c5292648e941c18c99266d310181c48d 0 (by decide +kernel) 88
private theorem h78 : ¬Fits 88 0xdffffffffffffffffffec0 0x1e000000000000000000000 0x12900000000000000000000 0x11110000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x141b204879456a8e8c34588094c646992c4460a525069a2a406182c38d27543448a0ca0b8d346090e246481b248870914194902c64f901eb0c913e4048e38495091418587 0 (by decide +kernel) 88
private theorem h79 : ¬Fits 88 0xdfffffffffffffffffffc0 0x1e000000000000000000000 0x12900000000000000000000 0x11000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 88 0xdfffffffffffffffffff80 0x1e780000000000000000000 0x12000000000000000000000 0x11880000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x1215345cc8a4e606112c30a181c1c4202644b1a102868e5250e081844b8f32646081490e132c5450c2c68697523c5080e38a1e207540e1e2d096246498e1a4cc8e3a8880d109ca1238a880d30585994a3c608285c71a5238599329458d30593971828c1b10492101658d0c32a460a3c7158d1060f173638389 0 (by decide +kernel) 88
private theorem h81 : ¬Fits 88 0xdfffffffffffffffffff80 0x1e000000000000000000000 0x12480000000000000000000 0x11880000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x54a0d8a2a587133c5489c1664aa31c2c509446c7982e2469b306461a30987091420b283838c1b1e286972e24d2a20305972e30d984c3c59d5458e0c2a24407 0 (by decide +kernel) 88
private theorem h82 : ¬Fits 88 0xdfffffffffffffffffff80 0x1e000000000000000000000 0x12000000000000000000000 0x11ce2000000000000000008 := by
  exact walk_sound 81 _ _ _ _ 0x5470d1d366139e505cc8e3050e951e2d59c1e60c071454d0f365c8071231514389952b285c60b1e608982e3058a28a4c0f3034a8f145cc8e34ac68c0e2559f2a3849436385943034ca61c3c5202a48a981c2cb141a6900f1630388 0 (by decide +kernel) 88
private theorem h83 : ¬Fits 88 0xdfffffffffffffffffffc0 0x1e000000000000000000000 0x12000000000000000000000 0x11880000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 88 0xdfffffffffffffffffffe0 0x1e000000000000000000000 0x12000000000000000000000 0x11000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 88 0xdffffffffffffffffffff0 0x1e000000000000000000000 0x12000000000000000000000 0x10000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 88 0xfffffffffffffffffffff0 0x1e000000000000000000000 0x12000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 88 0xfffffffffffffffffffff8 0x1e000000000000000000000 0x10000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h88 : ¬Fits 88 0xfffffffffffffffffffbc0 0x1bffff60000000000000000 0x14000000000000000000000 0x10000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x22484101b46943083a5caa712495182aacb9e2ab10244ca152c2a60b995658b244480f1c2e74892309518c424cf94 0 (by decide +kernel) 88
private theorem h89 : ¬Fits 88 0xfffffffffffffffffffbc0 0x1bfd8000000000000000000 0x14050000000000000000000 0x10000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x362c49a165d50d122069952244202490b10405892a3038c991264c09106471212a868b5664d8b30a09092674b8d38953920c64d1238989891e449161e7c8895054e9e504c38c 0 (by decide +kernel) 88
private theorem h90 : ¬Fits 88 0xfffffffffffffffffffbc0 0x1bfd8000000000000000000 0x14000000000000000000000 0x10040000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x2aa0b0d12609282e34e102c40e161c30a242c48c1448488062454999284839b544c4a45448e0726a080f22947915050d1c466c38d206101830a87184c58588 0 (by decide +kernel) 88
private theorem h91 : ¬Fits 88 0xffffffffffffffffffffc0 0x1bfd8000000000000000000 0x14000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 88 0xf5ffffffffffffffffff40 0x1bb76000000000000000000 0x14a00000000000000000000 0x100000000000000000000a0 := by
  exact walk_sound 80 _ _ _ _ 0xa15991a68e0b2c9868a188c712303ca151a9870c127461530250131640e8f246c49c1e64a0a1838a994c686863498b0f265088c326469a28a068f1474b943224ea62238b9f2250e16128d028362c30f1e58ca224508a63050da14268688 0 (by decide +kernel) 88
private theorem h93 : ¬Fits 88 0xf5ffffffffffffffffff40 0x1bb00000000000000000000 0x14a94000000000000000000 0x100000000000000000000a0 := by
  exact walk_sound 80 _ _ _ _ 0x4e605992e306912c2ca2724405243434c0e223ccac206130d162849a1aa091b1ca891122a478d165cb8f22a46aa18384864e5099622286952430ea61c2859b244cc2826714131aacd0c1c18d194c3479b34752ab5298995205141b227061b22b068e12608293a3499a328890c1668c1a1c5cf251c30488 0 (by decide +kernel) 88
private theorem h94 : ¬Fits 88 0xf5ffffffffffffffffffc0 0x1bb00000000000000000000 0x14a00000000000000000000 0x100000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h95 : ¬Fits 88 0xfdffffffffffffffffffc0 0x1bb00000000000000000000 0x14a00000000000000000000 0x10000000000000000000080 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 88 0xffffffffffffffffffffc0 0x1bb00000000000000000000 0x14a00000000000000000000 0x10000000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 88 0xf7fffffffffffffffffec0 0x1bbbb000000000000000000 0x14000000000000000000028 0x10800000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x46648252e4c51b2e50b920e68c9718652901c255155018c8c2868712265430a346838e384c61a224c51b505430d50486992854326305130d48a0b0b 0 (by decide +kernel) 88
private theorem h98 : ¬Fits 88 0xf7fffffffffffffffffec0 0x1bb00000000000000000000 0x14140000000000000000028 0x10800000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x131b3851215165d58d1c98a90326470c1498d10363d49c165d3111e2928b2e6058a2ca498c0c9ca0f365c78a5670aa91418daa2c645962e2cb261c1861b20587953a98c0c1278b11364960b1238c272c613091c30a111e653901a8131256a0d891c70793386c70c2c94d8d365070936a488c14a4e8e2e64789386c91f283c620306cc892a985a7123ce912c50f911e6cd233030507 0 (by decide +kernel) 88
private theorem h99 : ¬Fits 88 0xf7fffffffffffffffffec0 0x1bb00000000000000000000 0x14000000000000000000028 0x10908000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xd2252989923634a971e4542824446262238c901498a0f266480a309c98c0e78911267c80a2a71491182c80d528ce0e404c79930444952a4899e2ca461d3234586 0 (by decide +kernel) 88
private theorem h100 : ¬Fits 88 0xf7ffffffffffffffffffc0 0x1bb00000000000000000000 0x14000000000000000000028 0x10800000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 88 0xffffffffffffffffffffc0 0x1bb00000000000000000000 0x14000000000000000000000 0x10800000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h102 : ¬Fits 88 0xffffffffffffffffffffe0 0x1bb00000000000000000000 0x14000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 88 0xebffffffffffffffffff20 0x1b7ed800000000000000000 0x15400000000000000000000 0x10000000000000000000050 := by
  exact walk_sound 80 _ _ _ _ 0x2b4e6c8182e34c1718284162e30c2518384a01c4cc8a2a9c91038acf985428426262429a30ace1e1a7079a52348963830d241c40c2a2c60f24327d28f20853ab58a890b 0 (by decide +kernel) 88
private theorem h104 : ¬Fits 88 0xebffffffffffffffffff20 0x1b6c0000000000000000000 0x156a8000000000000000000 0x10000000000000000000050 := by
  exact walk_sound 80 _ _ _ _ 0x7152e3cc2b1e315152474a1118acb0f2c4078c0a20a16246d38f186502b54a0a293240814546889f2c3c58a44607964c3c9a824a86281620e1720606291628689 0 (by decide +kernel) 88
private theorem h105 : ¬Fits 88 0xebffffffffffffffffff20 0x1b6c0000000000000000000 0x15400000000000000000000 0x10200000000000000000050 := by
  exact walk_sound 80 _ _ _ _ 0x9c69936512171a90e0f505479b4e4858a4a64615322c7142e38c281c2c5292644b132228c913a4870b1248e0b349088f34a079748305895429528343ce113e4068b3034b0f2a6139b18284292a34b98183cc141a5c88c146940d122d51a3028c181230b16165cc2514307263a3ca2826315961458a0b1a68ca84040405 0 (by decide +kernel) 88
private theorem h106 : ¬Fits 88 0xebffffffffffffffffffa0 0x1b6c0000000000000000000 0x15400000000000000000000 0x10000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 88 0xefffffffffffffffffffa0 0x1b6c0000000000000000000 0x15400000000000000000000 0x10000000000000000000010 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 88 0xeffffffffffffffffffea0 0x1b1b0000000000000000000 0x15550000000000000000000 0x10000000000000000000010 := by
  exact walk_sound 81 _ _ _ _ 0x4058a9650345852090c983a8562a363c5a424509262828496342cb241c28a271a14e251c955aa0a283a9383cb131a2cc222c2caa2422848c 0 (by decide +kernel) 88
private theorem h109 : ¬Fits 88 0xeffffffffffffffffffea0 0x1b000000000000000000000 0x15555500000000000000000 0x10000000000000000000010 := by
  exact walk_sound 81 _ _ _ _ 0x1e1e4ca941658c0d1260c8f1c9878d18ac49f4074d9c48444954478d9d3480d9e487ca10 0 (by decide +kernel) 88
private theorem h110 : ¬Fits 88 0xeffffffffffffffffffea0 0x1b000000000000000000000 0x15550000000000000000000 0x10100000000000000000010 := by
  exact walk_sound 81 _ _ _ _ 0x5284a8e1674c1a1630d0c247051a56a858e124d51a2064d991228d194a2c499542d509143039a4c647152e384972c28b2a1638611324c9aa2830c9c54650241850c893664c091640385 0 (by decide +kernel) 88
private theorem h111 : ¬Fits 88 0xefffffffffffffffffffa0 0x1b000000000000000000000 0x15550000000000000000000 0x10000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 88 0xebffffffffffffffffff00 0x1b36000000000000000006c 0x15ea0000000000000000000 0x10400000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x34a9818694111258d0c248c88856590091e7c88f3220d092c3860a5060617185450d4cb0e101a6ca201e3041b2828da42220d961855328583448b 0 (by decide +kernel) 88
private theorem h113 : ¬Fits 88 0xebffffffffffffffffff00 0x1b00000000000000000006c 0x15ebd400000000000000000 0x10400000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x44587942c2c6943228faa223841b324958f36a8c9c4a608ab2c3c40d4a648182c3449432449a71c24ba5242050c 0 (by decide +kernel) 88
private theorem h114 : ¬Fits 88 0xebffffffffffffffffff00 0x1b00000000000000000006c 0x15ea0000000000000000000 0x10608000000000000000010 := by
  exact walk_sound 79 _ _ _ _ 0x1518245ca9b1c48d8d326880a3c4c9171c6c59c2a38508266071b2c2c5172e294ab1a313991a4c5292e40d152228e95189922b1a20589 0 (by decide +kernel) 88
private theorem h115 : ¬Fits 88 0xebffffffffffffffffff80 0x1b00000000000000000006c 0x15ea0000000000000000000 0x10400000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 88 0xebffffffffffffffffff80 0x1b00000000000000000006c 0x15400000000000000000000 0x10c20000000000000000010 := by
  exact walk_sound 80 _ _ _ _ 0x151a38608981e74c08169cb8e2c5490818acc8f385cc0e1064a952068d281e2052b3234b16202cd0d266079a524050812a8c0d2e7478c245c81a204860a3c4480e2444619166ca0d126542c1a655973a2c508529cc0a564878d306c69e204cd8d106c7143834996144ce1218205a73034c941e38e1a1a68b1710293a8222c487 0 (by decide +kernel) 88
private theorem h117 : ¬Fits 88 0xebffffffffffffffffffa0 0x1b00000000000000000006c 0x15400000000000000000000 0x10400000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 88 0xefffffffffffffffffffa0 0x1b000000000000000000000 0x15400000000000000000000 0x10400000000000000000010 := by
  apply split (p:=82) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h119 : ¬Fits 88 0xefffffffffffffffffffe0 0x1b000000000000000000000 0x15400000000000000000000 0x10000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 88 0xffffffffffffffffffffe0 0x1b000000000000000000000 0x15400000000000000000000 0x10000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 88 0xefffffffffffffffffff80 0x1bff6000000000000000000 0x14000000000000000000014 0x11000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x3ca091a1c6871a284062a3050e0950ac70c10ad42958995202048414284871c2068820283892530613961030b16243090e2c39192207149c409141c109942a58aca0a 0 (by decide +kernel) 88
private theorem h122 : ¬Fits 88 0xefffffffffffffffffff80 0x1bd80000000000000000000 0x14500000000000000000014 0x11000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x263440b95282cc190e5529018a8d271a2c493302ca1a3c9478b127101a30787122c506155060918563880a18a4e0d38492941439114245d210185540e5634587526089530386182454b2b22343963828c282030d1028515101478d2b3838488 0 (by decide +kernel) 88
private theorem h123 : ¬Fits 88 0xefffffffffffffffffff80 0x1bd80000000000000000000 0x14000000000000000000014 0x11440000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x614263434f9924a931320312902870d0f10889922ea090e16554981a549901670c1c146121116203aa4c5088740786971e5ce0d16a4b0d2e9080f2a5869d5438587309080b149ca0b386879d52446953234f271630b94169cc18163c5074a5c89d342c698383ca2424305142c38b2424a522b142c38838a8c0c307150c2080718208090c3048e1e3428409 0 (by decide +kernel) 88
private theorem h124 : ¬Fits 88 0xefffffffffffffffffffc0 0x1bd80000000000000000000 0x14000000000000000000014 0x11000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact h122
  · intro e0 e1 bit; exact h123
private theorem h125 : ¬Fits 88 0xefffffffffffffffffff40 0x1b360000000000000000000 0x14a00000000000000000014 0x11000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x4c50c8b344549b269cc0e3a6068b1288a0f24a080c3c746134c405891498991526c6973434b261e2c4952a40b9a1c5d20e12993ac1e2841c4654c1d1a48d8e14707113430eab523c50b425c99f326048c2e906893230b8e2c8c68a162131d1c5ca0a16a0e0e504c58c2a7460f4c4c516282958d162082a2e38c9a1a2cd18165d3901828c131088f901e50b9e3239214505cf255848486 0 (by decide +kernel) 88
private theorem h126 : ¬Fits 88 0xefffffffffffffffffff40 0x1b000000000000000000000 0x14a94000000000000000014 0x11000000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x5654718302869b224cd8b586c7a2242c506246889d2e3851a303532b5430589546c72c326cc8a0c68c862e8450c1a6081352a8c172050529305058c326891c504030d12a15ac4ca95971e2cc191a5941116311961c6cd0a1a55311165138a1c30488 0 (by decide +kernel) 88
private theorem h127 : ¬Fits 88 0xefffffffffffffffffff40 0x1b000000000000000000000 0x14a00000000000000000014 0x11220000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x15263281512226950d1848c8c366c48b20a8c10365c60b305481c2a7c80c10253181640d11324048e4c48815503861c504448814acb971860d0d16b0691185c718267490e1228d8b2874798248880d1270a8e2aa8e191628406 0 (by decide +kernel) 88
private theorem h128 : ¬Fits 88 0xefffffffffffffffffffc0 0x1b000000000000000000000 0x14a00000000000000000014 0x11000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h127
private theorem h129 : ¬Fits 88 0xeffffffffffffffffffdc0 0x1b0d8000000000000000000 0x14000000000000000000014 0x11880000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x444c59532446a42e3cc141a2c4172e4481a369c70c1468613383cda9205500f142d59a1c68a251e345972830f26202cd994c5030a26688a02434b16165930c1494d223c3c407 0 (by decide +kernel) 88
private theorem h130 : ¬Fits 88 0xeffffffffffffffffffdc0 0x1b000000000000000000000 0x140a0000000000000000014 0x11880000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x2a36508874e6880b4c54899203478a466491a50b070d306861b523c70710acc902e5c70d465871c3430d1c52ac58a0e64d0c2c9080b3aa54981851318165cb8d1c28406 0 (by decide +kernel) 88
private theorem h131 : ¬Fits 88 0xeffffffffffffffffffdc0 0x1b000000000000000000000 0x14000000000000000000014 0x1188c400000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x5904c886ab324cb9a307ce1a3690d8f306060d32645192a9c50c1634e10383ce1d564060e 0 (by decide +kernel) 88
private theorem h132 : ¬Fits 88 0xefffffffffffffffffffc0 0x1b000000000000000000000 0x14000000000000000000014 0x11880000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h129
  · intro e0 bit; exact h130
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 88 0xefffffffffffffffffffe0 0x1b000000000000000000000 0x14000000000000000000014 0x11000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h124
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 88 0xffffffffffffffffffffe0 0x1b000000000000000000000 0x14000000000000000000000 0x11000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h133
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h135 : ¬Fits 88 0xfffffffffffffffffffff0 0x1b000000000000000000000 0x14000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h134
private theorem h136 : ¬Fits 88 0xf7ffffffffffffffffff10 0x18f3c600000000000000000 0x16800000000000000000000 0x10000000000000000000020 := by
  exact walk_sound 81 _ _ _ _ 0x5d21626593111c40d91405091728714191220c8d526499c3670fab228550d1c48a94309860930848a8268ce1a465cda04a493a954b070b 0 (by decide +kernel) 88
private theorem h137 : ¬Fits 88 0xf7ffffffffffffffffff10 0x18e30000000000000000000 0x16ad0000000000000000000 0x10000000000000000000020 := by
  exact walk_sound 81 _ _ _ _ 0x6d19034a06ab08acb0d16211a33464e21588c9171688c9426aca8a127d4121c2ce941e202134034c22262cb8f2c34f26422848c 0 (by decide +kernel) 88
private theorem h138 : ¬Fits 88 0xf7ffffffffffffffffff10 0x18e30000000000000000000 0x16800000000000000000000 0x10200000000000000000020 := by
  exact walk_sound 81 _ _ _ _ 0x152a203c61c1e4cd0d148c7123435519307480d1425299206140e1e6451b2634b98507058910a4f0e3230c182220a981c6d40e1a2d49a1e64b8a2e40418283cbaa1c2c6192c7051c4ca850b305c89b2a8c90b1078e283434484 0 (by decide +kernel) 88
private theorem h139 : ¬Fits 88 0xf7ffffffffffffffffff90 0x18e30000000000000000000 0x16800000000000000000000 0x10000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h136
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 88 0xf3fffffffffffffffffe90 0x18d8c000000000000000000 0x16da0000000000000000000 0x10000000000000000000060 := by
  exact walk_sound 80 _ _ _ _ 0x2b0894d0d148558d325c88b2e5d4141c8c614343cc951a1d38d1ea0c8c3a5890714a4a8f228498d36a86194e343944a44d9d503c589 0 (by decide +kernel) 88
private theorem h141 : ¬Fits 88 0xf3fffffffffffffffffe90 0x18c00000000000000000000 0x16deda00000000000000000 0x10000000000000000000060 := by
  exact walk_sound 80 _ _ _ _ 0xf96244cc0e2858519524c5871c5ce291c3cb293a5c38c4e48c0b36a480c302541452a4917224549b1c64a25483898d 0 (by decide +kernel) 88
private theorem h142 : ¬Fits 88 0xf3fffffffffffffffffe90 0x18c00000000000000000000 0x16da0000000000000000000 0x10100000000000000000060 := by
  exact walk_sound 80 _ _ _ _ 0x953a6303059950b0c8e089c98b2a4860d4858628302cb0d2c2c60412a8b124e68597543070428746924e3c70928a468b1478b8b3244b9e166558d086550d12308971ead596225159d3640d1c1a6c80f182c507 0 (by decide +kernel) 88
private theorem h143 : ¬Fits 88 0xf3ffffffffffffffffff90 0x18c00000000000000000000 0x16da0000000000000000000 0x10000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h141
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 88 0xf7ffffffffffffffffff90 0x18c00000000000000000000 0x16da0000000000000000000 0x10000000000000000000020 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 88 0xf3ffffffffffffffffff00 0x19ff9800000000000000000 0x1680000000000000000005a 0x10400000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x15192268c091470b2c1e24da81e206262c40b971e34b8d2c3cc2620205131e5879728a460e52a890b 0 (by decide +kernel) 88
private theorem h146 : ¬Fits 88 0xf3ffffffffffffffffff00 0x19cc0000000000000000000 0x16ad000000000000000005a 0x10400000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x34652911a494162ea151c1e3132c2c30d113a4058d12747143634917224d50f1a20d1b3a5d40b1054d2a283048a 0 (by decide +kernel) 88
private theorem h147 : ¬Fits 88 0xf3ffffffffffffffffff00 0x19cc0000000000000000000 0x1680000000000000000005a 0x10608000000000000000020 := by
  exact walk_sound 79 _ _ _ _ 0x52a16252c44918182479732306a62a3d496222d4981e58a8c1624d8f2260598207c90b1829417185148c1c50516302cca41a313ab1424927383d61b2c90789146ca221c30d291a28588 0 (by decide +kernel) 88
private theorem h148 : ¬Fits 88 0xf3ffffffffffffffffff80 0x19cc0000000000000000000 0x1680000000000000000005a 0x10400000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h145
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 88 0xf3ffffffffffffffffff80 0x18c00000000000000000000 0x1680000000000000000005a 0x11440000000000000000022 := by
  exact walk_sound 80 _ _ _ _ 0xa94a7363d59a1e34e90246081210a4e1c262048d4c5481b244459d207c90f123941a183cc9a1039499207158e181d51222643982e3441b5074ba83c40e151e20709567871c228c80918acb0b3668617503c48856309981c68a1b203449c2ca4825282038a 0 (by decide +kernel) 88
private theorem h150 : ¬Fits 88 0xf3ffffffffffffffffff90 0x18c00000000000000000000 0x1680000000000000000005a 0x10400000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 88 0xf7ffffffffffffffffff90 0x18c00000000000000000000 0x16800000000000000000000 0x10400000000000000000020 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h150
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h152 : ¬Fits 88 0xf7ffffffffffffffffffd0 0x18c00000000000000000000 0x16800000000000000000000 0x10000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 88 0xffffffffffffffffffffd0 0x18c00000000000000000000 0x16800000000000000000000 0x10000000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 88 0xffffffffffffffffffff50 0x18300000000000000000000 0x16b40000000000000000000 0x10000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x5470b12084cb8f16554121868813186112348b0b19303c8892c645994c3461f40814115024821509ce142a5421b564cea93c7459a3c7951b3aa45921498a8c346460d48686962c2c7042c4c5954c3068a545c5971a5058c2aa478c2a9c58d1458e1124a4a0b346d496141032a503d4181ea0e0c3e5d5a84e448212648d9f1e44c981a9c7aa3674e242228488 0 (by decide +kernel) 88
private theorem h155 : ¬Fits 88 0xffffffffffffffffffff50 0x18000000000000000000000 0x16bd6800000000000000000 0x10000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0xf243098c0b3010ca3526820c3a74792268079d545109e5250916084480d262511d501890924288a12e5931b228c8a34a645a748246954a3478a4c94f1d384d210389489f54213171864586288538a3464c204460b8a1294208129c41d3c6101814645a7224078e 0 (by decide +kernel) 88
private theorem h156 : ¬Fits 88 0xffffffffffffffffffff50 0x18000000000000000000000 0x16b40000000000000000000 0x10200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x2a7d497323901d2040b92103c8a83040b97203c4a42e40b991644a26246d01f3cac68c2a70415322049232a468c5234ba41a2130812305a52c3552a2a38a171251193182d30d185cb8c32a870934684aa1a2c404145941820750181c3cb951c654901e20b903264c113a791983ea51aa3a2cb991a309192a64218282c61a4e54e182e5c88e40acc0c2e9d50e1a5cd9138a870d0828486 0 (by decide +kernel) 88
private theorem h157 : ¬Fits 88 0xffffffffffffffffffffd0 0x18000000000000000000000 0x16b40000000000000000000 0x10000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h154
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 88 0xf7ffffffffffffffffff80 0x18600000000000000000030 0x17e80000000000000000000 0x10800000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x14262c2cb9a163139b26a078a2ea07081a64d8c38a070d30a0c9e4ca8c8a385468b1ea898f2e646102a5869a564060b129d5191a54b0a2c9098b1ca8a8d3668c0a1c808112a5488b30553121420b98166550b1858e0c389078d10706923230e1b206c98816684291c6c71c26214aa1a28487 0 (by decide +kernel) 88
private theorem h159 : ¬Fits 88 0xf7ffffffffffffffffff80 0x18000000000000000000030 0x17ffa000000000000000000 0x10800000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x8cb0e2c6038c204c6164a486883660b8d305128f1c24c99304d51d44995a83e3c79f2a40a183624c91181ce87543041d3c54c973a48b2820206aa2a449971a1cc180e5d5881a3058a 0 (by decide +kernel) 88
private theorem h160 : ¬Fits 88 0xf7ffffffffffffffffff80 0x18000000000000000000030 0x17e80000000000000000000 0x10c20000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x12184a88911404881226406272c647252240e0f0e350182058d0c385090e445050d10549283a34d242838d143c547a64874e0b14a0b191454d104c5899852445292e34aa522385993a3cba522314172454b0e1854d0e32a878a1620c974e3479c4e64b0b465c51c1a7c9162c389a522345aa3830b99185120f1a60e0c2a5c7172a2928f1620389 0 (by decide +kernel) 88
private theorem h161 : ¬Fits 88 0xf7ffffffffffffffffffc0 0x18000000000000000000030 0x17e80000000000000000000 0x10800000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 88 0xf7fffffffffffffffffdc0 0x180c0000000000000000030 0x16800000000000000000000 0x11880000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x283854ca9363c42a323951c329c688161d41722589101c68c201a3cc8f503438814a8c8e305c50c2c5c69a2e9470a1630b97165948f149c98c385460b2c685144a48608246071716505292234386 0 (by decide +kernel) 88
private theorem h163 : ¬Fits 88 0xf7fffffffffffffffffdc0 0x18000000000000000000030 0x168b4000000000000000000 0x11880000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x30a4d0d2460b0e1464e0f364d410182d211266530c207432846b0b0c2a950aa4c5c90e566499d322c31a1894b0b0e28688 0 (by decide +kernel) 88
private theorem h164 : ¬Fits 88 0xf7fffffffffffffffffdc0 0x18000000000000000000030 0x16800000000000000000000 0x1188c400000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x3cf233a7cb112a68e9a1ca8e8f5474d24244462752645a9305462a3428b281e2d52a226910f161c40d 0 (by decide +kernel) 88
private theorem h165 : ¬Fits 88 0xf7ffffffffffffffffffc0 0x18000000000000000000030 0x16800000000000000000000 0x11880000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h162
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 88 0xf7ffffffffffffffffffd0 0x18000000000000000000030 0x16800000000000000000000 0x10800000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 88 0xffffffffffffffffffffd0 0x18000000000000000000000 0x16800000000000000000000 0x10800000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h168 : ¬Fits 88 0xfffffffffffffffffffff0 0x18000000000000000000000 0x16800000000000000000000 0x10000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h153
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 88 0xffffffffffffffffffff80 0x19ef3000000000000000000 0x14000000000000000000000 0x12000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x465c81836386973e3cd212238417383ce0d36505883254697425101b44a962b18283994a706952e346273040b2320383a2223c89b0e5d491148490c389ca0b108909242847112c70522229078d3478c9d3880809 0 (by decide +kernel) 88
private theorem h170 : ¬Fits 88 0xffffffffffffffffffff80 0x19cc0000000000000000000 0x14500000000000000000000 0x12000000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x283868a242a48ca926253191a64a90122d392225cb0e1a5ce8b2c9c80d122929a1e6881b2e9478c16acd134a386993634c2b1a24b9e4e6060a1088a93289c88e2a9882b567091b1e4500c3864c0c10295992064a8a166ca0e368078a18248282e24a1a1828c951468f9016352932454c0c125938e1660f092e9d50a1874c9c3434407 0 (by decide +kernel) 88
private theorem h171 : ¬Fits 88 0xffffffffffffffffffff80 0x19cc0000000000000000000 0x14000000000000000000000 0x12480000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x3c74c9b343c897182929a2074c0c1624f12205cc8c1e64e0c368480e1620b293c38c19102cc9d165d0901a28a17225ce0f307d40c1498ca14040487 0 (by decide +kernel) 88
private theorem h172 : ¬Fits 88 0xffffffffffffffffffffc0 0x19cc0000000000000000000 0x14000000000000000000000 0x12000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h171
private theorem h173 : ¬Fits 88 0xf7ffffffffffffffffff40 0x19b30000000000000000000 0x14a00000000000000000000 0x12000000000000000000024 := by
  exact walk_sound 81 _ _ _ _ 0x264c5c5a5364c5183238e22243461d2248c2a1838b9a1a6d30f1828c971a453141860e26342c3094aacb942c60706165152b4e5468b4c6c7172c40589506449d3238d984e3c50c4c4c896323049a52445943244e281c243253040ea81844b141c55512564c688 0 (by decide +kernel) 88
private theorem h174 : ¬Fits 88 0xf7ffffffffffffffffff40 0x19800000000000000000000 0x14a94000000000000000000 0x12000000000000000000024 := by
  exact walk_sound 81 _ _ _ _ 0x425472730404182e406ab3644b971a28b193e347863038b8a563040b1c44794223069c3418c2b1c345184e515a73a60b2b3240c971434b183a34c0c283c30816354991c54a8c3868c861028d993220b252228d93245cf8e1818589 0 (by decide +kernel) 88
private theorem h175 : ¬Fits 88 0xf7ffffffffffffffffff40 0x19800000000000000000000 0x14a00000000000000000000 0x12240000000000000000024 := by
  exact walk_sound 81 _ _ _ _ 0x293aa0c963a5089a185cd181c2149c1c58b11102d51a1e647ab263452a284949a186558f162151a1c50a0f1864c112eac80816251a91e386972238e9b1230f93226059726406085834a1a1c6958e10755922c605941290990324c48c30987aa1634506 0 (by decide +kernel) 88
private theorem h176 : ¬Fits 88 0xf7ffffffffffffffffffc0 0x19800000000000000000000 0x14a00000000000000000000 0x12000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h174
  · intro e0 e1 bit; exact h175
private theorem h177 : ¬Fits 88 0xffffffffffffffffffffc0 0x19800000000000000000000 0x14a00000000000000000000 0x12000000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 88 0xf7fffffffffffffffffec0 0x19998000000000000000000 0x14000000000000000000028 0x12900000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x28904951654c8b1a9098f2e8c7101498b11383ce901a289171e6910c1c2439c2c4049d1e6c99e244059f2e409291e34c9452388072c547945440597542d48c0e24d122a60b20584cc895650506 0 (by decide +kernel) 88
private theorem h179 : ¬Fits 88 0xf7fffffffffffffffffec0 0x19800000000000000000000 0x14140000000000000000028 0x12900000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xa4b19362d49a1a18f9024687143430915202c30954489982e1869c5638a8e1a5d48e121858a467471c342c6273238a981c18dab222c4ac263091f2038a9b4c5c9a72644c1612307a8303d4171a58a090c2cd94165d3091c30507 0 (by decide +kernel) 88
private theorem h180 : ¬Fits 88 0xf7fffffffffffffffffec0 0x19800000000000000000000 0x14000000000000000000028 0x12929000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x72148a53952894c112aa4a164c4c6a9325cb0f0e30f14266128e2224d9520648965638b19502848c0c5d39c1c64d191828c193230c25203848b 0 (by decide +kernel) 88
private theorem h181 : ¬Fits 88 0xf7ffffffffffffffffffc0 0x19800000000000000000000 0x14000000000000000000028 0x12900000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 88 0xffffffffffffffffffffc0 0x19800000000000000000000 0x14000000000000000000000 0x12900000000000000000000 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h183 : ¬Fits 88 0xffffffffffffffffffffe0 0x19800000000000000000000 0x14000000000000000000000 0x12000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h172
  · intro e0 bit; exact h177
  · intro e0 e1 bit; exact h182
private theorem h184 : ¬Fits 88 0xfbffffffffffffffffff20 0x1870c000000000000000000 0x15400000000000000000000 0x12000000000000000000048 := by
  exact walk_sound 81 _ _ _ _ 0x13941aa070f3a246282e30b151824b26583c28a549cf111c40b8f289c90d34a558c32753970a245a82838c1b1c28b1c1e6d310122cd28343ce0b28405182840b281c2c4851c4c90b5264e990a30e1b4e2c7094438917302459c2c7080c1464c194a3c5201e455295640688 0 (by decide +kernel) 88
private theorem h185 : ¬Fits 88 0xfbffffffffffffffffff20 0x18600000000000000000000 0x156a8000000000000000000 0x12000000000000000000048 := by
  exact walk_sound 81 _ _ _ _ 0x11191a94a15167071830a868f1830a95125150c1a3d5135430a272e6828b1484b902c6048c306c49a4e4068a248cc283859092226459a4e4060e50ad5961e2d51e205511114312ab2c34e151430d192a30da81a2c488 0 (by decide +kernel) 88
private theorem h186 : ¬Fits 88 0xfbffffffffffffffffff20 0x18600000000000000000000 0x15400000000000000000000 0x12240000000000000000048 := by
  exact walk_sound 81 _ _ _ _ 0x1595302cc181c4939818612961ca15273630c8f384c70b12a0d8d583c8191c25491245950f1c2d42a4e6c61732308a0282c51e1e5149a186540d16244284e7c9921460b0f189c8923430da720344aa562d4981c30f94226cc0e165ce8c2a9c78b12909911ca0a10306471a189c90e4a8d4ab1e28405 0 (by decide +kernel) 88
private theorem h187 : ¬Fits 88 0xfbffffffffffffffffffa0 0x18600000000000000000000 0x15400000000000000000000 0x12000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h184
  · intro e0 bit; exact h185
  · intro e0 e1 bit; exact h186
private theorem h188 : ¬Fits 88 0xffffffffffffffffffffa0 0x18600000000000000000000 0x15400000000000000000000 0x12000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 88 0xffffffffffffffffffffa0 0x18000000000000000000000 0x15550000000000000000000 0x12000000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x184e747111454b8f1858f0e3c9878c16609923238b932030cab1ca4b2054a4e8d546469c382c4051e284993248e102c6451d3e3c58e3894d0f5664a96309cf991aa0b1312acd1338508093868d8e202050c306059e4c3c61c5060d2a3028c96122c69e3240e991434c181270d2b1c286085658615263c6932c34a2320385232c48b151a2cf29582c81b22a440a1824287 0 (by decide +kernel) 88
private theorem h190 : ¬Fits 88 0xfbffffffffffffffffff80 0x18000000000000000000060 0x15ea0000000000000000000 0x12480000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x26794a12c4c5a02c44f17223049a1650b8f3a595901a290972044e8d144cd193a4470b2aac99944ad2171e64b0f1644488 0 (by decide +kernel) 88
private theorem h191 : ¬Fits 88 0xfbffffffffffffffffff80 0x18000000000000000000060 0x15400000000000000000000 0x12da4000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x80ea51e54d263e40f15243141916a4f93189c8122a5488b586c79e24283891a5139616a8a901a58b90248888e1290b10309888c3c5c617443868a0e5d42a4e5069a1660c8e20a0d8f2e48d911c304a73234b1a1a28c95403480b2e586134e3c522306061428a150a1624388 0 (by decide +kernel) 88
private theorem h192 : ¬Fits 88 0xfbffffffffffffffffffa0 0x18000000000000000000060 0x15400000000000000000000 0x12480000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 88 0xffffffffffffffffffffa0 0x18000000000000000000000 0x15400000000000000000000 0x12480000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact h192
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h194 : ¬Fits 88 0xffffffffffffffffffffe0 0x18000000000000000000000 0x15400000000000000000000 0x12000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h188
  · intro e0 bit; exact h189
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 88 0xfdffffffffffffffffff40 0x18f18000000000000000000 0x140000000000000000000a0 0x13200000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0xe292c24a1a1028a9614491101834f1826607194e30c88542868b4c8ca29505868a5850793504850c4e3890a3430b12142958b1a254102494e8a329d50f1694c122c5490c344d291147538f4eac60d1070b11346c8193a30b9f20344a63438d0f30313921e28b924e3c81a4e38d271a284882a74a1f244888f4a58586 0 (by decide +kernel) 88
private theorem h196 : ¬Fits 88 0xfdffffffffffffffffff40 0x18300000000000000000000 0x140000000000000000000a0 0x13b90000000000000000000 := by
  exact walk_sound 81 _ _ _ _ 0x8501c3c9ce0e266081c342849d2650da924347a22e30a9a2438b131e6d40e122c319527c81d2e24ca0202c6a5404cb281e2ce181a9cc0f2c2891d205d50a1824308 0 (by decide +kernel) 88
private theorem h197 : ¬Fits 88 0xfdffffffffffffffffff60 0x18300000000000000000000 0x140000000000000000000a0 0x13200000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h195
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 88 0xffffffffffffffffffff60 0x18300000000000000000000 0x14000000000000000000000 0x13200000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h199 : ¬Fits 88 0xffffffffffffffffffff60 0x18000000000000000000000 0x14280000000000000000000 0x13200000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x1740a4c1a249cb8f5454a0a2284c91303cc91345080a1280b103838e1b207888e144c90e207490f2e5859b505860a1220c24384902b5870a101e68d15329551556b078e1e44a11424881734851a520513981464b09165ce05328c80a1838c29285939638a4c8b566060e56707192aac88e1625498342c6a83230ca81c2c4a928408a5203139b4ea460b1414406 0 (by decide +kernel) 88
private theorem h200 : ¬Fits 88 0xffffffffffffffffffff60 0x18000000000000000000000 0x14000000000000000000000 0x13264000000000000000000 := by
  exact walk_sound 83 _ _ _ _ 0x2134383192aa8b1942595ac3058a8e36a0d8c4270d152674e132a3c8902a6cf1f2648a214448f2a2a6068c2e50b204e3860b4274a9e3854a143e511131864b263438cab1a185894c74e9c2848c111258e932440991122d3132079412164ca1b3240aa0226530c162440a 0 (by decide +kernel) 88
private theorem h201 : ¬Fits 88 0xffffffffffffffffffffe0 0x18000000000000000000000 0x14000000000000000000000 0x13200000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h198
  · intro e0 bit; exact h199
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 88 0xfffffffffffffffffffff0 0x18000000000000000000000 0x14000000000000000000000 0x12000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h183
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 88 0xfffffffffffffffffffff8 0x18000000000000000000000 0x14000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact h168
  · intro e0 e1 bit; exact h202
private theorem h204 : ¬Fits 88 0xfffffffffffffffffffffc 0x18000000000000000000000 0x10000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h205 : ¬Fits 88 0xfffffffffffffffffffffe 0x10000000000000000000000 0x10000000000000000000000 0x10000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h204
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 88 3 := initial h205
end KG88At88

namespace KB88
theorem forced_88 : ¬TargetSums.Avoidable 88 3 := KG88At88.result
end KB88


theorem TargetSums.composite_88 : TargetSums.composite_88.Statement := KB88.forced_88
