import TargetSums.Statements

namespace KPrime103Sum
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
end KPrime103Sum

namespace KPrime103Sum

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

end KPrime103Sum

namespace KPrime103Sum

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
end KPrime103Sum

namespace KPrime103Guided103
open KPrime103Sum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private abbrev m0 : Nat := 0x80000000000000000000000000
private abbrev m1 : Nat := 0x90000000000000000000000000
private abbrev m2 : Nat := 0xaa000000000000000000000000
private abbrev m3 : Nat := 0x99000000000000000000000000
private abbrev m4 : Nat := 0xc0000000000000000000000000
private abbrev m5 : Nat := 0xfe000000000000000000000000
private abbrev m6 : Nat := 0xf0000000000000000000000000
private abbrev m7 : Nat := 0xa0000000000000000000000000
private abbrev m8 : Nat := 0xd8000000000000000000000000
private abbrev m9 : Nat := 0xff000000000000000000000000
private abbrev m10 : Nat := 0xdd800000000000000000000000
private abbrev m11 : Nat := 0xa5000000000000000000000000
private abbrev m12 : Nat := 0x88000000000000000000000000
private abbrev m13 : Nat := 0xb4000000000000000000000000
private abbrev m14 : Nat := 0x86100000000000000000000000
private abbrev m15 : Nat := 0x80000000000000000000000008
private abbrev m16 : Nat := 0xc6000000000000000000000000
private abbrev m17 : Nat := 0x82000000000000000000000020
private abbrev m18 : Nat := 0x81000000000000000000000008
private abbrev m19 : Nat := 0x94800000000000000000000000
private abbrev m20 : Nat := 0xfff00000000000000000000000
private abbrev m21 : Nat := 0x75ffffffffffffffffffffff00
private abbrev m22 : Nat := 0xf7800000000000000000000000
private abbrev m23 : Nat := 0x84000000000000000000000000
private abbrev m24 : Nat := 0xa0000000000000000000000014
private abbrev m25 : Nat := 0xdec00000000000000000000000
private abbrev m26 : Nat := 0xce600000000000000000000000
private abbrev m27 : Nat := 0xbf400000000000000000000000
private abbrev m28 : Nat := 0xcc000000000000000000000000
private abbrev m29 : Nat := 0x82000000000000000000000000
private abbrev m30 : Nat := 0x8a200000000000000000000000
private abbrev m31 : Nat := 0x82000000000000000000000010
private abbrev m32 : Nat := 0x80000000000000000000000088
private abbrev m33 : Nat := 0x6effffffffffffffffffffff00
private abbrev m34 : Nat := 0xb5a00000000000000000000000
private abbrev m35 : Nat := 0xc1800000000000000000000000
private abbrev m36 : Nat := 0x90000000000000000000000048
private abbrev m37 : Nat := 0xfff80000000000000000000000
private abbrev m38 : Nat := 0x80000000000000000000000040
private abbrev m39 : Nat := 0x8a200000000000000000000022
private abbrev m40 : Nat := 0x91200000000000000000000048
private abbrev m41 : Nat := 0x88000000000000000000000008
private abbrev m42 : Nat := 0xd800000000000000000000006c
private abbrev m43 : Nat := 0xb400000000000000000000005a
private abbrev m44 : Nat := 0xc0000000000000000000000030
private abbrev m45 : Nat := 0xffff0000000000000000000000
private abbrev m46 : Nat := 0x7dffffffffffffffffffffff80
private abbrev m47 : Nat := 0x80000000000000000000000060
private abbrev m48 : Nat := 0x79fffffffffffffffffffffb80
private abbrev m49 : Nat := 0x84000000000000000000000042
private abbrev m50 : Nat := 0x79ffffffffffffffffffffff80
private abbrev m51 : Nat := 0x6ffffffffffffffffffffff760
private abbrev m52 : Nat := 0x6fffffffffffffffffffffff60
private abbrev m53 : Nat := 0x6effffffffffffffffffffff20
private abbrev m54 : Nat := 0x6cffffffffffffffffffffff00
private abbrev m55 : Nat := 0xf1e00000000000000000000000
private abbrev m56 : Nat := 0x6ffffffffffffffffffffffec0
private abbrev m57 : Nat := 0x6f7ffffffffffffffffffffe40
private abbrev m58 : Nat := 0x88000000000000000000000118
private abbrev m59 : Nat := 0x7fffffffffffffffffffffffc0
private abbrev m60 : Nat := 0x7afffffffffffffffffffffe40
private abbrev m61 : Nat := 0x7bfffffffffffffffffffffec0
private abbrev m62 : Nat := 0xa0000000000000000000000028
private abbrev m63 : Nat := 0x7fffffffffffffffffffffffe0
private abbrev m64 : Nat := 0xdb600000000000000000000000
private abbrev m65 : Nat := 0xaa0000000000000000000000aa
private abbrev m66 : Nat := 0xaaa80000000000000000000000
private abbrev m67 : Nat := 0xa5000000000000000000000014
private abbrev m68 : Nat := 0x8c400000000000000000000000
private abbrev m69 : Nat := 0xc00000000000000000000000c0
private abbrev m70 : Nat := 0xc3000000000000000000000000
private abbrev m71 : Nat := 0x7ffffffffffffffffffffffff0
private abbrev m72 : Nat := 0x91200000000000000000000000
private abbrev m73 : Nat := 0x8200000000000000000000008a
private abbrev m74 : Nat := 0x90000000000000000000000090
private abbrev m75 : Nat := 0xf7ef0000000000000000000000
private abbrev m76 : Nat := 0x6effffffffffffffffffffff40
private abbrev m77 : Nat := 0xf00000000000000000000000f0
private abbrev m78 : Nat := 0x90900000000000000000000000
private abbrev m79 : Nat := 0x88880000000000000000000008
private abbrev m80 : Nat := 0xf0f00000000000000000000000
private abbrev m81 : Nat := 0x8c400000000000000000000008
private abbrev m82 : Nat := 0x92400000000000000000000000
private abbrev m83 : Nat := 0x800000000000000000000000a0
private abbrev m84 : Nat := 0xa0a00000000000000000000028
private abbrev m85 : Nat := 0x7bffffffffffffffffffffffc0
private abbrev m86 : Nat := 0x80000000000000000000000010
private abbrev m87 : Nat := 0x80000000000000000000000020
private abbrev m88 : Nat := 0xc0000000000000000000000060
private abbrev m89 : Nat := 0xa00000000000000000000000a0
private abbrev m90 : Nat := 0x80080000000000000000000000
private abbrev m91 : Nat := 0x80400000000000000000000040
private abbrev m92 : Nat := 0x88000000000000000000000044
private abbrev m93 : Nat := 0x75ffffffffffffffffffffff80
private abbrev m94 : Nat := 0xfe1fc000000000000000000000
private abbrev m95 : Nat := 0x79ffffffffffffffffffffff90
private abbrev m96 : Nat := 0x8c400000000000000000000046
private abbrev m97 : Nat := 0xfffc0000000000000000000000
private abbrev m98 : Nat := 0x6effffffffffffffffffffff60
private abbrev m99 : Nat := 0x92400000000000000000000092
private abbrev m100 : Nat := 0x9dc80000000000000000000000
private abbrev m101 : Nat := 0x99320000000000000000000000
private abbrev m102 : Nat := 0x96d20000000000000000000000
private abbrev m103 : Nat := 0x7affffffffffffffffffffff40
private abbrev m104 : Nat := 0xa54a0000000000000000000000
private abbrev m105 : Nat := 0xdffb0000000000000000000000
private abbrev m106 : Nat := 0xaf500000000000000000000000
private abbrev m107 : Nat := 0xa2800000000000000000000014
private abbrev m108 : Nat := 0xd9b00000000000000000000000
private abbrev m109 : Nat := 0xc7180000000000000000000000
private abbrev m110 : Nat := 0xb6d00000000000000000000000
private abbrev m111 : Nat := 0xc3000000000000000000000030
private abbrev m112 : Nat := 0xa2800000000000000000000000
private abbrev m113 : Nat := 0xcd980000000000000000000000
private theorem h0 : ¬Fits 103 0x7fffffffffffffffffffffefb0 0xffffff80000000000000000000 m0 m0 := by
  exact walk_sound 98 _ _ _ _ 0x9d5114aa159448b11925a5470e247999b0a495266624db2347c9944c4951528393132c88e9c4ac8d9f223d0075e64eaa4a697a01488e8f443cf8758250102cb8e111094793449158d4c8c5a138b8d8a0a951162e6c916343901b583541950418084e717a8167c42c1e291ad4c450a13464f18 0 (by decide +kernel) 103
private theorem h1 : ¬Fits 103 0x7ff7ffffffffffffffffffe7b0 0xffffff00000000000000000000 m90 0x80000000000000000000001000 := by
  exact walk_sound 96 _ _ _ _ 0xc9b36887973cc4e115eb8c8d3670910347083042a471312451945684d042a6939c207c99e4a708193895814107cb9d42483ac323cda00e8152736951a2227138e621cd9938c8896202020e5cc15933c4cf983668f124a44e8d269d22064b0a093234a321044fb13894c884a8489c4c94ca5641c7a6425152964c4a8a 0 (by decide +kernel) 103
private theorem h2 : ¬Fits 103 0x7ff7ffffffffffffffffffe7b0 m37 0x80180100000000000000000000 0x80000000000000000000001000 := by
  exact walk_sound 96 _ _ _ _ 0x26363d6992c391122254f90223c6a3508cf905eb879b14886953688e1256890204464c0e323d1333e9c90d24944305e9d1a158b10301010f11504c517 0 (by decide +kernel) 103
private theorem h3 : ¬Fits 103 0x7ff7ffffffffffffffffffe7b0 m37 m90 0x80100000000000000000001002 := by
  exact walk_sound 96 _ _ _ _ 0x1319386cc1c384cc9c0814e1a564c40724492115c50b8f32b8b9f263c70d486891e261082a3c4c39962c439b5a40a893a60a174054f9f0a6cfa52e85013406110d46859972ccc2112e4ce893acc78e0a98995345c71b464c7853a6c9264ecc9840e84e9434b49153258a9144c86915240a09387199d229499e1c10f9a604c39b405cb27424840a 0 (by decide +kernel) 103
private theorem h4 : ¬Fits 103 0x7ff7ffffffffffffffffffefb0 m37 m90 0x80000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 103 0x7fffffffffffffffffffffefb0 m37 m90 m0 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 103 0x7fffffffffffffffffffffffb0 m37 m0 m0 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 103 0x7dfffffffffffffffffffffd80 0xffffff80000000000000000000 m29 m38 := by
  exact walk_sound 95 _ _ _ _ 0xbad385cc111e38c1f1a78f9346606872c8199722812ab60c442c54c0c0b38a0e8b3875021665c597467c72064446101068c9f34787193c3d4af20957a036415111c8569d4c5cc0f16649945a8cd2b4254da54c9d012 0 (by decide +kernel) 103
private theorem h8 : ¬Fits 103 0x7dfffffffffffffffffffffd80 m45 0x82410000000000000000000000 m38 := by
  exact walk_sound 95 _ _ _ _ 0x6cc135c3470d1860a112e388a21ab992b50c859f3c6cb1f16ad8a4109cf15428c62052406953c5ce332c2111d5878e9446686196434d22527070f 0 (by decide +kernel) 103
private theorem h9 : ¬Fits 103 0x7dbffffffffffffffffffffc80 0xffffff00000000000000000000 0x82000000000000000000000208 m91 := by
  exact walk_sound 93 _ _ _ _ 0x1e265d91e1654e9e3a3851a2e8051948588074040a9e1cc8f1b4e50707205d01c4ca9993141ca0e5c952322a4058e562d0ad62c173230c8d8d 0 (by decide +kernel) 103
private theorem h10 : ¬Fits 103 0x7dbffffffffffffffffffffc80 m45 0x8282000000000000000000020a m91 := by
  exact walk_sound 93 _ _ _ _ 0x2cc96146c6151e78a0f667099a387c5195a4c58d32886a4382c39f6048e30241c519422ce332830c9d5a7878e 0 (by decide +kernel) 103
private theorem h11 : ¬Fits 103 0x7dbffffffffffffffffffffc80 m45 0x82000000000000000000000208 0x80c04000000000000000000040 := by
  exact walk_sound 93 _ _ _ _ 0x205ec0e90628089e303912f242c7ab3444f141c3ce103238db3182998b348051b2a3879f1e80a8c44a888a163581e2c84f9c1c34b9a28b13a74244587 0 (by decide +kernel) 103
private theorem h12 : ¬Fits 103 0x7dbffffffffffffffffffffd80 m45 0x82000000000000000000000208 m91 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 103 0x7dfffffffffffffffffffffd80 m45 m29 m91 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h14 : ¬Fits 103 m46 m45 m29 m38 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 103 0x75dffffffffffffffffffffb80 0xfffffc00000000000000000000 m30 0x80000000000000000000000450 := by
  exact walk_sound 93 _ _ _ _ 0x5850a983e347193c40d2f203849b3a80798643590c1c20e1f1c658981a64a8f3ac46103898e22221cf2e3254c915c5479f3278a9d442129c544090d268101a3a9c78d50c4b0b 0 (by decide +kernel) 103
private theorem h16 : ¬Fits 103 0x75dffffffffffffffffffffb80 m20 0x8a228800000000000000000000 0x80000000000000000000000450 := by
  exact walk_sound 93 _ _ _ _ 0x56649203c3c72e3a34f2b2a444133038ea11a20c321c795111041914128c9904234e092454a9636c49083ac4a091c1cf201a88d0c1274d0c3ca89891074f0f3ca498938a89b0122039c563d41d306c7993e5071738b43b15eccfa02c74a201c751275a5080b 0 (by decide +kernel) 103
private theorem h17 : ¬Fits 103 0x75dfffffffffffffffffffff80 m20 m30 0x80000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h18 : ¬Fits 103 0x7ddfffffffffffffffffffff80 m20 m30 0x80000000000000000000000440 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 103 m46 m20 m30 m38 := by
  apply split (p:=93) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 103 m21 0xffffe000000000000000000000 m31 m92 := by
  exact walk_sound 94 _ _ _ _ 0x4d1ab328881b489ce1242c979f24692985440a0846c979f5820b1d289cb0e2a7cea136405174ea4ca2205d1a0247d9312e60e1f30a0b1014858332e70d233e60e982c4051938816921c20c9d385d9965e74f192c68a0954b84ae60c4c0c 0 (by decide +kernel) 103
private theorem h21 : ¬Fits 103 m21 m20 0x83040000000000000000000010 m92 := by
  exact walk_sound 94 _ _ _ _ 0xa58ae323c62b383d09720385ac2e50e9c1c3cd9926694931e2c52a424ce9a1a447963a38eac2c3051e3240fb02230d2e1e38caa1a3050b10b0f92366480c3e9071f5e4468a5c5ca1b603461e383980f1420d9b146980f1a6d48d4a60bad3234eb21c308273258f2222210984a5890c16649a94050e124658790388c42058485993640e256450689 0 (by decide +kernel) 103
private theorem h22 : ¬Fits 103 m21 m20 m31 0x89100000000000000000000044 := by
  exact walk_sound 94 _ _ _ _ 0x6048d982ea4c94386468a627489a645450834806243030510587472e3e446ac3e48c1b263442c3444e9d1c20e191c79791103052836510221434ca2146929620304af3e58d8d425c809388049a4e547885864b1d423841e3c34eb1222049b42350311c20a9c5e4048c327caaf387c415603c4ae665050b 0 (by decide +kernel) 103
private theorem h23 : ¬Fits 103 m93 m20 m31 m92 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 103 m46 m20 m29 m92 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h25 : ¬Fits 103 0x7dffffffffffffffffffffff90 m20 m29 m38 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 103 0x79effffffffffffffffffff780 0xfffffc00000000000000000000 m14 0x80000000000000000000000860 := by
  exact walk_sound 93 _ _ _ _ 0x5a58a9d362462f3e558141c34da2208d98f12659916434607606ca1c3840d322430397424902a26384a53a746172c443972c3cbaa263901c3a71112105171f2a7cfae2a3cda05c389173a6190f1c249173c68ca822715a65084a0a 0 (by decide +kernel) 103
private theorem h27 : ¬Fits 103 0x79effffffffffffffffffff780 m94 0x8e710000000000000000000000 0x80000000000000000000000860 := by
  exact walk_sound 93 _ _ _ _ 0x42788a542412973080c0d181ce0e608089f146510d3a51893142441e3c8049e643852048cc68c3c61909141c920267cb9130b0a0d3c6112c122840f 0 (by decide +kernel) 103
private theorem h28 : ¬Fits 103 0x79effffffffffffffffffff780 m94 m14 0x880000000000000000000008e6 := by
  exact walk_sound 93 _ _ _ _ 0xcd00f3470d912068f103c75911147d00a309890e102560e307481d228ca101474f1d1c7959118212163060d901480aa72838497566109f6068687 0 (by decide +kernel) 103
private theorem h29 : ¬Fits 103 0x79effffffffffffffffffff790 m94 m14 0x80000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 103 0x79fffffffffffffffffffff790 m94 m14 m47 := by
  apply split (p:=92) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 103 0x79fffffffffffffffffffff790 m5 0x8610c200000000000000000000 m47 := by
  exact walk_sound 95 _ _ _ _ 0x199714598181c68d953a6478a185ce8f3828e2c1e3868f2e44c9a2a8158d406ca0d542182f2691391329d3245844b10 0 (by decide +kernel) 103
private theorem h32 : ¬Fits 103 0x79fffffffffffffffffffff790 m5 m14 0x80100000000000000000000060 := by
  exact walk_sound 95 _ _ _ _ 0x314444f185c709a11c28f9a209091a2e4cfac1c346095c8891e343868e307c69c36346093a6c89e644460a10bcf8e406c60f36687235e3c68a445cc1b2e4051332c890f1030c9a1e81591206cf0c3abc90d38bcc221028487 0 (by decide +kernel) 103
private theorem h33 : ¬Fits 103 m95 m5 m14 m47 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 103 0x7dffffffffffffffffffffff90 m5 m14 m38 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 103 m48 0xfffff800000000000000000000 m17 m49 := by
  exact walk_sound 94 _ _ _ _ 0x32a1013668112c2a1c61d3624f30201d02d26206ad443cc172450e983a40eaf283c495606c9222ec0e0e 0 (by decide +kernel) 103
private theorem h36 : ¬Fits 103 m48 0xffe00000000000000000000000 0x82208000000000000000000020 m49 := by
  exact walk_sound 94 _ _ _ _ 0x5eb4e0f1a7959d1e3961f26786a45c487885870b202ca8a101e3cb1d1a79591188ce0c66bc70b305ca1b544860e106149632414161838d8e56cc80b101ca93287ce0716783b32638fac26814965e80d1f16410102e7c61d2690a0e163d31f2678e871a54ba266586223470d911c60fa13c40589 0 (by decide +kernel) 103
private theorem h37 : ¬Fits 103 m48 0xffe00000000000000000000000 m17 0x84210000000000000000000042 := by
  exact walk_sound 94 _ _ _ _ 0x6650c1b1eb9097546499b40346313644e2e242c42c3440d9b202d0a05e405880e90b183c58b100e2cd9c0e717921a2070f5ea8b911848e1c2039619268461f34b8a0e1a215172a7081a362ccaa263071b3a2cc2e1c34d301abc70c101d89e247900e1688c0e465881910656131c1cc1c28819901669690603522022585a5341c789 0 (by decide +kernel) 103
private theorem h38 : ¬Fits 103 m50 0xffe00000000000000000000000 m17 m49 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 103 0x71fffffffffffffffffffffb80 0xfe3f8000000000000000000000 m39 0x84000000000000000000000052 := by
  exact walk_sound 93 _ _ _ _ 0x627478e4059711124189922718911c216122c78d8d1274d0932b898d106cb11525d4a320303ac4a608093c7860e346c69b604060f5058931421cbac2440d15245588c2048ea1667088b 0 (by decide +kernel) 103
private theorem h40 : ¬Fits 103 0x71fffffffffffffffffffffb80 m5 0x8a228800000000000000000022 0x84000000000000000000000052 := by
  exact walk_sound 93 _ _ _ _ 0x20c0e0b28789201230e1b4e407a4604840d20850ae244c9184088e1e5a6069a443458f2ec4b94388039b664840b5054a213e30eb31e2c48e 0 (by decide +kernel) 103
private theorem h41 : ¬Fits 103 0x71fffffffffffffffffffffb80 m5 m39 0x84210000000000000000000052 := by
  exact walk_sound 93 _ _ _ _ 0x3034509194434ab13640d98262c3af3644f17243599e2088c0d1884c312430587103181f2458d1230c080c1070b9f284cd31266970d1820709 0 (by decide +kernel) 103
private theorem h42 : ¬Fits 103 0x71ffffffffffffffffffffff80 m5 m39 0x84000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 103 m50 m5 m39 m49 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 103 0x71fffffffffffffffffffffd80 0xfe7f0000000000000000000000 0x82000000000000000000000030 m96 := by
  exact walk_sound 93 _ _ _ _ 0xc581d362c7ad3850d32202c69d60748223c60b10161c922664c68862cd7b2324c7323248b3028305ad2258f8e667cdad24386085c54b1c3a3842d383d6931c2ce935a4869538b480b181d114327568e2688c133e3ce1d0e756921834f225e8080a 0 (by decide +kernel) 103
private theorem h45 : ¬Fits 103 0x71fffffffffffffffffffffd80 m5 0x82410000000000000000000030 m96 := by
  exact walk_sound 93 _ _ _ _ 0x305c5c80c387088d5e64817463051f545868b5c58a9e18651122abca0b1a70e8e34bc88c3cc968e16c85085c5ca8b3838f99604058c387059a604478a3a8c599603892162c899130b8d10366cf0b2230407 0 (by decide +kernel) 103
private theorem h46 : ¬Fits 103 0x71fffffffffffffffffffffd80 m5 0x82000000000000000000000030 0x8c462000000000000000000046 := by
  exact walk_sound 93 _ _ _ _ 0x62cca1a346c91860707173a4c7b1424579b201cca51e78d0f0e285af2a6481a323c71e383d0ad2620e8b303ce301e2038d5a8091a3428831384cd8d3a6478a10a52993c410141e2cc16206568d242038c 0 (by decide +kernel) 103
private theorem h47 : ¬Fits 103 0x71ffffffffffffffffffffff80 m5 0x82000000000000000000000030 m96 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 103 m50 m5 m17 m96 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h49 : ¬Fits 103 m95 m5 m17 m49 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 103 0x7dffffffffffffffffffffff90 m5 m29 m49 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h51 : ¬Fits 103 0x7dffffffffffffffffffffffb0 m5 m29 m38 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 103 0x7fffffffffffffffffffffffb0 m5 m29 m0 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 103 m71 m5 m0 m0 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h54 : ¬Fits 103 m51 0xffffffc0000000000000000000 m1 m15 := by
  exact walk_sound 96 _ _ _ _ 0x3a28ea01a688984c40a283414daf30a8a932879792484112f386869334618064e70c91249861760257ac407090e34752ae4480f96 0 (by decide +kernel) 103
private theorem h55 : ¬Fits 103 m51 0xfffe0000000000000000000000 0x90120000000000000000000000 m15 := by
  exact walk_sound 96 _ _ _ _ 0x1e4168c1a21432541841e2e3492962611142a60d9f647089b34748062680f2728304954e40eb028a13b3129d9952c9d1850c28d98364cc26364132738c479d566868e 0 (by decide +kernel) 103
private theorem h56 : ¬Fits 103 m51 0xfffe0000000000000000000000 m1 0x80100000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x13181888b9e1e6ca9f1835011308079a5a5468a2a2979e1a7501330788a1624c8052cc919544691171c30b19386471a4e508865e50b2126387a164942992a6068a567ca2c1e28ea9203471d644531a38a4d85188d49f4870897303d30f585c6263c90c9d4250488 0 (by decide +kernel) 103
private theorem h57 : ¬Fits 103 m52 0xfffe0000000000000000000000 m1 m15 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 103 m53 m97 m72 m32 := by
  exact walk_sound 95 _ _ _ _ 0x2826410991844e1b349d9a644605a53c512a122404283c5cf166244a0d5840b2d4034d913a4029d6648eaf241459e34c480b34ac88e36790a362642893ac0d9240557161e2529324b8b1f5a7168e5c6460a 0 (by decide +kernel) 103
private theorem h59 : ¬Fits 103 m53 m9 0x93648000000000000000000000 m32 := by
  exact walk_sound 95 _ _ _ _ 0x2f2e4181b2271792143d8192c7173214405ae284cf91607cc2d243459c3434b2d2430c2e1eb468b1420eac3a3cf1d1638e9d18816901c9c69b383cf321e30db03288e8c308059c6458511101569d2254c101680d2d1c2c41c1a7079b624040534649175c504195e4059d6244cad26bc40b0a290141a4579320c59a23c60b32424d28d38647921885824266451a2c456a01434eb32c5141330850311434809 0 (by decide +kernel) 103
private theorem h60 : ¬Fits 103 m54 m37 m40 m73 := by
  exact walk_sound 93 _ _ _ _ 0x5a68919363502f1e246173a40f0e303441c1a644af3e5181c2064f8f103169d205cc0f10797141c2d6932c8cd901a78d9032b480b1274d8d38cc809227998f16210962a4d18e3e651162034d2e2e58d925c6060a 0 (by decide +kernel) 103
private theorem h61 : ¬Fits 103 m54 m9 0x95a9000000000000000000004a m73 := by
  exact walk_sound 93 _ _ _ _ 0x5abd989308860b38645145c547a61a60e90403cc8c146569062306975c417ae183c714484d09d1638e1b1838c2d183c69f30bca9140c511b5e8861b36245906270815645c8b04048e30223848a626471c382c7a94064fb324345293860e104a4868b485c718484198a1e30488 0 (by decide +kernel) 103
private theorem h62 : ¬Fits 103 m54 m9 m40 0x8610000000000000000000008e := by
  exact walk_sound 93 _ _ _ _ 0x5ec8a945e60620164979f267979c183d99a1e68e10222969d22b8e8f2a7c80b1468d9438bc91018ac71a28acb101a8189018257192260d95209879a34c4a121ab4b933e30f3226350191e596951a6d697442c48a4a256922a617121e8c9102aac60f122d6142a70b8c1acd01a564c7893e711ab322c508 0 (by decide +kernel) 103
private theorem h63 : ¬Fits 103 0x6cffffffffffffffffffffff20 m9 m40 m73 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 103 m53 m9 m72 m73 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h65 : ¬Fits 103 m98 m9 m72 m32 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 103 m52 m9 m72 m15 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 103 m33 0xffffe000000000000000000000 m74 m18 := by
  exact walk_sound 94 _ _ _ _ 0x169c2454d911268d0d2698b901834d1b127cd171858d2e243c41b1ac14a32264e163248a8a2e44c8c309ca0d3c64a0918994a7444071d344cc951c7970f247901d4884b0b 0 (by decide +kernel) 103
private theorem h68 : ¬Fits 103 m33 m97 0x94800000000000000000000094 m18 := by
  exact walk_sound 94 _ _ _ _ 0x1c64e0a30b57335c7088c647879e387470916a8c9a38999921468e8c346d58b20246a73c4911d12399a036c89093aac88a18c8c153e54b8f142cd1b18595951c24dad325c9965a68688 0 (by decide +kernel) 103
private theorem h69 : ¬Fits 103 m33 m97 m74 0x85080000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x112f4e6090a30687a52859015242c6a328610942628fb024346222c54e0d3c492951c40d1b268118832a890a6058609 0 (by decide +kernel) 103
private theorem h70 : ¬Fits 103 m53 m97 m74 m18 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 103 m54 m37 m99 0x81000000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x1c303512f2028e10322962d3c517b13c40e92524470816b0f173e552931a2998e2c5998d147561216206273c48e9a1438f185e3859a5e4050d5670a9e2ccc80d148071d38cc68a387198e1620baf3250f176260609 0 (by decide +kernel) 103
private theorem h72 : ¬Fits 103 m54 m9 0x96d20000000000000000000096 0x81000000000000000000000048 := by
  exact walk_sound 93 _ _ _ _ 0x16ac3a38d8d5c4ca934030ea21a2d718227c7174248d2d243459d603452e2454e90329081a5c3860d3c8578b182ce331c3453314a0f8d4e5853318385895e8479b3a48611385ce0a1eb4b2e163869c343d230224902d406951d2870b15143589d1a5cd8c1c5499840bc78c20253991868f0a1c60c1738cc80a1ea8f173c74e0d147d9923a712a31638488 0 (by decide +kernel) 103
private theorem h73 : ¬Fits 103 m54 m9 m99 0x8508000000000000000000004a := by
  exact walk_sound 93 _ _ _ _ 0x5e4ceb33634aaf628471b34345ac22592a01639015564858a1eb0f0f3c7078d3470a201ac478c142179b2278e911ab8c90247c6a024b4b0f1420a19267578e1a844311e596935e2060a16b8e8d3a6468f5c747172e485933e496151e205194038db31e29714224d5142468daf4040609 0 (by decide +kernel) 103
private theorem h74 : ¬Fits 103 0x6cffffffffffffffffffffff20 m9 m99 0x81000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 103 m53 m9 m99 m18 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 103 m53 m9 m74 0x83040000000000000000000008 := by
  exact walk_sound 95 _ _ _ _ 0x1f1ec58335c7872022788ac365c82f3c3cd9f222d897285cb2d16447233c50f11427909422386ae5c58a8d5e70819404870c5c70a1a1cbc99016c11913a5d1161e38d9722617151c7578f5c3460b10b0c0f4074718344441b30c4b903478a242c587852eaca0b4c6cfaa384468a 0 (by decide +kernel) 103
private theorem h77 : ¬Fits 103 m98 m9 m74 m18 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 103 m52 m9 m1 m18 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h79 : ¬Fits 103 0x6fffffffffffffffffffffffe0 m9 m1 m15 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 103 m33 0xf7ffbc00000000000000000000 m3 m32 := by
  exact walk_sound 94 _ _ _ _ 0xeac4041110343471d3e2902f244441d3a28caf2044fa342bcd081290c13405111d604c8262250899625599b60708275cc0c0c 0 (by decide +kernel) 103
private theorem h81 : ¬Fits 103 m33 m75 0x9b640000000000000000000000 m32 := by
  exact walk_sound 94 _ _ _ _ 0x1b626c7172e487b04050e10604c68a4854c17505889e1c80b9124711a84028689 0 (by decide +kernel) 103
private theorem h82 : ¬Fits 103 m33 m75 m3 m73 := by
  exact walk_sound 94 _ _ _ _ 0xace0f666c81c3c3458c3830c9c166988d202908f2c6c81d2084b0d18707a32838d1e623c60b10bcb991c3d91a2080d0a1630ca22084925282c41b663973320286af4245013664058a387471f5c445883c40c20228973320350225c78789 0 (by decide +kernel) 103
private theorem h83 : ¬Fits 103 m76 m75 m3 m32 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 103 m76 m55 m100 m32 := by
  exact walk_sound 95 _ _ _ _ 0x2a605212a7030b38645265e34713285541e2e7c8192ac0a121e7d81a44410995c549082cc8e93387068b50609984a4ca083a7091f4a5079d50197912e8102f2820609 0 (by decide +kernel) 103
private theorem h85 : ¬Fits 103 0x6efffffffffffffffffffffb40 0xf1fc7800000000000000000000 m3 0x8400000000000000000000008c := by
  exact walk_sound 94 _ _ _ _ 0x171a2870f891c787a1108980f1230c981e68b0e1860c0f32c07891619318284cc151cace153e6498b0c7128c30cc98640b998f1620d913824a272a317a1208ca8e5ccc98d 0 (by decide +kernel) 103
private theorem h86 : ¬Fits 103 0x6efffffffffffffffffffffb40 m55 0x99264000000000000000000000 0x8400000000000000000000008c := by
  exact walk_sound 94 _ _ _ _ 0x1ac091f20acd90407c60d10b4b933e3122d22345aa1e6100b387068834758111894a135c64d102ac11122258a94584440b1c8979d1a78ba7282c7223e55294207c7312220609 0 (by decide +kernel) 103
private theorem h87 : ¬Fits 103 0x6efffffffffffffffffffffb40 m55 m3 0x8421000000000000000000008c := by
  exact walk_sound 94 _ _ _ _ 0x66c15162a78e0e12808933e307ab3244e19243591b227561418255a12080e8c1e2c7b05c7070c667879d5c4460d5c647a33a446235c4c7095e7091b36385a33c49994126988e1a3043138419972868b10182d112288861c604070918611111e7c92826246a01c8ca0d206980f182c406 0 (by decide +kernel) 103
private theorem h88 : ¬Fits 103 m76 m55 m3 0x8400000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 103 m98 m55 m3 m32 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 103 m52 m55 m3 m15 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 103 m51 0xf01e0000000000000000000000 m101 m15 := by
  exact walk_sound 96 _ _ _ _ 0x138c1ac46b1366430d122160c5668ba6666c6a94654ab332605276670da72228a1d305d49256245080ac8f0f3aa49901e4148512bc30a305c89e506c4aa663460e 0 (by decide +kernel) 103
private theorem h92 : ¬Fits 103 m51 m6 0x99332640000000000000000000 m15 := by
  exact walk_sound 96 _ _ _ _ 0x203c79438693115a692865ab099226a4a204a4d3a46664c16505ce94126170f1c3502e509501d4464b15 0 (by decide +kernel) 103
private theorem h93 : ¬Fits 103 m51 m6 m101 0x80100000000000000000000008 := by
  exact walk_sound 96 _ _ _ _ 0x188c3234d18203931c2278990242141c20698942464e1434a899210253a12a8ca101e7531238988931068e10349c81236c4ba13c2048a 0 (by decide +kernel) 103
private theorem h94 : ¬Fits 103 m52 m6 m101 m15 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 103 m33 m77 0x9fff2000000000000000000000 m18 := by
  exact walk_sound 94 _ _ _ _ 0x1516209d00e348471e623848d4450c104030fb2203c41a344cf1c46818942250c8e24599312c4062b2e5119b20206b1304cd982420f2f1e3470b 0 (by decide +kernel) 103
private theorem h96 : ¬Fits 103 m33 m77 m100 0x83040000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0xc5216282991f222d4982674d8b1ac1617263d5181e5961220286293451012368889e5c3860b1094e933850e1f206d90e1e28d1d1c6989114598925c3460b527ca1d3e4051c3034f2d1e20cad20c46a014cc5ab226108f30acb1c58485102e707975a5071c5c3d80d1420609 0 (by decide +kernel) 103
private theorem h97 : ¬Fits 103 m76 m77 m100 m18 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 103 m76 m77 m3 0x85080000000000000000000008 := by
  exact walk_sound 95 _ _ _ _ 0x66bcb1156788144a48b194e58a2e40498972a29990266ce94123d1ae3a4589826716931034b98267900e1079712202582e24446b13c4c72e3c3ceb122404b33c4101c363879e22b8a0e3ab990f142440b6438c0d546c80846709211e80520304d00d3cc59901ecc5aa3450e1c122cf9e12698931620e9b1c689941a7588e64c0589147501038b478b38a89301434606 0 (by decide +kernel) 103
private theorem h99 : ¬Fits 103 m98 m77 m3 m18 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 103 m52 m6 m3 m18 := by
  apply split (p:=96) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h101 : ¬Fits 103 0x6fffffffffffffffffffffffe0 m6 m3 m15 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 103 m56 0xf7f78000000000000000000000 m1 m41 := by
  exact walk_sound 96 _ _ _ _ 0x9cb0f3c943903e70e1340559920e30d1d1e812952478925323d6204a84707163d69d20c8817407c70b6458c1c323859a3e2d0b31e2461e2458f115488d25243c6162e48bb3263101e487c6890c48a1a2e9d3922c9c9974cc4894428cd9c6280a8a 0 (by decide +kernel) 103
private theorem h103 : ¬Fits 103 m57 m75 m78 m58 := by
  exact walk_sound 94 _ _ _ _ 0xc0c20243c4aa3250e312430e9918956111a245ae2454b322434e171a6969218250205a6458a646871a422c7ac385109722304a92c50db31e30a9f624468a36b50113064889307871a4e4878a308c6995e3851d405152f6654586 0 (by decide +kernel) 103
private theorem h104 : ¬Fits 103 m57 m22 0x91b12000000000000000000000 m58 := by
  exact walk_sound 94 _ _ _ _ 0x606c81e2ab090c1c748173844f11585880b62192912a88f8e44c878b365d68f20597115a306a16634309327c81f226c7063c6830c623c59d1ec073234608144458a94285859b44310b3201848d4c80915285c72c305cdad28304a72e4ca992835031243830a 0 (by decide +kernel) 103
private theorem h105 : ¬Fits 103 m57 m22 m78 0x8910000000000000000000011a := by
  exact walk_sound 94 _ _ _ _ 0xb4f2034b8a15348c78d16c8f12386c90c12b0e913a6c88e3a747093cb868c16296991a6cc1420c0c9032b890d382d8901230da122759121c88e0d2eb0a0c34b0e1e1624506 0 (by decide +kernel) 103
private theorem h106 : ¬Fits 103 0x6f7ffffffffffffffffffffec0 m22 m78 m58 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 103 m56 m22 m78 m41 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 103 m57 m75 0x90000000000000000000000120 m79 := by
  exact walk_sound 94 _ _ _ _ 0x205e60c911ea8c922698a101c7181e226ce101674d8b48a490e14190103060d0e14658911a80c9e2c9c90b625c609 0 (by decide +kernel) 103
private theorem h109 : ¬Fits 103 m57 m22 0x91200000000000000000000122 m79 := by
  exact walk_sound 94 _ _ _ _ 0xb189a3435820167c6915e7079d364070a587c81b363c70e3c7061f584478b12b568d2e2d11e3e2871b2e44e1c202d11b584c70a18bcc913e3899e2eb0a0f167c92c2c44aac26cc60b14b091932bc90b3ab480d12bd7112a2d01c3e4072e2c4cb982438c9820755921c2c518362c8ab2a3962134bca1034795a01430486 0 (by decide +kernel) 103
private theorem h110 : ¬Fits 103 m57 m22 0x90000000000000000000000120 0x89991000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x28467502d3c4cd9e163d6a01c818151a4179336399161c54b931635694248c71e1e6090b142589f1c7891a203459e26b890e3ab49091418b94627c8292e50b29243851a3834fa8264048c 0 (by decide +kernel) 103
private theorem h111 : ¬Fits 103 0x6f7ffffffffffffffffffffec0 m22 0x90000000000000000000000120 m79 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 103 m56 m22 m1 m79 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h113 : ¬Fits 103 0x6fffffffffffffffffffffffc0 m22 m1 m41 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h112
private theorem h114 : ¬Fits 103 0x6f7ffffffffffffffffffffe80 0xf3f3c000000000000000000000 m19 m58 := by
  exact walk_sound 94 _ _ _ _ 0xb8e116670b1c624048c4e589213a346183250aae2430487348089b24c0a0d1258c92663c60a4e8082138288a5205c7a32c4509e3a24eb01e2838c30686182a385203cb490e12c8a174624cae243501e667c88b 0 (by decide +kernel) 103
private theorem h115 : ¬Fits 103 0x6f7ffffffffffffffffffffe80 m80 m102 m58 := by
  exact walk_sound 94 _ _ _ _ 0xf253e8cfb038344b3403c895383852260789192a5ccad24286073e40b1f1e859911cc8a97305488c44606b31c2838b 0 (by decide +kernel) 103
private theorem h116 : ¬Fits 103 0x6f7ffffffffffffffffffffe80 m80 m19 0x8a20000000000000000000011c := by
  exact walk_sound 94 _ _ _ _ 0x2d4258daa3050b9b1e2581e22357211c84824263078a66748232eb490c1e80e9e186d60e1a285aa3648e9d3e346213a7861a5c3c68b5894b22604861f387469e3834f2e20245a02ec492e2c3c507 0 (by decide +kernel) 103
private theorem h117 : ¬Fits 103 0x6f7ffffffffffffffffffffec0 m80 m19 m58 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 103 m56 m80 m19 m41 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 103 m56 m6 0x94948000000000000000000000 m41 := by
  exact walk_sound 96 _ _ _ _ 0x20b481f1ec8a9a386858a1c44e133098a9032c8b1c644050b1864c963464b9966c8d1a2ca8711286191b20c8b94384888716c4c93306ca863859015241c528284c9ab2248c1728595131c18f992675690181c48d 0 (by decide +kernel) 103
private theorem h120 : ¬Fits 103 m56 m6 m19 m79 := by
  exact walk_sound 96 _ _ _ _ 0x62c0b1a26b4e103c3ca313844e1d1630619362caa62c404b05a6080b12650911ab51902ea8a1118298961c68e891a9ca933c6849018b0d913c7090e366871b624868914190af626498d1474e921c88c143c604903a68722623848a0c5cf963ab880f3664820624049e624879e2cc46091418587 0 (by decide +kernel) 103
private theorem h121 : ¬Fits 103 0x6fffffffffffffffffffffffc0 m6 m19 m41 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 103 0x6fbffffffffffffffffffffd80 0xf3f9e000000000000000000000 0x90000000000000000000000240 m81 := by
  exact walk_sound 94 _ _ _ _ 0x1e6040f12368c5144a5470d5054a195454721402d9901a217a124708ae264068e2a7c6a038385a3663c608584cb103a38d2310cc70b386871d662c6a13eb4c0c14a4b942e5c6883cb99901690994607c62044617101828f972464c0a5c306883c4cc1a6270707 0 (by decide +kernel) 103
private theorem h123 : ¬Fits 103 0x6fbffffffffffffffffffffd80 0xf3c00000000000000000000000 0x90000000000000000000000240 0x8c462000000000000000000008 := by
  exact walk_sound 94 _ _ _ _ 0x17954845099566c799323961f0e3161228846292a4d59d1c1c41466648941c68eae222050d5eac7941abce8d3a7068818ac9142c5898f386c795564c60814b8e133c8c8a25a3c50c62788995a4069b36306311e28407526c89332548194040c25243878b 0 (by decide +kernel) 103
private theorem h124 : ¬Fits 103 0x6fbfffffffffffffffffffff80 0xf3c00000000000000000000000 0x90000000000000000000000240 m81 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h122
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h123
private theorem h125 : ¬Fits 103 0x6fffffffffffffffffffffff80 0xf3c00000000000000000000000 m1 m81 := by
  apply split (p:=94) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h126 : ¬Fits 103 0x6fffffffffffffffffffffff80 m6 m82 m81 := by
  exact walk_sound 96 _ _ _ _ 0xc57b26670c125e846a04228713627c89b383459c4045093643858a124589a3c4079a3e30db21c2469a345100d303c622343cbb11e3848a10a0c8f347860e4e70a98584878a5c6899c3a2849f3ec080c165cd1430c888c347061a484478b346893262c8d8f405c88c2a24407 0 (by decide +kernel) 103
private theorem h127 : ¬Fits 103 0x6ffffffffffffffffffffffe80 m80 m1 0x8e710000000000000000000008 := by
  exact walk_sound 95 _ _ _ _ 0x32c502a66cce8e12a4e90406090e1690b152e8888d2084ca2263878a60cd1124e3cb92505070b2c44b9b5c386985a490b01e2c607 0 (by decide +kernel) 103
private theorem h128 : ¬Fits 103 0x6ffffffffffffffffffffffe80 m6 m78 0x8e710000000000000000000008 := by
  exact walk_sound 95 _ _ _ _ 0xc4e913e7139a2478e0d182d199288089a4644daa223058a4c6491d3a3479d3840c26283c5163e34c2a28390ab2a6990e1a30389 0 (by decide +kernel) 103
private theorem h129 : ¬Fits 103 0x6ffffffffffffffffffffffe80 m6 m1 0x8eff7100000000000000000008 := by
  exact walk_sound 95 _ _ _ _ 0x18b02e6999a2a6199636359191a70c101438a1c1ac4f0a365ca8f16817333248797384cf1c261c5282c48d2d263cb913265214201c48c 0 (by decide +kernel) 103
private theorem h130 : ¬Fits 103 0x6fffffffffffffffffffffff80 m6 m1 0x8e710000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 103 0x6fffffffffffffffffffffffc0 m6 m1 m81 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 103 0x6fffffffffffffffffffffffe0 m6 m1 m41 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 103 0x6ffffffffffffffffffffffff0 m6 m1 m15 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 103 m71 m6 m1 m0 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 103 0x7ffffffffffffffffffffffff8 m6 m0 m0 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h136 : ¬Fits 103 0x7ffffffffffffffffffffffbc0 0xdffffb00000000000000000000 m7 m0 := by
  exact walk_sound 97 _ _ _ _ 0x12b266c4f91403979d4840e9b0ea500c3eccdad383948c4e784925460c211a8d08d425ce1a1eb0c0b5e4d0311a7ce9a46c05965048c9b5680ea0448d3a24290f94 0 (by decide +kernel) 103
private theorem h137 : ¬Fits 103 0x7ffffffffffffffffffffffbc0 0xdfec0000000000000000000000 0xa0280000000000000000000000 m0 := by
  exact walk_sound 97 _ _ _ _ 0x2c261cb8d3c7469b4ccc689106858938c990d12213a32eb102054cce326284d2f487081f56ccfa6345522c2c6072d365cf9e2024d171c7d88f122109558484972cad08d16c4d963a3d0941c2cf1c1acc9093a6842762406a03c5d80b1a7cda544483253250ba82a48e9f64a88931260d1c2461130222549f3a544a93c6d127404c38c 0 (by decide +kernel) 103
private theorem h138 : ¬Fits 103 0x7ffffffffffffffffffffffbc0 0xdfec0000000000000000000000 m7 0x80200000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0x139f32686b362ace8d3a54f273840930321ceaf1e34fa216ad8a734587a52860b0e184d2ad3260e0e32590122e796183a8c4ac644880634bc89a266c89c241ce1522755152625299247ce1e1c1ca9f30cc80f3e8188f3a859146468f9e586c38d2a7cf1d3c512993894e0c4648d195c3071744b0fa76258588 0 (by decide +kernel) 103
private theorem h139 : ¬Fits 103 m59 0xdfec0000000000000000000000 m7 m0 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h136
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 103 m103 0xddbb0000000000000000000000 m11 m83 := by
  exact walk_sound 95 _ _ _ _ 0x171c1eb899242286af2a489b0282cf9c5e4068a18b0e9244c080f423cd0d38552a31c304a43654d9e1c24f1b1865993164161c2480f0e402c4a2406191612799941430b222664b945e68686547071b3c387b23034ba828446162c48a2d3234e2c28651994cc868f14bcc943e846093e4998c22397183044fab2c24ca0506c58636493163e5979228a49a62c91818468d08e6068688 0 (by decide +kernel) 103
private theorem h141 : ¬Fits 103 m60 0xdddd8000000000000000000000 m104 m83 := by
  exact walk_sound 94 _ _ _ _ 0x61898207100c1a64da32079712182d79720757911c64d102c655aa4438609 0 (by decide +kernel) 103
private theorem h142 : ¬Fits 103 m60 m10 0xa5ef4a00000000000000000000 m83 := by
  exact walk_sound 94 _ _ _ _ 0x2d444cb971c7170c1434e1c1c5d692186d80c5c3850b346061a585899d5880e1e2058f0d3e412161630706387871538b068f26692203e708973c74a904e68818382889e4244a252c34709 0 (by decide +kernel) 103
private theorem h143 : ¬Fits 103 m60 m10 m104 0x808000000000000000000000a0 := by
  exact walk_sound 94 _ _ _ _ 0x172e30445a93244c1e20306af2250e8b3c5c91014b0c163835032223d01e5c3c8215e3198d16284ac4240b0d5e6c6201438cb23e44db21e345a5265cc1b38347a0228c90d36694221838486 0 (by decide +kernel) 103
private theorem h144 : ¬Fits 103 m103 m10 m104 m83 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h142
  · intro e0 e1 bit; exact h143
private theorem h145 : ¬Fits 103 0x7affffffffffffffffffffffc0 m10 m11 m83 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h144
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h146 : ¬Fits 103 0x7effffffffffffffffffffffc0 m10 m11 0x80000000000000000000000080 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 103 m59 m10 m11 m0 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h146
private theorem h148 : ¬Fits 103 m61 0xdddd8000000000000000000000 m62 m23 := by
  exact walk_sound 96 _ _ _ _ 0x7d69d207cd202629424286990c241cf93287852132446235c4d620604070930418a82a4431b3824d9a0c1c6242254d1a2038c13305430a346c8233a3c39e5e4c61a2450d2a2628d1724c8a861a994122e9cc94224c89526c889840751a14c7cb0b 0 (by decide +kernel) 103
private theorem h149 : ¬Fits 103 0x7b7ffffffffffffffffffffe40 0xddbb0000000000000000000000 m84 0x84000000000000000000000108 := by
  exact walk_sound 94 _ _ _ _ 0x180d2e2cf1c3c187263248eaf223c49b4258dac283c630344cda01a252945a4859a604448f586cb1b5e447911c6d2a2646060a 0 (by decide +kernel) 103
private theorem h150 : ¬Fits 103 0x7b7ffffffffffffffffffffe40 m10 0xa1e14000000000000000000028 0x84000000000000000000000108 := by
  exact walk_sound 94 _ _ _ _ 0xb49922c44e1a267d01b16247183258f2d2234d30162470c4c48a1c5c587a15e4069d12c091460c93182664d90123959f26848a22c3470c488091c3c2c6a92654db1203849a3438c2a1e4460a 0 (by decide +kernel) 103
private theorem h151 : ¬Fits 103 0x7b7ffffffffffffffffffffe40 m10 m84 0x8508000000000000000000010a := by
  exact walk_sound 94 _ _ _ _ 0x199d3644da01651618266cc0f16789ae24347303e4171a2a596931c3052e3840d19203d1902a7859d5a4478a5a5058e5850c193e3458a42cc98c0cc0c8d3c64a0f6268b19245078a3ab4e8e3874720663c5063cb5099166cd1232b090b407c696544c706186900b42c858f3e496146060609 0 (by decide +kernel) 103
private theorem h152 : ¬Fits 103 0x7b7ffffffffffffffffffffec0 m10 m84 0x84000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h149
  · intro e0 bit; exact h150
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 103 m61 m10 m84 m23 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 103 m61 m10 m62 0x84840000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x4ca0f903c7cbaf3e48d9e0e78d0712354122e614171e4582c264469c1a58f1118bcf8e2c6889b6044490143579e1e74f9a2028d1c1e95112263039a647489d2ab87901468e0d2e9c991182d9a320546983831099241c7122abc81a1e79910222549a225d692267901452586323234586 0 (by decide +kernel) 103
private theorem h155 : ¬Fits 103 m85 m10 m62 m23 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 103 m59 m10 m7 m23 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h157 : ¬Fits 103 m63 m10 m7 m0 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 103 0x75ffffffffffffffffffffff20 0xdbf6c000000000000000000000 m2 0x80000000000000000000000050 := by
  exact walk_sound 95 _ _ _ _ 0xbcd0f366c5104654a211a54c0d248ca8c1420e8d307c41b343461f20ac9886630709627499b3c3051b604881a3844c1d2074ca81c2841b2a69121262428f1030cae38397152e3512938b9988368d80e1a451b25e8c7082c84c1e1844c1e4eb87103a157b36070e9e5660b0f2aa0ca13a7c90b 0 (by decide +kernel) 103
private theorem h159 : ¬Fits 103 0x75ffffffffffffffffffffff20 m64 0xab540000000000000000000000 0x80000000000000000000000050 := by
  exact walk_sound 95 _ _ _ _ 0x627899a343479c422ccab223c6304248e8d445888c6048a10443cf93445878c0a20e943648e2c1e30b1f568502e3464823365112122790903090b0f1628d31303d0181e4cf2a206d98c36615a216211202e909902894c104a6d4321628689 0 (by decide +kernel) 103
private theorem h160 : ¬Fits 103 0x74ffffffffffffffffffffff00 m105 m65 0x81000000000000000000000050 := by
  exact walk_sound 93 _ _ _ _ 0xcd1102c24c9c1234e9f1269990183d010307869040591941828e9c1c7990f1a245b22e3cc30363c5323e60f93623c5891860e8d3ac868b3ec869b368d10a183909628847a1624c6231e5cf1d1828d98147d90f163509f6480808 0 (by decide +kernel) 103
private theorem h161 : ¬Fits 103 0x74ffffffffffffffffffffff00 m64 m65 0x85080000000000000000000052 := by
  exact walk_sound 93 _ _ _ _ 0x31545c8a21870c8f28b981b2434d1c243d81f1e74c9216297b0382c62f3a3cdb1202c72d3448d3122395a12cac98e16299222268d11147510a40cc90e162559c1a58d8d16857911e80c2a263ce2d20bc60b12acd1414ccc903e7448f305082112819901a2cca116619921e810b23630508 0 (by decide +kernel) 103
private theorem h162 : ¬Fits 103 0x74ffffffffffffffffffffff20 m64 m65 0x81000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h160
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 103 0x75ffffffffffffffffffffff20 m64 m2 0x81000000000000000000000050 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h164 : ¬Fits 103 0x75ffffffffffffffffffffffa0 m64 m2 0x80000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 103 0x77ffffffffffffffffffffffa0 m64 m2 m86 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 103 0x77fffffffffffffffffffffea0 0xd8d80000000000000000000000 m66 m86 := by
  exact walk_sound 96 _ _ _ _ 0x2a1460e953e6d80f1a2c28720a4a2940611132e78c161e2d08d52ccea624c51a54050e9f3c7581c30505093a8469d5a4859d643d90e14b509d602c6853cc86b31c78c3042145074234b9a384c79a2e54caa2a345a73a78b925a50b26624d0a92e2848c 0 (by decide +kernel) 103
private theorem h167 : ¬Fits 103 0x77fffffffffffffffffffffea0 m8 0xaaaaa800000000000000000000 m86 := by
  exact walk_sound 96 _ _ _ _ 0x90d93326ca0b366459b6260689587129d1e799af1e3461d326cc31347cd115224aad1ec4da14c88f312a2d3161c74587525899d366999d50304b10a24ba53a9961f2444a10 0 (by decide +kernel) 103
private theorem h168 : ¬Fits 103 0x77fffffffffffffffffffffea0 m8 m66 0x80800000000000000000000010 := by
  exact walk_sound 96 _ _ _ _ 0x181862cccb03a385a12e44e0d385890b1850d92366c58a3c6c522624458e12c0b0e347c590447469f16807202c2c48a3e74e8b3a491161624f16405458f3e5988d1228607665c81e422c72d3845017203849a3a24e9c1628c3022c458e1884897364cb982830fb0428189c2864e921270c8e36b09891640385 0 (by decide +kernel) 103
private theorem h169 : ¬Fits 103 0x77ffffffffffffffffffffffa0 m8 m66 m86 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 103 m21 0xd9b0000000000000000000006c m106 m31 := by
  exact walk_sound 94 _ _ _ _ 0x2d364cd201a30d9c185d70f222571b2051513188971110918983c5ce0d3a707091ecd00f6268a08427041b504470c14acb14347450c367461b584850d5c7c69c56588312e44fa0148578f1820a9b1c8590c147d8111070f8836c080c246cfb0343448b 0 (by decide +kernel) 103
private theorem h171 : ¬Fits 103 m21 m42 0xaf5ea000000000000000000000 m31 := by
  exact walk_sound 94 _ _ _ _ 0xa0c11423cf1d146569016354192a7cd1014899911c213952848f0a344c5b1123d0b12e74e3164848a7284cd98243c40d567469d382c82d384ce9c243449a3e451104254709305c8b3242050c 0 (by decide +kernel) 103
private theorem h172 : ¬Fits 103 m21 m42 m106 0x83040000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0x181f545881d165551f2478e8c1ab4c1334c861014c0d12407058e366c597625470a1094b912c8078e3a8041b324058a34787995a4051c603d8b214346305c8078d3829696227998c206cc0d3ab0991147110a36b078c48895971a20589 0 (by decide +kernel) 103
private theorem h173 : ¬Fits 103 m93 m42 m106 m31 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h170
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 103 m21 0xd9b0000000000000000000006c m2 0x86100000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0x2e5acd59b20ccc9214c4f8f1ac8e8f34c090d50749a03a30688546ca203a7060d64788983434520644860816bcd923a9050d3264698445078e38687175a3c69e424901f2eac9081470cb04444589 0 (by decide +kernel) 103
private theorem h175 : ¬Fits 103 m21 m42 0xab540000000000000000000000 0x86100000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0x64c581f1c3589a28659111e313172470c89208cf98484090c145169e2084d111878d8c34c0a0d127ce8938c090d38c089c3a2c508 0 (by decide +kernel) 103
private theorem h176 : ¬Fits 103 m21 m42 m2 0x871c2000000000000000000010 := by
  exact walk_sound 94 _ _ _ _ 0xcd91d2a6ca123098d91403d11d4028eb122205af3a4181d28398142a6561124206303038e9f183d69f20617141c218a42474b112068d0b38c088f10298312a3c51a3e3c6963c3ceae22405af3a4cf1a1c3cd9e18718922028409 0 (by decide +kernel) 103
private theorem h177 : ¬Fits 103 m93 m42 m2 0x86100000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 103 0x75ffffffffffffffffffffffa0 m42 m2 m31 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 103 0x77ffffffffffffffffffffffa0 m8 m2 m31 := by
  apply split (p:=97) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h180 : ¬Fits 103 0x77ffffffffffffffffffffffe0 m8 m2 m86 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h165
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h179
private theorem h181 : ¬Fits 103 m63 m8 m2 m0 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 103 0x77fffffffffffffffffffffb80 0xdffffec0000000000000000000 m24 m12 := by
  exact walk_sound 95 _ _ _ _ 0x4d3ab4e608162aa1396249ca98565c6202c751075e4881f42896a93885014 0 (by decide +kernel) 103
private theorem h183 : ¬Fits 103 0x77fffffffffffffffffffffb80 m105 0xa0280000000000000000000014 m12 := by
  exact walk_sound 95 _ _ _ _ 0x24a878f26a559d4860f9b42a0b2f36410121074a9c3668c1f5640b142438e98566ce1a4ea4c2b283869938c4c1b3474e125c5840c 0 (by decide +kernel) 103
private theorem h184 : ¬Fits 103 0x77fffffffffffffffffffffb80 m105 m24 0x88220000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x2e955901e5531a3274e1b5a7080e3ec99a1406119a2c5080c4ac999d38489a520c8c143680c9a3840ba02a50d154438608 0 (by decide +kernel) 103
private theorem h185 : ¬Fits 103 0x77ffffffffffffffffffffff80 m105 m24 m12 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h183
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 103 0x757ffffffffffffffffffffe80 0xdedec000000000000000000000 m107 0x88000000000000000000000154 := by
  exact walk_sound 93 _ _ _ _ 0x19192260c0f1a64d1236c8a0a1cb989b2489633203089d1e8ca0e3e716a31a2c3b1646120a2270e8a2ea0a0e18707983854ba25cc488d0e74c2b4670a19385cc14146ce22247d89018858333aace143a692134078b10144cb273c4cc204c70709 0 (by decide +kernel) 103
private theorem h187 : ¬Fits 103 0x757ffffffffffffffffffffe80 m25 0xa2a28000000000000000000014 0x88000000000000000000000154 := by
  exact walk_sound 93 _ _ _ _ 0x190d404061b3c505b03448ca2281cf316440614425d7140e8d68f621c68b12bcc8d327070b3a415961c7998f1624e122c7c8b2627d0a0307d00b5eb4fa2244d4243450617529c7974038ca45668917446cd122e60e2b183880a 0 (by decide +kernel) 103
private theorem h188 : ¬Fits 103 0x757fffffffffffffffffffff80 m25 m107 0x88000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h187
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h189 : ¬Fits 103 0x777fffffffffffffffffffff80 m25 m107 0x88000000000000000000000110 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h188
private theorem h190 : ¬Fits 103 0x77ffffffffffffffffffffff80 m25 m107 m12 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 103 0x75fffffffffffffffffffffd80 0xdeef6000000000000000000000 0xa0000000000000000000000054 m30 := by
  exact walk_sound 94 _ _ _ _ 0xf4e1d8ad329091d2e78b1c1865131388512b243082564cd49e304519e36718121874898486cc9c1648b1f5a68508 0 (by decide +kernel) 103
private theorem h192 : ¬Fits 103 0x75fffffffffffffffffffffd80 m25 0xa0500000000000000000000054 m30 := by
  exact walk_sound 94 _ _ _ _ 0x159e466d9333c4438766786a038347ac3258db31e345ab2e50e8d3a55594203d7981c5ce101a6cf8d18c870b0ead032202c52f382d09c3c2c79b343d61b562c88d306c59b402c6a03434eab262c62024aca0b46b101a5a44a9a383858f141d69c2268d8f32c8a0b1a9c893326868f3abc90c146cf113ac080e5a79912367581e142c388 0 (by decide +kernel) 103
private theorem h193 : ¬Fits 103 0x75fffffffffffffffffffffd80 m25 0xa0000000000000000000000054 0x8a651000000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0x3ea182b384cc9e1034d2520497ac384452b224d89d203181d28789af2838788668091c26cc90e16cce8f349080d5454c12486480b5280b186648517405d313222c407 0 (by decide +kernel) 103
private theorem h194 : ¬Fits 103 m93 m25 0xa0000000000000000000000054 m30 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h191
  · intro e0 bit; exact h192
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 103 0x77ffffffffffffffffffffff80 m25 m24 m30 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h196 : ¬Fits 103 0x77ffffffffffffffffffffffc0 m25 m24 m12 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h185
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 103 0x76ffffffffffffffffffffff00 0xdbf6c000000000000000000000 m67 0x88000000000000000000000088 := by
  exact walk_sound 94 _ _ _ _ 0x5a7c72d2a3cc1b1c2859c3838db0262c62e2a517201871893147c8a92828d195e8468b1094c913e8c60e666cb995c5068b5a78a9e38345a140c080c149089a2c8442162407b1403cc2c2638f9d6284909 0 (by decide +kernel) 103
private theorem h198 : ¬Fits 103 0x76ffffffffffffffffffffff00 m108 0xa7940000000000000000000014 0x88000000000000000000000088 := by
  exact walk_sound 94 _ _ _ _ 0x26ac92f406191a2488d891c28a9d2274e911864c90348ca8f142d91f2668c8e3ac078918695331a24d9f22694131c847202c256b21a28588 0 (by decide +kernel) 103
private theorem h199 : ¬Fits 103 0x76ffffffffffffffffffffff00 m108 m67 0x8a20000000000000000000008a := by
  exact walk_sound 94 _ _ _ _ 0x2f62a4b92548059c3a308ad2c44cb31a4d713247c7233e5d98f1a2c4af627c79b1680b101868c8f2ec480c44bc80b122982422789b024306b3363901f1a7590f1624c9d1a6d78c20b4e9d1c7d98e126cfaf3c3c508 0 (by decide +kernel) 103
private theorem h200 : ¬Fits 103 0x76ffffffffffffffffffffff40 m108 m67 0x88000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h197
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 103 0x77ffffffffffffffffffffff40 m108 m67 m12 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 103 0x77fffffffffffffffffffffe40 0xd8d80000000000000000000000 0xa54a0000000000000000000014 m12 := by
  exact walk_sound 95 _ _ _ _ 0x654905e60aa5344118f1684a173a8050d588d0b3222c6223054f0e3e7c3164e5050d5a84d113cc05b11438609 0 (by decide +kernel) 103
private theorem h203 : ¬Fits 103 0x77fffffffffffffffffffffe40 m8 0xa5ef4a00000000000000000014 m12 := by
  exact walk_sound 95 _ _ _ _ 0x4c7099c383072038745a162405063a787202074b0b0c65314602860d4c54b264c449a240790a738610b31e40a2f60b8e0f14b4b91422c62622548242e48a9628792922018689 0 (by decide +kernel) 103
private theorem h204 : ¬Fits 103 0x77fffffffffffffffffffffe40 m8 0xa54a0000000000000000000014 0x88880000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x16b1607878e289099f644050d5c7c99e344059d387c71d624858a0cc8e8f3c44f9e1a78a121c28ca014550971a658213a30589 0 (by decide +kernel) 103
private theorem h205 : ¬Fits 103 0x77ffffffffffffffffffffff40 m8 0xa54a0000000000000000000014 m12 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h202
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 103 0x77ffffffffffffffffffffff40 m8 m67 0x89100000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x181f4280daf3c4508f484c68c5860a1f402061d3830d2f2624590645c89e32308313250cad24305b03a48d292840e9a1c6181018204af5e4888c5e7c88b38789a0644048e5ec4d90404d2921c30f201c7598c222440a5e5d8b33838b1b1a6c62f6278621383068b607089a284871e3440d30243848a6060a1b264879b3e30eae203449d46310292238fb038687191628406 0 (by decide +kernel) 103
private theorem h207 : ¬Fits 103 0x77ffffffffffffffffffffffc0 m8 m67 m12 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h201
  · intro e0 bit; exact h205
  · intro e0 e1 bit; exact h206
private theorem h208 : ¬Fits 103 0x77fffffffffffffffffffffdc0 0xd86c0000000000000000000000 m24 m68 := by
  exact walk_sound 96 _ _ _ _ 0x62acb121678d1c22351942a44f8f3078815525068b10b4d9438cc7913a68897544070c14c4d13365890f3a3d19520808b21e285ab403cd9f1e38f991c8578f1a2cb9b226d7921845031202cf1b187c79a1ac0a061470d1030b090d5a5c716325032d3e5d9120c2d112322c89c5a2c60a3a54e273e3c407 0 (by decide +kernel) 103
private theorem h209 : ¬Fits 103 0x77fffffffffffffffffffffdc0 m8 0xa0500000000000000000000014 m68 := by
  exact walk_sound 96 _ _ _ _ 0x2540691b036443a62654d9c1e405b03645017525868f1488b104048d2318613921c3581e28818111870f0c16c078e0e218972280e0a206910c2ea490e1a747953c39119544058c3c70719604058a0eb0d962284e87187cb8d448c9101670c915cc5813343d08c28a0d0d1ac0e90164d21232c090d1c28406 0 (by decide +kernel) 103
private theorem h210 : ¬Fits 103 0x77fffffffffffffffffffffdc0 m8 m24 0x8c462000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x6850630c0cb132c8c190e6591a36417193e3cc1b1468c8a1834d181e60e921470e0d3a6ceab1a2860b34b8e1038a0e111e78f0d3e7502e164060e 0 (by decide +kernel) 103
private theorem h211 : ¬Fits 103 0x77ffffffffffffffffffffffc0 m8 m24 m68 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h208
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact h210
private theorem h212 : ¬Fits 103 0x77ffffffffffffffffffffffe0 m8 m24 m12 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h207
  · intro e0 e1 bit; exact h211
private theorem h213 : ¬Fits 103 m63 m8 m7 m12 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h214 : ¬Fits 103 m71 m8 m7 m0 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 103 0x7bffffffffffffffffffffff10 0xc79e3000000000000000000000 m13 m87 := by
  exact walk_sound 96 _ _ _ _ 0x155e706233e409984240c31264470f2e8c8a3585091f366c9ab32244165c806a032349a13048e8426c049b545868e3468a936054a203e20a302e28da244806092c98823564099852693a14c7070b 0 (by decide +kernel) 103
private theorem h216 : ¬Fits 103 0x7bffffffffffffffffffffff10 m109 0xb5680000000000000000000000 m87 := by
  exact walk_sound 96 _ _ _ _ 0x202e2991042c072f1a79418421171e1c7c68b106970f6088b222458e171698b153e50f8e4060a8a12c19211c696141e2022a244d2171c34e1a4e4098b2c6899948586a9544d0a9302848c 0 (by decide +kernel) 103
private theorem h217 : ¬Fits 103 0x7bffffffffffffffffffffff10 m109 m13 0x81000000000000000000000020 := by
  exact walk_sound 96 _ _ _ _ 0x2e4248a0b3a38aa31e3179c2674e0e1a2959e246cd901a64b9242c080d14251a2228481f3e28db0223879b4030cb326350133cc4e0b122189a1c6908e1898b1538c4711108cd1938c090e34649b3623868b5674d8b328868f58688a11e8898a2020e1920718101e5919a14b54b31c2c62e3840e1c1e290191881891142d716207978e2280c1142c490b107589f26acb303434484 0 (by decide +kernel) 103
private theorem h218 : ¬Fits 103 0x7bffffffffffffffffffffff90 m109 m13 m87 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact h217
private theorem h219 : ¬Fits 103 0x79fffffffffffffffffffffe90 0xc6c60000000000000000000000 m110 m47 := by
  exact walk_sound 95 _ _ _ _ 0x102628119ac283c68a40b53922635193288888b38707a12ec47941cbcd143c7060f665c91e603068764707a234386203c35096241c51f2e5900f4658a302634f9d54506193230b2d183439a2a84a1152795a7403c589 0 (by decide +kernel) 103
private theorem h220 : ¬Fits 103 0x79fffffffffffffffffffffe90 m16 0xb6f6d000000000000000000000 m47 := by
  exact walk_sound 95 _ _ _ _ 0xb90122a60d0f1c94a943e28d98262c39638411301c3cfb04474e8a2e1c61b3828e282e2cdae2030b28387111d50598333a5c8a33a8133340390aa3088ba1663898d 0 (by decide +kernel) 103
private theorem h221 : ¬Fits 103 0x79fffffffffffffffffffffe90 m16 m110 0x80800000000000000000000060 := by
  exact walk_sound 95 _ _ _ _ 0x171846797132a5108c16c0e8f366c68e08c9193367860b3694821323860d5658799364c62d3244b9a202cc991c6d88d16302096064a1f643891e1860e8b3e40f9718382183044d2e2034eb21e384a832b098f643458a64b4d8b38787914638d213e2cf995c40684384481d644468918452922cc8b8f44b90a060746124c58894647c78e4078e8d20a4b1330c0a0d3e8588f182c507 0 (by decide +kernel) 103
private theorem h222 : ¬Fits 103 m95 m16 m110 m47 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h219
  · intro e0 bit; exact h220
  · intro e0 e1 bit; exact h221
private theorem h223 : ¬Fits 103 0x7bffffffffffffffffffffff90 m16 m110 m87 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 103 0x79ffffffffffffffffffffff00 0xcffcc000000000000000000000 m43 m17 := by
  exact walk_sound 94 _ _ _ _ 0x129b207c89b4240e0e343448a3a887a25ccc789427880e663c40c62c8c19224181726594911e3569c26616121e70d0c34cc6901028e112e4d0152c78e2014851b218392a1667c90b 0 (by decide +kernel) 103
private theorem h225 : ¬Fits 103 0x79ffffffffffffffffffffff00 m26 0xb568000000000000000000005a m17 := by
  exact walk_sound 94 _ _ _ _ 0x3c7859e5444695584d69e308c8163ccca0f1894e13368058c405c79f644058d12c4c144078e8c1a60c1134cc78d1060d9066588982c405912460aa5242c418303d02a283048a 0 (by decide +kernel) 103
private theorem h226 : ¬Fits 103 0x79ffffffffffffffffffffff00 m26 m43 0x83040000000000000000000020 := by
  exact walk_sound 94 _ _ _ _ 0x66c0f8b546c88f5c4cf91566889662506093a48a1d168ce0b183579c36387aa2e5151e222d7902e4d5161e6cc903aa888c162581e227cf192e4048b3c784a15e4858c14a8996326458c326c59b544460e3e28e1b1c6d6101669690603462c38505095e6471b304c7b02654d9b1c30faf663c48a3884723603861e2e3d7b31a28588 0 (by decide +kernel) 103
private theorem h227 : ¬Fits 103 m50 m26 m43 m17 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h224
  · intro e0 bit; exact h225
  · intro e0 e1 bit; exact h226
private theorem h228 : ¬Fits 103 m48 0xc6318000000000000000000000 m43 m39 := by
  exact walk_sound 94 _ _ _ _ 0xcce0d349488e2270e0e40b591012310902a44f8b3e34f171c30f1d207d88e1e24431324ceb32038d9c20898101a24e11383d91a186d80e2074f234450407 0 (by decide +kernel) 103
private theorem h229 : ¬Fits 103 m48 m16 0xb42d000000000000000000005a m39 := by
  exact walk_sound 94 _ _ _ _ 0x5c78794384061d3c4900f42546081cbce122c7889040844175c4c70c0e60d113a80587326861e524468840ccca41a5d61a167cf9d0e40e1e16619121e20709 0 (by decide +kernel) 103
private theorem h230 : ¬Fits 103 m48 m16 m43 0x8a228800000000000000000022 := by
  exact walk_sound 94 _ _ _ _ 0x5cb8c2038bd091387858f608481b442478d608091e34709083c7c41e64443a2387039d664c4091ab979f2074d91166ce8c421d0b3243c48e 0 (by decide +kernel) 103
private theorem h231 : ¬Fits 103 m50 m16 m43 m39 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact h229
  · intro e0 e1 bit; exact h230
private theorem h232 : ¬Fits 103 m95 m16 m43 m17 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h227
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h231
private theorem h233 : ¬Fits 103 0x7bffffffffffffffffffffff90 m16 m13 m17 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h232
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h234 : ¬Fits 103 0x7bffffffffffffffffffffffd0 m16 m13 m87 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h218
  · intro e0 bit; exact h223
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 103 0x7fffffffffffffffffffffffd0 m16 m13 m0 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h234
private theorem h236 : ¬Fits 103 0x7e7ffffffffffffffffffffe50 0xc1c18000000000000000000000 m34 0x80000000000000000000000180 := by
  exact walk_sound 95 _ _ _ _ 0x2c62c0f91185ce8b38b090c1aacf113e34b9d1a6d70c16382193230fb2182d09616c060d14acd92307c70b346c91b585058c3c496151e7d98e602c68a4230b1d2285914168491c1c68d8d5a585040cc4c0f44b0c1f1e54a931860f99405cd311844825646492144bc7915e6900d3abc70f6260da4526d2ad6644509 0 (by decide +kernel) 103
private theorem h237 : ¬Fits 103 0x7e7ffffffffffffffffffffe50 m35 0xb5b5a000000000000000000000 0x80000000000000000000000180 := by
  exact walk_sound 95 _ _ _ _ 0x5e647112a649044a54a1e1e2cd9c286950d582c90c365462b584099f5e78eb132398213818791125cc8f30bc98b4281513643460f585979b4c78db116c0aaf38516ad22856991c70e151674e9a4810aad262c90a 0 (by decide +kernel) 103
private theorem h238 : ¬Fits 103 0x7e7fffffffffffffffffffff50 m35 m34 0x80000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h236
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h239 : ¬Fits 103 0x7f7fffffffffffffffffffff50 m35 m34 0x80000000000000000000000100 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h238
private theorem h240 : ¬Fits 103 0x7fffffffffffffffffffffff50 m35 m34 m0 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 103 0x7fffffffffffffffffffffbf50 0xc0030000000000000000000000 0xb5eb4000000000000000000000 m0 := by
  exact walk_sound 97 _ _ _ _ 0x174095890389492262b8f9014214b240308a016189212221417148d8993094c984464a0a12ac5860824c281ab0f210c690194059496504480f 0 (by decide +kernel) 103
private theorem h242 : ¬Fits 103 0x7fffffffffffffffffffffbf50 m4 0xb5ebd7ad000000000000000000 m0 := by
  exact walk_sound 97 _ _ _ _ 0x19213499514425980912204142ec581b28a552b5acd60456887a914b96ac5ead59e5a486ab3c94c221878fae3cb4e9c 0 (by decide +kernel) 103
private theorem h243 : ¬Fits 103 0x7fffffffffffffffffffffbf50 m4 0xb5eb4000000000000000000000 0x80020000000000000000000000 := by
  exact walk_sound 97 _ _ _ _ 0xa0956685273298c0b32c923136554a75e6cd0418acf253a3d61e3e990a126818064ec999c182511c2a5108a084480d 0 (by decide +kernel) 103
private theorem h244 : ¬Fits 103 0x7fffffffffffffffffffffff50 m4 0xb5eb4000000000000000000000 m0 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h241
  · intro e0 bit; exact h242
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 103 0x7effffffffffffffffffffff10 m69 0xb7f68000000000000000000000 0x81000000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x40c0c202078f0d40a0b8e1e8ca9746b0a8e2e8172060407882e58b1720793982274f265a68c9f5a60f13546cba044105aa3e5cb94504c68c24a87963c34ea0161101910655141630da25c74e2e2e40fb3164472e3e50c98203109e22712141c35598206978f2278c0c36b858e1a10509 0 (by decide +kernel) 103
private theorem h246 : ¬Fits 103 0x7effffffffffffffffffffff10 m69 m34 0x83040000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x4e7c91e1c5d319268d00e5e5d010665889b36449081e98a912a7c81a3e55396203c49a5a4ce102678924302c8983c5ca263248b2c1c5d23130a8e22123462b3260e952220b96206561110255a22ab090930a4e231a3151c203599e1ecc6883058ea71cbc68812305ac606478d3874a8e607869b34404a25c4c60b5eb071e1ec4d90307870c36687945854709387471b604049936ace8d162020a 0 (by decide +kernel) 103
private theorem h247 : ¬Fits 103 0x7effffffffffffffffffffff50 m69 m34 0x81000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h245
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 103 0x7fffffffffffffffffffffff50 m4 m34 0x81000000000000000000000000 := by
  apply split (p:=96) (by decide)
  · intro bit; exact h247
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h249 : ¬Fits 103 0x7fffffffffffffffffffffffd0 m4 m34 m0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 103 0x78ffffffffffffffffffffff00 0xc3860000000000000000000030 m27 0x840000000000000000000000c6 := by
  exact walk_sound 93 _ _ _ _ 0xbd71720306183c406b12c40b162428ead262c73064c8e901a6cf9038bc98a1cbcf11326488b308459c4a4090a10b8c13366880b467089e5c4458c347859a5c386145a3968f1a2159c2478f9e1030ead3081913102ce1e16797101c70e0c36b09882e6cfb33434509 0 (by decide +kernel) 103
private theorem h251 : ¬Fits 103 0x78ffffffffffffffffffffff00 m111 0xbf7e8000000000000000000000 0x840000000000000000000000c6 := by
  exact walk_sound 93 _ _ _ _ 0xb8f10406cf0a166d00a3a6c78b18c8a15427c61d663c5223a7061d446918e103549e228199118a50975a4c70d46c121e566c899343052030a488d163d8213e3d1a02aa888c20b8d1230b490d42810302030589 0 (by decide +kernel) 103
private theorem h252 : ¬Fits 103 0x78ffffffffffffffffffffff80 m111 m27 0x840000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h250
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h253 : ¬Fits 103 0x7affffffffffffffffffffff80 m111 m27 0x84000000000000000000000084 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 103 0x7bffffffffffffffffffffff80 m111 m27 m23 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 103 0x7bffffffffffffffffffffff80 m44 0xbffd0000000000000000000000 m23 := by
  exact walk_sound 96 _ _ _ _ 0x1ec8f8d38393133460d100e313962848f8c3839017243442c3a44c172434a3026c0aa4643c709526491d546099f3c5ce2042c920f3e7cb1520517182e70d111280b29223039d3c38f302230422487981f34a8b9340490113e608081a98d9036506912e7c71a5c3c687387c416283c39d4c48a93401d8881a3058a 0 (by decide +kernel) 103
private theorem h256 : ¬Fits 103 0x79fffffffffffffffffffffd80 0xc0600000000000000000000070 m27 m14 := by
  exact walk_sound 94 _ _ _ _ 0x5cad92c303151f14b09923a30830384d51e30a881114b0a123a34e3322385a22460bb1203d1312231621248cf143a3c70c3660695524c71c38306b21e28588424ccb14020e311a3ce201ac4f9918585ac3e3981b182999c246180f14355135a7061d1c756911a2d5992274f8e18b918a387850c3a2990f1ac8d8d3a5c68c406180c1c60d0e22acc0a26516191e2c407 0 (by decide +kernel) 103
private theorem h257 : ¬Fits 103 0x79fffffffffffffffffffffd80 0xc0000000000000000000000070 0xbf5fa000000000000000000000 m14 := by
  exact walk_sound 94 _ _ _ _ 0x15a122651101a74f1e4e54a0e4064f0e2ca4a8f4099716307058a 0 (by decide +kernel) 103
private theorem h258 : ¬Fits 103 0x79fffffffffffffffffffffd80 0xc0000000000000000000000070 m27 0x86530800000000000000000000 := by
  exact walk_sound 94 _ _ _ _ 0xda4649091a58809112cbd1903a7080c62b089316b0b93287490b1cc4f9038cc80f0e34d2f38415962270b911430d9d2470bad2828688 0 (by decide +kernel) 103
private theorem h259 : ¬Fits 103 m50 0xc0000000000000000000000070 m27 m14 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h256
  · intro e0 bit; exact h257
  · intro e0 e1 bit; exact h258
private theorem h260 : ¬Fits 103 0x7bffffffffffffffffffffff80 m44 m27 m14 := by
  apply split (p:=97) (by decide)
  · intro bit; exact h259
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h261 : ¬Fits 103 m85 m44 m27 m23 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h254
  · intro e0 bit; exact h255
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 103 0x7bfffffffffffffffffffffdc0 0xc0600000000000000000000030 m13 m68 := by
  exact walk_sound 96 _ _ _ _ 0x182a207901a626071b362c788486c8b0284c7312838e8d2074ba5223440b0e758a02278ba02a4070c327c6a032bc68f4674e0c34c878d0e205303c40e1e2438e1f1c74d911430c9c18656921a74c8d40c080e142d41a2874b901670f882ec0a0f14b4c9344318172659711182cc1a2660c1314898121820f97444c71e382ceae16298332234386 0 (by decide +kernel) 103
private theorem h263 : ¬Fits 103 0x7bfffffffffffffffffffffdc0 m44 0xb45a0000000000000000000000 m68 := by
  exact walk_sound 96 _ _ _ _ 0x62e3238d20223559824717921c2961426696131e5cd9142c880c1658aae384d0321e791151840f1a308d3325a8081e264861542bce18306ce121c9189b26c8d952c6470b0c60e8f28bcb0b0e28688 0 (by decide +kernel) 103
private theorem h264 : ¬Fits 103 0x7bfffffffffffffffffffffdc0 m44 m13 0x8c462000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x2028c9010197331c78eb232ccc104e44a9a3cb0e0e3c7880f3c8891b524888c5a54d0e5a60a15303c38b4450b164e44a8c6258a203a185313c5d2131e2c71c38748863e2980f161c40d 0 (by decide +kernel) 103
private theorem h265 : ¬Fits 103 m85 m44 m13 m68 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h262
  · intro e0 bit; exact h263
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 103 0x7bffffffffffffffffffffffd0 m44 m13 m23 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h261
  · intro e0 e1 bit; exact h265
private theorem h267 : ¬Fits 103 0x7fffffffffffffffffffffffd0 m4 m13 m23 := by
  apply split (p:=98) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h268 : ¬Fits 103 m71 m4 m13 m0 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h235
  · intro e0 bit; exact h249
  · intro e0 e1 bit; exact h267
private theorem h269 : ¬Fits 103 0x7fffffffffffffffffffffff80 0xcf798000000000000000000000 m7 m1 := by
  exact walk_sound 97 _ _ _ _ 0x3979f20ccc152e9cb0e1a88895147c79d64c488e1098c14386c80f386089c52505883e8059426586a31e6552018283a6404189d203561928694951a31119287c81a3c34ea526407073844aa01e64d900e88f15284c88a429d592187d91358c0a0b107cf954448e331c453192258f873e7060a3a70621664878d4238d1d6680809 0 (by decide +kernel) 103
private theorem h270 : ¬Fits 103 0x7dffffffffffffffffffffff00 0xcffcc000000000000000000000 m112 m36 := by
  exact walk_sound 95 _ _ _ _ 0x627071936444a62e60faf24305183a38e3324287a0664058d186511230609105c48609387049e5c4070b4e54b1b422849f3a24e2624286134c6d01f6068688 0 (by decide +kernel) 103
private theorem h271 : ¬Fits 103 0x7dffffffffffffffffffffff00 m26 0xa3c50000000000000000000000 m36 := by
  exact walk_sound 95 _ _ _ _ 0x64c4e9336c088e3c6041e543483160cce22204989e227cd1418710943ab098c10292942674d0a20c0f92365878a16bcb172698a0e2cb49301e28609 0 (by decide +kernel) 103
private theorem h272 : ¬Fits 103 0x7dffffffffffffffffffffff00 m26 m112 m40 := by
  exact walk_sound 95 _ _ _ _ 0x179b3a34da11a5181d24b4e1666409895a689201a78e95644c80916c50913c3d1161c34b9a2260b131638eae203448a587479e3a2482c3048e3024250b01e305b02e5508b3ac470d5654a1d5c4069d382cfac22344a040687303030508 0 (by decide +kernel) 103
private theorem h273 : ¬Fits 103 m46 m26 m112 m36 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h270
  · intro e0 bit; exact h271
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 103 0x7fffffffffffffffffffffff80 m26 m112 m1 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h273
private theorem h275 : ¬Fits 103 0x7fffffffffffffffffffffff80 m26 m7 m82 := by
  exact walk_sound 97 _ _ _ _ 0x245450e1e36c4e913664a0c1490e134240c972c69513182c48e667081f289c98c1e9cc16346098c3ac480e16206324844e0e3488720323840b6658c1b28385a2664068a567c91c5e388a62658d311a3d09b5a3c41c583c60a3c4ce274040487 0 (by decide +kernel) 103
private theorem h276 : ¬Fits 103 m59 m26 m7 m1 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h269
  · intro e0 bit; exact h274
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 103 m60 0xcddd9800000000000000000000 m11 0x900000000000000000000000b4 := by
  exact walk_sound 94 _ _ _ _ 0x191f2280e913c3049d3c24da328445ab2c54f161c44c1c3c3092f22bc58e1218d1464c11903a80499445061138887a2565071a2890b9260cc98d 0 (by decide +kernel) 103
private theorem h278 : ¬Fits 103 m60 m113 0xa5a50000000000000000000000 0x900000000000000000000000b4 := by
  exact walk_sound 94 _ _ _ _ 0x14981cacb8f3c50c9c24618921c1858e34a0e9b4458a1f1a2d19a247871d3e3cf98202c4a42c552a0127c8a22c2471d3838e331a3c50c 0 (by decide +kernel) 103
private theorem h279 : ¬Fits 103 m60 m113 m11 0x909000000000000000000000b4 := by
  exact walk_sound 94 _ _ _ _ 0x6458f101698a1642cc59314c0b133e7030e20718121a3191d24746a22c3071e30c080d168170f182998e307469b60506205abccaf342c309 0 (by decide +kernel) 103
private theorem h280 : ¬Fits 103 m103 m113 m11 0x900000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h277
  · intro e0 bit; exact h278
  · intro e0 e1 bit; exact h279
private theorem h281 : ¬Fits 103 0x7bffffffffffffffffffffff40 m113 m11 0x90000000000000000000000024 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h280
private theorem h282 : ¬Fits 103 0x7bffffffffffffffffffffff40 m28 m104 0x90000000000000000000000024 := by
  exact walk_sound 96 _ _ _ _ 0x16ac363c7232e4cf9010c8e0e3abc9101ac8e913a653901a28f1e1a8570d1e18e9a1c61591146d8a03e3040b5e58a1b40187a02c8ca0c1a6900c34587862ec882d1c3451a3060a1250a8aaf2868c1666708193848d1c1e286ae3444f2f2634e9d1c613941e1840b5c74d8d3c70e0c1ca4d112c5c90c406081d604430814bd0923ac0b08409599114b8f0e465c91c383598e1818589 0 (by decide +kernel) 103
private theorem h283 : ¬Fits 103 0x7affffffffffffffffffffff00 0xcc0000000000000000000000cc 0xa7940000000000000000000000 0x91200000000000000000000024 := by
  exact walk_sound 94 _ _ _ _ 0x321e5cf8e1a707984238e17262462e3844f9d1c2ce1d167179320304323250e9a1a38e991e819121c20e9b1ec58335e7c6a0304859412c4f10306091c5a3848c3e515951e84eab322c68a 0 (by decide +kernel) 103
private theorem h284 : ¬Fits 103 0x7affffffffffffffffffffff00 0xcc0000000000000000000000cc m11 0x93648000000000000000000024 := by
  exact walk_sound 94 _ _ _ _ 0xcce9b24c8d142cbcf914278f0a18808143a30f2b28384323a34f1c183981f1a8980e22205af3234d21183d82024796931a2989d2478d101878d1132bc80f1621930444071a3a4ccaf263c62c3c48cb02c44f981c6d68e2020589 0 (by decide +kernel) 103
private theorem h285 : ¬Fits 103 m103 0xcc0000000000000000000000cc m11 0x91200000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h283
  · intro e0 e1 bit; exact h284
private theorem h286 : ¬Fits 103 0x7bffffffffffffffffffffff40 m28 m11 0x91200000000000000000000024 := by
  apply split (p:=96) (by decide)
  · intro bit; exact h285
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h287 : ¬Fits 103 m85 m28 m11 0x90000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h281
  · intro e0 bit; exact h282
  · intro e0 e1 bit; exact h286
private theorem h288 : ¬Fits 103 m59 m28 m11 m1 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h287
private theorem h289 : ¬Fits 103 m61 0xcccc0000000000000000000000 m62 m19 := by
  exact walk_sound 96 _ _ _ _ 0x630546488b5c6c78f506858d3e48a1d1e84920263880a4260a1a32388ac2c5ce2c20345262858d2f183cb2c202d80c1c243a0606481f2c608891e7101144a091016c0e103874e0f1ac0e1440bc7100ec09193e787a0604059c3644cae202cd9a5c7c6071264c952a58f9040a88933eacd9b4250506 0 (by decide +kernel) 103
private theorem h290 : ¬Fits 103 m61 m28 m84 m19 := by
  exact walk_sound 96 _ _ _ _ 0x2f405101b626879d34486865e7491b36307252648f0c4238f15202c309646499d3a24e2f221869d3c3cc942238e8f3c5c69d5a38486162991b3c2c7313c40c9b202c6221a50f8e38707065288e311c445894034b21187d8101c5569258b591f164d72f4044e1d1a68c0e12307b03a6088f605499d1a5cb9234c88090c2d8182854e9216694953eb88891c30507 0 (by decide +kernel) 103
private theorem h291 : ¬Fits 103 m61 m28 m62 0x94948000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0x4478d984460b99543ca1534c071136a8aa93c6ca165eb8d0e1a54e134078e0f0e3181d266ce2264388896470822604c8b33840aa82438d8d3238e2f1e2848c0cc4c8d348480e423cb9b1a7069c2e3c60a565891a2c3c61a6645130203848b 0 (by decide +kernel) 103
private theorem h292 : ¬Fits 103 m85 m28 m62 m19 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h289
  · intro e0 bit; exact h290
  · intro e0 e1 bit; exact h291
private theorem h293 : ¬Fits 103 m59 m28 m7 m19 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h294 : ¬Fits 103 m63 m28 m7 m1 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h276
  · intro e0 bit; exact h288
  · intro e0 e1 bit; exact h293
private theorem h295 : ¬Fits 103 0x7dfffffffffffffffffffffe20 0xc3c78600000000000000000000 m2 m36 := by
  exact walk_sound 95 _ _ _ _ 0x5e6499f3e1459630451ac643828c326491b2a2c51a644980b1c24d312e491a034b88091678f9d16819901829099643c499643c520664509d668080d 0 (by decide +kernel) 103
private theorem h296 : ¬Fits 103 0x7dfffffffffffffffffffffe20 0xc3860000000000000000000000 0xaaaa0000000000000000000000 m36 := by
  exact walk_sound 95 _ _ _ _ 0x1831306490e4c50a9c323070a2a6871856507922a5ca28264048b4e7c81b32447ac3a50ca8244052b2e4caa92440fb31a686321c2c485 0 (by decide +kernel) 103
private theorem h297 : ¬Fits 103 0x7dfffffffffffffffffffffe20 0xc3860000000000000000000000 m2 0x90900000000000000000000048 := by
  exact walk_sound 95 _ _ _ _ 0x31645c88d2a7479d3c4448c444caa418ccd153aac78c126900d38c488f0a29732402469d367088e526071f1e6d8121a7cb322a28db21c30c1e32c48302e1448b 0 (by decide +kernel) 103
private theorem h298 : ¬Fits 103 0x7dffffffffffffffffffffff20 0xc3860000000000000000000000 m2 m36 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h295
  · intro e0 bit; exact h296
  · intro e0 e1 bit; exact h297
private theorem h299 : ¬Fits 103 0x7dffffffffffffffffffffff20 m70 0xab540000000000000000000000 m36 := by
  exact walk_sound 96 _ _ _ _ 0x18b03a386af6274a8b5670c1e2e80a0d1e30a9b2460c8c1284cb11e3069d384cd301e30ead5c80d0516298b03640e9d0a695921230d9d1e7cb8f126d6901a28d1330c571a3250b30384491d427448b407451d484880c1c7189f3a3cf8e2e7878b4044b9f3c40f1726c888a18c521728906a02a4c9a42a2861b3838f9954386174a4998a1a2c488 0 (by decide +kernel) 103
private theorem h300 : ¬Fits 103 0x7cffffffffffffffffffffff00 m109 m65 m40 := by
  exact walk_sound 94 _ _ _ _ 0x5c98a9316c519214b0e9442cc70f18c4d923c7058c3e6451c603880d12755905e2961c1c2d59a1ead08e18b90913a78e8e16bc919407c621603c5895e788a05e508193c2502e1a38ea112757121c690b03c3c508 0 (by decide +kernel) 103
private theorem h301 : ¬Fits 103 0x7cffffffffffffffffffffff00 m70 m65 0x95a9000000000000000000004a := by
  exact walk_sound 94 _ _ _ _ 0xbcd9c44bcf0d366850b607083240389315e5490a5c34a20163111d348c8961cb079d1a7ce1c1a3079b443502b26385895c707323c486af4440f3122384a52258cb11a48c9912c478e16b1815223459b40406222058c191a31030282c5323c50f33223109a1c6588f1a2c488 0 (by decide +kernel) 103
private theorem h302 : ¬Fits 103 0x7cffffffffffffffffffffff20 m70 m65 m40 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h300
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h301
private theorem h303 : ¬Fits 103 0x7dffffffffffffffffffffff20 m70 m2 m40 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h302
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h304 : ¬Fits 103 0x7dffffffffffffffffffffffa0 m70 m2 m36 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h298
  · intro e0 bit; exact h299
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 103 0x7fffffffffffffffffffffffa0 m70 m2 m1 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h304
private theorem h306 : ¬Fits 103 0x7fffffffffffffffffffffff20 m35 m66 m1 := by
  exact walk_sound 97 _ _ _ _ 0x2e3a48e991c2cd1c1239015582478c2aa4e313e6971d247d20f1464d8f32a0b09163589f2068f8b20ccd0a1a60d913c2cc8e1270d0d663850c10897ac383c6293040b26303c6a32c5100d3a6c932203851626c90122c4cc19504468b345cb1b524459f66459881430485 0 (by decide +kernel) 103
private theorem h307 : ¬Fits 103 0x7fffffffffffffffffffffff20 m4 0xabfd5000000000000000000000 m1 := by
  exact walk_sound 97 _ _ _ _ 0xdab3248f1c3a2c8204024e1a1a28e9d663c58e366cd171aa829450ad7305248a8a4224f992c611273a80d172c3529b247d7112624b303a4cf91425880964787a00a6598e202050c 0 (by decide +kernel) 103
private theorem h308 : ¬Fits 103 0x7fffffffffffffffffffffff20 m4 m66 m72 := by
  exact walk_sound 97 _ _ _ _ 0x646ce33588488a5a7c6a4342878c507491c3c287173c39229243c60b4e7c91c3a2c714403ce14264061a3e34b272a390a52470f2f563888c26605a1103559a244cf0d585c8985c585880a3c509 0 (by decide +kernel) 103
private theorem h309 : ¬Fits 103 0x7fffffffffffffffffffffffa0 m4 m66 m1 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h306
  · intro e0 bit; exact h307
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 103 m46 m88 m106 m82 := by
  exact walk_sound 96 _ _ _ _ 0x139d1c64f211855193166d79f22746a228446094c64a1f387848f36787994c4480d149ca123a414162a659901a28e1f1a7ccae22385a52054b2a204cfac246d0296278c871eb8e0e3a7038f1644488 0 (by decide +kernel) 103
private theorem h311 : ¬Fits 103 0x7dfffffffffffffffffffffe80 0xc0c00000000000000000000060 m2 m102 := by
  exact walk_sound 95 _ _ _ _ 0x5e74d2062706a1407850b62706a130307105e6071a342c79d3e3cdb3223860966bcb921ac4c8c2e4ca8d14c8e8e3e6178d202d81c1a60a93188881e2e3c53148613911860f2c1a4d68c142c487 0 (by decide +kernel) 103
private theorem h312 : ¬Fits 103 0x7dfffffffffffffffffffffe80 m88 0xaaaa0000000000000000000000 m102 := by
  exact walk_sound 95 _ _ _ _ 0x1cc5517242d3912480f101a787963a40f10425088e1294b944040f12425088c4c38d1556446136454fb11c34507 0 (by decide +kernel) 103
private theorem h313 : ¬Fits 103 0x7dfffffffffffffffffffffe80 m88 m2 0x96d6d200000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0x3d7ae6464c9b3254d283e4981d2a4161d265d19524315b1547090b6050b1b263169f2488c111684f1e1679692141c48d 0 (by decide +kernel) 103
private theorem h314 : ¬Fits 103 m46 m88 m2 m102 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h311
  · intro e0 bit; exact h312
  · intro e0 e1 bit; exact h313
private theorem h315 : ¬Fits 103 0x7dffffffffffffffffffffffa0 m88 m2 m82 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h310
  · intro e0 e1 bit; exact h314
private theorem h316 : ¬Fits 103 0x7fffffffffffffffffffffffa0 m4 m2 m82 := by
  apply split (p:=97) (by decide)
  · intro bit; exact h315
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h317 : ¬Fits 103 m63 m4 m2 m1 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h305
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact h316
private theorem h318 : ¬Fits 103 0x7effffffffffffffffffffff00 0xc79e3000000000000000000000 m89 m3 := by
  exact walk_sound 95 _ _ _ _ 0x697a222706a12a3882a2e48e981e30e92664068936ace0e307470f348461d5e4878a505489d147d98f208c9ae2838ead18c468a1220c9b28a86953040993244510858ccb0b 0 (by decide +kernel) 103
private theorem h319 : ¬Fits 103 0x7effffffffffffffffffffff00 0xc78c0000000000000000000000 0xa28000000000000000000000a2 m3 := by
  exact walk_sound 95 _ _ _ _ 0x160c6478e2d606080d5c509a31a2979a1c807a05acc90a18b0e9234cc90c3e4d792147571016344af3e48e9d1828da0126d7121e2d797227c9172a4cfb3224861f30451302228d99167d8911e8512e3430688 0 (by decide +kernel) 103
private theorem h320 : ¬Fits 103 0x7effffffffffffffffffffff00 0xc78c0000000000000000000000 m89 0x9b640000000000000000000000 := by
  exact walk_sound 95 _ _ _ _ 0xfb032a0b1018793172878f8c1029498204510a4649890183551a2a78d0f1c89012425461d3a38d2626744b0102868b 0 (by decide +kernel) 103
private theorem h321 : ¬Fits 103 0x7effffffffffffffffffffff40 0xc78c0000000000000000000000 m89 m3 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h318
  · intro e0 bit; exact h319
  · intro e0 e1 bit; exact h320
private theorem h322 : ¬Fits 103 0x7effffffffffffffffffffff40 m35 m89 m100 := by
  exact walk_sound 96 _ _ _ _ 0x18b0307ce9e5e6881c3c2870e32808212684a0e1425622288461824347b2545080c387090e5054b18644c7a13c28d25243848b0cc0f0e3e64a90366c91c30304a23a4979016350902c789972458d25263c599422cba62c34d1a2469692148561060c590a1824308 0 (by decide +kernel) 103
private theorem h323 : ¬Fits 103 0x7effffffffffffffffffffff60 m35 m89 m3 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h321
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 103 0x7fffffffffffffffffffffff60 m35 m7 m3 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h323
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h325 : ¬Fits 103 0x7effffffffffffffffffffff20 m69 0xa3c50000000000000000000000 m3 := by
  exact walk_sound 96 _ _ _ _ 0x11af5a5c88c387080f3468a97504d131183c72434450944079812205971a22a182b3c44f1028bd7142c297192688e05122d715288049d5c7c48544b5990143071a4030bad2a5102f4071196247459a664460e607079c383071d3c3ce2c22385892ccd1902a2d8152070c0e1635714266d20e187d0955e5070b12ad89f207d99018bcc142aac88934b878c1628288 0 (by decide +kernel) 103
private theorem h326 : ¬Fits 103 0x7effffffffffffffffffffff20 m69 0xa1400000000000000000000000 0x9b640000000000000000000000 := by
  exact walk_sound 96 _ _ _ _ 0xa8f8e2e81523206121724a99973c3c919365051130b90913e7c70f366c79f4e5080a126579f2074b911ccc990462cf9a5e4470a46409a01c78a2c243c8a32690a0b2488a9d62746a01828488 0 (by decide +kernel) 103
private theorem h327 : ¬Fits 103 0x7effffffffffffffffffffff60 m69 0xa1400000000000000000000000 m3 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h325
  · intro e0 e1 bit; exact h326
private theorem h328 : ¬Fits 103 0x7fffffffffffffffffffffff60 m4 0xa1400000000000000000000000 m3 := by
  apply split (p:=96) (by decide)
  · intro bit; exact h327
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h329 : ¬Fits 103 0x7fffffffffffffffffffffff60 m4 m7 m101 := by
  exact walk_sound 98 _ _ _ _ 0x1250594a344a100c58a8e9f54a0b152ca141e525498e5658a8c2a9d01a5a8d5152648a294a68c0e3284a976660a8d18b8b962e812a71e3860b5278a9f5654a1f3e211a82630f1b206940d3238c97206960e1a185895ea499d3671226285191022254952880f93646491b284088916ace934680710387481a4e4490b60888994a5c8255e449a4225919242c028c162440a 0 (by decide +kernel) 103
private theorem h330 : ¬Fits 103 m63 m4 m7 m3 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h324
  · intro e0 bit; exact h328
  · intro e0 e1 bit; exact h329
private theorem h331 : ¬Fits 103 m71 m4 m7 m1 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h294
  · intro e0 bit; exact h317
  · intro e0 e1 bit; exact h330
private theorem h332 : ¬Fits 103 0x7ffffffffffffffffffffffff8 m4 m7 m0 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h214
  · intro e0 bit; exact h268
  · intro e0 e1 bit; exact h331
private theorem h333 : ¬Fits 103 0x7ffffffffffffffffffffffffc m4 m0 m0 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact h332
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h334 : ¬Fits 103 0x7ffffffffffffffffffffffffe m0 m0 m0 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 103 3 := initial h334
end KPrime103Guided103

namespace KPrime103Bounds
theorem forced_103 : ¬TargetSums.Avoidable 103 3 := KPrime103Guided103.result
end KPrime103Bounds

theorem TargetSums.prime_103 : TargetSums.prime_103.Statement := KPrime103Bounds.forced_103
