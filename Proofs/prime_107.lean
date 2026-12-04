import TargetSums.Statements

namespace KPrime107Sum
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
end KPrime107Sum

namespace KPrime107Sum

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

end KPrime107Sum

namespace KPrime107Sum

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
end KPrime107Sum

namespace KPrime107Guided107
open KPrime107Sum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private abbrev m0 : Nat := 0x800000000000000000000000000
private abbrev m1 : Nat := 0x900000000000000000000000000
private abbrev m2 : Nat := 0xaa0000000000000000000000000
private abbrev m3 : Nat := 0x990000000000000000000000000
private abbrev m4 : Nat := 0xff0000000000000000000000000
private abbrev m5 : Nat := 0xa00000000000000000000000000
private abbrev m6 : Nat := 0xc00000000000000000000000000
private abbrev m7 : Nat := 0xfe0000000000000000000000000
private abbrev m8 : Nat := 0xf00000000000000000000000000
private abbrev m9 : Nat := 0xd80000000000000000000000000
private abbrev m10 : Nat := 0xa50000000000000000000000000
private abbrev m11 : Nat := 0xdd8000000000000000000000000
private abbrev m12 : Nat := 0x948000000000000000000000000
private abbrev m13 : Nat := 0x880000000000000000000000000
private abbrev m14 : Nat := 0xb40000000000000000000000000
private abbrev m15 : Nat := 0xbf4000000000000000000000000
private abbrev m16 : Nat := 0x861000000000000000000000000
private abbrev m17 : Nat := 0x800000000000000000000000008
private abbrev m18 : Nat := 0xc60000000000000000000000000
private abbrev m19 : Nat := 0xcc0000000000000000000000000
private abbrev m20 : Nat := 0xfff800000000000000000000000
private abbrev m21 : Nat := 0x820000000000000000000000020
private abbrev m22 : Nat := 0x6efffffffffffffffffffffff00
private abbrev m23 : Nat := 0x810000000000000000000000008
private abbrev m24 : Nat := 0xb5a000000000000000000000000
private abbrev m25 : Nat := 0xc000000000000000000000000c0
private abbrev m26 : Nat := 0xfff000000000000000000000000
private abbrev m27 : Nat := 0x75fffffffffffffffffffffff00
private abbrev m28 : Nat := 0xf78000000000000000000000000
private abbrev m29 : Nat := 0x7affffffffffffffffffffffe40
private abbrev m30 : Nat := 0x840000000000000000000000000
private abbrev m31 : Nat := 0xa00000000000000000000000014
private abbrev m32 : Nat := 0xdec000000000000000000000000
private abbrev m33 : Nat := 0xce6000000000000000000000000
private abbrev m34 : Nat := 0xc30000000000000000000000000
private abbrev m35 : Nat := 0x820000000000000000000000000
private abbrev m36 : Nat := 0x8a2000000000000000000000000
private abbrev m37 : Nat := 0x820000000000000000000000010
private abbrev m38 : Nat := 0x800000000000000000000000088
private abbrev m39 : Nat := 0xdfec00000000000000000000000
private abbrev m40 : Nat := 0xa50000000000000000000000014
private abbrev m41 : Nat := 0x8c4000000000000000000000000
private abbrev m42 : Nat := 0xc18000000000000000000000000
private abbrev m43 : Nat := 0x900000000000000000000000048
private abbrev m44 : Nat := 0x800000000000000000000000040
private abbrev m45 : Nat := 0xffff00000000000000000000000
private abbrev m46 : Nat := 0x8a2000000000000000000000022
private abbrev m47 : Nat := 0x912000000000000000000000048
private abbrev m48 : Nat := 0xf000000000000000000000000f0
private abbrev m49 : Nat := 0x880000000000000000000000008
private abbrev m50 : Nat := 0x8000000000000000000000000a0
private abbrev m51 : Nat := 0xa0a000000000000000000000028
private abbrev m52 : Nat := 0xd8000000000000000000000006c
private abbrev m53 : Nat := 0xb4000000000000000000000005a
private abbrev m54 : Nat := 0xc00000000000000000000000030
private abbrev m55 : Nat := 0x800800000000000000000000000
private abbrev m56 : Nat := 0x800000000000000000000001000
private abbrev m57 : Nat := 0x7dfffffffffffffffffffffff80
private abbrev m58 : Nat := 0x800000000000000000000000060
private abbrev m59 : Nat := 0x79ffffffffffffffffffffffb80
private abbrev m60 : Nat := 0x840000000000000000000000042
private abbrev m61 : Nat := 0x79fffffffffffffffffffffff80
private abbrev m62 : Nat := 0x6fffffffffffffffffffffff760
private abbrev m63 : Nat := 0x6ffffffffffffffffffffffff60
private abbrev m64 : Nat := 0x6efffffffffffffffffffffff20
private abbrev m65 : Nat := 0x6cfffffffffffffffffffffff00
private abbrev m66 : Nat := 0xf1e000000000000000000000000
private abbrev m67 : Nat := 0x993200000000000000000000000
private abbrev m68 : Nat := 0x6fffffffffffffffffffffffec0
private abbrev m69 : Nat := 0x6f7fffffffffffffffffffffe40
private abbrev m70 : Nat := 0x880000000000000000000000118
private abbrev m71 : Nat := 0x7ffffffffffffffffffffffffc0
private abbrev m72 : Nat := 0xa54a00000000000000000000000
private abbrev m73 : Nat := 0x7bffffffffffffffffffffffec0
private abbrev m74 : Nat := 0xa00000000000000000000000028
private abbrev m75 : Nat := 0x7ffffffffffffffffffffffffe0
private abbrev m76 : Nat := 0xdb6000000000000000000000000
private abbrev m77 : Nat := 0xab5400000000000000000000000
private abbrev m78 : Nat := 0xaa00000000000000000000000aa
private abbrev m79 : Nat := 0xaaa800000000000000000000000
private abbrev m80 : Nat := 0xc71800000000000000000000000
private abbrev m81 : Nat := 0xb6d000000000000000000000000
private abbrev m82 : Nat := 0x7fffffffffffffffffffffffff0
private abbrev m83 : Nat := 0x912000000000000000000000000
private abbrev m84 : Nat := 0x82000000000000000000000008a
private abbrev m85 : Nat := 0x900000000000000000000000090
private abbrev m86 : Nat := 0xf7ef00000000000000000000000
private abbrev m87 : Nat := 0x6efffffffffffffffffffffff40
private abbrev m88 : Nat := 0x909000000000000000000000000
private abbrev m89 : Nat := 0x888800000000000000000000008
private abbrev m90 : Nat := 0xf0f000000000000000000000000
private abbrev m91 : Nat := 0x8c4000000000000000000000008
private abbrev m92 : Nat := 0x924000000000000000000000000
private abbrev m93 : Nat := 0xa02800000000000000000000000
private abbrev m94 : Nat := 0x7b7fffffffffffffffffffffe40
private abbrev m95 : Nat := 0x7bfffffffffffffffffffffffc0
private abbrev m96 : Nat := 0x800000000000000000000000050
private abbrev m97 : Nat := 0x800000000000000000000000010
private abbrev m98 : Nat := 0x76fffffffffffffffffffffff00
private abbrev m99 : Nat := 0x800000000000000000000000020
private abbrev m100 : Nat := 0x900000000000000000000000024
private abbrev m101 : Nat := 0xc00000000000000000000000060
private abbrev m102 : Nat := 0xa000000000000000000000000a0
private abbrev m103 : Nat := 0xffffff000000000000000000000
private abbrev m104 : Nat := 0x801000000000000000000001002
private abbrev m105 : Nat := 0x804000000000000000000000040
private abbrev m106 : Nat := 0x880000000000000000000000044
private abbrev m107 : Nat := 0x75fffffffffffffffffffffff80
private abbrev m108 : Nat := 0xfe1fc0000000000000000000000
private abbrev m109 : Nat := 0x79fffffffffffffffffffffff90
private abbrev m110 : Nat := 0x8c4000000000000000000000046
private abbrev m111 : Nat := 0xfffc00000000000000000000000
private abbrev m112 : Nat := 0x936480000000000000000000000
private abbrev m113 : Nat := 0x6efffffffffffffffffffffff60
private abbrev m114 : Nat := 0x924000000000000000000000092
private abbrev m115 : Nat := 0x96d200000000000000000000096
private abbrev m116 : Nat := 0x9b6400000000000000000000000
private abbrev m117 : Nat := 0x9dc800000000000000000000000
private abbrev m118 : Nat := 0x96d200000000000000000000000
private abbrev m119 : Nat := 0xddbb00000000000000000000000
private abbrev m120 : Nat := 0x7afffffffffffffffffffffff40
private abbrev m121 : Nat := 0xdbf6c0000000000000000000000
private abbrev m122 : Nat := 0xdffb00000000000000000000000
private abbrev m123 : Nat := 0xaf5000000000000000000000000
private abbrev m124 : Nat := 0xa28000000000000000000000014
private abbrev m125 : Nat := 0xd9b000000000000000000000000
private abbrev m126 : Nat := 0x7afffffffffffffffffffffff00
private abbrev m127 : Nat := 0xcf7980000000000000000000000
private abbrev m128 : Nat := 0xc30000000000000000000000030
private abbrev m129 : Nat := 0xc06000000000000000000000070
private abbrev m130 : Nat := 0xa28000000000000000000000000
private abbrev m131 : Nat := 0xa3c500000000000000000000000
private abbrev m132 : Nat := 0xcd9800000000000000000000000
private theorem h0 : ¬Fits 107 0x7fffffffffffffffffffeffefb0 0xffffffffffff800000000000000 m0 m0 := by
  exact walk_sound 101 _ _ _ _ 0x6891c6050b912a8091c64291a06894f082ca07b024b0f8b1e5d12c504d1883e88f1d 0 (by decide +kernel) 107
private theorem h1 : ¬Fits 107 0x7fffffffffffffffffffeffefb0 0xffffff800000000000000000000 0x800000800000000000000000000 m0 := by
  exact walk_sound 101 _ _ _ _ 0x5152954ad42756b4a8e1c48fa26a6c29f2a5022a38cc48a38849914acd5125050a9f1ed4996527c8080ecc42250c90a348352925e648071084f0868407a4229859c287ce8528c92922c150b22a702251e90db11a7c41040d5287349d02e4e6c7145298b17 0 (by decide +kernel) 107
private theorem h2 : ¬Fits 107 0x7ffffffffffffffffffffffefb0 0xffffff800000000000000000000 m0 m0 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 107 0x7ff7fffffffffffffffffffe3b0 0xffffffffc000000000000000000 m55 m56 := by
  exact walk_sound 99 _ _ _ _ 0x28389a960bc71e2680c1b62789253a7d5a6407d42e282579a3864e8d2cd44293a515a942752991cc540d1ca50112e8cc9e1ea9a95 0 (by decide +kernel) 107
private theorem h4 : ¬Fits 107 0x7ff7fffffffffffffffffffe3b0 m103 0x802802000000000000000000000 m56 := by
  exact walk_sound 99 _ _ _ _ 0x7849c323cea20e38eae369d11134b87330e74ba31ab4896 0 (by decide +kernel) 107
private theorem h5 : ¬Fits 107 0x7ff7fffffffffffffffffffe3b0 m103 m55 0x802000000000000000000001004 := by
  exact walk_sound 99 _ _ _ _ 0x5a64698665879a2a5d99c22c918d4a9da12205d3106640baa1c4c49b40bcea20864d2138410ac6a3549c2074e1b4c4cf141054ca33684907 0 (by decide +kernel) 107
private theorem h6 : ¬Fits 107 0x7ff7fffffffffffffffffffe7b0 m103 m55 m56 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 107 0x7ff7fffffffffffffffffffe7b0 m20 0x801801000000000000000000000 m56 := by
  exact walk_sound 100 _ _ _ _ 0x1554607901ec0b0e486c89542cc88f1a8952858cce0f386c52a288869548c079364a93271088caf30607af5a40f2d243420f52cc9aa42c971f64202353e78d1d684c517 0 (by decide +kernel) 107
private theorem h8 : ¬Fits 107 0x7fe7fffffffffffffffffffe3b0 0xfffffe000000000000000000000 0x800800000000000000000000800 m104 := by
  exact walk_sound 98 _ _ _ _ 0x144e5421136d500942d078e0aa08953a74f0e4ccc98f0a78c9a24b0cac424c2074a6ca263a48aa23884a916a58cab20504a13884e05389ce914268d0e087cd2c52d49874044e225284908 0 (by decide +kernel) 107
private theorem h9 : ¬Fits 107 0x7fe7fffffffffffffffffffe3b0 m20 0x802802000000000000000000802 m104 := by
  exact walk_sound 98 _ _ _ _ 0x161f28b1015427da9f2a850223038cb0303489d42d4b96 0 (by decide +kernel) 107
private theorem h10 : ¬Fits 107 0x7fe7fffffffffffffffffffe3b0 m20 0x800800000000000000000000800 0x803004000000000000000001006 := by
  exact walk_sound 98 _ _ _ _ 0xa8e9e3674e1c268101b1e102a33a14e2d262039228848a24058b8f3688ba1583c70d646892026117b15c809873a6c23132d439c6240a89 0 (by decide +kernel) 107
private theorem h11 : ¬Fits 107 0x7fe7fffffffffffffffffffe7b0 m20 0x800800000000000000000000800 m104 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 107 0x7ff7fffffffffffffffffffe7b0 m20 m55 m104 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 107 0x7ff7fffffffffffffffffffefb0 m20 m55 m56 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 107 0x7ffffffffffffffffffffffefb0 m20 m55 m0 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 107 0x7ffffffffffffffffffffffffb0 m20 m0 m0 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 107 0x7dffffffffffffffffffffffd80 0xffffff800000000000000000000 m35 m44 := by
  exact walk_sound 99 _ _ _ _ 0x40d18982e61191343928a1a68d0e344d6181a1ca22446499d46bd8351e1cbaa60605963850b9d166901d1c8da972e58e2340410a222303955051a102674c9d5e2869746709976078b145a44a903e7562b2e60eb4623522a56689994e94fa84ca1012 0 (by decide +kernel) 107
private theorem h17 : ¬Fits 107 0x7dffffffffffffffffffffffd80 m45 0x824100000000000000000000000 m44 := by
  exact walk_sound 99 _ _ _ _ 0x21345190d1c34918284cc971a985b21c21617288132a36710070e917b52eb4f15447462656406a048412b02ead996108cea03a5109a26c86b41a7912f5c7070f 0 (by decide +kernel) 107
private theorem h18 : ¬Fits 107 0x7dbfffffffffffffffffffffc80 m103 0x820000000000000000000000208 m105 := by
  exact walk_sound 97 _ _ _ _ 0x22305cd1e1c2cd9e22693971c29a1d2e805194e588076850aa23c2c719363d12d28383a7286482a30910931458ca314bd9b220509183c54391262d32d6ac193430b8d8d 0 (by decide +kernel) 107
private theorem h19 : ¬Fits 107 0x7dbfffffffffffffffffffffc80 m45 0x82820000000000000000000020a m105 := by
  exact walk_sound 97 _ _ _ _ 0x8996864521565479f22707b35ebd093566479f146da131634ca21a88c9a161cc9624719120e28d1a165d7941884c9b5e7878e 0 (by decide +kernel) 107
private theorem h20 : ¬Fits 107 0x7dbfffffffffffffffffffffc80 m45 0x820000000000000000000000208 0x80c040000000000000000000040 := by
  exact walk_sound 97 _ _ _ _ 0xcb25acd51d147481e422c89c38390b0242c7993c4500a36387b23c6948f1c71793603051a524859a462911c1c3ce935e5461c584450b1ad10163e613161c34e1c28a4fa94244587 0 (by decide +kernel) 107
private theorem h21 : ¬Fits 107 0x7dbfffffffffffffffffffffd80 m45 0x820000000000000000000000208 m105 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 107 0x7dffffffffffffffffffffffd80 m45 m35 m105 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 107 m57 m45 m35 m44 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 107 0x75dfffffffffffffffffffffb80 0xfffffc000000000000000000000 m36 0x800000000000000000000000450 := by
  exact walk_sound 97 _ _ _ _ 0x17182a70c0d1c6d1103cc480e126d009448079c2e35a0c1c20e1f1c7d7981a6cd8f42d461038759a2221cd936478aa63e715912a3d79d3c7d21e10a4e2d2048a914070d1b4abcea258d4b0b 0 (by decide +kernel) 107
private theorem h25 : ¬Fits 107 0x75dfffffffffffffffffffffb80 m26 0x8a2288000000000000000000000 0x800000000000000000000000450 := by
  exact walk_sound 97 _ _ _ _ 0x2f3648d211e3991c1a897952220d9c1c7cb8d1078b8e3aac888209ca1212acb903c44e09245cc963ec49082c75994123839a423510f343049f3c30f2c2624424363d1ad26250322674caf1a244073c4578f547cc1f1e6501f2838a944ed4fa02c6cc1b2c507153488f23645080b 0 (by decide +kernel) 107
private theorem h26 : ¬Fits 107 0x75dffffffffffffffffffffff80 m26 m36 0x800000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 107 0x7ddffffffffffffffffffffff80 m26 m36 0x800000000000000000000000440 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 107 m57 m26 m36 m44 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 107 m27 0xffffe0000000000000000000000 m37 m106 := by
  exact walk_sound 98 _ _ _ _ 0x653ab2265110369159c248da315648d155a60d1028211b26694c1642517161c7ce951694d90145d2ab2265110328969a24959352e50e233048b10149c6ad6294e1a2a8cc17307080a2e710231a898921c20a9d6a6ce2714412922c7da333c8cb213450da352bc8aa60d4c0c 0 (by decide +kernel) 107
private theorem h30 : ¬Fits 107 m27 m26 0x830400000000000000000000010 m106 := by
  exact walk_sound 98 _ _ _ _ 0x162b1c6068e647878c5e787a53a4070b586ca25303879e324cead263c58a5c6c9a538348a52c50f0e38c0b0c1464e9036d488c3ac8791565570d1828588587891f3a406193a391ad22345173250f91565868c367070d2eb070f1420621268451a5c3c69f5a35a182ec4e8d386c70c20ace963c6c888426519624305a16680a1f24a8b0f20cd01d4620eae242d09d2098f244450689 0 (by decide +kernel) 107
private theorem h31 : ¬Fits 107 m27 m26 m37 0x891000000000000000000000044 := by
  exact walk_sound 98 _ _ _ _ 0x303a589202eb4e94347468a6a7c89d68545083e6cf8c446c60a20b0e8e648c88d608891d404c688608089d383841e3a390b5222060a587ca1e227850d367c5174a5880c12bd016467c8a52e404b52a4900940c0a8f10b8e963c7c7083e906a166444093e846a3663841e6a3d810123101f2a6ce90348c6883e9198f127121c445050b 0 (by decide +kernel) 107
private theorem h32 : ¬Fits 107 m107 m26 m37 m106 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 107 m57 m26 m35 m106 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h34 : ¬Fits 107 0x7dfffffffffffffffffffffff90 m26 m35 m44 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 107 0x79efffffffffffffffffffff780 0xfffffc000000000000000000000 m16 0x800000000000000000000000860 := by
  exact walk_sound 97 _ _ _ _ 0x18192a80f891878e8930b4a0e1a6d1103c7878936d48a45a4868c0e90c151a54c94388c81d3848607366c919584c7095c7071c263461b2eb4b110e68d8f36d498e3a74e222420f146478aa140814102a3cb1d407491c3a3ceb41e3849e3e64a90506d6a75a84a0a 0 (by decide +kernel) 107
private theorem h36 : ¬Fits 107 0x79efffffffffffffffffffff780 m108 0x8e7100000000000000000000000 0x800000000000000000000000860 := by
  exact walk_sound 97 _ _ _ _ 0x647c89c402482d3660f10504868c0ea8f8e38746113c38ca11ab1114584c50910c889620a8c093ad470a3c44f991a4d29868245073a7ca9b485c89f34c8a1444612b0122840f 0 (by decide +kernel) 107
private theorem h37 : ¬Fits 107 0x79efffffffffffffffffffff780 m108 m16 0x8800000000000000000000008e6 := by
  exact walk_sound 97 _ _ _ _ 0x10314a8079e1888b91207461a3a41190405888a4280fa0147d8921c204ae2260e9e1e419212ac0a101474c8f3ad450e3cc088c10a0d18387080a3c8051858507092ec8c216468687 0 (by decide +kernel) 107
private theorem h38 : ¬Fits 107 0x79efffffffffffffffffffff790 m108 m16 0x800000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 107 0x79ffffffffffffffffffffff790 m108 m16 m58 := by
  apply split (p:=96) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 107 0x79ffffffffffffffffffffff790 m7 0x8610c2000000000000000000000 m58 := by
  exact walk_sound 99 _ _ _ _ 0xa1632291a73038fa12a6580f14310252a69a0f1454db01e3869324695b52a7890760bc6aa30a55244084d94527052e665122622a139810918896444b10 0 (by decide +kernel) 107
private theorem h41 : ¬Fits 107 0x79ffffffffffffffffffffff790 m7 m16 0x801000000000000000000000060 := by
  exact walk_sound 99 _ _ _ _ 0x18223270798607099f363070a6a6482224c4c9344c070d182591a2478d0e1a3cd1d1a8871a1a304a63858e9d1a4510d624460a10c0e0e3a7860f1e64e8e445c78d1498d18348080a3c80635243c4233250f8f40c5a91207ce0c42c890d3ac51a21028487 0 (by decide +kernel) 107
private theorem h42 : ¬Fits 107 m109 m7 m16 m58 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 107 0x7dfffffffffffffffffffffff90 m7 m16 m44 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 107 m59 0xfffff8000000000000000000000 m21 m60 := by
  exact walk_sound 98 _ _ _ _ 0xc2c4e4ce21108cd950e3109f408849d6a403a05e4c40d30c4e8f38609142874e903ac4a0f126979b3a60d1d2ec8e0e 0 (by decide +kernel) 107
private theorem h45 : ¬Fits 107 m59 0xffe000000000000000000000000 0x822080000000000000000000020 m60 := by
  exact walk_sound 98 _ _ _ _ 0x5b3629078d5464a9a5a5c78e587499d363069d22c890f10c0f164485714203d292288c69b5e4461e1a6460f30b068e16791943eb490c1c20dab2c74c2a2c307201cace2d1c405880e60c143c5cf0716758931c998134a79733484cd193e2c824225d11f1c30c21349ca0e163d522267cf1d0e3529b2080d9618a13122c80a912474ca33c40589 0 (by decide +kernel) 107
private theorem h46 : ¬Fits 107 m59 0xffe000000000000000000000000 m21 0x842100000000000000000000042 := by
  exact walk_sound 98 _ _ _ _ 0xb9619323cda1225d61a2680f8d18c1291466490b10c0e10367080b428469c5a405880ea0f182888d98201c59f6a7c3a058486881c3d9ae324462f364cd1b1640730444cf1c203119d5c5070d10b8d954a6c590467459e5e4c60e3a7c5a2643869d1e5c69c5a3470c101d825246928e1675a8e4e6c81d10618931c1cdb52881a901675a906834ca52a6c5ac341c789 0 (by decide +kernel) 107
private theorem h47 : ¬Fits 107 m61 0xffe000000000000000000000000 m21 m60 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 107 0x71ffffffffffffffffffffffb80 0xfe3f80000000000000000000000 m46 0x840000000000000000000000052 := by
  exact walk_sound 97 _ _ _ _ 0xb4e8f6850b9b68444905c40c21227da911c218192c78d0d12792093ac098d1080d91327142320303b0527c8093a7860e3c5d5161a81a90183d996245900d0e919922060a9242d46102c5cea06a7088b 0 (by decide +kernel) 107
private theorem h49 : ¬Fits 107 0x71ffffffffffffffffffffffb80 m7 0x8a2288000000000000000000022 0x840000000000000000000000052 := by
  exact walk_sound 97 _ _ _ _ 0x15883624c98102c99d1e6ce871230d9724755901e8581210356922e6c8122660f2244710b14434ea21a2c79b667ca2a3a5508734d490816b0c9448d4b0c26d4c351e2c48e 0 (by decide +kernel) 107
private theorem h50 : ¬Fits 107 0x71ffffffffffffffffffffffb80 m7 m46 0x842100000000000000000000052 := by
  exact walk_sound 97 _ _ _ _ 0x346474932323110d2ac10904238b9c262c3ae4044e1b24358a5207cf8d188ce30243058710c0d91424981f2478d901821292386d1942679793166990d1820709 0 (by decide +kernel) 107
private theorem h51 : ¬Fits 107 0x71fffffffffffffffffffffff80 m7 m46 0x840000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 107 m61 m7 m46 m60 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 107 0x71ffffffffffffffffffffffd80 0xfe7f00000000000000000000000 0x820000000000000000000000030 m110 := by
  exact walk_sound 97 _ _ _ _ 0x199d1c6cf8b1ed50143cd480b1a848973a4110f3c71a90161d72162d098d10b088d5e787b43a4c72e3a48c3428305b02a592a31e38e17267d9121c304303258ea21c217a02ebc98e169d1175e48697623591016303a62e64eb11c4d31a26858921e8cb1d0e759121834f22628080a 0 (by decide +kernel) 107
private theorem h54 : ¬Fits 107 0x71ffffffffffffffffffffffd80 m7 0x824100000000000000000000030 m110 := by
  exact walk_sound 97 _ _ _ _ 0xcd81b203079c3a446b03a4101b1828eae2c345b0325508c3668919505058d3c6c71d5a446213a3d88e16d0508606ca9d342c71e3844eb4202c633325511c1a2cd32223c51b402ceb51c490b03a5c898687c8232ad498b2230407 0 (by decide +kernel) 107
private theorem h55 : ¬Fits 107 0x71ffffffffffffffffffffffd80 m7 0x820000000000000000000000030 0x8c4620000000000000000000046 := by
  exact walk_sound 97 _ _ _ _ 0xbce1334c0e9230c119f1c70f131ebcd11667c8074a4c91c1e74e1e1e1c50b6468f942080db2203c71d403cf992620e9544507a0683c4071abd1123c7908a20705993e4cf8b3e6478a10c4c19484d2141e2ce96206578d242038c 0 (by decide +kernel) 107
private theorem h56 : ¬Fits 107 0x71fffffffffffffffffffffff80 m7 0x820000000000000000000000030 m110 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 107 m61 m7 m21 m110 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h58 : ¬Fits 107 m109 m7 m21 m60 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 107 0x7dfffffffffffffffffffffff90 m7 m35 m60 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h60 : ¬Fits 107 0x7dfffffffffffffffffffffffb0 m7 m35 m44 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 107 0x7ffffffffffffffffffffffffb0 m7 m35 m0 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 107 m82 m7 m0 m0 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h63 : ¬Fits 107 m62 0xffffffc00000000000000000000 m1 m17 := by
  exact walk_sound 100 _ _ _ _ 0xc144ac941d44806a14a8919c4c407925080db030bca9348b891d64551a028a4aa236a0c195c20d1732a4e2140913b24484f96 0 (by decide +kernel) 107
private theorem h64 : ¬Fits 107 m62 0xfffe00000000000000000000000 0x901200000000000000000000000 m17 := by
  exact walk_sound 100 _ _ _ _ 0x102eb860d10a54855a18424547ca223e8191c22711b52018f95402102928304a05240eb528a8e2d1e250ad2660ca9461430a6060998506c81836786331e80e9b5e6868e 0 (by decide +kernel) 107
private theorem h65 : ¬Fits 107 m62 0xfffe00000000000000000000000 m1 0x801000000000000000000000008 := by
  exact walk_sound 100 _ _ _ _ 0x2a2a246222e8899b4c8860d3e40c221e7d9151a28ab030352a31a4cab3303d1b36a4c80534c0e956088d262e38625385110e38b4a110c90c16488870f385528538b8c0d14c9118643c5205c406a344d08984658f2b361461c3844f1b463da20565c61e3e38ca84250488 0 (by decide +kernel) 107
private theorem h66 : ¬Fits 107 m63 0xfffe00000000000000000000000 m1 m17 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 107 m64 m111 m83 m38 := by
  exact walk_sound 99 _ _ _ _ 0x1817206cf0c22915175480d2a386059e2698e944a78890106c8af3c5cf285e44a0d6050b1d44206b53a3cfa02014e8e405c91d50cc905167ce0d3c7c80b44b488e2488f102ebcc8512949964a492995e587a9584c7ae665901f5a70f255e6460a 0 (by decide +kernel) 107
private theorem h68 : ¬Fits 107 0x6cffffffffffffffffffffffd20 0xff7f80000000000000000000000 m112 0x8000000000000000000000000c8 := by
  exact walk_sound 97 _ _ _ _ 0xaa46ad0a143228c9a228139d1434c9a2c518933c94ca96a28690 0 (by decide +kernel) 107
private theorem h69 : ¬Fits 107 0x6cffffffffffffffffffffffd20 m4 0x936db2400000000000000000000 0x8000000000000000000000000c8 := by
  exact walk_sound 97 _ _ _ _ 0xc4f91306c80b3c9071f62385886a64c1d5a4479f2ec0a101014e9924697941075810166d9114abc9b3102c28a3ca8691664d02768d0c9e3099a2226849a0323c90c 0 (by decide +kernel) 107
private theorem h70 : ¬Fits 107 0x6cffffffffffffffffffffffd20 m4 m112 0x8040000000000000000000000c8 := by
  exact walk_sound 97 _ _ _ _ 0xc0e903068898344850f6864b203830e2f282880b686099f2270e1038c090d166cf0d34c890c38bc7b11a2c5083ac0f0f607cbad202c7214228eb0184158d3a7c79e663c61f64691211e611a11680d161444405 0 (by decide +kernel) 107
private theorem h71 : ¬Fits 107 0x6cfffffffffffffffffffffff20 m4 m112 0x8000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 107 m64 m4 m112 m38 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 107 m65 m20 m47 m84 := by
  exact walk_sound 97 _ _ _ _ 0xad11238b0e0d444d98f1230f1b3240f195a4468838744205e204af4680a344040e9d3e3c40c22c5090367078842b59141c2d6972c60e901a78c903ec880b1268f8d3a5c80942d4734663c5884a64aa3384472c46653162034d9b2e88e12666060a 0 (by decide +kernel) 107
private theorem h74 : ¬Fits 107 m65 m4 0x95a90000000000000000000004a m84 := by
  exact walk_sound 97 _ _ _ _ 0xc99981229822245c61c3e28d302a3d48d3a7c81d2094c0c1474c1026bcbb2143069b36419b2183c717384d09f5e3058e4258f0c1684bb3183c69e4624daf2a453206688db33a30f9f4224590667c818305c8b44a48f32223848a5e80e8e4030f20442c7ad3a650b4243452d3861014524868b447871f5241a8a1e30488 0 (by decide +kernel) 107
private theorem h75 : ¬Fits 107 m65 m4 m47 0x86100000000000000000000008e := by
  exact walk_sound 97 _ _ _ _ 0x3266c4e14669062d422c9353e4d0964e5460f68787a11cbca9022298a2225918f347880b147ce943ccc91018b499a32bcb1042707b520304b23244e1f2a41a953461894243581b2678e9018817931a68e0f34bca8d36bcd2216245285225a162a718121e7519032b460f122d5182a80e0c1a78c0d3cb498f12518172cb4d2f322c508 0 (by decide +kernel) 107
private theorem h76 : ¬Fits 107 0x6cfffffffffffffffffffffff20 m4 m47 m84 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 107 m64 m4 m83 m84 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h78 : ¬Fits 107 m113 m4 m83 m38 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 107 m63 m4 m83 m17 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 107 m22 0xffffe0000000000000000000000 m85 m23 := by
  exact walk_sound 98 _ _ _ _ 0xd4d921c6d3111264f8d3698b90188869a267c4a6345c61a42c090f10d16a32288c9832ac915148901d18598941a60d094050f09189981f444071a345cea7344cc951c7980f247981a4684b0b 0 (by decide +kernel) 107
private theorem h81 : ¬Fits 107 m22 m111 0x948000000000000000000000094 m23 := by
  exact walk_sound 98 _ _ _ _ 0x68a0e3ab478a42ccd1c32c8f1118787183e3d1a024ac88e122d99e34754352428fa018492145a2c8091aace924470b0b1238da2167179212797911431a9c2a5cc9432d078a1684f2018697951c24b35325c9965e68688 0 (by decide +kernel) 107
private theorem h82 : ¬Fits 107 m22 m111 m85 0x850800000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x194ccd59b2428d92323d4982c95a92163539a3069a93142cfa16a4868c5068aa01a7cca62a3881a444cfa11e7841f624852f6a58609 0 (by decide +kernel) 107
private theorem h83 : ¬Fits 107 m64 m111 m85 m23 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 107 m65 m20 m114 0x810000000000000000000000048 := by
  exact walk_sound 97 _ _ _ _ 0x38d0e0d404cc9014890083ec040a6874e0d28848973e40b9c1a65a911c205b0305ca0f34515131a28b982c68d0d149171216206323a48f1c282c50e5c84e311c2ce31202869a5e80aa42074d3020345241a750171a287a35cd470b107589932d4baa6a60609 0 (by decide +kernel) 107
private theorem h85 : ¬Fits 107 0x68ffffffffffffffffffffffe00 m45 m115 0x810000000000000000000000068 := by
  exact walk_sound 95 _ _ _ _ 0xd0e0b3630f0c3a7c50e3468ba06a4050f6674ba240453951a290352484e29462c709 0 (by decide +kernel) 107
private theorem h86 : ¬Fits 107 0x68ffffffffffffffffffffffe00 m4 0x96d6d2000000000000000000096 0x810000000000000000000000068 := by
  exact walk_sound 95 _ _ _ _ 0x4e60aa01e74e92185cb9234c878a20bcb2f1638699383d0b2224899f607909a627ca19325450d5a6c69b3e307172c60d351e30809 0 (by decide +kernel) 107
private theorem h87 : ¬Fits 107 0x68ffffffffffffffffffffffe00 m4 m115 0x818100000000000000000000068 := by
  exact walk_sound 95 _ _ _ _ 0x18b04438e0d6258aa53e3461f38345b03844a221c68c123ed090d1681a8d14c4b952a7c8173640eb01c3069a3e2d033163103118c870d146151214b0e915258514525960a1838589 0 (by decide +kernel) 107
private theorem h88 : ¬Fits 107 0x68fffffffffffffffffffffff00 m4 m115 0x810000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 107 m65 m4 m115 0x810000000000000000000000048 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 107 m65 m4 m114 0x85080000000000000000000004a := by
  exact walk_sound 97 _ _ _ _ 0x3238707323a34a9f245910e42454131a2d7152c5489716c4a1732bc90b143d8123e3ce1d1888f8f1a7c8973851017605078c14219a02274e111ac8f90487470d3460717605878a1074f13444598e1a80b2f2a3ccaf26c040c142da2e205451d389c58d3e74e8a38c490d1e80e1f1c84e9c1e29a9b225d6142468fb14040609 0 (by decide +kernel) 107
private theorem h91 : ¬Fits 107 0x6cfffffffffffffffffffffff20 m4 m114 0x810000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h84
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 107 m64 m4 m114 m23 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 107 m64 m4 m85 0x830400000000000000000000008 := by
  exact walk_sound 99 _ _ _ _ 0x9d817407571c1c8c89a26c0e9720c8f0f206d99a222d79e287988b223941f2851111426d21422386b26068a8d68788196a4870c644cd143685813202d895288489a3e30da32c3c7203844d302a38f961ebda8d182c41a607079c3a30c303a4441a685c81e365109a3e3c29e645059f24b47a7384468a 0 (by decide +kernel) 107
private theorem h94 : ¬Fits 107 m113 m4 m85 m23 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 107 m63 m4 m1 m23 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h96 : ¬Fits 107 0x6ffffffffffffffffffffffffe0 m4 m1 m17 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 107 m22 0xf7ffbc000000000000000000000 m3 m38 := by
  exact walk_sound 98 _ _ _ _ 0x62c119044555121a39194307c51b60488884c7928a3ac48114465815626840948609a8465119b543c9901a98a1a1aaca15687ce1e4ab11a65accc0c 0 (by decide +kernel) 107
private theorem h98 : ¬Fits 107 m22 m86 m116 m38 := by
  exact walk_sound 98 _ _ _ _ 0xfb44840c0e367090f3c3cca328812b226345283660e2d2c4510e405c89254713aa4028689 0 (by decide +kernel) 107
private theorem h99 : ¬Fits 107 m22 m86 m3 m84 := by
  exact walk_sound 98 _ _ _ _ 0xcd7b1325c7b53e40e9d1a2c6201a651a11685a8d2028f942c7c83042453961a3182026c0a0e32c07331e305882ec999b383879b3c411985a3850b187471c3c4092226a8a0b109500e60d480a1a8471840450a22ec080b147500e44c088b107c998288c8a33284b101a850216078789 0 (by decide +kernel) 107
private theorem h100 : ¬Fits 107 m87 m86 m3 m38 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 107 m87 m66 m117 m38 := by
  exact walk_sound 99 _ _ _ _ 0x36705222c2830b4464d0a66347135a54534425d4113265a94243d61b226121120888322a4841a64689a7285d0a01a2d61b267d4932820b9e248d8141e857106a44c1736714302820609 0 (by decide +kernel) 107
private theorem h102 : ¬Fits 107 0x6effffffffffffffffffffffb40 0xf1fc78000000000000000000000 m3 0x84000000000000000000000008c := by
  exact walk_sound 98 _ _ _ _ 0x6274a203a2471e3c40f971620eb51e24633383cd0f34386221c84c0f38c0789161939c2870b951c69015386498b0c947954230e182618b142ec1a8f16210a042204a960546203824a272a3919f608498d 0 (by decide +kernel) 107
private theorem h103 : ¬Fits 107 0x6effffffffffffffffffffffb40 m66 0x992640000000000000000000000 0x84000000000000000000000008c := by
  exact walk_sound 98 _ _ _ _ 0x171c227cf0f20d4f90487060d10c0d933c6840c44c488d16b4818402ce903a3441a3855a1118a1a136274f102ad1112365ca98624440b1c7c9b33e7040d387c31b565058e5250c98545081a6a3d8352220609 0 (by decide +kernel) 107
private theorem h104 : ¬Fits 107 0x6effffffffffffffffffffffb40 m66 m3 0x84210000000000000000000008c := by
  exact walk_sound 98 _ _ _ _ 0x183568b4c953e7070968549a0183d61d2274d921ac4f9132c0a0c12d0f103c51511183c5ac3838c241c30ba01e75a91183569e1e6cc1118819131c259a124ccc172ed498e16c48183060a093ac870d1821a302c68a106060a1e384060b6058a21187583520384b34445223185981312350125450694644170f182c406 0 (by decide +kernel) 107
private theorem h105 : ¬Fits 107 m87 m66 m3 0x84000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 107 m113 m66 m3 m38 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 107 m63 m66 m3 m17 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 107 m62 0xf01e00000000000000000000000 m67 m17 := by
  exact walk_sound 100 _ _ _ _ 0x5c306ad1835a31625489e0c3448866317252eb4c9b1aa4f9546b8c98146948d3a6d491145531832ac92f1228405367079d584c80f20b02b46a1851c286c89750412ab343460e 0 (by decide +kernel) 107
private theorem h109 : ¬Fits 107 m62 m8 0x993326400000000000000000000 m17 := by
  exact walk_sound 100 _ _ _ _ 0xf2084a234c44e2752356932434d275251225269d2303864c16607d00918613a41a917ae409131b4e64b15 0 (by decide +kernel) 107
private theorem h110 : ¬Fits 107 m62 m8 m67 0x801000000000000000000000008 := by
  exact walk_sound 100 _ _ _ _ 0x1aad3048691346c80e6a508a23a40908688c81c3a509303250db326484095680aa036407b4329c92266449883a88821644091c62b0a963c2048a 0 (by decide +kernel) 107
private theorem h111 : ¬Fits 107 m63 m8 m67 m17 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h108
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 107 m22 m48 0x9fff20000000000000000000000 m23 := by
  exact walk_sound 98 _ _ _ _ 0xcce103c9050e366c71d2084b8e123531930810891888535203c42a2460db3344cf1e46859a022605191c48b2f64ccc1018ccd9440608081a6cc9346d490838744351e3470b 0 (by decide +kernel) 107
private theorem h113 : ¬Fits 107 m22 m48 m117 0x830400000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x1a22345051b607888b66709a0247458d586c71d324c7ae3a3ce30244050c4858a2242309194044f321c3058844849a2287cf904acc70f147908e3c5c88a34c09346a3460b6680a1c324051c3c353341e20f3320d069d14d45ad226108f40b8b1c60485103c8479b5650724643da8d1420609 0 (by decide +kernel) 107
private theorem h114 : ¬Fits 107 m87 m48 m117 m23 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 107 m22 m48 m116 0x850800000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x6684a151acce90109cc92268879e14a4d9340351b568407b516b8f144880cae20245a04024f34262c41b4438fb328351341cd5a0b1228e9d207da0f1671a126a2868c 0 (by decide +kernel) 107
private theorem h116 : ¬Fits 107 m22 m48 m3 0x871c20000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x3460ccc916a7c8144868b225658a303a49a982a29615268570e28247a82e410913e8899c624c40d667099b423841e38b891012d58142234d202638db2423cfb522404b142411194a4c70f3884795565071b2e31a8f142440b 0 (by decide +kernel) 107
private theorem h117 : ¬Fits 107 m87 m48 m3 0x850800000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 107 m113 m48 m3 m23 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 107 m63 m8 m3 m23 := by
  apply split (p:=100) (by decide)
  · intro bit; exact h118
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h120 : ¬Fits 107 0x6ffffffffffffffffffffffffe0 m8 m3 m17 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 107 m68 0xf7f780000000000000000000000 m1 m49 := by
  exact walk_sound 100 _ _ _ _ 0x322e3cd171a843904070e933c5d016241c61e1c5d20f40a4a923c493991e79224423838b6869007209ca173acc88e16d4d184034f181c2d19b16892131e246222e58e981644f1e166d8921e30ca22465793183ce1e547c6890ca54174ecc916504cb986644a243c7519f4480a8a 0 (by decide +kernel) 107
private theorem h122 : ¬Fits 107 m69 m86 m88 m70 := by
  exact walk_sound 98 _ _ _ _ 0x586c73138487896874a1b6a4861e36310ac223448b6458a9d664869a4434f3024304975e60a322ec0c8b14d0d8e4278f0b1ec0e944434f9722304b03450f9e1e30a352ac5a911a28e314044e1c2224e211c856921e28e1f1a6c6b51c28ba028990ac4454586 0 (by decide +kernel) 107
private theorem h123 : ¬Fits 107 m69 m28 0x91b120000000000000000000000 m70 := by
  exact walk_sound 98 _ _ _ _ 0x608481c4234cad2430721265d0114255816202da865260a9b664872230b898f167cdb21e40caf22c460d3e415971a184a6284ce90447cc2f24383133c783195c517861e2cfb41cb9aa620513192a60c16168c71a3e3108b3e608061235a1f2464c971cc0e1740c4a0c12acd932a70a0d2a910b5243830a 0 (by decide +kernel) 107
private theorem h124 : ¬Fits 107 m69 m28 m88 0x89100000000000000000000011a := by
  exact walk_sound 98 _ _ _ _ 0xbcf2134b8c153a8078d16c91923c5579624304b43e44d9c22392202aa4a0e30c4734643460b14c4e0d3c78a10687c8203c486a23448c2e264048c4840a1e227d8121c6d08d36bca0c3ab901e1624506 0 (by decide +kernel) 107
private theorem h125 : ¬Fits 107 0x6f7fffffffffffffffffffffec0 m28 m88 m70 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h122
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 107 m68 m28 m88 m49 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 107 m69 m86 0x900000000000000000000000120 m89 := by
  exact walk_sound 98 _ _ _ _ 0xb8d66c4e911eb8e922ea8a101c6d81f227cf901678fa0167d9921c283242260c9d1c28e986a4469960612222cb490b665c609 0 (by decide +kernel) 107
private theorem h128 : ¬Fits 107 m69 m28 0x912000000000000000000000122 m89 := by
  exact walk_sound 98 _ _ _ _ 0xbd8355e5c9201ac8d8b423488d66887a12294a101c298222078aab203c7333a4d00c36d088f16258a5225c5ad324cd3326287343644e34202d1185c4c70a18bcf91347880e2e6481b5c5078b3458917605889a604da0c162981432758921678b8b624068962cd9982a2d7112c55894203971b2680e121c60d103eb490e1628e1f16616951c7920b3abca103c796a01430486 0 (by decide +kernel) 107
private theorem h129 : ¬Fits 107 m69 m28 0x900000000000000000000000120 0x899910000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0x565cf9d40b91133080f1b0c2c78f30c4f0e4870a8d20c5710263979a1c5cd931635718248c71f2ab8b121629896268d1901c74e102cc480d1664e0b2ebc90e40c49091419497284859920c4d9434b490e14a4b124034db3264048c 0 (by decide +kernel) 107
private theorem h130 : ¬Fits 107 0x6f7fffffffffffffffffffffec0 m28 0x900000000000000000000000120 m89 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h127
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 107 m68 m28 m1 m89 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h130
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h132 : ¬Fits 107 0x6ffffffffffffffffffffffffc0 m28 m1 m49 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 107 0x6f7fffffffffffffffffffffe80 0xf3f3c0000000000000000000000 m12 m70 := by
  exact walk_sound 98 _ _ _ _ 0x191d22c0c1638d480918bcd123a6068c3c80a1968486090e7cd9c227cb2f283449a6649a8f18295a0209109a38345116860b9350588914265691126da8f141c61c367861f3c3851b3640faf24384b52a5da2312999121a58ea26a7888b 0 (by decide +kernel) 107
private theorem h134 : ¬Fits 107 0x6f7fffffffffffffffffffffe80 m90 m118 m70 := by
  exact walk_sound 98 _ _ _ _ 0x26507d1a46880689628c7932e7070a68911123278b9d644850c0e8ca162250e8f288cd242a44730385ce1c6644624367069a484d7891c2838b 0 (by decide +kernel) 107
private theorem h135 : ¬Fits 107 0x6f7fffffffffffffffffffffe80 m90 m12 0x8a200000000000000000000011c := by
  exact walk_sound 98 _ _ _ _ 0xbd0a234b0e1434807894038c1f223591d1c7ca29263078a6284812406d892183ce9a1c59a921880fb01c3450b643ce92525cb1f3e2468c6a54b9c604861f643c68b6074b21644862e34390221a74b8d40b08091664e0e36c49322c3c507 0 (by decide +kernel) 107
private theorem h136 : ¬Fits 107 0x6f7fffffffffffffffffffffec0 m90 m12 m70 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h133
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 107 m68 m90 m12 m49 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 107 m68 m8 0x949480000000000000000000000 m49 := by
  exact walk_sound 100 _ _ _ _ 0x2d3440e1f163cc9b346cb9d16287143c4cdaa2a411942c75a90142c6122a98d16385ce194264d292658aab2250c303a416a3286cf110e2cc212670b950c90f99465490714a4a932ec08923468a1a6a4c7063874e133e81810181c48d 0 (by decide +kernel) 107
private theorem h139 : ¬Fits 107 m68 m8 m12 m89 := by
  exact walk_sound 100 _ _ _ _ 0x64d5a15346c9b33c41020123ca333a45a19204cb171631193287c599545880964bce10168ca123e446b13e40dad284460a662cd8e4a54a2012355982688e89203181f22799921c7ce0e3ecc90d1228333663d69e2635193324d316243951c2884e092078f0e40552161c245063e34ca12c25022644079c3a4119c64404a368489a22cd46091418587 0 (by decide +kernel) 107
private theorem h140 : ¬Fits 107 0x6ffffffffffffffffffffffffc0 m8 m12 m49 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h137
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 107 0x6fbfffffffffffffffffffffd80 0xf3f9e0000000000000000000000 0x900000000000000000000000240 m91 := by
  exact walk_sound 98 _ _ _ _ 0x9cc1130688123e8c518525470d5864a1d5c547196644635203443042497962651793203471a3e34e9c1c2cc9b20698101e304352e58e341a38f1b10556921c2d7902a7871c3044baf242c69f32391b51eb4c0c14c4d94426c6884064794202d8182848b14187110d38bc80c146c89a2480c8a66306884254c1a6a70707 0 (by decide +kernel) 107
private theorem h142 : ¬Fits 107 0x6fbfffffffffffffffffffffd80 0xf3c000000000000000000000000 0x900000000000000000000000240 0x8c4620000000000000000000008 := by
  exact walk_sound 98 _ _ _ _ 0xc4d97225d099607c7b13a38f9c1c1c62e2c5118c62689995a44707108d9904844b933494a9110286b35a4ca0d668c69c3c3440c5c5ca203a4c7973e3ccb4263040a647c99e38452191e2863544450962034f2118817111e284075a708a3645481b304102a243878b 0 (by decide +kernel) 107
private theorem h143 : ¬Fits 107 0x6fbffffffffffffffffffffff80 0xf3c000000000000000000000000 0x900000000000000000000000240 m91 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 107 0x6ffffffffffffffffffffffff80 0xf3c000000000000000000000000 m1 m91 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h145 : ¬Fits 107 0x6ffffffffffffffffffffffff80 m8 m92 m91 := by
  exact walk_sound 100 _ _ _ _ 0x2e3e8d127205509c24bce0d487450e26d0f11685c81a2e5468b36848a02288b8e16284b34240d9a203d11e447c61f227cb8e1234d1d28848212e3c61d343cd341e3848a10ccc0f3c8060e567ca9d604878a64709931c70cb51c2849e322853420305ae3a50e1c2230f1c18799911e2ce9e24c8e336a5cf0f466888c2a24407 0 (by decide +kernel) 107
private theorem h146 : ¬Fits 107 0x6fffffffffffffffffffffffe80 m90 m1 0x8e7100000000000000000000008 := by
  exact walk_sound 99 _ _ _ _ 0x508cea044c908e12c9090306890e1690d15346888d327469d4c4c70f148599b463492b3c5cb2c28385ad425cf986a3869d60498351e2c607 0 (by decide +kernel) 107
private theorem h147 : ¬Fits 107 0x6fffffffffffffffffffffffe80 m8 m88 0x8e7100000000000000000000008 := by
  exact walk_sound 99 _ _ _ _ 0x3342c4c9138c4f12447c68c168ce944444c1d227cb11182c5334448f1b1a3cd212071a141e2851a3c34eae2838daf2a6d98e1a30389 0 (by decide +kernel) 107
private theorem h148 : ¬Fits 107 0x6fffffffffffffffffffffffe80 m8 m1 0x8eff71000000000000000000008 := by
  exact walk_sound 99 _ _ _ _ 0x306a6ce1a34a8b9b2a619a4285c69a3a3509a20287164234f9f0e28e112c5478b606871b32487983e4cda0261c5323248eb1263d5933275414201c48c 0 (by decide +kernel) 107
private theorem h149 : ¬Fits 107 0x6ffffffffffffffffffffffff80 m8 m1 0x8e7100000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 107 0x6ffffffffffffffffffffffffc0 m8 m1 m91 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact h149
private theorem h151 : ¬Fits 107 0x6ffffffffffffffffffffffffe0 m8 m1 m49 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h132
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h150
private theorem h152 : ¬Fits 107 0x6fffffffffffffffffffffffff0 m8 m1 m17 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h120
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 107 m82 m8 m1 m0 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 107 0x7fffffffffffffffffffffffff8 m8 m0 m0 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h153
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h155 : ¬Fits 107 0x7fffffffffffffffffffffffbc0 0xdffffb000000000000000000000 m5 m0 := by
  exact walk_sound 101 _ _ _ _ 0x6d49c189cd9e403919142908194480cb2361cb956080b9a38387301884f0924611a11a8c7b260606a11a694874eb0c0b2a850354670f8d3a54f35662cb1c3458c9b5074e1e46a55a44290f94 0 (by decide +kernel) 107
private theorem h156 : ¬Fits 107 0x7fd7fffffffffffffffffffebc0 0xdfedfec00000000000000000000 m93 0x800000000000000000000001400 := by
  exact walk_sound 98 _ _ _ _ 0xacc973864809406c71f643c4883c7041964484973ac508d16c4e96423d2941c2cfa21a34db316484b23e7c4206640698422d1142e2c6a7368d1120ca4d1434b0a922a6889b5844989388c31c524090f448d91112acfa13e54d0e56a8fa34884987 0 (by decide +kernel) 107
private theorem h157 : ¬Fits 107 0x7fd7fffffffffffffffffffebc0 m39 0xa02a02800000000000000000000 0x800000000000000000000001400 := by
  exact walk_sound 98 _ _ _ _ 0xc10072aac90d3a7869e30197b50e34488382c4a41669a8d12210972ab101d54d498d52d459a384111b42bd69f4c68ca45e58c0e 0 (by decide +kernel) 107
private theorem h158 : ¬Fits 107 0x7fd7ffffffffffffffffffffbc0 m39 m93 0x800000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h159 : ¬Fits 107 0x7ff7ffffffffffffffffffffbc0 m39 m93 m56 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h158
private theorem h160 : ¬Fits 107 0x7fffffffffffffffffffffffbc0 m39 m93 m0 := by
  apply split (p:=95) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 107 0x7fdfffffffffffffffffffffac0 0xdfffec000000000000000000000 0xa00000000000000000000000500 0x802000000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0xa0f153c4da9d328cf11241c7954c450262a4c4ab3a48d9d1c1cb9f3ab47101e7da8e52d07a242d4a18467571b0e351ad3c5d69e286ce9c3248e0c4e48d1842c860e329162356d4b0b 0 (by decide +kernel) 107
private theorem h162 : ¬Fits 107 0x7fdfffffffffffffffffffffac0 m39 0xa00000000000000000000000500 0x80a020000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x212ed19b55e846a33e78dad344092b526c9093a1ce311e34f9130bc4ab3458da25c5870c1ea43b3628cd9c1c6ce1a3e50b0e2464f173860aa52ec18b00e48806 0 (by decide +kernel) 107
private theorem h163 : ¬Fits 107 0x7fdfffffffffffffffffffffbc0 m39 0xa00000000000000000000000500 0x802000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h161
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 107 0x7fffffffffffffffffffffffbc0 m39 m5 0x802000000000000000000000000 := by
  apply split (p:=97) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h163
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h165 : ¬Fits 107 m71 m39 m5 m0 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h155
  · intro e0 bit; exact h160
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 107 m29 0xddffbb000000000000000000000 m10 m50 := by
  exact walk_sound 98 _ _ _ _ 0x6674a1e1e7c6093a89a911c98e21227191612511a144b0d8b0c657a32c84fb1245139556589b2307d82120c8d0d 0 (by decide +kernel) 107
private theorem h167 : ¬Fits 107 m29 m119 0xa5a500000000000000000000000 m50 := by
  exact walk_sound 98 _ _ _ _ 0x6989d1c7500e1e78d9e1a6d594223171a248d6991a69794606972b423478a 0 (by decide +kernel) 107
private theorem h168 : ¬Fits 107 m29 m119 m10 0x8080000000000000000000000a0 := by
  exact walk_sound 98 _ _ _ _ 0x323a3da97248cd9014356992459a94164d125624068a18c10923ed080f3e558921a70e2446386096080a9d363849f3630db0262c83240495172c79a161624a913871a1612816941430c9b265da946a68686 0 (by decide +kernel) 107
private theorem h169 : ¬Fits 107 m120 m119 m10 m50 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 107 m29 0xdddd80000000000000000000000 m72 m50 := by
  exact walk_sound 98 _ _ _ _ 0x8989f20ac89240306a01c60f10405d912182d095247c81a52d088e345cd1052815aa4438609 0 (by decide +kernel) 107
private theorem h171 : ¬Fits 107 m29 m11 0xa5ef4a000000000000000000000 m50 := by
  exact walk_sound 98 _ _ _ _ 0xc4f13327c725683050d346871c5c486203031a0e142ce20186971626897203880a16443522224d4b0b183832d3e90d0c1c84b0c60347983eb90a04e44b945e5ca90568481e48288983244c2a2c34709 0 (by decide +kernel) 107
private theorem h172 : ¬Fits 107 m29 m11 m72 0x8080000000000000000000000a0 := by
  exact walk_sound 98 _ _ _ _ 0xad92c38445b53a44d9c20306ae2c50e1e182d1b1244052f3458ea31834f0c684479b443cdb01e40f3318c868b1425725205869c3e3101722287202458e913e451971e34593345d01d38347a22aa890d42693a21838486 0 (by decide +kernel) 107
private theorem h173 : ¬Fits 107 m120 m11 m72 m50 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h170
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 107 0x7afffffffffffffffffffffffc0 m11 m10 m50 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h175 : ¬Fits 107 0x7efffffffffffffffffffffffc0 m11 m10 0x800000000000000000000000080 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 107 m71 m11 m10 m0 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h175
private theorem h177 : ¬Fits 107 m73 0xdddd80000000000000000000000 m74 m30 := by
  exact walk_sound 100 _ _ _ _ 0x8589f3834821225c61e26287153c51190405c6120e8ca943c28d1e2231095266133420384a738416212218d9e127ca1f0c1c628225501e2038d2030909950c28ca1208ce8f0e85a131859a142cbc98a308092a685430d54a091b2ebcc944cacaa25844c2054751a14c7cb0b 0 (by decide +kernel) 107
private theorem h178 : ¬Fits 107 m94 m119 m51 0x840000000000000000000000108 := by
  exact walk_sound 98 _ _ _ _ 0x64d1415288030e545c91f6644789225d19642c4a0f18bcc93607d09e1a25198624859d5a4448f30c0f164a919111e4d59b36749b2666060a 0 (by decide +kernel) 107
private theorem h179 : ¬Fits 107 m94 m11 0xa1e140000000000000000000028 0x840000000000000000000000108 := by
  exact walk_sound 98 _ _ _ _ 0x1ec4c1b2c44c21267cd31202c48e3a657112c8cc112cb89ae162470c5e64a21665879c42388b320350866448bb2407951a266cf9012390af444d2212498b0d1c3131b2478d8b1ab4b953e5480e1280e9d1c88f341e4460a 0 (by decide +kernel) 107
private theorem h180 : ¬Fits 107 m94 m11 m51 0x85080000000000000000000010a := by
  exact walk_sound 98 _ _ _ _ 0xc8d1a22d0c8e402ca2f2e4ca1d1e2c8a12ca890d1cb4c124e8882d3e54d34263860a68808223e80f101eb8915387068b3cc488f14c4d0b1cb8d183a7c68b147da131819a1a1a80d941ed5316304ca0f1471090365068e3c7071f5a3c5063c718a2426459e4448eb4242d0991a856131c1862d1c5d9a01678a212c2c7af44558146060609 0 (by decide +kernel) 107
private theorem h181 : ¬Fits 107 0x7b7fffffffffffffffffffffec0 m11 m51 0x840000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 107 m73 m11 m51 m30 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 107 m73 m11 m74 0x848400000000000000000000000 := by
  exact walk_sound 100 _ _ _ _ 0x1aac4440e9f2ecd1923a803943a743891a9cb1730bcb8f22b9797223570f2c8cf1118cce0e2e688a0544449014cd10f46788b22a405173a3cb31244c6073e4d8a32294917407c80a3c7869f524c88c1685a27245469b4030c9c241c72366787a042d081112b4f113060913428901058586343234586 0 (by decide +kernel) 107
private theorem h184 : ¬Fits 107 m95 m11 m74 m30 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact h182
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 107 m71 m11 m5 m30 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h186 : ¬Fits 107 m75 m11 m5 m0 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h165
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 107 0x75ffffffffffffffffffffff720 0xdbfffed80000000000000000000 m2 m96 := by
  exact walk_sound 98 _ _ _ _ 0x2568cd28a1c5909a4628e0e184d4963260d0c2e9d90e20853b52ab8e213cb4c161254d29386d6254c91012 0 (by decide +kernel) 107
private theorem h188 : ¬Fits 107 0x75ffffffffffffffffffffff720 m121 0xaa1540000000000000000000000 m96 := by
  exact walk_sound 98 _ _ _ _ 0x26206205c80f0e3680b8d3cb4e2e6820ea36438691 0 (by decide +kernel) 107
private theorem h189 : ¬Fits 107 0x75ffffffffffffffffffffff720 m121 m2 0x801000000000000000000000050 := by
  exact walk_sound 98 _ _ _ _ 0x333c3d08d3e288273250e1f1834c9f1a51a1518284211e6191f1078d0d188892b26208212cd450c1c25a24266d10c14550332440d1e3878791387c82142c870a1078ea8444c485 0 (by decide +kernel) 107
private theorem h190 : ¬Fits 107 0x75fffffffffffffffffffffff20 m121 m2 m96 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 107 0x75fffffffffffffffffffffff20 m76 m77 m96 := by
  exact walk_sound 99 _ _ _ _ 0x2c8499e3c347a13c2d02d223c632424938e304131622319162880c911e7d28e2a8cb0f181442c3a4d616246590d643c61238b50a034c9019209ce943874691368481c505878b14997a21e80a1f343c9a05c4100f446061f30b510b105d0943a5c99034b0c143a8d6a11628689 0 (by decide +kernel) 107
private theorem h192 : ¬Fits 107 0x74fffffffffffffffffffffff00 m122 m78 0x810000000000000000000000050 := by
  exact walk_sound 97 _ _ _ _ 0x1a1f24584a01c650091ac8a113e24f1820307a42860f201c34c1e1c69514182911652487135249a8f1a245926074f0f60d108f14d1298425da0f162461c4234f95464c68b3ad469b369110a183929a286d08a1e58f8e6a4c627265cd9d1828f9d1495a0f163509f6880808 0 (by decide +kernel) 107
private theorem h193 : ¬Fits 107 0x74fffffffffffffffffffffff00 m76 m78 0x850800000000000000000000052 := by
  exact walk_sound 97 _ _ _ _ 0x66c161922846183c3ca326a6490d3eb0e921e80914208079d3c7490b14cc69b462c633383cfb5202c73144490b32238e1d22616131c2c53144459902e59a8e22298982a8510a40d090e162579d1a6900d1678635223cc9f1c716131e8d79062cc60b12b4f1414c0e904074e8d123d7982068e0e127da101a2d10e2e8459e68487a568b4e353630508 0 (by decide +kernel) 107
private theorem h194 : ¬Fits 107 0x74fffffffffffffffffffffff20 m76 m78 0x810000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h192
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h193
private theorem h195 : ¬Fits 107 0x75fffffffffffffffffffffff20 m76 m2 0x810000000000000000000000050 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h196 : ¬Fits 107 0x75fffffffffffffffffffffffa0 m76 m2 m96 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h190
  · intro e0 bit; exact h191
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 107 0x77fffffffffffffffffffffffa0 m76 m2 m97 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h196
private theorem h198 : ¬Fits 107 0x77ffffffffffffffffffffffea0 0xd8d800000000000000000000000 m79 m97 := by
  exact walk_sound 100 _ _ _ _ 0xb97b33654b17347d90f1a2c28756bca3046612132e899961e2cfa3526d3122ea0b122884b9c3ea8b216080c141424ea11a899121688b8f32bc80e14bd199166d90b1a14c9a1ad072238c9085141d2952e78d131e59a153aa8a8d167d0a03a79a142c79130268ceb12e2848c 0 (by decide +kernel) 107
private theorem h199 : ¬Fits 107 0x77ffffffffffffffffffffffea0 m9 0xaaaaa8000000000000000000000 m97 := by
  exact walk_sound 100 _ _ _ _ 0x14232674c141674d8b46ccc0d126191932bce0f32787225e3c68c3658db3347c69156249af22cd3895ecd28e32615195088f33382d61a1c985875a5c99f3a6cd1d50304b50a25aa52a884b32444a10 0 (by decide +kernel) 107
private theorem h200 : ¬Fits 107 0x77ffffffffffffffffffffffea0 m9 m79 0x808000000000000000000000010 := by
  exact walk_sound 100 _ _ _ _ 0x191f3c8d017287470b4a6c8a21a70e92163191f2490fa116291202acc88a36b888b1c2591f1c7510b20b0b121a845a326a0b0b1229313346cc10163509744585894684d222a2c9a52ccc68914303b23c40ea016398a022919901c25092347849c3a2c51c3444db31e2c70c5248ba3266d994187d92340c8f94328c9094078e8e3ec09891640385 0 (by decide +kernel) 107
private theorem h201 : ¬Fits 107 0x77fffffffffffffffffffffffa0 m9 m79 m97 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h198
  · intro e0 bit; exact h199
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 107 m27 0xd9b00000000000000000000006c m123 m37 := by
  exact walk_sound 98 _ _ _ _ 0xace933c7868c308861b5c3c8893a7c817604c62364444236670f1d186900d46687091ed118f3278a083c8041f644470c14b4d143c9050c367461f5a4850d687069a60588183644bb52c291b21e3041e3a38f8e406460a2e814b4222130f328041f604061c6a452b2343448b 0 (by decide +kernel) 107
private theorem h203 : ¬Fits 107 m27 m52 0xaf5ea0000000000000000000000 m37 := by
  exact walk_sound 98 _ _ _ _ 0x323444e1d143cea11474b90163561e2a70e90144d13368447086264a22147598b2acc9091e8cf335e60b9c666c59f382c8ab2e4cf9e243c40d606469c402c82f3e4d19824344a32050f9144512951c24f1a226d410242050c 0 (by decide +kernel) 107
private theorem h204 : ¬Fits 107 m27 m52 m123 0x830400000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x1ab3305971a2070d0c1655aa1247c9a928306b0364ce1e18405323a48fa13e2c7221e6918b36cca8e1421aa5227918f1cacc944620fb3684058a328c79d3440526623d833682868c58a9a323c3c6af3c2989a2284f8c206cd8d2eb89911478f8a3ec478c40897971a20589 0 (by decide +kernel) 107
private theorem h205 : ¬Fits 107 m107 m52 m123 m37 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h202
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 107 m27 0xd9b00000000000000000000006c m2 0x861000000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x313280db03640b1b2428f902c7478d6a7879e68486b53e4d2a028d090c1a2199f2880c2d203069b3644e1e1a28f32243040b5074920402869b3634eb3283c71b3c38f941e34e2124759903abc90814710b34444589 0 (by decide +kernel) 107
private theorem h207 : ¬Fits 107 m27 m52 m77 0x861000000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x6488b93167459746386b13a50e9c223c632364911c1240e9d126d990243051c627c81f3a446332a50f8c3cc8a0d12ccc11327c70942bc90d40c8b213a2c508 0 (by decide +kernel) 107
private theorem h208 : ¬Fits 107 m27 m52 m2 0x871c20000000000000000000010 := by
  exact walk_sound 98 _ _ _ _ 0x323274a9b3668918645889f38207b32e59222148469a22205b23c40e9c28394972a758112420632227471d463079f628881d64507085e909216244821422cf32223c40a5ec4c8f1494b12423c6b2483d0b522405b2424d0124c4c70f685479e18919922028409 0 (by decide +kernel) 107
private theorem h209 : ¬Fits 107 m107 m52 m2 0x861000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h206
  · intro e0 bit; exact h207
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 107 0x75fffffffffffffffffffffffa0 m52 m2 m37 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h205
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 107 0x77fffffffffffffffffffffffa0 m9 m2 m37 := by
  apply split (p:=101) (by decide)
  · intro bit; exact h210
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h212 : ¬Fits 107 0x77fffffffffffffffffffffffe0 m9 m2 m97 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h197
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h211
private theorem h213 : ¬Fits 107 m75 m9 m2 m0 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 107 0x77ffffffffffffffffffffffb80 0xdffffec00000000000000000000 m31 m13 := by
  exact walk_sound 99 _ _ _ _ 0x5244c2b3a40c162aa151624658b130bd38c4058c9e441d89220852a23c88a98388d014 0 (by decide +kernel) 107
private theorem h215 : ¬Fits 107 0x77ffffffffffffffffffffffb80 m122 0xa02800000000000000000000014 m13 := by
  exact walk_sound 99 _ _ _ _ 0x9121e84e0d5ac4fa6308da214c59997388090842d19a934611af20b0a121c6cf0716c57ad38695a934bca0e3278e3430bcf9a5a7091f4e453346a5840c 0 (by decide +kernel) 107
private theorem h216 : ¬Fits 107 0x77ffffffffffffffffffffffb80 m122 m31 0x882200000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x1526a56950e2d0a23454eb56254e235a7080e3a696a940605a734b0a10183c8af5684e1212a48163050fa34094a332c40da03650d274438608 0 (by decide +kernel) 107
private theorem h217 : ¬Fits 107 0x77fffffffffffffffffffffff80 m122 m31 m13 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h214
  · intro e0 bit; exact h215
  · intro e0 e1 bit; exact h216
private theorem h218 : ¬Fits 107 0x757fffffffffffffffffffffe80 0xdedec0000000000000000000000 m124 0x880000000000000000000000154 := by
  exact walk_sound 97 _ _ _ _ 0x2f4444e221e34f9c247da141438f932c809242e90b101874f8c2ac4a0e4e798231a2c3b43640e22144528d2c8051b585070c4044c175848aa13258f2b1e4468742d17a73850e9c3a58a0a428ce252c705272ca49101885a333ec0d133480a19408559a1885792445880a326cb283c5cc205070709 0 (by decide +kernel) 107
private theorem h219 : ¬Fits 107 0x757fffffffffffffffffffffe80 m32 0xa2a280000000000000000000014 0x880000000000000000000000154 := by
  exact walk_sound 97 _ _ _ _ 0x191e3c3c82e304971e282d89e246cc140e8492e2c406203e3cdae281d02d1ea99871a2c49a383529d1c2cc1628456961c7970f162499c3858db40e2caad667cc9a1e990184ad19ab3e989195048d14188d3091ab589b3a7871d48bcd12328928c38490ae6a60faf183880a 0 (by decide +kernel) 107
private theorem h220 : ¬Fits 107 0x757ffffffffffffffffffffff80 m32 m124 0x880000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h218
  · intro e0 bit; exact h219
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h221 : ¬Fits 107 0x777ffffffffffffffffffffff80 m32 m124 0x880000000000000000000000110 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 107 0x77fffffffffffffffffffffff80 m32 m124 m13 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h221
private theorem h223 : ¬Fits 107 0x75ffffffffffffffffffffffd80 0xdeef60000000000000000000000 0xa00000000000000000000000054 m36 := by
  exact walk_sound 98 _ _ _ _ 0x1f3c3d5b136889152e78a923830da228712a232c490c2054e9f34cd0ad3c60c9a4874b34284860d2a90f181a7c79c3a60b236268508 0 (by decide +kernel) 107
private theorem h224 : ¬Fits 107 0x75ffffffffffffffffffffffd80 m32 0xa05000000000000000000000054 m36 := by
  exact walk_sound 98 _ _ _ _ 0xb51223639992424438c66886a036a088d1eb0f963ed078d16b4d94228869e34b4a101e60f8e36c880d406069e5e4470b0e6d00d44bc91016288b34c54c0b4a84b342a2c79a343c92926c45911a68f0b3e8058d446869c5c4c58c4659794168d72234b8b15347870b1e283b340888983a3ce32282c6ad2a4cf341a3d035243051b3644b3220391a23ebca123e7d91e142c388 0 (by decide +kernel) 107
private theorem h225 : ¬Fits 107 0x75ffffffffffffffffffffffd80 m32 0xa00000000000000000000000054 0x8a6510000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x1d66d59b45a789a0147440d3e6cd9024ad9b23c4452d2a4ceac2c4062e3e510175a5070f10898a2247479f304870b6a7879944406a83260da832405ad4058e1c2428ea0145d413222c407 0 (by decide +kernel) 107
private theorem h226 : ¬Fits 107 m107 m32 0xa00000000000000000000000054 m36 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h223
  · intro e0 bit; exact h224
  · intro e0 e1 bit; exact h225
private theorem h227 : ¬Fits 107 0x77fffffffffffffffffffffff80 m32 m31 m36 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h228 : ¬Fits 107 0x77fffffffffffffffffffffffc0 m32 m31 m13 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h217
  · intro e0 bit; exact h222
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 107 m98 m121 m40 0x880000000000000000000000088 := by
  exact walk_sound 98 _ _ _ _ 0x62d4d921cd4c8f3c7c70a16c8998428071f664c58c5264a163c486224ed498a3878815645051a3ec908d1621a1a227d28c1cb4e173ab8a0d16bd0954074e0d168cc9116d080c1490b9a3a706084cd480f4044aa11e699931c8901d6684909 0 (by decide +kernel) 107
private theorem h230 : ¬Fits 107 m98 m125 0xa79400000000000000000000014 0x880000000000000000000000088 := by
  exact walk_sound 98 _ _ _ _ 0x172a49a2230c5012447d0091c29aa02274c91186cf103ca0a8f142d2222498d0e26c07913a38f93683c48c5875915564d78c1a24ea52278b931c890914a584974e598891a28588 0 (by decide +kernel) 107
private theorem h231 : ¬Fits 107 m98 m125 m40 0x8a200000000000000000000008a := by
  exact walk_sound 98 _ _ _ _ 0x5ecdaaf3248c94242d8981e806115e688a360349b02c49819283981d2c6d88f1a2c4b0305518f3e352962030e9d1e6ce901835035202c48a60808b03448bb424306b54838f9f18350b51e2c4993e34eb31841a932e658901c6920b42c480e127d2b13c3c508 0 (by decide +kernel) 107
private theorem h232 : ¬Fits 107 0x76fffffffffffffffffffffff40 m125 m40 0x880000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h229
  · intro e0 bit; exact h230
  · intro e0 e1 bit; exact h231
private theorem h233 : ¬Fits 107 0x77fffffffffffffffffffffff40 m125 m40 m13 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 107 0x77ffffffffffffffffffffffe40 0xd8d800000000000000000000000 0xa54a00000000000000000000014 m13 := by
  exact walk_sound 99 _ _ _ _ 0x1d5a419a12aa4d104a8c78b4a58ba240286ae4661097222c6213654da12038f9f0c596141434ca12098b913ec85b51438609 0 (by decide +kernel) 107
private theorem h235 : ¬Fits 107 0x77ffffffffffffffffffffffe40 m9 0xa5ef4a000000000000000000014 m13 := by
  exact walk_sound 99 _ _ _ _ 0x333a4cf1f1839191324d914167071e2e405063c7c7232284b0b0c75914349da0a18357282c5d8912691022425499842d079028c1a2d443c52e3644f9e0c2c62f2254b282e48ca128715122018689 0 (by decide +kernel) 107
private theorem h236 : ¬Fits 107 0x77ffffffffffffffffffffffe40 m9 0xa54a00000000000000000000014 0x888800000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x668cc92147108f1c64d933e5511420286ae424ce9d3e405b32654f8e48c890b14199211e8908d226d00d4aa890e1474e8a3494b8d40c88a13a30589 0 (by decide +kernel) 107
private theorem h237 : ¬Fits 107 0x77fffffffffffffffffffffff40 m9 0xa54a00000000000000000000014 m13 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h234
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 107 m98 0xd800000000000000000000000d8 0xa79400000000000000000000014 0x891000000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x6484716564898d4048b201a80a9018888173e31119644060d16c1191386c90e4274f1036c890e122999c2870e921ec89923e30f32203449f388c61f664472364cce8e322c508 0 (by decide +kernel) 107
private theorem h239 : ¬Fits 107 m98 0xd800000000000000000000000d8 m40 0x8b3440000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x34448903166888b242654131a3181d2874e88187d00c3ac0989164191f2270e8c2054e143a6490c16c0e923e64a10427c9262a38eb2203040962c0b1118c599d222cd2226889a02e4048e4264a1f2049097624870c3e707176a3d80c222440a 0 (by decide +kernel) 107
private theorem h240 : ¬Fits 107 0x76fffffffffffffffffffffff40 0xd800000000000000000000000d8 m40 0x891000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 107 0x77fffffffffffffffffffffff40 m9 m40 0x891000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h242 : ¬Fits 107 0x77fffffffffffffffffffffffc0 m9 m40 m13 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h233
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 107 0x77ffffffffffffffffffffffdc0 0xd86c00000000000000000000000 m31 m41 := by
  exact walk_sound 100 _ _ _ _ 0xd551a242d212287888d4460a9c3c3479c4240c2b2834588547ca22303c8993844d33203860a6a7899d146890f4e48c93505481f40191b41e285af403cf9f1e38e9f4238fb41e3459b3e44eb22430cb31ed480b3c59792188479c1acca06146909042c090d366c71b345031f3838daf24185a22ebcb0b20bcab1163052126c8d263c3c407 0 (by decide +kernel) 107
private theorem h244 : ¬Fits 107 0x77ffffffffffffffffffffffdc0 m9 0xa05000000000000000000000014 m41 := by
  exact walk_sound 100 _ _ _ _ 0x9cf9e46c8e110ec8d15426c790168cd15444519b485868f14c90103864712367c6212a4870d5c68a23304462134308a028cc60f1c1c4323e44e9e1440e1f186cc121c350932a787131c68eac202c62228cc90e42d480b141d7a02c84f141a1c61a2e34e32244059d2a688b246b1a333c3d19d0e30a34605490d5cd1010167101232cc90d1c28406 0 (by decide +kernel) 107
private theorem h245 : ¬Fits 107 0x77ffffffffffffffffffffffdc0 m9 m31 0x8c4620000000000000000000000 := by
  exact walk_sound 100 _ _ _ _ 0xc32699b52e68c356668db06478d8a1e60da2146cd9d143069032707a268485223834f9b38bc68a182cf2e3a40e9c223d39e3c3509d1a6c6b2164060e 0 (by decide +kernel) 107
private theorem h246 : ¬Fits 107 0x77fffffffffffffffffffffffc0 m9 m31 m41 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h243
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h245
private theorem h247 : ¬Fits 107 0x77fffffffffffffffffffffffe0 m9 m31 m13 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact h242
  · intro e0 e1 bit; exact h246
private theorem h248 : ¬Fits 107 m75 m9 m5 m13 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h247
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h249 : ¬Fits 107 m82 m9 m5 m0 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 107 0x7bfffffffffffffffffffffff10 0xc79e30000000000000000000000 m14 m99 := by
  exact walk_sound 100 _ _ _ _ 0xcce0c2e7881332848245a4c88e286509146c4a12347ca1c364da1912210af38806a0326c693366c91d08b09894cbcb0d1cad41536c8a943a5cc082ac8b8a3a899201824c18208cbb1204c81554695a1547070b 0 (by decide +kernel) 107
private theorem h251 : ¬Fits 107 0x7bfffffffffffffffffffffff10 m80 0xb56800000000000000000000000 m99 := by
  exact walk_sound 100 _ _ _ _ 0x78c8a68412341cd469e68610846464723442868b10a4d301e299a22c88916385c5a93c55014427c99f305450964808984038eb0283c404606899a323869c4c40e2a204c59a404cda72c3542d26846b3302848c 0 (by decide +kernel) 107
private theorem h252 : ¬Fits 107 m126 m127 0xb400000000000000000000000b4 0x810000000000000000000000020 := by
  exact walk_sound 98 _ _ _ _ 0x6ac8a111c84819423862a345501b1c444273e64e932438c9c26659101c345b4525098b684089d1a3d81e2288b262628808387881e2e407983e556131480e25463858c32c90103a7478a4684f0c44cc88a16c0d1040d0711383999422759921620c333e658166468689 0 (by decide +kernel) 107
private theorem h253 : ¬Fits 107 m126 m80 0xb400000000000000000000000b4 0x891000000000000000000000022 := by
  exact walk_sound 98 _ _ _ _ 0x32645ca0b4248aa11e317a02678ba8243868a66849211e94a101a74d9238d480d142591d2264f8e207cf8a38c888e1ea4893268061d6a4c69d2cc0c33382c488 0 (by decide +kernel) 107
private theorem h254 : ¬Fits 107 0x7afffffffffffffffffffffff10 m80 0xb400000000000000000000000b4 0x810000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h252
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 107 0x7bfffffffffffffffffffffff10 m80 m14 0x810000000000000000000000020 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h254
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h256 : ¬Fits 107 0x7bfffffffffffffffffffffff90 m80 m14 m99 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h250
  · intro e0 bit; exact h251
  · intro e0 e1 bit; exact h255
private theorem h257 : ¬Fits 107 0x79ffffffffffffffffffffffe90 0xc6c600000000000000000000000 m81 m58 := by
  exact walk_sound 99 _ _ _ _ 0x6541408d0d981e345246248b131a9cc943e4459b443cd98643ca0e667ca1e34c480c1e691924041a0c1a1da201e787a52a386332e4c8b12c4838a4648b2034447a33090b131a74e0a40b4a0c3464d0c14d578c1a1d02224a8a11287512d403c589 0 (by decide +kernel) 107
private theorem h258 : ¬Fits 107 0x79ffffffffffffffffffffffe90 m18 0xb6f6d0000000000000000000000 m58 := by
  exact walk_sound 99 _ _ _ _ 0x64749213650d8f1c58c944629023646098b0e7519042c870f46b991c16d530a2e1c61c3828e322e2cd2060c880c1e5551b5288e272458f1d2e4589f642ce0a42bd00e4a84c1b386cdae143898d 0 (by decide +kernel) 107
private theorem h259 : ¬Fits 107 0x797fffffffffffffffffffffe10 0xc6000000000000000000000018c 0xb7fda0000000000000000000000 0x808000000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0x181824b0e901678f0f22c491a3a7880b388c81e68406843e5881864446891868e9236c8b8f44d12a0648061e1c5889464c8b0c1ec8e12249cb8d20d0d1338c0a0d3a707351e3058a 0 (by decide +kernel) 107
private theorem h260 : ¬Fits 107 0x797fffffffffffffffffffffe10 0xc6000000000000000000000018c m81 0x818100000000000000000000060 := by
  exact walk_sound 97 _ _ _ _ 0xc0da23cc0b956244c0c16d0e8f403ce211a38227364cd9f182cea4207590e183561c1ec111318c4e91308880b388871f5ed068b18104b13a50f8c3e5c7124440c183e305a32c84b8c1c10ca4227d9101a6d692603c709547181320b0b2e183458a 0 (by decide +kernel) 107
private theorem h261 : ¬Fits 107 0x797fffffffffffffffffffffe90 0xc6000000000000000000000018c m81 0x808000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h259
  · intro e0 e1 bit; exact h260
private theorem h262 : ¬Fits 107 0x79ffffffffffffffffffffffe90 m18 m81 0x808000000000000000000000060 := by
  apply split (p:=99) (by decide)
  · intro bit; exact h261
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h263 : ¬Fits 107 m109 m18 m81 m58 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact h258
  · intro e0 e1 bit; exact h262
private theorem h264 : ¬Fits 107 0x7bfffffffffffffffffffffff90 m18 m81 m99 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h263
private theorem h265 : ¬Fits 107 0x79fffffffffffffffffffffff00 0xcffcc0000000000000000000000 m53 m21 := by
  exact walk_sound 98 _ _ _ _ 0x149c2064e8d226d0103a3d3941a245233a747a0228cb8f126cd9038d470f103123432948903a6c99a5c4478d627499c5e4879d4030daf1a4040a2054ba56a54b2628599a514798b518390246a7c90b 0 (by decide +kernel) 107
private theorem h266 : ¬Fits 107 0x79fffffffffffffffffffffff00 m33 0xb5680000000000000000000005a m21 := by
  exact walk_sound 98 _ _ _ _ 0xf9e2074a0e16797111a547935e88c273258f99283c633384cf201630f9b1e7da9016344af4251a8f2a49a171834f1c3e44f341e3441c364191a2270c901650a1832a890b1081a0f3a6c72e283048a 0 (by decide +kernel) 107
private theorem h267 : ¬Fits 107 0x79fffffffffffffffffffffff00 m33 m53 0x830400000000000000000000020 := by
  exact walk_sound 98 _ _ _ _ 0x3560c4e89328448b6a7c88f64b8a1522bd01132c8a0c129cb14422d09e3e2c60d587471e3e387b03250bad26445b2265d02e2c3cda12095711182c4b54244d9e1c74f10122d51430699901295912163052e3058e9c1630e2216656111838f8a3a8c71d644059d6241a0d18c501414259a01c60f931ed4b953c6c70c3e552961e245233a8071e60d470c3ec5a8f3c753231a28588 0 (by decide +kernel) 107
private theorem h268 : ¬Fits 107 m61 m33 m53 m21 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h265
  · intro e0 bit; exact h266
  · intro e0 e1 bit; exact h267
private theorem h269 : ¬Fits 107 m59 0xc63180000000000000000000000 m53 m46 := by
  exact walk_sound 98 _ _ _ _ 0x333634e9d22393912860b951c887a02e4048c4a50a9c463859f1e88b8e1874e1038cc70f122179f26888a2284071f3a40fb320344ae3640bb32a3cba0187d98e20750314450407 0 (by decide +kernel) 107
private theorem h270 : ¬Fits 107 m59 m18 0xb42d0000000000000000000005a m46 := by
  exact walk_sound 98 _ _ _ _ 0x31323cd9e2030d2124849272a3040e5468921684482240804265e4c70c0eb59a122c4c97386c68b0e7cf8c36bc88d10719926298e1d1a5d91e1645016303439062588a116719921e20709 0 (by decide +kernel) 107
private theorem h271 : ¬Fits 107 m59 m18 m53 0x8a2288000000000000000000022 := by
  exact walk_sound 98 _ _ _ _ 0x322c75a1a38b4d913a58e8b1e6951c207889f123c6b044491912a84e92107cf883ad48873658915544439b604c4091ad59a220789a924445994430e9c101d1b2243c48e 0 (by decide +kernel) 107
private theorem h272 : ¬Fits 107 m61 m18 m53 m46 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h269
  · intro e0 bit; exact h270
  · intro e0 e1 bit; exact h271
private theorem h273 : ¬Fits 107 m109 m18 m53 m21 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h268
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 107 0x7bfffffffffffffffffffffff90 m18 m14 m21 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h273
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h275 : ¬Fits 107 0x7bfffffffffffffffffffffffd0 m18 m14 m99 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h256
  · intro e0 bit; exact h264
  · intro e0 e1 bit; exact h274
private theorem h276 : ¬Fits 107 0x7ffffffffffffffffffffffffd0 m18 m14 m0 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h275
private theorem h277 : ¬Fits 107 0x7e7fffffffffffffffffffffe50 0xc1c180000000000000000000000 m24 0x800000000000000000000000180 := by
  exact walk_sound 99 _ _ _ _ 0x2e362d821223071a342d03024306af4844d1f18351241a8990c163821a3c3118e34305a16a2d8b4183452f3c48e231c2cf2024898141630fa218596951e8d80e64d058d149481632c8b1142c8a0b3a707232e806b22c2820666c0530167c7b03ab4ba1303ca9c384c6313064c223e7970c224100f324cd9242c94121e44b1a187869834c870f26b4d965c50da83244509 0 (by decide +kernel) 107
private theorem h278 : ¬Fits 107 0x7e7fffffffffffffffffffffe50 m42 0xb5b5a0000000000000000000000 0x800000000000000000000000180 := by
  exact walk_sound 99 _ _ _ _ 0xcd00e3ebd01208a4c94387ca0f1678f143a1980b24309163431034204d31f5c94ea22c64e8e427869e3e187911238c961e80f9316958994c9898d18a8aaa2ca8f9e42498153ac8a9c28bd79148b8f8e3870a8b26b4d32088c831262c90a 0 (by decide +kernel) 107
private theorem h279 : ¬Fits 107 0x7e7ffffffffffffffffffffff50 m42 m24 0x800000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h277
  · intro e0 bit; exact h278
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h280 : ¬Fits 107 0x7f7ffffffffffffffffffffff50 m42 m24 0x800000000000000000000000100 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h279
private theorem h281 : ¬Fits 107 0x7ffffffffffffffffffffffff50 m42 m24 m0 := by
  apply split (p:=99) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h280
private theorem h282 : ¬Fits 107 0x7ffffffffffffffffffffffbf50 0xc00300000000000000000000000 0xb5eb40000000000000000000000 m0 := by
  exact walk_sound 101 _ _ _ _ 0x10211461a1120693923e959ad344050852d1088186500c1618a212010f96545c50b24b4a194c616193089a941425a8a0c104ac5e80f9e3a70fad584480f 0 (by decide +kernel) 107
private theorem h283 : ¬Fits 107 0x7ffffffffffffffffffffffbf50 m6 0xb5ebd7ad0000000000000000000 m0 := by
  exact walk_sound 101 _ _ _ _ 0x131a50a8d2262c0d1f30d17123c2ca9968c989b1aa130a628060460cc7a1543d42d14c583568c892d4a2141a68c96a03e78f9e4c2848846d192336c4e9c 0 (by decide +kernel) 107
private theorem h284 : ¬Fits 107 0x7ffffffffffffffffffffffbf50 m6 0xb5eb40000000000000000000000 0x800200000000000000000000000 := by
  exact walk_sound 101 _ _ _ _ 0x4abd1162e29599586cc0b50a0d9b50d0d0418b8f1e3a90e2e3a3cfaf24489a046d04226accc9618249136a5108a084480d 0 (by decide +kernel) 107
private theorem h285 : ¬Fits 107 0x7ffffffffffffffffffffffff50 m6 0xb5eb40000000000000000000000 m0 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h282
  · intro e0 bit; exact h283
  · intro e0 e1 bit; exact h284
private theorem h286 : ¬Fits 107 0x7efffffffffffffffffffffff10 m25 0xb7f680000000000000000000000 0x810000000000000000000000000 := by
  exact walk_sound 100 _ _ _ _ 0x349ce9e6860e952074e0d3aa4b8e1e9cf9730d4a8e2eb8b214e6d234203c41930608175e6089d487942c3064faf3e4d8a92e75288082d71e2e7d6931a30927245900d5c6889d3034584267d00840c0a0b18851303e718282089016484c5911cc10943e7080c406489f505070d687081d343c89d383092428b458e1a10509 0 (by decide +kernel) 107
private theorem h287 : ¬Fits 107 0x7effffffffffffffffffffffb10 0xc030000000000000000000000c0 m24 0x830400000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x179d3068b9110890903acc888129089b1069592126559d463462f3e40698423c82c2e34432325d98e6634409182d82e3c3c69c405472d1c5ce8d34608093cc898c16cd78e343d720207108e1864f0f30b4a8e126d08e4ec08093c7d69d1a2c404 0 (by decide +kernel) 107
private theorem h288 : ¬Fits 107 0x7effffffffffffffffffffffb10 m25 0xb5ad68000000000000000000000 0x830400000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x323589d2058f103a98c0b22a0d1734b0c923a9198e46a54216a8161c442468c 0 (by decide +kernel) 107
private theorem h289 : ¬Fits 107 0x7effffffffffffffffffffffb10 m25 m24 0x8324c1000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0xacc9b2c80717546899f626072d1668732385c831364501a224840f546489536508162e54ba52c40789 0 (by decide +kernel) 107
private theorem h290 : ¬Fits 107 0x7efffffffffffffffffffffff10 m25 m24 0x830400000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h287
  · intro e0 bit; exact h288
  · intro e0 e1 bit; exact h289
private theorem h291 : ¬Fits 107 0x7efffffffffffffffffffffff50 m25 m24 0x810000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h286
  · intro e0 e1 bit; exact h290
private theorem h292 : ¬Fits 107 0x7ffffffffffffffffffffffff50 m6 m24 0x810000000000000000000000000 := by
  apply split (p:=100) (by decide)
  · intro bit; exact h291
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h293 : ¬Fits 107 0x7ffffffffffffffffffffffffd0 m6 m24 m0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h281
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h292
private theorem h294 : ¬Fits 107 0x78fffffffffffffffffffffff00 0xc38600000000000000000000030 m15 0x8400000000000000000000000c6 := by
  exact walk_sound 97 _ _ _ _ 0x19af384062e2a44f101ad4e10307c90a42c498b1c9d39e466ce901a34e1b2078c131438ab34e4500d406488b3e705985e4090a10bcd93327880b306c8a06a4458c347859c383861d623980f1a218a0244519b685840c42c4c1e5e4c40b4a80cae222cd32203900f466c620604c42926510b53434509 0 (by decide +kernel) 107
private theorem h295 : ¬Fits 107 0x78fffffffffffffffffffffff00 m128 0xbf7e80000000000000000000000 0x8400000000000000000000000c6 := by
  exact walk_sound 97 _ _ _ _ 0xb8f90625c99642285b02050f8a3a38d8f16319982a7d00b187cd222a3c52224c8a8c38a8e231c206ad3844f9a2230da2186d7931c350a36480f313844d9d1828d9818716911a2c7b4346488f32849195e44610607891c2a486a638359342030589 0 (by decide +kernel) 107
private theorem h296 : ¬Fits 107 0x78fffffffffffffffffffffff80 m128 m15 0x8400000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h294
  · intro e0 bit; exact h295
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h297 : ¬Fits 107 0x7afffffffffffffffffffffff80 m128 m15 0x840000000000000000000000084 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h296
private theorem h298 : ¬Fits 107 0x7bfffffffffffffffffffffff80 m128 m15 m30 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h297
private theorem h299 : ¬Fits 107 0x7bfffffffffffffffffffffff80 m54 0xbffd00000000000000000000000 m30 := by
  exact walk_sound 100 _ _ _ _ 0x11b15040e0e5460d19344038c4c6ca1730546212680b921a20e3038450972434c18266931540c57071e384a62c9c91d58609a34891a1738810aa2a8c7a56ac4a9028bce173280889427871a5e446073e78722644460828acf302c7cd2a364d0a02458e11228cc1010354202074a8d2270e8e3cc878d0e41120107ce0f0e949926425a081a3058a 0 (by decide +kernel) 107
private theorem h300 : ¬Fits 107 0x79bfffffffffffffffffffffd00 0xc1e0c0000000000000000000070 m15 0x861000000000000000000000218 := by
  exact walk_sound 96 _ _ _ _ 0x302e387193e305314048e1e1e286b026c4f0c386888e5c798911a2d6972270e8e18c8e0a3c7850c42617121e35a201a6cd8d1880d2e1838d1e1c557981484b2e323c588 0 (by decide +kernel) 107
private theorem h301 : ¬Fits 107 0x79bfffffffffffffffffffffd00 m129 0xbf7e80000000000000000000000 0x861000000000000000000000218 := by
  exact walk_sound 96 _ _ _ _ 0x1696328128d1088d2c2a3479a343581a3830b0b 0 (by decide +kernel) 107
private theorem h302 : ¬Fits 107 0x79bfffffffffffffffffffffd00 m129 m15 0x871c2000000000000000000021c := by
  exact walk_sound 96 _ _ _ _ 0x2e36610303c30a942c2971424846105854a2326c8d1638b081114bcf9226886a128b8b911c2d316306da101e911332231820247518f30c478e186ce0d32b498e3c5c6351e28588 0 (by decide +kernel) 107
private theorem h303 : ¬Fits 107 0x79bfffffffffffffffffffffd80 m129 m15 0x861000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h300
  · intro e0 bit; exact h301
  · intro e0 e1 bit; exact h302
private theorem h304 : ¬Fits 107 0x79ffffffffffffffffffffffd80 m129 m15 m16 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h303
private theorem h305 : ¬Fits 107 0x79ffffffffffffffffffffffd80 0xc00000000000000000000000070 0xbf5fa0000000000000000000000 m16 := by
  exact walk_sound 98 _ _ _ _ 0xcb43644ea22034f1f20654152839315248071a56547a010c581d307058a 0 (by decide +kernel) 107
private theorem h306 : ¬Fits 107 0x79ffffffffffffffffffffffd80 0xc00000000000000000000000070 m15 0x865308000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x2050c541734c119222919a12074a242a4062f5c5098b5450997644858e608c81e447080f0e34eb3404091a227cb911430e9d2484db12828688 0 (by decide +kernel) 107
private theorem h307 : ¬Fits 107 m61 0xc00000000000000000000000070 m15 m16 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h304
  · intro e0 bit; exact h305
  · intro e0 e1 bit; exact h306
private theorem h308 : ¬Fits 107 0x7bfffffffffffffffffffffff80 m54 m15 m16 := by
  apply split (p:=101) (by decide)
  · intro bit; exact h307
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h309 : ¬Fits 107 m95 m54 m15 m30 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h298
  · intro e0 bit; exact h299
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 107 0x7bbfffffffffffffffffffffd80 0xc36180000000000000000000030 0xb400000000000000000000002d0 m41 := by
  exact walk_sound 98 _ _ _ _ 0xc8f90387890e4034c211c88d91143100e308061c62486a23634c2f203850b6278a1c34405a0247c41b685078a5e7499e4a2861b2e4ce3222305b23c4cd302628e342430422329898e5e74e0b3ca590b1474fb24444687 0 (by decide +kernel) 107
private theorem h311 : ¬Fits 107 0x7bbfffffffffffffffffffffd80 0xc06000000000000000000000030 0xb400000000000000000000002d0 0x8e7100000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x64b0a9e3e6991d1c84fa0163c4323c44e1e2639a181c8908d307061b6a44688161d09e2855111408039b645480e647061d1a8dab31a3d01b58406145249a8f1a1c40a 0 (by decide +kernel) 107
private theorem h312 : ¬Fits 107 0x7bbfffffffffffffffffffffdc0 0xc06000000000000000000000030 0xb400000000000000000000002d0 m41 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h310
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h311
private theorem h313 : ¬Fits 107 0x7bffffffffffffffffffffffdc0 0xc06000000000000000000000030 m14 m41 := by
  apply split (p:=98) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h312
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h314 : ¬Fits 107 0x7bffffffffffffffffffffffdc0 m54 0xb45a00000000000000000000000 m41 := by
  exact walk_sound 100 _ _ _ _ 0x71920383861b3c446af384911c2438530304ce32263d29c2259391203059c2ac9013367879e4c546102eccc325e89533628081c3a4861552818a03088997548090e4c60a202660e953e6870b0c7cf0f30d4b0b0e28688 0 (by decide +kernel) 107
private theorem h315 : ¬Fits 107 0x7bffffffffffffffffffffffdc0 m54 m14 0x8c4620000000000000000000000 := by
  exact walk_sound 100 _ _ _ _ 0x233c7592d5e71a995c44b125644a9a4445a9e1c70e1e203cf22247cc2f2444631485cb0e5e70a1f3c3c38b5c64b1a2844a8c6460a1b3e40d9c18185202e40e33263c5b33e288352a44d981841a0f161c40d 0 (by decide +kernel) 107
private theorem h316 : ¬Fits 107 m95 m54 m14 m41 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h313
  · intro e0 bit; exact h314
  · intro e0 e1 bit; exact h315
private theorem h317 : ¬Fits 107 0x7bfffffffffffffffffffffffd0 m54 m14 m30 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h309
  · intro e0 e1 bit; exact h316
private theorem h318 : ¬Fits 107 0x7ffffffffffffffffffffffffd0 m6 m14 m30 := by
  apply split (p:=102) (by decide)
  · intro bit; exact h317
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h319 : ¬Fits 107 m82 m6 m14 m0 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h276
  · intro e0 bit; exact h293
  · intro e0 e1 bit; exact h318
private theorem h320 : ¬Fits 107 0x7fffffffffffffffffffffffd80 0xcf7fbcc00000000000000000000 m5 m1 := by
  exact walk_sound 100 _ _ _ _ 0x81095444909e18d12131c4551c227cc960e84f9f1828e9e1891a921e351354264d353ad5010 0 (by decide +kernel) 107
private theorem h321 : ¬Fits 107 0x7fffffffffffffffffffffffd80 m127 0xa05000000000000000000000000 m1 := by
  exact walk_sound 100 _ _ _ _ 0x507c8193e406b23e50f2e2a346263a50e9914412a11a9149320383a02454e8f3a790100e50f0e36ac991148508e36bc90c34709b344b5ab36850588 0 (by decide +kernel) 107
private theorem h322 : ¬Fits 107 0x7fffffffffffffffffffffffd80 m127 m5 0x904800000000000000000000000 := by
  exact walk_sound 100 _ _ _ _ 0x283638d1b2441a9e2a6d5961c353172a54b961e84d1234989911c2151c2884f101e68e1140d4a0b1084e0b30a0b0d3c4cea94030507 0 (by decide +kernel) 107
private theorem h323 : ¬Fits 107 0x7ffffffffffffffffffffffff80 m127 m5 m1 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h320
  · intro e0 bit; exact h321
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 107 0x7dfffffffffffffffffffffff00 0xcffcc0000000000000000000000 m130 m43 := by
  exact walk_sound 99 _ _ _ _ 0xcce0e1668f9112a8d983c5490c147918e3ac890a3ad07b2202c69f2658f12389491960486092888f191e2503020385ad325911e3c284913e55a94127d9121430b3236599196468688 0 (by decide +kernel) 107
private theorem h325 : ¬Fits 107 0x7dfffffffffffffffffffffff00 m33 m131 m43 := by
  exact walk_sound 99 _ _ _ _ 0x2c3430e93402da111c88da1107960d2064ba838796191e7c8126a888a03a506334450fb0263040a508099c48288183e4900d323c50b6654b97545071a6a486b31e28609 0 (by decide +kernel) 107
private theorem h326 : ¬Fits 107 0x7dfffffffffffffffffffffff00 m33 m130 m47 := by
  exact walk_sound 99 _ _ _ _ 0x1992367469b4234a3442493942a69710262579a2470f0e1acce9632c0990122d92122d4b15269cb0e1accf1138d498b447d8901a24534423cd9d1e78b8c124199c2468f1212450331e305af325482316845b51c3569928859901a84e0b40b488d12999903ad47303030508 0 (by decide +kernel) 107
private theorem h327 : ¬Fits 107 m57 m33 m130 m43 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h324
  · intro e0 bit; exact h325
  · intro e0 e1 bit; exact h326
private theorem h328 : ¬Fits 107 0x7ffffffffffffffffffffffff80 m33 m130 m1 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h327
private theorem h329 : ¬Fits 107 0x7ffffffffffffffffffffffff80 m33 m5 m92 := by
  exact walk_sound 101 _ _ _ _ 0xa16143888db33e44b1e2830528404cda31440d1b2c79713182c49f6234f902e64b18564c60f5668b1f604c61b5855035203858850748a826707201a64f8e3a514911c205a93860e9f1c2ce351c89312203450f2e6892564388aa2e58cb51a3d09f623c41e5a3c60a425cfa64040487 0 (by decide +kernel) 107
private theorem h330 : ¬Fits 107 m71 m33 m5 m1 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h323
  · intro e0 bit; exact h328
  · intro e0 e1 bit; exact h329
private theorem h331 : ¬Fits 107 m29 0xcddd98000000000000000000000 m10 0x9000000000000000000000000b4 := by
  exact walk_sound 98 _ _ _ _ 0x182222c8a17326478c12710093ac8a1116b0d153ec87114678f9e18598915e2c7090c88f94468c7103c744a56a5061132687a05a507184a3c8252e49120648498d 0 (by decide +kernel) 107
private theorem h332 : ¬Fits 107 m29 m132 0xa5a500000000000000000000000 0x9000000000000000000000000b4 := by
  exact walk_sound 98 _ _ _ _ 0xa8d8e587079e2878c9248b490e0c2cab126a501c4c6ca1d422868b4a7891526607271c649a430405895064a9c3e2c4a32e549272c2471d3a787186a44f2d1a3c50c 0 (by decide +kernel) 107
private theorem h333 : ¬Fits 107 m29 m132 m10 0x9090000000000000000000000b4 := by
  exact walk_sound 98 _ _ _ _ 0x30626890634c4e9016c4c16425c59314d0d133e7c30e447080b6a4868c607c91320649262c307322a60e2f20350a06a3c60a4840c1c3e2869d6a506232cc0cb1342c309 0 (by decide +kernel) 107
private theorem h334 : ¬Fits 107 m120 m132 m10 0x9000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h331
  · intro e0 bit; exact h332
  · intro e0 e1 bit; exact h333
private theorem h335 : ¬Fits 107 0x7bfffffffffffffffffffffff40 m132 m10 m100 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h334
private theorem h336 : ¬Fits 107 0x7bffffffffffffffffffffffd40 0xcc6600000000000000000000000 m72 m100 := by
  exact walk_sound 99 _ _ _ _ 0x7b2566c78d5c78823183969e2260e121880e103e3cf96221840a3a38b1f2478d961088e88389ca1114a4c161c8cb923acc6b21c3030b 0 (by decide +kernel) 107
private theorem h337 : ¬Fits 107 0x7bffffffffffffffffffffffd40 m19 0xa55aa5000000000000000000000 m100 := by
  exact walk_sound 99 _ _ _ _ 0x4668a1b40187a334cca0c1a74e8c3c30d8f0c58d90623868a4c94c2a5448a3244d19b13a60b0f5e8083238490351e286b03c451332634d1e1c715141e1840b 0 (by decide +kernel) 107
private theorem h338 : ¬Fits 107 0x7bffffffffffffffffffffffd40 m19 m72 0x904800000000000000000000024 := by
  exact walk_sound 99 _ _ _ _ 0x1ab1387c78e686c9a32021196268071c5c4880d403cb2122509963aac80d1474f201a7580d1e18d1a1c8189114759a33e3040b 0 (by decide +kernel) 107
private theorem h339 : ¬Fits 107 0x7bfffffffffffffffffffffff40 m19 m72 m100 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h336
  · intro e0 bit; exact h337
  · intro e0 e1 bit; exact h338
private theorem h340 : ¬Fits 107 m126 0xcc00000000000000000000000cc 0xa79400000000000000000000000 0x912000000000000000000000024 := by
  exact walk_sound 98 _ _ _ _ 0x35424ca8b3c40b9f1c3501030807212c988131230eaf4644f1f3a3859b3e2ce3126406086270a211e88b8d1c7100f4acc90e10d0f15624879d529910e668c69d364859412b4b143e40d1a248990e1230c1918616951e8d32d322c68a 0 (by decide +kernel) 107
private theorem h341 : ¬Fits 107 m126 0xcc00000000000000000000000cc m10 0x936480000000000000000000024 := by
  exact walk_sound 98 _ _ _ _ 0x343a7091b4864a16688889b323cb1b28286272c5118c40c4a0e10bd8152c3581628616151839a221a819b51c4440b6880e8d3c8860f6874921624c68a64849221a80b901878e1132cc80f162181e3635a22203971b26757931e319a42471a16227061d1c71a0e2020589 0 (by decide +kernel) 107
private theorem h342 : ¬Fits 107 m120 0xcc00000000000000000000000cc m10 0x912000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h340
  · intro e0 e1 bit; exact h341
private theorem h343 : ¬Fits 107 0x7bfffffffffffffffffffffff40 m19 m10 0x912000000000000000000000024 := by
  apply split (p:=100) (by decide)
  · intro bit; exact h342
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h344 : ¬Fits 107 m95 m19 m10 m100 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h335
  · intro e0 bit; exact h339
  · intro e0 e1 bit; exact h343
private theorem h345 : ¬Fits 107 m71 m19 m10 m1 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h344
private theorem h346 : ¬Fits 107 m73 0xcccc00000000000000000000000 m74 m12 := by
  exact walk_sound 100 _ _ _ _ 0x2831a2e3a445983e3ca2c342c6a62c5100f42793931c40525385111c1c44c182e80e34203452a3058f1c183cd17203cf17682c60e121ce323a40ca42269811123cd1a2289a12202d9233e4112024bca0f1ac92943cd07100ed0999347070f268d735202cf1b22818901680d303e303893274bb12455921207d59126991a74250506 0 (by decide +kernel) 107
private theorem h347 : ¬Fits 107 m94 0xcc0000000000000000000000198 0xa1e140000000000000000000028 m12 := by
  exact walk_sound 98 _ _ _ _ 0x648081a3e2c71d4640e8d364058c4c44a2340391a02ed088e0c7cf862ec471116252112c9062116c880e345c9304248a9e164d79b208889d3a35206363848c1ebda3232447af324cf211234e18248199012185af3850cb4242cfae2a81891123860a 0 (by decide +kernel) 107
private theorem h348 : ¬Fits 107 m94 0xcc0000000000000000000000198 m51 0x95a900000000000000000000000 := by
  exact walk_sound 98 _ _ _ _ 0x189e5a50e9b647c79d3e48686627c921427c60e525c92532346232488a9016184b13c4d22132688093e30c910c34d9e1e7cdad2239094445c6a1383588e121858a 0 (by decide +kernel) 107
private theorem h349 : ¬Fits 107 0x7b7fffffffffffffffffffffec0 0xcc0000000000000000000000198 m51 m12 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h347
  · intro e0 e1 bit; exact h348
private theorem h350 : ¬Fits 107 m73 m19 m51 m12 := by
  apply split (p:=99) (by decide)
  · intro bit; exact h349
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h351 : ¬Fits 107 m73 m19 m74 0x949480000000000000000000000 := by
  exact walk_sound 100 _ _ _ _ 0x48a89985e78cab2e51213683889954554916a6ca1662d198a1e6918e1ac8f1340516101e1c6313a4ce9d18654961c444b13a40eb42645a1e20656121c8079f2c38f351e2848c0cd52112c34d1a20391132e3d00d4640f971e3052f3848c9e1e30e1b226940d203848b 0 (by decide +kernel) 107
private theorem h352 : ¬Fits 107 m95 m19 m74 m12 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h346
  · intro e0 bit; exact h350
  · intro e0 e1 bit; exact h351
private theorem h353 : ¬Fits 107 m71 m19 m5 m12 := by
  apply split (p:=102) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h352
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h354 : ¬Fits 107 m75 m19 m5 m1 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h330
  · intro e0 bit; exact h345
  · intro e0 e1 bit; exact h353
private theorem h355 : ¬Fits 107 0x7dffffffffffffffffffffffe20 0xc3c786000000000000000000000 m2 m43 := by
  exact walk_sound 99 _ _ _ _ 0x189b26810a10a2cd1a228481f2e3828c3870919322c51e644883416384a0667c91d4240fb120245ac3254dae242ce35203051d3e14eb01e24f2f1e29923249498f2250d236a8080d 0 (by decide +kernel) 107
private theorem h356 : ¬Fits 107 0x7dffffffffffffffffffffffe20 0xc38600000000000000000000000 0xaaaa00000000000000000000000 m43 := by
  exact walk_sound 99 _ _ _ _ 0xc0d8d666c90e5860aa2363070a647871c6a507942a5cd26264048b5a8081f3a4479c3e50eac244052f364ccb5244120f484c68f4255a8c1c2c485 0 (by decide +kernel) 107
private theorem h357 : ¬Fits 107 0x7dffffffffffffffffffffffe20 0xc38600000000000000000000000 m2 0x909000000000000000000000048 := by
  exact walk_sound 99 _ _ _ _ 0x626c731364468e347c7a1384448c525ca9e42346192c550b51e3049c423502f223c28a6878da11235616247888e607471c344c7a220d090d3a7071954545165c3da8e1865a16346c8322e1448b 0 (by decide +kernel) 107
private theorem h358 : ¬Fits 107 0x7dfffffffffffffffffffffff20 0xc38600000000000000000000000 m2 m43 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h355
  · intro e0 bit; exact h356
  · intro e0 e1 bit; exact h357
private theorem h359 : ¬Fits 107 0x7cffffffffffffffffffffffe20 0xc3c300000000000000000000000 m77 0x9000000000000000000000000d8 := by
  exact walk_sound 98 _ _ _ _ 0x33365498f4640ba01e2d2132e58c942089a9114315952898d14447c50d3670997505450c3e747132658eae1c30da924882b11434589 0 (by decide +kernel) 107
private theorem h360 : ¬Fits 107 0x7cffffffffffffffffffffffe20 m34 0xabff54000000000000000000000 0x9000000000000000000000000d8 := by
  exact walk_sound 98 _ _ _ _ 0xd0d1a24412214614f2f242461c403cf1a1e24f2f203451934a581840242b23268a166a808af245901c1a2459e44290a8244060e 0 (by decide +kernel) 107
private theorem h361 : ¬Fits 107 0x7cffffffffffffffffffffffe20 m34 m77 0x9090000000000000000000000d8 := by
  exact walk_sound 98 _ _ _ _ 0x336460f0e1abcb932074a8b328cc1142717941a3c62d3e48e1c18251a342152321e306a03c7099e5c3c61f5ec0996341458a 0 (by decide +kernel) 107
private theorem h362 : ¬Fits 107 0x7cfffffffffffffffffffffff20 m34 m77 0x9000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h359
  · intro e0 bit; exact h360
  · intro e0 e1 bit; exact h361
private theorem h363 : ¬Fits 107 0x7dfffffffffffffffffffffff20 m34 m77 m43 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h362
private theorem h364 : ¬Fits 107 0x7cfffffffffffffffffffffff00 m80 m78 m47 := by
  exact walk_sound 98 _ _ _ _ 0x2f626098b38c8e9214c12944c450161c3c6353e490a034c898b1874e8a32d07101a250b120cc53044385b33c3d01d203862f648489c3048cb224385b42c6503220309211ad478b12c511142cca103a844a1663472b2a511a11285a921c852323c3c508 0 (by decide +kernel) 107
private theorem h365 : ¬Fits 107 0x7cfffffffffffffffffffffff00 m34 m78 0x95a90000000000000000000004a := by
  exact walk_sound 98 _ _ _ _ 0x189d388999e1a7cf20142d81f2079a101c499af3248531225108b1898b98389c8961ccd9962235894268868c4648b1e1a85a931c2c4b05e4c88e4444a22243599f208879f2c447095254b1d2e3491d3c2449a5e3078e16cd899223510e2e7880c5650b223e3462246cca0b14c5014444d0162230f154e4c71b6839a0f1a2c488 0 (by decide +kernel) 107
private theorem h366 : ¬Fits 107 0x7cfffffffffffffffffffffff20 m34 m78 m47 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h364
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h365
private theorem h367 : ¬Fits 107 0x7dfffffffffffffffffffffff20 m34 m2 m47 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h366
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h368 : ¬Fits 107 0x7dfffffffffffffffffffffffa0 m34 m2 m43 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h358
  · intro e0 bit; exact h363
  · intro e0 e1 bit; exact h367
private theorem h369 : ¬Fits 107 0x7ffffffffffffffffffffffffa0 m34 m2 m1 := by
  apply split (p:=101) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h368
private theorem h370 : ¬Fits 107 0x7ffffffffffffffffffffffff20 m42 m79 m1 := by
  exact walk_sound 101 _ _ _ _ 0x32c919260747ae28385a43c249272ab848f185189c666cb9834c0e92388078a387c79a5a5848b1accb1f2a40e9d167951a1434e8d32848a21a80c0e1288c8d409c88e143042110cd8201e3169c20695181e3539a2854a9a1a88fa4244070a46689a02468d183ad488d1650e963ed488b4ad48a640991881430485 0 (by decide +kernel) 107
private theorem h371 : ¬Fits 107 0x7ffffffffffffffffffffffff20 m6 0xabfd50000000000000000000000 m1 := by
  exact walk_sound 101 _ _ _ _ 0xd2f3c48b1614614191640f201298d0d147091148c078b1c74d9a36689aa5ac1934524ca935050b184694ea05e64b0d2a709203a44989547ca21404d1202a94b101270d0f3c7c7053a6d70e202050c 0 (by decide +kernel) 107
private theorem h372 : ¬Fits 107 0x7ffffffffffffffffffffffff20 m6 m79 m83 := by
  exact walk_sound 101 _ _ _ _ 0x46c939f26b069b1c20f30424451f626c69e3e7450f185d1123c554141438d221c914921e3059a648091f3a2c71d463d02726406193e34ca92a392a74e54e1e60b4a91186538b447c5881ab4d123e7458d606c8995c585880a3c509 0 (by decide +kernel) 107
private theorem h373 : ¬Fits 107 0x7ffffffffffffffffffffffffa0 m6 m79 m1 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h370
  · intro e0 bit; exact h371
  · intro e0 e1 bit; exact h372
private theorem h374 : ¬Fits 107 m57 m101 m123 m92 := by
  exact walk_sound 100 _ _ _ _ 0x527499d3c95a23262ce9366490113058910505088c12a8e94467590c123cd191e895112034525688d090586ca9d3a4068a5250a9d34406a03acc88e16a4a1534c08133e90a1d40b8f0c3a8038f646471e3a7038f1644488 0 (by decide +kernel) 107
private theorem h375 : ¬Fits 107 0x7dffffffffffffffffffffffe80 0xc0c000000000000000000000060 m2 m118 := by
  exact walk_sound 99 _ _ _ _ 0x314a74fad2e5518d6654997645050b648069f3430710647c721422c79c363cf1c5c4470c12c991c2435aa6185cc951a28f1b4038e23683480b5e806a2344c621288cb8f14b0a133e7869c6a4460f3a7580d2cc988c142c487 0 (by decide +kernel) 107
private theorem h376 : ¬Fits 107 0x7dffffffffffffffffffffffe80 m101 0xaaaa00000000000000000000000 m118 := by
  exact walk_sound 99 _ _ _ _ 0xa85191cb8d9216b8a9230a4b901a949962888820388ca111c2519b284899d20910964a5088c5448d195e4461754551b31c34507 0 (by decide +kernel) 107
private theorem h377 : ¬Fits 107 0x7dffffffffffffffffffffffe80 m101 m2 0x96d6d2000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x80b666ce993648d9534a92924278a903c8499b525490c646873140485b1325901f263189b2484d9116c4e92347088b406d892141c48d 0 (by decide +kernel) 107
private theorem h378 : ¬Fits 107 m57 m101 m2 m118 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h375
  · intro e0 bit; exact h376
  · intro e0 e1 bit; exact h377
private theorem h379 : ¬Fits 107 0x7dfffffffffffffffffffffffa0 m101 m2 m92 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h374
  · intro e0 e1 bit; exact h378
private theorem h380 : ¬Fits 107 0x7ffffffffffffffffffffffffa0 m6 m2 m92 := by
  apply split (p:=101) (by decide)
  · intro bit; exact h379
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h381 : ¬Fits 107 m75 m6 m2 m1 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h369
  · intro e0 bit; exact h373
  · intro e0 e1 bit; exact h380
private theorem h382 : ¬Fits 107 0x7efffffffffffffffffffffff00 0xc79e30000000000000000000000 m102 m3 := by
  exact walk_sound 99 _ _ _ _ 0x38ccf11443d3151c4189d2485a0f188893320344b13838e9e3a387b22a4cf0c3ed090f14a8c9142290311e40e1b245d2941c7cb8c6034509107599b34c8c1428c901042bc911344d5144c64b0b 0 (by decide +kernel) 107
private theorem h383 : ¬Fits 107 0x7efffffffffffffffffffffff00 0xc78c00000000000000000000000 0xa280000000000000000000000a2 m3 := by
  exact walk_sound 99 _ _ _ _ 0xb462b2e48ea93cc591c20358182654a961a2989b1c8079e2688a1214319212468e92185d29032c490a40cc80b1a2582224c8c1236cc98c147c9a012898121e2d4a02278b9824c4f9342cc8921884e9136d488a367859e64447a63e9cfb03430688 0 (by decide +kernel) 107
private theorem h384 : ¬Fits 107 0x7efffffffffffffffffffffff00 0xc78c00000000000000000000000 m102 m116 := by
  exact walk_sound 99 _ _ _ _ 0x331c7561a203102a3650e20182052d384112110291a36a4060d5c84aa02684a8f1c88d0f3098a8c3630d8e3ca89904251989102868b 0 (by decide +kernel) 107
private theorem h385 : ¬Fits 107 0x7efffffffffffffffffffffff40 0xc78c00000000000000000000000 m102 m3 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h382
  · intro e0 bit; exact h383
  · intro e0 e1 bit; exact h384
private theorem h386 : ¬Fits 107 0x7efffffffffffffffffffffff40 m42 m102 m117 := by
  exact walk_sound 100 _ _ _ _ 0x19972c7d19e64788223ec4f8a1c8059742411985c5070a12d4e144289a921a3d9b55c6080c424cc9e3e487293258e9d263cf9d14715121c2458666c0c0c1c7cc1520cce923e70e8c1270e8a2c4999016352942c68c9126d4b963ca098f167908b34a4b0d386491c604851e3ac4827429d18a1824308 0 (by decide +kernel) 107
private theorem h387 : ¬Fits 107 0x7efffffffffffffffffffffff60 m42 m102 m3 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h385
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h386
private theorem h388 : ¬Fits 107 0x7ffffffffffffffffffffffff60 m42 m5 m3 := by
  apply split (p:=100) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h387
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h389 : ¬Fits 107 0x7effffffffffffffffffffffe20 0xc0c0000000000000000000000c0 m131 m3 := by
  exact walk_sound 99 _ _ _ _ 0x6900c38b4a9446c511c6268926422d11b22307353a3da1a2871a8a1838f9d3a3d1b0223858934c58142a2d8192080f0e163581b2678e0e18c0996309ca0e162518f30748212280b90186cc1432bc8893e79a8f182c505 0 (by decide +kernel) 107
private theorem h390 : ¬Fits 107 0x7effffffffffffffffffffffe20 m25 0xa3e7c5000000000000000000000 m3 := by
  exact walk_sound 99 _ _ _ _ 0x459242880ba8284881b6468bb52e355b2567c8a120518331ec0c1614c8e932481005122d81928cd089627481a3240485425d894202860e 0 (by decide +kernel) 107
private theorem h391 : ¬Fits 107 0x7effffffffffffffffffffffe20 m25 m131 0x999900000000000000000000000 := by
  exact walk_sound 99 _ _ _ _ 0x3430959ae344462a3050ba9284079d3a54dae2634caa163078e 0 (by decide +kernel) 107
private theorem h392 : ¬Fits 107 0x7efffffffffffffffffffffff20 m25 m131 m3 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h389
  · intro e0 bit; exact h390
  · intro e0 e1 bit; exact h391
private theorem h393 : ¬Fits 107 0x7efffffffffffffffffffffff20 m25 0xa14000000000000000000000000 m116 := by
  exact walk_sound 100 _ _ _ _ 0x17252e54e9f626481a505c930342d01c1a3d710269cf141444db53844f203c3878b367c7a12ed0a101424f333c40e1c2239617208c59c36c488e149ca133e3901c64487a32ea0a0b2c98aa160746a01828488 0 (by decide +kernel) 107
private theorem h394 : ¬Fits 107 0x7efffffffffffffffffffffff60 m25 0xa14000000000000000000000000 m3 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h392
  · intro e0 e1 bit; exact h393
private theorem h395 : ¬Fits 107 0x7ffffffffffffffffffffffff60 m6 0xa14000000000000000000000000 m3 := by
  apply split (p:=100) (by decide)
  · intro bit; exact h394
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h396 : ¬Fits 107 0x7fffffffffffffffffffffffb60 0xc03000000000000000000000000 m5 m67 := by
  exact walk_sound 101 _ _ _ _ 0x18b02874e9c4a70a1a2e408895e58a1b36449944a48fac204448b526899830388324040f2b22485b54044fa92e40c9630cc89c50453312439985182c488 0 (by decide +kernel) 107
private theorem h397 : ¬Fits 107 0x7fffffffffffffffffffffffb60 m6 m93 m67 := by
  exact walk_sound 101 _ _ _ _ 0x5088b9d1c64c182e88f151a31535407cb1948351ab1e3860b36b0b953c80b2d2a51a1e2470d901078e2c2630e1b206950f38c869d1c74f903a7580e1a18589 0 (by decide +kernel) 107
private theorem h398 : ¬Fits 107 0x7fffffffffffffffffffffffb60 m6 m5 0x99364c800000000000000000000 := by
  exact walk_sound 101 _ _ _ _ 0x8a146d4aaa58798254e3172f3a7d5962aa8b185aa1827565900f5eb4a930c4d63120694156a58ab54874e302a4c914 0 (by decide +kernel) 107
private theorem h399 : ¬Fits 107 0x7ffffffffffffffffffffffff60 m6 m5 m67 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h396
  · intro e0 bit; exact h397
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 107 m75 m6 m5 m3 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h388
  · intro e0 bit; exact h395
  · intro e0 e1 bit; exact h399
private theorem h401 : ¬Fits 107 m82 m6 m5 m1 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h354
  · intro e0 bit; exact h381
  · intro e0 e1 bit; exact h400
private theorem h402 : ¬Fits 107 0x7fffffffffffffffffffffffff8 m6 m5 m0 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact h319
  · intro e0 e1 bit; exact h401
private theorem h403 : ¬Fits 107 0x7fffffffffffffffffffffffffc m6 m0 m0 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h154
  · intro e0 bit; exact h402
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h404 : ¬Fits 107 0x7fffffffffffffffffffffffffe m0 m0 m0 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h403
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 107 3 := initial h404
end KPrime107Guided107

namespace KPrime107Bounds
theorem forced_107 : ¬TargetSums.Avoidable 107 3 := KPrime107Guided107.result
end KPrime107Bounds

theorem TargetSums.prime_107 : TargetSums.prime_107.Statement := KPrime107Bounds.forced_107
