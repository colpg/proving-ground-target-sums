import TargetSums.Statements

namespace KS91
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
end KS91

namespace KS91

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

end KS91

namespace KS91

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
end KS91

namespace KG91At91
open KS91
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 91 0x7fffffffffffffffeffefb0 0xffffffffffff80000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x203470f2438f0f227470f3cb488f48a0e8b147891d0a1c38b3c2029d1428f093a24e8b142900b54a14a708688a34e344104878c8e4414f0a1274c87105c59044154a708b562b 0 (by decide +kernel) 91
private theorem h1 : ¬Fits 91 0x7fffffffffffffffeffefb0 0xffffff80000000000000000 0x80000080000000000000000 0x80000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x3a3c5290ea039234a8f13327898f1c846895a54e9f5040d0f265162a3a4ca193c6c6a94c2128a2a956882250e952234f2516b4b1e221c529504549b2a3491634414152884faa50b12912a791945440a24324511558749164884a0d442cf262cb1697 0 (by decide +kernel) 91
private theorem h2 : ¬Fits 91 0x7ffffffffffffffffffefb0 0xffffff80000000000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 91 0x7ff7fffffffffffffffe7b0 0xffffff00000000000000000 0x80080000000000000000000 0x80000000000000000001000 := by
  exact walk_sound 84 _ _ _ _ 0x2c6c7964c808a22c34d9c2048aa92624d933845690565cf0d26593141044fa348ac9073a6941d3295320566d5112c5ca08507cf205848ea1269cf20525049d4c652a6423449052849a30a94a8a 0 (by decide +kernel) 91
private theorem h4 : ¬Fits 91 0x7ff7fffffffffffffffe7b0 0xfff80000000000000000000 0x80180100000000000000000 0x80000000000000000001000 := by
  exact walk_sound 84 _ _ _ _ 0x19524d0961c88aa81e35314101511f44910a230647984458d9e109d12c5a38c1f48b469c289119c42552905470517 0 (by decide +kernel) 91
private theorem h5 : ¬Fits 91 0x7ff7fffffffffffffffe7b0 0xfff80000000000000000000 0x80080000000000000000000 0x80100000000000000001002 := by
  exact walk_sound 84 _ _ _ _ 0x892265658d933440a080e4931922a4b8f2e5128f1c34ea94c750134878a89284cd95363c917324529740846a246856972c488993c9478e0ab0a9756a8785346d6a726103a93a54c9138b149412416ac22547193c9098734810915a4840a 0 (by decide +kernel) 91
private theorem h6 : ¬Fits 91 0x7ff7fffffffffffffffefb0 0xfff80000000000000000000 0x80080000000000000000000 0x80000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 91 0x7ffffffffffffffffffefb0 0xfff80000000000000000000 0x80080000000000000000000 0x80000000000000000000000 := by
  apply split (p:=79) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 91 0x7ffffffffffffffffffffb0 0xfff80000000000000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 91 0x7dffffffffffffffffffd80 0xffffff80000000000000000 0x82000000000000000000000 0x80000000000000000000040 := by
  exact walk_sound 83 _ _ _ _ 0xe1734608981c6069e3c343a2344cbaa567cd1e4a8cc0b342cd9d16a8b8d42513272230d10408d0972a5c8a43e94f0d34b1595409889d52b0c0d4294d0e2e3ca934ca1012 0 (by decide +kernel) 91
private theorem h10 : ¬Fits 91 0x7dffffffffffffffffffd80 0xffff0000000000000000000 0x82410000000000000000000 0x80000000000000000000040 := by
  exact walk_sound 83 _ _ _ _ 0x201c40e2238a104a283a22c50f9b14a0a1a4490fa23c54aaa1a50a9746584163a74a1a2c34a224c7070f 0 (by decide +kernel) 91
private theorem h11 : ¬Fits 91 0x7dffffffffffffffffffd80 0xffff0000000000000000000 0x82000000000000000000000 0x80400000000000000000040 := by
  exact walk_sound 83 _ _ _ _ 0x15152a40b112268a90242c7a93e2cd8a369879d463850c345879a369160a16352112c84b0e1a4ccac222c3962a3cc874a709ac38512131634c180e7c92d0e28a9a2a310954e7878e527459e5a385162e64f16201c6153438d9d1c1d217584c511347c5984888f1a2264fa1586c688 0 (by decide +kernel) 91
private theorem h12 : ¬Fits 91 0x7dfffffffffffffffffff80 0xffff0000000000000000000 0x82000000000000000000000 0x80000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 91 0x7dfffffffffffffffffff80 0xfff00000000000000000000 0x8a200000000000000000000 0x80000000000000000000040 := by
  exact walk_sound 84 _ _ _ _ 0x54647182e444132c48d0c30a468854504a94e5c91c2e20cab282470736644912c3158910748a3262499650244073a8c7a6326079b2838ca55a64b292658a0e324872728405aa3638c8d2c38495383cf2a18384163834b1b209cda444443a63c548a22a3cb933054710106c3aa247cd9a389c9a24c5858a 0 (by decide +kernel) 91
private theorem h14 : ¬Fits 91 0x75fffffffffffffffffff00 0xffffe000000000000000000 0x82000000000000000000010 0x88000000000000000000044 := by
  exact walk_sound 82 _ _ _ _ 0x153aa958b3a7091f5268a98345041526688942c38a9d2e6c80a328d62b1a7cc12124cc1a2660b10148d62b5268a903828c90288490e103c99c3470b133258b9a2898c0c 0 (by decide +kernel) 91
private theorem h15 : ¬Fits 91 0x75fffffffffffffffffff00 0xfff00000000000000000000 0x83040000000000000000010 0x88000000000000000000044 := by
  exact walk_sound 82 _ _ _ _ 0x94c0c1a60c8e1640a9f1e6550f162941c22b4b0e2490b0c14a8c13484461330b060a1621217246061b268c88d14b4a942a606195a3c508367520f1a5502a30746103634b2d3620c2b24305a32e50b291e40c914c4859a4e50689 0 (by decide +kernel) 91
private theorem h16 : ¬Fits 91 0x75fffffffffffffffffff00 0xfff00000000000000000000 0x82000000000000000000010 0x89100000000000000000044 := by
  exact walk_sound 82 _ _ _ _ 0x5d4ad58a8d8a329ca8a105cf8a20a8c8d464091a1a2120e226841750389a3222060a383ca1b1a5922c203049f2658b162024d0e3c547884c34b181094d0d30204993a6441c4c4048c3048a992690789505050b 0 (by decide +kernel) 91
private theorem h17 : ¬Fits 91 0x75fffffffffffffffffff80 0xfff00000000000000000000 0x82000000000000000000010 0x88000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 91 0x7dfffffffffffffffffff80 0xfff00000000000000000000 0x82000000000000000000000 0x88000000000000000000044 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h19 : ¬Fits 91 0x7dfffffffffffffffffff90 0xfff00000000000000000000 0x82000000000000000000000 0x80000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 91 0x79ffffffffffffffffff790 0xfe1fc000000000000000000 0x86100000000000000000000 0x80000000000000000000060 := by
  exact walk_sound 83 _ _ _ _ 0x5a7079a52448143040a262228d2c1c204973240caa2028ead1c5529118216983a28c941c247982ca8d0d0ea8d903228c19181c9ac3844b981a68d0a1220d974e38513583560a0e70b91207ca1e522840f1c54e0c36ac70d546cc98125550d181d49d285cb8c0e90e143a4c7092870dad221c9931c2522d2420a08589cf153694a8f2a3c917523849e4a6511d5050504 0 (by decide +kernel) 91
private theorem h21 : ¬Fits 91 0x79ffffffffffffffffff790 0xfe000000000000000000000 0x8610c200000000000000000 0x80000000000000000000060 := by
  exact walk_sound 83 _ _ _ _ 0x4d2131c68e0c306c8a154386943498aab403921f3c84da41e8d4994c44b9c4844b10 0 (by decide +kernel) 91
private theorem h22 : ¬Fits 91 0x79ffffffffffffffffff790 0xfe000000000000000000000 0x86100000000000000000000 0x80100000000000000000060 := by
  exact walk_sound 83 _ _ _ _ 0xa8f1e30a8f0e1440c12326868c12594971a5cb8c1258b113aa488c1420da6343cb961a28c1914692921e2071f1e6d511206d48d3874ba21028487 0 (by decide +kernel) 91
private theorem h23 : ¬Fits 91 0x79fffffffffffffffffff90 0xfe000000000000000000000 0x86100000000000000000000 0x80000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 91 0x7dfffffffffffffffffff90 0xfe000000000000000000000 0x86100000000000000000000 0x80000000000000000000040 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 91 0x79ffffffffffffffffffb80 0xfffff800000000000000000 0x82000000000000000000020 0x84000000000000000000042 := by
  exact walk_sound 82 _ _ _ _ 0x1094266c61a2ab4807369c9881a8490f5460a153a8d4941e24d1b2ea8e0e 0 (by decide +kernel) 91
private theorem h26 : ¬Fits 91 0x79ffffffffffffffffffb80 0xffe00000000000000000000 0x82208000000000000000020 0x84000000000000000000042 := by
  exact walk_sound 82 _ _ _ _ 0x506c69d2a3c72a3034aa8243c4252e58aa5203d6182e30baa1c2cc8f444860e1031196446c71b50405880e48a9a321c5a1564c724224d499342c8173230e101c2c7984e70695565861a4044ea75a40589 0 (by decide +kernel) 91
private theorem h27 : ¬Fits 91 0x79ffffffffffffffffffb80 0xffe00000000000000000000 0x82000000000000000000020 0x84210000000000000000042 := by
  exact walk_sound 82 _ _ _ _ 0xa089b365d4191858b0b1058d8b4034b0b101ce98362ce1b303440e505c618324070f2e6861b52386884c5c81b1e5460e2e5469c52386080eacc0b2e60c9230383ab3650f101664d241a50da1341c789 0 (by decide +kernel) 91
private theorem h28 : ¬Fits 91 0x79fffffffffffffffffff80 0xffe00000000000000000000 0x82000000000000000000020 0x84000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 91 0x79fffffffffffffffffff80 0xfe000000000000000000000 0x8a200000000000000000022 0x84000000000000000000042 := by
  exact walk_sound 83 _ _ _ _ 0x283a38d95505c8282e4c587506489d1a60e0c32ac60b0e20896245cc0c105959330a86081c254931670616563cb2024206973a4899758a90971a80e0b1e7c794347440b30646195a3c5891ca098f3050490545889b5044708385cd89305c68836b480c0e854991c6caa12030798361d1282440d1b2074dad384458a 0 (by decide +kernel) 91
private theorem h30 : ¬Fits 91 0x71ffffffffffffffffffd80 0xfe7f0000000000000000000 0x82000000000000000000030 0x8c400000000000000000046 := by
  exact walk_sound 81 _ _ _ _ 0xa0f0f3264d8b1a90890325c587309c98d10a94981c58c8c16a8e0e2eb070c109c6963620b901c2cd921a6d39016303974464996323cea91834d1d528080a 0 (by decide +kernel) 91
private theorem h31 : ¬Fits 91 0x71ffffffffffffffffffd80 0xfe000000000000000000000 0x82410000000000000000030 0x8c400000000000000000046 := by
  exact walk_sound 81 _ _ _ _ 0xad5922234d1d144cf161a2d41b207cc0c1464d0b2eac78a1c2081b1c74b0b1874a2a223c51e32a87123ca0f18486081a2230407 0 (by decide +kernel) 91
private theorem h32 : ¬Fits 91 0x71ffffffffffffffffffd80 0xfe000000000000000000000 0x82000000000000000000030 0x8c462000000000000000046 := by
  exact walk_sound 81 _ _ _ _ 0xa4f1e30a4f8e2ea098f3e508a31e403952c3cc921e1c50b3c4481e283c71e3c3ca2d2620b191e7950f101c6ab548482c324ca2d1e2842b1a64b2a1e2cda9242038c 0 (by decide +kernel) 91
private theorem h33 : ¬Fits 91 0x71fffffffffffffffffff80 0xfe000000000000000000000 0x82000000000000000000030 0x8c400000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 91 0x79fffffffffffffffffff80 0xfe000000000000000000000 0x82000000000000000000020 0x8c400000000000000000046 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h35 : ¬Fits 91 0x79fffffffffffffffffff90 0xfe000000000000000000000 0x82000000000000000000020 0x84000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 91 0x7dfffffffffffffffffff90 0xfe000000000000000000000 0x82000000000000000000000 0x84000000000000000000042 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h37 : ¬Fits 91 0x7dfffffffffffffffffffb0 0xfe000000000000000000000 0x82000000000000000000000 0x80000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 91 0x7ffffffffffffffffffffb0 0xfe000000000000000000000 0x82000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 91 0x7fffffffffffffffffffff0 0xfe000000000000000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h40 : ¬Fits 91 0x6fffffffffffffffffff760 0xffffffc0000000000000000 0x90000000000000000000000 0x80000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x6872822486a24849126203c9103680c242a4cd953a987174424d9d3e8d32a3818dac26a440a4e4951928491a65250824209c62a585072550aca224a5540e56b1696 0 (by decide +kernel) 91
private theorem h41 : ¬Fits 91 0x6fffffffffffffffffff760 0xfffe0000000000000000000 0x90120000000000000000000 0x80000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x90289184c5084a54c942a6529c2250e982e304a82ea8a1e2659086146cd902e987a84a6868e 0 (by decide +kernel) 91
private theorem h42 : ¬Fits 91 0x6fffffffffffffffffff760 0xfffe0000000000000000000 0x90000000000000000000000 0x80100000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x285d4ac327460d4e48797305468a36352a0266139320150182a68a0e1868fa5284431554547a93840e981a28e1d148d68d2eb0898328cd851884b19467089e303c79a2e306265a50488 0 (by decide +kernel) 91
private theorem h43 : ¬Fits 91 0x6ffffffffffffffffffff60 0xfffe0000000000000000000 0x90000000000000000000000 0x80000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 91 0x6efffffffffffffffffff20 0xfffc0000000000000000000 0x91200000000000000000000 0x80000000000000000000088 := by
  exact walk_sound 83 _ _ _ _ 0x2a526489b54688181661521344041a2244b984a44a0d527469c3a4029e4e48bab2414598384d2911c9091c566428948789193e5878f24a4b1c4e6460a 0 (by decide +kernel) 91
private theorem h45 : ¬Fits 91 0x6efffffffffffffffffff20 0xff000000000000000000000 0x93648000000000000000000 0x80000000000000000000088 := by
  exact walk_sound 83 _ _ _ _ 0x14ad51b1eb0a1628b0510169cd1140ac68b345c617503458a10689922e34da82044c1818712a75aa4b8b18b4b0a2220298342cc9b1620a9b1e655101014c1a10793901659411562c28a1e989a13660e952654b0f2430a2a2828a1a14350142c5cba71434809 0 (by decide +kernel) 91
private theorem h46 : ¬Fits 91 0x6cfffffffffffffffffff00 0xfff80000000000000000000 0x91200000000000000000048 0x8200000000000000000008a := by
  exact walk_sound 81 _ _ _ _ 0x8c9922c5c697463c48c2e6081c4e344175670a24264089f1031091206c418505070b1658d8d3438b8b126881a126928f162151a1c70b101a44d99506060a 0 (by decide +kernel) 91
private theorem h47 : ¬Fits 91 0x6cfffffffffffffffffff00 0xff000000000000000000000 0x95a9000000000000000004a 0x8200000000000000000008a := by
  exact walk_sound 81 _ _ _ _ 0xc263430b951e34c99146140c1a7920f1638e91267071a503c69d28455aa465c61c16415aa364561424411911c2452b546c7ab1664a23243452d1460bac1a2cdaa1e30488 0 (by decide +kernel) 91
private theorem h48 : ¬Fits 91 0x6cfffffffffffffffffff00 0xff000000000000000000000 0x91200000000000000000048 0x8610000000000000000008e := by
  exact walk_sound 81 _ _ _ _ 0x5270b9a16495972668c0c1e9cb8f28ac811149cb11387058a5238a2a584061a3e40da520304a92e40c2a2434c9a185d4931a6098d4aac5891424a951e6d58f122cc961a7150f126cda5322c508 0 (by decide +kernel) 91
private theorem h49 : ¬Fits 91 0x6cfffffffffffffffffff20 0xff000000000000000000000 0x91200000000000000000048 0x8200000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 91 0x6efffffffffffffffffff20 0xff000000000000000000000 0x91200000000000000000000 0x8200000000000000000008a := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h51 : ¬Fits 91 0x6efffffffffffffffffff60 0xff000000000000000000000 0x91200000000000000000000 0x80000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 91 0x6ffffffffffffffffffff60 0xff000000000000000000000 0x91200000000000000000000 0x80000000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 91 0x6efffffffffffffffffff20 0xfffc0000000000000000000 0x90000000000000000000090 0x81000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0xb2c363890a525cc191634b1a145d3921a313171a5c88e2068d8d4a4852a2c3049a34296221c44626243ceac1c245ab1868aa52428da8202469b264900e3a58498404450c3a30a9c36285ac3c44d151c24c9d4e68688425091a12689901868b8c3a8490f10496a73844c2a2a28d1742506953c3142756407173a4ca99423d6125658585 0 (by decide +kernel) 91
private theorem h54 : ¬Fits 91 0x6cfffffffffffffffffff00 0xfff80000000000000000000 0x92400000000000000000092 0x81000000000000000000048 := by
  exact walk_sound 81 _ _ _ _ 0x6cb0d308c80a3a5cf1e2894910225c708168059736b468a38585174048588186c9923438c9a16516101434f902a6490d146d00a349870b1054e1a5260609 0 (by decide +kernel) 91
private theorem h55 : ¬Fits 91 0x6cfffffffffffffffffff00 0xff000000000000000000000 0x96d20000000000000000096 0x81000000000000000000048 := by
  exact walk_sound 81 _ _ _ _ 0x1d2a88c1f1894c8b54747165634598483452d3440a921834d19187138e1a2958a226148c1c2c4a3303d59c186882a1c34d8b5448fa73868f0f284481514353971c74a201e30809586071c249080a1eb46172e5c68a208c92d1638488 0 (by decide +kernel) 91
private theorem h56 : ¬Fits 91 0x6cfffffffffffffffffff00 0xff000000000000000000000 0x92400000000000000000092 0x8508000000000000000004a := by
  exact walk_sound 81 _ _ _ _ 0x2a384caac3038d8b5264598282c50f4e507982a3c6ab2c50c281e30508527889d1a5cd8d38a078a10a8a1332a470d24ac7a818285aa4c6879a362cb981e205193828a94245ca294040609 0 (by decide +kernel) 91
private theorem h57 : ¬Fits 91 0x6cfffffffffffffffffff20 0xff000000000000000000000 0x92400000000000000000092 0x81000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 91 0x6efffffffffffffffffff20 0xff000000000000000000000 0x92400000000000000000092 0x81000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 91 0x6efffffffffffffffffff20 0xff000000000000000000000 0x90000000000000000000090 0x83040000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x5a2d613229d69720a4c8f2a6488b303d6111c94b91305c88e1aa0a8d305070c5068a17404c80b485489b523c71b3038c2a1a3058848610135a5c81a5850c123214725282cc25584468a 0 (by decide +kernel) 91
private theorem h60 : ¬Fits 91 0x6efffffffffffffffffff60 0xff000000000000000000000 0x90000000000000000000090 0x81000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 91 0x6ffffffffffffffffffff60 0xff000000000000000000000 0x90000000000000000000000 0x81000000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h62 : ¬Fits 91 0x6ffffffffffffffffffffe0 0xff000000000000000000000 0x90000000000000000000000 0x80000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 91 0x6efffffffffffffffffff40 0xf7ef0000000000000000000 0x99000000000000000000000 0x80000000000000000000088 := by
  exact walk_sound 83 _ _ _ _ 0x52507973a2c619322cda81a405252a40d2d1a30c2b1c9968c162131c1e64c8b1858d10305c58840a080a1a8c991325458a2674aa8222c4273244b282034e98507878944507243a3d21928411131a28d983a688944a44d23309568a1a25015206cc8d1c5cc944448888329d6912c8549a102539c285941320692944a54e0f5060606 0 (by decide +kernel) 91
private theorem h64 : ¬Fits 91 0x6efffffffffffffffffff40 0xf1e00000000000000000000 0x9dc80000000000000000000 0x80000000000000000000088 := by
  exact walk_sound 83 _ _ _ _ 0x64a16166538d1c413954864b963448794566481c4a5490842449903a2cc952820e0d36507a24644ea32820609 0 (by decide +kernel) 91
private theorem h65 : ¬Fits 91 0x6effffffffffffffffffb40 0xf1fc7800000000000000000 0x99000000000000000000000 0x8400000000000000000008c := by
  exact walk_sound 82 _ _ _ _ 0x293e38f1e104918f1230d182064614543d42d122c30b28acd0e3a68d1c1618d1c0c7088f1620fa130310ad1ca098d 0 (by decide +kernel) 91
private theorem h66 : ¬Fits 91 0x6effffffffffffffffffb40 0xf1e00000000000000000000 0x99264000000000000000000 0x8400000000000000000008c := by
  exact walk_sound 82 _ _ _ _ 0x526c8162e344183c30c2522345a6347441d484460d32b0f9548609172e2058e2674699282c71a2c40b252220609 0 (by decide +kernel) 91
private theorem h67 : ¬Fits 91 0x6effffffffffffffffffb40 0xf1e00000000000000000000 0x99000000000000000000000 0x8421000000000000000008c := by
  exact walk_sound 82 _ _ _ _ 0x5258c89585860f506469a58606093e5481a1e2d49718548961834b9718552931c25418245cf0e16a0e9b543868c10a4e90307460b2c6461554407095a4889e262469c243542d182c406 0 (by decide +kernel) 91
private theorem h68 : ¬Fits 91 0x6efffffffffffffffffff40 0xf1e00000000000000000000 0x99000000000000000000000 0x8400000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 91 0x6efffffffffffffffffff60 0xf1e00000000000000000000 0x99000000000000000000000 0x80000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 91 0x6ffffffffffffffffffff60 0xf1e00000000000000000000 0x99000000000000000000000 0x80000000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 91 0x6ffffffffffffffffffff60 0xf0000000000000000000000 0x99320000000000000000000 0x80000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x1b4e6c7233044a9210708903648daa242049b2c54e0f36b559310656ab24a4f8e2c784091440811429d213244151f3864c1120913aa52615ac5a80b985828c945a58aa52480921323448834b54a8586c69b5454c0a4e5558a52ac5080a6901a20511ab1460e261a3070b 0 (by decide +kernel) 91
private theorem h72 : ¬Fits 91 0x6efffffffffffffffffff40 0xf00000000000000000000f0 0x9dc80000000000000000000 0x81000000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0xb1013222cf1830355181e60a1014314192440d1a443860b104cc143634a8f146cc0a34ac68c168c994506451c2a987882e9469814985ad363cda91440e2d1c4918f4e345081824c2d3e3891932246994030c2b203c4183a4d6192e48b253230c9b1034c9b105918f1a38586 0 (by decide +kernel) 91
private theorem h73 : ¬Fits 91 0x6efffffffffffffffffff40 0xf00000000000000000000f0 0x99000000000000000000000 0x85080000000000000000008 := by
  exact walk_sound 83 _ _ _ _ 0x2b3094910287d5132c5122b3428c2c28247ab304479a322069a2c20c22244049c54a8b931ca888f506880950448132c3879f2838f241e2848816acf172020a201e5452c3634bab203d38b3c64e0b3c38f931620ea95634b211ca05891478b8b269092c1434606 0 (by decide +kernel) 91
private theorem h74 : ¬Fits 91 0x6efffffffffffffffffff60 0xf00000000000000000000f0 0x99000000000000000000000 0x81000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 91 0x6ffffffffffffffffffff60 0xf0000000000000000000000 0x99000000000000000000000 0x81000000000000000000008 := by
  apply split (p:=84) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h76 : ¬Fits 91 0x6ffffffffffffffffffffe0 0xf0000000000000000000000 0x99000000000000000000000 0x80000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 91 0x6fffffffffffffffffffec0 0xf7f78000000000000000000 0x90000000000000000000000 0x88000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0xb262c40b2c26814120e309991c70a9226607a85a3838b58708173038598302cda91e2460b2c88897563c6193430ca444344863450c962e596941a7c38652b4a8a 0 (by decide +kernel) 91
private theorem h78 : ¬Fits 91 0x6f7fffffffffffffffffe40 0xf7ef0000000000000000000 0x90900000000000000000000 0x88000000000000000000118 := by
  exact walk_sound 82 _ _ _ _ 0xa8c0f1290d1a186168d122cb171a6968c127cda7322c52c566c7ac2050a1422304983030da52234521284531d127492d1e28f98483851c4c54586 0 (by decide +kernel) 91
private theorem h79 : ¬Fits 91 0x6f7fffffffffffffffffe40 0xf7800000000000000000000 0x91b12000000000000000000 0x88000000000000000000118 := by
  exact walk_sound 82 _ _ _ _ 0x13142060d8c1c50d9136a080b4a18d991c6930f1654d10309c60d4a6c309525081d223831f583c59f4e38f17385162b3a2cd9b381848d586872c165c7a028304983a34b25243830a 0 (by decide +kernel) 91
private theorem h80 : ¬Fits 91 0x6f7fffffffffffffffffe40 0xf7800000000000000000000 0x90900000000000000000000 0x8910000000000000000011a := by
  exact walk_sound 82 _ _ _ _ 0x913ac287868b4c5c92052486094c4889d32447183438daa1a3058a52a8c903864696504048c345c8944c4871c1a5462c1624506 0 (by decide +kernel) 91
private theorem h81 : ¬Fits 91 0x6f7fffffffffffffffffec0 0xf7800000000000000000000 0x90900000000000000000000 0x88000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 91 0x6fffffffffffffffffffec0 0xf7800000000000000000000 0x90900000000000000000000 0x88000000000000000000008 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 91 0x6f7fffffffffffffffffe40 0xf7ef0000000000000000000 0x90000000000000000000120 0x88880000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0x513971e58b901c80911382cd113c4870a0c60c8a329488d305890b565c609 0 (by decide +kernel) 91
private theorem h84 : ¬Fits 91 0x6f7fffffffffffffffffe40 0xf7800000000000000000000 0x91200000000000000000122 0x88880000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0xa549b32546914e60796584070a5060814563c7163c30ca6223c589526c59b3228718362cf271c286183438ea81e2cca72234ba7182c5162e2cca720344ad2a2cc972038b151c6568e1628bad1c754902c712a01430486 0 (by decide +kernel) 91
private theorem h85 : ¬Fits 91 0x6f7fffffffffffffffffe40 0xf7800000000000000000000 0x90000000000000000000120 0x89991000000000000000008 := by
  exact walk_sound 82 _ _ _ _ 0xe1852b13212668797303480f566cc0b1ab4c0e2ca090b14a4d8e3c6468b34607174e4848a0c94d10285470a506cf24264048c 0 (by decide +kernel) 91
private theorem h86 : ¬Fits 91 0x6f7fffffffffffffffffec0 0xf7800000000000000000000 0x90000000000000000000120 0x88880000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 91 0x6fffffffffffffffffffec0 0xf7800000000000000000000 0x90000000000000000000000 0x88880000000000000000008 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h88 : ¬Fits 91 0x6ffffffffffffffffffffc0 0xf7800000000000000000000 0x90000000000000000000000 0x88000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 91 0x6fffffffffffffffffffec0 0xf0f00000000000000000000 0x94800000000000000000000 0x88000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x2c4638a1a12a0a911a88c0e567078a4e4481c363ce9e186148e1a285a93248b9a1a30c16186548f1a2d69b20a090c265c69b2e245a0249cb0f141d42d34344a1283cd8e14a8d12343909214303ac363cba62238d8f424461c503850716a4991367048c2c6c6191a586090e68b91303c6892ea078c14b159a2264b9134b45071860d0a2aa07093240b121a713aa3e44586 0 (by decide +kernel) 91
private theorem h90 : ¬Fits 91 0x6fffffffffffffffffffec0 0xf0000000000000000000000 0x94948000000000000000000 0x88000000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x4ad303cc97143899c20655ad142c6152a5d5a92c68a185a70819301c5ac2a4ce0638a490714589923028d931c187a8266d690181c48d 0 (by decide +kernel) 91
private theorem h91 : ¬Fits 91 0x6fffffffffffffffffffec0 0xf0000000000000000000000 0x94800000000000000000000 0x88880000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x2b2c409972a3ca223044e8c346480952a4d911a48c0b4e5088c14b0b8d2c6080c403c8991c68a9b243448a0cacb8d2c6890e24a8c902c7c715583848a0c91596368880f2c5481344404913e495891418587 0 (by decide +kernel) 91
private theorem h92 : ¬Fits 91 0x6ffffffffffffffffffffc0 0xf0000000000000000000000 0x94800000000000000000000 0x88000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 91 0x6ffffffffffffffffffff80 0xf3c00000000000000000000 0x90000000000000000000000 0x8c400000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x8541a426550e343099b185cd0e0e211962274b08143549b1a40b1a10309981e78b8c10295182660b0a1868b8d309478a101d5aa3c40d8d5a3878b30a4c923864c0e1a5ce8e2eac80d109cb922eb480d2e6459c523c608345c71f52385ac387140b1a84ba730305183620ca7202cb1e1860b0c147141214b4688324cba43838389 0 (by decide +kernel) 91
private theorem h94 : ¬Fits 91 0x6ffffffffffffffffffff80 0xf0000000000000000000000 0x92400000000000000000000 0x8c400000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x565cb924c5869e1c4ce9822705932844ca61c2c509587879d26987091aac714269478c32b548e12284194e607172c3c522304cd89349c80c16786943630d1f583c59c5858e0c2a24407 0 (by decide +kernel) 91
private theorem h95 : ¬Fits 91 0x6ffffffffffffffffffff80 0xf0000000000000000000000 0x90000000000000000000000 0x8e710000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x2a5654d162654c282e3529c1cacc8a2e74a8f16a0c8f5a5c98f3a1c5183c3cc115a4038918acc9f388479242305953844e98182c51f2648f8f3230d141e28d171c60d271a303895a88c0e127489036385943434b131c3c5233048c151c2cc961a5118f1630388 0 (by decide +kernel) 91
private theorem h96 : ¬Fits 91 0x6ffffffffffffffffffffc0 0xf0000000000000000000000 0x90000000000000000000000 0x8c400000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 91 0x6ffffffffffffffffffffe0 0xf0000000000000000000000 0x90000000000000000000000 0x88000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 91 0x6fffffffffffffffffffff0 0xf0000000000000000000000 0x90000000000000000000000 0x80000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 91 0x7fffffffffffffffffffff0 0xf0000000000000000000000 0x90000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h98
private theorem h100 : ¬Fits 91 0x7fffffffffffffffffffff8 0xf0000000000000000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h101 : ¬Fits 91 0x7fffffffffffffffffffbc0 0xdffffb00000000000000000 0xa0000000000000000000000 0x80000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xb8d524c7252645210228cda83a4cd2b54249135474f254e8d0291e3482816584a5468529c26911284084f14 0 (by decide +kernel) 91
private theorem h102 : ¬Fits 91 0x7fffffffffffffffffffbc0 0xdfec0000000000000000000 0xa0280000000000000000000 0x80000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x362c493165538d122069c4c2441f383d2914e2cc9c202499a22b0c0e4864d09324d30f1220d9a12a868b3e48b175a385975a484973234c9c1aac906325491d28a498934a8918564449d3e7489c524c38c 0 (by decide +kernel) 91
private theorem h103 : ¬Fits 91 0x7fffffffffffffffffffbc0 0xdfec0000000000000000000 0xa0000000000000000000000 0x80200000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xd9e122d2ab382c4a7327892a321c9a11e34dac5a5cd163e515961c308a136587273a70b122258c154e48806466099a2a483954ca89894cacc07306880f2c9479b5850d0e2698d871a5499b404cd18123168e5858588 0 (by decide +kernel) 91
private theorem h104 : ¬Fits 91 0x7ffffffffffffffffffffc0 0xdfec0000000000000000000 0xa0000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 91 0x7afffffffffffffffffff40 0xddbb0000000000000000000 0xa5000000000000000000000 0x800000000000000000000a0 := by
  exact walk_sound 83 _ _ _ _ 0x14981e70f0a1a64e0b32a468a18b09922ab480f32486ad1c304a1225499b12656ac16410102468d8b127109c28286163a6569a1a18727363cb192230f11246469a30a468f1474814407c60932b488e347088f52584944460d8b0c74916429491426a4c1c4468688 0 (by decide +kernel) 91
private theorem h106 : ¬Fits 91 0x7afffffffffffffffffff40 0xdd800000000000000000000 0xa54a0000000000000000000 0x800000000000000000000a0 := by
  exact walk_sound 83 _ _ _ _ 0x282e2ca18183489b165d412202939a1a612111e615102e9c68b142559b32287262a44a2c1e34599185ce0f28a46ad1838486425099d2e2869f3030e2a1c285954c5899d4c50e283234c1c16307062c7871a523479b3461028585cc15205559a226851a2c3470942808293a34b9a2041112182d197204d2111c710291c30488 0 (by decide +kernel) 91
private theorem h107 : ¬Fits 91 0x7afffffffffffffffffffc0 0xdd800000000000000000000 0xa5000000000000000000000 0x800000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h108 : ¬Fits 91 0x7efffffffffffffffffffc0 0xdd800000000000000000000 0xa5000000000000000000000 0x80000000000000000000080 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 91 0x7ffffffffffffffffffffc0 0xdd800000000000000000000 0xa5000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 91 0x7bffffffffffffffffffec0 0xdddd8000000000000000000 0xa0000000000000000000028 0x84000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x141620a0d93145c61434649074664c8c32b080e1264a865670d071868a8e249ca861460e872ab098c3a4cc0a2e9ca861a48d9732509ac30a562958a8b0b 0 (by decide +kernel) 91
private theorem h111 : ¬Fits 91 0x7bffffffffffffffffffec0 0xdd800000000000000000000 0xa0a00000000000000000028 0x84000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x141d5268a272c2cd2c1a39498205ca8e182931d205ca901e54c8b28ac88f148478b1c5ce0b146d393181962a343c718225c78a305c71a4c585062e98f191665219166560e0c30c9a562c79f32a0c0c1298c11365550b1238c182c98c271238614303cd2b20352132498696322471f244cdac1a38612506c6952a3849d36b088c14b0e8e30647892e8cb193a5078c3e389973224b2c16a848f406cb144a4479e466cda13030507 0 (by decide +kernel) 91
private theorem h112 : ¬Fits 91 0x7bffffffffffffffffffec0 0xdd800000000000000000000 0xa0000000000000000000028 0x84840000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x595ad56b13232498e8d305879156aca1118a098e4e6880a5260798264051f504c6074250895244051d26b088c1690a8d346838e46607934840889306899736b06283234586 0 (by decide +kernel) 91
private theorem h113 : ¬Fits 91 0x7bfffffffffffffffffffc0 0xdd800000000000000000000 0xa0000000000000000000028 0x84000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h110
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact h112
private theorem h114 : ¬Fits 91 0x7ffffffffffffffffffffc0 0xdd800000000000000000000 0xa0000000000000000000000 0x84000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h113
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h115 : ¬Fits 91 0x7ffffffffffffffffffffe0 0xdd800000000000000000000 0xa0000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h104
  · intro e0 bit; exact h109
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 91 0x75fffffffffffffffffff20 0xdbf6c000000000000000000 0xaa000000000000000000000 0x80000000000000000000050 := by
  exact walk_sound 83 _ _ _ _ 0x355192060d0d40b060a105cd0c2e9c60e128c8932e28aaa2440c2b226cbab14216131214ba028796133c34c1e3a614ac1a44c953074e0c426940e20453ab3850b1b429c8a250b490b 0 (by decide +kernel) 91
private theorem h117 : ¬Fits 91 0x75fffffffffffffffffff20 0xdb600000000000000000000 0xab540000000000000000000 0x80000000000000000000050 := by
  exact walk_sound 83 _ _ _ _ 0x4e4499b1e6150f1898c1236b088c546c79a543c6051074692369c78c3464da45aad5ac3240e293644c10365878b1494a8f28a4793565540c502c41a22b080f3460d291628689 0 (by decide +kernel) 91
private theorem h118 : ¬Fits 91 0x75fffffffffffffffffff20 0xdb600000000000000000000 0xaa000000000000000000000 0x81000000000000000000050 := by
  exact walk_sound 83 _ _ _ _ 0x14ad3230e944e546942e48790303cf93242c5282e30a8f2a2c7182a38fa91c2c5292c44b96222951b287490e1624b9916587111e6d68f1a5d60c162520e282959b1e84e14424068b3670c0f328559b18284185870b0d366860f305c69a583051d38ac68916a52131e28e9b2e4058918647ab1a2c9ac1aac50c1c5108f2ab098c325cd0a362560b1a68dac4040405 0 (by decide +kernel) 91
private theorem h119 : ¬Fits 91 0x75fffffffffffffffffffa0 0xdb600000000000000000000 0xaa000000000000000000000 0x80000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 91 0x77fffffffffffffffffffa0 0xdb600000000000000000000 0xaa000000000000000000000 0x80000000000000000000010 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 91 0x77ffffffffffffffffffea0 0xd8d80000000000000000000 0xaaa80000000000000000000 0x80000000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x11972a6558d1614ba62894d982e6078b46807a74a750142678b141424e13424859a563851754342965039685141cb9c1e8079e2a345994050b11524cca52e2848c 0 (by decide +kernel) 91
private theorem h122 : ¬Fits 91 0x77ffffffffffffffffffea0 0xd8000000000000000000000 0xaaaaa800000000000000000 0x80000000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x24244c9181660c0d1260c8f3cac78d181c8894644d973a8cc891e9c8ab2e84c0b227cba23cac29b301c893542ce9c12a05934a44a10 0 (by decide +kernel) 91
private theorem h123 : ¬Fits 91 0x77ffffffffffffffffffea0 0xd8000000000000000000000 0xaaa80000000000000000000 0x80800000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x2c486470b5a6069e382c6221e48e0a3858e111638496506081c30445891450d8b38585893cac5ab122860730a4d0e4064d0e1270e0a32a858e1890e1336a8a0c38a8da03e3ca2a3a2479c1e809891640385 0 (by decide +kernel) 91
private theorem h124 : ¬Fits 91 0x77fffffffffffffffffffa0 0xd8000000000000000000000 0xaaa80000000000000000000 0x80000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h121
  · intro e0 bit; exact h122
  · intro e0 e1 bit; exact h123
private theorem h125 : ¬Fits 91 0x75fffffffffffffffffff00 0xd9b0000000000000000006c 0xaf500000000000000000000 0x82000000000000000000010 := by
  exact walk_sound 82 _ _ _ _ 0x46349981864a11125cc8c2a9088830a561b326c48f565078e3a20eac1c3050a2a786191e9890a1a88b0d3440d1b145d10f1820b9b14655111078c98186cb2a343448b 0 (by decide +kernel) 91
private theorem h126 : ¬Fits 91 0x75fffffffffffffffffff00 0xd800000000000000000006c 0xaf5ea000000000000000000 0x82000000000000000000010 := by
  exact walk_sound 82 _ _ _ _ 0x5959b1e70d0b1a5ce0a2ea888e1048d99262479e567ce2b3644a971e206ab3840d9934344ac3244b2d1c24e2a242050c 0 (by decide +kernel) 91
private theorem h127 : ¬Fits 91 0x75fffffffffffffffffff00 0xd800000000000000000006c 0xaf500000000000000000000 0x83040000000000000000010 := by
  exact walk_sound 82 _ _ _ _ 0x159e1e645953c4491b1a54d101484a123438e8b365470a105951d1c747a2202c5192e28aa41eb450d1890c8d2c28b9d2075491147cc0c324d2971a20589 0 (by decide +kernel) 91
private theorem h128 : ¬Fits 91 0x75fffffffffffffffffff80 0xd800000000000000000006c 0xaf500000000000000000000 0x82000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h127
private theorem h129 : ¬Fits 91 0x75fffffffffffffffffff80 0xd800000000000000000006c 0xaa000000000000000000000 0x86100000000000000000010 := by
  exact walk_sound 83 _ _ _ _ 0x151e2464c2b363ce94564440b5448d8e2c5890818b4f0f424481a383842c2648e1a20794ad1e205295a5878d5a4879934405a3204cd9c1e6961014204aa3034b961e305972a40da624305212840d92223169b1c70a0d126881d2434caa347458a10b551714a8a8f1a60b8d384899d1a20f0f2858c0c1a58d8a28b090c102d51e1a74a0f1c58a0d4a7ce9710292ac222c487 0 (by decide +kernel) 91
private theorem h130 : ¬Fits 91 0x75fffffffffffffffffffa0 0xd800000000000000000006c 0xaa000000000000000000000 0x82000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h128
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 91 0x77fffffffffffffffffffa0 0xd8000000000000000000000 0xaa000000000000000000000 0x82000000000000000000010 := by
  apply split (p:=85) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h132 : ¬Fits 91 0x77fffffffffffffffffffe0 0xd8000000000000000000000 0xaa000000000000000000000 0x80000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h131
private theorem h133 : ¬Fits 91 0x7ffffffffffffffffffffe0 0xd8000000000000000000000 0xaa000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h132
private theorem h134 : ¬Fits 91 0x77fffffffffffffffffff80 0xdffb0000000000000000000 0xa0000000000000000000014 0x88000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x2254fab1a54e21384072d3668f9a385080c3ab16a93e3890f3068a192ca080f387562d1c3041922a94ad325918f42509082e64c1b2848715266139a369481e2838d9920b4c233e711161030a995a54c1d5074b122638f971030b1b1839092202cc9e1e94c1c3a80a0a 0 (by decide +kernel) 91
private theorem h135 : ¬Fits 91 0x77fffffffffffffffffff80 0xdec00000000000000000000 0xa2800000000000000000014 0x88000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x98c903060a0b32583944c40618301c72a1a2c4a52e605965438c261e2c495386c8ac56550183eb15974848ea9345061b58ad49142709254668d8c5a3880a504c89e1a54b1226aca0a1ca4e1230ac80c3eac72c563458750708981670a0e18a0c152e9488d0e74c9a2250e0a3e8cb252030a933464e143a68b10149d2962650c1b3838488 0 (by decide +kernel) 91
private theorem h136 : ¬Fits 91 0x75ffffffffffffffffffd80 0xdeef6000000000000000000 0xa0000000000000000000054 0x8a200000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x7c6a35645112326cf0c2684e1b147c90c205499a2e48c1f345090c467cc1d3248a164268508 0 (by decide +kernel) 91
private theorem h137 : ¬Fits 91 0x75ffffffffffffffffffd80 0xdec00000000000000000000 0xa0500000000000000000054 0x8a200000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x4aa96a732443a72e3561b1e5c71a1a2d3191a68c901e60d0d38a070b0e81390162949a165cb8b1e7852c2234a9f1a5950b1860a0b5060e0b1e283aa3444d961634d1e1e555121828dab1c5d3922c8539f142c388 0 (by decide +kernel) 91
private theorem h138 : ¬Fits 91 0x75ffffffffffffffffffd80 0xdec00000000000000000000 0xa0000000000000000000054 0x8a651000000000000000000 := by
  exact walk_sound 82 _ _ _ _ 0x54a4d0d28448124e34b8a5a6880c4a44a1552387884a54918504870b30a0d8d346480b3a3cb113828ba8222c407 0 (by decide +kernel) 91
private theorem h139 : ¬Fits 91 0x75fffffffffffffffffff80 0xdec00000000000000000000 0xa0000000000000000000054 0x8a200000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h136
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 91 0x77fffffffffffffffffff80 0xdec00000000000000000000 0xa0000000000000000000014 0x8a200000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h139
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h141 : ¬Fits 91 0x77fffffffffffffffffffc0 0xdec00000000000000000000 0xa0000000000000000000014 0x88000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact h135
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 91 0x76fffffffffffffffffff00 0xdbf6c000000000000000000 0xa5000000000000000000014 0x88000000000000000000088 := by
  exact walk_sound 82 _ _ _ _ 0x15181c54c8a1660d8e22a498b1854e8c3a9498a2e5052d1a2c417546071c34345ac347059a564060a286841f4c4078b403c8aa2638d1d4084909 0 (by decide +kernel) 91
private theorem h143 : ¬Fits 91 0x76fffffffffffffffffff00 0xd9b00000000000000000000 0xa7940000000000000000014 0x88000000000000000000088 := by
  exact walk_sound 82 _ _ _ _ 0x3c6cf99306c81236385212444d0c3a7160f142d21a2690f91483c48c2ea0689323ce131c64d2a1a28588 0 (by decide +kernel) 91
private theorem h144 : ¬Fits 91 0x76fffffffffffffffffff00 0xd9b00000000000000000000 0xa5000000000000000000014 0x8a20000000000000000008a := by
  exact walk_sound 82 _ _ _ _ 0x1494382cd1128709a63638c9a1a2c4a92e3caab2030b9d186d490162452d2c44c9d1834c961a6560f1624d0c3240c941c6488e125cb293c3c508 0 (by decide +kernel) 91
private theorem h145 : ¬Fits 91 0x76fffffffffffffffffff40 0xd9b00000000000000000000 0xa5000000000000000000014 0x88000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h142
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 91 0x77fffffffffffffffffff40 0xd9b00000000000000000000 0xa5000000000000000000014 0x88000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 91 0x77fffffffffffffffffff40 0xd8000000000000000000000 0xa54a0000000000000000014 0x88000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0xa4d0e565499d362869e2a4cd18202ca1f1c4559216283133c44a9b2c385192a3552856b460b12688933638b1c16515901418d1b3218e96562860d2c449a9545d095205139a2e28b171630b9524615900c3449554852ad286878b2e646954e4458c4c6471a302869d2a453ac1c30488 0 (by decide +kernel) 91
private theorem h148 : ¬Fits 91 0x77fffffffffffffffffff40 0xd8000000000000000000000 0xa5000000000000000000014 0x89100000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0xa8e9940a909134ac68c1aa4e0c326448b20a8d10386460b306081c3ca880c10254ab26445aa224ca2720247292640c1a1c30f2b222440a5698a0d343129a187468b4040893564872b3454e921c245211850e8f36551101a24e923a447185444a991628406 0 (by decide +kernel) 91
private theorem h149 : ¬Fits 91 0x77fffffffffffffffffffc0 0xd8000000000000000000000 0xa5000000000000000000014 0x88000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h146
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 91 0x77ffffffffffffffffffdc0 0xd86c0000000000000000000 0xa0000000000000000000014 0x8c400000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0xb4b8b2c6c88d4e6c79b3034588385cb91345082a1c3051d204cb15243ce99206d20f142d3961e687273e5538f1a2cd9b186d49016748994e5030a34415121a64d8b32b060a4e88e213e3c407 0 (by decide +kernel) 91
private theorem h151 : ¬Fits 91 0x77ffffffffffffffffffdc0 0xd8000000000000000000000 0xa0500000000000000000014 0x8c400000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x16aa2e443aa32405aa3044b0b2c3478a565891e266c90e1a60e0c32b478e0e2151d2074c0e1a98d0e30b058c34ac715404058a0e646981850d29202d59d16a8b9718503a9585480b3268c8d1c28406 0 (by decide +kernel) 91
private theorem h152 : ¬Fits 91 0x77ffffffffffffffffffdc0 0xd8000000000000000000000 0xa0000000000000000000014 0x8c462000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0xf2d2e2d40c3460f88386d39d1e6cd0c1a6ce1a1464aaa1a2860b3c5081c1e78ea3164060e 0 (by decide +kernel) 91
private theorem h153 : ¬Fits 91 0x77fffffffffffffffffffc0 0xd8000000000000000000000 0xa0000000000000000000014 0x8c400000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h151
  · intro e0 e1 bit; exact h152
private theorem h154 : ¬Fits 91 0x77fffffffffffffffffffe0 0xd8000000000000000000000 0xa0000000000000000000014 0x88000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 91 0x7ffffffffffffffffffffe0 0xd8000000000000000000000 0xa0000000000000000000000 0x88000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h154
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h156 : ¬Fits 91 0x7fffffffffffffffffffff0 0xd8000000000000000000000 0xa0000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact h133
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 91 0x7bfffffffffffffffffff10 0xc79e3000000000000000000 0xb4000000000000000000000 0x80000000000000000000020 := by
  exact walk_sound 84 _ _ _ _ 0x164e7099640a888e226cc2a2848b113698c891074d8d30789a15048f9c52b468e2aa8a182e2948c1260d2a26a0b9e447070b 0 (by decide +kernel) 91
private theorem h158 : ¬Fits 91 0x7bfffffffffffffffffff10 0xc7180000000000000000000 0xb5680000000000000000000 0x80000000000000000000020 := by
  exact walk_sound 84 _ _ _ _ 0x329081a5835604325cc0d16212a51e90e164658b8b4a80a1e305450944b0a8e1c80a0f1010c984034e25262cd0f385868f4c4cd23302848c 0 (by decide +kernel) 91
private theorem h159 : ¬Fits 91 0x7bfffffffffffffffffff10 0xc7180000000000000000000 0xb4000000000000000000000 0x81000000000000000000020 := by
  exact walk_sound 84 _ _ _ _ 0xa14aa263c62a204d51c1a295912470e8d2644918544068a12a0c903ca870f567079e2634b9b567058910a8f0e567061e30608882a747194a3868b5854f8f403889552288082e5c7962e2958e1631112207451c2c8488a1668c1a22689912a7890b1070eab3434484 0 (by decide +kernel) 91
private theorem h160 : ¬Fits 91 0x7bfffffffffffffffffff90 0xc7180000000000000000000 0xb4000000000000000000000 0x80000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h157
  · intro e0 bit; exact h158
  · intro e0 e1 bit; exact h159
private theorem h161 : ¬Fits 91 0x79ffffffffffffffffffe90 0xc6c60000000000000000000 0xb6d00000000000000000000 0x80000000000000000000060 := by
  exact walk_sound 83 _ _ _ _ 0x581161a1a2931b1a64d111658b97443ca0e5644a1a1e9cc902e343ac203cb141c30f17241c5123a3cda42634cad186550d0e88d112e816ab543c589 0 (by decide +kernel) 91
private theorem h162 : ¬Fits 91 0x79ffffffffffffffffffe90 0xc6000000000000000000000 0xb6f6d000000000000000000 0x80000000000000000000060 := by
  exact walk_sound 83 _ _ _ _ 0x141c2454d0f1c58c0a366098b0e5cd9d543879e5498c170e30b1c168141018545a63a8942d58a969d2e44b2a4238c174e3898d 0 (by decide +kernel) 91
private theorem h163 : ¬Fits 91 0x79ffffffffffffffffffe90 0xc6000000000000000000000 0xb6d00000000000000000000 0x80800000000000000000060 := by
  exact walk_sound 83 _ _ _ _ 0xad51336305aa2c3cb991a3822b546c59830306a748686243444e0b305928d16302093a34a1824a8e8b34a060e0858e0d2ea878e126558d162949b1638e912c7859d583421f583448c4458e0f50a95992c44a2a243cc131a40a951a6558f182c507 0 (by decide +kernel) 91
private theorem h164 : ¬Fits 91 0x79fffffffffffffffffff90 0xc6000000000000000000000 0xb6d00000000000000000000 0x80000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h161
  · intro e0 bit; exact h162
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 91 0x7bfffffffffffffffffff90 0xc6000000000000000000000 0xb6d00000000000000000000 0x80000000000000000000020 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h164
private theorem h166 : ¬Fits 91 0x79fffffffffffffffffff00 0xcffcc000000000000000000 0xb400000000000000000005a 0x82000000000000000000020 := by
  exact walk_sound 82 _ _ _ _ 0x149e2268e891474e1b283c49b4e3c40c485c81e343c6ab34456921e756901028bad2cb0a0a2ea860e4eb490b 0 (by decide +kernel) 91
private theorem h167 : ¬Fits 91 0x79fffffffffffffffffff00 0xce600000000000000000000 0xb568000000000000000005a 0x82000000000000000000020 := by
  exact walk_sound 82 _ _ _ _ 0x163c2d1272234a2b405ce0d2c7078c52b0d0c5670a21202c6893a48a1730306953244b241e344263250b0b34605882660eac283048a 0 (by decide +kernel) 91
private theorem h168 : ¬Fits 91 0x79fffffffffffffffffff00 0xce600000000000000000000 0xb400000000000000000005a 0x83040000000000000000020 := by
  exact walk_sound 82 _ _ _ _ 0x5090c0b2e3d4992264b0c12acb8b32306aa303cd1d222cb941e6960c162551222acd8b364cf12163050b2a7861858307171479218166920d18b050958a8c8f2a60619503c48a365d68e1878d281a28588 0 (by decide +kernel) 91
private theorem h169 : ¬Fits 91 0x79fffffffffffffffffff80 0xce600000000000000000000 0xb400000000000000000005a 0x82000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h166
  · intro e0 bit; exact h167
  · intro e0 e1 bit; exact h168
private theorem h170 : ¬Fits 91 0x79fffffffffffffffffff80 0xc6000000000000000000000 0xb400000000000000000005a 0x8a200000000000000000022 := by
  exact walk_sound 83 _ _ _ _ 0x28a94ac54747aa323c6ad2648c142420e9d0e5d6081235199207cb911674990243c48e4e646132248c19182071a2248c1038b470c0e8c9112e585872c48f911a210281a64bab3c40c19303c40e12a0d0e2c607144c4048c54645962e3861b22ac789107c693386c71d2aa880d1254f0f325882d282038a 0 (by decide +kernel) 91
private theorem h171 : ¬Fits 91 0x79fffffffffffffffffff90 0xc6000000000000000000000 0xb400000000000000000005a 0x82000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h169
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h170
private theorem h172 : ¬Fits 91 0x7bfffffffffffffffffff90 0xc6000000000000000000000 0xb4000000000000000000000 0x82000000000000000000020 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h173 : ¬Fits 91 0x7bfffffffffffffffffffd0 0xc6000000000000000000000 0xb4000000000000000000000 0x80000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h160
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 91 0x7ffffffffffffffffffffd0 0xc6000000000000000000000 0xb4000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h173
private theorem h175 : ¬Fits 91 0x7ffffffffffffffffffff50 0xc1800000000000000000000 0xb5a00000000000000000000 0x80000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x293c394992410c131e2cd2846b490c366c9953878e9930647911298b181668fa91a30e24428142b5690e143658eac5a7059a344ceac3cb459214a4a8c2a5460d4e7069e322c7042c58598503068a4c54917165c7a5282c61a5a3c618542c68a56708964c5059d3ab4b0a08194931e98f0f467061944b15112064792368c7912a586aa1e4d61b26314272228488 0 (by decide +kernel) 91
private theorem h176 : ¬Fits 91 0x7ffffffffffffffffffff50 0xc0000000000000000000000 0xb5eb4000000000000000000 0x80000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x2a4e6d4945470c0b4c9cd04187ce9e3a3cb842480a152cb4a215895114284821120346a624948891248524282c82b365cb1d249519128a069f0ca892730515a23c84e9c32948264a64fad10a4d0c282c321504950a489cc21426109914254841024ba63cb4a2d224078e 0 (by decide +kernel) 91
private theorem h177 : ¬Fits 91 0x7efffffffffffffffffff10 0xc00000000000000000000c0 0xb7f68000000000000000000 0x81000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x163122d56788172c78b8e1e60b8e32515901e20c98224521e2c2c8983e90a133c2cc1732346122c5469a322c2181ab058c32a0b1c40648182238d13285cf90186542c1c34c17226d40e1a10509 0 (by decide +kernel) 91
private theorem h178 : ¬Fits 91 0x7efffffffffffffffffff10 0xc00000000000000000000c0 0xb5a00000000000000000000 0x83040000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x7129c2eb0b9f1ca4e90265c9081e4d29c20748ac203c4a11a4092b1644c1a245080e389d6091a30c181068c08126cd09563462c1a7538d104140812305a636353142a38d171265313182d48d1898ba92e30fad1c24d9a128960d162020a 0 (by decide +kernel) 91
private theorem h179 : ¬Fits 91 0x7efffffffffffffffffff50 0xc00000000000000000000c0 0xb5a00000000000000000000 0x81000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h177
  · intro e0 e1 bit; exact h178
private theorem h180 : ¬Fits 91 0x7ffffffffffffffffffff50 0xc0000000000000000000000 0xb5a00000000000000000000 0x81000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h181 : ¬Fits 91 0x7ffffffffffffffffffffd0 0xc0000000000000000000000 0xb5a00000000000000000000 0x80000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h175
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 91 0x7bfffffffffffffffffff80 0xc3000000000000000000030 0xbf400000000000000000000 0x84000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x10a4c8b586551a1630d97185950f146560c543840d3660d0c389c70d38a8d1e404c89b146968d163d0941e64a0c2068b8d3ab480c162462a326080d2e645174e4c58e5254d8d38416131439294224ca911680da924284172c2cbad1630c18187138f1a20f90244cd0c1eb0c143c4c40b363168e2c6060f3e4c42d1a28487 0 (by decide +kernel) 91
private theorem h183 : ¬Fits 91 0x7bfffffffffffffffffff80 0xc0000000000000000000030 0xbffd0000000000000000000 0x84000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x98a8e326838c1658d8c34a490d10b49113a34e982ea478e1260c97304cf1f4284e204a907914254814346849e34303943a891911820e1d5450caa3848d9620206ab3044b981a1d0960ea442d1a3058a 0 (by decide +kernel) 91
private theorem h184 : ¬Fits 91 0x7bfffffffffffffffffff80 0xc0000000000000000000030 0xbf400000000000000000000 0x86100000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x1d6185278911465c815284062a346858e505081430407871a8cd902c8450c2860919425050d106d5903234a93585072b3440d951e6d28d2e7058a4c60e0a5460610486499658445263234d2722385942a3cd272231395245898e185ca0e309878a1620aa0105940d1e695992c2d3171460d0a1a849192838ba822345ac3a30b9b186538f1a60c0c3ca471b5a2948f1620389 0 (by decide +kernel) 91
private theorem h185 : ¬Fits 91 0x7bfffffffffffffffffffc0 0xc0000000000000000000030 0xbf400000000000000000000 0x84000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h183
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 91 0x7bffffffffffffffffffdc0 0xc0600000000000000000030 0xb4000000000000000000000 0x8c400000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x5470a9a544c71b1e2142d3e38c1e1a6088d102c3a53444c292038d15463479630316ab1a1c40a566471c26ac88a186c62b2434d281c2859c1c50c8b362ce941e28b161870b0c1678c8a2a9c90c1054b8e34b452c2234386 0 (by decide +kernel) 91
private theorem h187 : ¬Fits 91 0x7bffffffffffffffffffdc0 0xc0000000000000000000030 0xb45a0000000000000000000 0x8c400000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x3941a1a7c61236385162e3cd96504060b445099d28546103a2962458706154a4d02d585890e50689953a2c31e1c70b0b0e28688 0 (by decide +kernel) 91
private theorem h188 : ¬Fits 91 0x7bffffffffffffffffffdc0 0xc0000000000000000000030 0xb4000000000000000000000 0x8c462000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x2a2698ea23c646192854d243a38f1d1e48f0e584460e5454c07166969518646143628a971e2cd15226520f161c40d 0 (by decide +kernel) 91
private theorem h189 : ¬Fits 91 0x7bfffffffffffffffffffc0 0xc0000000000000000000030 0xb4000000000000000000000 0x8c400000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact h187
  · intro e0 e1 bit; exact h188
private theorem h190 : ¬Fits 91 0x7bfffffffffffffffffffd0 0xc0000000000000000000030 0xb4000000000000000000000 0x84000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h185
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 91 0x7ffffffffffffffffffffd0 0xc0000000000000000000000 0xb4000000000000000000000 0x84000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact h190
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h192 : ¬Fits 91 0x7fffffffffffffffffffff0 0xc0000000000000000000000 0xb4000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h181
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 91 0x7ffffffffffffffffffff80 0xcf798000000000000000000 0xa0000000000000000000000 0x90000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x2d3640d961c3559c1e752111c20d17323ce113a5058838546a32e9100c141cc283834e181a306943840baa20383a5283cb1d201cda92228a97187569416212a2247120e226cc9d147168f1a74f1f5a80809 0 (by decide +kernel) 91
private theorem h194 : ¬Fits 91 0x7ffffffffffffffffffff80 0xce600000000000000000000 0xa2800000000000000000000 0x90000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x151c3451219246cd9312a4e8d34b480916a4a9130b470d3474597564068914b161a2070f0930a078c166d08b2ca870d385469b543449c3aa0c0c142129826615111c60a105a50b1024789113a30d915a4c6081448d10306450b32647145a3c50c1274a8e386849b34305193028ea2202c6a82c48c12182499c54385983224c8f3c4850c2460caa3434407 0 (by decide +kernel) 91
private theorem h195 : ¬Fits 91 0x7ffffffffffffffffffff80 0xce600000000000000000000 0xa0000000000000000000000 0x92400000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x80d9430690122238d0c146559b206479e2630589426481a283079c2830f25203858832a4e0e365cb0e102cb1c16692101a28b932e44b191e50dab4c3c60a5084e264040487 0 (by decide +kernel) 91
private theorem h196 : ¬Fits 91 0x7ffffffffffffffffffffc0 0xce600000000000000000000 0xa0000000000000000000000 0x90000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h193
  · intro e0 bit; exact h194
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 91 0x7bfffffffffffffffffff40 0xcd980000000000000000000 0xa5000000000000000000000 0x90000000000000000000024 := by
  exact walk_sound 84 _ _ _ _ 0x52a491016aca9314b0c8e30a490d18a489232b460e304869e543c60a3268695525061b38a4d0b0c254282a50c961c185952eb09981a2d39b1c58b101624c17125cc891c6d50f14314952268b0c12794ac222cb8e2e4461e54384864c6081954308a11864a0e2c5c92d504c688 0 (by decide +kernel) 91
private theorem h198 : ¬Fits 91 0x7bfffffffffffffffffff40 0xcc000000000000000000000 0xa54a0000000000000000000 0x90000000000000000000024 := by
  exact walk_sound 84 _ _ _ _ 0x14961c54b10106462d24406a63444e111a2969a388068f0c6c99f2228dab287c608169cd8f2e4c60d4070d0638a470d1454c941cb151330590952070b8a1a947913a34c0c3450786102ceaa247060e2c60f8c1c70a25221840a46509263820ca82228998246968e1818589 0 (by decide +kernel) 91
private theorem h199 : ¬Fits 91 0x7bfffffffffffffffffff40 0xcc000000000000000000000 0xa5000000000000000000000 0x91200000000000000000024 := by
  exact walk_sound 84 _ _ _ _ 0x547551528594972264e0a18a8d10585070858707272a3549922205aa363d59424490931a291182454a101874da91e2c42c3038c981e31499186cb1136a8808162532c24386ab283892b26246222844d8b32b080c1078614526c717243ca1c243841d52a8b0d402ca094e5881a2e2461c203d42c1634506 0 (by decide +kernel) 91
private theorem h200 : ¬Fits 91 0x7bfffffffffffffffffffc0 0xcc000000000000000000000 0xa5000000000000000000000 0x90000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h197
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 91 0x7ffffffffffffffffffffc0 0xcc000000000000000000000 0xa5000000000000000000000 0x90000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 91 0x7bffffffffffffffffffec0 0xcccc0000000000000000000 0xa0000000000000000000028 0x94800000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x5a6059a382c6ad2c3cd261c405145264899248480d145498f165d60c1c2439f2440d9d123cd9b5a4058f3640e1a1e35112285d38e201cd991e5d410165568b4e8d60c0e24c292a7caa4584d6295450506 0 (by decide +kernel) 91
private theorem h203 : ¬Fits 91 0x7bffffffffffffffffffec0 0xcc000000000000000000000 0xa0a00000000000000000028 0x94800000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x292c70dac383432a2648d8e56646155a4058612a4a933264497464430d3254e911c6148d2ea47090c2c52b3438c1b163151b1c74b8e0c6d611162569618451101c5cf0e2c2c9a52c44b9b12307ac323d59d1a68e890c2cd1816614891c30507 0 (by decide +kernel) 91
private theorem h204 : ¬Fits 91 0x7bffffffffffffffffffec0 0xcc000000000000000000000 0xa0000000000000000000028 0x94948000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x21149cbaa325c68c1c44a9928594191aacd133a587871898b1330987111284b103844f191c647a914246063aa8f0e526469a4c3c60a5a3c9191860a29203848b 0 (by decide +kernel) 91
private theorem h205 : ¬Fits 91 0x7bfffffffffffffffffffc0 0xcc000000000000000000000 0xa0000000000000000000028 0x94800000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h202
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 91 0x7ffffffffffffffffffffc0 0xcc000000000000000000000 0xa0000000000000000000000 0x94800000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h205
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h207 : ¬Fits 91 0x7ffffffffffffffffffffe0 0xcc000000000000000000000 0xa0000000000000000000000 0x90000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h201
  · intro e0 e1 bit; exact h206
private theorem h208 : ¬Fits 91 0x7dfffffffffffffffffff20 0xc3860000000000000000000 0xaa000000000000000000000 0x90000000000000000000048 := by
  exact walk_sound 84 _ _ _ _ 0x16981aac90f362462b3430c951824c9056447851490d0d2c5088e286c799524869b282968c36755170a245ab3238698383851a305c79922a4809168d59b1e5c69c24405163240e2d1c2c4851c54a8b2650896583828c3464514542c709426091b322459c347c80c1458d994c3c5164e44e8a5040688 0 (by decide +kernel) 91
private theorem h209 : ¬Fits 91 0x7dfffffffffffffffffff20 0xc3000000000000000000000 0xab540000000000000000000 0x90000000000000000000048 := by
  exact walk_sound 84 _ _ _ _ 0x4458693305459f2060d941a3c61d2048f8936ac60d229899b4e3c6174e64d05162899a2058d891864e89409c80d1450c985650e16405489c16695101838f981ea8c8f166cd10309488a18a0c1e1a7968a185cf96185452c1a2c488 0 (by decide +kernel) 91
private theorem h210 : ¬Fits 91 0x7dfffffffffffffffffff20 0xc3000000000000000000000 0xaa000000000000000000000 0x91200000000000000000048 := by
  exact walk_sound 84 _ _ _ _ 0x52a8b0d382ca991c4852a565c58c34a8b0e545c69a32346293644f931c2c4ab566090d4644815564470926689194e3c70b526c69728406133430b23282c52c2450a15223151c1eac68b12205aa525890a5844a1b1e315952464b8b18714901a24b2520945252e2cc1b1c314972264d0e1668e0c30a878b1294b112ea0a10365871a229890e305d51e1e28405 0 (by decide +kernel) 91
private theorem h211 : ¬Fits 91 0x7dfffffffffffffffffffa0 0xc3000000000000000000000 0xaa000000000000000000000 0x90000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h208
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact h210
private theorem h212 : ¬Fits 91 0x7ffffffffffffffffffffa0 0xc3000000000000000000000 0xaa000000000000000000000 0x90000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h211
private theorem h213 : ¬Fits 91 0x7ffffffffffffffffffff20 0xc1800000000000000000000 0xaaa80000000000000000000 0x90000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x4a40913362cc2b1e308993660d1f1c48d8a3a68c89163509c2068b8a1a6d69b126cb271c286084a606142a3c6973234ca720385263248f2d1a2cc8f3a445933e456881430485 0 (by decide +kernel) 91
private theorem h214 : ¬Fits 91 0x7ffffffffffffffffffff20 0xc0000000000000000000000 0xabfd5000000000000000000 0x90000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x1c3848b991640b152c28ea41e2c71d386cd105654996306d41726586922c549891a5099c304048d38449ac202050c 0 (by decide +kernel) 91
private theorem h215 : ¬Fits 91 0x7ffffffffffffffffffff20 0xc0000000000000000000000 0xaaa80000000000000000000 0x91200000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xdaa404888a1a58d0f18708923c38ba1523c60b3c4c91c1c74c9d2640618225471a4868c2d4aa891a1aa4c8d3a6c5880a3c509 0 (by decide +kernel) 91
private theorem h216 : ¬Fits 91 0x7ffffffffffffffffffffa0 0xc0000000000000000000000 0xaaa80000000000000000000 0x90000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h213
  · intro e0 bit; exact h214
  · intro e0 e1 bit; exact h215
private theorem h217 : ¬Fits 91 0x7dfffffffffffffffffff80 0xc0000000000000000000060 0xaf500000000000000000000 0x92400000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0xb215890c93168cb913a5088c12687143a3ce91564068a486881434345113834c9e2238596344d426348149a1e64b8f1644488 0 (by decide +kernel) 91
private theorem h218 : ¬Fits 91 0x7dfffffffffffffffffff80 0xc0000000000000000000060 0xaa000000000000000000000 0x96d20000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x42754122a6892c3840eaa243158a2e2d49d26314932460a911674f0b268490a0e246985438b8b306480d50688154a447094e64818564461e2a30ca31c3450750ad2ad545c69932285992c3882b363cd15584470c12ace8d246068a366118d202c999185948f1494d2b185568a1624388 0 (by decide +kernel) 91
private theorem h219 : ¬Fits 91 0x7dfffffffffffffffffffa0 0xc0000000000000000000060 0xaa000000000000000000000 0x92400000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h217
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 91 0x7ffffffffffffffffffffa0 0xc0000000000000000000000 0xaa000000000000000000000 0x92400000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact h219
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h221 : ¬Fits 91 0x7ffffffffffffffffffffe0 0xc0000000000000000000000 0xaa000000000000000000000 0x90000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h212
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 91 0x7efffffffffffffffffff40 0xc78c0000000000000000000 0xa00000000000000000000a0 0x99000000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x153eb0c9a2e7840a2a645154a4060d3c40a90303c71e2630c8e344d58814345a94c5d42c526468a5264799564850c504c910504861b2e2968b1a25514247451f54b478b546c91d5a4861c3a59411146558f5a306883e6089b2c3881b3a30da220344ab3c38d0f36708a8243c523364d40f206548e1ab450910b4e943460c115a58586 0 (by decide +kernel) 91
private theorem h223 : ¬Fits 91 0x7efffffffffffffffffff40 0xc1800000000000000000000 0xa00000000000000000000a0 0x9dc80000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x1120387951e1c9cd102a4c70a128ca94289490d1eaca0c325890e32607971e4958e122c3253638e903660497484058d508099b1a4d58f1660b981aa8c8e4c48515404160a1824308 0 (by decide +kernel) 91
private theorem h224 : ¬Fits 91 0x7efffffffffffffffffff60 0xc1800000000000000000000 0xa00000000000000000000a0 0x99000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h222
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h223
private theorem h225 : ¬Fits 91 0x7ffffffffffffffffffff60 0xc1800000000000000000000 0xa0000000000000000000000 0x99000000000000000000000 := by
  apply split (p:=84) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h224
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h226 : ¬Fits 91 0x7ffffffffffffffffffff60 0xc0000000000000000000000 0xa1400000000000000000000 0x99000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x7531b46b0c1424a0d0f5264a0a2290b914a7879a246ca1014250202044e0e5864593424470a2e54710404879a2c2d51442796ab3c305091055599186ca101ea1495365150c1e391162855112206cf1a18a13152051495143cb99122cd1f0a5539014307174cb0a185254e10362d59b18394151ea0e0e5674c2b223858950b0999163569b186558e16256982050d10186cc0956b460b1414406 0 (by decide +kernel) 91
private theorem h227 : ¬Fits 91 0x7ffffffffffffffffffff60 0xc0000000000000000000000 0xa0000000000000000000000 0x99320000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x273448b1e4060e9f3c60b153aa041e3e74a9340789952278c21444c9145884b2d585868c5660b17327478e182d59d2a7d3952848f973c4c61c32a4e0e247cba91c3430b1280f1a385d498222549d2674913564448b22a4b90284c8ab242cc193240a96226948c162440a 0 (by decide +kernel) 91
private theorem h228 : ¬Fits 91 0x7ffffffffffffffffffffe0 0xc0000000000000000000000 0xa0000000000000000000000 0x99000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h225
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 91 0x7fffffffffffffffffffff0 0xc0000000000000000000000 0xa0000000000000000000000 0x90000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h207
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 91 0x7fffffffffffffffffffff8 0xc0000000000000000000000 0xa0000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h192
  · intro e0 e1 bit; exact h229
private theorem h231 : ¬Fits 91 0x7fffffffffffffffffffffc 0xc0000000000000000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h100
  · intro e0 bit; exact h230
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h232 : ¬Fits 91 0x7fffffffffffffffffffffe 0x80000000000000000000000 0x80000000000000000000000 0x80000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h231
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 91 3 := initial h232
end KG91At91

namespace KB91
theorem forced_91 : ¬TargetSums.Avoidable 91 3 := KG91At91.result
end KB91


theorem TargetSums.composite_91 : TargetSums.composite_91.Statement := KB91.forced_91
