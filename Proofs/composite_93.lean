import TargetSums.Statements

namespace KS93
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
end KS93

namespace KS93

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

end KS93

namespace KS93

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
end KS93

namespace KG93At93
open KS93
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 93 0x1fffffffffffffffffffefb0 0x3fffffe00000000000000000 0x200000000000000000000000 0x200000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x243a2079c547c99b463491b586452d2a38f8b5040dad549c89532b132938a8dab5a54f9328ad69a22486902878996467c4a93e50d8d246caac5a989144a48f9d50116ac32556a828852145090f894a2cb1f3a9172024550993c6d3161e2879b581491c22794a226b8b9f2c7c88b207c90f3c3869d42405124c8c8903cb9698 0 (by decide +kernel) 93
private theorem h1 : ¬Fits 93 0x1ffdffffffffffffffffe7b0 0x3fffffc00000000000000000 0x200200000000000000000000 0x200000000000000000001000 := by
  exact walk_sound 86 _ _ _ _ 0x60a161e8cda12290e0d36708162068f2a2624b95347129d384129d3454b2628213211a8d6920e251193a9d02c4e254912c3cdad2444e913a65021282490f4e6d5a11c686a82e7071e509ca8a 0 (by decide +kernel) 93
private theorem h2 : ¬Fits 93 0x1ffdffffffffffffffffe7b0 0x3ffe00000000000000000000 0x200600400000000000000000 0x200000000000000000001000 := by
  exact walk_sound 86 _ _ _ _ 0x4089546587132a44a0f1a611a60e7c7a50e6c48e2a8d10a5c8cc8f306d2ae1a40da442453124674517 0 (by decide +kernel) 93
private theorem h3 : ¬Fits 93 0x1ffdffffffffffffffffe7b0 0x3ffe00000000000000000000 0x200200000000000000000000 0x200400000000000000001002 := by
  exact walk_sound 86 _ _ _ _ 0x489969b364cd1d2a2039254888952e3ca982e9c78e1a8149e2c50d1f2a24e143854a9b4cac2a720850191cb869136857172cb48a234b8d0e0ab4aa53cb968f0a5c91b4a99593081cf9628412122a64e1e54504a02678e2e2264f1a4a4c3942a8510f5c4840a 0 (by decide +kernel) 93
private theorem h4 : ¬Fits 93 0x1ffdffffffffffffffffefb0 0x3ffe00000000000000000000 0x200200000000000000000000 0x200000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 93 0x1fffffffffffffffffffefb0 0x3ffe00000000000000000000 0x200200000000000000000000 0x200000000000000000000000 := by
  apply split (p:=81) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 93 0x1fffffffffffffffffffffb0 0x3ffe00000000000000000000 0x200000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 93 0x1f7ffffffffffffffffffd80 0x3fffffe00000000000000000 0x208000000000000000000000 0x200000000000000000000040 := by
  exact walk_sound 85 _ _ _ _ 0x2e2e455991a7d2931a1cb9536792a3302d71d3a8cb9744943a822312211aa4aa10e787ae5a6499c22a57181e54a2332689951e44b934c79012 0 (by decide +kernel) 93
private theorem h8 : ¬Fits 93 0x1f7ffffffffffffffffffd80 0x3fffc0000000000000000000 0x209040000000000000000000 0x200000000000000000000040 := by
  exact walk_sound 85 _ _ _ _ 0x12522071b24a93a13c54eab1a54e242c20b9a3a50d131a756224e7070f 0 (by decide +kernel) 93
private theorem h9 : ¬Fits 93 0x1f7ffffffffffffffffffd80 0x3fffc0000000000000000000 0x208000000000000000000000 0x201000000000000000000040 := by
  exact walk_sound 85 _ _ _ _ 0xad6254c5881e22b8e19444858f3088d8e166148b1e58e0f2eb0626582858d3c4cb1b5a386933471691161cc151e64c27364d69c36b498b1ab4d190e5caab241c5173a30f9d507878e56785972c3851d3274e96201d59b1c78e8e0e8169314547985a6c688 0 (by decide +kernel) 93
private theorem h10 : ¬Fits 93 0x1f7fffffffffffffffffff80 0x3fffc0000000000000000000 0x208000000000000000000000 0x200000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 93 0x1f7fffffffffffffffffff80 0x3ffc00000000000000000000 0x228800000000000000000000 0x200000000000000000000040 := by
  exact walk_sound 86 _ _ _ _ 0x4a549191c58c911058d0834b041056504a55aa48972464e882eb0a091c1ce191270d0c28909891060a24262492426a84880e5538f4e64c193e5071536b4d96566cf0e3a61394202d38c2a6c71730687092a80794563070830606962e6c81836951110e910153298a8f2a608973c206155648ca04c68c1e505858a 0 (by decide +kernel) 93
private theorem h12 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x3ffff8000000000000000000 0x208000000000000000000010 0x220000000000000000000044 := by
  exact walk_sound 84 _ _ _ _ 0xd3aa9693467091b58acd113068a082a64d1328587253a64d90145d62d4e34f9a2444c9a42614162028dae5668b903828a90288c90e104caab3448b175cac69a289cc0c 0 (by decide +kernel) 93
private theorem h13 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x3ffc00000000000000000000 0x20c100000000000000000010 0x220000000000000000000044 := by
  exact walk_sound 84 _ _ _ _ 0x13a4323c625283ce0e169c694363cc95484c78b14a8d91325c714485860a32508154c44615483d70c142c4263648b152030d154a4468a5044a194c346195a3c508386d30f1a594ad50b0c9b1840e8f2c54e111079612182cf96287950f2084c9f504859b5050689 0 (by decide +kernel) 93
private theorem h14 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x3ffc00000000000000000000 0x208000000000000000000010 0x224400000000000000000044 := by
  exact walk_sound 84 _ _ _ _ 0xba950b892c3a28ca72e284193e2882832352912468688523c89a1064d0e28948881828f112844d8d22654ae20304a12a589192024a1d2688a8f1098796526c42734593911024d954e3841a4e4048c3260a9a22a4789525050b 0 (by decide +kernel) 93
private theorem h15 : ¬Fits 93 0x1d7fffffffffffffffffff80 0x3ffc00000000000000000000 0x208000000000000000000010 0x220000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 93 0x1f7fffffffffffffffffff80 0x3ffc00000000000000000000 0x208000000000000000000000 0x220000000000000000000044 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h15
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h17 : ¬Fits 93 0x1f7fffffffffffffffffff90 0x3ffc00000000000000000000 0x208000000000000000000000 0x200000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 93 0x1e7bfffffffffffffffff780 0x3fffff000000000000000000 0x218400000000000000000000 0x200000000000000000000860 := by
  exact walk_sound 83 _ _ _ _ 0x567861f28386ae365d48f127d68d181d7172864c9c181c89324593131c24c9e186d7110e6cb971c6d2ae24212242a692951e58c121e5d50e1268f9932253a440b4a0a 0 (by decide +kernel) 93
private theorem h19 : ¬Fits 93 0x1e7bfffffffffffffffff780 0x3f87f0000000000000000000 0x239c40000000000000000000 0x200000000000000000000860 := by
  exact walk_sound 83 _ _ _ _ 0x2d3840d8d3060c0d181caac38454981a78d0a1220f20126538e145568d5a2839e26b888e4450c27122840f 0 (by decide +kernel) 93
private theorem h20 : ¬Fits 93 0x1e7bfffffffffffffffff780 0x3f87f0000000000000000000 0x218400000000000000000000 0x2200000000000000000008e6 := by
  exact walk_sound 83 _ _ _ _ 0x293c3cb162240a952059491147102d1c204aa3640bab2028c981c753111820d0c306c51c42b87092288c214068687 0 (by decide +kernel) 93
private theorem h21 : ¬Fits 93 0x1e7bfffffffffffffffff790 0x3f87f0000000000000000000 0x218400000000000000000000 0x200000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 93 0x1e7ffffffffffffffffff790 0x3f87f0000000000000000000 0x218400000000000000000000 0x200000000000000000000060 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 93 0x1e7ffffffffffffffffff790 0x3f8000000000000000000000 0x218430800000000000000000 0x200000000000000000000060 := by
  exact walk_sound 85 _ _ _ _ 0x8a6224c71c342861a38287ac1c34b1a2868aac42450a036253272268ba74c44b10 0 (by decide +kernel) 93
private theorem h24 : ¬Fits 93 0x1e7ffffffffffffffffff790 0x3f8000000000000000000000 0x218400000000000000000000 0x200400000000000000000060 := by
  exact walk_sound 85 _ _ _ _ 0xa8f9e30a49133e3852c4a48e1a1a304ac565cc0d3234c8c1274e1134b888c1420ca82e3cc181a28c9914691121e20c9f1e6d511206158d38a8ca21028487 0 (by decide +kernel) 93
private theorem h25 : ¬Fits 93 0x1e7fffffffffffffffffff90 0x3f8000000000000000000000 0x218400000000000000000000 0x200000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 93 0x1f7fffffffffffffffffff90 0x3f8000000000000000000000 0x218400000000000000000000 0x200000000000000000000040 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits 93 0x1e7ffffffffffffffffffb80 0x3ffffe000000000000000000 0x208000000000000000000020 0x210000000000000000000042 := by
  exact walk_sound 84 _ _ _ _ 0x3c609a0506838c36614100e81413103519d1e74a143a690141e24d983aace0e 0 (by decide +kernel) 93
private theorem h28 : ¬Fits 93 0x1e7ffffffffffffffffffb80 0x3ff800000000000000000000 0x208820000000000000000020 0x210000000000000000000042 := by
  exact walk_sound 84 _ _ _ _ 0xa8c0d385478e58646965448788445cb1d4e4079830349a72230e2d1c2d29c228c90c1c206a42c5568c1c48da9202c4072a64d980e2d39226392a826b8d1f1640c9b187898e163cba93034a912c30a9622754a13c40589 0 (by decide +kernel) 93
private theorem h29 : ¬Fits 93 0x1e7ffffffffffffffffffb80 0x3ff800000000000000000000 0x208000000000000000000020 0x210840000000000000000042 := by
  exact walk_sound 84 _ _ _ _ 0x5248d9b2ea8e8c38785882e705991e5c5880e68818342cc2140486881cb0b8c327080e4a409971870b0e1a2141b20709161838b9a1a6d60e18203a0284949e1660c181c1cda042405944e4138d3e34b20341c789 0 (by decide +kernel) 93
private theorem h30 : ¬Fits 93 0x1e7fffffffffffffffffff80 0x3ff800000000000000000000 0x208000000000000000000020 0x210000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 93 0x1e7fffffffffffffffffff80 0x3f8000000000000000000000 0x228800000000000000000022 0x210000000000000000000042 := by
  exact walk_sound 85 _ _ _ _ 0x149d5260695568482a2a4c587526489a2e4868d2c6c61a1a5c60b0e21598246cc8c1059493166560c10384a6262ce8c2c647a1504840d2a516133c648ac4670699382c7a12250c99102cb95187540f162472b2a3d015124099822654911c2140d2ca4d893c6068838b080c0eb55aa3c3971d2c8880c1e84b1b0e79212206ca97206cbae384458a 0 (by decide +kernel) 93
private theorem h32 : ¬Fits 93 0x1c7ffffffffffffffffffd80 0x3f9fc0000000000000000000 0x208000000000000000000030 0x231000000000000000000046 := by
  exact walk_sound 83 _ _ _ _ 0xb8c8f3670d8b1a98990346858736a098d109d69a1c68699182c5973a38fad1c304281a58c88304870b3a6c69b504058c0e60a271c4c616303cf2e1834d21548080a 0 (by decide +kernel) 93
private theorem h33 : ¬Fits 93 0x1c7ffffffffffffffffffd80 0x3f8000000000000000000000 0x209040000000000000000030 0x231000000000000000000046 := by
  exact walk_sound 83 _ _ _ _ 0xb0b8c305888d3260518405868b4a6c697342861d5434ca91c28788586c71c342c61d2ea888f1460d9f1c490a93a6159a2060b8b2230407 0 (by decide +kernel) 93
private theorem h34 : ¬Fits 93 0x1c7ffffffffffffffffffd80 0x3f8000000000000000000000 0x208000000000000000000030 0x231188000000000000000046 := by
  exact walk_sound 83 _ _ _ _ 0x151e3c6159b1c5ca931e849115c448072a60794263c38a163cb10406c78e267c795524c41a5c3d02e1e2038d586c82c384cb2b1e2842d1c64c2e1e2cfaa242038c 0 (by decide +kernel) 93
private theorem h35 : ¬Fits 93 0x1c7fffffffffffffffffff80 0x3f8000000000000000000000 0x208000000000000000000030 0x231000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 93 0x1e7fffffffffffffffffff80 0x3f8000000000000000000000 0x208000000000000000000020 0x231000000000000000000046 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h37 : ¬Fits 93 0x1e7fffffffffffffffffff90 0x3f8000000000000000000000 0x208000000000000000000020 0x210000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 93 0x1f7fffffffffffffffffff90 0x3f8000000000000000000000 0x208000000000000000000000 0x210000000000000000000042 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h39 : ¬Fits 93 0x1f7fffffffffffffffffffb0 0x3f8000000000000000000000 0x208000000000000000000000 0x200000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 93 0x1fffffffffffffffffffffb0 0x3f8000000000000000000000 0x208000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 93 0x1ffffffffffffffffffffff0 0x3f8000000000000000000000 0x200000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h42 : ¬Fits 93 0x1bfffffffffffffffffff760 0x3ffffff00000000000000000 0x240000000000000000000000 0x200000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x5cd201a392142a85226203c92d4261295267c51f1a812aa5270bae24ad5085260aac32289904a4d40d562889446989291ab1716 0 (by decide +kernel) 93
private theorem h43 : ¬Fits 93 0x1bfffffffffffffffffff760 0x3fff80000000000000000000 0x240480000000000000000000 0x200000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x5c4860a34428122151c2840d1d2e6521c2274ba25c304ae20aca2a12656225c1430a1e68da63640497583d01d446868e 0 (by decide +kernel) 93
private theorem h44 : ¬Fits 93 0x1bfffffffffffffffffff760 0x3fff80000000000000000000 0x240000000000000000000000 0x200400000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x2ab15ae285c60d5260798505468a14546a72a4ce98504c8051e50e95325070c2870e1c2844326586479c366068a32505245c34cad2270ea434146193e44d971e81197187d3a65650488 0 (by decide +kernel) 93
private theorem h45 : ¬Fits 93 0x1bffffffffffffffffffff60 0x3fff80000000000000000000 0x240000000000000000000000 0x200000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 93 0x1bbfffffffffffffffffff20 0x3fff00000000000000000000 0x244800000000000000000000 0x200000000000000000000088 := by
  exact walk_sound 85 _ _ _ _ 0x1599227961c1e605912e5161e2020f1e2e7931128347173834c942014b2c24616120a2cb9c16593111c58bac321449644490222c3c9925458f9c506460a 0 (by decide +kernel) 93
private theorem h47 : ¬Fits 93 0x1bbfffffffffffffffffff20 0x3fc000000000000000000000 0x24d920000000000000000000 0x200000000000000000000088 := by
  exact walk_sound 85 _ _ _ _ 0xa8b102c6050f5c5cb15502880b24708982a345961a5c617523458a1088d8f2270710382968e4834e14543c61b386512b322c7262c288880a60e0b3c585882c5c79b5440405366c4205040598544550b0a28928263569c3088b132c5879218656961458e8a1a4d6962268f2a1434809 0 (by decide +kernel) 93
private theorem h48 : ¬Fits 93 0x1b3fffffffffffffffffff00 0x3ffe00000000000000000000 0x244800000000000000000048 0x20800000000000000000008a := by
  exact walk_sound 83 _ _ _ _ 0x232848b961a6528f1230b97207548d1038c2c3c51312208088f103119420b4f882e90a0e16985963434c8f4c405893a6849a4c3c5882cb0d0e3aac80d28acb9c526060a 0 (by decide +kernel) 93
private theorem h49 : ¬Fits 93 0x1b3fffffffffffffffffff00 0x3fc000000000000000000000 0x256a4000000000000000004a 0x20800000000000000000008a := by
  exact walk_sound 83 _ _ _ _ 0x5040c8c385c78d365cc0c1424cae1834c254a3078e3e5499b1c6950f1a78a915894c8c362c82c3a4531624412911c2452c3c747ae1664a25243451f1460cad1a2cf2e1e30488 0 (by decide +kernel) 93
private theorem h50 : ¬Fits 93 0x1b3fffffffffffffffffff00 0x3fc000000000000000000000 0x244800000000000000000048 0x21840000000000000000008e := by
  exact walk_sound 83 _ _ _ _ 0x547161d1649399266cc8c1e9cc0f2a5481114a0c11327058a2c58a18504880c2a7081a524060912ace10343d6121a5100c34ac98d34546a95a2c48a4224c1d1e7158f122cc181a6570f126ce26322c508 0 (by decide +kernel) 93
private theorem h51 : ¬Fits 93 0x1b3fffffffffffffffffff20 0x3fc000000000000000000000 0x244800000000000000000048 0x20800000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 93 0x1bbfffffffffffffffffff20 0x3fc000000000000000000000 0x244800000000000000000000 0x20800000000000000000008a := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 93 0x1bbfffffffffffffffffff60 0x3fc000000000000000000000 0x244800000000000000000000 0x200000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 93 0x1bffffffffffffffffffff60 0x3fc000000000000000000000 0x244800000000000000000000 0x200000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 93 0x1bbfffffffffffffffffff20 0x3fff00000000000000000000 0x240000000000000000000090 0x204000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x2e3a3890a3c68797382c6983228c9524346283c34c2a1c40f9e363d31214acb0c126c88a58908111860a0f2a4470916b091a32a090a3ab88091aa8a123a38f1e12813111430f8e2a78a8a16b0f1138547094070da8343441c30487182224d9a2030b1a18651121e213232260e15147cd17445069b3c3159948b880e2e6899956b89265858585 0 (by decide +kernel) 93
private theorem h56 : ¬Fits 93 0x1b3fffffffffffffffffff00 0x3ffe00000000000000000000 0x249000000000000000000092 0x204000000000000000000048 := by
  exact walk_sound 83 _ _ _ _ 0x32586995040511328cd14545081b243840b444cb9a28345182c28c21242c40c525091d1c6cd0b2ea880a1a84915385868a3a645174e385882ca8c9b5460609 0 (by decide +kernel) 93
private theorem h57 : ¬Fits 93 0x1b3fffffffffffffffffff00 0x3fc000000000000000000000 0x25b480000000000000000096 0x204000000000000000000048 := by
  exact walk_sound 83 _ _ _ _ 0xa8b223074627362c6143c38d951a2cd261a2971c205ca0c1a7cc0c30a470d14a8523446d50c1c2c4a5323caac2430e2c1c34c2c248141e32808942244a8a1ab0c8e385910f18404ae343909e24b880a1e8091732b868a26b892e1638488 0 (by decide +kernel) 93
private theorem h58 : ¬Fits 93 0x1b3fffffffffffffffffff00 0x3fc000000000000000000000 0x249000000000000000000092 0x21420000000000000000004a := by
  exact walk_sound 83 _ _ _ _ 0x293c58aac3438d2d1a2d59d1680e8b143d4951e6cc8f1ab509434a878c142161f2264b111a5ce8d3ca878a1064b93369470d28a87ad18285ac2874798362cd951e2052c385160f1464599245cbaa4040609 0 (by decide +kernel) 93
private theorem h59 : ¬Fits 93 0x1b3fffffffffffffffffff20 0x3fc000000000000000000000 0x249000000000000000000092 0x204000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 93 0x1bbfffffffffffffffffff20 0x3fc000000000000000000000 0x249000000000000000000092 0x204000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 93 0x1bbfffffffffffffffffff20 0x3fc000000000000000000000 0x240000000000000000000090 0x20c100000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x1e36a541d2250a1720a0c0f5a5c88b2e7d18b2238e104e7889f2e4470d544cc0d305870c5654a18444c80b4c9889c2e3c71a3238cac1a3058834acea226444144a5c81a2e50d1f0a5d31416a0da15c4468a 0 (by decide +kernel) 93
private theorem h62 : ¬Fits 93 0x1bbfffffffffffffffffff60 0x3fc000000000000000000000 0x240000000000000000000090 0x204000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 93 0x1bffffffffffffffffffff60 0x3fc000000000000000000000 0x240000000000000000000000 0x204000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h64 : ¬Fits 93 0x1bffffffffffffffffffffe0 0x3fc000000000000000000000 0x240000000000000000000000 0x200000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h63
private theorem h65 : ¬Fits 93 0x1bbfffffffffffffffffff40 0x3dfbc0000000000000000000 0x264000000000000000000000 0x200000000000000000000088 := by
  exact walk_sound 85 _ _ _ _ 0x292a3cc9b1630c1e166d48d202939a207098d186968e34a478c162129c1e68d0b1854e10345058834b480a1a94a913a7458a3a554911620c1a22714901a80e293c3c4a33038a10243d69a28492931a28d0a3028f1622515112e84aa25c286894460819343471d308c9111054d285c44b9e54684092698f9434497132028e2228856153e98e0f5260606 0 (by decide +kernel) 93
private theorem h66 : ¬Fits 93 0x1bbfffffffffffffffffff40 0x3c7800000000000000000000 0x277200000000000000000000 0x200000000000000000000088 := by
  exact walk_sound 85 _ _ _ _ 0x38685995234712525531e2e58c921e515a0206531524212142648e8d1660c982820e1738507a04c44e252820609 0 (by decide +kernel) 93
private theorem h67 : ¬Fits 93 0x1bbffffffffffffffffffb40 0x3c7f1e000000000000000000 0x264000000000000000000000 0x21000000000000000000008c := by
  exact walk_sound 84 _ _ _ _ 0x5cace0e306c4144a3c48c4a587913430b161e6148f122c32d32390922a58a131618f9c3e18d291e2c41c2c90a8c2eb872b50b098d 0 (by decide +kernel) 93
private theorem h68 : ¬Fits 93 0x1bbffffffffffffffffffb40 0x3c7800000000000000000000 0x264990000000000000000000 0x21000000000000000000008c := by
  exact walk_sound 84 _ _ _ _ 0x263e4081830344143030ca62234593342ce883c9888c2c989a43c5531a24607a2222058e24646972a2c71d5c40ca62220609 0 (by decide +kernel) 93
private theorem h69 : ¬Fits 93 0x1bbffffffffffffffffffb40 0x3c7800000000000000000000 0x264000000000000000000000 0x21084000000000000000008c := by
  exact walk_sound 84 _ _ _ _ 0x4cb0d892c5c60f546c6991ca4a0c12acb10387478b4c5c61a165c60d1658e0c32a098e12acc922a6870b2e5c49b563868c10a9010326460b586c61752407094a5089f2e2469c24354ae182c406 0 (by decide +kernel) 93
private theorem h70 : ¬Fits 93 0x1bbfffffffffffffffffff40 0x3c7800000000000000000000 0x264000000000000000000000 0x21000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 93 0x1bbfffffffffffffffffff60 0x3c7800000000000000000000 0x264000000000000000000000 0x200000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 93 0x1bffffffffffffffffffff60 0x3c7800000000000000000000 0x264000000000000000000000 0x200000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 93 0x1bffffffffffffffffffff60 0x3c0000000000000000000000 0x264c80000000000000000000 0x200000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x7949b1c98a1136484262640e1234716121024e982a7079c24b49883265512446961e362048a4c94791489c32926492134a50e223058a093024c2e30b0c962a9c92b209cc8d1220b2b225032a5a6549b1a6d49530294175828c2a142029b4a6881044b85104e44f281a3070b 0 (by decide +kernel) 93
private theorem h74 : ¬Fits 93 0x1bbfffffffffffffffffff40 0x3c00000000000000000000f0 0x277200000000000000000000 0x204000000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x38a1116222cf8e26746ac343cc172028616547c9172844da81c305881854c943430b8f14688222228c2c1a305a52a508922028e17463c4194c34d8a4e2d4a01e5958a20786a428389241e9c68a103049a5070714365138e1234d1f18656101e20b9526b4c18245961a1868d081a68e082c5128f1a38586 0 (by decide +kernel) 93
private theorem h75 : ¬Fits 93 0x1bbfffffffffffffffffff40 0x3c00000000000000000000f0 0x264000000000000000000000 0x214200000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x16184c44814584cb14526c9293628c1728247a4344489c3c6c40d366c41b464880958b09131ca898f24b889012a89902a5c70f2e5471c4e3c509102d6a0324042b303cd8a306c69758407a71680814382d0103c4c58836b968d308c729162451e229478b28989281434606 0 (by decide +kernel) 93
private theorem h76 : ¬Fits 93 0x1bbfffffffffffffffffff60 0x3c00000000000000000000f0 0x264000000000000000000000 0x204000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 93 0x1bffffffffffffffffffff60 0x3c0000000000000000000000 0x264000000000000000000000 0x204000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact h76
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h78 : ¬Fits 93 0x1bffffffffffffffffffffe0 0x3c0000000000000000000000 0x264000000000000000000000 0x200000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 93 0x1bfffffffffffffffffffec0 0x3dfde0000000000000000000 0x240000000000000000000000 0x220000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x1c5068816324cd2b241c62b263cea42a48aac1e7d52e1c1c5ad3c40a9f1c2cd1a382cfaa1e2462a3244b2c1e30e10404c6205094f8d1218d975c58bae305062954b8a8a 0 (by decide +kernel) 93
private theorem h80 : ¬Fits 93 0x1bdffffffffffffffffffe40 0x3dfbc0000000000000000000 0x242400000000000000000000 0x220000000000000000000118 := by
  exact walk_sound 84 _ _ _ _ 0x131a1e2531a3a30dae1a245983034e103e486093661419162969b1eb89142eb888c12b47943430da822345232c44b992224b99388090f1488e204a3851d5654586 0 (by decide +kernel) 93
private theorem h81 : ¬Fits 93 0x1bdffffffffffffffffffe40 0x3de000000000000000000000 0x246c48000000000000000000 0x220000000000000000000118 := by
  exact walk_sound 84 _ _ _ _ 0x568481b383072a3444e2a202d7062a6871c503c5962640c29183521b0c24c95205c88e0c7538f165488e547ce145a685973830baa201848d445890f3c3968e2e451941824d983a34c26243830a 0 (by decide +kernel) 93
private theorem h82 : ¬Fits 93 0x1bdffffffffffffffffffe40 0x3de000000000000000000000 0x242400000000000000000000 0x22440000000000000000011a := by
  exact walk_sound 84 _ _ _ _ 0x2750b94ac3e345a83448c1924304a92844aa92238c9a1c7138d182c50e58708163a34d2d202462a2a44b282438ead18a16ae1624506 0 (by decide +kernel) 93
private theorem h83 : ¬Fits 93 0x1bdffffffffffffffffffec0 0x3de000000000000000000000 0x242400000000000000000000 0x220000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 93 0x1bfffffffffffffffffffec0 0x3de000000000000000000000 0x242400000000000000000000 0x220000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 93 0x1bdffffffffffffffffffe40 0x3dfbc0000000000000000000 0x240000000000000000000120 0x222200000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x2b323cc1820391142278c101650e133c4870a0c60f0a245088d3688b0b585c609 0 (by decide +kernel) 93
private theorem h86 : ¬Fits 93 0x1bdffffffffffffffffffe40 0x3de000000000000000000000 0x244800000000000000000122 0x222200000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x159a34355971a4559a1e595901c2941a2054d8f1c6508c30a088f1625399165cd0a1c68c8b3ea470a1864e8e2ea878b34a488d2ea460b1460e8b3aa080d12b97171668d901c5ce0e34b870b146d12e1c6551052513201430486 0 (by decide +kernel) 93
private theorem h87 : ¬Fits 93 0x1bdffffffffffffffffffe40 0x3de000000000000000000000 0x240000000000000000000120 0x226644000000000000000008 := by
  exact walk_sound 84 _ _ _ _ 0x6562b50b859426787a32838f8d209cd0e386858d26847184e4858a4e6871a30345973838c2924245064e7081832385173634e1f264048c 0 (by decide +kernel) 93
private theorem h88 : ¬Fits 93 0x1bdffffffffffffffffffec0 0x3de000000000000000000000 0x240000000000000000000120 0x222200000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 93 0x1bfffffffffffffffffffec0 0x3de000000000000000000000 0x240000000000000000000000 0x222200000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h90 : ¬Fits 93 0x1bffffffffffffffffffffc0 0x3de000000000000000000000 0x240000000000000000000000 0x220000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 93 0x1bdffffffffffffffffffe80 0x3cfcf0000000000000000000 0x252000000000000000000000 0x220000000000000000000118 := by
  exact walk_sound 84 _ _ _ _ 0x545489c3a246173a30f0f50486090ea0c9134b868934a078c14b4f9136588993224f2e1e2838c346c51b543849432249ae2434f9a567888b 0 (by decide +kernel) 93
private theorem h92 : ¬Fits 93 0x1bdffffffffffffffffffe80 0x3c3c00000000000000000000 0x25b480000000000000000000 0x220000000000000000000118 := by
  exact walk_sound 84 _ _ _ _ 0xa969c1a251961e6870a5c78912205c82e24286072a5c799544471d38391911868e281c2838b 0 (by decide +kernel) 93
private theorem h93 : ¬Fits 93 0x1bdffffffffffffffffffe80 0x3c3c00000000000000000000 0x252000000000000000000000 0x22880000000000000000011c := by
  exact walk_sound 84 _ _ _ _ 0x15241c50d095a5c88d565c717323078a524c81e5c3079e3630e2a1c3450b545c919383461d3430bae1e345a220588a42430d9b1a657091654f282c3c507 0 (by decide +kernel) 93
private theorem h94 : ¬Fits 93 0x1bdffffffffffffffffffec0 0x3c3c00000000000000000000 0x252000000000000000000000 0x220000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 93 0x1bfffffffffffffffffffec0 0x3c3c00000000000000000000 0x252000000000000000000000 0x220000000000000000000008 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 93 0x1bfffffffffffffffffffec0 0x3c0000000000000000000000 0x252520000000000000000000 0x220000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x293971e68c0a1c70d9028b4b2d582858c2aa96172e5572d2c68a185a7881a341c5ad2e4ce863c449071458a923430e931c18f2a2651710181c48d 0 (by decide +kernel) 93
private theorem h97 : ¬Fits 93 0x1bfffffffffffffffffffec0 0x3c0000000000000000000000 0x252000000000000000000000 0x222200000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x16ad244cb1b1e51116227461b386480956acd911aa8a101a7ca1118295991a64b90188891136390181c5d0121a245065a58698324871c1c50d90304c7175a3848a0c98f1632b080f2e6881558404934c496891418587 0 (by decide +kernel) 93
private theorem h98 : ¬Fits 93 0x1bffffffffffffffffffffc0 0x3c0000000000000000000000 0x252000000000000000000000 0x220000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact h96
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 93 0x1bffffffffffffffffffff80 0x3cf000000000000000000000 0x240000000000000000000000 0x231000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x3ea4c1c32b0d1d0e30c181870d8e0e212982274c08143541a1a44c1c1030c191e7cc0c102949b2660d0a1848c171a6538f142038d587481d52b870f16b8f12362cd951c34c181c813101a2129924649101a60c0b34a878c1064b0e36a070b325c716522c69d32a0c0c14b86943620ba9202cb1a186570c14a0f1a52306884044d203838389 0 (by decide +kernel) 93
private theorem h100 : ¬Fits 93 0x1bffffffffffffffffffff80 0x3c0000000000000000000000 0x249000000000000000000000 0x231000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0xb551524a0d8d303899f2e44b171a2ca16226d40e16284ac383c71c2a607091aacb942a9c78c368158e12284195a70718303c524384ce0940b080c1680794207061a22ac78b2ca892a4260c0c2a24407 0 (by decide +kernel) 93
private theorem h101 : ¬Fits 93 0x1bffffffffffffffffffff80 0x3c0000000000000000000000 0x240000000000000000000000 0x239c40000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0xad61534b891530a0d0d326450e2c7c519445478b5c607ae324ce871470c181e697100e2462c3278e1d204910c1650e113a49011182c5212848e8f3a38e141e28c991c687291a303895c90c8e128c9903a7070b2cacf0d304d70e1e29599245cc0e1668c1a1a5960f1630388 0 (by decide +kernel) 93
private theorem h102 : ¬Fits 93 0x1bffffffffffffffffffffc0 0x3c0000000000000000000000 0x240000000000000000000000 0x231000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 93 0x1bffffffffffffffffffffe0 0x3c0000000000000000000000 0x240000000000000000000000 0x220000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h102
private theorem h104 : ¬Fits 93 0x1bfffffffffffffffffffff0 0x3c0000000000000000000000 0x240000000000000000000000 0x200000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 93 0x1ffffffffffffffffffffff0 0x3c0000000000000000000000 0x240000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 93 0x1ffffffffffffffffffffff8 0x3c0000000000000000000000 0x200000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h107 : ¬Fits 93 0x1ffffffffffffffffffffbc0 0x37fffec00000000000000000 0x280000000000000000000000 0x200000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x1f5cb4da01c449a42064da9547479a5ab0492203919f3864c0956a4f2a3e3d50b2c4c7154a8d0a03a346133a9519e4270f94 0 (by decide +kernel) 93
private theorem h108 : ¬Fits 93 0x1ffffffffffffffffffffbc0 0x37fb00000000000000000000 0x280a00000000000000000000 0x200000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x14971a58d0d34a468910583975c2441734353a93674e102a4cd175c607241c5cd152024d954e3c488323939212b068b4248b193238597524849a3a9cc8d3c786ac2418e993848fa0524c4991eac92130ac8893e7ca9f4234f2c564c38c 0 (by decide +kernel) 93
private theorem h109 : ¬Fits 93 0x1ffffffffffffffffffffbc0 0x37fb00000000000000000000 0x280000000000000000000000 0x200800000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x6d3ae5a6c589266cf1258603984a3c69d309cd9a2c6ca202c3860f228ce961ca489c2c48996305d69220192952664e120e90d9e48549894cb4c073e6880f2c9879d5050c114e6c38d2a7cf15346109a48307295058588 0 (by decide +kernel) 93
private theorem h110 : ¬Fits 93 0x1fffffffffffffffffffffc0 0x37fb00000000000000000000 0x280000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 93 0x1ebfffffffffffffffffff40 0x376ec0000000000000000000 0x294000000000000000000000 0x2000000000000000000000a0 := by
  exact walk_sound 85 _ _ _ _ 0x54647993c2869b3e2cdae1a2862e2648ba7203cdac1aac70c128c8953a24ca95a2c8292848ea01624d99123d7141430d9438b8d0d0c4872b363cd9c324461e326469a12ac68f147c79434686092eb088e347c89154584943a94d8b0c84796428c9142aacc1f4868688 0 (by decide +kernel) 93
private theorem h112 : ¬Fits 93 0x1ebfffffffffffffffffff40 0x376000000000000000000000 0x295280000000000000000000 0x2000000000000000000000a0 := by
  exact walk_sound 85 _ _ _ _ 0x2a2e2cd951834a1c166161220294971a654111e809902ea468b142542d2a6c50e545c8965c3c68b3630b9b383cb2b1a9568c1c243232a4cd991434c8d4e4861d523850b3835396267539a36a0d0d345458c1c18c9b1c7148d1e70d9a44a9729305480c506089e146cb0d1c251952058d8c1aa8e10289490c1660c10266088e3e70fab1c30488 0 (by decide +kernel) 93
private theorem h113 : ¬Fits 93 0x1ebfffffffffffffffffffc0 0x376000000000000000000000 0x294000000000000000000000 0x2000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h114 : ¬Fits 93 0x1fbfffffffffffffffffffc0 0x376000000000000000000000 0x294000000000000000000000 0x200000000000000000000080 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 93 0x1fffffffffffffffffffffc0 0x376000000000000000000000 0x294000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 93 0x1efffffffffffffffffffec0 0x377760000000000000000000 0x280000000000000000000028 0x210000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x171e2064c93147861434ac6120ea4e0a345c88c32b480e12ad69c2e1c6152a389ab2a1851a3a1cca22630fa73028da82a186ab326171434b8c145cb4b0b 0 (by decide +kernel) 93
private theorem h117 : ¬Fits 93 0x1edffffffffffffffffffe40 0x376ec0000000000000000000 0x282800000000000000000028 0x210000000000000000000108 := by
  exact walk_sound 84 _ _ _ _ 0xb97181c78c1e1e24c172c5d2141e31312264cd8930a85ad123cc182c58b111e54d9b5a6060a 0 (by decide +kernel) 93
private theorem h118 : ¬Fits 93 0x1edffffffffffffffffffe40 0x376000000000000000000000 0x287850000000000000000028 0x210000000000000000000108 := by
  exact walk_sound 84 _ _ _ _ 0x282c44d17582c48e3a50b1352454891c30c9d1e813901a8931252a15ad3024721284cdae1a3861b546069736384973638b221e4460a 0 (by decide +kernel) 93
private theorem h119 : ¬Fits 93 0x1edffffffffffffffffffe40 0x376000000000000000000000 0x282800000000000000000028 0x21420000000000000000010a := by
  exact walk_sound 84 _ _ _ _ 0x149d3678594525c59930347263440c961c305283e40c9c203cd1916587111e2918f163938e303cd0b1465493181961a1e9cd914e5078a2c7071b2c9c78a0c6d39c322cf0f4a4859a583830c4e6ce29163cd1d5260609 0 (by decide +kernel) 93
private theorem h120 : ¬Fits 93 0x1edffffffffffffffffffec0 0x376000000000000000000000 0x282800000000000000000028 0x210000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 93 0x1efffffffffffffffffffec0 0x376000000000000000000000 0x282800000000000000000028 0x210000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 93 0x1efffffffffffffffffffec0 0x376000000000000000000000 0x280000000000000000000028 0x212100000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x195ab13ae507c91a2c246992e3c8a82c3541422315951c6568920295991e78a901481613181d196226cc9014746ad22305a62a34c9a0e3929a1e554902224e98246899e264c6253234586 0 (by decide +kernel) 93
private theorem h123 : ¬Fits 93 0x1effffffffffffffffffffc0 0x376000000000000000000000 0x280000000000000000000028 0x210000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 93 0x1fffffffffffffffffffffc0 0x376000000000000000000000 0x280000000000000000000000 0x210000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 93 0x1fffffffffffffffffffffe0 0x376000000000000000000000 0x280000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h110
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 93 0x1d7fffffffffffffffffff20 0x36fdb0000000000000000000 0x2a8000000000000000000000 0x200000000000000000000050 := by
  exact walk_sound 85 _ _ _ _ 0xb0d902e706a05c30508327861c54307094a509a03228aab2440b182260e903264508584c4854c410143cb8a9e1aa529c3e614ae1a447953494f9c188cd271c40a993864c161e2909d28655a5467c90b 0 (by decide +kernel) 93
private theorem h127 : ¬Fits 93 0x1d7fffffffffffffffffff20 0x36d800000000000000000000 0x2ad500000000000000000000 0x200000000000000000000050 := by
  exact walk_sound 85 _ _ _ _ 0x4e5c99b1e78a8b16b078c546491d3244616586c79c5c3c605107479236ac78c3668e265ab4999206d59b227069d2c3c58a505479a563c9ad2ea462d1620e913a4c81136610a81628689 0 (by decide +kernel) 93
private theorem h128 : ¬Fits 93 0x1d7fffffffffffffffffff20 0x36d800000000000000000000 0x2a8000000000000000000000 0x204000000000000000000050 := by
  exact walk_sound 85 _ _ _ _ 0xac99a1874a293834b99243d31a1e58c121629517185c69816388193238d2b1c2c5283044b972228d1c1460f921c2c48c2c7c597524479f2e3c92520a460b12948141488e90363cb9c12596101a2d11b1c8490f347561b182842e2e6848d3864d0c1e5900d386060a34b07285a3448b52b55a62a3c52d1e60c92162461b3a4568d165560d5a2860e567c79d2e4c619125cd0a3a2570b1a68dad4040405 0 (by decide +kernel) 93
private theorem h129 : ¬Fits 93 0x1d7fffffffffffffffffffa0 0x36d800000000000000000000 0x2a8000000000000000000000 0x200000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 93 0x1dffffffffffffffffffffa0 0x36d800000000000000000000 0x2a8000000000000000000000 0x200000000000000000000010 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 93 0x1dfffffffffffffffffffea0 0x363600000000000000000000 0x2aaa00000000000000000000 0x200000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x8d4992a6cc0d161439150511993038b961e2cfa21aa539d4050b9e2c505094a70aa8242ce2b1c29199583429c5238e98348428a0e74b9a1e607a02a345994050b20584cca32e2848c 0 (by decide +kernel) 93
private theorem h132 : ¬Fits 93 0x1dfffffffffffffffffffea0 0x360000000000000000000000 0x2aaaaa000000000000000000 0x200000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0x25284ca991660e0d1260d0f346d58f1a309292c60a2b345508b2e9c9ab2a7cfab2814f9d447948534545872c4d62332704aa0e2c9994844a10 0 (by decide +kernel) 93
private theorem h133 : ¬Fits 93 0x1dfffffffffffffffffffea0 0x360000000000000000000000 0x2aaa00000000000000000000 0x202000000000000000000010 := by
  exact walk_sound 86 _ _ _ _ 0xea94c6c70b506869c2c4858c3e4492c3828d983c4458e12ad51a2074e0b3c505891458d8b384c58940585ab12286075cace0e4268b1a1c24c991470d2c16386112a4caab2830e2b3280f91284c992126ce8e22889891640385 0 (by decide +kernel) 93
private theorem h134 : ¬Fits 93 0x1dffffffffffffffffffffa0 0x360000000000000000000000 0x2aaa00000000000000000000 0x200000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h131
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x366c0000000000000000006c 0x2bd400000000000000000000 0x208000000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x4a3c99a1854c111264a8c409088852b171c346848f5858793205041e5c3860a4a38a1818648a624286ac3034d9c2078a8a38ac78c1074d8a3ab888836451101878c2b343448b 0 (by decide +kernel) 93
private theorem h136 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x36000000000000000000006c 0x2bd7a8000000000000000000 0x208000000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x2eb4d8f3c4cc8b1a64e8a34b088e1064f0a389c48f3cb101c587089a30687881ab8c90585099f38344962a44d2d1c24caa242050c 0 (by decide +kernel) 93
private theorem h137 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x36000000000000000000006c 0x2bd400000000000000000000 0x20c100000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0xa8f91342caa0264881d1a60b901474b122e6858e3834e951c2841b2a44d0e3c452101628d923228ba31eb050d1898c8d2428c1d20755111470c0c366d3171a20589 0 (by decide +kernel) 93
private theorem h138 : ¬Fits 93 0x1d7fffffffffffffffffff80 0x36000000000000000000006c 0x2bd400000000000000000000 0x208000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h135
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x366c0000000000000000006c 0x2a8000000000000000000000 0x218400000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x2e5894c8a585478d4e4c79c1a78a13326c60d1094994326060d305c516584860816b0e0d329968f1c60a8d287491d185c40a5a44589 0 (by decide +kernel) 93
private theorem h140 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x36000000000000000000006c 0x2ad500000000000000000000 0x218400000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0x161f3434c981e30e0d2464819504860a58588172844614323082028344ab384d1921a655a13a2c508 0 (by decide +kernel) 93
private theorem h141 : ¬Fits 93 0x1d7fffffffffffffffffff00 0x36000000000000000000006c 0x2a8000000000000000000000 0x21c708000000000000000010 := by
  exact walk_sound 84 _ _ _ _ 0xacf12346171c1e88e955a4440b50b0a1c1c74c19242062e54787a32640aac283842d2848e1a2080922223c40a5654c8f1aa4a0f249089016aca132cb070f307862e2028409 0 (by decide +kernel) 93
private theorem h142 : ¬Fits 93 0x1d7fffffffffffffffffff80 0x36000000000000000000006c 0x2a8000000000000000000000 0x218400000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h140
  · intro e0 e1 bit; exact h141
private theorem h143 : ¬Fits 93 0x1d7fffffffffffffffffffa0 0x36000000000000000000006c 0x2a8000000000000000000000 0x208000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 93 0x1dffffffffffffffffffffa0 0x360000000000000000000000 0x2a8000000000000000000000 0x208000000000000000000010 := by
  apply split (p:=87) (by decide)
  · intro bit; exact h143
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h145 : ¬Fits 93 0x1dffffffffffffffffffffe0 0x360000000000000000000000 0x2a8000000000000000000000 0x200000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h144
private theorem h146 : ¬Fits 93 0x1fffffffffffffffffffffe0 0x360000000000000000000000 0x2a8000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h145
private theorem h147 : ¬Fits 93 0x1dffffffffffffffffffff80 0x37fec0000000000000000000 0x280000000000000000000014 0x220000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x329562e58b4893387ce101c5499a1e50c213478a10187572d423891f2060a1b2c3cd103e44f2c1c3041642656914c60f964a7d2942420b993884c121c6cb295068da52084a0e26711182e48e242c2061f2084d982c7d41f2c48c98466c40c2c5512324413174424c1c3a80a0a 0 (by decide +kernel) 93
private theorem h148 : ¬Fits 93 0x1d5ffffffffffffffffffe80 0x37b7b0000000000000000000 0x28a000000000000000000014 0x220000000000000000000154 := by
  exact walk_sound 83 _ _ _ _ 0x50488a83c34b16244d594143939e245d510186890e50b468b0eb8e91347469e283862a3054cab22343952669290286ca1c14851984e406151e6909c2874d142028a92343ca183a70709 0 (by decide +kernel) 93
private theorem h149 : ¬Fits 93 0x1d5ffffffffffffffffffe80 0x37b000000000000000000000 0x28a8a0000000000000000014 0x220000000000000000000154 := by
  exact walk_sound 83 _ _ _ _ 0x159b2040c941664d07324480c2e683a358345895848698166570e32a078b123cf9b364572b2e80c2158b47a624654aa34506215c7570e567d09c244d1162444b21183880a 0 (by decide +kernel) 93
private theorem h150 : ¬Fits 93 0x1d5fffffffffffffffffff80 0x37b000000000000000000000 0x28a000000000000000000014 0x220000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h151 : ¬Fits 93 0x1ddfffffffffffffffffff80 0x37b000000000000000000000 0x28a000000000000000000014 0x220000000000000000000110 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h150
private theorem h152 : ¬Fits 93 0x1dffffffffffffffffffff80 0x37b000000000000000000000 0x28a000000000000000000014 0x220000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 93 0x1d7ffffffffffffffffffd80 0x37bbd8000000000000000000 0x280000000000000000000054 0x228800000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x550a72e909193a7861b4094e1b448490c207479a2e50c1d349890c4684c131e713964668508 0 (by decide +kernel) 93
private theorem h154 : ¬Fits 93 0x1d7ffffffffffffffffffd80 0x37b000000000000000000000 0x281400000000000000000054 0x228800000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x13132c6d49a221d5991a64e0d1e6471a1a2d71b1a74c901e5cb8d36a070b0e65490162949c167cc0b1eace8b584469a2e34e2d582c61c302d6272e7458f141d5172264c0b1a54a8f2ea890c146d32d1c65592305541f142c388 0 (by decide +kernel) 93
private theorem h155 : ¬Fits 93 0x1d7ffffffffffffffffffd80 0x37b000000000000000000000 0x280000000000000000000054 0x229944000000000000000000 := by
  exact walk_sound 84 _ _ _ _ 0x583159b1a60a9024ad30f222891a2031393286168e1e2119924716121c2c7aa3a34d1b202d7112c74a9214655aa222c407 0 (by decide +kernel) 93
private theorem h156 : ¬Fits 93 0x1d7fffffffffffffffffff80 0x37b000000000000000000000 0x280000000000000000000054 0x228800000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h153
  · intro e0 bit; exact h154
  · intro e0 e1 bit; exact h155
private theorem h157 : ¬Fits 93 0x1dffffffffffffffffffff80 0x37b000000000000000000000 0x280000000000000000000014 0x228800000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h156
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h158 : ¬Fits 93 0x1dffffffffffffffffffffc0 0x37b000000000000000000000 0x280000000000000000000014 0x220000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h147
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h157
private theorem h159 : ¬Fits 93 0x1dbfffffffffffffffffff00 0x36fdb0000000000000000000 0x294000000000000000000014 0x220000000000000000000088 := by
  exact walk_sound 84 _ _ _ _ 0x17171c6cd8a166900e22b098b1860d8c44b498a366852c1a2c42b546871a386cd0d1684895367059a584060a2c684214e40793423caa32638d1d4484909 0 (by decide +kernel) 93
private theorem h160 : ¬Fits 93 0x1dbfffffffffffffffffff00 0x366c00000000000000000000 0x29e500000000000000000014 0x220000000000000000000088 := by
  exact walk_sound 84 _ _ _ _ 0xd2e98d983a409201c291932274f8c3e7970f142cb28384cf1d1c4530f1230ca5543449e207898e384c4a91a28588 0 (by decide +kernel) 93
private theorem h161 : ¬Fits 93 0x1dbfffffffffffffffffff00 0x366c00000000000000000000 0x294000000000000000000014 0x22880000000000000000008a := by
  exact walk_sound 84 _ _ _ _ 0x5660e0b36646112c649ae3238c1a1a2c4ab323cbad2030f1d186d59016245223044d1b1834b951a6d38f1624c0d2e40b9f1c7150e125cc2a3c3c508 0 (by decide +kernel) 93
private theorem h162 : ¬Fits 93 0x1dbfffffffffffffffffff40 0x366c00000000000000000000 0x294000000000000000000014 0x220000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact h160
  · intro e0 e1 bit; exact h161
private theorem h163 : ¬Fits 93 0x1dffffffffffffffffffff40 0x366c00000000000000000000 0x294000000000000000000014 0x220000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 93 0x1dffffffffffffffffffff40 0x360000000000000000000000 0x295280000000000000000014 0x220000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x159c1c94c132a4c80a1ab0b13347080b2c54714564858a0c5ce11344cf121c28e0f2ab869a5684e8c1624e152644d8e2e745965840506325871a562c30f3e5160a1834d162a4d72c5490bae2e40a263e4878a2c6458c2a5491832b48061a24ca3285559e1e2cc973234d95222c6283638d1a143569756453ae1c30488 0 (by decide +kernel) 93
private theorem h165 : ¬Fits 93 0x1dffffffffffffffffffff40 0x360000000000000000000000 0x294000000000000000000014 0x224400000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x169c3e812a22268b8d18515a01848f0e564c48b20b8e90363d192182cf1a247ca10325c718564060812b55a92a44595284cb2b202472b2a40d2d1c3171e5a4448814a56161a5c62b3830b2c18345a22444aac2438b2d205cf921c2451c1c50d8f3a5c9101a24e93564471a5638e991628406 0 (by decide +kernel) 93
private theorem h166 : ¬Fits 93 0x1dffffffffffffffffffffc0 0x360000000000000000000000 0x294000000000000000000014 0x220000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h163
  · intro e0 bit; exact h164
  · intro e0 e1 bit; exact h165
private theorem h167 : ¬Fits 93 0x1dfffffffffffffffffffdc0 0x361b00000000000000000000 0x280000000000000000000014 0x231000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x5c605983a44694383ce9a1a2c4202650e11345489d5a3860a3e409982a487965c40cac1e285a9303d49f1c50e8e32a478d1664d8c40a080b32b861238a0a0614b8e134a4869b566c5963a8d58c14710243c3c407 0 (by decide +kernel) 93
private theorem h168 : ¬Fits 93 0x1dfffffffffffffffffffdc0 0x360000000000000000000000 0x281400000000000000000014 0x231000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x54acc910eb0d901698d11305170d1e2961d247ca9f243869e347461d5c3c70710b0e903c40f921c3561d1c68c0b185d68e40b080b141ce922cb0d0c36ac80b2a688ac325cd0c28a55ac2e4059b1e8c90d1c28406 0 (by decide +kernel) 93
private theorem h169 : ¬Fits 93 0x1dfffffffffffffffffffdc0 0x360000000000000000000000 0x280000000000000000000014 0x231188000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xa105298bab2e611873c7121a36552191e64d0c1a68c1b242929c58ac68a182d71d207d6111e78da5164060e 0 (by decide +kernel) 93
private theorem h170 : ¬Fits 93 0x1dffffffffffffffffffffc0 0x360000000000000000000000 0x280000000000000000000014 0x231000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h167
  · intro e0 bit; exact h168
  · intro e0 e1 bit; exact h169
private theorem h171 : ¬Fits 93 0x1dffffffffffffffffffffe0 0x360000000000000000000000 0x280000000000000000000014 0x220000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h166
  · intro e0 e1 bit; exact h170
private theorem h172 : ¬Fits 93 0x1fffffffffffffffffffffe0 0x360000000000000000000000 0x280000000000000000000000 0x220000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h173 : ¬Fits 93 0x1ffffffffffffffffffffff0 0x360000000000000000000000 0x280000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 93 0x1effffffffffffffffffff10 0x31e78c000000000000000000 0x2d0000000000000000000000 0x200000000000000000000020 := by
  exact walk_sound 86 _ _ _ _ 0x1e525c9a832a55911c98e913070a122e7961912212151a789a15648f154a8068e34aca182e28f2a1824c16208521026a8b9e367070b 0 (by decide +kernel) 93
private theorem h175 : ¬Fits 93 0x1effffffffffffffffffff10 0x31c600000000000000000000 0x2d5a00000000000000000000 0x200000000000000000000020 := by
  exact walk_sound 86 _ _ _ _ 0x1a5240b2d1ca06a6308d7045a6c71b1a2c41f523d29d2ca089716a4d943444a8a12995171c411141e2021d244cc8d3864827262ce0f345869f4a4cd24302848c 0 (by decide +kernel) 93
private theorem h176 : ¬Fits 93 0x1effffffffffffffffffff10 0x31c600000000000000000000 0x2d0000000000000000000000 0x204000000000000000000020 := by
  exact walk_sound 86 _ _ _ _ 0x2b205478c4248998323868a564c9142a406933048bab20345092ca8c9032b960e1e5ce8c228098d327561c162442c3438c991c30e0e2a648882e6071c503868b54b129f1e90a112eac510106c922203c89c583858c48488113828e13584450b3664c9a2270a112eb090b1078fac3434484 0 (by decide +kernel) 93
private theorem h177 : ¬Fits 93 0x1effffffffffffffffffff90 0x31c600000000000000000000 0x2d0000000000000000000000 0x200000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 93 0x1e7ffffffffffffffffffe90 0x31b180000000000000000000 0x2db400000000000000000000 0x200000000000000000000060 := by
  exact walk_sound 85 _ _ _ _ 0x1504485868a566c6993e4459e386918f2839291287480c1ea4c974e30687504879734386142e4838a2c507964c4c69c5830ca81a1cc2b22610ae583c589 0 (by decide +kernel) 93
private theorem h179 : ¬Fits 93 0x1e7ffffffffffffffffffe90 0x318000000000000000000000 0x2dbdb4000000000000000000 0x200000000000000000000060 := by
  exact walk_sound 85 _ _ _ _ 0x121d244cf8f1c5cb0a3c9498b0e58d9056387965674b871874c0b36a480c2a8539918995ac5060b9146a4e0e326ce2e523898d 0 (by decide +kernel) 93
private theorem h180 : ¬Fits 93 0x1e7ffffffffffffffffffe90 0x318000000000000000000000 0x2db400000000000000000000 0x202000000000000000000060 := by
  exact walk_sound 85 _ _ _ _ 0x4cb159c182d3971e64c8d1c11012266c59a346460d5a94d0c4c6089a16b8d18583458c0824d8f2874d92307c59c5a307043854698563c709466560d162969d166558f2260f8b3c6c6843eac6891858b8f4cb499a2c44a2b2a3cd9b1a40d171a6d40f182c507 0 (by decide +kernel) 93
private theorem h181 : ¬Fits 93 0x1e7fffffffffffffffffff90 0x318000000000000000000000 0x2db400000000000000000000 0x200000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h179
  · intro e0 e1 bit; exact h180
private theorem h182 : ¬Fits 93 0x1effffffffffffffffffff90 0x318000000000000000000000 0x2db400000000000000000000 0x200000000000000000000020 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 93 0x1e7fffffffffffffffffff00 0x33ff30000000000000000000 0x2d000000000000000000005a 0x208000000000000000000020 := by
  exact walk_sound 84 _ _ _ _ 0x2b3c44b192070e891460c0f36b078934b87881898d903a5c78d464498e444879d5c4040a32acb133428d2b1838e1e567c90b 0 (by decide +kernel) 93
private theorem h184 : ¬Fits 93 0x1e7fffffffffffffffffff00 0x339800000000000000000000 0x2d5a0000000000000000005a 0x208000000000000000000020 := by
  exact walk_sound 84 _ _ _ _ 0x142c2cd2a223501a5874c191658c8f1894913326458c5870b22202c6895838a1b36306952e44c2d1e3441b327459c302c413343cf2d283048a 0 (by decide +kernel) 93
private theorem h185 : ¬Fits 93 0x1e7fffffffffffffffffff00 0x339800000000000000000000 0x2d000000000000000000005a 0x20c100000000000000000020 := by
  exact walk_sound 84 _ _ _ _ 0xa531a16607aa3844dab30304ae2e2ce0c1aacb8f307488b1858b0f365d391182c4ab2844b9a122ce95584858c142cb19188970c1c6051c4a6458e329c68c4a48a0a1278b8e343ce1a187570f122971d32b070c30ac7ae1a28588 0 (by decide +kernel) 93
private theorem h186 : ¬Fits 93 0x1e7fffffffffffffffffff80 0x339800000000000000000000 0x2d000000000000000000005a 0x208000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h183
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 93 0x1e7fffffffffffffffffff80 0x318000000000000000000000 0x2d000000000000000000005a 0x228800000000000000000022 := by
  exact walk_sound 85 _ _ _ _ 0x54a571258747ae587078d2674918364841e321cdae10246a93440bae222d19d2a8090f123949a184ce9238b86081c808923c40e2d1c303ab2844b1b161cd14424468840a4e975a6881a38450121e207093aa8d0e365c716504048c1a54f8b30ac70c3a2d68f122108f26594101c50e902eac80d1270d0f32b882b282038a 0 (by decide +kernel) 93
private theorem h188 : ¬Fits 93 0x1e7fffffffffffffffffff90 0x318000000000000000000000 0x2d000000000000000000005a 0x208000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h186
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h187
private theorem h189 : ¬Fits 93 0x1effffffffffffffffffff90 0x318000000000000000000000 0x2d0000000000000000000000 0x208000000000000000000020 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h188
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h190 : ¬Fits 93 0x1effffffffffffffffffffd0 0x318000000000000000000000 0x2d0000000000000000000000 0x200000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact h182
  · intro e0 e1 bit; exact h189
private theorem h191 : ¬Fits 93 0x1fffffffffffffffffffffd0 0x318000000000000000000000 0x2d0000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h190
private theorem h192 : ¬Fits 93 0x1f9ffffffffffffffffffe50 0x307060000000000000000000 0x2d6800000000000000000000 0x200000000000000000000180 := by
  exact walk_sound 85 _ _ _ _ 0x566861930306a93834d8c322c7043c645984e3068a4c58929342cf914e5058c3250795503958b1a2969f225d5941680d1d4e585040c9c98f4e7c79c2a4c6223284917088969f5cb089032609192e4960f2250e8d5aac7a2326c9a15244509 0 (by decide +kernel) 93
private theorem h193 : ¬Fits 93 0x1f9ffffffffffffffffffe50 0x306000000000000000000000 0x2d6d68000000000000000000 0x200000000000000000000180 := by
  exact walk_sound 85 _ _ _ _ 0x159f1c850920850f0f166cd255a4861b345099f3650ea72c38b970c3c8892e58c8b30654a81a30e0b4a7d0285a656a42a70a0f1c593ae382ce133478b255c2c90a 0 (by decide +kernel) 93
private theorem h194 : ¬Fits 93 0x1f9fffffffffffffffffff50 0x306000000000000000000000 0x2d6800000000000000000000 0x200000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h192
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h195 : ¬Fits 93 0x1fdfffffffffffffffffff50 0x306000000000000000000000 0x2d6800000000000000000000 0x200000000000000000000100 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h194
private theorem h196 : ¬Fits 93 0x1fffffffffffffffffffff50 0x306000000000000000000000 0x2d6800000000000000000000 0x200000000000000000000000 := by
  apply split (p:=85) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 93 0x1fffffffffffffffffffff50 0x300000000000000000000000 0x2d7ad0000000000000000000 0x200000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x169240ad41f342d4293410612164cf1d467119d1e7d1942680a213270f2e2688a122c108901aa141a2cb0526122132b3644410489d58b2ea9497564cd0f54a4b145690b2b4674e162e9c81a36804293430b0b0ca89935428a2c3464c1e4e60c1828284ae10248a74c7d0213c7cb2d224078e 0 (by decide +kernel) 93
private theorem h198 : ¬Fits 93 0x1fbfffffffffffffffffff10 0x3000000000000000000000c0 0x2dfda0000000000000000000 0x204000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x2eb8f903040f171c3d00d2e7c7172eb480f108d1103279318224cc9e50612193ea0f93447859f486468c24acb8d2650584329560b186949f389cb90366888e3e54a183a406133c4570e1a5cd11267170e1a10509 0 (by decide +kernel) 93
private theorem h199 : ¬Fits 93 0x1fbfffffffffffffffffff10 0x3000000000000000000000c0 0x2d6800000000000000000000 0x20c100000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xb4f975c5d00e567882b1a609081e5d3982074b101e2519d205cf991644c9e3248aa41c6962c12346241c60d0836412111024e90322568d1894d901a7948d10908aa102460b5058692305471a526849a504c60b58306a62241499186c6262a3849b302570d162020a 0 (by decide +kernel) 93
private theorem h200 : ¬Fits 93 0x1fbfffffffffffffffffff50 0x3000000000000000000000c0 0x2d6800000000000000000000 0x204000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 93 0x1fffffffffffffffffffff50 0x300000000000000000000000 0x2d6800000000000000000000 0x204000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact h200
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h202 : ¬Fits 93 0x1fffffffffffffffffffffd0 0x300000000000000000000000 0x2d6800000000000000000000 0x200000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h197
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 93 0x1effffffffffffffffffff80 0x30c000000000000000000030 0x2fd000000000000000000000 0x210000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x2c56b4d8b3458514563c58c3668619563c52b38b87081a74c20188568e1a895993c80a913428e191a2c7a53e3cb161840c9b3234dad203058958b8a901a58b0a30a498b1cacd8d2c708125c4c50e4a5489c2e445991eac90a109c693302cc12524458c3264618503c688424c91e383082d3055013102ceae1c60c8c22849883e6569a1a28487 0 (by decide +kernel) 93
private theorem h204 : ¬Fits 93 0x1effffffffffffffffffff80 0x300000000000000000000030 0x2fff40000000000000000000 0x210000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xaac2c3901b3e1c62c2a30daa24344223044ba92434e99543c709306099f426d0283e3d2242a40a193825019181cea248446083e70a9a2e6c9202e4040d586c89d346468730603ae1a3058a 0 (by decide +kernel) 93
private theorem h205 : ¬Fits 93 0x1effffffffffffffffffff80 0x300000000000000000000030 0x2fd000000000000000000000 0x218400000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x6959f426939a24452982078b1018b0e1a1639398205cb901e1c6a03c40a9b1430a98244d19414344213644f1c1a74aac2838a991c7c8951e6d0a72c60e0b14b8c1d144cc8c2098d932e6888a506869a524470b2a7479e4a446272c48b941c30c961c6938f142c4164020e2c1a3cda834585a82e28d1714351133670718544468b5a706163230c921e353121a786172238ea6302950f1620389 0 (by decide +kernel) 93
private theorem h206 : ¬Fits 93 0x1effffffffffffffffffffc0 0x300000000000000000000030 0x2fd000000000000000000000 0x210000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h203
  · intro e0 bit; exact h204
  · intro e0 e1 bit; exact h205
private theorem h207 : ¬Fits 93 0x1efffffffffffffffffffdc0 0x301800000000000000000030 0x2d0000000000000000000000 0x231000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xacf1634aca8e3a3c42b3a3899a1a586171a20587567089c1a5480e4070ba51a3cd17182d70d0e2052c303901c2a5888a187cd8e5c4869a34a870a16788143e7059c56b478a5c6061a2e305973028ba824304162e38f1d562c5282234386 0 (by decide +kernel) 93
private theorem h208 : ¬Fits 93 0x1efffffffffffffffffffdc0 0x300000000000000000000030 0x2d1680000000000000000000 0x231000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xe5464d111a849923638518303ce18564060b488499d22546105888c1c5aa10903a30a975484e13243969c265cb8b0c60e8f1e74b0b0e28688 0 (by decide +kernel) 93
private theorem h209 : ¬Fits 93 0x1efffffffffffffffffffdc0 0x300000000000000000000030 0x2d0000000000000000000000 0x231188000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x4d68f4ca0fa23e64b2e2a6931f1c797101ea8f1e3e4888c526c7133238b871659715187c6143428cad1e2cc1d227d70f161c40d 0 (by decide +kernel) 93
private theorem h210 : ¬Fits 93 0x1effffffffffffffffffffc0 0x300000000000000000000030 0x2d0000000000000000000000 0x231000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h207
  · intro e0 bit; exact h208
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 93 0x1effffffffffffffffffffd0 0x300000000000000000000030 0x2d0000000000000000000000 0x210000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h210
private theorem h212 : ¬Fits 93 0x1fffffffffffffffffffffd0 0x300000000000000000000000 0x2d0000000000000000000000 0x210000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h213 : ¬Fits 93 0x1ffffffffffffffffffffff0 0x300000000000000000000000 0x2d0000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h191
  · intro e0 bit; exact h202
  · intro e0 e1 bit; exact h212
private theorem h214 : ¬Fits 93 0x1fffffffffffffffffffff80 0x33de60000000000000000000 0x280000000000000000000000 0x240000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x5c7881930386953c3cfa6223841c2050c8f2a608923e50588205ce181a9d124403050734a8d0d3470d9a1a30c0f285c8195c407074e58798364039c284451a5c30d1c5650588444ca123cb87112c5c39f3828f281e34f1f5c80809 0 (by decide +kernel) 93
private theorem h215 : ¬Fits 93 0x1fffffffffffffffffffff80 0x339800000000000000000000 0x28a000000000000000000000 0x240000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x16233874a2e2e48e1c262559e1a68a10122d597227570e1a58b0b34a480d122971f1e6cf89205cd8934ac78c164cd0b30ac70d365c6a1583449c40a4c0c142139726656111c6462b20b14ab30409202844e8c5654a12464c60814b8d903468d8a165c6971c5d58f14304931cb52942224e1a3a30511344d492146159016348182468a8c124ce2c1c2ce8b2c6c49926b850c266cfab3434407 0 (by decide +kernel) 93
private theorem h216 : ¬Fits 93 0x1fffffffffffffffffffff80 0x339800000000000000000000 0x280000000000000000000000 0x249000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x84995326cf94223c9141828c2a3a40d90424c60b128cc90385460f305c61d464070b106d4181c64c0e32647081660d0b38b880d14649251c44d99383ca1b429c78c1478fa24040487 0 (by decide +kernel) 93
private theorem h217 : ¬Fits 93 0x1fffffffffffffffffffffc0 0x339800000000000000000000 0x280000000000000000000000 0x240000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h214
  · intro e0 bit; exact h215
  · intro e0 e1 bit; exact h216
private theorem h218 : ¬Fits 93 0x1effffffffffffffffffff40 0x336600000000000000000000 0x294000000000000000000000 0x240000000000000000000024 := by
  exact walk_sound 86 _ _ _ _ 0x2b5a5080b285c98a307071a564868c585091a263071a2e34d2a1e305153434b2a2830c21546858612b551a28584981c185ac56b961a1a2ca1b1c58c901624b991264b091c5cd8e3eb078a18acc1134846093825711166492b1c44a1c22a858e12194182074523283089f18b87183048c0a524c688 0 (by decide +kernel) 93
private theorem h219 : ¬Fits 93 0x1effffffffffffffffffff40 0x330000000000000000000000 0x295280000000000000000000 0x240000000000000000000024 := by
  exact walk_sound 86 _ _ _ _ 0x56547133e4042736590122034c9b227168d144cd0d2c8868f0cacd13584451a5858f8c102ca961e54c0c1a70ba91e18c2a1c3451730508aa54b8c16467481834286a22044d9d1a7471d283c308168560d267060e3e4089a1864a102cb488610292962438a161080ba92228998247158e1818589 0 (by decide +kernel) 93
private theorem h220 : ¬Fits 93 0x1effffffffffffffffffff40 0x330000000000000000000000 0x294000000000000000000000 0x244800000000000000000024 := by
  exact walk_sound 86 _ _ _ _ 0xa8ea83050b2a3244c98143151618557141c2149b1a74b8c1ca4c0d2a98711102d6ac2c6060f585c916464c68a4864917564061e38b478b10a0d0e326478c524c90e3a5889d54b0808162542728386912c3891426246282c4491f16656ac20304201e50c171a38b161e58f121c20c9e1eb95121a74594129cc10385c48c3aac7ae1634506 0 (by decide +kernel) 93
private theorem h221 : ¬Fits 93 0x1effffffffffffffffffffc0 0x330000000000000000000000 0x294000000000000000000000 0x240000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h218
  · intro e0 bit; exact h219
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 93 0x1fffffffffffffffffffffc0 0x330000000000000000000000 0x294000000000000000000000 0x240000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h221
private theorem h223 : ¬Fits 93 0x1efffffffffffffffffffec0 0x333300000000000000000000 0x280000000000000000000028 0x252000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x172e1e44599342c6a92c3ce281c40512567889d38491101a28e1c1e6968c1c243a13240d9d123d41d307891016ace102cb878d4854a195238807386479954405971ea480b46b86071260c951c488204a449ae5a50506 0 (by decide +kernel) 93
private theorem h224 : ¬Fits 93 0x1efffffffffffffffffffec0 0x330000000000000000000000 0x282800000000000000000028 0x252000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x545d01b5870796384868654549173c3969b185d59016184aa344ce9b12656910c3551c2e7c88e34b4696583848616296971c68d0b18b0c8e40587063ca488b1244c0c28b080e406d510302c99344448191c6c48c1ea0c0f2a5c69b342430b34a4c0b52695891c30507 0 (by decide +kernel) 93
private theorem h225 : ¬Fits 93 0x1efffffffffffffffffffec0 0x330000000000000000000000 0x280000000000000000000028 0x252520000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x16aa5894794209871132b8a165028c0d546c99f2e3c38c565c99c243888958708172a4c89a1eb890e2a9c728562848c0c7d60d3c389a01a5540f18290912464c8f1864b2b203848b 0 (by decide +kernel) 93
private theorem h226 : ¬Fits 93 0x1effffffffffffffffffffc0 0x330000000000000000000000 0x280000000000000000000028 0x252000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h223
  · intro e0 bit; exact h224
  · intro e0 e1 bit; exact h225
private theorem h227 : ¬Fits 93 0x1fffffffffffffffffffffc0 0x330000000000000000000000 0x280000000000000000000000 0x252000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h226
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h228 : ¬Fits 93 0x1fffffffffffffffffffffe0 0x330000000000000000000000 0x280000000000000000000000 0x240000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h217
  · intro e0 bit; exact h222
  · intro e0 e1 bit; exact h227
private theorem h229 : ¬Fits 93 0x1f7fffffffffffffffffff20 0x30e180000000000000000000 0x2a8000000000000000000000 0x240000000000000000000048 := by
  exact walk_sound 86 _ _ _ _ 0x4e60696263ca1622246153c30c161824d92564478514a4a0d2c6088e5a6c7994a4869b2a289ab1c30e1034acb85122d4991c706953c3851b32647991eac809165c82d3a3cc8f3c4880a3034f922030e2e1c2c4855a3cb8b2650898523828c2e60515562c7094a4c91d3424594342cd2e203051b3224da81e289a9223c4a95640688 0 (by decide +kernel) 93
private theorem h230 : ¬Fits 93 0x1f7fffffffffffffffffff20 0x30c000000000000000000000 0x2ad500000000000000000000 0x240000000000000000000048 := by
  exact walk_sound 86 _ _ _ _ 0x486068f3a545a43260e281a3c62c2249009325940f1834da8266158f185d41b341458a4c68820342461a2e24c28203451220616273a589122254e0b364c92d2030723283cc9b1e2ca14206939114313973634d8d345450c3488a0c1c4852d1a2c488 0 (by decide +kernel) 93
private theorem h231 : ¬Fits 93 0x1f7fffffffffffffffffff20 0x30c000000000000000000000 0x2a8000000000000000000000 0x244800000000000000000048 := by
  exact walk_sound 86 _ _ _ _ 0xa55aa2e34e0b2c5871258b4e0b18715161ca8c0d325c68c2e60695424c70b12b4a942435513205d6911c24c9c246158f1c2d59a1a5ca901858d0c2eb4a0b148cb142cb888c30b070c5c34589109962c304852e265161b1e315162464e0b18656101a24ca3209c52628385a62e7070c4868899343859c3830d2e1e2c4ac3244b262840c983238f9d22a090e305d59e1e28405 0 (by decide +kernel) 93
private theorem h232 : ¬Fits 93 0x1f7fffffffffffffffffffa0 0x30c000000000000000000000 0x2a8000000000000000000000 0x240000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h229
  · intro e0 bit; exact h230
  · intro e0 e1 bit; exact h231
private theorem h233 : ¬Fits 93 0x1fffffffffffffffffffffa0 0x30c000000000000000000000 0x2a8000000000000000000000 0x240000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 93 0x1fffffffffffffffffffff20 0x306000000000000000000000 0x2aaa00000000000000000000 0x240000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x4e4c918283859e523c61238b109a3e4091f147461e2c2458d586081a32286933244a171c24c18523850c10a4c8c2a5c78d105cf8d324c80e14a0d92363cf111a2ce933e4459540457081430485 0 (by decide +kernel) 93
private theorem h235 : ¬Fits 93 0x1fffffffffffffffffffff20 0x300000000000000000000000 0x2aff54000000000000000000 0x240000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xf192464c8b2080e1a147930f1638b175068c8f56a8c992c60f2a465cb0d3e5891a2625516267cb1012b8e2e202050c 0 (by decide +kernel) 93
private theorem h236 : ¬Fits 93 0x1fffffffffffffffffffff20 0x300000000000000000000000 0x2aaa00000000000000000000 0x244800000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x1d5288991148cb8d343c61e2e48a9e1c68825243c60b3a549113838e124a4c80c325cc8e3aa0f9e54b0a9d1ab4f0d2c7c5880a3c509 0 (by decide +kernel) 93
private theorem h237 : ¬Fits 93 0x1fffffffffffffffffffffa0 0x300000000000000000000000 0x2aaa00000000000000000000 0x240000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h234
  · intro e0 bit; exact h235
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 93 0x1f7fffffffffffffffffff80 0x300000000000000000000060 0x2bd400000000000000000000 0x249000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xb4d1b5c98f131694c913a6c88c1270814363ce91564068a4c608172c345133a34d202238595324cfa3368149b1e5cb8f1644488 0 (by decide +kernel) 93
private theorem h239 : ¬Fits 93 0x1f7fffffffffffffffffff80 0x300000000000000000000060 0x2a8000000000000000000000 0x25b480000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x7293a5c915344559c206871d2a4862a584c90b566098c545491b2c4459b342ca2b24283891a696201c4859a36406aa3840ba7223849436410ab2230b9b186d28e1a283aa2e6902a3234e9d142c899303882d363d61c2e8088e18255161a54c8d1478d9a4a3480b2c68619243c52938b461b2e7d18a1624388 0 (by decide +kernel) 93
private theorem h240 : ¬Fits 93 0x1f7fffffffffffffffffffa0 0x300000000000000000000060 0x2a8000000000000000000000 0x249000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 93 0x1fffffffffffffffffffffa0 0x300000000000000000000000 0x2a8000000000000000000000 0x249000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h242 : ¬Fits 93 0x1fffffffffffffffffffffe0 0x300000000000000000000000 0x2a8000000000000000000000 0x240000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h233
  · intro e0 bit; exact h237
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 93 0x1fbfffffffffffffffffff40 0x31e300000000000000000000 0x2800000000000000000000a0 0x264000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x5969844b8e1c1c50d081454d8a2e9c80c1a8081524b478e3c546233a4842e14345ae50655a75c38a1b1a28c181e614921431513244cb12186cc0a30a480b1a256152468e0c147570f16a8d9234ac90c2654898524451a583cc18525860d1084d9134b07102e5861c48406895684716343879d3844f921e28a19145550f206d60e34a468a122162b28986901eb88ad5c58586 0 (by decide +kernel) 93
private theorem h244 : ¬Fits 93 0x1fbfffffffffffffffffff40 0x306000000000000000000000 0x2800000000000000000000a0 0x277200000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x4880e1e4ab0f0e346c81734385095458a1c5c4868f58646162c48719303cd0d3848709161919c1c3c8952074e8930b480b1a50a133630d931e2ce0e36586942c4882a2428ba3207170a1824308 0 (by decide +kernel) 93
private theorem h245 : ¬Fits 93 0x1fbfffffffffffffffffff60 0x306000000000000000000000 0x2800000000000000000000a0 0x264000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h243
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h244
private theorem h246 : ¬Fits 93 0x1fffffffffffffffffffff60 0x306000000000000000000000 0x280000000000000000000000 0x264000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h245
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h247 : ¬Fits 93 0x1fbfffffffffffffffffff20 0x3000000000000000000000c0 0x28f140000000000000000000 0x264000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x2eb0c0c385480f2caca9b32ac60f1c9cb942c909103c5cd0c54a0f1028acb0a225cb8916510895270297224050c1c6961432a8e9b56645982e4460e527079d323071d303cd292238589509d718382c68d2e7461e32385895264816344061d302570c1628288 0 (by decide +kernel) 93
private theorem h248 : ¬Fits 93 0x1fbfffffffffffffffffff20 0x3000000000000000000000c0 0x285000000000000000000000 0x26d900000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0xb4c9a5c60b9254847932a5051142648913c3d41c2a74a10142531720b0b911c64d8b2a9488e14b0b8e2a8890f2a605ac288569c1828488 0 (by decide +kernel) 93
private theorem h249 : ¬Fits 93 0x1fbfffffffffffffffffff60 0x3000000000000000000000c0 0x285000000000000000000000 0x264000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h247
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 93 0x1fffffffffffffffffffff60 0x300000000000000000000000 0x285000000000000000000000 0x264000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h251 : ¬Fits 93 0x1fffffffffffffffffffff60 0x300000000000000000000000 0x280000000000000000000000 0x264c80000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x2454b9e424501d3e815982c54b1f5030e9f42549a54a4ca91484c914506cc173284b181a312182c64a9d1e3860b4a58a963e54a133e61393186c6ab323941f2cac70d0c2c4aa3e74d1c42acc111254a93527cd26204448b24b8c90384ce11242cda33240c98227150c162440a 0 (by decide +kernel) 93
private theorem h252 : ¬Fits 93 0x1fffffffffffffffffffffe0 0x300000000000000000000000 0x280000000000000000000000 0x264000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h246
  · intro e0 bit; exact h250
  · intro e0 e1 bit; exact h251
private theorem h253 : ¬Fits 93 0x1ffffffffffffffffffffff0 0x300000000000000000000000 0x280000000000000000000000 0x240000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h228
  · intro e0 bit; exact h242
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 93 0x1ffffffffffffffffffffff8 0x300000000000000000000000 0x280000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h173
  · intro e0 bit; exact h213
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 93 0x1ffffffffffffffffffffffc 0x300000000000000000000000 0x200000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h254
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h256 : ¬Fits 93 0x1ffffffffffffffffffffffe 0x200000000000000000000000 0x200000000000000000000000 0x200000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h255
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 93 3 := initial h256
end KG93At93

namespace KB93
theorem forced_93 : ¬TargetSums.Avoidable 93 3 := KG93At93.result
end KB93


theorem TargetSums.composite_93 : TargetSums.composite_93.Statement := KB93.forced_93
