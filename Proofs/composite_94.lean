import TargetSums.Statements

namespace KS94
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
end KS94

namespace KS94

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

end KS94

namespace KS94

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
end KS94

namespace KG94At94
open KS94
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 94 0x3ffffffffffffffffeffefb0 0x7fffffffffffc00000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x790389cf91102ce9a46849143c1cf96225d39f20485a33a3509124797ae 0 (by decide +kernel) 94
private theorem h1 : ¬Fits 94 0x3fffffbffffffffffe7fefb0 0x7fffffffffff800000000000 0x400000400000000000000000 0x400000000000000001000000 := by
  exact walk_sound 86 _ _ _ _ 0x1312282969c329889f2aacd075c7959f2cb92a01e4d4a8483481f2869728369cb2f 0 (by decide +kernel) 94
private theorem h2 : ¬Fits 94 0x3fffffbffffffffffe7fefb0 0x7fffffc00000000000000000 0x400000c00000800000000000 0x400000000000000001000000 := by
  exact walk_sound 86 _ _ _ _ 0x94f091e6962b547089a36b571026548212698d2d328d00a523cd2a4e48d92286d6951c4cd99383ce2d0a9479c209c9963a7d32f 0 (by decide +kernel) 94
private theorem h3 : ¬Fits 94 0x3fffffbffffffffffe7fefb0 0x7fffffc00000000000000000 0x400000400000000000000000 0x400000800000000001000002 := by
  exact walk_sound 86 _ _ _ _ 0x214a38eaa3e4ce1f207159b12b4aa4202d50752a48995a40a9a5898eaa38ad69d2650cad36449102878996 0 (by decide +kernel) 94
private theorem h4 : ¬Fits 94 0x3fffffbffffffffffeffefb0 0x7fffffc00000000000000000 0x400000400000000000000000 0x400000000000000001000000 := by
  apply split (p:=23) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 94 0x3ffffffffffffffffeffefb0 0x7fffffc00000000000000000 0x400000400000000000000000 0x400000000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 94 0x3fffffffffffffffffffefb0 0x7fffffc00000000000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 94 0x3ffbffffffffffffffffe7b0 0x7fffff800000000000000000 0x400400000000000000000000 0x400000000000000000001000 := by
  exact walk_sound 87 _ _ _ _ 0x3250b0f2e5549c2294b0d28709102a6932e2624c1a447081a2c98a0808811115c48389509081c207882046343931278f963a64c08509171144ac917107551e30807a628247083420e284ca90a138452ad201c7a55aa0a8a 0 (by decide +kernel) 94
private theorem h8 : ¬Fits 94 0x3ffbffffffffffffffffe7b0 0x7ffc00000000000000000000 0x400c00800000000000000000 0x400000000000000000001000 := by
  exact walk_sound 87 _ _ _ _ 0x546c7932c38995265478d46a101d12a048e289511312207951abd2a2487519a323cc1b1c8970d20712a132996875678517 0 (by decide +kernel) 94
private theorem h9 : ¬Fits 94 0x3ffbffffffffffffffffe7b0 0x7ffc00000000000000000000 0x400400000000000000000000 0x400800000000000000001002 := by
  exact walk_sound 87 _ _ _ _ 0x244eb8d1b266cd9a26203924c48899285c7af445d0951e386943c81594367ca8954a0e953490a9c2a78828305d018326069038853172cb889a3a249a61e382ae2a6968f0a78da95a4c207424ca114c48a95227139e58504852870ba35e44c9e34a098720851245c4840a 0 (by decide +kernel) 94
private theorem h10 : ¬Fits 94 0x3ffbffffffffffffffffefb0 0x7ffc00000000000000000000 0x400400000000000000000000 0x400000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 94 0x3fffffffffffffffffffefb0 0x7ffc00000000000000000000 0x400400000000000000000000 0x400000000000000000000000 := by
  apply split (p:=82) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 94 0x3fffffffffffffffffffffb0 0x7ffc00000000000000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h13 : ¬Fits 94 0x3efffffffffffffffffffd80 0x7fffffc00000000000000000 0x410000000000000000000000 0x400000000000000000000040 := by
  exact walk_sound 86 _ _ _ _ 0x78ba42e4498e2834f9a26606871c511103ca0524302cc933c750994875217107c59d524460e40507223c40a2a5c40b281c5951e5c605244468a2e10a8c1c4c79012 0 (by decide +kernel) 94
private theorem h14 : ¬Fits 94 0x3efffffffffffffffffffd80 0x7fff80000000000000000000 0x412080000000000000000000 0x400000000000000000000040 := by
  exact walk_sound 86 _ _ _ _ 0x8124a3470d143889050343a52c4511e363558d22ad1273c5491a5eb86a52a70ba32c2111a3a5119a2634ba2467070f 0 (by decide +kernel) 94
private theorem h15 : ¬Fits 94 0x3efffffffffffffffffffd80 0x7fff80000000000000000000 0x410000000000000000000000 0x402000000000000000000040 := by
  exact walk_sound 86 _ _ _ _ 0x2b5a9939720788983438ca3242c79e3270e0e1650d11542c797249470f304462d142c69f2858d941c34c9328a9711161cc171e48d1a505099b3858b13163529a341cc134c4838a3465494187ca973c3c70c2e745983a385243a65216201d61d1c54e8e0e64baa2628a1a4a7d21e227511f3c8cc24526c688 0 (by decide +kernel) 94
private theorem h16 : ¬Fits 94 0x3effffffffffffffffffff80 0x7fff80000000000000000000 0x410000000000000000000000 0x400000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 94 0x3effffffffffffffffffff80 0x7ff800000000000000000000 0x451000000000000000000000 0x400000000000000000000040 := by
  exact walk_sound 87 _ _ _ _ 0x4c589191c58c9110bcb9a106948820a0a09547091c3220ea3282470736644985630aa5262441e289498928949ab1220390503d4193060f941cb0d0e30b0a10169c7953838e914e407092c8079a50307083070b233034c9a36411973288887324559a2a6d5151e5080818317124880d1e505858a 0 (by decide +kernel) 94
private theorem h18 : ¬Fits 94 0x3affffffffffffffffffff00 0x7ffff0000000000000000000 0x410000000000000000000010 0x440000000000000000000044 := by
  exact walk_sound 85 _ _ _ _ 0x50a8e122c68a08288072b2290d9014b8e123838e16202971a3828a2e24384125c58b2c28b8c0c 0 (by decide +kernel) 94
private theorem h19 : ¬Fits 94 0x3affffffffffffffffffff00 0x7ff800000000000000000000 0x418200000000000000000010 0x440000000000000000000044 := by
  exact walk_sound 85 _ _ _ _ 0xb149b1e313141e7870b4c40a191e64ba7263c58a18acd91585c7144a5860a34588164e44616563d40c142c4273648c192030d974c4468a5e44a1a5c346195a3c5083a6138f1a74baa5a6908c20788162a6c88836b090c16810143050790387c721242cd1d5850689 0 (by decide +kernel) 94
private theorem h20 : ¬Fits 94 0x3affffffffffffffffffff00 0x7ff800000000000000000000 0x410000000000000000000010 0x448800000000000000000044 := by
  exact walk_sound 85 _ _ _ _ 0x30a55af5a745195e5c508246cd8a20a4f1a1a98992343442a2444c141c20e9b1c51311103051f245081b1a6562e20304a23258c9d2024a9d1c7ca8f109c816546c41c4c704095274b261c20d262024616565491d2c347895c5050b 0 (by decide +kernel) 94
private theorem h21 : ¬Fits 94 0x3affffffffffffffffffff80 0x7ff800000000000000000000 0x410000000000000000000010 0x440000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 94 0x3effffffffffffffffffff80 0x7ff800000000000000000000 0x410000000000000000000000 0x440000000000000000000044 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 94 0x3effffffffffffffffffff90 0x7ff800000000000000000000 0x410000000000000000000000 0x400000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 94 0x3cf7fffffffffffffffff780 0x7ffffe000000000000000000 0x430800000000000000000000 0x400000000000000000000860 := by
  exact walk_sound 84 _ _ _ _ 0x140f2a7861d12b870d386cb161e24caa1a303ae3a50d115c486072c709175a4c70930606181a44397307471b42412a2469179210952153494a8f3a60b922eb870940695193c8d42742b4a0a 0 (by decide +kernel) 94
private theorem h25 : ¬Fits 94 0x3cf7fffffffffffffffff780 0x7f0fe0000000000000000000 0x473880000000000000000000 0x400000000000000000000860 := by
  exact walk_sound 84 _ _ _ _ 0xb4f903838c1d3c3039c5a708aa323501e1220f15126938e145970d5c2839b3ab8893445049e582840f 0 (by decide +kernel) 94
private theorem h26 : ¬Fits 94 0x3cf7fffffffffffffffff780 0x7f0fe0000000000000000000 0x430800000000000000000000 0x4400000000000000000008e6 := by
  exact walk_sound 84 _ _ _ _ 0xa292e3cead2240d1e205d5911470e2e1c204ab3c40c2e2028d941c713911820d8e307051c1e84a0e123cf1f4468687 0 (by decide +kernel) 94
private theorem h27 : ¬Fits 94 0x3cf7fffffffffffffffff790 0x7f0fe0000000000000000000 0x430800000000000000000000 0x400000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 94 0x3cfffffffffffffffffff790 0x7f0fe0000000000000000000 0x430800000000000000000000 0x400000000000000000000060 := by
  apply split (p:=83) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 94 0x3cfffffffffffffffffff790 0x7f0000000000000000000000 0x430861000000000000000000 0x400000000000000000000060 := by
  exact walk_sound 86 _ _ _ _ 0x9a7505c71b342861b3a60eab1e3869a1e68aa312509a226b94135ab109b4e988a74e44b10 0 (by decide +kernel) 94
private theorem h30 : ¬Fits 94 0x3cfffffffffffffffffff790 0x7f0000000000000000000000 0x430800000000000000000000 0x400800000000000000000060 := by
  exact walk_sound 86 _ _ _ _ 0x15a03a61514267c70a5a9891c3434609566890e3234d0e38304983644d2a2230508546c7171e64b991a28c9914657121e2151f1e81591206960d38a8c221028487 0 (by decide +kernel) 94
private theorem h31 : ¬Fits 94 0x3cffffffffffffffffffff90 0x7f0000000000000000000000 0x430800000000000000000000 0x400000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 94 0x3effffffffffffffffffff90 0x7f0000000000000000000000 0x430800000000000000000000 0x400000000000000000000040 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 94 0x3cfffffffffffffffffffb80 0x7ffffc000000000000000000 0x410000000000000000000020 0x420000000000000000000042 := by
  exact walk_sound 85 _ _ _ _ 0xf982664c9a0e3079b3a6c398564c40d488c7974e48a15304111e283c49f346cc983aa0e0e 0 (by decide +kernel) 94
private theorem h34 : ¬Fits 94 0x3cfffffffffffffffffffb80 0x7ff000000000000000000000 0x411040000000000000000020 0x420000000000000000000042 := by
  exact walk_sound 85 _ _ _ _ 0x4c6069c2a3c7132a706a556487885060b1826407ac3234a282230e261c2d29c269c90c1c207222c5958c1c695901620391307cc07165d5131c588931cb56193a2c8193e30f191c2c797546c697585861634450a74440589 0 (by decide +kernel) 94
private theorem h35 : ¬Fits 94 0x3cfffffffffffffffffffb80 0x7ff000000000000000000000 0x410000000000000000000020 0x421080000000000000000042 := by
  exact walk_sound 85 _ _ _ _ 0x195450e9c2eacd8c38605882860c8b324d310162039b2260d8b344d0921a207262e30b9e203931126646235838688526081e1e9c98c1c60d0d389870c101ce15247859e3260f0e0e70ba1202c8a520a06933270da5341c789 0 (by decide +kernel) 94
private theorem h36 : ¬Fits 94 0x3cffffffffffffffffffff80 0x7ff000000000000000000000 0x410000000000000000000020 0x420000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 94 0x3cffffffffffffffffffff80 0x7f0000000000000000000000 0x451000000000000000000022 0x420000000000000000000042 := by
  exact walk_sound 86 _ _ _ _ 0x151d5464695565c82b364c58754548972e4868d2c6c61f1a5860b0e20aa73048d1d1820baa266948c10384954e4c59e185cc8f3eac9081a7092f264142d487469c163d117287c99424205973e30f271e2c48e506879a2c248283644fa822384281a58d893a706882a71610181cf2c40787192c34fa52030796421d2272440c9a2a9c6101c5ce27304458a 0 (by decide +kernel) 94
private theorem h38 : ¬Fits 94 0x38fffffffffffffffffffd80 0x7f3f80000000000000000000 0x410000000000000000000030 0x462000000000000000000046 := by
  exact walk_sound 84 _ _ _ _ 0x4e607a038454901635594206d00b0e6d5931a216ac3638d19182c6963838d2e1c3041f1c58d883c5870b345c69a4e4058c0e74c9450389ac3c3ceae1834d1c508080a 0 (by decide +kernel) 94
private theorem h39 : ¬Fits 94 0x38fffffffffffffffffffd80 0x7f0000000000000000000000 0x412080000000000000000030 0x462000000000000000000046 := by
  exact walk_sound 84 _ _ _ _ 0x565c62f2a4469a3628ba12c345953c30d1a1634b1b187950e169c5085c68721362c61e3eac88f1464aa01c490aa3a6161b2064b8b2230407 0 (by decide +kernel) 94
private theorem h40 : ¬Fits 94 0x38fffffffffffffffffffd80 0x7f0000000000000000000000 0x410000000000000000000030 0x462310000000000000000046 := by
  exact walk_sound 84 _ _ _ _ 0x159e3c6139d1c70d131e88d914c4880754807a03c1c50b1e5881b2e3c719423cba42620daf1e8080f101c6ae5a70828324cc921e284202064d2e1e2cd2d242038c 0 (by decide +kernel) 94
private theorem h41 : ¬Fits 94 0x38ffffffffffffffffffff80 0x7f0000000000000000000000 0x410000000000000000000030 0x462000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 94 0x3cffffffffffffffffffff80 0x7f0000000000000000000000 0x410000000000000000000020 0x462000000000000000000046 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h43 : ¬Fits 94 0x3cffffffffffffffffffff90 0x7f0000000000000000000000 0x410000000000000000000020 0x420000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 94 0x3effffffffffffffffffff90 0x7f0000000000000000000000 0x410000000000000000000000 0x420000000000000000000042 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 94 0x3effffffffffffffffffffb0 0x7f0000000000000000000000 0x410000000000000000000000 0x400000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 94 0x3fffffffffffffffffffffb0 0x7f0000000000000000000000 0x410000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 94 0x3ffffffffffffffffffffff0 0x7f0000000000000000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h48 : ¬Fits 94 0x37fffffffffffffffffff760 0x7fffffe00000000000000000 0x480000000000000000000000 0x400000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x78c242a352a12a953101e48c88368cc272a4ca150a8149f4438c204698e102ebcf2e58206a754556992e3ce26269c8144a7911d3ea8915469872924b1796 0 (by decide +kernel) 94
private theorem h49 : ¬Fits 94 0x37fffffffffffffffffff760 0x7fff00000000000000000000 0x480900000000000000000000 0x400000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0xa028d108c48a10a09153e509153ea4e112674c2e1825697545170956897050c28c1b209862d1e90c9d506868e 0 (by decide +kernel) 94
private theorem h50 : ¬Fits 94 0x37fffffffffffffffffff760 0x7fff00000000000000000000 0x480000000000000000000000 0x400800000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x1d54b16af326860d186090f3498a8d1461420266151320151982a68a0e185ca0e3488a110c996981e58e103a6068a34685174e4069a5644e90526c28c2c6519c22548231e607a22e306a35c50488 0 (by decide +kernel) 94
private theorem h51 : ¬Fits 94 0x37ffffffffffffffffffff60 0x7fff00000000000000000000 0x480000000000000000000000 0x400000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 94 0x377fffffffffffffffffff20 0x7ffe00000000000000000000 0x489000000000000000000000 0x400000000000000000000088 := by
  exact walk_sound 86 _ _ _ _ 0x2a5848d113aa900f302cb935a44d1010948912e6d39128344173234a95201502a245d3120a2ce1c167d4911c6ce2832144954e6c919445879d24a4b1c566460a 0 (by decide +kernel) 94
private theorem h53 : ¬Fits 94 0x377fffffffffffffffffff20 0x7f8000000000000000000000 0x49b240000000000000000000 0x400000000000000000000088 := by
  exact walk_sound 86 _ _ _ _ 0x2c3640c99143d7982c68b0a202d51822786181a2cb8d2e30baa1a2c50856707ac3a3889d24a480e4434d95563c61b5465114382c72c2c288880a34b9e165cd0b1064d8f32ac8080a5cd8838a880b32a88ab16145124c4c6ad3c610152660c8f2430d2d2e28b9a1434f972c68baa1434809 0 (by decide +kernel) 94
private theorem h54 : ¬Fits 94 0x367fffffffffffffffffff00 0x7ffc00000000000000000000 0x489000000000000000000048 0x41000000000000000000008a := by
  exact walk_sound 84 _ _ _ _ 0x98a9230586964c3c48c2e50814543441332b50144e4c81f3e3c40c48508273e20da828385a91c58d8d3a497101624e903424a261e2c42b5a5c71c5840691285cc9c566060a 0 (by decide +kernel) 94
private theorem h55 : ¬Fits 94 0x367fffffffffffffffffff00 0x7f8000000000000000000000 0x4ad48000000000000000004a 0x41000000000000000000008a := by
  exact walk_sound 84 _ _ _ _ 0x6949a1870b8f1a74b18182892920ac60d3ca528c1e393142644e0e3cac78d362561136ad6a92a30e0b20ad68e3a45397244d2911c2452b5a64e8b1eb87192c9c90d1480698366068b305472e1e30488 0 (by decide +kernel) 94
private theorem h56 : ¬Fits 94 0x367fffffffffffffffffff00 0x7f8000000000000000000000 0x489000000000000000000048 0x43080000000000000000008e := by
  exact walk_sound 84 _ _ _ _ 0xad51c3074592567099d32307a7323cb2c20445293244b97162969528687122030c1c2081490182561d20704ad2434c9918695131a68caf1aad6ae16245221260c0f36b478916a0c9a1a7168f126cdaa322c508 0 (by decide +kernel) 94
private theorem h57 : ¬Fits 94 0x367fffffffffffffffffff20 0x7f8000000000000000000000 0x489000000000000000000048 0x41000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 94 0x377fffffffffffffffffff20 0x7f8000000000000000000000 0x489000000000000000000000 0x41000000000000000000008a := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h59 : ¬Fits 94 0x377fffffffffffffffffff60 0x7f8000000000000000000000 0x489000000000000000000000 0x400000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 94 0x37ffffffffffffffffffff60 0x7f8000000000000000000000 0x489000000000000000000000 0x400000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 94 0x377fffffffffffffffffff20 0x7ffe00000000000000000000 0x480000000000000000000090 0x408000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x159e1c4851e343cc211634f193a28ba724346293034b981c40ea020a490a5a5860926bc52a4a4c88c58547a02c3848b5840d18504851b564048d544c9143638e96126559114310112a6cf0a16a8f163e54709387569a1a21297245cd1112b0b9a2030d1718855921e20c2a2a44e112a2901a2cb8a0d367861d40b57101c78b9d263c719503d7925658585 0 (by decide +kernel) 94
private theorem h62 : ¬Fits 94 0x367fffffffffffffffffff00 0x7ffc00000000000000000000 0x492000000000000000000092 0x408000000000000000000048 := by
  exact walk_sound 84 _ _ _ _ 0x346069a4c4050f34a90145054814283840b4664b9c165c68a3238b8a3a9890b103151324b4e8e3a7459a4a4050d584ca9c2a3451732291a91c2c41a5264d215260609 0 (by decide +kernel) 94
private theorem h63 : ¬Fits 94 0x367fffffffffffffffffff00 0x7f8000000000000000000000 0x4b6900000000000000000096 0x408000000000000000000048 := by
  exact walk_sound 84 _ _ _ _ 0x2b34746902e78614283458c2c8071c205868b369c68a24788191c5860d2e6061d543868a522921b5e2948c1c2c4a63a3ce97243089d20b470d362d6923ca4f1a4e48a16265450d546c71d2e9478c202551b1cb169726b480a1e84a97345c68a26b492d1638488 0 (by decide +kernel) 94
private theorem h64 : ¬Fits 94 0x367fffffffffffffffffff00 0x7f8000000000000000000000 0x492000000000000000000092 0x42840000000000000000004a := by
  exact walk_sound 84 _ _ _ _ 0x5478b155a6071b3234596587c5992c2c50f5454796303c6a92450e2b1e30508526489830446973434e141e2842f324ce931c34b2b1eac60a16a152d267479a322cd2d1e2052d385158f1461399245cba94040609 0 (by decide +kernel) 94
private theorem h65 : ¬Fits 94 0x367fffffffffffffffffff20 0x7f8000000000000000000000 0x492000000000000000000092 0x408000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 94 0x377fffffffffffffffffff20 0x7f8000000000000000000000 0x492000000000000000000092 0x408000000000000000000008 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 94 0x377fffffffffffffffffff20 0x7f8000000000000000000000 0x480000000000000000000090 0x418200000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x3c9150b527c8aa3a5c829303d717222cc1d482c88e505c89b564470d5850c0d225d6191c315972855313202ca152278b8f1c684991c6168d182c423243cba3264441a5a5c81a3650fa33e14fa5282cf223094dac5e4468a 0 (by decide +kernel) 94
private theorem h68 : ¬Fits 94 0x377fffffffffffffffffff60 0x7f8000000000000000000000 0x480000000000000000000090 0x408000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 94 0x37ffffffffffffffffffff60 0x7f8000000000000000000000 0x480000000000000000000000 0x408000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h70 : ¬Fits 94 0x37ffffffffffffffffffffe0 0x7f8000000000000000000000 0x480000000000000000000000 0x400000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 94 0x377fffffffffffffffffff40 0x7bf780000000000000000000 0x4c8000000000000000000000 0x400000000000000000000088 := by
  exact walk_sound 86 _ _ _ _ 0x2b303cd171630c9c167168d20294182070a0d18686941c5d70f182c429303cf1b367458c326481b2e2c41c504050d4c5889a2a2c5152c38caa222c42d3e44e2e2034d1856787894e747142e487a73850b25263451b2660a202c44aaa2290e253244c225e28689466881b5c347273a697122220a1d3a848112c7551a102539c2858b292640e882871515467ce0e5460606 0 (by decide +kernel) 94
private theorem h72 : ¬Fits 94 0x377fffffffffffffffffff40 0x78f000000000000000000000 0x4ee400000000000000000000 0x400000000000000000000088 := by
  exact walk_sound 86 _ _ _ _ 0x74d0b36a468e20a4aa6405c8183248795566c8194a54908485099b363459c323ce132820f973a5079e4e44dab2820609 0 (by decide +kernel) 94
private theorem h73 : ¬Fits 94 0x377ffffffffffffffffffb40 0x78fe3c000000000000000000 0x4c8000000000000000000000 0x42000000000000000000008c := by
  exact walk_sound 85 _ _ _ _ 0xb0d8e30844155a3c48c325c7962c38618543ce2a1e245863c3ca1a1c889952e9c98b0cb4c0c365898636a478b106cba52a30a971cb098d 0 (by decide +kernel) 94
private theorem h74 : ¬Fits 94 0x377ffffffffffffffffffb40 0x78f000000000000000000000 0x4c9320000000000000000000 0x42000000000000000000008c := by
  exact walk_sound 85 _ _ _ _ 0x179f20bc9903c344153630d2722345ac362ce882a9c88c3eb09aa3c5539c2464c9a102c7293e350991638e8b2c40ca92220609 0 (by decide +kernel) 94
private theorem h75 : ¬Fits 94 0x377ffffffffffffffffffb40 0x78f000000000000000000000 0x4c8000000000000000000000 0x42108000000000000000008c := by
  exact walk_sound 85 _ _ _ _ 0x2d4c30a9912a8c0c1eacc8d344d5141825697205d70c1e2d69b186571818345973630ca826384ab3248c9b1c2cc18126d70e1a3042b3240d20182cc1718615101c2531522606171234b131a6938f182c406 0 (by decide +kernel) 94
private theorem h76 : ¬Fits 94 0x377fffffffffffffffffff40 0x78f000000000000000000000 0x4c8000000000000000000000 0x42000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 94 0x377fffffffffffffffffff60 0x78f000000000000000000000 0x4c8000000000000000000000 0x400000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 94 0x37ffffffffffffffffffff60 0x78f000000000000000000000 0x4c8000000000000000000000 0x400000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 94 0x37ffffffffffffffffffff60 0x780000000000000000000000 0x4c9900000000000000000000 0x400000000000000000000008 := by
  exact walk_sound 88 _ _ _ _ 0x1f54b4e0e3a4c89b2421393207091b4eb49081298c15383ce21564c41c426c8122e695203a6c40914989914a9c9924c9d194208510c3058fa25a9069930bd4113ab179a3258aab249c8a83434488305c905488d7234cad429363569530295185c2962e142029b366881046b851c36796291a3070b 0 (by decide +kernel) 94
private theorem h80 : ¬Fits 94 0x377fffffffffffffffffff40 0x7800000000000000000000f0 0x4ee400000000000000000000 0x408000000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0x3aa5196222d00f26706a7303cb9b202861d2250b92288089c5a3860b103099b286cc221c3c5143649191146168d182d3162874c101470c271e20ca91a6c52816a8d8f3ea968a20687a528389a51ea868a10304985268714385568e1234d1718696901e20c1d26b57143064916583cd0c3c6cd881a6ce082e5530f1a38586 0 (by decide +kernel) 94
private theorem h81 : ¬Fits 94 0x377fffffffffffffffffff40 0x7800000000000000000000f0 0x4c8000000000000000000000 0x428400000000000000000008 := by
  exact walk_sound 86 _ _ _ _ 0xb4c282240a232058b1828a0e125840a8a3458a091eacd912470a24262069b226841c5a48809566c6943e4c72a283c92822404aa2840b2c1c3cc1c1c7548f142440b38a509a2020815303cd8a306c6985a407a81684914382cf113e4c5883844e941a6568e5a2c48a349cd0b269c9281434606 0 (by decide +kernel) 94
private theorem h82 : ¬Fits 94 0x377fffffffffffffffffff60 0x7800000000000000000000f0 0x4c8000000000000000000000 0x408000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 94 0x37ffffffffffffffffffff60 0x780000000000000000000000 0x4c8000000000000000000000 0x408000000000000000000008 := by
  apply split (p:=87) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h84 : ¬Fits 94 0x37ffffffffffffffffffffe0 0x780000000000000000000000 0x4c8000000000000000000000 0x400000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 94 0x37fffffffffffffffffffec0 0x7bfbc0000000000000000000 0x480000000000000000000000 0x440000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x32a4b1b2058c932cac9071864e8f1c70a922cb47af54b870716b9010347c70b366ce0b36a8789182cb19226c8a1243c61c3868623509cf8d1218cac5c58b90309529128b951e56b949658bca8a 0 (by decide +kernel) 94
private theorem h86 : ¬Fits 94 0x37bffffffffffffffffffe40 0x7bf780000000000000000000 0x484800000000000000000000 0x440000000000000000000118 := by
  exact walk_sound 85 _ _ _ _ 0x2b3c3c4ae20509a82430eae1a245a7326c69a229c90c1270e28322c51d56707a32650baa22304ae205059b18695111a29217225ce911268e91404878a386140e144d5145454586 0 (by decide +kernel) 94
private theorem h87 : ¬Fits 94 0x37bffffffffffffffffffe40 0x7bc000000000000000000000 0x48d890000000000000000000 0x440000000000000000000118 := by
  exact walk_sound 85 _ _ _ _ 0x14982060c8c1c30b9a227959016a03193c38f291e2ce2d2038bac1834c2b1a1849b3040d1c1c18c2b1e2d0a71cb911c28806153c2cc991860c100c246a52e4929e1cb8717268ca0c12787933a34ca8243830a 0 (by decide +kernel) 94
private theorem h88 : ¬Fits 94 0x37bffffffffffffffffffe40 0x7bc000000000000000000000 0x484800000000000000000000 0x44880000000000000000011a := by
  exact walk_sound 85 _ _ _ _ 0xca452bd69b1a2d61d246579218254952250e111c58c0e329468c162969e2064e0d3aac809186cb912eac90e303941418ad4af1624506 0 (by decide +kernel) 94
private theorem h89 : ¬Fits 94 0x37bffffffffffffffffffec0 0x7bc000000000000000000000 0x484800000000000000000000 0x440000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 94 0x37fffffffffffffffffffec0 0x7bc000000000000000000000 0x484800000000000000000000 0x440000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 94 0x37bffffffffffffffffffe40 0x7bf780000000000000000000 0x480000000000000000000120 0x444400000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x161a1e60b901c8ca91266c80b387cf921c2830b3060518524469c3454b0b505c609 0 (by decide +kernel) 94
private theorem h92 : ¬Fits 94 0x37bffffffffffffffffffe40 0x7bc000000000000000000000 0x489000000000000000000122 0x444400000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x141a3034c981a4551c1e5d7901c29497205cb8f1c70e0c30a488f162561a167508a1c6cc8b3ca870a186500e425878b2ca888e504d58c1628c9a16713901a2532d185459b3840727307071b5c3858a3c2ce951c856102c615201430486 0 (by decide +kernel) 94
private theorem h93 : ¬Fits 94 0x37bffffffffffffffffffe40 0x7bc000000000000000000000 0x480000000000000000000120 0x44cc88000000000000000008 := by
  exact walk_sound 85 _ _ _ _ 0x1b1cb562d5e48b1324747a42838e0d20a0d8e2a6c58d5874719564858a2a7871d36345983438e2a2424506507481932385193834a23264048c 0 (by decide +kernel) 94
private theorem h94 : ¬Fits 94 0x37bffffffffffffffffffec0 0x7bc000000000000000000000 0x480000000000000000000120 0x444400000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 94 0x37fffffffffffffffffffec0 0x7bc000000000000000000000 0x480000000000000000000000 0x444400000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h96 : ¬Fits 94 0x37ffffffffffffffffffffc0 0x7bc000000000000000000000 0x480000000000000000000000 0x440000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 94 0x37bffffffffffffffffffe80 0x79f9e0000000000000000000 0x4a4000000000000000000000 0x440000000000000000000118 := by
  exact walk_sound 85 _ _ _ _ 0x2c2a44d981230e183c30f0f3e486090ea4c913a4c689226558f182909d2064a0a2274d11345849d443c5071870d103628e07583849734249ab2434d9b427c88b 0 (by decide +kernel) 94
private theorem h98 : ¬Fits 94 0x37bffffffffffffffffffe80 0x787800000000000000000000 0x4b6900000000000000000000 0x440000000000000000000118 := by
  exact walk_sound 85 _ _ _ _ 0x2a56a8e8d1284b8f363852a3c4879e209090a181d61d1e695111c4c7171e9088c28586ac1c2838b 0 (by decide +kernel) 94
private theorem h99 : ¬Fits 94 0x37bffffffffffffffffffe80 0x787800000000000000000000 0x4a4000000000000000000000 0x45100000000000000000011c := by
  exact walk_sound 85 _ _ _ _ 0xb95a51e50d094e6088d4a60718303078a2a5081b5c307972830dab1c3450b58609192a3461a3830e2e1e345a330589ae2430e1d1a617091650aae2c3c507 0 (by decide +kernel) 94
private theorem h100 : ¬Fits 94 0x37bffffffffffffffffffec0 0x787800000000000000000000 0x4a4000000000000000000000 0x440000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 94 0x37fffffffffffffffffffec0 0x787800000000000000000000 0x4a4000000000000000000000 0x440000000000000000000008 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 94 0x37fffffffffffffffffffec0 0x780000000000000000000000 0x4a4a40000000000000000000 0x440000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0xda82e3cd1c1438e1a205579620b450b1854c9754a562e2cb4b143081010368038b5c689ae265431e2a4838a1464e92343cf931c18f17264d190181c48d 0 (by decide +kernel) 94
private theorem h103 : ¬Fits 94 0x37fffffffffffffffffffec0 0x780000000000000000000000 0x4a4000000000000000000000 0x444400000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x5a5ca932e6c7943e4c899322c61a1674b1012b0b1522355162039014223051a586c6982e406232444aaf2438f991c60f121a24506545c69a364871e5a748183438c281c245065a80b1b54407953840b252024a2524a97091418587 0 (by decide +kernel) 94
private theorem h104 : ¬Fits 94 0x37ffffffffffffffffffffc0 0x780000000000000000000000 0x4a4000000000000000000000 0x440000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h101
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h103
private theorem h105 : ¬Fits 94 0x37ffffffffffffffffffff80 0x79e000000000000000000000 0x480000000000000000000000 0x462000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x90b983e6569c3c1c60e2c6461736383884c64899322050d4e6c692327440c1c58e0f343949318205293e4cc9914307183034d2b1e2840748b4e103aa970e1e2d59e247c59c2a386993438bae203442a3848c9c2034c99166d60f1820d9b1c6d60e1668c0e38a858d4275518182970f2844d8832a880b3260617165860a345491954306883e54ca33638389 0 (by decide +kernel) 94
private theorem h106 : ¬Fits 94 0x37ffffffffffffffffffff80 0x780000000000000000000000 0x492000000000000000000000 0x462000000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0x2d54aca125a5069b1c4d6982264b8d1660c1138b070b1424ca83c3ce96523848d4a60a16503c60d387160e122841b547471a323c5252a4cd1b142502a20305a12050a152230d21583c59156495a2223ce0c2a24407 0 (by decide +kernel) 94
private theorem h107 : ¬Fits 94 0x37ffffffffffffffffffff80 0x780000000000000000000000 0x480000000000000000000000 0x473880000000000000000008 := by
  exact walk_sound 87 _ _ _ _ 0xb5695345899530b4e0d366850e1c54f0a348ca8f16b8c8f5c70994244c38a3e349191e6c89b28403891880c9f38788923e305aa3c44f12484460b1484a923a3ce10405078a346871c1ca868c0e24faa4a70709485081e383859858746992cb070f145159c246cd8e1670c9a1a7968f1630388 0 (by decide +kernel) 94
private theorem h108 : ¬Fits 94 0x37ffffffffffffffffffffc0 0x780000000000000000000000 0x480000000000000000000000 0x462000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 94 0x37ffffffffffffffffffffe0 0x780000000000000000000000 0x480000000000000000000000 0x440000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 94 0x37fffffffffffffffffffff0 0x780000000000000000000000 0x480000000000000000000000 0x400000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 94 0x3ffffffffffffffffffffff0 0x780000000000000000000000 0x480000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=91) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 94 0x3ffffffffffffffffffffff8 0x780000000000000000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h113 : ¬Fits 94 0x3ffffffffffffffffffffbc0 0x6ffffd800000000000000000 0x500000000000000000000000 0x400000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x7062e3c8071c4840e933e9959e30b04922a38c0c24a1318404d22d4685211189c59650992213830926487511f4068f14 0 (by decide +kernel) 94
private theorem h114 : ¬Fits 94 0x3ffffffffffffffffffffbc0 0x6ff600000000000000000000 0x501400000000000000000000 0x400000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xa8b8d2cac69a5434488501cfa912210283c708162cb0c0e4848b9b24404a73e5940f1220d1812b468b5a6cb1a583859a544849f3aa480d3c5c6a352996920c88c9a2470b292624c90246149112754952880e26584c38c 0 (by decide +kernel) 94
private theorem h115 : ¬Fits 94 0x3ffffffffffffffffffffbc0 0x6ff600000000000000000000 0x500000000000000000000000 0x401000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x38b940e1a2cf124e6c39b483c6a23058c262c3860e546891838b09100c98d933270907386cfa12a4c4ae307039f344079e583cbab288d31d361c69e34611981c6c32c5258588 0 (by decide +kernel) 94
private theorem h116 : ¬Fits 94 0x3fffffffffffffffffffffc0 0x6ff600000000000000000000 0x500000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact h114
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 94 0x3d7fffffffffffffffffff40 0x6edd80000000000000000000 0x528000000000000000000000 0x4000000000000000000000a0 := by
  exact walk_sound 86 _ _ _ _ 0x566c7983028698342cf2d1a286232848b27203ce1a1ab470c12ac9152a6c49e407898b20a89923a605893258493405050c2c74e29343431e546c7993648f9422310942480e0d2e710a91a3c52620510161824f2c2238a9822695961268a22566c5864a6cb174c48a0f22a4c1c4e68688 0 (by decide +kernel) 94
private theorem h118 : ¬Fits 94 0x3d7fffffffffffffffffff40 0x6ec000000000000000000000 0x52a500000000000000000000 0x4000000000000000000000a0 := by
  exact walk_sound 86 _ _ _ _ 0x169716647181834a1a166159220295181a714911e50c902ea868b142571634287182c44bac1e3459c225cc141a3ccac1aa568c1c2432f2c4cd1a1434f0d3030baa1c285991aacb133cacb9c526469b2e2c60e0c64e0e32ac68f5284e99248952f545ca9032a4e914c7879d2c34709487c81440306973040aa524305a82a40b152238cad2074f2b1c30488 0 (by decide +kernel) 94
private theorem h119 : ¬Fits 94 0x3d7fffffffffffffffffffc0 0x6ec000000000000000000000 0x528000000000000000000000 0x4000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact h118
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h120 : ¬Fits 94 0x3f7fffffffffffffffffffc0 0x6ec000000000000000000000 0x528000000000000000000000 0x400000000000000000000080 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h119
private theorem h121 : ¬Fits 94 0x3fffffffffffffffffffffc0 0x6ec000000000000000000000 0x528000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h120
private theorem h122 : ¬Fits 94 0x3dfffffffffffffffffffec0 0x6eeec0000000000000000000 0x500000000000000000000028 0x420000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xa2d4040b972628f95287148c241c89a1478e0c3c5d5901c25717321c60c2c6c717585430a3674b911e1ca252630c163028eab2a1869b3664a2e22acc064eb08a350b4b0b 0 (by decide +kernel) 94
private theorem h123 : ¬Fits 94 0x3dbffffffffffffffffffe40 0x6edd80000000000000000000 0x505000000000000000000028 0x420000000000000000000108 := by
  exact walk_sound 85 _ _ _ _ 0xca73a38718303c4a52e59021283c618224cd9e1a24c9116856891eb4d96329488f408cd9a4c6060a 0 (by decide +kernel) 94
private theorem h124 : ¬Fits 94 0x3dbffffffffffffffffffe40 0x6ec000000000000000000000 0x50f0a0000000000000000028 0x420000000000000000000108 := by
  exact walk_sound 85 _ _ _ _ 0xa4d91366958b123959d2c49491542470c366479c5c4069958494ae302472e2a4cf191a3860f566469830384973038f241e4460a 0 (by decide +kernel) 94
private theorem h125 : ¬Fits 94 0x3dbffffffffffffffffffe40 0x6ec000000000000000000000 0x505000000000000000000028 0x42840000000000000000010a := by
  exact walk_sound 85 _ _ _ _ 0xa8d953c2ca0c547059d36347273640d26363860a526c81a344079a2c2ceaa223c52d202c7281a60e0b146951318196151a6879c36495141e28b9d1c64ba91e2831c5274c8b4c7882a242ce2c1c18616342cc29163cb1b5260609 0 (by decide +kernel) 94
private theorem h126 : ¬Fits 94 0x3dbffffffffffffffffffec0 0x6ec000000000000000000000 0x505000000000000000000028 0x420000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h125
private theorem h127 : ¬Fits 94 0x3dfffffffffffffffffffec0 0x6ec000000000000000000000 0x505000000000000000000028 0x420000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h126
private theorem h128 : ¬Fits 94 0x3dfffffffffffffffffffec0 0x6ec000000000000000000000 0x500000000000000000000028 0x424200000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xd2c5a7d3af4c6c91a3024699323c8a92c3549822315961c6ca09202959a1e64c101465593181d2182260b901470f20264460b4e5c69a341c726323c9a6204449e306899730446263234586 0 (by decide +kernel) 94
private theorem h129 : ¬Fits 94 0x3dffffffffffffffffffffc0 0x6ec000000000000000000000 0x500000000000000000000028 0x420000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h122
  · intro e0 bit; exact h127
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 94 0x3fffffffffffffffffffffc0 0x6ec000000000000000000000 0x500000000000000000000000 0x420000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h129
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h131 : ¬Fits 94 0x3fffffffffffffffffffffe0 0x6ec000000000000000000000 0x500000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h116
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h130
private theorem h132 : ¬Fits 94 0x3affffffffffffffffffff20 0x6dfb60000000000000000000 0x550000000000000000000000 0x400000000000000000000050 := by
  exact walk_sound 86 _ _ _ _ 0x56787ab3a40c1d1a64717182841f3444d0c38a860e1298a132a6c51b564881c24608953a40c17142132c262429044810a25e80f0d44789203e894af1a44b1c186950e20616162869524548090b 0 (by decide +kernel) 94
private theorem h133 : ¬Fits 94 0x3affffffffffffffffffff20 0x6db000000000000000000000 0x55aa00000000000000000000 0x400000000000000000000050 := by
  exact walk_sound 86 _ _ _ _ 0x1696266c7a13a2c5ad1e3161a2478a9118b4e0f38b078c0a20bae246148f188121f4cb9296324118d286089c3068b0f16293151e7160f2649190306062b1620d0e3c4c8114060eac1628689 0 (by decide +kernel) 94
private theorem h134 : ¬Fits 94 0x3a7fffffffffffffffffff00 0x6ffd80000000000000000000 0x5500000000000000000000aa 0x408000000000000000000050 := by
  exact walk_sound 84 _ _ _ _ 0x3ea0c9b1234d114a4060f307869c1a6060a34b471c5c3c68916b16921e2960b3068a0b1230e1d24a468b30a46ab143070a2e7c797564c61a185d08a425908f1634d1b5680808 0 (by decide +kernel) 94
private theorem h135 : ¬Fits 94 0x3a7fffffffffffffffffff00 0x6db000000000000000000000 0x5500000000000000000000aa 0x428400000000000000000052 := by
  exact walk_sound 84 _ _ _ _ 0xac89d1878a2a3834c9c243d39c1e60c12162971a18707981638c0c3238fac1c2c52c3244b992228b9a145d6121c2c48d2e7c59d54447975c3c9a820a060b129889414a8f10227479d3a24bac20345ad36452921e550aa3630508 0 (by decide +kernel) 94
private theorem h136 : ¬Fits 94 0x3a7fffffffffffffffffff20 0x6db000000000000000000000 0x5500000000000000000000aa 0x408000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h134
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h135
private theorem h137 : ¬Fits 94 0x3affffffffffffffffffff20 0x6db000000000000000000000 0x550000000000000000000000 0x408000000000000000000050 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h136
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h138 : ¬Fits 94 0x3affffffffffffffffffffa0 0x6db000000000000000000000 0x550000000000000000000000 0x400000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h132
  · intro e0 bit; exact h133
  · intro e0 e1 bit; exact h137
private theorem h139 : ¬Fits 94 0x3bffffffffffffffffffffa0 0x6db000000000000000000000 0x550000000000000000000000 0x400000000000000000000010 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h138
private theorem h140 : ¬Fits 94 0x3bfffffffffffffffffffea0 0x6c6c00000000000000000000 0x555400000000000000000000 0x400000000000000000000010 := by
  exact walk_sound 87 _ _ _ _ 0x244c64a9830345850e454944e64c225c6c78b2ca0c142c60a0a1290e144a4859134a470a48687a3163429a5438aa5488428a0e34c1c1e68b9c2a3459e505902326ad1a42e2848c 0 (by decide +kernel) 94
private theorem h141 : ¬Fits 94 0x3bfffffffffffffffffffea0 0x6c0000000000000000000000 0x555554000000000000000000 0x400000000000000000000010 := by
  exact walk_sound 87 _ _ _ _ 0x485099c30505992a606892e60c8f386d10f1a30aaa3298c264c7d01c5814d96161d191267049858144a54c44a10 0 (by decide +kernel) 94
private theorem h142 : ¬Fits 94 0x3bfffffffffffffffffffea0 0x6c0000000000000000000000 0x555400000000000000000000 0x404000000000000000000010 := by
  exact walk_sound 87 _ _ _ _ 0xfaa4e6c70b30606952c4858c404c9163e2c51c327c88b1c24c2b3040b9c166ca0b1228e1c167d68b127150b5c2450c0e8cf105c707242644bad203849a3a28cad1638615424cb952830ead328128f28b4e121278e0e2a909891640385 0 (by decide +kernel) 94
private theorem h143 : ¬Fits 94 0x3bffffffffffffffffffffa0 0x6c0000000000000000000000 0x555400000000000000000000 0x400000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h140
  · intro e0 bit; exact h141
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 94 0x3affffffffffffffffffff00 0x6cd80000000000000000006c 0x57a800000000000000000000 0x410000000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x26204d41b18657111268a8c309488834a4ca45ea098d38247ab2e3cb8e2820d123c4470c14987143830b15185131214352991a74e102c7051c243c6083494d8a38a888836491901878b25343448b 0 (by decide +kernel) 94
private theorem h145 : ¬Fits 94 0x3affffffffffffffffffff00 0x6c000000000000000000006c 0x57af50000000000000000000 0x410000000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x2e2c3cf91484058d5c68e0a3eb488e105cd8a30b848f3cb4f9c5a6c898343c40d5a648242a4d69c1a25716226570e1278c2a242050c 0 (by decide +kernel) 94
private theorem h146 : ¬Fits 94 0x3affffffffffffffffffff00 0x6c000000000000000000006c 0x57a800000000000000000000 0x418200000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x151d2e7059542549183630699324051e2e4901c163921d1e78a8e1420e16227071c3c49790162891b22a480a30907ad143462d4e686951430c1f206d591146cc0c2a712971a20589 0 (by decide +kernel) 94
private theorem h147 : ¬Fits 94 0x3affffffffffffffffffff80 0x6c000000000000000000006c 0x57a800000000000000000000 0x410000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact h145
  · intro e0 e1 bit; exact h146
private theorem h148 : ¬Fits 94 0x3affffffffffffffffffff00 0x6cd80000000000000000006c 0x550000000000000000000000 0x430800000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x5498a105a6890a5a5878d504c79f1aa8b932e6860d10b0914326860d2c70517544860816acb123834f8a5a3c7172c34a8f24591ae10295aa5c44589 0 (by decide +kernel) 94
private theorem h149 : ¬Fits 94 0x3affffffffffffffffffff00 0x6c000000000000000000006c 0x55aa00000000000000000000 0x430800000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x5cb0b0e1a78c991e30e8e24648195a4860a485c81e28446163e308a1283449a384d1121a657213a2c508 0 (by decide +kernel) 94
private theorem h150 : ¬Fits 94 0x3affffffffffffffffffff00 0x6c000000000000000000006c 0x550000000000000000000000 0x438e10000000000000000010 := by
  exact walk_sound 85 _ _ _ _ 0x2d3c48e185c7079b3028b1722205aa4040a1e1c70695364840c1aacf0f48508165a507085c54913484481d58b8788142962a323c6ab2c3c9a522405ab284cc2d1c3cc2018515122028409 0 (by decide +kernel) 94
private theorem h151 : ¬Fits 94 0x3affffffffffffffffffff80 0x6c000000000000000000006c 0x550000000000000000000000 0x430800000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h148
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h150
private theorem h152 : ¬Fits 94 0x3affffffffffffffffffffa0 0x6c000000000000000000006c 0x550000000000000000000000 0x410000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h147
  · intro e0 e1 bit; exact h151
private theorem h153 : ¬Fits 94 0x3bffffffffffffffffffffa0 0x6c0000000000000000000000 0x550000000000000000000000 0x410000000000000000000010 := by
  apply split (p:=88) (by decide)
  · intro bit; exact h152
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h154 : ¬Fits 94 0x3bffffffffffffffffffffe0 0x6c0000000000000000000000 0x550000000000000000000000 0x400000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h139
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 94 0x3fffffffffffffffffffffe0 0x6c0000000000000000000000 0x550000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 94 0x3bffffffffffffffffffff80 0x6ffd80000000000000000000 0x500000000000000000000014 0x440000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x2c6162e2c8880e4058c0e445080c3c5891c3450e2c204902e1c3041748893142420e1a30487222068922283882a307151610312102058c242c491262c91212202cb1a422521b3c7ca0a 0 (by decide +kernel) 94
private theorem h157 : ¬Fits 94 0x3bffffffffffffffffffff80 0x6f6000000000000000000000 0x514000000000000000000014 0x440000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x527c81834505a932acd073cac80c366c397503d6071a2c4af26355191660c0e38ac78b12392165078c1e2c4881c345061a5868916284970e2028f1b2294f0d36b4912545050e507091b544061d5c3962a5c3458730acd11325050f3e5070c3050a9c5c446874448a123828d28203081628797101478c2e3838488 0 (by decide +kernel) 94
private theorem h158 : ¬Fits 94 0x3afffffffffffffffffffd80 0x6f77b0000000000000000000 0x500000000000000000000054 0x451000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x48689223c3111e349090c20989182c9890c3848a165068508 0 (by decide +kernel) 94
private theorem h159 : ¬Fits 94 0x3afffffffffffffffffffd80 0x6f6000000000000000000000 0x502800000000000000000054 0x451000000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0xa0a9736a8f910eb108d2cb868f4e6cd0d16a4e0d364480f306069b523858740a480b1498e0b304c58f345479b562c88d346c69c28a098b186cc0b54ac618302c78a0eb8c11327058d2c60798524860a3c513901c71512285539f142c388 0 (by decide +kernel) 94
private theorem h160 : ¬Fits 94 0x3afffffffffffffffffffd80 0x6f6000000000000000000000 0x500000000000000000000054 0x453288000000000000000000 := by
  exact walk_sound 85 _ _ _ _ 0x3cb922c3c34b9620496a820445132e406282a50c2c1c3c4243048bae243858f566c69b36405a02458f9e1478c2d222c407 0 (by decide +kernel) 94
private theorem h161 : ¬Fits 94 0x3affffffffffffffffffff80 0x6f6000000000000000000000 0x500000000000000000000054 0x451000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h158
  · intro e0 bit; exact h159
  · intro e0 e1 bit; exact h160
private theorem h162 : ¬Fits 94 0x3bffffffffffffffffffff80 0x6f6000000000000000000000 0x500000000000000000000014 0x451000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h163 : ¬Fits 94 0x3bffffffffffffffffffffc0 0x6f6000000000000000000000 0x500000000000000000000014 0x440000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h156
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 94 0x3b7fffffffffffffffffff00 0x6dfb60000000000000000000 0x528000000000000000000014 0x440000000000000000000088 := by
  exact walk_sound 85 _ _ _ _ 0x16161c60e8a1660e0e2ca498b1864d8c2ea498a344cd0a56b868b10688ab3c38d905c5068b4448a9a2c3459e504060a2e684225240791323cb2e2638f9d3884909 0 (by decide +kernel) 94
private theorem h165 : ¬Fits 94 0x3b7fffffffffffffffffff00 0x6cd800000000000000000000 0x53ca00000000000000000014 0x440000000000000000000088 := by
  exact walk_sound 85 _ _ _ _ 0x71b3c64c1e2248d8e1490a111e4c88c3a44d951e285ac3a4cf191c4938f1230b24563449b227c98e32b84aa1a28588 0 (by decide +kernel) 94
private theorem h166 : ¬Fits 94 0x3b7fffffffffffffffffff00 0x6cd800000000000000000000 0x528000000000000000000014 0x45100000000000000000008a := by
  exact walk_sound 85 _ _ _ _ 0x2c306859830308992c4d69c1c64b0d162561a1e7d7101874b8c32a480b12296992260a8c1a6ce8d34a478b12b0c183240a1d1c7550e125cb293c3c508 0 (by decide +kernel) 94
private theorem h167 : ¬Fits 94 0x3b7fffffffffffffffffff40 0x6cd800000000000000000000 0x528000000000000000000014 0x440000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h164
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact h166
private theorem h168 : ¬Fits 94 0x3bffffffffffffffffffff40 0x6cd800000000000000000000 0x528000000000000000000014 0x440000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 94 0x3bffffffffffffffffffff40 0x6c0000000000000000000000 0x52a500000000000000000014 0x440000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x171c1cb8c132cb880a1a84b93306c80b2a6c7144a4858a0c30b9a2274a22243851a1e5c6995a84e8c1624e94266c71b3a2cbad20283142e38d12161881d28a850c1a44baa2a4cb0a0ca962b26611972051620263c51a306858c2e709192a709100c344914a4159d2a5161a1e2c7982e3498e2e4458c52647181c6850d505cb11346170a1c30488 0 (by decide +kernel) 94
private theorem h170 : ¬Fits 94 0x3bffffffffffffffffffff40 0x6c0000000000000000000000 0x528000000000000000000014 0x448800000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xb4e1940b4b112c4c68c1ab0f0c2670e1b122c82d364101c20b890c16b4a122480a102eb8720444060812b1696222caa0265d4901239616206cc0e1888f1d58308891028eaa52646981840d8c3a345a32644b2f2438b2020651921c2451d2250e1e1e74d0c30b480d1250e1540447205a38e191628406 0 (by decide +kernel) 94
private theorem h171 : ¬Fits 94 0x3bffffffffffffffffffffc0 0x6c0000000000000000000000 0x528000000000000000000014 0x440000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h168
  · intro e0 bit; exact h169
  · intro e0 e1 bit; exact h170
private theorem h172 : ¬Fits 94 0x3bfffffffffffffffffffdc0 0x6c3600000000000000000000 0x500000000000000000000014 0x462000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x2ea06171668a911aa8f8f346868b1088a943844e99227970e18290112658a921e5cb903c5d68f142d6991e4cc8f1c58e0e34a878d1674c8c30a080b2e6461c585030a2c60813464869e386cc861648e96502c60a4280d163c3c407 0 (by decide +kernel) 94
private theorem h173 : ¬Fits 94 0x3bfffffffffffffffffffdc0 0x6c0000000000000000000000 0x502800000000000000000014 0x462000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xb95ad34443a31854d90164cd913238b0d1e29699246cba024386af2a50f1c186570f1c1c42d3c40e8f404870d5a6071f342c6215c3902d202c5073c48b19301c6192ea880b345c8ad1660d0c28b1498202d51c209c90d1c28406 0 (by decide +kernel) 94
private theorem h174 : ¬Fits 94 0x3bfffffffffffffffffffdc0 0x6c0000000000000000000000 0x500000000000000000000014 0x462310000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x98f5cb139d2e60f8d1864d1b546479b38306ad3660b921470d925c3450c1698e10384088f3678a26164060e 0 (by decide +kernel) 94
private theorem h175 : ¬Fits 94 0x3bffffffffffffffffffffc0 0x6c0000000000000000000000 0x500000000000000000000014 0x462000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h172
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact h174
private theorem h176 : ¬Fits 94 0x3bffffffffffffffffffffe0 0x6c0000000000000000000000 0x500000000000000000000014 0x440000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h163
  · intro e0 bit; exact h171
  · intro e0 e1 bit; exact h175
private theorem h177 : ¬Fits 94 0x3fffffffffffffffffffffe0 0x6c0000000000000000000000 0x500000000000000000000000 0x440000000000000000000000 := by
  apply split (p:=90) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h176
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h178 : ¬Fits 94 0x3ffffffffffffffffffffff0 0x6c0000000000000000000000 0x500000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h131
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h177
private theorem h179 : ¬Fits 94 0x3dffffffffffffffffffff10 0x63cf18000000000000000000 0x5a0000000000000000000000 0x400000000000000000000020 := by
  exact walk_sound 87 _ _ _ _ 0x265430e1332a16111c9cd913888a122c44e2b32244252a3469e266d59224553201a38c152860b1814a558c12a11903c8c8133260b1e386c70b 0 (by decide +kernel) 94
private theorem h180 : ¬Fits 94 0x3dffffffffffffffffffff10 0x638c00000000000000000000 0x5ab400000000000000000000 0x400000000000000000000020 := by
  exact walk_sound 87 _ _ _ _ 0x5d49034a46984c5d1af08aca8e363458840447a642593182e2d51d2879595142532b30388a3283c40446509991a78f29262ce133458691524cda9302848c 0 (by decide +kernel) 94
private theorem h181 : ¬Fits 94 0x3dffffffffffffffffffff10 0x638c00000000000000000000 0x5a0000000000000000000000 0x408000000000000000000020 := by
  exact walk_sound 87 _ _ _ _ 0x4eb14961e31315266968e1a29115246cc901a50c122eac80d142572b3e40f0b5a3879d303092b2634c9e567058910b0b8e2a6870c3a34a9356388883674719583868b54b561f1e8ca9130b051010b0d935c407912a6852e1c2c6252640e0a1e70b2b22285a52440d9a2275611309c90b1070fab3434484 0 (by decide +kernel) 94
private theorem h182 : ¬Fits 94 0x3dffffffffffffffffffff90 0x638c00000000000000000000 0x5a0000000000000000000000 0x400000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact h180
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 94 0x3cfffffffffffffffffffe90 0x636300000000000000000000 0x5b6800000000000000000000 0x400000000000000000000060 := by
  exact walk_sound 86 _ _ _ _ 0x5a1141b1a2862c3634c9a222cb161e8d28f28394922894e0f2c589184e30687545c7983238615324838a587479c504c69a5a30e2d1a1ccab228cf1a4ab90265a3c589 0 (by decide +kernel) 94
private theorem h184 : ¬Fits 94 0x3cfffffffffffffffffffe90 0x630000000000000000000000 0x5b7b68000000000000000000 0x400000000000000000000060 := by
  exact walk_sound 86 _ _ _ _ 0x12962450f8f1c90b161481713161cd1e208560e1e596183828b87185cb1816716101870d9246a579a40995ad5858b913aad61c1c607923c10e2f563898d 0 (by decide +kernel) 94
private theorem h185 : ¬Fits 94 0x3cfffffffffffffffffffe90 0x630000000000000000000000 0x5b6800000000000000000000 0x404000000000000000000060 := by
  exact walk_sound 86 _ _ _ _ 0x1696586c60b52607984234704345099e16645981835527244c6253a44d8b2e587194e3458c0824e10286c918342cf2f18382162c34aac1e384a4246948d162921c1640e91327c59d363421434b06891870b8f4cb8c9a3244a2b343cb951a40d181a6d40f182c507 0 (by decide +kernel) 94
private theorem h186 : ¬Fits 94 0x3cffffffffffffffffffff90 0x630000000000000000000000 0x5b6800000000000000000000 0x400000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h183
  · intro e0 bit; exact h184
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 94 0x3dffffffffffffffffffff90 0x630000000000000000000000 0x5b6800000000000000000000 0x400000000000000000000020 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h186
private theorem h188 : ¬Fits 94 0x3cffffffffffffffffffff00 0x67fe60000000000000000000 0x5a000000000000000000005a 0x410000000000000000000020 := by
  exact walk_sound 85 _ _ _ _ 0x2c3844d98207480d1228a981e7880f127958f1030b2c3440f0c2e3c6a4244ca22243cf0e564040a3454b152e28d2c1838e193a7c90b 0 (by decide +kernel) 94
private theorem h189 : ¬Fits 94 0x3cffffffffffffffffffff00 0x673000000000000000000000 0x5ab40000000000000000005a 0x410000000000000000000020 := by
  exact walk_sound 85 _ _ _ _ 0x307c59e504469434acd98382cb1c1e311962660d0b1850f0f2e8c80b1a2518f2874e8c1aace11324878d1064a902e78598302c412303d02d283048a 0 (by decide +kernel) 94
private theorem h190 : ¬Fits 94 0x3cffffffffffffffffffff00 0x673000000000000000000000 0x5a000000000000000000005a 0x418200000000000000000020 := by
  exact walk_sound 85 _ _ _ _ 0x16a7362cf991eb0e1132b0c0c12b8c0b38306ac343cc1e222c617205c79c309c88c16256152264c091678b2b242c60a4e2cb1d186952d1838c8a3849410169cca71a31293282849f403959b1e64c0c3aac789146cc0e34ac70c30a07ab1a28588 0 (by decide +kernel) 94
private theorem h191 : ¬Fits 94 0x3cffffffffffffffffffff80 0x673000000000000000000000 0x5a000000000000000000005a 0x410000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h188
  · intro e0 bit; exact h189
  · intro e0 e1 bit; exact h190
private theorem h192 : ¬Fits 94 0x3cffffffffffffffffffff80 0x630000000000000000000000 0x5a000000000000000000005a 0x451000000000000000000022 := by
  exact walk_sound 86 _ _ _ _ 0x4caac5ca552f5a6ce8f5a6878d4e74917264841f381ce143a4c4091aa8d90285c88b387039840487891ca8f9b184d09236506081c749923240e285c38607585489a282c39a2a8088d106962e2c34b8d5c6880b384d0921e207091eacd8e3660717524048c5a7c59b5a3861e30ac70f1221110265d7101c64a902e8880d1264f0f325c82b282038a 0 (by decide +kernel) 94
private theorem h193 : ¬Fits 94 0x3cffffffffffffffffffff90 0x630000000000000000000000 0x5a000000000000000000005a 0x410000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h191
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 94 0x3dffffffffffffffffffff90 0x630000000000000000000000 0x5a0000000000000000000000 0x410000000000000000000020 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h195 : ¬Fits 94 0x3dffffffffffffffffffffd0 0x630000000000000000000000 0x5a0000000000000000000000 0x400000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h182
  · intro e0 bit; exact h187
  · intro e0 e1 bit; exact h194
private theorem h196 : ¬Fits 94 0x3fffffffffffffffffffffd0 0x630000000000000000000000 0x5a0000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 94 0x3f3ffffffffffffffffffe50 0x60e0c0000000000000000000 0x5ad000000000000000000000 0x400000000000000000000180 := by
  exact walk_sound 86 _ _ _ _ 0x141b1864d0c1ab151d1a713191638219382cdae18345272e4969a1668926282c618303cb291cb458d14b8f9132b0a0b3070eac2c282065a607a73e3d5202630f9a3268fa25c5d0ad224151924809a64a3c89c3034ba61c3d119367d1105444509 0 (by decide +kernel) 94
private theorem h198 : ¬Fits 94 0x3f3ffffffffffffffffffe50 0x60c000000000000000000000 0x5adad0000000000000000000 0x400000000000000000000180 := by
  exact walk_sound 86 _ _ _ _ 0x566c7223e482142a3c59e36957121858d10344cf9836757181c849861e444a72e6459f32ad48d18305a55a7d0285cb520b4cb4e141e8909c4ebd69d164ce8f4e78f9d5e2c90a 0 (by decide +kernel) 94
private theorem h199 : ¬Fits 94 0x3f3fffffffffffffffffff50 0x60c000000000000000000000 0x5ad000000000000000000000 0x400000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h197
  · intro e0 bit; exact h198
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h200 : ¬Fits 94 0x3fbfffffffffffffffffff50 0x60c000000000000000000000 0x5ad000000000000000000000 0x400000000000000000000100 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h199
private theorem h201 : ¬Fits 94 0x3fffffffffffffffffffff50 0x60c000000000000000000000 0x5ad000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=86) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h200
private theorem h202 : ¬Fits 94 0x3fffffffffffffffffffbf50 0x600180000000000000000000 0x5af5a0000000000000000000 0x400000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xb1756415ac5688b1014214941864586244d52328ac50c5aa4d19307d3985aa0a0a12ac20812997142680fa23c7c9203e4480f 0 (by decide +kernel) 94
private theorem h203 : ¬Fits 94 0x3fffffffffffffffffffbf50 0x600000000000000000000000 0x5af5ebd68000000000000000 0x400000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x1940d3468caa189c897549959b183542952ac925543d295563d6ab2a5d1a55690e9c 0 (by decide +kernel) 94
private theorem h204 : ¬Fits 94 0x3fffffffffffffffffffbf50 0x600000000000000000000000 0x5af5a0000000000000000000 0x400100000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0xacb9c2cb1013326cc0b305951d32a4d041858aa33c743233a3ca9d3c7cbaa3a850182a5109938797934450b96084480d 0 (by decide +kernel) 94
private theorem h205 : ¬Fits 94 0x3fffffffffffffffffffff50 0x600000000000000000000000 0x5af5a0000000000000000000 0x400000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h202
  · intro e0 bit; exact h203
  · intro e0 e1 bit; exact h204
private theorem h206 : ¬Fits 94 0x3f7fffffffffffffffffff10 0x6000000000000000000000c0 0x5bfb40000000000000000000 0x408000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xbae3e40a1c207cb8e1e6069720787172eb080f1064b22205d1982274f25184cc9f4a949963c2cf9a32346122c60698282c21808b458c32a8f9c505c81a242c88e3e7ca142e40613404491c28386a01e40d113c6d58e1a10509 0 (by decide +kernel) 94
private theorem h207 : ¬Fits 94 0x3f7fffffffffffffffffff10 0x6000000000000000000000c0 0x5ad000000000000000000000 0x418200000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x852985ab97972e396a020b0c12103cc283840e1d2c40789485c81d3a60591264c9154a38dad5a2468c5034c1b106c8282220498322560d18949901a38f2a1a2128f562048c16a4b8d5260a8e4c6890d2024da626305a61c4c7a7224149b186c61c2a3849a248c80952a978d162020a 0 (by decide +kernel) 94
private theorem h208 : ¬Fits 94 0x3f7fffffffffffffffffff50 0x6000000000000000000000c0 0x5ad000000000000000000000 0x408000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 94 0x3fffffffffffffffffffff50 0x600000000000000000000000 0x5ad000000000000000000000 0x408000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact h208
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h210 : ¬Fits 94 0x3fffffffffffffffffffffd0 0x600000000000000000000000 0x5ad000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h201
  · intro e0 bit; exact h205
  · intro e0 e1 bit; exact h209
private theorem h211 : ¬Fits 94 0x3dffffffffffffffffffff80 0x618000000000000000000030 0x5fa000000000000000000000 0x420000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xe5858d0a166cb8a30ac78b1854d8c32ac78a384862d1c206984230dad1c34eab34790962268521306468b1e98f0f2e5c610346869c4e4060b12a4b8c5e5080d3868519564c58e5a74d8d5a708184a4c50e5a58895304459a54b090a109c7935464599269c88b1878c0c38a478d1088992326840c22b8c16444c40b3c7d3901c60d0c248c988287961a1a28487 0 (by decide +kernel) 94
private theorem h212 : ¬Fits 94 0x3dffffffffffffffffffff80 0x600000000000000000000030 0x5ffe80000000000000000000 0x420000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x596151c7459a1c7c38c1c58f8c304c90d108ce911e7069e38ac78e1294b923280c132a9111c40a120f4890a9028a0d1c1260c8c0e7880e30a488c1084f292a6951a246cb101034a9d2270d991a1ce19381c99d24753881a3058a 0 (by decide +kernel) 94
private theorem h213 : ¬Fits 94 0x3dffffffffffffffffffff80 0x600000000000000000000030 0x5fa000000000000000000000 0x430800000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x6d620206949b2445318207571018a0c0b386c58e526481730407871a98a90327050c2cb8913445050d1088d9126706982ab4a0e2a64714425479b448c898382c52e327451a3230827384cf19222949c1a655911c2cc971e7941118a4b923a5470c2e6071c503c50b1068d083aa868f38b0f9616a4d8a306050d4448d1b1c6d6911a2d72738305163230ca91e355131a6c6185838ea7302958f1620389 0 (by decide +kernel) 94
private theorem h214 : ¬Fits 94 0x3dffffffffffffffffffffc0 0x600000000000000000000030 0x5fa000000000000000000000 0x420000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact h213
private theorem h215 : ¬Fits 94 0x3dfffffffffffffffffffdc0 0x603000000000000000000030 0x5a0000000000000000000000 0x462000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x159e2e695a01c7878858707182e34eae1a20587585c89d1e5480e20746984e3479a3030d2d1e3438814b8c8e567071b4e4450c325c60f5e4869e5cac70a167c894365880b3838d941e285173230d96182cc1714614121820b961c78f25162972a2234386 0 (by decide +kernel) 94
private theorem h216 : ¬Fits 94 0x3dfffffffffffffffffffdc0 0x600000000000000000000030 0x5a2d00000000000000000000 0x462000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x3ead397223530f24555921c28f90267079822a480c16a4a1338450151840f1d56a11103830aa05070c162c4872b3a4cc18161961e1e78b0b0e28688 0 (by decide +kernel) 94
private theorem h217 : ¬Fits 94 0x3dfffffffffffffffffffdc0 0x600000000000000000000030 0x5a0000000000000000000000 0x462310000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x2b22a87a55274e903664c962a6889e1c70a101e78fa224446285a4cc980e2c89630546211c50d0a3828b0f1664d11307140f161c40d 0 (by decide +kernel) 94
private theorem h218 : ¬Fits 94 0x3dffffffffffffffffffffc0 0x600000000000000000000030 0x5a0000000000000000000000 0x462000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h215
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact h217
private theorem h219 : ¬Fits 94 0x3dffffffffffffffffffffd0 0x600000000000000000000030 0x5a0000000000000000000000 0x420000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h214
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 94 0x3fffffffffffffffffffffd0 0x600000000000000000000000 0x5a0000000000000000000000 0x420000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact h219
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h221 : ¬Fits 94 0x3ffffffffffffffffffffff0 0x600000000000000000000000 0x5a0000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h196
  · intro e0 bit; exact h210
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 94 0x3fffffffffffffffffffff80 0x67bcc0000000000000000000 0x500000000000000000000000 0x480000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x2cb5010306070d1458e0f3a595911c20e90286c7963e449a4282c4182684b0d527d4a0182839b5678e0d36708a02a3460a2e6481a5440707505c7973c4039956445183c8890c347159416212152648fa61c457190e78e0a388170f1a7909d3e80809 0 (by decide +kernel) 94
private theorem h223 : ¬Fits 94 0x3effffffffffffffffffff00 0x67fe60000000000000000000 0x514000000000000000000000 0x480000000000000000000048 := by
  exact walk_sound 86 _ _ _ _ 0xb93122224d1a1828e1d386c51e544058d506491b363049338814101c2cf0f2c7849d2a9490a1854d9d5468688 0 (by decide +kernel) 94
private theorem h224 : ¬Fits 94 0x3effffffffffffffffffff00 0x673000000000000000000000 0x51e280000000000000000000 0x480000000000000000000048 := by
  exact walk_sound 86 _ _ _ _ 0x10364cd2e22390a25840c085458c902484a912440a0c5860a15464c60814b8d903670d8a1660e191c6cba61e28609 0 (by decide +kernel) 94
private theorem h225 : ¬Fits 94 0x3effffffffffffffffffff00 0x673000000000000000000000 0x514000000000000000000000 0x489000000000000000000048 := by
  exact walk_sound 86 _ _ _ _ 0x15ac3874a2a3648c9926255112478697384048b506089d3038697322cfa9203448a568479c3a248183c24eaa1e3059c342ccab1c34e181a7168d127102a3030508 0 (by decide +kernel) 94
private theorem h226 : ¬Fits 94 0x3effffffffffffffffffff80 0x673000000000000000000000 0x514000000000000000000000 0x480000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h223
  · intro e0 bit; exact h224
  · intro e0 e1 bit; exact h225
private theorem h227 : ¬Fits 94 0x3fffffffffffffffffffff80 0x673000000000000000000000 0x514000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h226
private theorem h228 : ¬Fits 94 0x3fffffffffffffffffffff80 0x673000000000000000000000 0x500000000000000000000000 0x492000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x211e5cc1a4054892245060a30acc103c49093182c4a43e40e99183cb9918752101c2c41852647173238d161c20599322cd15544068a3a689a51c44d191e4cf1e523c60a3a84ea34040487 0 (by decide +kernel) 94
private theorem h229 : ¬Fits 94 0x3fffffffffffffffffffffc0 0x673000000000000000000000 0x500000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h222
  · intro e0 bit; exact h227
  · intro e0 e1 bit; exact h228
private theorem h230 : ¬Fits 94 0x3dffffffffffffffffffff40 0x66cc00000000000000000000 0x528000000000000000000000 0x480000000000000000000024 := by
  exact walk_sound 87 _ _ _ _ 0x58b4a901654c131428b9f1c754121a31494246cc0c1c68a8d3aa478c1464e8d2ea4a0c3c7949a16184ab5654a2a2e94c0e0c2cb2c348d78f2e7c68b546471630405895c7449a2e2471e3c395ad1e286293044d991824e10425088b3a689a91c44c1c18a168e12197182078f2d1844e0f4c5071a58496a9564c688 0 (by decide +kernel) 94
private theorem h231 : ¬Fits 94 0x3dffffffffffffffffffff40 0x660000000000000000000000 0x52a500000000000000000000 0x480000000000000000000024 := by
  exact walk_sound 87 _ _ _ _ 0x2d383951920216171c3d1922034c9a2268a0d1460c8d28b868f0c787a22228da02e7c608164cb0f2cb860d3860b0f0c5548e1a28cad28414175660b2e3e40e1a14352922270e8d5c6889d283c30816b8b0d2a7060e404889c1854b902e5c88610297172448a161070bab2228b93246970e1818589 0 (by decide +kernel) 94
private theorem h232 : ¬Fits 94 0x3dffffffffffffffffffff40 0x660000000000000000000000 0x528000000000000000000000 0x489000000000000000000024 := by
  exact walk_sound 87 _ _ _ _ 0xad61d5864a16585489a342862e2e309a228384293634d1818395181a5940e222058b5a68e8c1e9cb922a9098d1494d12305c80c58706ac1e2c4291a7071d3468d8f18a4a122078b113cb480816254a82a386922e38e2e262462d2e44a961c2ce183e4c80c108479432b068e2c547973e4870830747aa305869d16504ae3240c181230fab1ea16af1634506 0 (by decide +kernel) 94
private theorem h233 : ¬Fits 94 0x3dffffffffffffffffffffc0 0x660000000000000000000000 0x528000000000000000000000 0x480000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact h231
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 94 0x3fffffffffffffffffffffc0 0x660000000000000000000000 0x528000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 94 0x3dfffffffffffffffffffec0 0x666600000000000000000000 0x500000000000000000000028 0x4a4000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x6962120445a5243cd0b1a4cb8f32a8710144161822709a32034518323c7ad207160c1c243a22a40e18123ca9d2255292202d398205cc8f1a9cc9434b07100e64b8f34b080b3670c0b585d1af181c496345458e209d41126a4ea55a50506 0 (by decide +kernel) 94
private theorem h236 : ¬Fits 94 0x3dfffffffffffffffffffec0 0x660000000000000000000000 0x505000000000000000000028 0x4a4000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0xb0b2036b0e8f2c5490d0c7cb123c38c9d186489016184a4304cf1812654110c3571c328088e38b06945838486162971f1c7561b16316981c68d0e0c64ba8222c4ad3230aa5203889724a4b99164d412225890d2260709183d3981eb8c0d367448616a8d10284859158556091c30507 0 (by decide +kernel) 94
private theorem h237 : ¬Fits 94 0x3dfffffffffffffffffffec0 0x660000000000000000000000 0x500000000000000000000028 0x4a4a40000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x1211489d52f2eb51a7284078e225ca9828595943235414266cd0f0e316172664b0e22257202060c932264c8e2c6472c142460636356a73c38c201a5950f182928d2464c8f186cbac203848b 0 (by decide +kernel) 94
private theorem h238 : ¬Fits 94 0x3dffffffffffffffffffffc0 0x660000000000000000000000 0x500000000000000000000028 0x4a4000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h235
  · intro e0 bit; exact h236
  · intro e0 e1 bit; exact h237
private theorem h239 : ¬Fits 94 0x3fffffffffffffffffffffc0 0x660000000000000000000000 0x500000000000000000000000 0x4a4000000000000000000000 := by
  apply split (p:=89) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h238
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h240 : ¬Fits 94 0x3fffffffffffffffffffffe0 0x660000000000000000000000 0x500000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h229
  · intro e0 bit; exact h234
  · intro e0 e1 bit; exact h239
private theorem h241 : ¬Fits 94 0x3effffffffffffffffffff20 0x61c300000000000000000000 0x550000000000000000000000 0x480000000000000000000048 := by
  exact walk_sound 87 _ _ _ _ 0x4a606ae283d61b12306963830d991824e1d26ac88f0a294971ab4c911c28aa11e693921a5cb8a34a870c3a3cd2a2e1448b5874d8e3e34a9e1c293911c6879a3cb080916b908f344cf922028c9a3240d9c5c385890a78a13302cd95226550e0a30c191448b2616384a82e48e97122cf9b16689901828c19128140f145079622705295640688 0 (by decide +kernel) 94
private theorem h242 : ¬Fits 94 0x3effffffffffffffffffff20 0x618000000000000000000000 0x55aa00000000000000000000 0x480000000000000000000048 := by
  exact walk_sound 87 _ _ _ _ 0x50606a828545ac2c60f2d1a3c62c264891f126d32e1834e2d265d50f187151d341458a4e608203a6c48c346c49d544068a24acc2b5c60a16426089f3624598226c910183921a1eb500f16b8a9036a488a18a0a9e1a70c98143131a3e5860e3a4950a1a2c488 0 (by decide +kernel) 94
private theorem h243 : ¬Fits 94 0x3effffffffffffffffffff20 0x618000000000000000000000 0x550000000000000000000000 0x489000000000000000000048 := by
  exact walk_sound 87 _ _ _ _ 0x2e5860c0d382c8173c3890d5a6500b18756961ca8d0d347468c3268694464c70b12acd0e2e6c90d5a508183244709327090934a078e16acd0d327480c326c617585058a5e54a1752446193038cab1e3458910585ad586490a4054a17523878c4264918342c61c14b080d126531058293951c2c598343862c3444e1d1c2cd9f187960f1625519225d694206caab1a3971d2aa890e306151e1e28405 0 (by decide +kernel) 94
private theorem h244 : ¬Fits 94 0x3effffffffffffffffffffa0 0x618000000000000000000000 0x550000000000000000000000 0x480000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h241
  · intro e0 bit; exact h242
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 94 0x3fffffffffffffffffffffa0 0x618000000000000000000000 0x550000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h244
private theorem h246 : ¬Fits 94 0x3fffffffffffffffffffff20 0x60c000000000000000000000 0x555400000000000000000000 0x480000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x1413245c88e167960f185959c566cd262248e0a287481f2c2458d5c7c81a34286ae2844aac1c24c99543850c10a8d991864c0f1ab8e0d34a880e144ce123064c0d1684920222cb2122795081430485 0 (by decide +kernel) 94
private theorem h247 : ¬Fits 94 0x3fffffffffffffffffffff20 0x600000000000000000000000 0x55fea8000000000000000000 0x480000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x3e7c91c382c8212c6451a4e3c58e3c40e2f344922d5a5cb183c995a242586ab5c68989566899f2a4048d386510e202050c 0 (by decide +kernel) 94
private theorem h248 : ¬Fits 94 0x3fffffffffffffffffffff20 0x600000000000000000000000 0x555400000000000000000000 0x489000000000000000000000 := by
  exact walk_sound 88 _ _ _ _ 0x149e548ca111490c0d146878c3e5091e1c692ac1e3059e2c48e0e38351132030e1130393a23e7939b1864e881ab0e0d325c5880a3c509 0 (by decide +kernel) 94
private theorem h249 : ¬Fits 94 0x3fffffffffffffffffffffa0 0x600000000000000000000000 0x555400000000000000000000 0x480000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h246
  · intro e0 bit; exact h247
  · intro e0 e1 bit; exact h248
private theorem h250 : ¬Fits 94 0x3effffffffffffffffffff80 0x600000000000000000000060 0x57a800000000000000000000 0x492000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x19485cd255cbd39c262d31a22549111825010286cf091e74eae20345185a6481734345133234e232238595344cf25407d41d1e64c8f1644488 0 (by decide +kernel) 94
private theorem h251 : ¬Fits 94 0x3effffffffffffffffffff80 0x600000000000000000000060 0x550000000000000000000000 0x4b6900000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x62c3ab09953474b123840d9a5a4862b544c90b305098c545891b304459e362cb2424283891a6d6a11c4859b36406ab3c40c2822384aa3c40f172230f981858b2b1c345075458c9f566869e3a285aa2634c8e20ad00e423d71e30a888e182551c1a64e0d14a4d0e30986901634b1c1870c8f14a8d8d2c30b1a1eac60a1624388 0 (by decide +kernel) 94
private theorem h252 : ¬Fits 94 0x3effffffffffffffffffffa0 0x600000000000000000000060 0x550000000000000000000000 0x492000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h250
  · intro e0 e1 bit; exact h251
private theorem h253 : ¬Fits 94 0x3fffffffffffffffffffffa0 0x600000000000000000000000 0x550000000000000000000000 0x492000000000000000000000 := by
  apply split (p:=88) (by decide)
  · intro bit; exact h252
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h254 : ¬Fits 94 0x3fffffffffffffffffffffe0 0x600000000000000000000000 0x550000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact h249
  · intro e0 e1 bit; exact h253
private theorem h255 : ¬Fits 94 0x3f7fffffffffffffffffff00 0x63cf18000000000000000000 0x5000000000000000000000a0 0x4c8000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x48e1132587102e6461d4c40689546c71722387983430a21243c52e3a28caa1e4102c1c5950d142442d2e50818486088e12acb0b 0 (by decide +kernel) 94
private theorem h256 : ¬Fits 94 0x3f7fffffffffffffffffff00 0x63c600000000000000000000 0x5140000000000000000000a2 0x4c8000000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x129052694295eb0e0d1464c0f325c90a1894a122a5890c385c51b544058d1250b92347460a3a554121e2d52b3c48eab2430a95226541114844ad1e7d01c3430688 0 (by decide +kernel) 94
private theorem h257 : ¬Fits 94 0x3f7fffffffffffffffffff00 0x63c600000000000000000000 0x5000000000000000000000a0 0x4db200000000000000000000 := by
  exact walk_sound 86 _ _ _ _ 0x1656b4da25e58e8e286840a3270518504060d4244a935c3c7201c74a8c3e587113a4cd2d102868b 0 (by decide +kernel) 94
private theorem h258 : ¬Fits 94 0x3f7fffffffffffffffffff40 0x63c600000000000000000000 0x5000000000000000000000a0 0x4c8000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h255
  · intro e0 bit; exact h256
  · intro e0 e1 bit; exact h257
private theorem h259 : ¬Fits 94 0x3f7fffffffffffffffffff40 0x60c000000000000000000000 0x5000000000000000000000a0 0x4ee400000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x213e70f2b3e40b1c1cb4f10306470a128cb94463890d1e6141918b4c921c70c991e68a9d243848b0c90e8e2e60a903a6c49b2ab480b1aace133c44e131e2ce0e38586953248a2a2428c23207550a1824308 0 (by decide +kernel) 94
private theorem h260 : ¬Fits 94 0x3f7fffffffffffffffffff60 0x60c000000000000000000000 0x5000000000000000000000a0 0x4c8000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h258
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h259
private theorem h261 : ¬Fits 94 0x3fffffffffffffffffffff60 0x60c000000000000000000000 0x500000000000000000000000 0x4c8000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h260
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h262 : ¬Fits 94 0x3f7fffffffffffffffffff20 0x6000000000000000000000c0 0x51e280000000000000000000 0x4c8000000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x3aa4c0c3a5880f36b0a982eb860f1c44b9430949105ab4d0d5c354a520516211e5852f204cc89166cd09307c485304c80a1838d114054a1d545cdac362ce16223072e3a3cf991838c181e515911c2c4ac52bcd1c163571a1864c8e162541e205d5101868b8934a878c1628288 0 (by decide +kernel) 94
private theorem h263 : ¬Fits 94 0x3f7fffffffffffffffffff20 0x6000000000000000000000c0 0x50a000000000000000000000 0x4db200000000000000000000 := by
  exact walk_sound 87 _ _ _ _ 0x204c68fa75cbcc9824a8f0f245ca0a2248d113c3cd1b1e5501420284a63c40e172238d1c16592111c288181c4d1921e64c0b288571e1828488 0 (by decide +kernel) 94
private theorem h264 : ¬Fits 94 0x3f7fffffffffffffffffff60 0x6000000000000000000000c0 0x50a000000000000000000000 0x4c8000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h262
  · intro e0 e1 bit; exact h263
private theorem h265 : ¬Fits 94 0x3fffffffffffffffffffff60 0x600000000000000000000000 0x50a000000000000000000000 0x4c8000000000000000000000 := by
  apply split (p:=87) (by decide)
  · intro bit; exact h264
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h266 : ¬Fits 94 0x3fffffffffffffffffffff60 0x600000000000000000000000 0x500000000000000000000000 0x4c9900000000000000000000 := by
  exact walk_sound 89 _ _ _ _ 0x590294044f274084e9f5060b1516211281224e22405498b527d0282a4521324514a31e407191c5cc0d18a4a162e54b0e182cf962a590152878b08328498c3c70eaa3838f18208118e1a185894248d9a389931450608893e30a16266cf9c3c408891688a133240e133c4490b2464c242e40c94227558c162440a 0 (by decide +kernel) 94
private theorem h267 : ¬Fits 94 0x3fffffffffffffffffffffe0 0x600000000000000000000000 0x500000000000000000000000 0x4c8000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h261
  · intro e0 bit; exact h265
  · intro e0 e1 bit; exact h266
private theorem h268 : ¬Fits 94 0x3ffffffffffffffffffffff0 0x600000000000000000000000 0x500000000000000000000000 0x480000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h240
  · intro e0 bit; exact h254
  · intro e0 e1 bit; exact h267
private theorem h269 : ¬Fits 94 0x3ffffffffffffffffffffff8 0x600000000000000000000000 0x500000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h178
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact h268
private theorem h270 : ¬Fits 94 0x3ffffffffffffffffffffffc 0x600000000000000000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact h269
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h271 : ¬Fits 94 0x3ffffffffffffffffffffffe 0x400000000000000000000000 0x400000000000000000000000 0x400000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h270
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 94 3 := initial h271
end KG94At94

namespace KB94
theorem forced_94 : ¬TargetSums.Avoidable 94 3 := KG94At94.result
end KB94


theorem TargetSums.composite_94 : TargetSums.composite_94.Statement := KB94.forced_94
