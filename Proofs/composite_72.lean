import TargetSums.Statements

namespace KS72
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
end KS72

namespace KS72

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

end KS72

namespace KS72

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
end KS72

namespace KG72At72
open KS72
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 72 0xffffffffffffffefb0 0x1ffffff000000000000 0x1000000000000000000 0x1000000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x4090a48689243491310248a11a8c385088049f34804a22674822085518f2a6c38f3a6c28b4470b23225508e3e69115446c222168891d1a88e9140509051050e19123d119083c405247cd982288d043c210124274c97 0 (by decide +kernel) 72
private theorem h1 : ¬Fits 72 0xffffffffffffffefb0 0x1fff000000000000000 0x1001000000000000000 0x1000000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0xca3327890e244088d26788232a24695206cba11071108284cb112614b95266c7851e849840e58aa034504902288217268c908145488e2234409227101c247c8091e3878736684142c851043a4cb971e6c8972a40b93124041446483a2343891c2220d961e484111a88496246878436250973e5450b 0 (by decide +kernel) 72
private theorem h2 : ¬Fits 72 0xffffffffffffffffb0 0x1fff000000000000000 0x1000000000000000000 0x1000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 72 0xfbffffffffffffff80 0x1fffe00000000000000 0x1040000000000000000 0x1000000000000000040 := by
  exact walk_sound 65 _ _ _ _ 0x48da1324878a244900a164c8a216348961a4cd11161ca8c407c98d1a605143a3c717284ce100e50b99284c518186c621287920d104502032609951c8c61c1a6102210504231c3cd943a5cfa32a50b13326839c1e34c21146cb151e38f24182101e0e88c0e34343a01e20e87447c909 0 (by decide +kernel) 72
private theorem h4 : ¬Fits 72 0xfbffffffffffffff80 0x1ffe000000000000000 0x1144000000000000000 0x1000000000000000040 := by
  exact walk_sound 65 _ _ _ _ 0x13262111220444121260a12248048e0e747172654f161c405912824c9d1c20c0e2a788872a447883648f1a385858a 0 (by decide +kernel) 72
private theorem h5 : ¬Fits 72 0xfbffffffffffffff80 0x1ffe000000000000000 0x1040000000000000000 0x1100000000000000044 := by
  exact walk_sound 65 _ _ _ _ 0x18207d21e406c888244c60a36488121824a913a3c4102c38f091850915344c50b3c5c90b264458a2858515227850b104488a26805082c5d0902c305971850818386868928389141039190143882428289201c20b144660607 0 (by decide +kernel) 72
private theorem h6 : ¬Fits 72 0xfbffffffffffffff90 0x1ffe000000000000000 0x1040000000000000000 0x1000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 72 0xfbffffffffffffff90 0x1fc0000000000000000 0x10c2000000000000000 0x1000000000000000040 := by
  exact walk_sound 66 _ _ _ _ 0x445c60e14349181824610322498d182840e206050e1c3c419104069240205090e5870a1c30c1d1c34d0c4278b111a8d121385881d2240a0f34384092a3c5123c3040f1e24ea31a1cb9a3224a1f343ca991a5118c0e40b072274709224cd921054d151e5cc23127cc9c282820b 0 (by decide +kernel) 72
private theorem h8 : ¬Fits 72 0xf3ffffffffffffff80 0x1ffc000000000000000 0x1040000000000000020 0x1080000000000000042 := by
  exact walk_sound 64 _ _ _ _ 0x2a80ea2424841618805880e609881c3cb8e2a54688265c7143c30407226c69e2c74d0f1274b0e2c3078828487943c2c90e10806112e8080b101d11226386a1468080e163d0911858e1016244112630da01034b98284118f124cd162a6c70a 0 (by decide +kernel) 72
private theorem h9 : ¬Fits 72 0xf3ffffffffffffff80 0x1fc0000000000000000 0x1144000000000000022 0x1080000000000000042 := by
  exact walk_sound 64 _ _ _ _ 0x1d423088b0e8480d2c5858710309111048f881c24e10184cf881a74997243ca13165078b1238f0f205498e1040b913840607347d0a4204460f2434812384458a 0 (by decide +kernel) 72
private theorem h10 : ¬Fits 72 0xf3ffffffffffffff80 0x1fc0000000000000000 0x1040000000000000020 0x1188000000000000046 := by
  exact walk_sound 64 _ _ _ _ 0x3c7c7101e34895142c8111c508900e34b8f20544151a5c9080e30f911a50a0d168478d2a3058a1034a0c228078a385511e404c88c101c9a02c348a326344173c5c5922e304102c40f0b181cc9d263c60d4640509 0 (by decide +kernel) 72
private theorem h11 : ¬Fits 72 0xf3ffffffffffffff90 0x1fc0000000000000000 0x1040000000000000020 0x1080000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 72 0xfbffffffffffffff90 0x1fc0000000000000000 0x1040000000000000000 0x1080000000000000042 := by
  apply split (p:=67) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 72 0xfbffffffffffffffb0 0x1fc0000000000000000 0x1040000000000000000 0x1000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 72 0xffffffffffffffffb0 0x1fc0000000000000000 0x1040000000000000000 0x1000000000000000000 := by
  apply split (p:=66) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 72 0xfffffffffffffffff0 0x1fc0000000000000000 0x1000000000000000000 0x1000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 72 0xdfffffffffffffff60 0x1fffc00000000000000 0x1200000000000000000 0x1000000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x109a1a3cc0d143491330549900a50a0c2870886265451546806161c450172a504884624e981e7851b306cf1c22491892e8c51f1054d892854f8d1c50aa3441481f3c344220a7098e226ca91207429a2e50c083a64d0d108841c3664b0b 0 (by decide +kernel) 72
private theorem h17 : ¬Fits 72 0xddffffffffffffff20 0x1fff800000000000000 0x1224000000000000000 0x1000000000000000088 := by
  exact walk_sound 64 _ _ _ _ 0x5cd1e3a5d1941a44a8b207c71e461449b244c7901a6ca9f3e6060a 0 (by decide +kernel) 72
private theorem h18 : ¬Fits 72 0xddffffffffffffff20 0x1fe0000000000000000 0x126c900000000000000 0x1000000000000000088 := by
  exact walk_sound 64 _ _ _ _ 0x21203c924202ca96164cf0b1420e961c38f10185101622202942814821168028a3258c1f464d192185c51e365869d4434809 0 (by decide +kernel) 72
private theorem h19 : ¬Fits 72 0xddffffffffffffff20 0x1fe0000000000000000 0x1224000000000000000 0x104000000000000008a := by
  exact walk_sound 64 _ _ _ _ 0x711a244407a120445242a289992030a231824b0e20546903e34a1f16245092a3088916408893e7520b1420f91129098a28786a21638a90423c6913e88f202e2c8992e24517203cb901a28996226478c1220912186101d224470b22504913e2c4162634a903e30505 0 (by decide +kernel) 72
private theorem h20 : ¬Fits 72 0xddffffffffffffff60 0x1fe0000000000000000 0x1224000000000000000 0x1000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 72 0xdfffffffffffffff60 0x1fe0000000000000000 0x1224000000000000000 0x1000000000000000008 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 72 0xddffffffffffffff20 0x1fff800000000000000 0x1200000000000000090 0x1020000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0xc983c4518d18491102870e8c128d19816585952024695265910a188ca9444384922688d0d10649892630813403c4114460a8a2488e8e2c491183654585 0 (by decide +kernel) 72
private theorem h23 : ¬Fits 72 0xddffffffffffffff20 0x1fe0000000000000000 0x1248000000000000092 0x1020000000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x11942c3c8911a4c98c14211911a50a8a1048a0d468450b3c407993020515327880c1264f912e2cf8a26546973e3450c3e385892a4c60e1a44f92382c80a1a7d1162024fa2283ca9744384883a44f982a2d1172278588187099a3c2869322288921620c203c30485 0 (by decide +kernel) 72
private theorem h24 : ¬Fits 72 0xddffffffffffffff20 0x1fe0000000000000000 0x1200000000000000090 0x1060800000000000008 := by
  exact walk_sound 64 _ _ _ _ 0x28390214490f1616408111c54a101c3511318510101650a8e1e44f8c16210934878b902e58f8b344468a 0 (by decide +kernel) 72
private theorem h25 : ¬Fits 72 0xddffffffffffffff60 0x1fe0000000000000000 0x1200000000000000090 0x1020000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 72 0xdfffffffffffffff60 0x1fe0000000000000000 0x1200000000000000000 0x1020000000000000008 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 72 0xdfffffffffffffffe0 0x1fe0000000000000000 0x1200000000000000000 0x1000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 72 0xddffffffffffffff40 0x1efde00000000000000 0x1320000000000000000 0x1000000000000000088 := by
  exact walk_sound 64 _ _ _ _ 0xd951844f90143c98c227c60b107cc8c287918a1a5c72216209231a7910f126488f1e8c68a225d19c14344942c38d23222070d2264f231024b132c8c808385089c3a60606 0 (by decide +kernel) 72
private theorem h29 : ¬Fits 72 0xddffffffffffffff40 0x1e3c000000000000000 0x13b9000000000000000 0x1000000000000000088 := by
  exact walk_sound 64 _ _ _ _ 0x7510e2680b0f2240a92107480b206040b343ca984844d22328c79b4220609 0 (by decide +kernel) 72
private theorem h30 : ¬Fits 72 0xddffffffffffffff40 0x1e3c000000000000000 0x1320000000000000000 0x108000000000000008c := by
  exact walk_sound 64 _ _ _ _ 0x100c245049c263c5a22234b221c25090163920d1820692163d20e124118d268c60b10190941050f8d165c98c3e808971c74b0e2a450881824994185518b0c24a180c44a0b1060897464c68a 0 (by decide +kernel) 72
private theorem h31 : ¬Fits 72 0xddffffffffffffff60 0x1e3c000000000000000 0x1320000000000000000 0x1000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 72 0xdfffffffffffffff60 0x1e3c000000000000000 0x1320000000000000000 0x1000000000000000008 := by
  apply split (p:=65) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 72 0xdfffffffffffffff60 0x1e00000000000000000 0x1326400000000000000 0x1000000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x1f468911b242121324504092c647912a4c4113e48f8812291910c4c90f1a80f0f347840a42744103a44c9a3a58aa126784882889118146c6a01014f1e205c8053088805423070b 0 (by decide +kernel) 72
private theorem h34 : ¬Fits 72 0xdfffffffffffffff60 0x1e00000000000000000 0x1320000000000000000 0x1020000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x4484b08204848f1e4c696184049f22387a320248111e64f8a12205a21e28c211e2ca141051109145cf0d181891e2c80a0a1850b0b104490a2c40f8c1640f1f1651010247c50818244913034ba21e20d222e590931a44f8d1c2c305 0 (by decide +kernel) 72
private theorem h35 : ¬Fits 72 0xdfffffffffffffffe0 0x1e00000000000000000 0x1320000000000000000 0x1000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 72 0xdffffffffffffffec0 0x1efef00000000000000 0x1200000000000000000 0x1100000000000000008 := by
  exact walk_sound 65 _ _ _ _ 0x789102c30ca02464d8e0e2cf13164d189185898c34846890c58818288ca8a 0 (by decide +kernel) 72
private theorem h37 : ¬Fits 72 0xdffffffffffffffec0 0x1ef0000000000000000 0x1212000000000000000 0x1100000000000000008 := by
  exact walk_sound 65 _ _ _ _ 0x405858d20304a22838b1f182c51e1a40c8e123081f1c48f8b1228310243899216189a01a24a0f202cba2265048d323c715124890f483830a3a80496184448b2c484a0389058a303879512588a31a28a992c2891f3a2c307 0 (by decide +kernel) 72
private theorem h38 : ¬Fits 72 0xdffffffffffffffec0 0x1ef0000000000000000 0x1200000000000000000 0x1111000000000000008 := by
  exact walk_sound 65 _ _ _ _ 0xb4238c8f30410131a585202a2cc8f12283222828a0b202461b3c8cf911c28e931c5120f1624c941c4910a185898b209058a28846894658713222c5101a5108a18243233038a152e545061c60690306c8a14830487 0 (by decide +kernel) 72
private theorem h39 : ¬Fits 72 0xdfffffffffffffffc0 0x1ef0000000000000000 0x1200000000000000000 0x1100000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 72 0xdfffffffffffffffc0 0x1e00000000000000000 0x1290000000000000000 0x1100000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x132e78f0f1834690127870d2c305113e486172068689141879d3a3891314189101e48f0a0c2c39d2e38823222c60f3064a172c6871416545172e1899c181c48d4448a0f147870f248c68a168cc0c203c68b2c4108b3a3c507424c50924586072c54715223910a0e2c7961850c890e603a11828c0f225c89a141c6101c24aa2222c308 0 (by decide +kernel) 72
private theorem h41 : ¬Fits 72 0xdfffffffffffffffc0 0x1e00000000000000000 0x1200000000000000000 0x1188000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x222c54c183438b141e2cf151448b8712308211c405912e2c518285051234906071284a8b203070f1488b0b284cf8b181c41d3079111164c98b14248941a38a10323848a108d115144c80c16547161e2c99842244074088e131854411242869d2030b131028a14187c8a414203931a6070f162c9181a586211a20f931a5518c104510b267c6a11828b141658c9a1a20c211c1c486 0 (by decide +kernel) 72
private theorem h42 : ¬Fits 72 0xdfffffffffffffffe0 0x1e00000000000000000 0x1200000000000000000 0x1100000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 72 0xdffffffffffffffff0 0x1e00000000000000000 0x1200000000000000000 0x1000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 72 0xfffffffffffffffff0 0x1e00000000000000000 0x1200000000000000000 0x1000000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 72 0xfffffffffffffffff8 0x1e00000000000000000 0x1000000000000000000 0x1000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h46 : ¬Fits 72 0xffffffffffffffffc0 0x1bfd800000000000000 0x1400000000000000000 0x1000000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0xe20443cc24202c389305870c383891838488063c54aa026249073e6078f2250c200e34a1e3060b0b103469f1220c1622692133888c0e2c3c41440345a12a20d1212609a432743102a691931248a193624f1d0e307182284822123d09f181901220607213c60e10405869f1a18ea140604102634f9d4278a0a 0 (by decide +kernel) 72
private theorem h47 : ¬Fits 72 0xffffffffffffffffc0 0x1bb0000000000000000 0x14a0000000000000000 0x1000000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x485c6981e405212e3c71c16284a12838b231a2ca97348460e12189921a60f8a1665013404498c1c185a11e80b902a288932c3849b2a34d0e182c8952e7070c12210191a5480a184908f247870c12549902c5089e143089928846863648794184491a1a3c514164471126845861e78a121654b862678c1d4834407 0 (by decide +kernel) 72
private theorem h48 : ¬Fits 72 0xffffffffffffffffc0 0x1bb0000000000000000 0x1400000000000000000 0x1080000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x1cf921834b113c6061e244051f1c288a1263039f2e28699223059926389a322248153c5510d1618d9e4630a0e424860a3e447943e3c50b1e28a8c0c5c70f1c4878a2680592164c30c3458da218248111c74e8e185900d2c811a1243861f4844493324460a207c989243478c287918f225079b4060da3182839e1c28e94241c997204110e1268b8c36545123e30d9f30186972844c094058588 0 (by decide +kernel) 72
private theorem h49 : ¬Fits 72 0xffffffffffffffffe0 0x1bb0000000000000000 0x1400000000000000000 0x1000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 72 0xefffffffffffffffa0 0x1b6c000000000000000 0x1540000000000000000 0x1000000000000000010 := by
  exact walk_sound 66 _ _ _ _ 0x234270b0f185058a385c716262c51f282881d1c2c495463c89c1624e0a3a34793283458f288060a108cf961e60c0a308c6891688b0c2c7c60e2a5c60f1e3502120202a22c5910f1884b0c1e3c6051054e1f3450b0b146510f26610082e6508a1a2510e2040c882e8070928812222060d993e4c4852064f931a38f1f1a44d0c3e40c164048587 0 (by decide +kernel) 72
private theorem h51 : ¬Fits 72 0xefffffffffffffffa0 0x1b00000000000000000 0x1555000000000000000 0x1000000000000000010 := by
  exact walk_sound 66 _ _ _ _ 0x50f931844a0e12685902a28921143039d20389892a8870c2660622244498b201c293222c68f123cd8d182469738287a23c6861c3a390204290f8d125d011141cc2042508171c2c299444c59428284944228a20141ca1516489201424608 0 (by decide +kernel) 72
private theorem h52 : ¬Fits 72 0xefffffffffffffffa0 0x1b00000000000000000 0x1540000000000000000 0x1040000000000000010 := by
  exact walk_sound 66 _ _ _ _ 0x202a6d08e245c59f1a3900f242061c1c3d117103879018687881484a8d244880b445479132405081284f9618585921828d152674689184d10b1420e143490f132a3491e18205942438a8a247088b121cb204654a0a48547161420a113028a1b1a30f0a2a545101e7068816247931a4500e1050d8f46651111034c232c24a0b2a4840a186c911124cd9d2a5860a225c6a114407a21820b241060e0d122c385 0 (by decide +kernel) 72
private theorem h53 : ¬Fits 72 0xefffffffffffffffe0 0x1b00000000000000000 0x1540000000000000000 0x1000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 72 0xffffffffffffffffe0 0x1b00000000000000000 0x1540000000000000000 0x1000000000000000000 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 72 0xefffffffffffffffc0 0x1bd8000000000000000 0x1400000000000000014 0x1100000000000000000 := by
  exact walk_sound 66 _ _ _ _ 0x26490a3346461f243c414243859c44485922a4c5880e848941e605a0263c921161cca41628d961e4d0111a48a0c3c8d20a0e7cb0d264060a1a4091c142c3883c486123c30814243081a4041124142048f202cb1a3a345891c4d00b128d021488d11a1c506161c489181c4051d243482214387981860e8d161ca8a22606181e5888d0e6080c24485231c2441c28389142030d102868e0e1820e12106071028389203c20608206090e244069c4650506 0 (by decide +kernel) 72
private theorem h56 : ¬Fits 72 0xefffffffffffffff40 0x1b36000000000000000 0x14a0000000000000014 0x1100000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x3c9119526405892448618202c48a44486941e2c497228849f1e28420423470a285498a1658996186c709265508a1620793165500b185cb0a307868b104918c282cb0e2a4060a1a407953e48486 0 (by decide +kernel) 72
private theorem h57 : ¬Fits 72 0xefffffffffffffff40 0x1b00000000000000000 0x14a9400000000000014 0x1100000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x16405c6a2242cb951418997144c89f182c4932a188a21834793443c9943c446172418689384c5931c2c6232c34a991c30488 0 (by decide +kernel) 72
private theorem h58 : ¬Fits 72 0xefffffffffffffff40 0x1b00000000000000000 0x14a0000000000000014 0x1122000000000000000 := by
  exact walk_sound 65 _ _ _ _ 0x2c90b121c2c8171841116162c79024886081284a0e286060e40444881455016168ca92343848a4440793443448f2438aa01628406 0 (by decide +kernel) 72
private theorem h59 : ¬Fits 72 0xefffffffffffffffc0 0x1b00000000000000000 0x14a0000000000000014 0x1100000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 72 0xefffffffffffffffc0 0x1b00000000000000000 0x1400000000000000014 0x1188000000000000000 := by
  exact walk_sound 66 _ _ _ _ 0x897323079a387878f1a60521182c6921e345901839094164488f144898d264900e0e20c0f20486982a5510b141cb17262d091347d0991c2840632506912a2c4112a54b8e18289101e5c78a166c90e247468b248059b24692061460b0b4428b211e20389 0 (by decide +kernel) 72
private theorem h61 : ¬Fits 72 0xefffffffffffffffe0 0x1b00000000000000000 0x1400000000000000014 0x1100000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 72 0xffffffffffffffffe0 0x1b00000000000000000 0x1400000000000000000 0x1100000000000000000 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h63 : ¬Fits 72 0xfffffffffffffffff0 0x1b00000000000000000 0x1400000000000000000 0x1000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 72 0xf7ffffffffffffff90 0x18e3000000000000000 0x1680000000000000000 0x1000000000000000020 := by
  exact walk_sound 66 _ _ _ _ 0x111f2434515243491d1a28494243cc131a80589106488c2638888244500d166488f42448082c8858c223c88b32548a01620f221a242214058588228488b284450924407882e4059422745091830813325888e226c911406509f4824419324cd1f1a38a1930844903c4cb893838587 0 (by decide +kernel) 72
private theorem h65 : ¬Fits 72 0xf7ffffffffffffff90 0x18c0000000000000000 0x16da000000000000000 0x1000000000000000020 := by
  exact walk_sound 66 _ _ _ _ 0x223050704243c6a02650604128479222847042c84709402c5193044a921230d933e54a2324407a2182c5073450711282c390283c9192c8838c30846202c44ea11c6508e2634c993e3ce941c5880f261cf962c1c5162c34d1d382c488 0 (by decide +kernel) 72
private theorem h66 : ¬Fits 72 0xf7ffffffffffffff90 0x18c0000000000000000 0x1680000000000000000 0x1040000000000000020 := by
  exact walk_sound 66 _ _ _ _ 0x40c9b263cd8c1e3491210408091a4ca0b22747891c890141c4cb13181c89710710223a488111a3c40e128468e224c48c286060e403c488245870e36344932a80a080e291202e2490d3e50595282c493263051646385113830f0a128888f2a28aa2142c4113e3501618309961a250901a5500d104499f18245212828b0e403c40c1e310941a5c68f1a548081454ba2242c384 0 (by decide +kernel) 72
private theorem h67 : ¬Fits 72 0xf7ffffffffffffffd0 0x18c0000000000000000 0x1680000000000000000 0x1000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 72 0xffffffffffffffffd0 0x18c0000000000000000 0x1680000000000000000 0x1000000000000000000 := by
  apply split (p:=67) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 72 0xffffffffffffffff50 0x1830000000000000000 0x16b4000000000000000 0x1000000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0xe22503153448613408cf101e44497164c30d1824d892270a203a2c993462c90a20446a12238214423451322406184434514222d09b3a905040c7c8993064f91206060f3c44c8c3c3ca1b2228488 0 (by decide +kernel) 72
private theorem h70 : ¬Fits 72 0xffffffffffffffff50 0x1800000000000000000 0x16bd680000000000000 0x1000000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x234660594266820c386c7993671114244480d325449214443163634b15262859e1a205884280f8f3a70b9c206842016185084061098122460a2e882232628d101689184206c78e 0 (by decide +kernel) 72
private theorem h71 : ¬Fits 72 0xffffffffffffffff50 0x1800000000000000000 0x16b4000000000000000 0x1020000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x74b1e3844811203c49e3044892228c68c2260b231840a08402060b425871344305a31a4cc09308468b10105183040c0f2a6508f1040b191088f232e4c6121a2ca8c3e8cf9322385942650693226470d0828486 0 (by decide +kernel) 72
private theorem h72 : ¬Fits 72 0xffffffffffffffffd0 0x1800000000000000000 0x16b4000000000000000 0x1000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 72 0xf7ffffffffffffffc0 0x1800000000000000030 0x17e8000000000000000 0x1080000000000000000 := by
  exact walk_sound 66 _ _ _ _ 0x5cf912c7490e44547871a6c98c248050d106090d1668a0e3259016422c51e368c994148098e165918c486461942285882a7c79c462caa0288050d444518d267cea41620389385861730344181e887092e58c874488790285089e1820b21305440d2c54396463460b14910902230aa31034a0e1a8cb11163d1122048ea1182c49c2034aa116390161c88b0e2e485082a4c61238344102030a13166109e1424386 0 (by decide +kernel) 72
private theorem h74 : ¬Fits 72 0xf7ffffffffffffffc0 0x1800000000000000030 0x1680000000000000000 0x1188000000000000000 := by
  exact walk_sound 66 _ _ _ _ 0x211c74819326871d1e78d91187511a1848b0b30805871034ba21c5c5181e5480c1654a901c68c203a58713465038a1a21020223c41b1a39013161c90f1c44e8f2088687102909418608201c285912828b131644e8c1080fa41a1c309 0 (by decide +kernel) 72
private theorem h75 : ¬Fits 72 0xf7ffffffffffffffd0 0x1800000000000000030 0x1680000000000000000 0x1080000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 72 0xffffffffffffffffd0 0x1800000000000000000 0x1680000000000000000 0x1080000000000000000 := by
  apply split (p:=67) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h77 : ¬Fits 72 0xfffffffffffffffff0 0x1800000000000000000 0x1680000000000000000 0x1000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 72 0xffffffffffffffffc0 0x19cc000000000000000 0x1400000000000000000 0x1200000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x4d01314289981624f151e54e8e1621090165900d1458a1e48285a220243a23e790922e24917122c6121a50f0d122900f205468c164098d24444a018284142838b9c3a7070c2a205132c2cb0f40286094248515402c696327470b2c406203e886880e8090d1e4c708284c41838305072e3c69518506901c1c8941450f9a1620a232244912443469c3e40486 0 (by decide +kernel) 72
private theorem h79 : ¬Fits 72 0xffffffffffffffffc0 0x1980000000000000000 0x14a0000000000000000 0x1200000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x2c751a4424460f1e38420203879722205a2203d0971444a8c206078b10847131834f111e708081624aa03030c132830411223899d1c207a12c504932030aa1163450638484143a4068c2c4918f0c5d18c102c7151a5d18d1460c942c70d0d2850308168ca8e265040a2444510207460616250951444a0d1850a8e268860a2284622161849b285030b464c595282c490283899b1e286142c2cb0f38384861e307911c44aa22634407 0 (by decide +kernel) 72
private theorem h80 : ¬Fits 72 0xffffffffffffffffc0 0x1980000000000000000 0x1400000000000000000 0x1290000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x1a7c7132a50b2026306232224d93224c6a0123031a2038b0a405c9a11c245a03240686424072430184a12034a230c2c511243092316249901c78990183c9202c2cb201c305071e84a8d285480a28505131e887090e7098f266880b3e486922a40395422cc19181c4953e8499b2828308 0 (by decide +kernel) 72
private theorem h81 : ¬Fits 72 0xffffffffffffffffe0 0x1980000000000000000 0x1400000000000000000 0x1200000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 72 0xfbffffffffffffff20 0x1870c00000000000000 0x1540000000000000000 0x1200000000000000048 := by
  exact walk_sound 65 _ _ _ _ 0x38e1218608892688785147c88e22506914030d220a245a03028515284c48b4630794145c6991c2c4852a5861c42384902c2c81d182911f3680688 0 (by decide +kernel) 72
private theorem h83 : ¬Fits 72 0xfbffffffffffffff20 0x1860000000000000000 0x156a800000000000000 0x1200000000000000048 := by
  exact walk_sound 65 _ _ _ _ 0x1f242cc8d1e308121a4d00c408c28b142c815183ce0d148d120244c60e36585952c286182630a98322c488 0 (by decide +kernel) 72
private theorem h84 : ¬Fits 72 0xfbffffffffffffff20 0x1860000000000000000 0x1540000000000000000 0x1224000000000000048 := by
  exact walk_sound 65 _ _ _ _ 0x4054a1246506161c6890c264470b128080d2040709248c70b3e4c6172a2c513343099f1a2c48840545202c30a0b2c40689388458f184cc0b28805893e4c81422887201e28405 0 (by decide +kernel) 72
private theorem h85 : ¬Fits 72 0xfbffffffffffffffa0 0x1860000000000000000 0x1540000000000000000 0x1200000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 72 0xffffffffffffffffa0 0x1860000000000000000 0x1540000000000000000 0x1200000000000000000 := by
  apply split (p:=66) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 72 0xffffffffffffffffa0 0x1800000000000000000 0x1555000000000000000 0x1200000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x2678812185098c16549941860e1c26345950a3c50936448173c2c7172a58c152c349161250a0924648081430a182c8c6214450a0b1a78a8d242ca0e143041c32348121c28a8f164108a1824287 0 (by decide +kernel) 72
private theorem h88 : ¬Fits 72 0xffffffffffffffffa0 0x1800000000000000000 0x1540000000000000000 0x1248000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x212868f9926391921880b8c28583891a411141a5ca8e1248c0c2c7068a0e7c7962e4100e1e58a8c1230b0a1a4c80b265cf9e482c4871070a0b42486092254796203450e28288a01c2c987403c78b2224405 0 (by decide +kernel) 72
private theorem h89 : ¬Fits 72 0xffffffffffffffffe0 0x1800000000000000000 0x1540000000000000000 0x1200000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 72 0xffffffffffffffff60 0x1830000000000000000 0x1400000000000000000 0x1320000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x58ea242347123224b121a3cd941c489091618e11205500b1a5498b3070f890c20b10308cc8f18348181c84ba0449118d16691961858a913e2c689244050e3e3c592243099f1a20e952044f8d1268a0f207078a243c80e4028488283099a2c2c305 0 (by decide +kernel) 72
private theorem h91 : ¬Fits 72 0xffffffffffffffff60 0x1800000000000000000 0x1428000000000000000 0x1320000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x3e5d0141444d111e48a1014250151c6888e145c80f266d111469050910450151e5cf0f1c546922054e234054593282860e1674a2328390911c3ce8e1624f901a50a0b1254b0c227c60b1414406 0 (by decide +kernel) 72
private theorem h92 : ¬Fits 72 0xffffffffffffffff60 0x1800000000000000000 0x1400000000000000000 0x1326400000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x3869c427869d3e7ca863a78a930a4c7861e4d0922854f181850b8c167ca943e40e8b124cf1a3044494282459a26406131664b90227079b2615121162440a 0 (by decide +kernel) 72
private theorem h93 : ¬Fits 72 0xffffffffffffffffe0 0x1800000000000000000 0x1400000000000000000 0x1320000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 72 0xfffffffffffffffff0 0x1800000000000000000 0x1400000000000000000 0x1200000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 72 0xfffffffffffffffff8 0x1800000000000000000 0x1400000000000000000 0x1000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 72 0xfffffffffffffffffc 0x1800000000000000000 0x1000000000000000000 0x1000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h97 : ¬Fits 72 0xfffffffffffffffffe 0x1000000000000000000 0x1000000000000000000 0x1000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 72 3 := initial h97
end KG72At72

namespace KB72
theorem forced_72 : ¬TargetSums.Avoidable 72 3 := KG72At72.result
end KB72


theorem TargetSums.composite_72 : TargetSums.composite_72.Statement := KB72.forced_72
