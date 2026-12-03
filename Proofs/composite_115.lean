import TargetSums.Statements

namespace KS115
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
end KS115

namespace KS115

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

end KS115

namespace KS115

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
end KS115

namespace KG115At115
open KS115
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 115 0x7fffffffffffffffffffffeffefb0 0xffffffffffff80000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x94b1a544159a3675c0d388cd1646a8d0948999a55e4db941014a0772a8917462cb2372c889b204dc90709929e 0 (by decide +kernel) 115
private theorem h1 : ¬Fits 115 0x7fffffffffffffffffffffeffefb0 0xffffff80000000000000000000000 0x80000080000000000000000000000 0x80000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xf8f1cd199354216b144747b354c562f3cb4a8e3a4911220c9537246c2a8689ca1e6cad8aa6ac8228243c4904c20f934a41c924e40535284902122e49964288f081ccd42a14bd92836ace87546962d42bcc9b5cd5aa758bc41e444d18d48510163e85ca54ed879f4691b8d70852392abd6b15c80e993299a9408505a66ac4b17 0 (by decide +kernel) 115
private theorem h2 : ¬Fits 115 0x7ffffffffffffffffffffffffefb0 0xffffff80000000000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 115 0x7ff7fffffffffffffffffffffe3b0 0xffffffffc00000000000000000000 0x80080000000000000000000000000 0x80000000000000000000000001000 := by
  exact walk_sound 107 _ _ _ _ 0x26342915ccda22227d20f2e70dac3c48e913a21a2b66a9010325d03528255ac704531010b4e2f62c02b14a514b24264d9c5035494226d3a458c5015 0 (by decide +kernel) 115
private theorem h4 : ¬Fits 115 0x7ff7fffffffffffffffffffffe3b0 0xffffff00000000000000000000000 0x80280200000000000000000000000 0x80000000000000000000000001000 := by
  exact walk_sound 107 _ _ _ _ 0x4a24da01e80d8f0e610396c6d3a02271a8e2e70fa30ec539b3ea429250d4896 0 (by decide +kernel) 115
private theorem h5 : ¬Fits 115 0x7ff7fffffffffffffffffffffe3b0 0xffffff00000000000000000000000 0x80080000000000000000000000000 0x80200000000000000000000001004 := by
  exact walk_sound 107 _ _ _ _ 0x40e1b1a50d961e8d09e6e708a33a5dca31a94ca838488253e8d31036a88a07041c0e26246a34084ba24e807042660d2b38412b0725d01e3e6979c20c529c3a98f9e2820fa34884907 0 (by decide +kernel) 115
private theorem h6 : ¬Fits 115 0x7ff7fffffffffffffffffffffe7b0 0xffffff00000000000000000000000 0x80080000000000000000000000000 0x80000000000000000000000001000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 115 0x7ff7fffffffffffffffffffffe7b0 0xfff80000000000000000000000000 0x80180100000000000000000000000 0x80000000000000000000000001000 := by
  exact walk_sound 108 _ _ _ _ 0x932326c7af7288b0e467d2112a88b2f223c6ac503d51b607c7a214886954ea118f4ce081e58cdb8e4464b18226998e1edd7103ecc90d207189e286182f42d9c0e6e151b60e2021f209d11d664c517 0 (by decide +kernel) 115
private theorem h8 : ¬Fits 115 0x7fe7fffffffffffffffffffffe3b0 0xfffffe00000000000000000000000 0x80080000000000000000000000800 0x80100000000000000000000001002 := by
  exact walk_sound 106 _ _ _ _ 0x7159508452103c6ce0d12849a7343c7055e4caa12edcb0e2489b931e14e9934496194e849840ed4f944ebdc922a48e153a451292694e3820504a30ec5084448c29c50748a13c84f0e08692a552789873e812224484908 0 (by decide +kernel) 115
private theorem h9 : ¬Fits 115 0x7fe7fffffffffffffffffffffe3b0 0xfff80000000000000000000000000 0x80280200000000000000000000802 0x80100000000000000000000001002 := by
  exact walk_sound 106 _ _ _ _ 0xa4f9442510152a7d81c4eddcb120990a0342518e46e4c0d4cdd898426cca24660b96 0 (by decide +kernel) 115
private theorem h10 : ¬Fits 115 0x7fe7fffffffffffffffffffffe3b0 0xfff80000000000000000000000000 0x80080000000000000000000000800 0x80300400000000000000000001006 := by
  exact walk_sound 106 _ _ _ _ 0xadb314a94db84a54f963a1c9a534647840a88c1c2014d15262039262808a33e58b8f448cba128d078e1ac0d923a7c9844ac5cb63e4c39f4668704268db920ea90ad7240a89 0 (by decide +kernel) 115
private theorem h11 : ¬Fits 115 0x7fe7fffffffffffffffffffffe7b0 0xfff80000000000000000000000000 0x80080000000000000000000000800 0x80100000000000000000000001002 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 115 0x7ff7fffffffffffffffffffffe7b0 0xfff80000000000000000000000000 0x80080000000000000000000000000 0x80100000000000000000000001002 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 115 0x7ff7fffffffffffffffffffffefb0 0xfff80000000000000000000000000 0x80080000000000000000000000000 0x80000000000000000000000001000 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 115 0x7ffffffffffffffffffffffffefb0 0xfff80000000000000000000000000 0x80080000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 115 0x7ffffffffffffffffffffffffffb0 0xfff80000000000000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 115 0x7dffffffffffffffffffffffffd80 0xffffff80000000000000000000000 0x82000000000000000000000000000 0x80000000000000000000000000040 := by
  exact walk_sound 107 _ _ _ _ 0xb8e173a8c8a61c54f8a1a7cf0e3ec0c0d0e716143a5d7a56cdd8b27278a1762952203c6059d465d41d1674e8b269dc973e58e1350591a2223039a2059c3772e11b9709530d56451ab4a8581e36591217244fa75a74a2c2e60a8b3ed1c8b48bcd2444a15a14ea931460bd012 0 (by decide +kernel) 115
private theorem h17 : ¬Fits 115 0x7dffffffffffffffffffffffffd80 0xffff0000000000000000000000000 0x82410000000000000000000000000 0x80000000000000000000000000040 := by
  exact walk_sound 107 _ _ _ _ 0x1c30cd9081a38b94246089a28708ab20d1c315ce08ae68a8d9c34a05b12c91b8e6c78aa134bca0c2a819901a90f1b207ce1758e4b0868a0e975674a1740748252c350a65889895647070f 0 (by decide +kernel) 115
private theorem h18 : ¬Fits 115 0x7dbfffffffffffffffffffffffc80 0xffffff00000000000000000000000 0x82000000000000000000000000208 0x80400000000000000000000000040 := by
  exact walk_sound 105 _ _ _ _ 0x2a3e5d0271c2d09d22856971c28f1d2879a17147dc16201d61f2a7cfa41638e221e85c141c1d01d2045218508498a386940e68c4b242888c1e2a80f8e68c47215ee0c1370d4d8d 0 (by decide +kernel) 115
private theorem h19 : ¬Fits 115 0x7dbfffffffffffffffffffffffc80 0xffff0000000000000000000000000 0x8282000000000000000000000020a 0x80400000000000000000000000040 := by
  exact walk_sound 105 _ _ _ _ 0x667c89c305c51c66547a134c8b0f3acd7b73e845130e70f8f427c80a3c59c931635c1724846a23c6868b0ebce213e49233241c52f3e40ea31665c9418890a3667878e 0 (by decide +kernel) 115
private theorem h20 : ¬Fits 115 0x7dbfffffffffffffffffffffffc80 0xffff0000000000000000000000000 0x82000000000000000000000000208 0x80c04000000000000000000000040 := by
  exact walk_sound 105 _ _ _ _ 0xc171e1a88a324029020144101d1c5d08b229081e427468e42a9c92163da9f148c8af426590a1c3d01d1e8588f1c6d8933cbc78c146d69216c489c6a8851f2eccb0e1e78f1036c0a8c3edc634222858d3ed1096387c823285870d4074e143448ea34044587 0 (by decide +kernel) 115
private theorem h21 : ¬Fits 115 0x7dbfffffffffffffffffffffffd80 0xffff0000000000000000000000000 0x82000000000000000000000000208 0x80400000000000000000000000040 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 115 0x7dffffffffffffffffffffffffd80 0xffff0000000000000000000000000 0x82000000000000000000000000000 0x80400000000000000000000000040 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 115 0x7dfffffffffffffffffffffffff80 0xffff0000000000000000000000000 0x82000000000000000000000000000 0x80000000000000000000000000040 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 115 0x75dfffffffffffffffffffffffb80 0xfffffc00000000000000000000000 0x8a200000000000000000000000000 0x80000000000000000000000000450 := by
  exact walk_sound 105 _ _ _ _ 0x1a202a80a2e2a3471d3c41238203849e18750094244e0c1e847a13434cb024307084048e164638e37303519334847a12a98d8c2048e216e888875a6899a7244a994044dae22547a938cd38c2060d9e4820c9838b1890246cf9e3280d2626b8ea54c84b0b 0 (by decide +kernel) 115
private theorem h25 : ¬Fits 115 0x75dfffffffffffffffffffffffb80 0xfff00000000000000000000000000 0x8a228800000000000000000000000 0x80000000000000000000000000450 := by
  exact walk_sound 105 _ _ _ _ 0x70749203e3c7303a5d20d42c4a9110bc69b404931c28718101c312a03adc60f40d888d7021c0c24257a34440e21107dc8d1248da12c95c92106d13628247075c749231a5cc1036c098c129d11c6644623604c488488cf8f42dc98948d899a5e61c8d12203a52cdc79368651985a6cc9d5a64a0e4a5d5b14a80b1d4484b1e28389a3349cd181c84e311c5080b 0 (by decide +kernel) 115
private theorem h26 : ¬Fits 115 0x75dffffffffffffffffffffffff80 0xfff00000000000000000000000000 0x8a200000000000000000000000000 0x80000000000000000000000000450 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 115 0x7ddffffffffffffffffffffffff80 0xfff00000000000000000000000000 0x8a200000000000000000000000000 0x80000000000000000000000000440 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 115 0x7dfffffffffffffffffffffffff80 0xfff00000000000000000000000000 0x8a200000000000000000000000000 0x80000000000000000000000000040 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 115 0x75fffffffffffffffffffffffef00 0xfffffffe000000000000000000000 0x82000000000000000000000000010 0x88000000000000000000000000044 := by
  exact walk_sound 105 _ _ _ _ 0x214ead38a206949c5a48b1356c4ba020592966468a25468d098 0 (by decide +kernel) 115
private theorem h30 : ¬Fits 115 0x75fffffffffffffffffffffffef00 0xffffe000000000000000000000000 0x82082000000000000000000000010 0x88000000000000000000000000044 := by
  exact walk_sound 105 _ _ _ _ 0x213c4d6b33a64f20204cda43258d124a696a94070aab30c8b10146d20f5ed51ad3868da144acc332c4051f388cf14329c6a87248708 0 (by decide +kernel) 115
private theorem h31 : ¬Fits 115 0x75fffffffffffffffffffffffef00 0xffffe000000000000000000000000 0x82000000000000000000000000010 0x88088000000000000000000000044 := by
  exact walk_sound 105 _ _ _ _ 0x25542c8af66950a2204cda4347092770d52b32468b983c78db5205042138bd3923058ea44058721423ce8b5a6c80a 0 (by decide +kernel) 115
private theorem h32 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xffffe000000000000000000000000 0x82000000000000000000000000010 0x88000000000000000000000000044 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 115 0x74ffffffffffffffffffffffffd00 0xfffff800000000000000000000000 0x83040000000000000000000000010 0x880000000000000000000000000cc := by
  exact walk_sound 104 _ _ _ _ 0xd8f6ae51943e9459956587903a7451a3e444266a485b84261b962048ca45088a0d 0 (by decide +kernel) 115
private theorem h34 : ¬Fits 115 0x74ffffffffffffffffffffffffd00 0xfff00000000000000000000000000 0x83458200000000000000000000010 0x880000000000000000000000000cc := by
  exact walk_sound 104 _ _ _ _ 0x343c4911c6c5080c728c6211c89a911a28a9c4850e1c24657961a30f97624871b6a35b0e1e2841f187c4233e2051846d878d46686b45088ba41c6d10d3c7470c20e51164438f23444441f44390a92c4860b 0 (by decide +kernel) 115
private theorem h35 : ¬Fits 115 0x74ffffffffffffffffffffffffd00 0xfff00000000000000000000000000 0x83040000000000000000000000010 0x884400000000000000000000000cc := by
  exact walk_sound 104 _ _ _ _ 0x68bca981abcb98326488f1849b923e3d21f20385b44850f9f1c3cd9e2679a931e2c531444cf1e1a4589e2880f921c85c96182922040411b622310995e5879a5e5580d1828588 0 (by decide +kernel) 115
private theorem h36 : ¬Fits 115 0x74fffffffffffffffffffffffff00 0xfff00000000000000000000000000 0x83040000000000000000000000010 0x880000000000000000000000000cc := by
  apply split (p:=9) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xfff00000000000000000000000000 0x83040000000000000000000000010 0x88000000000000000000000000044 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 115 0x74efffffffffffffffffffffff700 0xfffffe00000000000000000000000 0x820000000000000000000000008b2 0x89100000000000000000000000044 := by
  exact walk_sound 103 _ _ _ _ 0xd9ba22c9c91f36b4b9012d0e92447468946d0a8f10e4f964840e1d38447084848f1f723c69f2a90c11102589d285d9141a8ceb22a38425723da39202461f30b4915368c81c2670688444d9161e250286888a0a 0 (by decide +kernel) 115
private theorem h39 : ¬Fits 115 0x74efffffffffffffffffffffff700 0xfff00000000000000000000000000 0x820000000000000000000000008b2 0x89112200000000000000000000044 := by
  exact walk_sound 103 _ _ _ _ 0xd191b2468c912ed5094247d00d1438da32279b151421192365528c5090b2d2a3051060c8d8c1cc0b9544446b442491123e4c6886064b9f2254d8d368888e1088fb31a39135222060a6e80a1f3650e1522286b02e4cc992228fb42c40609 0 (by decide +kernel) 115
private theorem h40 : ¬Fits 115 0x74effffffffffffffffffffffff00 0xfff00000000000000000000000000 0x820000000000000000000000008b2 0x89100000000000000000000000044 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 115 0x75effffffffffffffffffffffff00 0xfff00000000000000000000000000 0x82000000000000000000000000830 0x89100000000000000000000000044 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h42 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xfff00000000000000000000000000 0x82000000000000000000000000010 0x89100000000000000000000000044 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h43 : ¬Fits 115 0x75fffffffffffffffffffffffff80 0xfff00000000000000000000000000 0x82000000000000000000000000010 0x88000000000000000000000000044 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 115 0x7dfffffffffffffffffffffffff80 0xfff00000000000000000000000000 0x82000000000000000000000000000 0x88000000000000000000000000044 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 115 0x7dfffffffffffffffffffffffff90 0xfff00000000000000000000000000 0x82000000000000000000000000000 0x80000000000000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 115 0x79efffffffffffffffffffffff780 0xfffffc00000000000000000000000 0x86100000000000000000000000000 0x80000000000000000000000000860 := by
  exact walk_sound 105 _ _ _ _ 0xe10953a70717364c48c42844a0625070d4034e212084db1263c4a12084c9128798921a303b5385499b3250f8d388c825724860760608196e3c921724c7096c94721463462d4669896221d09d3a3cf1d2638d254cc1092106c8304ca4a203e40a9a346d2af20547ae48593341c48b9c3a7079e5c3c70938d4fa4547cc9b22c4e265884a0a 0 (by decide +kernel) 115
private theorem h47 : ¬Fits 115 0x79efffffffffffffffffffffff780 0xfe1fc000000000000000000000000 0x8e710000000000000000000000000 0x80000000000000000000000000860 := by
  exact walk_sound 105 _ _ _ _ 0x6e788ae405d2251241b24308908a2ee090d181ceb83a38fa0184531432750921a7118e38dc98a1220e202c8dc181240c1c4098b0e1488d0c2698c8d32e0c327224507386ca9f5e5c8a31c8cc9438acc235285638122840f 0 (by decide +kernel) 115
private theorem h48 : ¬Fits 115 0x79efffffffffffffffffffffff780 0xfe1fc000000000000000000000000 0x86100000000000000000000000000 0x880000000000000000000000008e6 := by
  exact walk_sound 105 _ _ _ _ 0x1c1b1c95022103cf2210515972241511344571b207911030a0b11146091b38d888a48d890e10259193094f8f207548e44d0a10146908f3c491981438f9e14d888c10e5118408892b2e4051c3a3130a4cd8a0e12a0cb6305cf966c68687 0 (by decide +kernel) 115
private theorem h49 : ¬Fits 115 0x79efffffffffffffffffffffff790 0xfe1fc000000000000000000000000 0x86100000000000000000000000000 0x80000000000000000000000000860 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 115 0x79ffffffffffffffffffffffff790 0xfe1fc000000000000000000000000 0x86100000000000000000000000000 0x80000000000000000000000000060 := by
  apply split (p:=104) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 115 0x79ffffffffffffffffffffffff790 0xfe000000000000000000000000000 0x8610c200000000000000000000000 0x80000000000000000000000000060 := by
  exact walk_sound 107 _ _ _ _ 0x11325098a0a4490c0e3494aa6306c78a1868d953c7878a52d0e25663c70d4064b91225979a2ab088e12759b85e84b0972e052c64c8c376e907336484da642d9311325d61c5091ca16c44b10 0 (by decide +kernel) 115
private theorem h52 : ¬Fits 115 0x79ffffffffffffffffffffffff790 0xfe000000000000000000000000000 0x86100000000000000000000000000 0x80100000000000000000000000060 := by
  exact walk_sound 107 _ _ _ _ 0xd5c192a78f0f30d9193425508c1c29b1f2071211247d09346693961c346097290927407510f1c3561c2468c8e1a64d0f32d0c0d182571d2c8491a1a44d1a1a79a902230508708072044307b6364d29b243901f684878d14b9218448080a4c8c6186e4c90f10acf94289079744d9b91208118e38c488c3ed890d38d52221028487 0 (by decide +kernel) 115
private theorem h53 : ¬Fits 115 0x79fffffffffffffffffffffffff90 0xfe000000000000000000000000000 0x86100000000000000000000000000 0x80000000000000000000000000060 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 115 0x7dfffffffffffffffffffffffff90 0xfe000000000000000000000000000 0x86100000000000000000000000000 0x80000000000000000000000000040 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 115 0x79ffffffffffffffffffffffffb80 0xfffff800000000000000000000000 0x82000000000000000000000000020 0x84000000000000000000000000042 := by
  exact walk_sound 106 _ _ _ _ 0x4ed10137268824443c41b345438c388859e2e404a050a0a900e7d01266e49881ad53b966a118f4071839245061d462d0b330411b5283c4a1426cc1d2ed4e0e 0 (by decide +kernel) 115
private theorem h56 : ¬Fits 115 0x79ffffffffffffffffffffffffb80 0xffe00000000000000000000000000 0x82208000000000000000000000020 0x84000000000000000000000000042 := by
  exact walk_sound 106 _ _ _ _ 0xd0f8f227118f1ae4f953ed4b8f1cd0f133c8c60d4a65a14243c42f3c38a193c590a02e69814203d91b288c6a530c0b911884c302830a312ee068e167119440e490c1c211b12c74c0d2eb8b0c1c558921c65796623880b101d91e2878f084a7c4071688f9220c0c31104c7241c7580826691993c9899a348c70b20b0c973c7870c3a7481f5a5070b1ec8f133a904196e6038d566cba14c6cb0c388491f62548a66e391a73c40589 0 (by decide +kernel) 115
private theorem h57 : ¬Fits 115 0x79dfffffffffffffffffffffff980 0xfffff000000000000000000000000 0x82000000000000000000000000430 0x84210000000000000000000000042 := by
  exact walk_sound 104 _ _ _ _ 0x3148494922e7cf101c2d39160607153e40e211a2109e724c7073c84a2672405a41ce481738c120d3c8cb202ec088b606838f 0 (by decide +kernel) 115
private theorem h58 : ¬Fits 115 0x79dfffffffffffffffffffffff980 0xffe00000000000000000000000000 0x82410000000000000000000000432 0x84210000000000000000000000042 := by
  exact walk_sound 104 _ _ _ _ 0x625ce8f6c8c88c64709a226745901cd8f933c8880c4684921665070d10c4c9540785904288b10167db131839921265510b42619151c3501b62486966455a0d1c30407 0 (by decide +kernel) 115
private theorem h59 : ¬Fits 115 0x79dfffffffffffffffffffffff980 0xffe00000000000000000000000000 0x82000000000000000000000000430 0x84631080000000000000000000042 := by
  exact walk_sound 104 _ _ _ _ 0x36ddb30266118f3e7489764809a040346312e552114a7c90b10c09984640f1e202d0a01a8c635202c4076a98c172a7101a201c5a8207d3a0201d235243440e 0 (by decide +kernel) 115
private theorem h60 : ¬Fits 115 0x79dfffffffffffffffffffffffb80 0xffe00000000000000000000000000 0x82000000000000000000000000430 0x84210000000000000000000000042 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h59
private theorem h61 : ¬Fits 115 0x79ffffffffffffffffffffffffb80 0xffe00000000000000000000000000 0x82000000000000000000000000020 0x84210000000000000000000000042 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h62 : ¬Fits 115 0x79fffffffffffffffffffffffff80 0xffe00000000000000000000000000 0x82000000000000000000000000020 0x84000000000000000000000000042 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 115 0x71ffffffffffffffffffffffffb80 0xfe3f8000000000000000000000000 0x8a200000000000000000000000022 0x84000000000000000000000000052 := by
  exact walk_sound 105 _ _ _ _ 0xd599a2c3da192e7cd111241999306d08f2264e943ad09911c21c1e2ce0c9634d0a8d12b8a136c9049f724c6886e80d381e44f1d688c80c0ee461d1ac4e901278b9244e4a0c1cc4e9438c8b0d4895c90183da1d248930d0e751392441c364e490954e586102ee4ea6727088b 0 (by decide +kernel) 115
private theorem h64 : ¬Fits 115 0x71ffffffffffffffffffffffffb80 0xfe000000000000000000000000000 0x8a228800000000000000000000022 0x84000000000000000000000000052 := by
  exact walk_sound 105 _ _ _ _ 0x3ecdc1f2425a19269040b389079d3840db9221c48c2c7091f664079e3c311b4224840d367cb9e36c0913306cf38686911c7050a9f4e246ae32590a2123458f4a4dba328e0e153264d073e35118242059742512392c30d333065c941e2c48e 0 (by decide +kernel) 115
private theorem h65 : ¬Fits 115 0x71ffffffffffffffffffffffffb80 0xfe000000000000000000000000000 0x8a200000000000000000000000022 0x84210000000000000000000000052 := by
  exact walk_sound 105 _ _ _ _ 0xd9b9e4249c1c1878f101a55a1d1e7138e20a491732c0a13161db20324089d4a40f9916486b43e4111e1a311231a91892182c388708489b425c9272e5921216889262c406085a6ce2268509a342dc9966a55a8d1820709 0 (by decide +kernel) 115
private theorem h66 : ¬Fits 115 0x71fffffffffffffffffffffffff80 0xfe000000000000000000000000000 0x8a200000000000000000000000022 0x84000000000000000000000000052 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 115 0x79fffffffffffffffffffffffff80 0xfe000000000000000000000000000 0x8a200000000000000000000000022 0x84000000000000000000000000042 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 115 0x71ffffffffffffffffffffffffd80 0xfe7f0000000000000000000000000 0x82000000000000000000000000030 0x8c400000000000000000000000046 := by
  exact walk_sound 105 _ _ _ _ 0x6e8489b1ca8896462c7a10e71314423109b202c6a5305ca9534415113c80e10161d21d226d98e2634434323599d1ed8f931cd93123ce4a0c16d8e96408c78e46609a46a4870c10d1096443ce211c210251a6d9931c2cf9f1e7d9921a7cd0d724058c0eb91994ec5c8e2664f933a5890f407042544203a3624860d465d89d6a8080a 0 (by decide +kernel) 115
private theorem h69 : ¬Fits 115 0x71ffffffffffffffffffffffffd80 0xfe000000000000000000000000000 0x82410000000000000000000000030 0x8c400000000000000000000000046 := by
  exact walk_sound 105 _ _ _ _ 0x6edd19018dce0c4a746111ad12903c8c60a3e31b161a2da212a88e901880e9242d8a0b1a74f0e40d488c4630d8f3ed078e16796131421a992a7508b1c88f113ed880b18dcc95447068b5089c911e296952870e8f1681a8e24810127278f1130d1422208508a3acc98b2230407 0 (by decide +kernel) 115
private theorem h70 : ¬Fits 115 0x71ffffffffffffffffffffffffd80 0xfe000000000000000000000000000 0x82000000000000000000000000030 0x8c462000000000000000000000046 := by
  exact walk_sound 105 _ _ _ _ 0x19154068ea03c48c3714746b636407353e34ca5364c7b74c888a32a611900eb4d92489479d3a48ab1263c38a1645b3234508343a44db4203c7363e4521b1c3d01a4e60988428451b6c5079d6845b0f101c6b44848c212e71817144121032911933c649934e6478a10e4e1938a481b5c5078b3e90811725198d242038c 0 (by decide +kernel) 115
private theorem h71 : ¬Fits 115 0x71fffffffffffffffffffffffff80 0xfe000000000000000000000000000 0x82000000000000000000000000030 0x8c400000000000000000000000046 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 115 0x79fffffffffffffffffffffffff80 0xfe000000000000000000000000000 0x82000000000000000000000000020 0x8c400000000000000000000000046 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h73 : ¬Fits 115 0x79fffffffffffffffffffffffff90 0xfe000000000000000000000000000 0x82000000000000000000000000020 0x84000000000000000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 115 0x7dfffffffffffffffffffffffff90 0xfe000000000000000000000000000 0x82000000000000000000000000000 0x84000000000000000000000000042 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h75 : ¬Fits 115 0x7dfffffffffffffffffffffffffb0 0xfe000000000000000000000000000 0x82000000000000000000000000000 0x80000000000000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 115 0x7ffffffffffffffffffffffffffb0 0xfe000000000000000000000000000 0x82000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 115 0x7fffffffffffffffffffffffffff0 0xfe000000000000000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h78 : ¬Fits 115 0x6fffffffffffffffffffffffff760 0xffffffc0000000000000000000000 0x90000000000000000000000000000 0x80000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x1b5a7500d408d22620449282e20daf606181d66549923c758ae3e98fa53ea02a356892b2385d6953c6c934306472d32e1b1c228532958bd3a214d0f96 0 (by decide +kernel) 115
private theorem h79 : ¬Fits 115 0x6fffffffffffffffffffffffff760 0xfffe0000000000000000000000000 0x90120000000000000000000000000 0x80000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0xc0f3625b0c1a2172f0ac430862b4c8c64d4e1c445151f5498c9c227918c40808063ab518840d8a0c12758104c9583928b889e623c499624d1265a8c286146cc35404cf30364122628b0b8f3aa1190666868e 0 (by decide +kernel) 115
private theorem h80 : ¬Fits 115 0x6fffffffffffffffffffffffff760 0xfffe0000000000000000000000000 0x90000000000000000000000000000 0x80100000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0xa9b966c447242ea8e1b32e4a0c1a9ce983088b8f2e95427305468a3ee15953c350201a4ce9c3660f9a3ac111320156a0285119538a079d625c70c4864e14626471c3ecca110cbd2163e7c70f4e94d9c1c153b230345203c399240c81c8f1469c0f6c406a23e48e381c44bb5349cf19726c28c54b4c9f54708ae244d1982a3d5b22e30f2722acca04250488 0 (by decide +kernel) 115
private theorem h81 : ¬Fits 115 0x6ffffffffffffffffffffffffff60 0xfffe0000000000000000000000000 0x90000000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 115 0x6efffffffffffffffffffffffff20 0xfffc0000000000000000000000000 0x91200000000000000000000000000 0x80000000000000000000000000088 := by
  exact walk_sound 107 _ _ _ _ 0x70810904c8d0381e308a9645d6a03479922302ccb53c518a142448086269a374884ba546d08941ae0e1644411081ad138f46e49100a813882ca8b9240744206e38905167138d4e7080b44dc7b72238f9e2c79b976e642895a6cb294a4c9256eac9961e8879e1e4d2292459a9f407128f5a892af6e6460a 0 (by decide +kernel) 115
private theorem h83 : ¬Fits 115 0x6cffffffffffffffffffffffffd20 0xff7f8000000000000000000000000 0x93648000000000000000000000000 0x800000000000000000000000000c8 := by
  exact walk_sound 105 _ _ _ _ 0x547492170b489916b501914752112cc0e8a1a8d0134074b1c684db91446d1351628690 0 (by decide +kernel) 115
private theorem h84 : ¬Fits 115 0x6cffffffffffffffffffffffffd20 0xff000000000000000000000000000 0x936db240000000000000000000000 0x800000000000000000000000000c8 := by
  exact walk_sound 105 _ _ _ _ 0xd10913e8c80b4290721208cc8e1621c213075a911e7508d34d4a101014d212480c14106db126a405a43ad0a114acc9b168e040b0a291a51ab9a16264d53034d8e1b3c612b52a949a04a34e2c323c90c 0 (by decide +kernel) 115
private theorem h85 : ¬Fits 115 0x6cffffffffffffffffffffffffd20 0xff000000000000000000000000000 0x93648000000000000000000000000 0x804000000000000000000000000c8 := by
  exact walk_sound 105 _ _ _ _ 0x6678f0e20dcf91368090a1e29ba12c84e0c3cd0a0a202daa0267908d226d0103ed090d1688f8d44cc90c4a85b8f2084c331c3458a1048e91463cf9f247da901638ea5188cf0b1481a8c70388301a8c91b463d1164e6478c4ed91a2605cc172a6459e1678e961444405 0 (by decide +kernel) 115
private theorem h86 : ¬Fits 115 0x6cfffffffffffffffffffffffff20 0xff000000000000000000000000000 0x93648000000000000000000000000 0x800000000000000000000000000c8 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 115 0x6efffffffffffffffffffffffff20 0xff000000000000000000000000000 0x93648000000000000000000000000 0x80000000000000000000000000088 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 115 0x6cfffffffffffffffffffffffff00 0xfff80000000000000000000000000 0x91200000000000000000000000048 0x8200000000000000000000000008a := by
  exact walk_sound 105 _ _ _ _ 0x334248b9e1c65a981a64b1032bcc0f1231c9e1e85a132068d0e42c488d1084cb31a2100d6e204b9686940e2890a18249c8383440e382c3c40c4a64ba220c8d9022b4c8f1060f1544a48941c2d99f2c848a0203529f228882272405894638eb3463510e48688094250f0e46c4c34123c5887288aa13a44719464512b2c4069b3a3911b2ee1125444972f726060a 0 (by decide +kernel) 115
private theorem h89 : ¬Fits 115 0x68ffffffffffffffffffffffffe00 0xffff0000000000000000000000000 0x95a9000000000000000000000004a 0x820000000000000000000000000aa := by
  exact walk_sound 103 _ _ _ _ 0x689481d1ca071e30e0b8b1ed5299466531824345353a6109f1c79c921a2d1a42eb0a8e48e4836143c609 0 (by decide +kernel) 115
private theorem h90 : ¬Fits 115 0x68ffffffffffffffffffffffffe00 0xff000000000000000000000000000 0x95bda90000000000000000000004a 0x820000000000000000000000000aa := by
  exact walk_sound 103 _ _ _ _ 0x1aa0268108944dc60b1c6918e34d0a0c28d8bb4183c6ae3e5528946d8a9122e4b395288da4305d09e1230c97307dc13122c83248848203a5c8a21a691124669317223848a 0 (by decide +kernel) 115
private theorem h91 : ¬Fits 115 0x68ffffffffffffffffffffffffe00 0xff000000000000000000000000000 0x95a9000000000000000000000004a 0x828200000000000000000000000aa := by
  exact walk_sound 103 _ _ _ _ 0x1a3540245233254f9234314152c9518a42d8a8f6235618249081f4424a343030522268cc9036ccbb614306a43a7881c6049830143078e 0 (by decide +kernel) 115
private theorem h92 : ¬Fits 115 0x68fffffffffffffffffffffffff00 0xff000000000000000000000000000 0x95a9000000000000000000000004a 0x820000000000000000000000000aa := by
  apply split (p:=8) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 115 0x6cfffffffffffffffffffffffff00 0xff000000000000000000000000000 0x95a9000000000000000000000004a 0x8200000000000000000000000008a := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 115 0x6cfffffffffffffffffffffffff00 0xff000000000000000000000000000 0x91200000000000000000000000048 0x8610000000000000000000000008e := by
  exact walk_sound 105 _ _ _ _ 0x199c408d30e308ca336c806172c685926a8120b2670e9036bca8c1edcd9e243ce20185989520445333c491a0164518e2e8079f3c4058a3e74a216a4880c646cd196658822383d0b126406096c848a234548373868e3528486b34a4cf9c2030ea01639b931a7d08f44d0a8d3ccd1a2162452b6a259212a95c121e74e9026c4ab7183c48b7080aa52cc490c1a88f8d4cc498f1284d97366cd36322c508 0 (by decide +kernel) 115
private theorem h95 : ¬Fits 115 0x6cfffffffffffffffffffffffff20 0xff000000000000000000000000000 0x91200000000000000000000000048 0x8200000000000000000000000008a := by
  apply split (p:=5) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 115 0x6efffffffffffffffffffffffff20 0xff000000000000000000000000000 0x91200000000000000000000000000 0x8200000000000000000000000008a := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h97 : ¬Fits 115 0x6efffffffffffffffffffffffff60 0xff000000000000000000000000000 0x91200000000000000000000000000 0x80000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 115 0x6ffffffffffffffffffffffffff60 0xff000000000000000000000000000 0x91200000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xffffe000000000000000000000000 0x90000000000000000000000000090 0x81000000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0xe51924c4cb23222550f328869f5c5c80c4654d1e3e504963c5c625326999f4ee490f10bdc9e1a7919422a8e183ac4915146d48a5a9061d6c506a340dd009404d3971230d2548a90901c68a1a2e7959a2634e19149071e4ae47924494c9d4a84b0b 0 (by decide +kernel) 115
private theorem h100 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xfffc0000000000000000000000000 0x94800000000000000000000000094 0x81000000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x264438eb21e293a26e88e2126651911898b18487050f368061a6a447091638cb64668d20265d5192428fa01465a111861614722c8091a799a1248508b40745891c8120b52649093c6c4b36e4450c48d52153870a213a7878a16b4c174064a0c44cca8e1270e193274b337268688 0 (by decide +kernel) 115
private theorem h101 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xfffc0000000000000000000000000 0x90000000000000000000000000090 0x85080000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x5064e1f38cd09214bd01e40487b14058f1c242c6af4060f1f2628ca41e65495243462e3454d992834e2116795151c40e1f2664f90445c88848d890a3c44ea94258609 0 (by decide +kernel) 115
private theorem h102 : ¬Fits 115 0x6efffffffffffffffffffffffff20 0xfffc0000000000000000000000000 0x90000000000000000000000000090 0x81000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 115 0x6cfffffffffffffffffffffffff00 0xfff80000000000000000000000000 0x92400000000000000000000000092 0x81000000000000000000000000048 := by
  exact walk_sound 105 _ _ _ _ 0xd110e447c70d4259798202909d107dc0814cda396c7548d2898c174870510387869e6a4470816e1097325cd1c724c68a3680b1f209cb0d1484e8e5ce490b10319a12478d8b407458a1c890a210899381c2cf961cc9c901435ab7209cab72275137203452c3474f965a4c68a3c4500a3aa4a8e1620d1f3864d1a2e992214460609 0 (by decide +kernel) 115
private theorem h104 : ¬Fits 115 0x68ffffffffffffffffffffffffe00 0xffff0000000000000000000000000 0x96d20000000000000000000000096 0x81000000000000000000000000068 := by
  exact walk_sound 103 _ _ _ _ 0x384840d8c4c48ea03e3450e3a78b924e69417202879330d8f173890619625468a4451119247ce28462c709 0 (by decide +kernel) 115
private theorem h105 : ¬Fits 115 0x68ffffffffffffffffffffffffe00 0xff000000000000000000000000000 0x96d6d200000000000000000000096 0x81000000000000000000000000068 := by
  exact walk_sound 103 _ _ _ _ 0x6a68a9d36447a944799912430f9a2481b8f1469a166e2c70d4c7d08f48d08923accfb2327899a4a4db2428ac99420a0c15143592a26546ac24548a3183901930391391e30809 0 (by decide +kernel) 115
private theorem h106 : ¬Fits 115 0x68ffffffffffffffffffffffffe00 0xff000000000000000000000000000 0x96d20000000000000000000000096 0x81810000000000000000000000068 := by
  exact walk_sound 103 _ _ _ _ 0x64cdca1245d28e606cb0d7278aa33e346353858e312a345b8384501f1a38e202481a121a2cc9c24816951a29ba02a6d08e20751104ad470c1a7cf8b4a41119163118f3831b8e1a2899b5c4853538808185a5851c5a59a8a1838589 0 (by decide +kernel) 115
private theorem h107 : ¬Fits 115 0x68fffffffffffffffffffffffff00 0xff000000000000000000000000000 0x96d20000000000000000000000096 0x81000000000000000000000000068 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h104
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h106
private theorem h108 : ¬Fits 115 0x6cfffffffffffffffffffffffff00 0xff000000000000000000000000000 0x96d20000000000000000000000096 0x81000000000000000000000000048 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h107
private theorem h109 : ¬Fits 115 0x68ffffffffffffffffffffffffd00 0xff7f8000000000000000000000000 0x924000000000000000000000000b6 0x8508000000000000000000000004a := by
  exact walk_sound 103 _ _ _ _ 0x70d591d2035b1f2480e901629c9a2068d90147da921a3d292348c71448452991e28db7464513128491236a8080c 0 (by decide +kernel) 115
private theorem h110 : ¬Fits 115 0x68ffffffffffffffffffffffffd00 0xff000000000000000000000000000 0x924920000000000000000000000b6 0x8508000000000000000000000004a := by
  exact walk_sound 103 _ _ _ _ 0xd8e251445799285d5982235b35464101e1c34f231c799961e284343e40eb51c4cc1f24659931c3529e685479f664dab8103050b 0 (by decide +kernel) 115
private theorem h111 : ¬Fits 115 0x68ffffffffffffffffffffffffd00 0xff000000000000000000000000000 0x924000000000000000000000000b6 0x854a840000000000000000000004a := by
  exact walk_sound 103 _ _ _ _ 0xdc81c3c39b24187c6956668b213a347223a40c3326345b23a59a9d2e2da1d2e84d1216287b43c40ba1203c59c4631134243c6a7325d0981a50d1c246d9941e30508 0 (by decide +kernel) 115
private theorem h112 : ¬Fits 115 0x68fffffffffffffffffffffffff00 0xff000000000000000000000000000 0x924000000000000000000000000b6 0x8508000000000000000000000004a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h109
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 115 0x6cfffffffffffffffffffffffff00 0xff000000000000000000000000000 0x92400000000000000000000000092 0x8508000000000000000000000004a := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h114 : ¬Fits 115 0x6cfffffffffffffffffffffffff20 0xff000000000000000000000000000 0x92400000000000000000000000092 0x81000000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 115 0x6efffffffffffffffffffffffff20 0xff000000000000000000000000000 0x92400000000000000000000000092 0x81000000000000000000000000008 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 115 0x6efffffffffffffffffffffffff20 0xff000000000000000000000000000 0x90000000000000000000000000090 0x83040000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x1866b1a1f3c90eb630747213e388a44250ea11c5c834708088f6660a1c445088b16691144a88fb71e2c88e7294a1e4a2c89b446112c284470d72d599b281449836546b5444109d2438633365d01f185120c704c80b6678a20405489d3c312332c3c7204844d972a39237703cd332ad048d182c4395e5490f3a90629345519110a0d9a44ac89720a471e4acc7143c5c92546518921e14fa26c505a0427c7a9384468a 0 (by decide +kernel) 115
private theorem h117 : ¬Fits 115 0x6efffffffffffffffffffffffff60 0xff000000000000000000000000000 0x90000000000000000000000000090 0x81000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h115
  · intro e0 e1 bit; exact h116
private theorem h118 : ¬Fits 115 0x6ffffffffffffffffffffffffff60 0xff000000000000000000000000000 0x90000000000000000000000000000 0x81000000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h117
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h119 : ¬Fits 115 0x6ffffffffffffffffffffffffffe0 0xff000000000000000000000000000 0x90000000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf7ffbc00000000000000000000000 0x99000000000000000000000000000 0x80000000000000000000000000088 := by
  exact walk_sound 106 _ _ _ _ 0xd0d122a8c81b3e3ceb9243472b3860f221a29036244441c402cea11c28a216a4089c465ce1e2ad8d0812c11934470794367c79b643c9903c946a024512af2854fb63878ea55484c0c 0 (by decide +kernel) 115
private theorem h121 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf7ef0000000000000000000000000 0x9b640000000000000000000000000 0x80000000000000000000000000088 := by
  exact walk_sound 106 _ _ _ _ 0x1ad961930395152e59b14243d19132951945a98fad2c4c68a3ad921846d0b11308499a4e5c89d62711ae4028689 0 (by decide +kernel) 115
private theorem h122 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf7ef0000000000000000000000000 0x99000000000000000000000000000 0x8200000000000000000000000008a := by
  exact walk_sound 106 _ _ _ _ 0x3516707353e5c7a21a6d310467d08d1631417327d38c1684d0c3ad0a0d202939b2c7510d208918a32d0b0d188510a36d0a0e4a787381e305884ec4f0a3a3909e46387a01c6d2104a9c41d6c3850b189491c1eb8c903278b1b70505884a8500e1e84e34184050d4654c2322712103ee480b14790103ee468e2e89b37222c4272c6101d144501f147d4162034cb44064d986878789 0 (by decide +kernel) 115
private theorem h123 : ¬Fits 115 0x6efffffffffffffffffffffffff40 0xf7ef0000000000000000000000000 0x99000000000000000000000000000 0x80000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 115 0x6efffffffffffffffffffffffff40 0xf1e00000000000000000000000000 0x9dc80000000000000000000000000 0x80000000000000000000000000088 := by
  exact walk_sound 107 _ _ _ _ 0x30186d19e0c28f21144581b14185a12cc0c8a36c4533183472264548386060d175c68ca26a5090f5e8c8a03e4481a3474cb0225490846d512626bce173c7478d163cda3269103126504223e7c9253ad0a0f427459734cc7913874da95a958b92820609 0 (by decide +kernel) 115
private theorem h125 : ¬Fits 115 0x6effffffffffffffffffffffffb40 0xf1fc7800000000000000000000000 0x99000000000000000000000000000 0x8400000000000000000000000008c := by
  exact walk_sound 106 _ _ _ _ 0x334a5150f3870d901238d222090b39202c4233cd0a8f123109034987a224acb0e187108c24d0c0f3c606361e245867094a21445470c34dd2154851217262c32d28549983230f905058986347cba3525078b107cca00c9d08812613342a312214624c2f2a39325688498d 0 (by decide +kernel) 115
private theorem h126 : ¬Fits 115 0x6effffffffffffffffffffffffb40 0xf1e00000000000000000000000000 0x99264000000000000000000000000 0x8400000000000000000000000008c := by
  exact walk_sound 106 _ _ _ _ 0x181c227110f20dd09046719921834439404d119644440c447441e624888d16c4b18389080b6e80a9c68406883a84a996a4088c3ee09b86c711902aa0a9844846124264aa468e4888163941f268d0211034d1a284d2064ad4a0b1cc4d1940c4a10446c796524988d2220609 0 (by decide +kernel) 115
private theorem h127 : ¬Fits 115 0x6effffffffffffffffffffffffb40 0xf1e00000000000000000000000000 0x99000000000000000000000000000 0x8421000000000000000000000008c := by
  exact walk_sound 106 _ _ _ _ 0x1a2642819a02a78f8e12d0e93408848c1ed5091389090d4838d212279c141825ba34840b0e3a71911183c5b36254a0e62609231c318902e8879f1c7088c1ad500f467088c3a7c626625098e12d4ca11c4969f2e81b931c2dc9b3065c94127ce1138d890e1a304343a3d0222840c20287ce10182d71e2884f0b187110c34d0a101c25a1730491913e8061e684c48d467c49a6e5069c6841c0f182c406 0 (by decide +kernel) 115
private theorem h128 : ¬Fits 115 0x6efffffffffffffffffffffffff40 0xf1e00000000000000000000000000 0x99000000000000000000000000000 0x8400000000000000000000000008c := by
  apply split (p:=10) (by decide)
  · intro bit; exact h125
  · intro e0 bit; exact h126
  · intro e0 e1 bit; exact h127
private theorem h129 : ¬Fits 115 0x6efffffffffffffffffffffffff60 0xf1e00000000000000000000000000 0x99000000000000000000000000000 0x80000000000000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h123
  · intro e0 bit; exact h124
  · intro e0 e1 bit; exact h128
private theorem h130 : ¬Fits 115 0x6ffffffffffffffffffffffffff60 0xf1e00000000000000000000000000 0x99000000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h129
private theorem h131 : ¬Fits 115 0x6fffffffffffffffffffffffff760 0xf01e0000000000000000000000000 0x99320000000000000000000000000 0x80000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x36183588c1ab59202031b1c22d4e150c344882cd062c445ccb2326c6ad46551ad32605135e5998d3c8081d624451d6a60eaf24dc48a101551b387c79d4ad09904819b056ed04861461414446c89f5c41231343460e 0 (by decide +kernel) 115
private theorem h132 : ¬Fits 115 0x6fffffffffffffffffffffffff760 0xf0000000000000000000000000000 0x99332640000000000000000000000 0x80000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x70387944a452a6704c9224e5d60e6250a2c5edd9b01e70c982cd0f1f2824c176ee520e1a5d7205e64b15 0 (by decide +kernel) 115
private theorem h133 : ¬Fits 115 0x6fffffffffffffffffffffffff760 0xf0000000000000000000000000000 0x99320000000000000000000000000 0x80100000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x9592d3e486a32268f1d1e4071b20c8e914444e902420eb446413362848fa7289db9324204966678a93469cd0e203d31d4e491b7224c4293a8c8206e409266ad0f963c2048a 0 (by decide +kernel) 115
private theorem h134 : ¬Fits 115 0x6ffffffffffffffffffffffffff60 0xf0000000000000000000000000000 0x99320000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h131
  · intro e0 bit; exact h132
  · intro e0 e1 bit; exact h133
private theorem h135 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf00000000000000000000000000f0 0x9fff2000000000000000000000000 0x81000000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x1e6a84827306d28a1ca0c1a38dca8e4a613171c246ae4060ba338e4709186908e42dc8901e2159a3075b9a2699b973a85ba122908a232389164eb4e233cd901018dd014408501010352122a909a13c7c908442931c10816121e3470b 0 (by decide +kernel) 115
private theorem h136 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf00000000000000000000000000f0 0x9dc80000000000000000000000000 0x83040000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x6ed151a282941c2c8488b3ad51933064b9c5e5058d6cbc9941c750131ed928f44e09101431b9f289100c249c999424542430a4a0e182c42a344d09b1c50ea42081b8e1e29c172c8872072e088a44e091c4a55b8a1a305b548510955c5880a36889195e506a53eb8b0f109db105ab9c8d2ec8b0a3ccc90b6868c203e2879f6c591b9242881f3e3d13128390985e5c79e38c108d1420609 0 (by decide +kernel) 115
private theorem h137 : ¬Fits 115 0x6efffffffffffffffffffffffff40 0xf00000000000000000000000000f0 0x9dc80000000000000000000000000 0x81000000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h135
  · intro e0 e1 bit; exact h136
private theorem h138 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf00000000000000000000000000f0 0x9b640000000000000000000000000 0x85080000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x70b8e151a9db24444041e6c7092038387a0723c52c304cda52034cb82875316203cf302a2ceb64250c153884c10122ce241a8ce0e1285a13162118f40390b5283529e4c5871f5248ca2162451e4a414b91e2d1352478d30422868c 0 (by decide +kernel) 115
private theorem h139 : ¬Fits 115 0x6efffffffffffffffffffffffff00 0xf00000000000000000000000000f0 0x99000000000000000000000000000 0x871c2000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x3972d94911cdd29028dd1964adcb1470809242c5119514bce1344e4714123dc1e207d10c2278f13424909826206b6404d18c403842848e1c922025ab938446b42454b1c244c723305c9a41e88e262e448094670b124840c1922897931c3cda11e75a141c90f0c38d870f142440b 0 (by decide +kernel) 115
private theorem h140 : ¬Fits 115 0x6efffffffffffffffffffffffff40 0xf00000000000000000000000000f0 0x99000000000000000000000000000 0x85080000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h138
  · intro e0 e1 bit; exact h139
private theorem h141 : ¬Fits 115 0x6efffffffffffffffffffffffff60 0xf00000000000000000000000000f0 0x99000000000000000000000000000 0x81000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h137
  · intro e0 e1 bit; exact h140
private theorem h142 : ¬Fits 115 0x6ffffffffffffffffffffffffff60 0xf0000000000000000000000000000 0x99000000000000000000000000000 0x81000000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h141
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h143 : ¬Fits 115 0x6ffffffffffffffffffffffffffe0 0xf0000000000000000000000000000 0x99000000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h130
  · intro e0 bit; exact h134
  · intro e0 e1 bit; exact h142
private theorem h144 : ¬Fits 115 0x6fffffffffffffffffffffffffec0 0xf7f78000000000000000000000000 0x90000000000000000000000000000 0x88000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0xe519f1e7cf8d428848720b0d9438b8b133e7499556589071898a97483d1b42a48da118695991e88920508470716e0d8f5c5ca230e4179c2e7cd911c2da27308ca2730385a2428859d724c78918a8f16447c59142845a16a4878c387c91f6a4c61650811353e344862864b996e48b2a3460ba57244a254271a9f6e80a8a 0 (by decide +kernel) 115
private theorem h145 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf7ef0000000000000000000000000 0x90900000000000000000000000000 0x88000000000000000000000000118 := by
  exact walk_sound 106 _ _ _ _ 0x343e30e8e38a090f12d9094423509a24313a32edc90c44d088d122da9e2a94e121a9511868546a066486094474c1e725db191629aa72064731304c9192e2c7b848511924e5c88c12e0f9442495941e30e1c2a78fb91c4468a4860a8c4c4520e3c698942224aa11a947286c4878a66808254635219565870a3e61a11289502b4254586 0 (by decide +kernel) 115
private theorem h146 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf7800000000000000000000000000 0x91b12000000000000000000000000 0x88000000000000000000000000118 := by
  exact walk_sound 106 _ _ _ _ 0x1a1f2280f8d208108d446490c1cd0c1738e0911448861d645880b525c3353c550992438f21247d9131e2cf9c168d98f2089a112a90c3416306ae4a497971a184ae3a4cf1f1c40f192689b921c18c9f2080c0e0c6da1420dc30f16a12a1625473572a48984a40a394255c252c2d59d345dc96188d2124e608061235aa0246cf171ce12174a8dc141824f364a4d29d2834c24226978f243830a 0 (by decide +kernel) 115
private theorem h147 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf7800000000000000000000000000 0x90900000000000000000000000000 0x8910000000000000000000000011a := by
  exact walk_sound 106 _ _ _ _ 0x334670d8f34cd0153a8878d16c8d933e80692407881c6c5890c12c921426908a7465da952239b9d2275a141c8049c1c55917682468c16287b96474a0d3a78a10167509038dc90d3e68919644c80918ccc1448747911895c121c8d10d46c8a0c4cc931e1624506 0 (by decide +kernel) 115
private theorem h148 : ¬Fits 115 0x6f7fffffffffffffffffffffffec0 0xf7800000000000000000000000000 0x90900000000000000000000000000 0x88000000000000000000000000118 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h145
  · intro e0 bit; exact h146
  · intro e0 e1 bit; exact h147
private theorem h149 : ¬Fits 115 0x6fffffffffffffffffffffffffec0 0xf7800000000000000000000000000 0x90900000000000000000000000000 0x88000000000000000000000000008 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h148
private theorem h150 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf7ef0000000000000000000000000 0x90000000000000000000000000120 0x88880000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x687c61c1a710911e7509240cca101cad01546454113861814202da9b2080e0f168db921c2832c32610a21c28d291c754952234db730807a11485992168c335725c609 0 (by decide +kernel) 115
private theorem h151 : ¬Fits 115 0x6e7fffffffffffffffffffffffe00 0xf7de0000000000000000000000000 0x91200000000000000000000000122 0x88880000000000000000000000088 := by
  exact walk_sound 104 _ _ _ _ 0x64c49171ac4e9516c8c963acca101cc91133c8090e447c823624870b14c50a616758951c8d0a116a1a9420791314028609 0 (by decide +kernel) 115
private theorem h152 : ¬Fits 115 0x6e7fffffffffffffffffffffffe00 0xf7800000000000000000000000000 0x93648000000000000000000000126 0x88880000000000000000000000088 := by
  exact walk_sound 104 _ _ _ _ 0x64787b5345c5b5424d0382628721245d2914034e901688f8b3ac898e1431b9d2278f101c7509036c8a0f1678e123ec8b1144d49b266e460b14c8e9944e490b407900b7240689 0 (by decide +kernel) 115
private theorem h153 : ¬Fits 115 0x6e7fffffffffffffffffffffffe00 0xf7800000000000000000000000000 0x91200000000000000000000000122 0x8aaa200000000000000000000008a := by
  exact walk_sound 104 _ _ _ _ 0x6479022668092044306b6402d01d16348b23e4d020203d124186969420385323c48f201841ca328799901e3999b268509018991b5223c589 0 (by decide +kernel) 115
private theorem h154 : ¬Fits 115 0x6e7fffffffffffffffffffffffe40 0xf7800000000000000000000000000 0x91200000000000000000000000122 0x88880000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h151
  · intro e0 bit; exact h152
  · intro e0 e1 bit; exact h153
private theorem h155 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf7800000000000000000000000000 0x91200000000000000000000000122 0x88880000000000000000000000008 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h154
private theorem h156 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf7800000000000000000000000000 0x90000000000000000000000000120 0x89991000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x159934851a0645cf936494b9c3658f351c1858f4a54c251c74d951a41ab4364c71c4438e21262c6b34048ca024391212275a96242c5353a4cf9d2039024207db101a2d19f442cf992438c9e207991124245065a90a172e648173c5113524385143c491a022351b4264048c 0 (by decide +kernel) 115
private theorem h157 : ¬Fits 115 0x6f7fffffffffffffffffffffffec0 0xf7800000000000000000000000000 0x90000000000000000000000000120 0x88880000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h150
  · intro e0 bit; exact h155
  · intro e0 e1 bit; exact h156
private theorem h158 : ¬Fits 115 0x6fffffffffffffffffffffffffec0 0xf7800000000000000000000000000 0x90000000000000000000000000000 0x88880000000000000000000000008 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h157
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h159 : ¬Fits 115 0x6ffffffffffffffffffffffffffc0 0xf7800000000000000000000000000 0x90000000000000000000000000000 0x88000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h144
  · intro e0 bit; exact h149
  · intro e0 e1 bit; exact h158
private theorem h160 : ¬Fits 115 0x6f7fffffffffffffffffffffffe80 0xf3f3c000000000000000000000000 0x94800000000000000000000000000 0x88000000000000000000000000118 := by
  exact walk_sound 106 _ _ _ _ 0x1b1f3e508b4405901d20246374449024408868c3294a1d68486090ed0a163a70911468c39e68506893c3909924a5a136c1c78c14e0fa014411211a78e0d14458a22e6d8162258a9f44d48893adc7136c3c50718acc144631aa34ad480e1478f9044e490e12b4e973a688094ce490d30d9022727c88b 0 (by decide +kernel) 115
private theorem h161 : ¬Fits 115 0x6f7fffffffffffffffffffffffe80 0xf0f00000000000000000000000000 0x96d20000000000000000000000000 0x88000000000000000000000000118 := by
  exact walk_sound 106 _ _ _ _ 0x12ab3c89424286489a1a249b6423d0b6383853936450162a48e9b2e95c9214303ab3858ab23a3cda0206d5152238da42e99c911898b2a2a3512b26d1b891c2838b 0 (by decide +kernel) 115
private theorem h162 : ¬Fits 115 0x6f7fffffffffffffffffffffffe80 0xf0f00000000000000000000000000 0x94800000000000000000000000000 0x8a20000000000000000000000011c := by
  exact walk_sound 106 _ _ _ _ 0x66450a434c10945e40d32403c4b52c6111a26446b5484cf232038e1c2871993183c5293858a262058c9846cc90c1e6d08e3ad890c467c6391c3450b6c7510d24c4f964655692123462f3a5ceb824310a018799911e345a21270e1648e490c6c887263e246a136d880d38d88091688e8e48d89352c3c507 0 (by decide +kernel) 115
private theorem h163 : ¬Fits 115 0x6f7fffffffffffffffffffffffec0 0xf0f00000000000000000000000000 0x94800000000000000000000000000 0x88000000000000000000000000118 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h160
  · intro e0 bit; exact h161
  · intro e0 e1 bit; exact h162
private theorem h164 : ¬Fits 115 0x6fffffffffffffffffffffffffec0 0xf0f00000000000000000000000000 0x94800000000000000000000000000 0x88000000000000000000000000008 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h163
private theorem h165 : ¬Fits 115 0x6fffffffffffffffffffffffffec0 0xf0000000000000000000000000000 0x94948000000000000000000000000 0x88000000000000000000000000008 := by
  exact walk_sound 108 _ _ _ _ 0x1c1f207d28b1ec8c9a4a71997162871b524d1982a4113772592216a4050b1854a962c58c9738d4ca45ab8b1a58b8b2a246889430d5a9e2640d2128750110e2d00e348c99e3c80a863a8899f565490714e0e933e748923688a22724c7066468916585499d703dc90181c48d 0 (by decide +kernel) 115
private theorem h166 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf00000000000000000000000001e0 0x95a90000000000000000000000000 0x88880000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x707479a444c6af3864d2e2c487383e50da31875b941241c1b3085b921c650903a9cb0e12283232464da934593221a79b91203db992e6d794205521a4a5480944dc91b6e59b8c122830b 0 (by decide +kernel) 115
private theorem h167 : ¬Fits 115 0x6f7fffffffffffffffffffffffe40 0xf00000000000000000000000001e0 0x94800000000000000000000000000 0x89991000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x6e8d91e44acd1230a8d13629c825428c48f28e092222612103a6cb8b18acd942a50d0b40dcb1012d98a4202d99c245cc152235397244d09048d4a111829bac2e5472d3a50d182a2469a404cd9d1a656141240625305d2113e4d296243971b2e617161c899921a24506 0 (by decide +kernel) 115
private theorem h168 : ¬Fits 115 0x6f7fffffffffffffffffffffffec0 0xf00000000000000000000000001e0 0x94800000000000000000000000000 0x88880000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h166
  · intro e0 e1 bit; exact h167
private theorem h169 : ¬Fits 115 0x6fffffffffffffffffffffffffec0 0xf0000000000000000000000000000 0x94800000000000000000000000000 0x88880000000000000000000000008 := by
  apply split (p:=107) (by decide)
  · intro bit; exact h168
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h170 : ¬Fits 115 0x6ffffffffffffffffffffffffffc0 0xf0000000000000000000000000000 0x94800000000000000000000000000 0x88000000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h164
  · intro e0 bit; exact h165
  · intro e0 e1 bit; exact h169
private theorem h171 : ¬Fits 115 0x6fbfffffffffffffffffffffffd80 0xf3f9e000000000000000000000000 0x90000000000000000000000000240 0x8c400000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x1b1c227511024a4b9a2258e0a40dca8e1ad12144a68a8e4a7088e4665b8c20344384288612687899c664c80d4c5caa41a8d12140385a034410b4203c608667cb2238347262e6478846cc90e16b4a15427c58e3a6489d664858d3c747273c3da981828e353e517992a74d111a20f231a89594202dc1f2878e14187910d42d080c147518c20cca923e4529814d5c8c1a20d1d3275a9a6e70707 0 (by decide +kernel) 115
private theorem h172 : ¬Fits 115 0x6fbfffffffffffffffffffffffd80 0xf3c00000000000000000000000000 0x90000000000000000000000000240 0x8c462000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x181ed579a248489c3c5ccb7387c38f3e3cd251c8d20e0e31a1e2888f1318e51134a6488e0e2129d2c7138c22d0c9a403101a222050d6ed50141ac48194a350a11a206363c50d9e263cf9f1e8da1318205323251321144c91d3a4511d624c78a18c8798424528c426c80d447c620684478a101d0364044c9c2a4102240410b9243878b 0 (by decide +kernel) 115
private theorem h173 : ¬Fits 115 0x6fbffffffffffffffffffffffff80 0xf3c00000000000000000000000000 0x90000000000000000000000000240 0x8c400000000000000000000000008 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h171
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h172
private theorem h174 : ¬Fits 115 0x6ffffffffffffffffffffffffff80 0xf3c00000000000000000000000000 0x90000000000000000000000000000 0x8c400000000000000000000000008 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h173
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h175 : ¬Fits 115 0x6fbffffffffffffffffffffffff00 0xf00000000000000000000000003c0 0x93648000000000000000000000000 0x8c400000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x1c2b26507ae2e4cb16303073340550b8243c5211e650133458e2238385094a9108a38e0790182d1b64c5122126a4a911860e973c7088c40e088f1678c8f4acc99246dc99942e1ba51e74e911854488 0 (by decide +kernel) 115
private theorem h176 : ¬Fits 115 0x6fbffffffffffffffffffffffff00 0xf00000000000000000000000003c0 0x92400000000000000000000000000 0x8d588000000000000000000000008 := by
  exact walk_sound 106 _ _ _ _ 0x1ba1246912b2e55137284973742351231665a9214389926a78f8d22e0f903074a8d16acb143864a912c5ce194e5c70b1425b9d20751101ec0d143468b0c305ca194e5c7091a8c9173e50a162e613171e311212a3479f6e35a8f1c24508 0 (by decide +kernel) 115
private theorem h177 : ¬Fits 115 0x6fbffffffffffffffffffffffff80 0xf00000000000000000000000003c0 0x92400000000000000000000000000 0x8c400000000000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h175
  · intro e0 e1 bit; exact h176
private theorem h178 : ¬Fits 115 0x6ffffffffffffffffffffffffff80 0xf0000000000000000000000000000 0x92400000000000000000000000000 0x8c400000000000000000000000008 := by
  apply split (p:=106) (by decide)
  · intro bit; exact h177
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h179 : ¬Fits 115 0x6fffffffffffffffffffffffffe80 0xf0f00000000000000000000000000 0x90000000000000000000000000000 0x8e710000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x15953c7902a4850c2126384a36a8881e3a4870b6084a9e444469e3c34db6263878a6c7489f3834933325cf3628385b9405d195465c70d466c9194a59c8a1e2c607 0 (by decide +kernel) 115
private theorem h180 : ¬Fits 115 0x6fffffffffffffffffffffffffe80 0xf0000000000000000000000000000 0x90900000000000000000000000000 0x8e710000000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0xdd29b3244e374849c1a2a9510d182dc2428910102280f114254bb6223058a6c8891d3640b2f28347a4226909042799141e2921232886a46c507211c6ca9d5e41c0e1a30389 0 (by decide +kernel) 115
private theorem h181 : ¬Fits 115 0x6fffffffffffffffffffffffffe80 0xf0000000000000000000000000000 0x90000000000000000000000000000 0x8eff7100000000000000000000008 := by
  exact walk_sound 107 _ _ _ _ 0x3670db970b4a165e6ce1a5c4cb14546ca986a88a1814c8e171ac8e104a3529f3a4050e4260ca21a8901a201c5244249a951e2dca33a38f1c243d414329511348810a0261c5394a4909b263db9b3285b94201c48c 0 (by decide +kernel) 115
private theorem h182 : ¬Fits 115 0x6ffffffffffffffffffffffffff80 0xf0000000000000000000000000000 0x90000000000000000000000000000 0x8e710000000000000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h179
  · intro e0 bit; exact h180
  · intro e0 e1 bit; exact h181
private theorem h183 : ¬Fits 115 0x6ffffffffffffffffffffffffffc0 0xf0000000000000000000000000000 0x90000000000000000000000000000 0x8c400000000000000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h174
  · intro e0 bit; exact h178
  · intro e0 e1 bit; exact h182
private theorem h184 : ¬Fits 115 0x6ffffffffffffffffffffffffffe0 0xf0000000000000000000000000000 0x90000000000000000000000000000 0x88000000000000000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h159
  · intro e0 bit; exact h170
  · intro e0 e1 bit; exact h183
private theorem h185 : ¬Fits 115 0x6fffffffffffffffffffffffffff0 0xf0000000000000000000000000000 0x90000000000000000000000000000 0x80000000000000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h119
  · intro e0 bit; exact h143
  · intro e0 e1 bit; exact h184
private theorem h186 : ¬Fits 115 0x7fffffffffffffffffffffffffff0 0xf0000000000000000000000000000 0x90000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=112) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h185
private theorem h187 : ¬Fits 115 0x7fffffffffffffffffffffffffff8 0xf0000000000000000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h186
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h188 : ¬Fits 115 0x7fffffffffffffffffffffffffbc0 0xdffffb00000000000000000000000 0xa0000000000000000000000000000 0x80000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x118d6e84f0c5e8499e4038f9b44d12104890722566c3ab1c55a204a718982ad462b3c2491c3494c1f1aa4f935ec51244634aad2e697975cb0c0b4a45a9c4668f8d3ed06ad469508b2c68e1a36dcab43ac13a052ad3255abd72366c5a2122d0f94 0 (by decide +kernel) 115
private theorem h189 : ¬Fits 115 0x7fd7fffffffffffffffffffffebc0 0xdfedfec0000000000000000000000 0xa0280000000000000000000000000 0x80000000000000000000000001400 := by
  exact walk_sound 106 _ _ _ _ 0x19a12e849aa2e4049b364cc322e3929d4a5878910a921f6a484226e484a73ad500d16d5b9e2c8118d36b4a0e168111b722c6935259a0b2424ea51264d101064fb72034f211680bb32a2c6a43e9dba224198a3289da1524752113469a11262589a1cd118640d88123c907a04ec1c9112a8fa9527ca9466a8fa35684987 0 (by decide +kernel) 115
private theorem h190 : ¬Fits 115 0x7fd7fffffffffffffffffffffebc0 0xdfec0000000000000000000000000 0xa02a0280000000000000000000000 0x80000000000000000000000001400 := by
  exact walk_sound 106 _ _ _ _ 0x5a8c89c0e759921a810331e34f200c3dcb56c1c68910848b01a1c9133e18eb81a2441d2858fb716cdaa15080d961ecd8a94c708292cad99f4c690a45e58c0e 0 (by decide +kernel) 115
private theorem h191 : ¬Fits 115 0x7fd7ffffffffffffffffffffffbc0 0xdfec0000000000000000000000000 0xa0280000000000000000000000000 0x80000000000000000000000001400 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h189
  · intro e0 bit; exact h190
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h192 : ¬Fits 115 0x7ff7ffffffffffffffffffffffbc0 0xdfec0000000000000000000000000 0xa0280000000000000000000000000 0x80000000000000000000000001000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h191
private theorem h193 : ¬Fits 115 0x7fffffffffffffffffffffffffbc0 0xdfec0000000000000000000000000 0xa0280000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=103) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h192
private theorem h194 : ¬Fits 115 0x7fdfffffffffffffffffffffffac0 0xdfffec00000000000000000000000 0xa0000000000000000000000000500 0x80200000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x264654d191e4d5153288f11241ce1c2281a952625c2724c4999309c707407c328643880f405100e36c488f3aa06247048a1a4638f28646c38d465d02338492a64e78a1b2280e94204909c4c30a9a44b4310646060e3e3d4193a84b0b 0 (by decide +kernel) 115
private theorem h195 : ¬Fits 115 0x7fdfffffffffffffffffffffffac0 0xdfec0000000000000000000000000 0xa0000000000000000000000000500 0x80a02000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x2736d532432b11303e1cf8d3a798b73e58e1f58c4e1024cd8192425a9a281cb9e286d6971e34f896ecd19a3074d242c2d1a22a48f182c386132ab4e9e18c519940a50161c6ce224e517961c48f993c84e1838a0bb91aa92b70e48806 0 (by decide +kernel) 115
private theorem h196 : ¬Fits 115 0x7fdfffffffffffffffffffffffbc0 0xdfec0000000000000000000000000 0xa0000000000000000000000000500 0x80200000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h194
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h195
private theorem h197 : ¬Fits 115 0x7fffffffffffffffffffffffffbc0 0xdfec0000000000000000000000000 0xa0000000000000000000000000000 0x80200000000000000000000000000 := by
  apply split (p:=105) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h196
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h198 : ¬Fits 115 0x7ffffffffffffffffffffffffffc0 0xdfec0000000000000000000000000 0xa0000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h188
  · intro e0 bit; exact h193
  · intro e0 e1 bit; exact h197
private theorem h199 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xddffbb00000000000000000000000 0xa5000000000000000000000000000 0x800000000000000000000000000a0 := by
  exact walk_sound 106 _ _ _ _ 0x18d4f94387c5223e446093c747935251c8c2239aa7187da932278fa46a4cb094668e95606c5863a3daa32cb92226c48a2b565981d6e60e143ee10905cd4d0d 0 (by decide +kernel) 115
private theorem h200 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xddbb0000000000000000000000000 0xa5a50000000000000000000000000 0x800000000000000000000000000a0 := by
  exact walk_sound 106 _ _ _ _ 0x95b2c2e4c7303440f1726387a21e6918d406db1422313912c8c9233c6469b2ee0a2e64511ad423478a 0 (by decide +kernel) 115
private theorem h201 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xddbb0000000000000000000000000 0xa5000000000000000000000000000 0x808000000000000000000000000a0 := by
  exact walk_sound 106 _ _ _ _ 0x34389050f688491d464050d6a8491d72505a43e2d2b6203450c446cb23245d1154a6080f347889f6a4869c3ed518e18250383c54f21188c7092a88cb12231030262c83370909323e591382c2c4b92a70f9e2c251b928286293a6d0134270a347068686 0 (by decide +kernel) 115
private theorem h202 : ¬Fits 115 0x7afffffffffffffffffffffffff40 0xddbb0000000000000000000000000 0xa5000000000000000000000000000 0x800000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h199
  · intro e0 bit; exact h200
  · intro e0 e1 bit; exact h201
private theorem h203 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xdddd8000000000000000000000000 0xa54a0000000000000000000000000 0x800000000000000000000000000a0 := by
  exact walk_sound 106 _ _ _ _ 0x9da1c343c816324929b1c306a8246111a24412195c5c90c16a51922a988224690d111cdd299505c81d5e8122f4438609 0 (by decide +kernel) 115
private theorem h204 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xdd800000000000000000000000000 0xa5ef4a00000000000000000000000 0x800000000000000000000000000a0 := by
  exact walk_sound 106 _ _ _ _ 0xccb95464d09e1c84c322e3050d3e7c71e68486211e90c0c2a94bb6183850b4640d2842313352c4d0a4645ce9338dce163c8c50d468528a34c0b0b183831d30745283e6c60e4258e8c3ec8b341634797587d4a440a8e173444b952075b9e206ce0c46905114e48c212280db62c34709 0 (by decide +kernel) 115
private theorem h205 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xdd800000000000000000000000000 0xa54a0000000000000000000000000 0x808000000000000000000000000a0 := by
  exact walk_sound 106 _ _ _ _ 0x64d0a941cd0f1116d5111407080c1accf14447860b449591324405333e590a61834e9d1885997223ce241e8598f20809a530308a230cc70d16284b65a54b0d3e34e221888d1114394192c8d20a228508e329cb8f1a2d89f2e8910a2ae4a0d1e9128b3ae490d4269c221838486 0 (by decide +kernel) 115
private theorem h206 : ¬Fits 115 0x7afffffffffffffffffffffffff40 0xdd800000000000000000000000000 0xa54a0000000000000000000000000 0x800000000000000000000000000a0 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h203
  · intro e0 bit; exact h204
  · intro e0 e1 bit; exact h205
private theorem h207 : ¬Fits 115 0x7afffffffffffffffffffffffffc0 0xdd800000000000000000000000000 0xa5000000000000000000000000000 0x800000000000000000000000000a0 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h202
  · intro e0 bit; exact h206
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h208 : ¬Fits 115 0x7efffffffffffffffffffffffffc0 0xdd800000000000000000000000000 0xa5000000000000000000000000000 0x80000000000000000000000000080 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h207
private theorem h209 : ¬Fits 115 0x7ffffffffffffffffffffffffffc0 0xdd800000000000000000000000000 0xa5000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h208
private theorem h210 : ¬Fits 115 0x7bffffffffffffffffffffffffec0 0xdddd8000000000000000000000000 0xa0000000000000000000000000028 0x84000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x726c79f3e34829325cd1e184c51d6888a204028d272e30907567ca1d3e3c51c445d09c22310a02694919588880e12bce903ec8e910ca4a164c904983a51122201838c6464aa040407342e40db3265430a4624d20208919552607874699c131878e9440e498a3a749164ec10950c34c9b2e48bae325172b2a7d130226139d486971c4c7cb0b 0 (by decide +kernel) 115
private theorem h211 : ¬Fits 115 0x7b7fffffffffffffffffffffffe40 0xddbb0000000000000000000000000 0xa0a00000000000000000000000028 0x84000000000000000000000000108 := by
  exact walk_sound 106 _ _ _ _ 0x1ca8305059d3a50f9f201871864749204044789507891f4658e216a5078c6ea499e3c2cf31263449e3234eb6242d03122247b67080b25369cb111e75c1b34809b86c6060a 0 (by decide +kernel) 115
private theorem h212 : ¬Fits 115 0x7b7fffffffffffffffffffffffe40 0xdd800000000000000000000000000 0xa1e14000000000000000000000028 0x84000000000000000000000000108 := by
  exact walk_sound 106 _ _ _ _ 0x356668a093a68b113e749944a8d910162472d2660e36225908b7244f3326d05891c3191e28719961e8508e44d08901a88b210c6d9102450e364a79ca22674fa5202472328dd0a0224cd2620758961a3863742496982a4cc19163459a3e55011466080e12b8d15386ca8e36c49b51e4460a 0 (by decide +kernel) 115
private theorem h213 : ¬Fits 115 0x7a7fffffffffffffffffffffffc40 0xddeec000000000000000000000000 0xa0a000000000000000000000000a8 0x8508000000000000000000000010a := by
  exact walk_sound 104 _ _ _ _ 0x6a50b9f4a485a332390342c2c79b4838db828d0c0c 0 (by decide +kernel) 115
private theorem h214 : ¬Fits 115 0x7a7fffffffffffffffffffffffc40 0xdd800000000000000000000000000 0xa0f050000000000000000000000a8 0x8508000000000000000000000010a := by
  exact walk_sound 104 _ _ _ _ 0x1ab2464069c36507994059033283c51e424120f383471f3e847236a3c506366c8b2388481916c09953e490b8242d0a24234e31263830c 0 (by decide +kernel) 115
private theorem h215 : ¬Fits 115 0x7a7fffffffffffffffffffffffc40 0xdd800000000000000000000000000 0xa0a000000000000000000000000a8 0x854a840000000000000000000010a := by
  exact walk_sound 104 _ _ _ _ 0x646d12368549a522d500e408070b28c8f931a7908f1684f0b3e6890d1cc4d92427c9106a7caa2684c70c14d4d9e1a41b9c2c75c8d203da1a2a80e8d167109230cca111e2961b1a7c58e6c80c234461b8f1a2c51b4034d331a4c606 0 (by decide +kernel) 115
private theorem h216 : ¬Fits 115 0x7a7fffffffffffffffffffffffe40 0xdd800000000000000000000000000 0xa0a000000000000000000000000a8 0x8508000000000000000000000010a := by
  apply split (p:=9) (by decide)
  · intro bit; exact h213
  · intro e0 bit; exact h214
  · intro e0 e1 bit; exact h215
private theorem h217 : ¬Fits 115 0x7b7fffffffffffffffffffffffe40 0xdd800000000000000000000000000 0xa0a00000000000000000000000028 0x8508000000000000000000000010a := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h216
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h218 : ¬Fits 115 0x7b7fffffffffffffffffffffffec0 0xdd800000000000000000000000000 0xa0a00000000000000000000000028 0x84000000000000000000000000108 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h211
  · intro e0 bit; exact h212
  · intro e0 e1 bit; exact h217
private theorem h219 : ¬Fits 115 0x7bffffffffffffffffffffffffec0 0xdd800000000000000000000000000 0xa0a00000000000000000000000028 0x84000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h218
private theorem h220 : ¬Fits 115 0x7bffffffffffffffffffffffffec0 0xdd800000000000000000000000000 0xa0000000000000000000000000028 0x84840000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x4ce1ca320d0d152ec1b1c4a49aa3208508e0e80f0c38cc9071234b1e2e8da971e45b3242446b33058b9c2c446323658a241c7d11140d0889202991c2688f0e1ed900e32c8a90148128f40dc913181d59d2680e8922c8d17447479014b4b153e7078d4275a13223059518dd79a2a35592328c61f407c9071c98f952e8468f4671496204449232d4c9e2289c922668f17449439856586383234586 0 (by decide +kernel) 115
private theorem h221 : ¬Fits 115 0x7bfffffffffffffffffffffffffc0 0xdd800000000000000000000000000 0xa0000000000000000000000000028 0x84000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h210
  · intro e0 bit; exact h219
  · intro e0 e1 bit; exact h220
private theorem h222 : ¬Fits 115 0x7ffffffffffffffffffffffffffc0 0xdd800000000000000000000000000 0xa0000000000000000000000000000 0x84000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h221
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h223 : ¬Fits 115 0x7ffffffffffffffffffffffffffe0 0xdd800000000000000000000000000 0xa0000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h198
  · intro e0 bit; exact h209
  · intro e0 e1 bit; exact h222
private theorem h224 : ¬Fits 115 0x75ffffffffffffffffffffffff720 0xdbfffed8000000000000000000000 0xaa000000000000000000000000000 0x80000000000000000000000000050 := by
  exact walk_sound 106 _ _ _ _ 0xa4c2f5638c163e58e1f2c7070c3e60e2d147061d38b460e206d4af36b8e253cbcc163a64e2b3cacfaa48ad012 0 (by decide +kernel) 115
private theorem h225 : ¬Fits 115 0x75ffffffffffffffffffffffff720 0xdbf6c000000000000000000000000 0xaa154000000000000000000000000 0x80000000000000000000000000050 := by
  exact walk_sound 106 _ _ _ _ 0x100818608365a80b8e3c70d9e2e353223c71ba0703c4256250e2e1e38691 0 (by decide +kernel) 115
private theorem h226 : ¬Fits 115 0x75ffffffffffffffffffffffff720 0xdbf6c000000000000000000000000 0xaa000000000000000000000000000 0x80100000000000000000000000050 := by
  exact walk_sound 106 _ _ _ _ 0x70d8f0c1e74f123ee490a20d1014427860d3c8069e6e5460a10a4b98428c50844697911a3109f1471b931061496702860e1299920268100840dc98c146d10c40d87122050c203458e0f2298a9c32d49104054a217038508389d436444c485 0 (by decide +kernel) 115
private theorem h227 : ¬Fits 115 0x75fffffffffffffffffffffffff20 0xdbf6c000000000000000000000000 0xaa000000000000000000000000000 0x80000000000000000000000000050 := by
  apply split (p:=11) (by decide)
  · intro bit; exact h224
  · intro e0 bit; exact h225
  · intro e0 e1 bit; exact h226
private theorem h228 : ¬Fits 115 0x75fffffffffffffffffffffffff20 0xdb600000000000000000000000000 0xab540000000000000000000000000 0x80000000000000000000000000050 := by
  exact walk_sound 107 _ _ _ _ 0x419a42670e103acca8d1e88e1644d880b3ecc88f18d51113c94a126a74c18705888c6a78a25364479d3e38eb92c3c605107908e36c8b123c7cd8d607190d1e30c303ec11a0404cd21406481c6878a274a8108d2284f9f2084cb62c3c58a46893b96e791161e512944a6879336c8ab32090c982ee0c0c3671c221620d252884db426411a36a61ab1288d8a11628689 0 (by decide +kernel) 115
private theorem h229 : ¬Fits 115 0x74fffffffffffffffffffffffff00 0xdffb0000000000000000000000000 0xaa0000000000000000000000000aa 0x81000000000000000000000000050 := by
  exact walk_sound 105 _ _ _ _ 0xe1a2734584a82c64d1d1c246973844e191a251ae724060f5870c1f38386a03a39138283051f4228fb92438d3824e078d122cb38607488f464cca3503c51b6c6cc173070fb81e2c48c4e44d244a3529b564c68b4c951b7223531e6e8450c1c48b9d289118a1e7130f4ce4a9318bcd97348449d3a2460a468449b6e6051f703c58d4a61c1d7080808 0 (by decide +kernel) 115
private theorem h230 : ¬Fits 115 0x74ffffffffffffffffffffffffe00 0xdbfb6000000000000000000000000 0xaa0000000000000000000000000aa 0x85080000000000000000000000052 := by
  exact walk_sound 104 _ _ _ _ 0x33448481d365119b1a247b74440f9e1c2523920345aa285d28b3ee490f4a65c9c726c60a 0 (by decide +kernel) 115
private theorem h231 : ¬Fits 115 0x74ffffffffffffffffffffffffe00 0xdb600000000000000000000000000 0xaaaa00000000000000000000000aa 0x85080000000000000000000000052 := by
  exact walk_sound 104 _ _ _ _ 0x3746351201a2cf22165d894223d09f1c919131e946b7206981848305896a84a0a 0 (by decide +kernel) 115
private theorem h232 : ¬Fits 115 0x74ffffffffffffffffffffffffe00 0xdb600000000000000000000000000 0xaa0000000000000000000000000aa 0x858d0800000000000000000000052 := by
  exact walk_sound 104 _ _ _ _ 0xd59386c7c89c3e34636304108f28c4d906a7890d6e74a14526490f6a64a1f44307b9345ca29324858a62787b02e5118b18c0816403d18c3a4058e68849203c4471f3c451b0263858a6a6899b30588ac305cf381c4453240552b924293382438589 0 (by decide +kernel) 115
private theorem h233 : ¬Fits 115 0x74fffffffffffffffffffffffff00 0xdb600000000000000000000000000 0xaa0000000000000000000000000aa 0x85080000000000000000000000052 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h230
  · intro e0 bit; exact h231
  · intro e0 e1 bit; exact h232
private theorem h234 : ¬Fits 115 0x74fffffffffffffffffffffffff20 0xdb600000000000000000000000000 0xaa0000000000000000000000000aa 0x81000000000000000000000000050 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h229
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h233
private theorem h235 : ¬Fits 115 0x75fffffffffffffffffffffffff20 0xdb600000000000000000000000000 0xaa000000000000000000000000000 0x81000000000000000000000000050 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h234
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h236 : ¬Fits 115 0x75fffffffffffffffffffffffffa0 0xdb600000000000000000000000000 0xaa000000000000000000000000000 0x80000000000000000000000000050 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h227
  · intro e0 bit; exact h228
  · intro e0 e1 bit; exact h235
private theorem h237 : ¬Fits 115 0x77fffffffffffffffffffffffffa0 0xdb600000000000000000000000000 0xaa000000000000000000000000000 0x80000000000000000000000000010 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h236
private theorem h238 : ¬Fits 115 0x77ffffffffffffffffffffffffea0 0xd8d80000000000000000000000000 0xaaa80000000000000000000000000 0x80000000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x334658c244654e9f3495c8f1a2c28750cca116e8cc2c365d2972c3c5ab2ebd69b4c48fa832809144e799b74ea8b1360a0c1414258a12080f0f1a7dc921690b32283cf34203851f42845a242e058d0a8cc312c34d1b628472444d9085141d6a02e98d131e8901542659151a2d1993cad5123ea95942c60f2916d499f508d2b52e2848c 0 (by decide +kernel) 115
private theorem h239 : ¬Fits 115 0x77ffffffffffffffffffffffffea0 0xd8000000000000000000000000000 0xaaaaa800000000000000000000000 0x80000000000000000000000000010 := by
  exact walk_sound 108 _ _ _ _ 0x1230444d39c425059b4650ea5142cbb3303449f3878c9d6e7079c3838ca058dc78d185c9b82c74db7342929c163d88946ccdb73ea84b36e9489164458223cddc0a5254b0b2e8872346a028b0e91ba4263ce296e6da1a2e9540c12c8585129d2934e987b92444a10 0 (by decide +kernel) 115
private theorem h240 : ¬Fits 115 0x777fffffffffffffffffffffffe80 0xd80000000000000000000000001b0 0xaffd4000000000000000000000000 0x80800000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0x728081d4634da0242c7272064f91405119820384a93668e231a24ba42069b13162923722598146e3c58e18c4d1744807934699b1728312366c64da06e90a2926551232425b1f2c690951c95c13122c807 0 (by decide +kernel) 115
private theorem h241 : ¬Fits 115 0x777fffffffffffffffffffffffe80 0xd80000000000000000000000001b0 0xaaa80000000000000000000000000 0x84840000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0x1b1f4e8d41f287910a1c2db1d2258b9a1a848a5324858c4ad51925c78c1c6e4858a3860b1d3e445216c4458e127d91f1c8910b205cf1236e098b3c8c71a6e5858914dcb9a408080b3a6889e545858936609226e545985659a0d1228607 0 (by decide +kernel) 115
private theorem h242 : ¬Fits 115 0x777fffffffffffffffffffffffea0 0xd80000000000000000000000001b0 0xaaa80000000000000000000000000 0x80800000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h240
  · intro e0 e1 bit; exact h241
private theorem h243 : ¬Fits 115 0x77ffffffffffffffffffffffffea0 0xd8000000000000000000000000000 0xaaa80000000000000000000000000 0x80800000000000000000000000010 := by
  apply split (p:=107) (by decide)
  · intro bit; exact h242
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h244 : ¬Fits 115 0x77fffffffffffffffffffffffffa0 0xd8000000000000000000000000000 0xaaa80000000000000000000000000 0x80000000000000000000000000010 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h238
  · intro e0 bit; exact h239
  · intro e0 e1 bit; exact h243
private theorem h245 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xd9b0000000000000000000000006c 0xaf500000000000000000000000000 0x82000000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0x33404d99e305db141a3179f42312341e4449e4240fb42630a2530bca1110991b74479191344d20d44515181c247a52e551a3123d30e2e80a085e7cc1632604256e4470c14d50943a7481c3a4050c528cc3428312b424286a43858b9134351382c40ea32290f16148ce8a3ea8a0f18219932a9471b38409b1323052040310b11c4442e406499934211a670406176c452b6343448b 0 (by decide +kernel) 115
private theorem h246 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xd800000000000000000000000006c 0xaf5ea000000000000000000000000 0x82000000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0x688c8a7428c50f726ca9b38405272690c9016350344c552202028f9f1281b8f22384154250e1f2229017545459f6e4848f30d8f386e44b9c6eb4b131681124442c8b33e4d3b9243c40d6eb09141adce163c7090b20dd1934a3d01c24344ab3050cb0304501d22717151c2511c2275c90242050c 0 (by decide +kernel) 115
private theorem h247 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xd800000000000000000000000006c 0xaf500000000000000000000000000 0x83040000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0xe5b1e3859b1e207908c16553b64248d98346d894183592326449972ed498c2029ca4247d18c427460b1ca8d9a3e9060b46dca8e1421ba02288f8f1ccd1143a907884275395202c526408c7a22694c901481b8f40a132314346303c6ccb038488a01e34e1f20299a222809ab283081e4c34f3126445383244aa41485c0f185111d38299971a20589 0 (by decide +kernel) 115
private theorem h248 : ¬Fits 115 0x75fffffffffffffffffffffffff80 0xd800000000000000000000000006c 0xaf500000000000000000000000000 0x82000000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h245
  · intro e0 bit; exact h246
  · intro e0 e1 bit; exact h247
private theorem h249 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xd9b0000000000000000000000006c 0xaa000000000000000000000000000 0x86100000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0xd48204c6dba220c47964248527305928f1ac0d95483cf9d3e486b9484cf232678f9218344364650f9e2081a101834ea02290f0d1490538243040b6c7c920462101e24286a23e34fb7283c71f46390b81e3599332890924630d903ed090814811b74244589 0 (by decide +kernel) 115
private theorem h250 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xd800000000000000000000000006c 0xab540000000000000000000000000 0x86100000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0xddb1f262d2932e8c70d40cd0944449216223c6384648e1f165d6961241124127db90243052a46512106e689185e4888c3c70a1d70446226c506896c808a244384a372486a46cc90973a2c508 0 (by decide +kernel) 115
private theorem h251 : ¬Fits 115 0x75fffffffffffffffffffffffff00 0xd800000000000000000000000006c 0xaa000000000000000000000000000 0x871c2000000000000000000000010 := by
  exact walk_sound 106 _ _ _ _ 0x7264f156c64999323491864788b63050e1c1c207b04058e1e282911c544c88816dcfa014413912a78a0e6e88aa3704490818ddb192238c1f1c5cd14183d41b2c908211e84c941c2143748491194658890407c71e3a485a2644478814ddc9e1e2969e2488d141e35a99244910f405521a22405b5464cc9b2a69b931c3db1e1e6dc1318919122028409 0 (by decide +kernel) 115
private theorem h252 : ¬Fits 115 0x75fffffffffffffffffffffffff80 0xd800000000000000000000000006c 0xaa000000000000000000000000000 0x86100000000000000000000000010 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h249
  · intro e0 bit; exact h250
  · intro e0 e1 bit; exact h251
private theorem h253 : ¬Fits 115 0x75fffffffffffffffffffffffffa0 0xd800000000000000000000000006c 0xaa000000000000000000000000000 0x82000000000000000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h248
  · intro e0 e1 bit; exact h252
private theorem h254 : ¬Fits 115 0x77fffffffffffffffffffffffffa0 0xd8000000000000000000000000000 0xaa000000000000000000000000000 0x82000000000000000000000000010 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h253
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h255 : ¬Fits 115 0x77fffffffffffffffffffffffffe0 0xd8000000000000000000000000000 0xaa000000000000000000000000000 0x80000000000000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h237
  · intro e0 bit; exact h244
  · intro e0 e1 bit; exact h254
private theorem h256 : ¬Fits 115 0x7ffffffffffffffffffffffffffe0 0xd8000000000000000000000000000 0xaa000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h255
private theorem h257 : ¬Fits 115 0x77ffffffffffffffffffffffffb80 0xdffffec0000000000000000000000 0xa0000000000000000000000000014 0x88000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x6dba720619a15058ea842ccb1252e148e30dd29c405909e448d3252c488214a992226e7cc2f38b5014 0 (by decide +kernel) 115
private theorem h258 : ¬Fits 115 0x77ffffffffffffffffffffffffb80 0xdffb0000000000000000000000000 0xa0280000000000000000000000014 0x88000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x1c5a2c7a540456b53e98c1d4ac50a42c75026242149c626d89a305d79a625090e4ae109e30dd1b53868e98448d3392838d993854f0e205c728286099f44aca1c2494ea3425840c 0 (by decide +kernel) 115
private theorem h259 : ¬Fits 115 0x77ffffffffffffffffffffffffb80 0xdffb0000000000000000000000000 0xa0000000000000000000000000014 0x88220000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x549ad626c38b36a0d23401dab742b0e1f54cce101c551a334d4fad4060aa5487da942030ea13ab0b331aa4e1242818182854ca24e80b1f5a50d1620b53a04640f2d4438608 0 (by decide +kernel) 115
private theorem h260 : ¬Fits 115 0x77fffffffffffffffffffffffff80 0xdffb0000000000000000000000000 0xa0000000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h257
  · intro e0 bit; exact h258
  · intro e0 e1 bit; exact h259
private theorem h261 : ¬Fits 115 0x757fffffffffffffffffffffffe80 0xdedec000000000000000000000000 0xa2800000000000000000000000014 0x88000000000000000000000000154 := by
  exact walk_sound 105 _ _ _ _ 0x334c888b32a4cfb7263c6b82e54eb81e491372828736365929b1448e9f146db962030f9e186db941c74fb74634587728481832491a414456952c64d13148da941c314193084e122a69c1640dc7911a1d2b46e4d4a2287522b24c8c14147d0224e498981474c1a564880c4ae1b915c68aaa6670a1d4884d22189d0292c4051b328169e2e899985e70709 0 (by decide +kernel) 115
private theorem h262 : ¬Fits 115 0x757fffffffffffffffffffffffe80 0xdec00000000000000000000000000 0xa2a28000000000000000000000014 0x88000000000000000000000000154 := by
  exact walk_sound 105 _ _ _ _ 0x1a1c1e78f0f20d90123cc891416d51123678a073a60919625880c46887a46c5039e663c9b32ccc7071a2c4b1265d08d468900e1680c1434c8b0e38706ad6c3c58940712372ca48b86e6489e3480c2356d9ca5469091f505d99a28310af6ce4da14038da4386891d468168c64709175c48c174e1dab9183880a 0 (by decide +kernel) 115
private theorem h263 : ¬Fits 115 0x757ffffffffffffffffffffffff80 0xdec00000000000000000000000000 0xa2800000000000000000000000014 0x88000000000000000000000000154 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h261
  · intro e0 bit; exact h262
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h264 : ¬Fits 115 0x777ffffffffffffffffffffffff80 0xdec00000000000000000000000000 0xa2800000000000000000000000014 0x88000000000000000000000000110 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h263
private theorem h265 : ¬Fits 115 0x77fffffffffffffffffffffffff80 0xdec00000000000000000000000000 0xa2800000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h264
private theorem h266 : ¬Fits 115 0x75ffffffffffffffffffffffffd80 0xdeef6000000000000000000000000 0xa0000000000000000000000000054 0x8a200000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x95c390edd9a342909213cd4ea03830b9b4464d1c26b510e68486104ee1c935868baa3448c1f4c58d271c595942430c9544751184a718a5184092318b8a1642ac8ac6c68508 0 (by decide +kernel) 115
private theorem h267 : ¬Fits 115 0x75bfffffffffffffffffffffffc80 0xdedec000000000000000000000000 0xa0500000000000000000000000054 0x8a200000000000000000000000228 := by
  exact walk_sound 104 _ _ _ _ 0x667081d4a2c8b82a5128f42d8a0b1accd93522d2181a3cea41e81c0e243051c38452362038ea61a9999424950b63e28587 0 (by decide +kernel) 115
private theorem h268 : ¬Fits 115 0x75bfffffffffffffffffffffffc80 0xdec00000000000000000000000000 0xa0f05000000000000000000000054 0x8a200000000000000000000000228 := by
  exact walk_sound 104 _ _ _ _ 0x191e20c9218167108c44c4a8b1ea0a9a548879b624c83716446b132512221688db2222c6a12adc90d42dc98b187cf8c3ac8a0b22759294669b1e2a88f0e163c507 0 (by decide +kernel) 115
private theorem h269 : ¬Fits 115 0x75bfffffffffffffffffffffffc80 0xdec00000000000000000000000000 0xa0500000000000000000000000054 0x8aaa200000000000000000000022a := by
  exact walk_sound 104 _ _ _ _ 0x62953a236c51123e70a110ec4d903c8838d428839d604468f186cf96464529a1e345b23850fa02234d972885a14203d89528987242ac4b101a8100d46dc88e161cf98403499b6e4880a 0 (by decide +kernel) 115
private theorem h270 : ¬Fits 115 0x75bfffffffffffffffffffffffd80 0xdec00000000000000000000000000 0xa0500000000000000000000000054 0x8a200000000000000000000000228 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h267
  · intro e0 bit; exact h268
  · intro e0 e1 bit; exact h269
private theorem h271 : ¬Fits 115 0x75ffffffffffffffffffffffffd80 0xdec00000000000000000000000000 0xa0500000000000000000000000054 0x8a200000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h270
private theorem h272 : ¬Fits 115 0x75ffffffffffffffffffffffffd80 0xdec00000000000000000000000000 0xa0000000000000000000000000054 0x8a651000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x14af484ce99647c9a13a38d1e22206a9226529024c98932e35a25222992026650962031b24288518c3ed4a0e1e21624286d08d246119734a0c121c2dba320747a31e691101ac109840c0c901685aa82c9908f525890a326c9241481b13222c407 0 (by decide +kernel) 115
private theorem h273 : ¬Fits 115 0x75fffffffffffffffffffffffff80 0xdec00000000000000000000000000 0xa0000000000000000000000000054 0x8a200000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h266
  · intro e0 bit; exact h271
  · intro e0 e1 bit; exact h272
private theorem h274 : ¬Fits 115 0x77fffffffffffffffffffffffff80 0xdec00000000000000000000000000 0xa0000000000000000000000000014 0x8a200000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h273
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h275 : ¬Fits 115 0x77fffffffffffffffffffffffffc0 0xdec00000000000000000000000000 0xa0000000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h260
  · intro e0 bit; exact h265
  · intro e0 e1 bit; exact h274
private theorem h276 : ¬Fits 115 0x76fffffffffffffffffffffffff00 0xdbf6c000000000000000000000000 0xa5000000000000000000000000014 0x88000000000000000000000000088 := by
  exact walk_sound 106 _ _ _ _ 0xd0f91728c90e3e34d211e8508e142d69b308db921c8dc1316318a42874f12187930c3aa0b131478e903ac4a0a3a9db201a2c4314445c95263d28c1cd511746d8a0d164dba52a8110822acb0d167ce113e79b0e203052c3e69016403042d4895891203d4192a7528a1e859b826392a66e84909 0 (by decide +kernel) 115
private theorem h277 : ¬Fits 115 0x76fffffffffffffffffffffffff00 0xd9b00000000000000000000000000 0xa7940000000000000000000000014 0x88000000000000000000000000088 := by
  exact walk_sound 106 _ _ _ _ 0xf8d3649c1e3650c394848f1f2071a92123852b26592114241516223101f20819151e285ac4048f9b1c4ce172290d8a1c94ea8283c48c668883342bc9b418344a61e6529146dc98e4864b95585849d5059b091a28588 0 (by decide +kernel) 115
private theorem h278 : ¬Fits 115 0x76fffffffffffffffffffffffff00 0xd9b00000000000000000000000000 0xa5000000000000000000000000014 0x8a20000000000000000000000008a := by
  exact walk_sound 106 _ _ _ _ 0x1a263689aa2247ce9216dd00f488458c22cd1114231c0d26d0d923a78a0e6874b25703c68b12d0c95409458f685cc156c5880c3c847a37240621443461f6a3480b1229a182670f8c226cf123ee490c1a7861b4c39195584860d3a8c9226a4878b129c89646350994e5c610626cba170407143c785a46c4070946852b53c3c508 0 (by decide +kernel) 115
private theorem h279 : ¬Fits 115 0x76fffffffffffffffffffffffff40 0xd9b00000000000000000000000000 0xa5000000000000000000000000014 0x88000000000000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h276
  · intro e0 bit; exact h277
  · intro e0 e1 bit; exact h278
private theorem h280 : ¬Fits 115 0x77fffffffffffffffffffffffff40 0xd9b00000000000000000000000000 0xa5000000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h279
private theorem h281 : ¬Fits 115 0x77ffffffffffffffffffffffffe40 0xd8d80000000000000000000000000 0xa54a0000000000000000000000014 0x88000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x4251a904cc8e1c2254eb63c40d39283c5ad405c822468850d407c91e505c88b18ace15367080e32689a43c2c322685050d3a64e8d30acb9142c1c8b4a7d4a31438609 0 (by decide +kernel) 115
private theorem h282 : ¬Fits 115 0x77ffffffffffffffffffffffffe40 0xd8000000000000000000000000000 0xa5ef4a00000000000000000000014 0x88000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0xe1093348491c6a4060e5668c9d70505a32aa0b9014193a32cdca0e4270519525858638c8a1b5449b0614306983290b266e449a56a950b52e612203e3c81472a4a130c49a9f1e28db44644e9a248108e0c2c6303254e302e48fa22885a922018689 0 (by decide +kernel) 115
private theorem h283 : ¬Fits 115 0x77ffffffffffffffffffffffffe40 0xd8000000000000000000000000000 0xa54a0000000000000000000000014 0x88880000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x1bb73048526305908f1c98b15484c5a43aa8a101435bb628889b73254d1728405b0365511c2438aa44caca1216283363c3d29e1a450201a85a121c293222a8851a5a5c6a66c715113a30589 0 (by decide +kernel) 115
private theorem h284 : ¬Fits 115 0x77fffffffffffffffffffffffff40 0xd8000000000000000000000000000 0xa54a0000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h281
  · intro e0 bit; exact h282
  · intro e0 e1 bit; exact h283
private theorem h285 : ¬Fits 115 0x76fffffffffffffffffffffffff00 0xd80000000000000000000000000d8 0xa7940000000000000000000000014 0x89100000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x1b29305981a263541a2c7d3891a78e901898c17326498c3c688a5684060d1688d96464518d466490e626089b3c34825704870914d91144441396243ca9b2475b92188d2985a5080d1278d944c906266e447146e61b36344508e322c508 0 (by decide +kernel) 115
private theorem h286 : ¬Fits 115 0x76fffffffffffffffffffffffff00 0xd80000000000000000000000000d8 0xa5000000000000000000000000014 0x8b344000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x364cd1c1a4094d964a64a116a9cb1f304c68c7098a34425d12212206343c5919c1031238262459070748a5426cd13184100e3298a222288c92182d18f328892044d4a106e64b9b5c5471f3c3d23520304096ad0f11188c9184a445b428591a226a529b4e5c8091cd8e143888710408489f644870c705ca9c3a3c71f6a3dc0c222440a 0 (by decide +kernel) 115
private theorem h287 : ¬Fits 115 0x76fffffffffffffffffffffffff40 0xd80000000000000000000000000d8 0xa5000000000000000000000000014 0x89100000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h285
  · intro e0 e1 bit; exact h286
private theorem h288 : ¬Fits 115 0x77fffffffffffffffffffffffff40 0xd8000000000000000000000000000 0xa5000000000000000000000000014 0x89100000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h287
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h289 : ¬Fits 115 0x77fffffffffffffffffffffffffc0 0xd8000000000000000000000000000 0xa5000000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h280
  · intro e0 bit; exact h284
  · intro e0 e1 bit; exact h288
private theorem h290 : ¬Fits 115 0x77bfffffffffffffffffffffffd40 0xd9fcd800000000000000000000000 0xa0000000000000000000000000294 0x8c400000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x1ca52688b292a487af4264db02a4121b6454320564478a16cdba5463cf9f1855c911e38a172284e111c7dc8e703c68b3a808a07048621403c9a52ad46101688f0e38e090c3c7481f6c3c69f3e891940c2911238948234ae090d4648b251c6ce140c9d08e3ee0906168d18636ccb0b2eccaae6c2c60a4a6cd9a6a78788 0 (by decide +kernel) 115
private theorem h291 : ¬Fits 115 0x77bfffffffffffffffffffffffd40 0xd86c0000000000000000000000000 0xa0000000000000000000000000294 0x8d588000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x394a40c8c729090b5868a21383c88d5c80aa03e3479f4a4103228345883ed91144a613161e4519550608945069136203860a 0 (by decide +kernel) 115
private theorem h292 : ¬Fits 115 0x77bfffffffffffffffffffffffdc0 0xd86c0000000000000000000000000 0xa0000000000000000000000000294 0x8c400000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h290
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h291
private theorem h293 : ¬Fits 115 0x77ffffffffffffffffffffffffdc0 0xd86c0000000000000000000000000 0xa0000000000000000000000000014 0x8c400000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h292
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h294 : ¬Fits 115 0x77bfffffffffffffffffffffffd80 0xd8000000000000000000000000360 0xa2d14000000000000000000000014 0x8c400000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x6c7089e3c3132414417982450b18188d03724386a93654f192638e163485b101630f1f186db921c79c0e4ad880b141dba32c68e183e88f0d0e311231a79b92202dba51c61b972285ba544cdba71e7900e448c7071851a353a486b3483cf9a18405b52c4d0a42485c121a38508 0 (by decide +kernel) 115
private theorem h295 : ¬Fits 115 0x77bfffffffffffffffffffffffd80 0xd8000000000000000000000000360 0xa0500000000000000000000000014 0x8e710000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0xd902746d8f2418443b640550211e405b6425519e1a451a416717161a3c539364101d1c49b97248c62140d490e1ad90144855416223119c5e486195051c8c1e38388 0 (by decide +kernel) 115
private theorem h296 : ¬Fits 115 0x77bfffffffffffffffffffffffdc0 0xd8000000000000000000000000360 0xa0500000000000000000000000014 0x8c400000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h294
  · intro e0 e1 bit; exact h295
private theorem h297 : ¬Fits 115 0x77ffffffffffffffffffffffffdc0 0xd8000000000000000000000000000 0xa0500000000000000000000000014 0x8c400000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact h296
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h298 : ¬Fits 115 0x77ffffffffffffffffffffffffdc0 0xd8000000000000000000000000000 0xa0000000000000000000000000014 0x8c462000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x4e71bb940ddc31285d4975ca4ba43460e193868db83641b97329118c143d91930853101490d2a2c2860d4e58d241e8d01e242911f28614961a75c9372cdc376a3450c1635b1c34348214048f2f26447983644f1c24350b81a6d592164060e 0 (by decide +kernel) 115
private theorem h299 : ¬Fits 115 0x77fffffffffffffffffffffffffc0 0xd8000000000000000000000000000 0xa0000000000000000000000000014 0x8c400000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h293
  · intro e0 bit; exact h297
  · intro e0 e1 bit; exact h298
private theorem h300 : ¬Fits 115 0x77fffffffffffffffffffffffffe0 0xd8000000000000000000000000000 0xa0000000000000000000000000014 0x88000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h275
  · intro e0 bit; exact h289
  · intro e0 e1 bit; exact h299
private theorem h301 : ¬Fits 115 0x7ffffffffffffffffffffffffffe0 0xd8000000000000000000000000000 0xa0000000000000000000000000000 0x88000000000000000000000000000 := by
  apply split (p:=111) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h300
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h302 : ¬Fits 115 0x7fffffffffffffffffffffffffff0 0xd8000000000000000000000000000 0xa0000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h223
  · intro e0 bit; exact h256
  · intro e0 e1 bit; exact h301
private theorem h303 : ¬Fits 115 0x7bfffffffffffffffffffffffff10 0xc79e3000000000000000000000000 0xb4000000000000000000000000000 0x80000000000000000000000000020 := by
  exact walk_sound 108 _ _ _ _ 0x23667d089188cf902684f9042e49911c98e1642451b72848d222890f293c4d8b63224430304969e303501b246561b1a4ce1a1e6db8f24ace843cc480968990372c347123674aa76854a1b40904206c5c52b5291b1f182542430e131040cc8b7204d69530b8d2c48cd0946c7070b 0 (by decide +kernel) 115
private theorem h304 : ¬Fits 115 0x7bfffffffffffffffffffffffff10 0xc7180000000000000000000000000 0xb5680000000000000000000000000 0x80000000000000000000000000020 := by
  exact walk_sound 108 _ _ _ _ 0x2f428d08a22b8d3814411995c5471c626120d48e0f2108e120e488450d1620fa42abdc0f1cc9a374e88b2e4258e34305c5af405511f2a50d1e1c693982a284b55050c253e4072664e0a0f1010f363c4d02540386a23a40d0d724098b388c9a232d8b0d3ea5a933491237302848c 0 (by decide +kernel) 115
private theorem h305 : ¬Fits 115 0x7afffffffffffffffffffffffff00 0xcf798000000000000000000000000 0xb40000000000000000000000000b4 0x81000000000000000000000000020 := by
  exact walk_sound 106 _ _ _ _ 0x386c5ce111ca4c19446868e184cc3244552144a607111050e994c7490e4648d933ad880e1a2dab7707098b6c6089c344868f70848a43e48db726288084e60a252098923324079c449079a5e4c52738a118e16312172c9082246597131e28ea11c69892185103922285b8444131042687116464a965c5089e3039c921620bb73e7ce166e68689 0 (by decide +kernel) 115
private theorem h306 : ¬Fits 115 0x7afffffffffffffffffffffffff00 0xc7180000000000000000000000000 0xb40000000000000000000000000b4 0x89100000000000000000000000022 := by
  exact walk_sound 106 _ _ _ _ 0x1b393c505a9345501f1c3c6396e909992668fb0243868a72dd19238748955a5080d3e7861f3c389203c39cb720345096c888a33c3881c4c2cf1b22292b922387b5324d21d14312966e4c6a436d0c37382c488 0 (by decide +kernel) 115
private theorem h307 : ¬Fits 115 0x7afffffffffffffffffffffffff10 0xc7180000000000000000000000000 0xb40000000000000000000000000b4 0x81000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h305
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h306
private theorem h308 : ¬Fits 115 0x7bfffffffffffffffffffffffff10 0xc7180000000000000000000000000 0xb4000000000000000000000000000 0x81000000000000000000000000020 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h307
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h309 : ¬Fits 115 0x7bfffffffffffffffffffffffff90 0xc7180000000000000000000000000 0xb4000000000000000000000000000 0x80000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h303
  · intro e0 bit; exact h304
  · intro e0 e1 bit; exact h308
private theorem h310 : ¬Fits 115 0x79ffffffffffffffffffffffffe90 0xc6c60000000000000000000000000 0xb6d00000000000000000000000000 0x80000000000000000000000000060 := by
  exact walk_sound 107 _ _ _ _ 0x1f585021d60611b8423c68a4485231726d0931a64f9448dc9911690b1b463d19e14d5a0f2839b343e5111b3234224724060f6030d242449199605860d0e94c17269879b424cb352a386373e4ccb52c4838a5c7cb2142447964c450ab2c4c6a2388868a3ec4a0c4a5981918758166c306876050c1a585089d607912a403c589 0 (by decide +kernel) 115
private theorem h311 : ¬Fits 115 0x79ffffffffffffffffffffffffe90 0xc6000000000000000000000000000 0xb6f6d000000000000000000000000 0x80000000000000000000000000060 := by
  exact walk_sound 107 _ _ _ _ 0x26ccca024e0a9832b0d0f1c8d8a1286d2111478d123cd8c13161db1b14911104a8449372387a23e59b0f70885953e505170e30da7128c522685c5a1422dbb416406182cd0e2a448ceae3658c283a58b916ce091e6ee501014c19201c99098488102c2848835143898d 0 (by decide +kernel) 115
private theorem h312 : ¬Fits 115 0x797fffffffffffffffffffffffe10 0xc600000000000000000000000018c 0xb7fda000000000000000000000000 0x80800000000000000000000000060 := by
  exact walk_sound 105 _ _ _ _ 0x192024d0e9016ad19d6c347915e6cd213e4059e4641334203421e2498b1044d888d123089c4a48db82e3d1364c81c19248061e665889468bdb9e3c307b93e48d352e34835444d19e283531e1c858121e3058a 0 (by decide +kernel) 115
private theorem h313 : ¬Fits 115 0x797fffffffffffffffffffffffe10 0xc600000000000000000000000018c 0xb6d00000000000000000000000000 0x81810000000000000000000000060 := by
  exact walk_sound 105 _ _ _ _ 0x1a214a7da9f2a70d18182d3343a8858f5074e24363068e08d8f137058c114a305a03a40fb5703860d60d4e111ec0a97404c6393e458172c8880b6460ba21c8d031283458c0825aa228551114e5c7126a64c204a305993c48eb42e307043a888a070406a43049ab81e384b23ecdc1330c4b37183458a 0 (by decide +kernel) 115
private theorem h314 : ¬Fits 115 0x797fffffffffffffffffffffffe90 0xc600000000000000000000000018c 0xb6d00000000000000000000000000 0x80800000000000000000000000060 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h312
  · intro e0 e1 bit; exact h313
private theorem h315 : ¬Fits 115 0x79ffffffffffffffffffffffffe90 0xc6000000000000000000000000000 0xb6d00000000000000000000000000 0x80800000000000000000000000060 := by
  apply split (p:=107) (by decide)
  · intro bit; exact h314
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h316 : ¬Fits 115 0x79fffffffffffffffffffffffff90 0xc6000000000000000000000000000 0xb6d00000000000000000000000000 0x80000000000000000000000000060 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h310
  · intro e0 bit; exact h311
  · intro e0 e1 bit; exact h315
private theorem h317 : ¬Fits 115 0x7bfffffffffffffffffffffffff90 0xc6000000000000000000000000000 0xb6d00000000000000000000000000 0x80000000000000000000000000020 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h316
private theorem h318 : ¬Fits 115 0x79fffffffffffffffffffffffff00 0xcffcc000000000000000000000000 0xb400000000000000000000000005a 0x82000000000000000000000000020 := by
  exact walk_sound 106 _ _ _ _ 0x363c411251a452993049190327c7975e5068914b0e96427450f30688194e5c78944808124c6988e1e206304c50b0c36848903c849a2724478d4238da4267db37243cd9d2c69a8f18596947234808146119744d8a965c68b214a8040a3e8041c725c60e488d1a46c7c90b 0 (by decide +kernel) 115
private theorem h319 : ¬Fits 115 0x79fffffffffffffffffffffffff00 0xce600000000000000000000000000 0xb568000000000000000000000005a 0x82000000000000000000000000020 := by
  exact walk_sound 106 _ _ _ _ 0x752904c3cf8e1665c90704469d324d81b3a58c31385901c283c633444cf192664c931631c95283949b1e78f0e6ae080b1a25aa1286d19534bcb8c1ab49153468a913060b9a4c5478d10b4d9138c4b103a848a4364059b32610b1242c4222abcc0f4674736283048a 0 (by decide +kernel) 115
private theorem h320 : ¬Fits 115 0x79ffffffffffffffffffffffffe00 0xceee6000000000000000000000000 0xb400000000000000000000000005a 0x83040000000000000000000000020 := by
  exact walk_sound 105 _ _ _ _ 0x1cb4647480e3c7498f6280aa5383861c4438eaa2c3c48a5874b1e72507234a250a72a3861846554981e79436463450b 0 (by decide +kernel) 115
private theorem h321 : ¬Fits 115 0x79ffffffffffffffffffffffffe00 0xce600000000000000000000000000 0xb4b4000000000000000000000005a 0x83040000000000000000000000020 := by
  exact walk_sound 105 _ _ _ _ 0x333e591a1462c62444845a7684460e367488a6c54ba41c89c10167d939206d81848346334050509 0 (by decide +kernel) 115
private theorem h322 : ¬Fits 115 0x79ffffffffffffffffffffffffe00 0xce600000000000000000000000000 0xb400000000000000000000000005a 0x83870400000000000000000000020 := by
  exact walk_sound 105 _ _ _ _ 0x1e6cd5c336044b8962589a5122ceb64a447b03449b172a4518e348889c70506095278a2e306859b4238db1282c60d66c0b921c90f211c3db222881a93222da1c2e64c161e891202079b11182c4a26c8889f3e38f1e20245b934611202025136242c60a 0 (by decide +kernel) 115
private theorem h323 : ¬Fits 115 0x79fffffffffffffffffffffffff00 0xce600000000000000000000000000 0xb400000000000000000000000005a 0x83040000000000000000000000020 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h320
  · intro e0 bit; exact h321
  · intro e0 e1 bit; exact h322
private theorem h324 : ¬Fits 115 0x79fffffffffffffffffffffffff80 0xce600000000000000000000000000 0xb400000000000000000000000005a 0x82000000000000000000000000020 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h318
  · intro e0 bit; exact h319
  · intro e0 e1 bit; exact h323
private theorem h325 : ¬Fits 115 0x79ffffffffffffffffffffffffb80 0xc6318000000000000000000000000 0xb400000000000000000000000005a 0x8a200000000000000000000000022 := by
  exact walk_sound 106 _ _ _ _ 0xdd5972a354122a7c88e6c64a1772547153260ca72e4048c6c70a9f44385962e70aab2e3862f2e50a2b2e40bad2cd870f1221cb7424d199565080e6c64b175e5081f442db101a24fa1206db151e84fa6187db0e207d2b64450407 0 (by decide +kernel) 115
private theorem h326 : ¬Fits 115 0x79ffffffffffffffffffffffffb80 0xc6000000000000000000000000000 0xb42d000000000000000000000005a 0x8a200000000000000000000000022 := by
  exact walk_sound 106 _ _ _ _ 0xd1a142a3d49b248c80c6858a24444909b286dc151820738404919d3e4481e3a40bb82c2133326386074654c124c4589c2e7cf8d161d91b2074c0b188da911a2101b24e1a1d229520d2ee1919222d01f1878e8d0e4191e2278f0d167db921e20709 0 (by decide +kernel) 115
private theorem h327 : ¬Fits 115 0x79ffffffffffffffffffffffffb80 0xc6000000000000000000000000000 0xb400000000000000000000000005a 0x8a228800000000000000000000022 := by
  exact walk_sound 106 _ _ _ _ 0x6c6cd18366cd1c40c5111409c4a1645c58f6c808303860c9c262478d6c7499f4a2492b3a54fa01848438305529f242120f4660887347c91d64443a1684c4091ad92143c846106874a9b624888b2a905a1186908d3e689080e99cb5243c48e 0 (by decide +kernel) 115
private theorem h328 : ¬Fits 115 0x79fffffffffffffffffffffffff80 0xc6000000000000000000000000000 0xb400000000000000000000000005a 0x8a200000000000000000000000022 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h325
  · intro e0 bit; exact h326
  · intro e0 e1 bit; exact h327
private theorem h329 : ¬Fits 115 0x79fffffffffffffffffffffffff90 0xc6000000000000000000000000000 0xb400000000000000000000000005a 0x82000000000000000000000000020 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h324
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h328
private theorem h330 : ¬Fits 115 0x7bfffffffffffffffffffffffff90 0xc6000000000000000000000000000 0xb4000000000000000000000000000 0x82000000000000000000000000020 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h329
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h331 : ¬Fits 115 0x7bfffffffffffffffffffffffffd0 0xc6000000000000000000000000000 0xb4000000000000000000000000000 0x80000000000000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h309
  · intro e0 bit; exact h317
  · intro e0 e1 bit; exact h330
private theorem h332 : ¬Fits 115 0x7ffffffffffffffffffffffffffd0 0xc6000000000000000000000000000 0xb4000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h331
private theorem h333 : ¬Fits 115 0x7e7fffffffffffffffffffffffc50 0xc1e1e0c0000000000000000000000 0xb5a00000000000000000000000000 0x80000000000000000000000000180 := by
  exact walk_sound 106 _ _ _ _ 0x142032d5192448cd9762487912e7862258606a86c69a331c3d11a6a6d6a566511906a6488a 0 (by decide +kernel) 115
private theorem h334 : ¬Fits 115 0x7e7fffffffffffffffffffffffc50 0xc1c18000000000000000000000000 0xb5fad000000000000000000000000 0x80000000000000000000000000180 := by
  exact walk_sound 106 _ _ _ _ 0x37662990b3c8850f3295aae3e607a83671123263109830650185068d2c2630890 0 (by decide +kernel) 115
private theorem h335 : ¬Fits 115 0x7e7fffffffffffffffffffffffc50 0xc1c18000000000000000000000000 0xb5a00000000000000000000000000 0x80400000000000000000000000180 := by
  exact walk_sound 106 _ _ _ _ 0x366268a8b3e40ca32231899249138e1691c921835c1e227cf8c1a8920d4465897182c7047064b9c38386232ec4a8c16491976258595625190f18345333c498a1423859e3a49232282c61e4630f362a3d02f7238d19629058d14e0d1642c8b1142947215048a0b4868f931c9519864406b92c28206 0 (by decide +kernel) 115
private theorem h336 : ¬Fits 115 0x7e7fffffffffffffffffffffffe50 0xc1c18000000000000000000000000 0xb5a00000000000000000000000000 0x80000000000000000000000000180 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h333
  · intro e0 bit; exact h334
  · intro e0 e1 bit; exact h335
private theorem h337 : ¬Fits 115 0x7e7fffffffffffffffffffffffe50 0xc1800000000000000000000000000 0xb5b5a000000000000000000000000 0x80000000000000000000000000180 := by
  exact walk_sound 107 _ _ _ _ 0x20dcf202439a182acd09208c509450d4a0f1678f1430746b4702c90c5658d244631235204cfa06a8929d6a5cca64e3071e3c34c39261879112acd993c3cca6324c5a5646502d26346322a74b126a98f354ec0a9d428132d2a70a33384569b2260e8f1ca0e9d2a2d2226c69a84688d331262c90a 0 (by decide +kernel) 115
private theorem h338 : ¬Fits 115 0x7e7ffffffffffffffffffffffff50 0xc1800000000000000000000000000 0xb5a00000000000000000000000000 0x80000000000000000000000000180 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h336
  · intro e0 bit; exact h337
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h339 : ¬Fits 115 0x7f7ffffffffffffffffffffffff50 0xc1800000000000000000000000000 0xb5a00000000000000000000000000 0x80000000000000000000000000100 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h338
private theorem h340 : ¬Fits 115 0x7ffffffffffffffffffffffffff50 0xc1800000000000000000000000000 0xb5a00000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h339
private theorem h341 : ¬Fits 115 0x7ffffffffffffffffffffffffbf50 0xc0030000000000000000000000000 0xb5eb4000000000000000000000000 0x80000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x10232e2c51b44d08904091912568992364e0f1014218202a89008187d30c1618eb526dc216565c5144649926306da2130c0b983c74a0a128da9114182094cad6366c80b276c7cf1d565ce9f4e7893914ddab6684480f 0 (by decide +kernel) 115
private theorem h342 : ¬Fits 115 0x7ffffffffffffffffffffffffbf50 0xc0000000000000000000000000000 0xb5ebd7ad000000000000000000000 0x80000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x28ca058909093288a94442db0634c0ab53e7959d5679c2a2a69308087dc9b40418b266d52aa5ed021e6e353312e64f9b54aceb970a05194869b1328602206e90f8d36e4e9c 0 (by decide +kernel) 115
private theorem h343 : ¬Fits 115 0x7ffffffffffffffffffffffffbf50 0xc0000000000000000000000000000 0xb5eb4000000000000000000000000 0x80020000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0xeb74254b093668d97146d29932605b24c648a34ea8d9a083151e3874e2b3a3cca63ecd91d3c849a038d8b1c1ea50a014e130c1284da2288448a084480d 0 (by decide +kernel) 115
private theorem h344 : ¬Fits 115 0x7ffffffffffffffffffffffffff50 0xc0000000000000000000000000000 0xb5eb4000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=14) (by decide)
  · intro bit; exact h341
  · intro e0 bit; exact h342
  · intro e0 e1 bit; exact h343
private theorem h345 : ¬Fits 115 0x7effffffffffffffffffffffffd10 0xc06000000000000000000000000c0 0xb7f68000000000000000000000000 0x81000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0xe0d16448440d6c6c8a64034584427c81f2c40421605058c2ee0cb43c98e3470848223850f2d262c88e6880a202c3ce1d1c406224088f913ee4a0e1ad51904a412171e45295546061a5851c8b1c3420a 0 (by decide +kernel) 115
private theorem h346 : ¬Fits 115 0x7effffffffffffffffffffffffd10 0xc00000000000000000000000000c0 0xb7fffb40000000000000000000000 0x81000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x468cb294440cb1304522510cda1a327d9a62658e17347c8223c344041660f973c80a342634612 0 (by decide +kernel) 115
private theorem h347 : ¬Fits 115 0x7effffffffffffffffffffffffd10 0xc00000000000000000000000000c0 0xb7f68000000000000000000000000 0x81408000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x10374e58a9d1a30f1f2a41c943675a941a957971c3ce364c5cd9e2a38e972c4511a42e15b81640788 0 (by decide +kernel) 115
private theorem h348 : ¬Fits 115 0x7efffffffffffffffffffffffff10 0xc00000000000000000000000000c0 0xb7f68000000000000000000000000 0x81000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h345
  · intro e0 bit; exact h346
  · intro e0 e1 bit; exact h347
private theorem h349 : ¬Fits 115 0x7effffffffffffffffffffffffb10 0xc03000000000000000000000000c0 0xb5a00000000000000000000000000 0x83040000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x384460fa14244427428082070444094670d91106d992127d7a146346322a3cf9060608211e658171a20c2346c87341a2048c16c4e8f6c8878d66608977258a8e6248b9a2e4c6a22ce08901288f8940d0813182d9b016cc73032447b64441422448470c3c787a1625470944807216ae08094a8589d1a2c404 0 (by decide +kernel) 115
private theorem h350 : ¬Fits 115 0x7effffffffffffffffffffffffb10 0xc00000000000000000000000000c0 0xb5ad6800000000000000000000000 0x83040000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0xdb23634c1e2c40e1c20795981645b1a2e816992480e132ca8a8e50a8b1d447d81c442468c 0 (by decide +kernel) 115
private theorem h351 : ¬Fits 115 0x7effffffffffffffffffffffffb10 0xc00000000000000000000000000c0 0xb5a00000000000000000000000000 0x8324c100000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x8db1e42616364238bb24a4d2b43039a983c39a1e2e41ca22289c11242079a6c708993e5081e3e5502d2c40789 0 (by decide +kernel) 115
private theorem h352 : ¬Fits 115 0x7efffffffffffffffffffffffff10 0xc00000000000000000000000000c0 0xb5a00000000000000000000000000 0x83040000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h349
  · intro e0 bit; exact h350
  · intro e0 e1 bit; exact h351
private theorem h353 : ¬Fits 115 0x7efffffffffffffffffffffffff50 0xc00000000000000000000000000c0 0xb5a00000000000000000000000000 0x81000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h348
  · intro e0 e1 bit; exact h352
private theorem h354 : ¬Fits 115 0x7ffffffffffffffffffffffffff50 0xc0000000000000000000000000000 0xb5a00000000000000000000000000 0x81000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h353
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h355 : ¬Fits 115 0x7ffffffffffffffffffffffffffd0 0xc0000000000000000000000000000 0xb5a00000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h340
  · intro e0 bit; exact h344
  · intro e0 e1 bit; exact h354
private theorem h356 : ¬Fits 115 0x78fffffffffffffffffffffffff00 0xc3860000000000000000000000030 0xbf400000000000000000000000000 0x840000000000000000000000000c6 := by
  exact walk_sound 105 _ _ _ _ 0x356cdd01018d8e1140806101a847973e40e9b2428d2018e498b1c9d51e46a091646406b23444da42080a232e4c50e4e5cb2644308b03a5882832445b4324d2a4167dc902428432464d09e202ce9d2281a111631b1228d108b44512961c3111b1cc5c0f1a20bb94648b99306999610310b930952246e4c40b328879e2c445a344d080e3264a1a566c6223659b93105c99448650b83434509 0 (by decide +kernel) 115
private theorem h357 : ¬Fits 115 0x78fffffffffffffffffffffffff00 0xc3000000000000000000000000030 0xbf7e8000000000000000000000000 0x840000000000000000000000000c6 := by
  exact walk_sound 105 _ _ _ _ 0x364c48d90687099e344c50b6860a22402052430a8a8f1631ba02a8879f1630fa41661b151e28f27165999518719a0463840d6ed4f11468088c308508c44cc98e1a7599c6cd8d9a3ce0822227cc11386c70c148100c3cd088d163d9242c5451848447a03c491362230831707c92272486a63e8068e4469c0d2030589 0 (by decide +kernel) 115
private theorem h358 : ¬Fits 115 0x78fffffffffffffffffffffffff80 0xc3000000000000000000000000030 0xbf400000000000000000000000000 0x840000000000000000000000000c6 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h356
  · intro e0 bit; exact h357
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h359 : ¬Fits 115 0x7afffffffffffffffffffffffff80 0xc3000000000000000000000000030 0xbf400000000000000000000000000 0x84000000000000000000000000084 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h358
private theorem h360 : ¬Fits 115 0x7bfffffffffffffffffffffffff80 0xc3000000000000000000000000030 0xbf400000000000000000000000000 0x84000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h359
private theorem h361 : ¬Fits 115 0x7bffffffffffffffffffffffffb80 0xc0300000000000000000000000030 0xbffd0000000000000000000000000 0x84000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x1ca22e790111284f0e44e088c0e790103cd878e2889b111820eb43cd0aa12c6982a2690d8e246121132acc10103599c2084e8d22988974838f90426478d0ee52113e748084438f9c1e1d1216448da926e5a87103460b 0 (by decide +kernel) 115
private theorem h362 : ¬Fits 115 0x7bffffffffffffffffffffffffb80 0xc0000000000000000000000000030 0xbfffff40000000000000000000000 0x84000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x2422d5ca6245d89826954b83a7102a48551a0163d7a07254814 0 (by decide +kernel) 115
private theorem h363 : ¬Fits 115 0x7bffffffffffffffffffffffffb80 0xc0000000000000000000000000030 0xbffd0000000000000000000000000 0x84210000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x5b63c3d597383991f3484a2c2a4038c5c7ca204a5461f4844da62e486884a68c2422812ab2e486a142789a35654f2d32a1bb80e3c709 0 (by decide +kernel) 115
private theorem h364 : ¬Fits 115 0x7bfffffffffffffffffffffffff80 0xc0000000000000000000000000030 0xbffd0000000000000000000000000 0x84000000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h361
  · intro e0 bit; exact h362
  · intro e0 e1 bit; exact h363
private theorem h365 : ¬Fits 115 0x79bfffffffffffffffffffffffd00 0xc1e0c000000000000000000000070 0xbf400000000000000000000000000 0x86100000000000000000000000218 := by
  exact walk_sound 104 _ _ _ _ 0x6a90f8e6444ba21828e1e247cf9e1e286b822807994431020223919c14e488d16c86a222c48974a9070c665cb104228f1e1e3d08a187d1123ecc90f1ac8d144c3532420ccb0d1874e8d42d460e3e7c71e6a605103a41132323c588 0 (by decide +kernel) 115
private theorem h366 : ¬Fits 115 0x79bfffffffffffffffffffffffd00 0xc0600000000000000000000000070 0xbf7e8000000000000000000000000 0x86100000000000000000000000218 := by
  exact walk_sound 104 _ _ _ _ 0x323c6511f1a20e192a899951a3d1914035838685c8a54430b0b 0 (by decide +kernel) 115
private theorem h367 : ¬Fits 115 0x79bfffffffffffffffffffffffd00 0xc0600000000000000000000000070 0xbf400000000000000000000000000 0x871c200000000000000000000021c := by
  exact walk_sound 104 _ _ _ _ 0x32467d030266118c3c6cb0a6a7091d40386106078a15666c9b2445923720445323448f9a2435b18247199722385b53c6111e203cf221c8d812223191d1a78f8f247518f4ae478e18c8e0f3e351b5263911f186da901e28588 0 (by decide +kernel) 115
private theorem h368 : ¬Fits 115 0x79bfffffffffffffffffffffffd80 0xc0600000000000000000000000070 0xbf400000000000000000000000000 0x86100000000000000000000000218 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h365
  · intro e0 bit; exact h366
  · intro e0 e1 bit; exact h367
private theorem h369 : ¬Fits 115 0x79ffffffffffffffffffffffffd80 0xc0600000000000000000000000070 0xbf400000000000000000000000000 0x86100000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h368
private theorem h370 : ¬Fits 115 0x79ffffffffffffffffffffffffd80 0xc0000000000000000000000000070 0xbf5fa000000000000000000000000 0x86100000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x206e8c8ae30490a32034da22091615283971d249072448d4a8f4a9900f7275c9d307058a 0 (by decide +kernel) 115
private theorem h371 : ¬Fits 115 0x79ffffffffffffffffffffffffd80 0xc0000000000000000000000000070 0xbf400000000000000000000000000 0x86530800000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x7094fb96c7cd32363901d1c488a63054b943040d2226717952031baf384c5b2384cd1c242c73336491904845398203c38d4cd8fa31441b9d2295011143191d2261817248d1b72828688 0 (by decide +kernel) 115
private theorem h372 : ¬Fits 115 0x79fffffffffffffffffffffffff80 0xc0000000000000000000000000070 0xbf400000000000000000000000000 0x86100000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h369
  · intro e0 bit; exact h370
  · intro e0 e1 bit; exact h371
private theorem h373 : ¬Fits 115 0x7bfffffffffffffffffffffffff80 0xc0000000000000000000000000030 0xbf400000000000000000000000000 0x86100000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h372
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h374 : ¬Fits 115 0x7bfffffffffffffffffffffffffc0 0xc0000000000000000000000000030 0xbf400000000000000000000000000 0x84000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h360
  · intro e0 bit; exact h364
  · intro e0 e1 bit; exact h373
private theorem h375 : ¬Fits 115 0x7bbfffffffffffffffffffffffd80 0xc3618000000000000000000000030 0xb40000000000000000000000002d0 0x8c400000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x6e7881c4a48728246099a30391174e5488a18a0a184a311b9243542430b4a0d28b49b9203850b7280a2126b0a9016d8e953e646083ed4a0f14c5013428d10a187501346d088c16e0f933e7898a4470b36243041f4a2d0b62638d1b307da951670d923ccc40b14852b64444687 0 (by decide +kernel) 115
private theorem h376 : ¬Fits 115 0x7bbfffffffffffffffffffffffd80 0xc0600000000000000000000000030 0xb40000000000000000000000002d0 0x8e710000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x366c5cf363a54d36347858e40746a43a3458f10c11113e8898e6e887166e686a048311b9223440b0ed92143e8469172808a03c3039b585480e329461f3c4069e3c30e27283479d3a392342030e312495a8f1a1c40a 0 (by decide +kernel) 115
private theorem h377 : ¬Fits 115 0x7bbfffffffffffffffffffffffdc0 0xc0600000000000000000000000030 0xb40000000000000000000000002d0 0x8c400000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h375
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h376
private theorem h378 : ¬Fits 115 0x7bffffffffffffffffffffffffdc0 0xc0600000000000000000000000030 0xb4000000000000000000000000000 0x8c400000000000000000000000000 := by
  apply split (p:=106) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h377
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h379 : ¬Fits 115 0x7bffffffffffffffffffffffffdc0 0xc0000000000000000000000000030 0xb45a0000000000000000000000000 0x8c400000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x48dd99a243930e348488d4834ba42488ba52c4870a2c61a202671c131e710913871b1120305a94a550252674e0f44b0a8c2074f18487dc1942b5b262078f121854e1b16d50185a6cb9c3a2c90e6a70a223a3c9b84a551134a5c70b0ca8a9938cc90f40d0b0b0e28688 0 (by decide +kernel) 115
private theorem h380 : ¬Fits 115 0x7bffffffffffffffffffffffffdc0 0xc0000000000000000000000000030 0xb4000000000000000000000000000 0x8c462000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x16549d19d3678f1f32b95962690c112a6979724e0e9a1cc8f9340c4a101eb8d9020889213e553b4244463968d0f161cdce14407878716b901644d089518d9114347c8203a3030a3e748242e4c78b525891e1461c952284f8c34cc80f161c40d 0 (by decide +kernel) 115
private theorem h381 : ¬Fits 115 0x7bfffffffffffffffffffffffffc0 0xc0000000000000000000000000030 0xb4000000000000000000000000000 0x8c400000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h378
  · intro e0 bit; exact h379
  · intro e0 e1 bit; exact h380
private theorem h382 : ¬Fits 115 0x7bfffffffffffffffffffffffffd0 0xc0000000000000000000000000030 0xb4000000000000000000000000000 0x84000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h374
  · intro e0 e1 bit; exact h381
private theorem h383 : ¬Fits 115 0x7ffffffffffffffffffffffffffd0 0xc0000000000000000000000000000 0xb4000000000000000000000000000 0x84000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact h382
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h384 : ¬Fits 115 0x7fffffffffffffffffffffffffff0 0xc0000000000000000000000000000 0xb4000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h332
  · intro e0 bit; exact h355
  · intro e0 e1 bit; exact h383
private theorem h385 : ¬Fits 115 0x7fffffffffffffffffffffffffd80 0xcf7fbcc0000000000000000000000 0xa0000000000000000000000000000 0x90000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x507ca9d3e3891c423133926388b24244ea42c1ce292c7c91c1828da15484621724878d2470f227284d393ae5010 0 (by decide +kernel) 115
private theorem h386 : ¬Fits 115 0x7fffffffffffffffffffffffffd80 0xcf798000000000000000000000000 0xa0500000000000000000000000000 0x90000000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x1bae28488231e691901a71c22287db151a31726284d12242288224034d2b26407075068a9d4a307b63c3ce34224039c443903926445202a8c72472486243ea8f934a8d22b4450588 0 (by decide +kernel) 115
private theorem h387 : ¬Fits 115 0x7fffffffffffffffffffffffffd80 0xcf798000000000000000000000000 0xa0000000000000000000000000000 0x90480000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x727871d4c4881848551182c386ae3a54e9c2c3cf24248d513223841f6a90a1f1a84e101ec8f0f32c89113ee4a0b10ccb10208c5a0705869e2ac8fab4030507 0 (by decide +kernel) 115
private theorem h388 : ¬Fits 115 0x7ffffffffffffffffffffffffff80 0xcf798000000000000000000000000 0xa0000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h385
  · intro e0 bit; exact h386
  · intro e0 e1 bit; exact h387
private theorem h389 : ¬Fits 115 0x7dfffffffffffffffffffffffff00 0xcffcc000000000000000000000000 0xa2800000000000000000000000000 0x90000000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x256a9ca9c1c94b9642444b24660e8b446090c149491b44391197248521403c51c6c3880b1aa8d164284792309491e68486093e8879f323c4946c458901c2d0354258fa51689b901424e251c719141291c921430e37365ce997268688 0 (by decide +kernel) 115
private theorem h390 : ¬Fits 115 0x7dfffffffffffffffffffffffff00 0xce600000000000000000000000000 0xa3c50000000000000000000000000 0x90000000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x189f1881010269100b48c0a111c8500e3a8470844d069034858223ec908f34b4d902489b222280fa0283110e327ca203690a93182052c4c4d020144101e3c49212486078a16d4f9742c8a0e52789104465c8d1e28609 0 (by decide +kernel) 115
private theorem h391 : ¬Fits 115 0x7dfffffffffffffffffffffffff00 0xce600000000000000000000000000 0xa2800000000000000000000000000 0x91200000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x1c333c4c9231acd00c4a34a33424129f1c499192a8da102625b212478f0e1ae0e164ac8990122d9a4287cd8e227521536d0b0e1ae1091467098b4064739203448a6a8120c1e84e8f3e7c60920e1092466c9093c78495684878c16c1195448c70b46905a26c5070d6a84a211688c101a8d218645859d62446893e7c81d26747343030508 0 (by decide +kernel) 115
private theorem h392 : ¬Fits 115 0x7dfffffffffffffffffffffffff80 0xce600000000000000000000000000 0xa2800000000000000000000000000 0x90000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h389
  · intro e0 bit; exact h390
  · intro e0 e1 bit; exact h391
private theorem h393 : ¬Fits 115 0x7ffffffffffffffffffffffffff80 0xce600000000000000000000000000 0xa2800000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h392
private theorem h394 : ¬Fits 115 0x7ffffffffffffffffffffffffff80 0xce600000000000000000000000000 0xa0000000000000000000000000000 0x92400000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x1cb23a7129b4ad51113c78a0c14dd1934c8d2231440e242c810b7263058954749213e388364a590b4263079d42590192630f342a7560d203858872708b03a7072b2a649182e38ca22a718111c205b13e61010565070b4e7071e544880d14807974a49216545c7116488b292ac8a0d1e7920b3c787883a845b51e305212e74fb84040487 0 (by decide +kernel) 115
private theorem h395 : ¬Fits 115 0x7ffffffffffffffffffffffffffc0 0xce600000000000000000000000000 0xa0000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h388
  · intro e0 bit; exact h393
  · intro e0 e1 bit; exact h394
private theorem h396 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xcddd9800000000000000000000000 0xa5000000000000000000000000000 0x900000000000000000000000000b4 := by
  exact walk_sound 106 _ _ _ _ 0x1c204a288b53c5d01a1e304ab32612893ed8a111671a222a94b282e3889f444ce352830f35226da9016384865e90a233a388184c58d9e2624f39283089f3e3d1302838ca21e615172460ea56c8498d 0 (by decide +kernel) 115
private theorem h397 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xcd980000000000000000000000000 0xa5a50000000000000000000000000 0x900000000000000000000000000b4 := by
  exact walk_sound 106 _ _ _ _ 0x325c6890e62747a07244a1b34491b3243830b3ce49aa4871ba3288508a1a2db9f24650981cbcf9936b0c101625ba12a8528b1278e953abcb091cdce9230c498e40d88b61a3c50c 0 (by decide +kernel) 115
private theorem h398 : ¬Fits 115 0x7affffffffffffffffffffffffe40 0xcd980000000000000000000000000 0xa5000000000000000000000000000 0x909000000000000000000000000b4 := by
  exact walk_sound 106 _ _ _ _ 0x1c343e48334305111016a90165059790164c539424cb152e8dc8f0c3921b208d68f24346384848d173265a961839c9a3095b901a9d00d723c60a6868c12407c50d4ac9c94186cf163ae0cb9342c309 0 (by decide +kernel) 115
private theorem h399 : ¬Fits 115 0x7afffffffffffffffffffffffff40 0xcd980000000000000000000000000 0xa5000000000000000000000000000 0x900000000000000000000000000b4 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h396
  · intro e0 bit; exact h397
  · intro e0 e1 bit; exact h398
private theorem h400 : ¬Fits 115 0x7bfffffffffffffffffffffffff40 0xcd980000000000000000000000000 0xa5000000000000000000000000000 0x90000000000000000000000000024 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h399
private theorem h401 : ¬Fits 115 0x7bffffffffffffffffffffffffd40 0xcc660000000000000000000000000 0xa54a0000000000000000000000000 0x90000000000000000000000000024 := by
  exact walk_sound 107 _ _ _ _ 0xf0cd4da01e35a23209d1230c3071d6a8889c424862b2e64c2f2a40d21205d316221840a4a64b232478f9e2c212a34a8c425565088a6274b185e5c91f349ca0d30797211c3030b 0 (by decide +kernel) 115
private theorem h402 : ¬Fits 115 0x7bffffffffffffffffffffffffd40 0xcc000000000000000000000000000 0xa55aa500000000000000000000000 0x90000000000000000000000000024 := by
  exact walk_sound 107 _ _ _ _ 0x1b19287d08c249030f448841b48403242e5060d7088a206e3c62328b8b0f0ca5a9018ddc861c345154a611b72450d214a9909f5468a155a4cc1654e479c3e488203a809223c7c78a1a68ab8424510c426898d4834da31c91b141e1840b 0 (by decide +kernel) 115
private theorem h403 : ¬Fits 115 0x7bffffffffffffffffffffffffd40 0xcc000000000000000000000000000 0xa54a0000000000000000000000000 0x90480000000000000000000000024 := by
  exact walk_sound 107 _ _ _ _ 0x35444cb8c70a478e6a989a3343c80856809a61c91b1220355972c6cb902270c9642cc80d14b8d15407850d38689b370347865e58a2444392386e445216ebcb213e3040b 0 (by decide +kernel) 115
private theorem h404 : ¬Fits 115 0x7bfffffffffffffffffffffffff40 0xcc000000000000000000000000000 0xa54a0000000000000000000000000 0x90000000000000000000000000024 := by
  apply split (p:=9) (by decide)
  · intro bit; exact h401
  · intro e0 bit; exact h402
  · intro e0 e1 bit; exact h403
private theorem h405 : ¬Fits 115 0x7afffffffffffffffffffffffff00 0xcc0000000000000000000000000cc 0xa7940000000000000000000000000 0x91200000000000000000000000024 := by
  exact walk_sound 106 _ _ _ _ 0x336a6ca8b4c58ba31c3559a3088f0d1c9511e6a4098918e1ba3228111238dca8e16b8c16228c59b6a4c80c10d92944080596545c68e5a5cb1d6a587a16848708707471d72487a46a990b1345928d487890b282589e288d209208919246e4709189120c40cca8f1885333322c68a 0 (by decide +kernel) 115
private theorem h406 : ¬Fits 115 0x7afffffffffffffffffffffffff00 0xcc0000000000000000000000000cc 0xa5000000000000000000000000000 0x93648000000000000000000000024 := by
  exact walk_sound 106 _ _ _ _ 0x6a61ab96c50a9c3238935343d51a1a50b383e805113c807a56e5050c6c70a17385862542dca0e103dbb434586b93e50c392a307243260c17243502014511991c4440b70c8c131adce97446468c1e949974449098585c98d14a4c1742705124e909282e406202caca113ad4733203c58868d0b141a9c91540407216c8c9a32cdc98f18e131248d0b11327091670547206c31a8e2020589 0 (by decide +kernel) 115
private theorem h407 : ¬Fits 115 0x7afffffffffffffffffffffffff40 0xcc0000000000000000000000000cc 0xa5000000000000000000000000000 0x91200000000000000000000000024 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h405
  · intro e0 e1 bit; exact h406
private theorem h408 : ¬Fits 115 0x7bfffffffffffffffffffffffff40 0xcc000000000000000000000000000 0xa5000000000000000000000000000 0x91200000000000000000000000024 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h407
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h409 : ¬Fits 115 0x7bfffffffffffffffffffffffffc0 0xcc000000000000000000000000000 0xa5000000000000000000000000000 0x90000000000000000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h400
  · intro e0 bit; exact h404
  · intro e0 e1 bit; exact h408
private theorem h410 : ¬Fits 115 0x7ffffffffffffffffffffffffffc0 0xcc000000000000000000000000000 0xa5000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h409
private theorem h411 : ¬Fits 115 0x7b7fffffffffffffffffffffffe80 0xcfff3000000000000000000000000 0xa0000000000000000000000000168 0x94800000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x24dd0a21240d242291c11123d292368d11142e091016ccf133c807103a8859a685078d4c5cb2528690924acc90e201da1b328861e1c3d0201a71a0e202d01c2295a9016951b43e303895a58d246648aad48353103ecc8934c64d9f7080a0a 0 (by decide +kernel) 115
private theorem h412 : ¬Fits 115 0x7b7fffffffffffffffffffffffe80 0xcccc0000000000000000000000000 0xa0000000000000000000000000168 0x96d20000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x7298b961879b23222d3122e887a0686858d5678a1e36507933070dac263880a7290a1f3e388b83e5d294485480d14c91964451315183d11242608164a5dc0b1838487 0 (by decide +kernel) 115
private theorem h413 : ¬Fits 115 0x7b7fffffffffffffffffffffffec0 0xcccc0000000000000000000000000 0xa0000000000000000000000000168 0x94800000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h411
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h412
private theorem h414 : ¬Fits 115 0x7bffffffffffffffffffffffffec0 0xcccc0000000000000000000000000 0xa0000000000000000000000000028 0x94800000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h413
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h415 : ¬Fits 115 0x7b7fffffffffffffffffffffffe40 0xcc000000000000000000000000198 0xa1e14000000000000000000000028 0x94800000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x1b9d20dcc92288858e4a44c20208cc27284058c6c64a25403471e4450f9722383203c30f9b20190361c445895e64b2240406144c75316203919158689336ce0d15408448b26b4f103c94491686cb1a3a506a42490c0e12307b5666880e38790911ed9093428048d388c9211c88c1012185b54a50e1f242cfb52a7da91123860a 0 (by decide +kernel) 115
private theorem h416 : ¬Fits 115 0x7b7fffffffffffffffffffffffe40 0xcc000000000000000000000000198 0xa0a00000000000000000000000028 0x95a90000000000000000000000000 := by
  exact walk_sound 106 _ _ _ _ 0x6a78f166850e9b70c8c921eac994488890d0cdd1123c8091b726060e6c80923423461d3648d2a2a4058612d4f8e466c7133c847213640496425111922186a92a6110f48890b5223901d206da971a7cf1c1ae1b8e121858a 0 (by decide +kernel) 115
private theorem h417 : ¬Fits 115 0x7b7fffffffffffffffffffffffec0 0xcc000000000000000000000000198 0xa0a00000000000000000000000028 0x94800000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h415
  · intro e0 e1 bit; exact h416
private theorem h418 : ¬Fits 115 0x7bffffffffffffffffffffffffec0 0xcc000000000000000000000000000 0xa0a00000000000000000000000028 0x94800000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact h417
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h419 : ¬Fits 115 0x7bffffffffffffffffffffffffec0 0xcc000000000000000000000000000 0xa0000000000000000000000000028 0x94948000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x48494af2a61b1e2e649364e5141828cc48e226179532b4d942cc5a9b2c29493329470d4454c26424db9d2c71b101e1c6153c591934a7c623505871112d8e210e408211a8cd932244e9e2089a121c8cca72c38fb31cc878a12303256ac4c961aa4c17448c80e5a6cba7403c6a14c40c282e3c60a48409a22499196505c78c3c808925659c0d203848b 0 (by decide +kernel) 115
private theorem h420 : ¬Fits 115 0x7bfffffffffffffffffffffffffc0 0xcc000000000000000000000000000 0xa0000000000000000000000000028 0x94800000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h414
  · intro e0 bit; exact h418
  · intro e0 e1 bit; exact h419
private theorem h421 : ¬Fits 115 0x7ffffffffffffffffffffffffffc0 0xcc000000000000000000000000000 0xa0000000000000000000000000000 0x94800000000000000000000000000 := by
  apply split (p:=110) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h420
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h422 : ¬Fits 115 0x7ffffffffffffffffffffffffffe0 0xcc000000000000000000000000000 0xa0000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h395
  · intro e0 bit; exact h410
  · intro e0 e1 bit; exact h421
private theorem h423 : ¬Fits 115 0x7dffffffffffffffffffffffffe20 0xc3c78600000000000000000000000 0xaa000000000000000000000000000 0x90000000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x7982026e11114294885169511658508a52c9cb8e0a30da2248cf361e2c51f6848a262ad860b1c25422269491d38414b920245b43e55237242d31e266c7382030522422d2a31614d9d1e24f991639c0f1480fa52485b8f2264fa6728080d 0 (by decide +kernel) 115
private theorem h424 : ¬Fits 115 0x7dffffffffffffffffffffffffe20 0xc3860000000000000000000000000 0xaaaa0000000000000000000000000 0x90000000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x68a08171a88699404873440551904c6c60e1490c96463921c70507a13c5d239264048b40cd0103e7c88f3e7521446e49101428e232684fb52441217584c6975255c8c1c2c485 0 (by decide +kernel) 115
private theorem h425 : ¬Fits 115 0x7dffffffffffffffffffffffffe20 0xc3860000000000000000000000000 0xaa000000000000000000000000000 0x90900000000000000000000000048 := by
  exact walk_sound 107 _ _ _ _ 0x1c37344471f245d1111a94a16463cf9f404448c6c7caa43c3461c3a5538d6e3c6094e48d203a246a46c4478514c1c3022610891adcf1234e49911cd518e487098f228910546e07921a7530e42cca8a3c787906e3861b3a58f9360508352e1448b 0 (by decide +kernel) 115
private theorem h426 : ¬Fits 115 0x7dfffffffffffffffffffffffff20 0xc3860000000000000000000000000 0xaa000000000000000000000000000 0x90000000000000000000000000048 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h423
  · intro e0 bit; exact h424
  · intro e0 e1 bit; exact h425
private theorem h427 : ¬Fits 115 0x7cffffffffffffffffffffffffe20 0xc3c30000000000000000000000000 0xab540000000000000000000000000 0x900000000000000000000000000d8 := by
  exact walk_sound 106 _ _ _ _ 0x1cdd9a2263d5982ea0e0d1e2d61b2e79a14208528e46a8991143171c28c9194428050d467099f725450c428908e6e68b252cdc70c46e49391434589 0 (by decide +kernel) 115
private theorem h428 : ¬Fits 115 0x7cffffffffffffffffffffffffe20 0xc3000000000000000000000000000 0xabff5400000000000000000000000 0x900000000000000000000000000d8 := by
  exact walk_sound 106 _ _ _ _ 0xd0e1246909103c8c5a0483c2a05edc9091878f0f687c8332a3c49d34319b7203452828697252a613233a910b02e4c92a3050b146c8c8b7425919c1a245a040251a514950b6244060e 0 (by decide +kernel) 115
private theorem h429 : ¬Fits 115 0x7cffffffffffffffffffffffffe20 0xc3000000000000000000000000000 0xab540000000000000000000000000 0x909000000000000000000000000d8 := by
  exact walk_sound 106 _ _ _ _ 0x6acce910accb9546386b63e4d09620545b56e80c27468449e6c5068f18d4f926a80922463c6093c70921444429e62e078c1a9511452549a16e39b0f1860f1668d8d96341458a 0 (by decide +kernel) 115
private theorem h430 : ¬Fits 115 0x7cfffffffffffffffffffffffff20 0xc3000000000000000000000000000 0xab540000000000000000000000000 0x900000000000000000000000000d8 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h427
  · intro e0 bit; exact h428
  · intro e0 e1 bit; exact h429
private theorem h431 : ¬Fits 115 0x7dfffffffffffffffffffffffff20 0xc3000000000000000000000000000 0xab540000000000000000000000000 0x90000000000000000000000000048 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h430
private theorem h432 : ¬Fits 115 0x7cfffffffffffffffffffffffff00 0xc7180000000000000000000000000 0xaa0000000000000000000000000aa 0x91200000000000000000000000048 := by
  exact walk_sound 106 _ _ _ _ 0x18b76e8498b6c649a52429aa32890ca82c3878c4ad8aa12470d96445498b188128c42e470a2ad8a391c4068942d481b626920a68e108e16d520f467880e18d4f103e987912e8091f684870b5e80ca4384061d3e411b6243c5896290a1e463c8a2485d896284149634944a42c8cb8d1cd4f9442785894ad890e48952363c3c508 0 (by decide +kernel) 115
private theorem h433 : ¬Fits 115 0x7cffffffffffffffffffffffffe00 0xc3c30000000000000000000000000 0xaa0000000000000000000000000aa 0x95a9000000000000000000000004a := by
  exact walk_sound 105 _ _ _ _ 0x1c3748446ad2c5cab82e40635385929e1a3119c4a58a0b14a0a9842513a436a4b111868b953ad898e46d47341e34589 0 (by decide +kernel) 115
private theorem h434 : ¬Fits 115 0x7cffffffffffffffffffffffffe00 0xc3000000000000000000000000000 0xaaaa00000000000000000000000aa 0x95a9000000000000000000000004a := by
  exact walk_sound 105 _ _ _ _ 0x356e7888e5a64a2546486b346492104a8cba72c447095c70b232e9ca0d248910a2cc0a893ecc933183c70b 0 (by decide +kernel) 115
private theorem h435 : ¬Fits 115 0x7cffffffffffffffffffffffffe00 0xc3000000000000000000000000000 0xaa0000000000000000000000000aa 0x95bda90000000000000000000004a := by
  exact walk_sound 105 _ _ _ _ 0xd51a542ccd173e7c50d3c6099b5e5c50b6a8481c384071270d509214d8d943c8498b18cd1183ebc8961ce1b9e223589c2675c911a317192c54c971a846372638589 0 (by decide +kernel) 115
private theorem h436 : ¬Fits 115 0x7cfffffffffffffffffffffffff00 0xc3000000000000000000000000000 0xaa0000000000000000000000000aa 0x95a9000000000000000000000004a := by
  apply split (p:=8) (by decide)
  · intro bit; exact h433
  · intro e0 bit; exact h434
  · intro e0 e1 bit; exact h435
private theorem h437 : ¬Fits 115 0x7cfffffffffffffffffffffffff20 0xc3000000000000000000000000000 0xaa0000000000000000000000000aa 0x91200000000000000000000000048 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h432
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h436
private theorem h438 : ¬Fits 115 0x7dfffffffffffffffffffffffff20 0xc3000000000000000000000000000 0xaa000000000000000000000000000 0x91200000000000000000000000048 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h437
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h439 : ¬Fits 115 0x7dfffffffffffffffffffffffffa0 0xc3000000000000000000000000000 0xaa000000000000000000000000000 0x90000000000000000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h426
  · intro e0 bit; exact h431
  · intro e0 e1 bit; exact h438
private theorem h440 : ¬Fits 115 0x7ffffffffffffffffffffffffffa0 0xc3000000000000000000000000000 0xaa000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h439
private theorem h441 : ¬Fits 115 0x7f7ffffffffffffffffffffffff00 0xc78c0000000000000000000000000 0xaaa80000000000000000000000000 0x90000000000000000000000000120 := by
  exact walk_sound 107 _ _ _ _ 0x6cd549d2420b95708c78c3cd511036e4c0f1ac51143e6cd0d4284420584880e14ace93487ca12426cc23724468b3478b2344d488b4495b914c814a31028609 0 (by decide +kernel) 115
private theorem h442 : ¬Fits 115 0x7f7ffffffffffffffffffffffff00 0xc1800000000000000000000000000 0xaffd4000000000000000000000000 0x90000000000000000000000000120 := by
  exact walk_sound 107 _ _ _ _ 0x19192c9891e444cb32283859d4845110362c49a6455ab6123c61b6e71b9f3a60d3746495942a8478a686c823443d11b685848b1aa8d8f6864a903a608a4167d91a1435290328d21144806945060709444521c1a75c911c28608 0 (by decide +kernel) 115
private theorem h443 : ¬Fits 115 0x7f7ffffffffffffffffffffffff20 0xc1800000000000000000000000000 0xaaa80000000000000000000000000 0x90000000000000000000000000120 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h441
  · intro e0 bit; exact h442
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h444 : ¬Fits 115 0x7ffffffffffffffffffffffffff20 0xc1800000000000000000000000000 0xaaa80000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=107) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h443
private theorem h445 : ¬Fits 115 0x7ffffffffffffffffffffffffff20 0xc0000000000000000000000000000 0xabfd5000000000000000000000000 0x90000000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x509b4368492348293b3322c8343a48fa328253174a5868a38e08a958715381e2c71e2c5ce165c5cd0f5c8929b3a816ad2a655972858c153cb4e1f4e54b9f2c35ba4247dc91262541e2880e9026810113ab4b101284f9f1e78f0e0a59618344db0e202050c 0 (by decide +kernel) 115
private theorem h446 : ¬Fits 115 0x7ffffffffffffffffffffffffff20 0xc0000000000000000000000000000 0xaaa80000000000000000000000000 0x91200000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x203edd7a526c57a1203842a708888a4854c1044352155c5850f1881a2024714143ec8a0a1c811a11c74eb7243c60b3eccf923c8081d3a5458e3e847a638dc990189c9184634f312a392295664e1e6ed989a223198e2c905a23e2c40d628091f3e2c69f3a8c8a46c585880a3c509 0 (by decide +kernel) 115
private theorem h447 : ¬Fits 115 0x7ffffffffffffffffffffffffffa0 0xc0000000000000000000000000000 0xaaa80000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h444
  · intro e0 bit; exact h445
  · intro e0 e1 bit; exact h446
private theorem h448 : ¬Fits 115 0x7dfffffffffffffffffffffffff80 0xc0000000000000000000000000060 0xaf500000000000000000000000000 0x92400000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0x14a35a50b9e4e7ca9e423898b5674998305c89d3c48c1828446093ce11143e74924208cb8c123d0a5423d11f724480d14b4e92346cc90688caa21c7080d14c4e95447080d40dc8246c4470b2e98aa668409a850e0a9e40d591b283101d1a9038f4474e8e446869c585038f1644488 0 (by decide +kernel) 115
private theorem h449 : ¬Fits 115 0x7dffffffffffffffffffffffffe80 0xc0c00000000000000000000000060 0xaa000000000000000000000000000 0x96d20000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x354c890313e54ea11435c1f267dc14142d2172c8c6a538b890c1c41a983c2c719443521b1a2c7aa305d2231e990b622386096e8871818d4f121ae0f0c407ca8d14a4a15446c88e346ca9e4c5469016dd28d427898c367869c545c78a5c7099e3c3513322319182c8d9381a7dc8c142c487 0 (by decide +kernel) 115
private theorem h450 : ¬Fits 115 0x7dffffffffffffffffffffffffe80 0xc0000000000000000000000000060 0xaaaa0000000000000000000000000 0x96d20000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x42d148f2e38eb646485b33a48fb12e406aa3658a983840d9b266d59422384ae3c50b173a418183479694223191f348472134446226454a233081a0b1c34507 0 (by decide +kernel) 115
private theorem h451 : ¬Fits 115 0x7dffffffffffffffffffffffffe80 0xc0000000000000000000000000060 0xaa000000000000000000000000000 0x96d6d200000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x192cb18b66e6ccae2460b182e48a9a3adcf123e7ca9036889a55e5490c68d49951cd8e9216d901650d881318d4e144c48c1d245d516222db232481c9116a1c92141c48d 0 (by decide +kernel) 115
private theorem h452 : ¬Fits 115 0x7dfffffffffffffffffffffffff80 0xc0000000000000000000000000060 0xaa000000000000000000000000000 0x96d20000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h449
  · intro e0 bit; exact h450
  · intro e0 e1 bit; exact h451
private theorem h453 : ¬Fits 115 0x7dfffffffffffffffffffffffffa0 0xc0000000000000000000000000060 0xaa000000000000000000000000000 0x92400000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h448
  · intro e0 e1 bit; exact h452
private theorem h454 : ¬Fits 115 0x7ffffffffffffffffffffffffffa0 0xc0000000000000000000000000000 0xaa000000000000000000000000000 0x92400000000000000000000000000 := by
  apply split (p:=109) (by decide)
  · intro bit; exact h453
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h455 : ¬Fits 115 0x7ffffffffffffffffffffffffffe0 0xc0000000000000000000000000000 0xaa000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h440
  · intro e0 bit; exact h447
  · intro e0 e1 bit; exact h454
private theorem h456 : ¬Fits 115 0x7efffffffffffffffffffffffff00 0xc79e3000000000000000000000000 0xa00000000000000000000000000a0 0x99000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x266e9d2113c909975a5471034909253e3c61a36550a9244068918e4da01239a9b226db911c3d81b267100e1891b121e2991e228118c14492b2723c81c3e48fb428390ab7231a2e703450910acb9b3eb8c144e94aa320844372444eb736a55944e64b0b 0 (by decide +kernel) 115
private theorem h457 : ¬Fits 115 0x7efffffffffffffffffffffffff00 0xc78c0000000000000000000000000 0xa28000000000000000000000000a2 0x99000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0xd462f3e48e9b1e6d99360ddb202035a202668e961a29aa61c9108d1e7108d36d8a121431a384e49222269cc1218812903ed490a3ad87b6202c6897090936404919f263051a4438e9f1424f39243c5b53c44b9d30490a12671a11243168f305d614228d2372228e9f1479b101675b911e65b9438dc9b43430688 0 (by decide +kernel) 115
private theorem h458 : ¬Fits 115 0x7efffffffffffffffffffffffff00 0xc78c0000000000000000000000000 0xa00000000000000000000000000a0 0x9b640000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x1e56e1c1c20dd110184991a728ca2b285d28c1028f384841223482051d4c3cea82c4060d26d9315486d4951e3921e1e7971518c8b9636c080e44e49a25051c09102868b 0 (by decide +kernel) 115
private theorem h459 : ¬Fits 115 0x7efffffffffffffffffffffffff40 0xc78c0000000000000000000000000 0xa00000000000000000000000000a0 0x99000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h456
  · intro e0 bit; exact h457
  · intro e0 e1 bit; exact h458
private theorem h460 : ¬Fits 115 0x7efffffffffffffffffffffffff40 0xc1800000000000000000000000000 0xa00000000000000000000000000a0 0x9dc80000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xdcb173e8d21e6c910906484c1c384850e6a68ba1482c821402d09328385094860b9b42512164a6090d1ee561c2235bb94e4062c2e64f9f2048731425929d263cc1f2e71a98147db921c245864cd9c201838b20407ca904030da0244921052606094a7c524544880b1ab8e1644708933c7cb1e704c78b6e689932c5c5a36e586b13e8c92262e490a4c88aa5284109732a918a1824308 0 (by decide +kernel) 115
private theorem h461 : ¬Fits 115 0x7efffffffffffffffffffffffff60 0xc1800000000000000000000000000 0xa00000000000000000000000000a0 0x99000000000000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h459
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h460
private theorem h462 : ¬Fits 115 0x7ffffffffffffffffffffffffff60 0xc1800000000000000000000000000 0xa0000000000000000000000000000 0x99000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h461
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h463 : ¬Fits 115 0x7effffffffffffffffffffffffe20 0xc0c000000000000000000000000c0 0xa3c50000000000000000000000000 0x99000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x4834d211879a9528958a270d4c9a38d8f123c8c80b445141722307356e6500d1ed11144678f8a1839aa01a718961e951b9704470b128d9b272d4e1516d90903a7470b1ad91933c7870c386cb20685070b129cb9848747103458a98685c80c407ca236e4449a6449b0f182c505 0 (by decide +kernel) 115
private theorem h464 : ¬Fits 115 0x7effffffffffffffffffffffffe20 0xc00000000000000000000000000c0 0xa3e7c500000000000000000000000 0x99000000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0xb12912c90a264c34da6284881e6c69229367999e22750251240a3232787b54058534524cfa522910110a245b64250fa220250212084f90121501e2485a94202860e 0 (by decide +kernel) 115
private theorem h465 : ¬Fits 115 0x7effffffffffffffffffffffffe20 0xc00000000000000000000000000c0 0xa3c50000000000000000000000000 0x99990000000000000000000000000 := by
  exact walk_sound 107 _ _ _ _ 0x1f6a889191ad919118c90943ee4a101ea8a1a2e9cd1546d89984c546b6163078e 0 (by decide +kernel) 115
private theorem h466 : ¬Fits 115 0x7efffffffffffffffffffffffff20 0xc00000000000000000000000000c0 0xa3c50000000000000000000000000 0x99000000000000000000000000000 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h463
  · intro e0 bit; exact h464
  · intro e0 e1 bit; exact h465
private theorem h467 : ¬Fits 115 0x7efffffffffffffffffffffffff20 0xc00000000000000000000000000c0 0xa1400000000000000000000000000 0x9b640000000000000000000000000 := by
  exact walk_sound 108 _ _ _ _ 0xa14192a7901942411132e498b432505a1488468f68789955464a0a2249ba322690152ec0a0e1eaca94408060f447da9420284a66ae0e9620b8b9438c49111c64f904c7460b2a9902d2a4470a606c9a51c84aa92c4879d4238fb0282cfae2ad4ea96cbcd961a80e0f1828488 0 (by decide +kernel) 115
private theorem h468 : ¬Fits 115 0x7efffffffffffffffffffffffff60 0xc00000000000000000000000000c0 0xa1400000000000000000000000000 0x99000000000000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h466
  · intro e0 e1 bit; exact h467
private theorem h469 : ¬Fits 115 0x7ffffffffffffffffffffffffff60 0xc0000000000000000000000000000 0xa1400000000000000000000000000 0x99000000000000000000000000000 := by
  apply split (p:=108) (by decide)
  · intro bit; exact h468
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h470 : ¬Fits 115 0x7fffffffffffffffffffffffffb60 0xc0300000000000000000000000000 0xa0000000000000000000000000000 0x99320000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x6abcd9d4a70cb54c519a3407c81112d4f944c688933e6c91d40d0811122da9e268110e20711904c85991242d69c1e8889b605c8252c90c113edc8a06c488242edc705182c488 0 (by decide +kernel) 115
private theorem h471 : ¬Fits 115 0x7fffffffffffffffffffffffffb60 0xc0000000000000000000000000000 0xa0280000000000000000000000000 0x99320000000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x2072899a72e947195a80ba5425468c5a64ba546590a21a98e351e3860b3ed0f953e59a95287d3924a748082a8ca342630d9e1e59594207d80f48e06a8383c7343e3d1361e40db522ddc0e1a18589 0 (by decide +kernel) 115
private theorem h472 : ¬Fits 115 0x7fffffffffffffffffffffffffb60 0xc0000000000000000000000000000 0xa0000000000000000000000000000 0x99364c80000000000000000000000 := by
  exact walk_sound 109 _ _ _ _ 0x22d532a5658f1216d8f3240b8f1b3279b1d3ed0c972c7d5953ea940f5c9d32d3058baf0cdda95267d62b68e13a526552a4724c914 0 (by decide +kernel) 115
private theorem h473 : ¬Fits 115 0x7ffffffffffffffffffffffffff60 0xc0000000000000000000000000000 0xa0000000000000000000000000000 0x99320000000000000000000000000 := by
  apply split (p:=10) (by decide)
  · intro bit; exact h470
  · intro e0 bit; exact h471
  · intro e0 e1 bit; exact h472
private theorem h474 : ¬Fits 115 0x7ffffffffffffffffffffffffffe0 0xc0000000000000000000000000000 0xa0000000000000000000000000000 0x99000000000000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h462
  · intro e0 bit; exact h469
  · intro e0 e1 bit; exact h473
private theorem h475 : ¬Fits 115 0x7fffffffffffffffffffffffffff0 0xc0000000000000000000000000000 0xa0000000000000000000000000000 0x90000000000000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h422
  · intro e0 bit; exact h455
  · intro e0 e1 bit; exact h474
private theorem h476 : ¬Fits 115 0x7fffffffffffffffffffffffffff8 0xc0000000000000000000000000000 0xa0000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h302
  · intro e0 bit; exact h384
  · intro e0 e1 bit; exact h475
private theorem h477 : ¬Fits 115 0x7fffffffffffffffffffffffffffc 0xc0000000000000000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h187
  · intro e0 bit; exact h476
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h478 : ¬Fits 115 0x7fffffffffffffffffffffffffffe 0x80000000000000000000000000000 0x80000000000000000000000000000 0x80000000000000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h477
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 115 3 := initial h478
end KG115At115

namespace KB115
theorem forced_115 : ¬TargetSums.Avoidable 115 3 := KG115At115.result
end KB115


theorem TargetSums.composite_115 : TargetSums.composite_115.Statement := KB115.forced_115
