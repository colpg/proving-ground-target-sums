import TargetSums.Statements

namespace KS74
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
end KS74

namespace KS74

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

end KS74

namespace KS74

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
end KS74

namespace KG74At74
open KS74
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 74 0x3ffffffffffffffefb0 0x7fffffc000000000000 0x4000000000000000000 0x4000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x21424cf92441ca904874a121a48689243450d228c485085041f3828a874084f961e4c39414347123a2c896163458e403502424411090a108884650f9b403d023084c40e4070b9f464cb842620d8a4478d18 0 (by decide +kernel) 74
private theorem h1 : ¬Fits 74 0x3ffffffffffffffefb0 0x7ffc000000000000000 0x4004000000000000000 0x4000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x3468813244898f2634da02290a892a5479f0854e884250f111268a942c4498f1c14c15247078524709840e84915225ca09227899b2420511244090d20887073a54f10224029c307069e285c80f4844b92205481c2624f104020a24241cd1c2420f142a910960a38c101e146a11038d15384879e1c80e042a5050b 0 (by decide +kernel) 74
private theorem h2 : ¬Fits 74 0x3ffffffffffffffffb0 0x7ffc000000000000000 0x4000000000000000000 0x4000000000000000000 := by
  apply split (p:=12) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 74 0x3efffffffffffffff80 0x7fff800000000000000 0x4100000000000000000 0x4000000000000000040 := by
  exact walk_sound 67 _ _ _ _ 0x10213a8c911163cf931e4910a164d18b1a5498d286c88b0e550931a60992145ca1e1e392161474807205d01e262838a3460a90226089b1a2110e3238b9b2a5051e0e74b182e90422287ca883c3878e2020d24402cf0f1670d172e446221c409a010688884660d9a206908f30784074680909 0 (by decide +kernel) 74
private theorem h4 : ¬Fits 74 0x3efffffffffffffff80 0x7ff8000000000000000 0x4510000000000000000 0x4000000000000000040 := by
  exact walk_sound 67 _ _ _ _ 0x4c98826846143c3441c2824e182450a091c1c9a310510080e4ce8f2838b0e48405932c24ca01c209102a7c8872254788384881a3c5858a 0 (by decide +kernel) 74
private theorem h5 : ¬Fits 74 0x3efffffffffffffff80 0x7ff8000000000000000 0x4100000000000000000 0x4400000000000000044 := by
  exact walk_sound 67 _ _ _ _ 0x243e54a101e88b121a209161828d911a3cd901824a15126920f104ca89327c48c2458b14142d01124385932a2c5132828e9340285882850513442841a227c912182c99a203891632506892c38916103921014507122c28a241c209144860607 0 (by decide +kernel) 74
private theorem h6 : ¬Fits 74 0x3efffffffffffffff90 0x7ff8000000000000000 0x4100000000000000000 0x4000000000000000040 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 74 0x3efffffffffffffff90 0x7f00000000000000000 0x4308000000000000000 0x4000000000000000040 := by
  exact walk_sound 68 _ _ _ _ 0x24323070a1a40b0c1230919125d08c14210141e58515423c4151e4061244205090e4ca8e2e30c0f1c344a22a34f07267cd1b2a80a2546906893c91197228cb104848816206c708124080a287c60826604a3228499a4a343883054e102a68d8f28446904830392241c9a01c24e912e7090836551951e48ba21248c9d282820b 0 (by decide +kernel) 74
private theorem h8 : ¬Fits 74 0x3cfffffffffffffff80 0x7ff0000000000000000 0x4100000000000000020 0x4200000000000000042 := by
  exact walk_sound 66 _ _ _ _ 0x1a80f242890908283080b101c9121038f171c48a8d1058a8e243500c101c9873248f1b1e24f971c58a8f104ca8f28805903c30708425489a42405880e5890b2438c204444c8b1e348951858e901624f1a18551881a891942a90789346c8972c7070a 0 (by decide +kernel) 74
private theorem h9 : ¬Fits 74 0x3cfffffffffffffff80 0x7f00000000000000000 0x4510000000000000022 0x4200000000000000042 := by
  exact walk_sound 66 _ _ _ _ 0xea2463cb0b0e8c98d2c5c587104091a2620921103849e3c3099210348122675190163c7941640a0b1238d96204868e1040b8f3a406073c4c7123e3078f3e40a96424458a 0 (by decide +kernel) 74
private theorem h10 : ¬Fits 74 0x3cfffffffffffffff80 0x7f00000000000000000 0x4100000000000000020 0x4620000000000000046 := by
  exact walk_sound 66 _ _ _ _ 0x8a43e946921e45113142c9151c58b22101c6991a40b8e1420c161640d12101c61a2434b0f1a2c6111a6070b1420699184858f1454d12406cc91182038e1e88a8d2638b931a20da02e2cb911820917165ce8b181d19e265890d4840509 0 (by decide +kernel) 74
private theorem h11 : ¬Fits 74 0x3cfffffffffffffff90 0x7f00000000000000000 0x4100000000000000020 0x4200000000000000042 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h12 : ¬Fits 74 0x3efffffffffffffff90 0x7f00000000000000000 0x4100000000000000000 0x4200000000000000042 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h13 : ¬Fits 74 0x3efffffffffffffffb0 0x7f00000000000000000 0x4100000000000000000 0x4000000000000000040 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 74 0x3ffffffffffffffffb0 0x7f00000000000000000 0x4100000000000000000 0x4000000000000000000 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 74 0x3fffffffffffffffff0 0x7f00000000000000000 0x4000000000000000000 0x4000000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 74 0x37fffffffffffffff60 0x7fff000000000000000 0x4800000000000000000 0x4000000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x92026348151a28ba3485499530749900a54b8c28788862634c0a1c58d21184091a223d08c3a504883824d941a790143a54e11266ca09309050c346099542347122e351a40a4108f1a7cf132e747950a61199144431e1c6cb0b 0 (by decide +kernel) 74
private theorem h17 : ¬Fits 74 0x377ffffffffffffff20 0x7ffe000000000000000 0x4890000000000000000 0x4000000000000000088 := by
  exact walk_sound 66 _ _ _ _ 0xa961660e1e2278a0d2c5088e0a2c8a01c40b193889285125898f1e6cb23246460a 0 (by decide +kernel) 74
private theorem h18 : ¬Fits 74 0x377ffffffffffffff20 0x7f80000000000000000 0x49b2400000000000000 0x4000000000000000088 := by
  exact walk_sound 66 _ _ _ _ 0x11161e54a10164cb8b289058a1028c8e227c80c2c88b111014b951050a080a4d10b441451f2c58a983c94f8f243092326349964034809 0 (by decide +kernel) 74
private theorem h19 : ¬Fits 74 0x377ffffffffffffff20 0x7f80000000000000000 0x4890000000000000000 0x410000000000000008a := by
  exact walk_sound 66 _ _ _ _ 0x3e7d225303ce9622290991450d90185d20c1288590266490d2684694422c48a125861d1e245992c2502116284212e24c951430a201a8858e2c48f8f1a24a232e40c8d225c90e12291911e6088d145cc11323c609109490c2050f9418506911c2c911124c78b104c7961a5c9193030505 0 (by decide +kernel) 74
private theorem h20 : ¬Fits 74 0x377ffffffffffffff60 0x7f80000000000000000 0x4890000000000000000 0x4000000000000000088 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits 74 0x37fffffffffffffff60 0x7f80000000000000000 0x4890000000000000000 0x4000000000000000008 := by
  apply split (p:=67) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 74 0x377ffffffffffffff20 0x7ffe000000000000000 0x4800000000000000090 0x4080000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x60a21245468c244c8133248e96182472144545973228b1a202469c2238da31430891164518e12489a3343441b3624917184920f10349112428b94288c80e2664e122e58585 0 (by decide +kernel) 74
private theorem h23 : ¬Fits 74 0x377ffffffffffffff20 0x7f80000000000000000 0x4920000000000000092 0x4080000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0xf17284c50f46606941e30508244868f24284144034623142cf121e50c08145c79640406092a54d13282d18a2a546953e3450a46385892a5c6153e386953e491a128286a42238a162024c921c90b8f305920e12207a51488fa42e545951c2881f162060f223899f1434890144118b1054a1f3030485 0 (by decide +kernel) 74
private theorem h24 : ¬Fits 74 0x377ffffffffffffff20 0x7f80000000000000000 0x4800000000000000090 0x4182000000000000008 := by
  exact walk_sound 66 _ _ _ _ 0x101b4644d912080b8b366c88e284470d3c50614264059422388113c305882a80990287070b3a4468a 0 (by decide +kernel) 74
private theorem h25 : ¬Fits 74 0x377ffffffffffffff60 0x7f80000000000000000 0x4800000000000000090 0x4080000000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h22
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h24
private theorem h26 : ¬Fits 74 0x37fffffffffffffff60 0x7f80000000000000000 0x4800000000000000000 0x4080000000000000008 := by
  apply split (p:=67) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h27 : ¬Fits 74 0x37fffffffffffffffe0 0x7f80000000000000000 0x4800000000000000000 0x4000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 74 0x377ffffffffffffff40 0x7bf7800000000000000 0x4c80000000000000000 0x4000000000000000088 := by
  exact walk_sound 66 _ _ _ _ 0xe94184d2101444b0c249060b108d0961858d241434c152630588223080d3e9078936447904834510204499e143448a32389a42220a1d2268fa41024996364c8122a3ce1b2860606 0 (by decide +kernel) 74
private theorem h29 : ¬Fits 74 0x377ffffffffffffff40 0x78f0000000000000000 0x4ee4000000000000000 0x4000000000000000088 := by
  exact walk_sound 66 _ _ _ _ 0x133e38aa3303d1952420991168ca941034e0f226089a4820609 0 (by decide +kernel) 74
private theorem h30 : ¬Fits 74 0x377ffffffffffffff40 0x78f0000000000000000 0x4c80000000000000000 0x420000000000000008c := by
  exact walk_sound 66 _ _ _ _ 0x447090d2e252161e2cf931a4c98e1278a0b267c68c1034813165920e1250b0d308860b1018e0c2054413423459a1e4461246889161638f961c552081824c922a30a0e482458646247180c5d20b1040896484c68a 0 (by decide +kernel) 74
private theorem h31 : ¬Fits 74 0x377ffffffffffffff60 0x78f0000000000000000 0x4c80000000000000000 0x4000000000000000088 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 74 0x37fffffffffffffff60 0x78f0000000000000000 0x4c80000000000000000 0x4000000000000000008 := by
  apply split (p:=67) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 74 0x37fffffffffffffff60 0x7800000000000000000 0x4c99000000000000000 0x4000000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x4449023484cd921040d123470908124ca0f245c9883484917422048a464d1a2243919f0a24f92443cc9c3e58aa342904883c60699486051c48904051e848102614ca3267511b483070b 0 (by decide +kernel) 74
private theorem h34 : ¬Fits 74 0x37fffffffffffffff60 0x7800000000000000000 0x4c80000000000000000 0x4080000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0xc234a8ca202a28a091e40a0d2848809424c71524404951c3c923142440b2088b0a248c78b2e54413248448a2e7868c0c8d017445050c2e3c9161620a96145918c165d21f1659190268450818245112e34a101e209a330591181a4d08d1c2c305 0 (by decide +kernel) 74
private theorem h35 : ¬Fits 74 0x37fffffffffffffffe0 0x7800000000000000000 0x4c80000000000000000 0x4000000000000000008 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h36 : ¬Fits 74 0x37ffffffffffffffec0 0x7bfbc00000000000000 0x4800000000000000000 0x4400000000000000008 := by
  exact walk_sound 67 _ _ _ _ 0x324880f2c308952454d0e0e2d01516486971e246122c309a41a2431734588112890a8a 0 (by decide +kernel) 74
private theorem h37 : ¬Fits 74 0x37ffffffffffffffec0 0x7bc0000000000000000 0x4848000000000000000 0x4400000000000000008 := by
  exact walk_sound 67 _ _ _ _ 0x44445a324304a02a38d1e182c5201c40d121230c211c48f0b122831f2e389901618a214a344940c8c5a54250a891a7888e2090609288120e0c291092c4ca091650989407858a2e407973024a0e48345182a70b0a2e588972a2c307 0 (by decide +kernel) 74
private theorem h38 : ¬Fits 74 0x37ffffffffffffffec0 0x7bc0000000000000000 0x4800000000000000000 0x4444000000000000008 := by
  exact walk_sound 67 _ _ _ _ 0x351a01c3cc103c54698143c80b323c48a0c50c8a267c8091844d9e4a8480e149478e2a8078b127ca8e2a4850c2448590442c513443449d2c38b92162888f3a4100a18243124254715202c89e1c283102a34d1b3e30487 0 (by decide +kernel) 74
private theorem h39 : ¬Fits 74 0x37fffffffffffffffc0 0x7bc0000000000000000 0x4800000000000000000 0x4400000000000000008 := by
  apply split (p:=8) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 74 0x37fffffffffffffffc0 0x7800000000000000000 0x4a40000000000000000 0x4400000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x8c99b408c88c223c8093e5c68e444460a1c84493185891c1a24506227c98e28505062a40794402830b0e3cc0e30645231630b972c58d1c2a2cc900e28b940c54f0c0e2469e3a90f941e288981e60f0d142c698184c60d164cb12242d00f141cba348545161a48b0c0e54a8e2a5920a0e2cf19184c8890e6c3a31828d0f22589a3141c61a2424b23222c308 0 (by decide +kernel) 74
private theorem h41 : ¬Fits 74 0x37fffffffffffffffc0 0x7800000000000000000 0x4800000000000000000 0x4620000000000000008 := by
  exact walk_sound 68 _ _ _ _ 0x8cd192e80e0e325478b3290a0a3050389188499216349931628d901e44a0f14605a3181c49f48505932a4478a2e24915164cb241630388226109d282c89416284a4465069324309181c245084644715145d123182ca91303c59b30844880e491254248615108ca0a1a7cc8c284c8881450a8c444490a101ca112048e0e1e2cb8b244c694409068842646914830412462c8a21a8860a24405932028a9e1a210241c1c486 0 (by decide +kernel) 74
private theorem h42 : ¬Fits 74 0x37fffffffffffffffe0 0x7800000000000000000 0x4800000000000000000 0x4400000000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 74 0x37ffffffffffffffff0 0x7800000000000000000 0x4800000000000000000 0x4000000000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 74 0x3fffffffffffffffff0 0x7800000000000000000 0x4800000000000000000 0x4000000000000000000 := by
  apply split (p:=71) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 74 0x3fffffffffffffffff8 0x7800000000000000000 0x4000000000000000000 0x4000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h46 : ¬Fits 74 0x3ffffffffffffffffc0 0x6ff6000000000000000 0x5000000000000000000 0x4000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x78a9a444068b205870c2c3891838488062648391424c49d46607982e6508d2830c192c2c40d3c710891040e103890f181c60b08308468b1c485902c4848f2e34f120c80a913e4c4922a904942e54f130e30615228c82416547a12254d87428891818850183c410163420c8b0e7d22310644a13e80a0a 0 (by decide +kernel) 74
private theorem h47 : ¬Fits 74 0x3ffffffffffffffffc0 0x6ec0000000000000000 0x5280000000000000000 0x4000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0xe171a50b901454a0f208058a128ca0e303c68b325cc2218384862c40698422859b424d1132430706388c78a465481a1844a961c24d991a6118c166098e2e7870c12210141a5088a1850a8f287c70c1260a952048889247c50c2648f9a1a18c121e4c9111858a1f1a3c517243cf911c44b17442c3123e50c163e34407 0 (by decide +kernel) 74
private theorem h48 : ¬Fits 74 0x3ffffffffffffffffc0 0x6ec0000000000000000 0x5000000000000000000 0x4200000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x3108f2e34c113e4c60c2c4052124286a226303a1342869f223059b2c3909622248a32644f153a7d1a54834586226d125425070b225060a2054791423c50b222859c2630320203c8121e28b22164cf930c30b201e7118c12408951c54f8e18504a41a3d11f4640b0e1890a09286c88c1470a8e30248941e30c122e8c78e283c8a0226d28c141d0131450a120e68b9e3a4070934546102a18514263089e328030d287cc1b3858588 0 (by decide +kernel) 74
private theorem h49 : ¬Fits 74 0x3ffffffffffffffffe0 0x6ec0000000000000000 0x5000000000000000000 0x4000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 74 0x3bfffffffffffffffa0 0x6db0000000000000000 0x5500000000000000000 0x4000000000000000010 := by
  exact walk_sound 68 _ _ _ _ 0x8a13a8d1911e50a8b1478c0e2830f0e16290981448f0e1624b0e1e50f0b127051a223ca201a2c89644305082684b0f324451a443448b44586164230716225c6142835024388c8080a54b8f307478c4658612243028830806202e40c1a223510f16285233a5099a4420b9b422868932448162828415443849c2828a242060f993a4c4852a38f9d3c34c211a44f0c3c40b0c4448587 0 (by decide +kernel) 74
private theorem h51 : ¬Fits 74 0x3bfffffffffffffffa0 0x6c00000000000000000 0x5554000000000000000 0x4000000000000000010 := by
  exact walk_sound 68 _ _ _ _ 0x5a12a309941c24b8d2060517128c50c0e6088e1e60709228c70c2254620444ca0b201c28f302cc8f1a24c191e7c68c124cd922444b0e4070f234444e852e8d114206080b0a491131660a122828496488c5100a7d10a0e5498b284d01f1424608 0 (by decide +kernel) 74
private theorem h52 : ¬Fits 74 0x3afffffffffffffff80 0x6c0000000000000006c 0x57a8000000000000000 0x4100000000000000010 := by
  exact walk_sound 66 _ _ _ _ 0x194438a0d2828e161c4d28e1420c911c5451346346201e28b13146481d1a205891244b0d26907082a847a33c90c081a785903024b092c4840a188cb0c2a2481b4a64fa42824a0c145488d443881240304142220c1f1a24587 0 (by decide +kernel) 74
private theorem h53 : ¬Fits 74 0x3afffffffffffffff80 0x6c0000000000000006c 0x5500000000000000000 0x4308000000000000010 := by
  exact walk_sound 66 _ _ _ _ 0x3094824466868f342d0121c889921030b901e4c90e10450901c687881480b8d264880b48607913c405081289097185069524305152830aa51a24615482c5081e850232a7890d104ca8d2a84608165090e3034b9e222c487 0 (by decide +kernel) 74
private theorem h54 : ¬Fits 74 0x3afffffffffffffffa0 0x6c0000000000000006c 0x5500000000000000000 0x4100000000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 74 0x3bfffffffffffffffa0 0x6c00000000000000000 0x5500000000000000000 0x4100000000000000010 := by
  apply split (p:=68) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h56 : ¬Fits 74 0x3bfffffffffffffffe0 0x6c00000000000000000 0x5500000000000000000 0x4000000000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h55
private theorem h57 : ¬Fits 74 0x3ffffffffffffffffe0 0x6c00000000000000000 0x5500000000000000000 0x4000000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 74 0x3bfffffffffffffff80 0x6ffd800000000000000 0x5000000000000000014 0x4400000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0xf121c6891018707142c6870c10592181c4120e3070f081870c1824392101890a0a 0 (by decide +kernel) 74
private theorem h59 : ¬Fits 74 0x3bfffffffffffffff80 0x6f60000000000000000 0x5140000000000000014 0x4400000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x7d0911660d991a2c48b2260f0b1250e243890a0c3050914343880a364c69244287111e30b1e1a2c397164521818607992234398147880c28405204438488 0 (by decide +kernel) 74
private theorem h60 : ¬Fits 74 0x3bfffffffffffffff80 0x6f60000000000000000 0x5000000000000000014 0x4510000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x13488c99c4a8cb8c1a547881e4870b364468c322ca0f2e445880e8cf961e585a2283c88c242c392364058a46447924844694483101e141d0921a54ea418287123650e8a161c41c243091c1840a141834a9e3e28409 0 (by decide +kernel) 74
private theorem h61 : ¬Fits 74 0x3bfffffffffffffffc0 0x6f60000000000000000 0x5000000000000000014 0x4400000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 74 0x3bfffffffffffffff40 0x6cd8000000000000000 0x5280000000000000014 0x4400000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0xf214a4d1921625192184908b12290141a5078b1264a10127c78a10590172a28b15485450b32389961890497488850b1078c0b283458c2c3c51842345882e4070d282cb184830513283ca974848486 0 (by decide +kernel) 74
private theorem h63 : ¬Fits 74 0x3bfffffffffffffff40 0x6c00000000000000000 0x52a5000000000000014 0x4400000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x24445c68c282cb0c162831524289912c8460b1260b160c5100c1a3c9a3204ca222230b140c3449e205c5952e2c612223499e1c30488 0 (by decide +kernel) 74
private theorem h64 : ¬Fits 74 0x3bfffffffffffffff40 0x6c00000000000000000 0x5280000000000000014 0x4488000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x11962230fa42c2c8151a40b0b1e448143c30409464cb891c5490c266888910288a44494b0b26447133c3848a484c79448344944a38aa01628406 0 (by decide +kernel) 74
private theorem h65 : ¬Fits 74 0x3bfffffffffffffffc0 0x6c00000000000000000 0x5280000000000000014 0x4400000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 74 0x3bfffffffffffffffc0 0x6c00000000000000000 0x5000000000000000014 0x4620000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x8932a5c80f3864d8a4840696266450c167480f247480c1c8ca0b225090f14545122e54695148870710645902a34893185918b141cc0e30405a33078f15162ca8e142031f2c349951620a13224ce0e1828f961e5510a167cb0e287c68b2c7d10b3c7c30a305891f18285a01e20389 0 (by decide +kernel) 74
private theorem h67 : ¬Fits 74 0x3bfffffffffffffffe0 0x6c00000000000000000 0x5000000000000000014 0x4400000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 74 0x3ffffffffffffffffe0 0x6c00000000000000000 0x5000000000000000000 0x4400000000000000000 := by
  apply split (p:=70) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h69 : ¬Fits 74 0x3fffffffffffffffff0 0x6c00000000000000000 0x5000000000000000000 0x4000000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 74 0x3dfffffffffffffff90 0x638c000000000000000 0x5a00000000000000000 0x4000000000000000020 := by
  exact walk_sound 68 _ _ _ _ 0x84b0c425468a2a586993e345092830d0e1e6928d462c488444c615424441244345a2243c9932021196462c6162e485901e449a21620f9e4290689088d0961620a212e2cc152628497283c413205098b2c4cf8a1230f1e2664c911c6d1921e791211220c9926486231a38a983e304a4424cb9a3e38587 0 (by decide +kernel) 74
private theorem h71 : ¬Fits 74 0x3dfffffffffffffff90 0x6300000000000000000 0x5b68000000000000000 0x4000000000000000020 := by
  exact walk_sound 68 _ _ _ _ 0x42405a12a382143034f22164cb0c082520f245458e083d00e128858a366489524246134658a943a5481b3e8c60b141ce0f1c40893161ca211e650a40e3081a4230f97226cd8e306c7131a3ca203488d941c50c8f261d1172a1c5112c3491e3a2c488 0 (by decide +kernel) 74
private theorem h72 : ¬Fits 74 0x3dfffffffffffffff90 0x6300000000000000000 0x5a00000000000000000 0x4100000000000000020 := by
  exact walk_sound 68 _ _ _ _ 0x2e84f9b1e64c8f1a84a8826407891a50b8b26407891c8d1131c5491c1c3039328211a43a508132c3c40e128478e265848c2e5460e463c48824607103a344953284a080e2922226246141a8490b2e5058948505903e2c60a204870a204518c3a28499243cb0a2248622462858824786a42a30d911864b0d128c90d24306882888c11468460914606912a28b90423c40c428c90d243878f3a4040a2c6cba3242c384 0 (by decide +kernel) 74
private theorem h73 : ¬Fits 74 0x3dfffffffffffffffd0 0x6300000000000000000 0x5a00000000000000000 0x4000000000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 74 0x3ffffffffffffffffd0 0x6300000000000000000 0x5a00000000000000000 0x4000000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 74 0x3ffffffffffffffff50 0x60c0000000000000000 0x5ad0000000000000000 0x4000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0xb941c54313344861442608892e4cc9f1a3099a2644c9c283511c164d18b24290121a4c78e085100d1450991185918d146890b2488e0a08189133a68c212240c2022506201e506202228488 0 (by decide +kernel) 74
private theorem h76 : ¬Fits 74 0x3ffffffffffffffff50 0x6000000000000000000 0x5af5a00000000000000 0x4000000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x46605931210a9a0830e0f105101f486cb122240690421058628209953e6c7972e7878f3e40e9c309108842405864845020106908a2e246172a7cd06305d09e246c78e 0 (by decide +kernel) 74
private theorem h77 : ¬Fits 74 0x3ffffffffffffffff50 0x6000000000000000000 0x5ad0000000000000000 0x4080000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x1884c22304840f3c448161e2480d3044b92307c68c3068f8d1854b08402060b4654719263059b1c34b15125500d162020a2670a90207470f2a60e901e20c0c3c8d1183c94c131848a8b2a30f223e5c88e444c6113838697266c70d0828486 0 (by decide +kernel) 74
private theorem h78 : ¬Fits 74 0x3ffffffffffffffffd0 0x6000000000000000000 0x5ad0000000000000000 0x4000000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 74 0x3dfffffffffffffff80 0x6180000000000000030 0x5fa0000000000000000 0x4200000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x60b0b2a30c23144908e10349141a852151c4858f4258815429060b128488d2c5858e4290a0e1a5458b30485082c506123e344232430b0d102c8a11c2ca221a28487 0 (by decide +kernel) 74
private theorem h80 : ¬Fits 74 0x3dfffffffffffffff80 0x6000000000000000030 0x5ffe800000000000000 0x4200000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0x78b8c2448688245c99b1e384981a8d0912050b99267c6083e8c9921034a960e5491c1a3058a 0 (by decide +kernel) 74
private theorem h81 : ¬Fits 74 0x3dfffffffffffffff80 0x6000000000000000030 0x5fa0000000000000000 0x4308000000000000000 := by
  exact walk_sound 67 _ _ _ _ 0xc21246c61f2638f931e1c69d2e30994143441a2634c151c44f8f308c58a3c50da524645222838596463089a18490a3142c416463d01b4a2d015146910a1a909961a5109e1620389 0 (by decide +kernel) 74
private theorem h82 : ¬Fits 74 0x3dfffffffffffffffc0 0x6000000000000000030 0x5fa0000000000000000 0x4200000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact h81
private theorem h83 : ¬Fits 74 0x3dfffffffffffffffc0 0x6000000000000000030 0x5a00000000000000000 0x4620000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x82c3cf153474f0f1c6c88c42505872e30b151644510161c40d384468e2e28a11304060b285881e2e7d0971c5c806225858714344224244788384071426205871a4488e267c7954634388148c98c2e48c0e142c98b2828b9a1654f8c1064d9e1a1c309 0 (by decide +kernel) 74
private theorem h84 : ¬Fits 74 0x3dfffffffffffffffd0 0x6000000000000000030 0x5a00000000000000000 0x4200000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 74 0x3ffffffffffffffffd0 0x6000000000000000000 0x5a00000000000000000 0x4200000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact h84
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 74 0x3fffffffffffffffff0 0x6000000000000000000 0x5a00000000000000000 0x4000000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 74 0x3ffffffffffffffff80 0x67bcc00000000000000 0x5000000000000000000 0x4800000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x322c8121a5c6111c2081628505882c4c92318283a448546162c4c70726585183680588284c88f2470e0f1a8c61c3e88809 0 (by decide +kernel) 74
private theorem h88 : ¬Fits 74 0x3ffffffffffffffff80 0x6730000000000000000 0x5140000000000000000 0x4800000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x3e8c6122c24995122ca141a5908d1228d96205108c165508d2e484a04630508303c7173a79010185840a4864599468450c1268b892828c91422c696227870b262890c3e8d09e4834407 0 (by decide +kernel) 74
private theorem h89 : ¬Fits 74 0x3ffffffffffffffff80 0x6730000000000000000 0x5000000000000000000 0x4920000000000000000 := by
  exact walk_sound 68 _ _ _ _ 0x2a890111828b8a2054589405079740385881e39192164880d145cd123e305174840487 0 (by decide +kernel) 74
private theorem h90 : ¬Fits 74 0x3ffffffffffffffffc0 0x6730000000000000000 0x5000000000000000000 0x4800000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 74 0x3dfffffffffffffff40 0x66cc000000000000000 0x5280000000000000000 0x4800000000000000024 := by
  exact walk_sound 67 _ _ _ _ 0x144060a8a2c2c90d188498e2a7c60a34506233e905861274a110c2d2141690b0b124c68e2c6878a1880b09246888b2e58e8e12189922230b17464c688 0 (by decide +kernel) 74
private theorem h92 : ¬Fits 74 0x3dfffffffffffffff40 0x6600000000000000000 0x52a5000000000000000 0x4800000000000000024 := by
  exact walk_sound 67 _ _ _ _ 0x22788082c9080d2a64513443c315483040b24506983c34519245cb1e2034a950c205a42a38a141028a172828ba31818589 0 (by decide +kernel) 74
private theorem h93 : ¬Fits 74 0x3dfffffffffffffff40 0x6600000000000000000 0x5280000000000000000 0x4890000000000000024 := by
  exact walk_sound 67 _ _ _ _ 0x16447d193183cb0e108490e2688888168888f345068a445c9181e2c422463510f18509111a88808162520f1a60614222c69920304142e38a1f1c20b222c5049728309a01634506 0 (by decide +kernel) 74
private theorem h94 : ¬Fits 74 0x3dfffffffffffffffc0 0x6600000000000000000 0x5280000000000000000 0x4800000000000000024 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h91
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h93
private theorem h95 : ¬Fits 74 0x3ffffffffffffffffc0 0x6600000000000000000 0x5280000000000000000 0x4800000000000000000 := by
  apply split (p:=69) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 74 0x3ffffffffffffffffc0 0x6600000000000000000 0x5000000000000000000 0x4a40000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x214264d9728591181850b111240991308848c0c6498e2e28a97307480e122d12224343222038c06124098d2874715482430b1479195185861c222c491423911328307a0444c594443860a0e450941a5119014605912a2891146384871c4c792384058b204868e4240392462cc22181c4971a8499a2828308 0 (by decide +kernel) 74
private theorem h97 : ¬Fits 74 0x3ffffffffffffffffe0 0x6600000000000000000 0x5000000000000000000 0x4800000000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h90
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 74 0x3efffffffffffffff20 0x61c3000000000000000 0x5500000000000000000 0x4800000000000000048 := by
  exact walk_sound 67 _ _ _ _ 0x1e2430a17124120f0a28e131c589901a4d10c38788a1461448b1a88b8a2a34c10122ce0c1e2ce901430690286870b1214914183ce8e124888b247860a28745133c40688 0 (by decide +kernel) 74
private theorem h99 : ¬Fits 74 0x3efffffffffffffff20 0x6180000000000000000 0x55aa000000000000000 0x4800000000000000048 := by
  exact walk_sound 67 _ _ _ _ 0x84a0b303478c2454696463118516286902a30d201a28c182858d14285460e486459520286153030b9d342c488 0 (by decide +kernel) 74
private theorem h100 : ¬Fits 74 0x3efffffffffffffff20 0x6180000000000000000 0x5500000000000000000 0x4890000000000000048 := by
  exact walk_sound 67 _ _ _ _ 0x425cb1246586161c8490c2a8470b128490d2e64709125118e169098c285458a30546154434589104c523265c78c3e5c60f42406894474593185098b3038589465081620487221e28405 0 (by decide +kernel) 74
private theorem h101 : ¬Fits 74 0x3efffffffffffffffa0 0x6180000000000000000 0x5500000000000000000 0x4800000000000000048 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 74 0x3ffffffffffffffffa0 0x6180000000000000000 0x5500000000000000000 0x4800000000000000000 := by
  apply split (p:=68) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 74 0x3ffffffffffffffffa0 0x6000000000000000000 0x5554000000000000000 0x4800000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0xf941440a0c2840c0f182ce151c4899018549243a4c6a32c2028f1424e9d2064f0b1c5cb902658c0d4868d131250a09286c8081430c103e3c61e485088b1a88a0d2640b0e14304243234b911c28912164918a1824287 0 (by decide +kernel) 74
private theorem h104 : ¬Fits 74 0x3ffffffffffffffffa0 0x6000000000000000000 0x5500000000000000000 0x4920000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x6c91e343089d1e407152430f971840b972c1c48d2490b8d20507092244617229068a0e8891a1654820203c79f1c304a12e28d97202cc14148500b121c41e202c8141824e911e3cc101a28996145cf0e165ca213a8c90b2224405 0 (by decide +kernel) 74
private theorem h105 : ¬Fits 74 0x3ffffffffffffffffe0 0x6000000000000000000 0x5500000000000000000 0x4800000000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 74 0x3ffffffffffffffff60 0x60c0000000000000000 0x5000000000000000000 0x4c80000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x12328d0992a3891a125898d1e3d0921c6069a1c245863654810184058d2e3898e343c598264d00c1218411428c99f4a5c98c1a40b0e287909f469468b3678fa5246450c2448616422c689264850c403c5941e9090c1c8caa01a20f97204908d1278c8f2a9078a245881442284883640a9e2c2c305 0 (by decide +kernel) 74
private theorem h107 : ¬Fits 74 0x3ffffffffffffffff60 0x6000000000000000000 0x50a0000000000000000 0x4c80000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x2a13040a0a2270a8f2a8080a1280b0e244c70a268479338305091060f161e688241e38b15205cf232c912a2262cb97143070c44512102e391141c5500e16251131a44a8b1250d0c2c8060b1414406 0 (by decide +kernel) 74
private theorem h108 : ¬Fits 74 0x3ffffffffffffffff60 0x6000000000000000000 0x5000000000000000000 0x4c99000000000000000 := by
  exact walk_sound 69 _ _ _ _ 0x2a604a01a74fa1187c48c3e250a02a4c59546409a42450a1f2a30a902e3059d2c50b1a3a2c498406c8111254a96122cd912044a121664f90446469b1e951a4162440a 0 (by decide +kernel) 74
private theorem h109 : ¬Fits 74 0x3ffffffffffffffffe0 0x6000000000000000000 0x5000000000000000000 0x4c80000000000000000 := by
  apply split (p:=7) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h107
  · intro e0 e1 bit; exact h108
private theorem h110 : ¬Fits 74 0x3fffffffffffffffff0 0x6000000000000000000 0x5000000000000000000 0x4800000000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h105
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 74 0x3fffffffffffffffff8 0x6000000000000000000 0x5000000000000000000 0x4000000000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 74 0x3fffffffffffffffffc 0x6000000000000000000 0x4000000000000000000 0x4000000000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h111
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h113 : ¬Fits 74 0x3fffffffffffffffffe 0x4000000000000000000 0x4000000000000000000 0x4000000000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h112
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬TargetSums.Avoidable 74 3 := initial h113
end KG74At74

namespace KB74
theorem forced_74 : ¬TargetSums.Avoidable 74 3 := KG74At74.result
end KB74


theorem TargetSums.composite_74 : TargetSums.composite_74.Statement := KB74.forced_74
