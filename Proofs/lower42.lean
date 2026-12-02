import TargetSums.Statements

namespace KardashevSum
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
end KardashevSum

namespace KardashevSum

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

def closes : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | depth+1,left,a,b,c =>
    if left &&& a &&& b &&& c != 0 then true else
    let p := pick left a b c
    let l := clear left p
    left.testBit p &&
      (a.testBit p || closes depth l (next a p) b c) &&
      (b==a || b.testBit p || closes depth l a (next b p) c) &&
      (c==a || c==b || c.testBit p || closes depth l a b (next c p))

theorem closes_sound (depth l a b c : Nat) (ok : closes depth l a b c=true) (n : Nat) :
    ¬Fits n l a b c := by
  induction depth generalizing l a b c with
  | zero => simp [closes] at ok
  | succ d ih =>
    simp only [closes] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    · simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
      apply split hp
      · intro e; apply ih; simpa [e] using aa
      · intro eq e; apply ih; simpa [eq,e] using bb
      · intro aeq beq e; apply ih; simpa [aeq,beq,e] using cc
end KardashevSum

namespace KardashevTarget42
open KardashevSum
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x4000000104a 0x40000000000 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h1 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x4000000004a 0x40000001000 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h2 : ¬Fits 42 0x16fffffffb0 0x7ffc0000000 0x4000000004a 0x40000000000 := by
  apply split (p:=30) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h0
  · intro e0 e1 bit; exact h1
private theorem h3 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x4000000006a 0x41000000000 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h4 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x4000000004a 0x41000000020 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h5 : ¬Fits 42 0x16fffffffb0 0x7f000000000 0x4000000004a 0x41000000000 := by
  apply split (p:=37) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h3
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 42 0x16ffffffff0 0x7f000000000 0x4000000004a 0x40000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x4000000100a 0x40000000040 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h8 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x4000000000a 0x40000001040 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h9 : ¬Fits 42 0x16fffffffb0 0x7ffc0000000 0x4000000000a 0x40000000040 := by
  apply split (p:=30) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h10 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x4100000002a 0x40000000040 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h11 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x4100000000a 0x40000000060 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h12 : ¬Fits 42 0x16fffffffb0 0x7f000000000 0x4100000000a 0x40000000040 := by
  apply split (p:=37) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 42 0x16ffffffff0 0x7f000000000 0x4000000000a 0x40000000040 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h14 : ¬Fits 42 0x17ffffffff0 0x7f000000000 0x4000000000a 0x40000000000 := by
  apply split (p:=36) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h6
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 42 0x7fffffffe0 0x7f800000000 0x4000000000e 0x48000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h16 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x4400000000e 0x48000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h17 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x4000000000e 0x4c800000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h18 : ¬Fits 42 0x7ffffffff0 0x78000000000 0x4000000000e 0x48000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits 42 0x7fffffffe0 0x7f800000000 0x4000000000a 0x48000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h20 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x4400000000a 0x48000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h21 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x4000000000a 0x4c800000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h22 : ¬Fits 42 0x7ffffffff0 0x78000000000 0x4000000000a 0x48000000004 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits 42 0x17ffffffff0 0x78000000000 0x4000000000a 0x48000000000 := by
  apply split (p:=40) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 42 0x17ffffffff8 0x78000000000 0x4000000000a 0x40000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h14
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x40000001042 0x40000000008 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h26 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x40000000042 0x40000001008 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h27 : ¬Fits 42 0x16fffffffb0 0x7ffc0000000 0x40000000042 0x40000000008 := by
  apply split (p:=30) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x40000000062 0x41000000008 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h29 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x40000000042 0x41000000028 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h30 : ¬Fits 42 0x16fffffffb0 0x7f000000000 0x40000000042 0x41000000008 := by
  apply split (p:=37) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h31 : ¬Fits 42 0x16ffffffff0 0x7f000000000 0x40000000042 0x40000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x40000001002 0x40000000048 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h33 : ¬Fits 42 0x16fbfffffb0 0x7ffc0000000 0x40000000002 0x40000001048 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h34 : ¬Fits 42 0x16fffffffb0 0x7ffc0000000 0x40000000002 0x40000000048 := by
  apply split (p:=30) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x41000000022 0x40000000048 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h36 : ¬Fits 42 0x14fffffffb0 0x7f000000000 0x41000000002 0x40000000068 := by
  exact closes_sound 34 _ _ _ _ (by decide +kernel) 42
private theorem h37 : ¬Fits 42 0x16fffffffb0 0x7f000000000 0x41000000002 0x40000000048 := by
  apply split (p:=37) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact h36
private theorem h38 : ¬Fits 42 0x16ffffffff0 0x7f000000000 0x40000000002 0x40000000048 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h39 : ¬Fits 42 0x17ffffffff0 0x7f000000000 0x40000000002 0x40000000008 := by
  apply split (p:=36) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 42 0x7fffffffe0 0x7f800000000 0x48000000006 0x40000000008 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h41 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x4c800000006 0x40000000008 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h42 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x48000000006 0x44000000008 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h43 : ¬Fits 42 0x7ffffffff0 0x78000000000 0x48000000006 0x40000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 42 0x7fffffffe0 0x7f800000000 0x48000000002 0x4000000000c := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h45 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x4c800000002 0x4000000000c := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h46 : ¬Fits 42 0x7fffffffe0 0x78000000000 0x48000000002 0x4400000000c := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h47 : ¬Fits 42 0x7ffffffff0 0x78000000000 0x48000000002 0x4000000000c := by
  apply split (p:=4) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 42 0x17ffffffff0 0x78000000000 0x48000000002 0x40000000008 := by
  apply split (p:=40) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 42 0x17ffffffff8 0x78000000000 0x40000000002 0x40000000008 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h50 : ¬Fits 42 0x1fffffffff8 0x78000000000 0x40000000002 0x40000000000 := by
  apply split (p:=39) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 42 0xbfffffffe0 0x6ec00000006 0x50000000016 0x40000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h52 : ¬Fits 42 0xbfffffffe0 0x6c000000006 0x50000000016 0x44000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h53 : ¬Fits 42 0xbffffffff0 0x6c000000006 0x50000000016 0x40000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 42 0xbffffffff0 0x6c000000006 0x50000000002 0x40000000010 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h55 : ¬Fits 42 0xfffffffff0 0x6c000000006 0x50000000002 0x40000000000 := by
  apply split (p:=38) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 42 0xdffffffff0 0x60000000036 0x5a000000002 0x40000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h57 : ¬Fits 42 0xdffffffff0 0x60000000006 0x5a000000002 0x40000000020 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h58 : ¬Fits 42 0xfffffffff0 0x60000000006 0x5a000000002 0x40000000000 := by
  apply split (p:=37) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 42 0x7fffffffe0 0x6600000000e 0x50000000002 0x48000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h60 : ¬Fits 42 0x7fffffffe0 0x6000000000e 0x55000000002 0x48000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h61 : ¬Fits 42 0x7fffffffe0 0x6000000000e 0x50000000002 0x4c800000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h62 : ¬Fits 42 0x7ffffffff0 0x6000000000e 0x50000000002 0x48000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 42 0x7fffffffe0 0x66000000006 0x5000000000a 0x48000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h64 : ¬Fits 42 0x7fffffffe0 0x60000000006 0x5500000000a 0x48000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h65 : ¬Fits 42 0x7fffffffe0 0x60000000006 0x5000000000a 0x4c800000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h66 : ¬Fits 42 0x7ffffffff0 0x60000000006 0x5000000000a 0x48000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 42 0xfffffffff0 0x60000000006 0x50000000002 0x48000000000 := by
  apply split (p:=39) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h68 : ¬Fits 42 0xfffffffff8 0x60000000006 0x50000000002 0x40000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 42 0xbfffffffe0 0x6ec00000000 0x50000000016 0x40000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h70 : ¬Fits 42 0xbfffffffe0 0x6c000000000 0x50000000016 0x44000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h71 : ¬Fits 42 0xbffffffff0 0x6c000000000 0x50000000016 0x40000000004 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 42 0xbffffffff0 0x6c000000000 0x50000000002 0x40000000014 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h73 : ¬Fits 42 0xfffffffff0 0x6c000000000 0x50000000002 0x40000000004 := by
  apply split (p:=38) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h72
private theorem h74 : ¬Fits 42 0xdffffffff0 0x60000000030 0x5a000000002 0x40000000004 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h75 : ¬Fits 42 0xdffffffff0 0x60000000000 0x5a000000002 0x40000000024 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h76 : ¬Fits 42 0xfffffffff0 0x60000000000 0x5a000000002 0x40000000004 := by
  apply split (p:=37) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 42 0x7fffffffe0 0x6600000000c 0x50000000002 0x48000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h78 : ¬Fits 42 0x7fffffffe0 0x6000000000c 0x55000000002 0x48000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h79 : ¬Fits 42 0x7fffffffe0 0x6000000000c 0x50000000002 0x4c800000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h80 : ¬Fits 42 0x7ffffffff0 0x6000000000c 0x50000000002 0x48000000004 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h77
  · intro e0 bit; exact h78
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 42 0x7fffffffe0 0x66000000000 0x5000000000a 0x48000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h82 : ¬Fits 42 0x7fffffffe0 0x60000000000 0x5500000000a 0x48000000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h83 : ¬Fits 42 0x7fffffffe0 0x60000000000 0x5000000000a 0x4c800000004 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h84 : ¬Fits 42 0x7ffffffff0 0x60000000000 0x5000000000a 0x48000000004 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h82
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 42 0xfffffffff0 0x60000000000 0x50000000002 0x48000000004 := by
  apply split (p:=39) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 42 0xfffffffff8 0x60000000000 0x50000000002 0x40000000004 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 42 0x1fffffffff8 0x60000000000 0x50000000002 0x40000000000 := by
  apply split (p:=40) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h86
private theorem h88 : ¬Fits 42 0xbffffffff0 0x6c000000006 0x40000000012 0x50000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h89 : ¬Fits 42 0xbfffffffe0 0x6ec00000006 0x40000000002 0x50000000014 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h90 : ¬Fits 42 0xbfffffffe0 0x6c000000006 0x44000000002 0x50000000014 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h91 : ¬Fits 42 0xbffffffff0 0x6c000000006 0x40000000002 0x50000000014 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h92 : ¬Fits 42 0xfffffffff0 0x6c000000006 0x40000000002 0x50000000000 := by
  apply split (p:=38) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h88
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 42 0x7fffffffe0 0x6600000000e 0x48000000002 0x50000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h94 : ¬Fits 42 0x7fffffffe0 0x6000000000e 0x4c800000002 0x50000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h95 : ¬Fits 42 0x7fffffffe0 0x6000000000e 0x48000000002 0x55000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h96 : ¬Fits 42 0x7ffffffff0 0x6000000000e 0x48000000002 0x50000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 42 0x7fffffffe0 0x66000000006 0x48000000002 0x5000000000a := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h98 : ¬Fits 42 0x7fffffffe0 0x60000000006 0x4c800000002 0x5000000000a := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h99 : ¬Fits 42 0x7fffffffe0 0x60000000006 0x48000000002 0x5500000000a := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h100 : ¬Fits 42 0x7ffffffff0 0x60000000006 0x48000000002 0x5000000000a := by
  apply split (p:=4) (by decide)
  · intro bit; exact h97
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h99
private theorem h101 : ¬Fits 42 0xfffffffff0 0x60000000006 0x48000000002 0x50000000000 := by
  apply split (p:=39) (by decide)
  · intro bit; exact h96
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 42 0xdffffffff0 0x60000000036 0x40000000002 0x5a000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h103 : ¬Fits 42 0xdffffffff0 0x60000000006 0x40000000022 0x5a000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h104 : ¬Fits 42 0xfffffffff0 0x60000000006 0x40000000002 0x5a000000000 := by
  apply split (p:=37) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h103
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h105 : ¬Fits 42 0xfffffffff8 0x60000000006 0x40000000002 0x50000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h101
  · intro e0 e1 bit; exact h104
private theorem h106 : ¬Fits 42 0xbffffffff0 0x6c000000000 0x40000000016 0x50000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h107 : ¬Fits 42 0xbfffffffe0 0x6ec00000000 0x40000000006 0x50000000014 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h108 : ¬Fits 42 0xbfffffffe0 0x6c000000000 0x44000000006 0x50000000014 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h109 : ¬Fits 42 0xbffffffff0 0x6c000000000 0x40000000006 0x50000000014 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h110 : ¬Fits 42 0xfffffffff0 0x6c000000000 0x40000000006 0x50000000000 := by
  apply split (p:=38) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 42 0x7fffffffe0 0x6600000000c 0x48000000006 0x50000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h112 : ¬Fits 42 0x7fffffffe0 0x6000000000c 0x4c800000006 0x50000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h113 : ¬Fits 42 0x7fffffffe0 0x6000000000c 0x48000000006 0x55000000000 := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h114 : ¬Fits 42 0x7ffffffff0 0x6000000000c 0x48000000006 0x50000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 42 0x7fffffffe0 0x66000000000 0x48000000006 0x5000000000a := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h116 : ¬Fits 42 0x7fffffffe0 0x60000000000 0x4c800000006 0x5000000000a := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h117 : ¬Fits 42 0x7fffffffe0 0x60000000000 0x48000000006 0x5500000000a := by
  exact closes_sound 35 _ _ _ _ (by decide +kernel) 42
private theorem h118 : ¬Fits 42 0x7ffffffff0 0x60000000000 0x48000000006 0x5000000000a := by
  apply split (p:=4) (by decide)
  · intro bit; exact h115
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact h117
private theorem h119 : ¬Fits 42 0xfffffffff0 0x60000000000 0x48000000006 0x50000000000 := by
  apply split (p:=39) (by decide)
  · intro bit; exact h114
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h118
private theorem h120 : ¬Fits 42 0xdffffffff0 0x60000000030 0x40000000006 0x5a000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h121 : ¬Fits 42 0xdffffffff0 0x60000000000 0x40000000026 0x5a000000000 := by
  exact closes_sound 36 _ _ _ _ (by decide +kernel) 42
private theorem h122 : ¬Fits 42 0xfffffffff0 0x60000000000 0x40000000006 0x5a000000000 := by
  apply split (p:=37) (by decide)
  · intro bit; exact h120
  · intro e0 bit; exact h121
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h123 : ¬Fits 42 0xfffffffff8 0x60000000000 0x40000000006 0x50000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h110
  · intro e0 bit; exact h119
  · intro e0 e1 bit; exact h122
private theorem h124 : ¬Fits 42 0x1fffffffff8 0x60000000000 0x40000000002 0x50000000000 := by
  apply split (p:=40) (by decide)
  · intro bit; exact h105
  · intro e0 bit; exact h123
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h125 : ¬Fits 42 0x1fffffffffc 0x60000000000 0x40000000002 0x40000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h124
private theorem h126 : ¬Fits 42 0x3fffffffffc 0x60000000000 0x40000000000 0x40000000000 := by
  apply split (p:=41) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h125
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h127 : ¬Fits 42 0x3fffffffffe 0x40000000000 0x40000000000 0x40000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h126
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : TargetSums.lower42.Statement := initial h127
end KardashevTarget42

theorem TargetSums.lower42 : TargetSums.lower42.Statement := KardashevTarget42.result
