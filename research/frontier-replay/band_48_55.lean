import TargetSums.Statements

-- Soundness core adapted from Kardashev, Proofs/lower42.lean, accepted commit
-- 9bdef7e, Apache-2.0; new low-first branching policy and certificates by Dexagon.

namespace DxLowFirst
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
end DxLowFirst

namespace DxLowFirst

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
  let mask := if pair != 0 then pair else left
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
end DxLowFirst


namespace DxLow48
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 48 0xffffffffffc0 0x1fffe00000000 0x1000000000000 0x1000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 48
private theorem h1 : ¬Fits 48 0xf7ffffffff80 0x1ffff00000000 0x1080000000000 0x1000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h2 : ¬Fits 48 0xf7ffffffff80 0x1ffc000000000 0x10c2000000000 0x1000000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h3 : ¬Fits 48 0xf7ffffffff80 0x1ffc000000000 0x1080000000000 0x1040000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h4 : ¬Fits 48 0xf7ffffffffc0 0x1ffc000000000 0x1080000000000 0x1000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact h2
  · intro e0 e1 bit; exact h3
private theorem h5 : ¬Fits 48 0xffffffffffc0 0x1ffc000000000 0x1080000000000 0x1000000000000 := by
  apply split (p:=43) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h4
private theorem h6 : ¬Fits 48 0xffffffffffe0 0x1ffc000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h7 : ¬Fits 48 0xefffffffff80 0x1ffff80000000 0x1100000000000 0x1000000000010 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h8 : ¬Fits 48 0xefffffffff80 0x1ffe000000000 0x1144000000000 0x1000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h9 : ¬Fits 48 0xefffffffff80 0x1ffe000000000 0x1100000000000 0x1040000000010 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h10 : ¬Fits 48 0xefffffffffc0 0x1ffe000000000 0x1100000000000 0x1000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h7
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact h9
private theorem h11 : ¬Fits 48 0xefffffffffc0 0x1fc0000000000 0x1188000000000 0x1000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h12 : ¬Fits 48 0xefffffffffc0 0x1fc0000000000 0x1100000000000 0x1080000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h13 : ¬Fits 48 0xefffffffffe0 0x1fc0000000000 0x1100000000000 0x1000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h14 : ¬Fits 48 0xffffffffffe0 0x1fc0000000000 0x1100000000000 0x1000000000000 := by
  apply split (p:=44) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits 48 0xfffffffffff0 0x1fc0000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits 48 0xdfffffffffc0 0x1fff000000000 0x1200000000000 0x1000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h17 : ¬Fits 48 0xdfffffffffc0 0x1fe0000000000 0x1290000000000 0x1000000000008 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 48
private theorem h18 : ¬Fits 48 0xdfffffffffc0 0x1fe0000000000 0x1200000000000 0x1080000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h19 : ¬Fits 48 0xdfffffffffe0 0x1fe0000000000 0x1200000000000 0x1000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h20 : ¬Fits 48 0xdfffffffffc0 0x1ef0000000000 0x1320000000000 0x1000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h21 : ¬Fits 48 0xdfffffffffc0 0x1e00000000000 0x13b9000000000 0x1000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h22 : ¬Fits 48 0xdfffffffffc0 0x1e00000000000 0x1320000000000 0x1080000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h23 : ¬Fits 48 0xdfffffffffe0 0x1e00000000000 0x1320000000000 0x1000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h20
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 48 0xdfffffffffc0 0x1ef0000000000 0x1200000000000 0x1100000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h25 : ¬Fits 48 0xdfffffffffc0 0x1e00000000000 0x1290000000000 0x1100000000008 := by
  exact closes_sound 19 _ _ _ _ (by decide +kernel) 48
private theorem h26 : ¬Fits 48 0xdfffffffffc0 0x1e00000000000 0x1200000000000 0x1188000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h27 : ¬Fits 48 0xdfffffffffe0 0x1e00000000000 0x1200000000000 0x1100000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits 48 0xdffffffffff0 0x1e00000000000 0x1200000000000 0x1000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h23
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 48 0xfffffffffff0 0x1e00000000000 0x1200000000000 0x1000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 48 0xfffffffffff8 0x1e00000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h31 : ¬Fits 48 0xffffffffffc0 0x1bfd800000000 0x1400000000000 0x1000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h32 : ¬Fits 48 0xffffffffffc0 0x1bb0000000000 0x14a0000000000 0x1000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 48
private theorem h33 : ¬Fits 48 0xffffffffffc0 0x1bb0000000000 0x1400000000000 0x1080000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h34 : ¬Fits 48 0xffffffffffe0 0x1bb0000000000 0x1400000000000 0x1000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 48 0xefffffffffc0 0x1bd8000000000 0x1540000000000 0x1000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h36 : ¬Fits 48 0xefffffffffc0 0x1b00000000000 0x15ea000000000 0x1000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h37 : ¬Fits 48 0xefffffffffc0 0x1b00000000000 0x1540000000000 0x1080000000010 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h38 : ¬Fits 48 0xefffffffffe0 0x1b00000000000 0x1540000000000 0x1000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 48 0xffffffffffe0 0x1b00000000000 0x1540000000000 0x1000000000000 := by
  apply split (p:=44) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 48 0xefffffffffc0 0x1bd8000000000 0x1400000000014 0x1100000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h41 : ¬Fits 48 0xefffffffffc0 0x1b00000000000 0x14a0000000014 0x1100000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h42 : ¬Fits 48 0xefffffffffc0 0x1b00000000000 0x1400000000014 0x1188000000000 := by
  exact closes_sound 18 _ _ _ _ (by decide +kernel) 48
private theorem h43 : ¬Fits 48 0xefffffffffe0 0x1b00000000000 0x1400000000014 0x1100000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 48 0xffffffffffe0 0x1b00000000000 0x1400000000000 0x1100000000000 := by
  apply split (p:=44) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h43
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h45 : ¬Fits 48 0xfffffffffff0 0x1b00000000000 0x1400000000000 0x1000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h34
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h44
private theorem h46 : ¬Fits 48 0xf7ffffffffc0 0x19cc000000000 0x1680000000000 0x1000000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h47 : ¬Fits 48 0xf7ffffffffc0 0x1980000000000 0x16b4000000000 0x1000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h48 : ¬Fits 48 0xf7ffffffffe0 0x1980000000000 0x1680000000000 0x1000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h46
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h49 : ¬Fits 48 0xffffffffffe0 0x1980000000000 0x1680000000000 0x1000000000000 := by
  apply split (p:=43) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 48 0xffffffffffc0 0x18c0000000000 0x17e8000000000 0x1000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h51 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x17ff400000000 0x1000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 48
private theorem h52 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x17e8000000000 0x1080000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h53 : ¬Fits 48 0xffffffffffe0 0x1800000000000 0x17e8000000000 0x1000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 48 0xffffffffffc0 0x18c0000000000 0x1680000000000 0x1100000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 48
private theorem h55 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x16b4000000000 0x1100000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h56 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x1680000000000 0x1188000000000 := by
  exact closes_sound 19 _ _ _ _ (by decide +kernel) 48
private theorem h57 : ¬Fits 48 0xffffffffffe0 0x1800000000000 0x1680000000000 0x1100000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 48 0xfffffffffff0 0x1800000000000 0x1680000000000 0x1000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 48 0xffffffffffc0 0x19cc000000000 0x1400000000000 0x1200000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h60 : ¬Fits 48 0xffffffffffc0 0x1980000000000 0x14a0000000000 0x1200000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h61 : ¬Fits 48 0xffffffffffc0 0x1980000000000 0x1400000000000 0x1290000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h62 : ¬Fits 48 0xffffffffffe0 0x1980000000000 0x1400000000000 0x1200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 48 0xffffffffffc0 0x18c0000000000 0x1540000000000 0x1200000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h64 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x15ea000000000 0x1200000000000 := by
  exact closes_sound 19 _ _ _ _ (by decide +kernel) 48
private theorem h65 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x1540000000000 0x1290000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h66 : ¬Fits 48 0xffffffffffe0 0x1800000000000 0x1540000000000 0x1200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 48 0xffffffffffc0 0x18c0000000000 0x1400000000000 0x1320000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h68 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x14a0000000000 0x1320000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 48
private theorem h69 : ¬Fits 48 0xffffffffffc0 0x1800000000000 0x1400000000000 0x13b9000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 48
private theorem h70 : ¬Fits 48 0xffffffffffe0 0x1800000000000 0x1400000000000 0x1320000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 48 0xfffffffffff0 0x1800000000000 0x1400000000000 0x1200000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 48 0xfffffffffff8 0x1800000000000 0x1400000000000 0x1000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 48 0xfffffffffffc 0x1800000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h74 : ¬Fits 48 0xfffffffffffe 0x1000000000000 0x1000000000000 0x1000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 48 3 := initial h74
end DxLow48

namespace DxLow49
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 49 0x1ffffffffff80 0x3fffff0000000 0x2000000000000 0x2000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 49
private theorem h1 : ¬Fits 49 0x1ffffffffff80 0x3fffc00000000 0x2080000000000 0x2000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 49
private theorem h2 : ¬Fits 49 0x1ffffffffffc0 0x3fffc00000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 49 0x1efffffffff80 0x3fffe00000000 0x2100000000000 0x2000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 49
private theorem h4 : ¬Fits 49 0x1efffffffff80 0x3ff8000000000 0x2184000000000 0x2000000000020 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h5 : ¬Fits 49 0x1efffffffff80 0x3ff8000000000 0x2100000000000 0x2080000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h6 : ¬Fits 49 0x1efffffffffc0 0x3ff8000000000 0x2100000000000 0x2000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 49 0x1ffffffffffc0 0x3ff8000000000 0x2100000000000 0x2000000000000 := by
  apply split (p:=44) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 49 0x1ffffffffffe0 0x3ff8000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 49 0x1dfffffffff80 0x3ffff00000000 0x2200000000000 0x2000000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h10 : ¬Fits 49 0x1dfffffffff80 0x3ffc000000000 0x2288000000000 0x2000000000010 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 49
private theorem h11 : ¬Fits 49 0x1dfffffffff80 0x3ffc000000000 0x2200000000000 0x2080000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h12 : ¬Fits 49 0x1dfffffffffc0 0x3ffc000000000 0x2200000000000 0x2000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 49 0x1dfffffffffc0 0x3f80000000000 0x2310000000000 0x2000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 49
private theorem h14 : ¬Fits 49 0x1dfffffffffc0 0x3f80000000000 0x2200000000000 0x2100000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 49
private theorem h15 : ¬Fits 49 0x1dfffffffffe0 0x3f80000000000 0x2200000000000 0x2000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 49 0x1ffffffffffe0 0x3f80000000000 0x2200000000000 0x2000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 49 0x1fffffffffff0 0x3f80000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h18 : ¬Fits 49 0x1bfffffffff80 0x3ffff80000000 0x2400000000000 0x2000000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h19 : ¬Fits 49 0x1bfffffffff80 0x3ffe000000000 0x2490000000000 0x2000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h20 : ¬Fits 49 0x1bfffffffff80 0x3ffe000000000 0x2400000000000 0x2080000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h21 : ¬Fits 49 0x1bfffffffffc0 0x3ffe000000000 0x2400000000000 0x2000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 49 0x1bfffffffffc0 0x3fc0000000000 0x2520000000000 0x2000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 49
private theorem h23 : ¬Fits 49 0x1bfffffffffc0 0x3fc0000000000 0x2400000000000 0x2100000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 49
private theorem h24 : ¬Fits 49 0x1bfffffffffe0 0x3fc0000000000 0x2400000000000 0x2000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 49 0x1bfffffffffc0 0x3de0000000000 0x2640000000000 0x2000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h26 : ¬Fits 49 0x1bfffffffffc0 0x3c00000000000 0x2772000000000 0x2000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h27 : ¬Fits 49 0x1bfffffffffc0 0x3c00000000000 0x2640000000000 0x2100000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h28 : ¬Fits 49 0x1bfffffffffe0 0x3c00000000000 0x2640000000000 0x2000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 49 0x1bfffffffffc0 0x3de0000000000 0x2400000000000 0x2200000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h30 : ¬Fits 49 0x1bfffffffffc0 0x3c00000000000 0x2520000000000 0x2200000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h31 : ¬Fits 49 0x1bfffffffffc0 0x3c00000000000 0x2400000000000 0x2310000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h32 : ¬Fits 49 0x1bfffffffffe0 0x3c00000000000 0x2400000000000 0x2200000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 49 0x1bffffffffff0 0x3c00000000000 0x2400000000000 0x2000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 49 0x1fffffffffff0 0x3c00000000000 0x2400000000000 0x2000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 49 0x1fffffffffff8 0x3c00000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h36 : ¬Fits 49 0x1ffffffffffc0 0x37fb000000000 0x2800000000000 0x2000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 49
private theorem h37 : ¬Fits 49 0x1ffffffffffc0 0x3760000000000 0x2940000000000 0x2000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h38 : ¬Fits 49 0x1ffffffffffc0 0x3760000000000 0x2800000000000 0x2100000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 49
private theorem h39 : ¬Fits 49 0x1ffffffffffe0 0x3760000000000 0x2800000000000 0x2000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 49 0x1dfffffffffc0 0x37b0000000000 0x2a80000000000 0x2000000000010 := by
  exact closes_sound 29 _ _ _ _ (by decide +kernel) 49
private theorem h41 : ¬Fits 49 0x1dfffffffffc0 0x3600000000000 0x2bd4000000000 0x2000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h42 : ¬Fits 49 0x1dfffffffffc0 0x3600000000000 0x2a80000000000 0x2100000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h43 : ¬Fits 49 0x1dfffffffffe0 0x3600000000000 0x2a80000000000 0x2000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h42
private theorem h44 : ¬Fits 49 0x1ffffffffffe0 0x3600000000000 0x2a80000000000 0x2000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 49 0x1dfffffffffc0 0x37b0000000000 0x2800000000014 0x2200000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 49
private theorem h46 : ¬Fits 49 0x1dfffffffffc0 0x3600000000000 0x2940000000014 0x2200000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h47 : ¬Fits 49 0x1dfffffffffc0 0x3600000000000 0x2800000000014 0x2310000000000 := by
  exact closes_sound 18 _ _ _ _ (by decide +kernel) 49
private theorem h48 : ¬Fits 49 0x1dfffffffffe0 0x3600000000000 0x2800000000014 0x2200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 49 0x1ffffffffffe0 0x3600000000000 0x2800000000000 0x2200000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h50 : ¬Fits 49 0x1fffffffffff0 0x3600000000000 0x2800000000000 0x2000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 49 0x1efffffffffc0 0x3398000000000 0x2d00000000000 0x2000000000020 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h52 : ¬Fits 49 0x1efffffffffc0 0x3300000000000 0x2d68000000000 0x2000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h53 : ¬Fits 49 0x1efffffffffe0 0x3300000000000 0x2d00000000000 0x2000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h54 : ¬Fits 49 0x1ffffffffffe0 0x3300000000000 0x2d00000000000 0x2000000000000 := by
  apply split (p:=44) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 49 0x1ffffffffffc0 0x3180000000000 0x2fd0000000000 0x2000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 49
private theorem h56 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2ffe800000000 0x2000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 49
private theorem h57 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2fd0000000000 0x2100000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h58 : ¬Fits 49 0x1ffffffffffe0 0x3000000000000 0x2fd0000000000 0x2000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 49 0x1ffffffffffc0 0x3180000000000 0x2d00000000000 0x2200000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h60 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2d68000000000 0x2200000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h61 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2d00000000000 0x2310000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h62 : ¬Fits 49 0x1ffffffffffe0 0x3000000000000 0x2d00000000000 0x2200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h59
  · intro e0 bit; exact h60
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 49 0x1fffffffffff0 0x3000000000000 0x2d00000000000 0x2000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h58
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 49 0x1ffffffffffc0 0x3398000000000 0x2800000000000 0x2400000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h65 : ¬Fits 49 0x1ffffffffffc0 0x3300000000000 0x2940000000000 0x2400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 49
private theorem h66 : ¬Fits 49 0x1ffffffffffc0 0x3300000000000 0x2800000000000 0x2520000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 49
private theorem h67 : ¬Fits 49 0x1ffffffffffe0 0x3300000000000 0x2800000000000 0x2400000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h64
  · intro e0 bit; exact h65
  · intro e0 e1 bit; exact h66
private theorem h68 : ¬Fits 49 0x1ffffffffffc0 0x3180000000000 0x2a80000000000 0x2400000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h69 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2bd4000000000 0x2400000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h70 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2a80000000000 0x2520000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h71 : ¬Fits 49 0x1ffffffffffe0 0x3000000000000 0x2a80000000000 0x2400000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h69
  · intro e0 e1 bit; exact h70
private theorem h72 : ¬Fits 49 0x1ffffffffffc0 0x3180000000000 0x2800000000000 0x2640000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h73 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2940000000000 0x2640000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h74 : ¬Fits 49 0x1ffffffffffc0 0x3000000000000 0x2800000000000 0x2772000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 49
private theorem h75 : ¬Fits 49 0x1ffffffffffe0 0x3000000000000 0x2800000000000 0x2640000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact h73
  · intro e0 e1 bit; exact h74
private theorem h76 : ¬Fits 49 0x1fffffffffff0 0x3000000000000 0x2800000000000 0x2400000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h71
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 49 0x1fffffffffff8 0x3000000000000 0x2800000000000 0x2000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 49 0x1fffffffffffc 0x3000000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h79 : ¬Fits 49 0x1fffffffffffe 0x2000000000000 0x2000000000000 0x2000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 49 3 := initial h79
end DxLow49

namespace DxLow50
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 50 0x3ffffffffff80 0x7ffffe0000000 0x4000000000000 0x4000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h1 : ¬Fits 50 0x3ffffffffff80 0x7fff800000000 0x4100000000000 0x4000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h2 : ¬Fits 50 0x3ffffffffffc0 0x7fff800000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 50 0x3dfffffffff80 0x7fffc00000000 0x4200000000000 0x4000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h4 : ¬Fits 50 0x3dfffffffff80 0x7ff0000000000 0x4308000000000 0x4000000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h5 : ¬Fits 50 0x3dfffffffff80 0x7ff0000000000 0x4200000000000 0x4100000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h6 : ¬Fits 50 0x3dfffffffffc0 0x7ff0000000000 0x4200000000000 0x4000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 50 0x3ffffffffffc0 0x7ff0000000000 0x4200000000000 0x4000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 50 0x3ffffffffffe0 0x7ff0000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 50 0x3bfffffffff80 0x7fffe00000000 0x4400000000000 0x4000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h10 : ¬Fits 50 0x3bfffffffff80 0x7ff8000000000 0x4510000000000 0x4000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h11 : ¬Fits 50 0x3bfffffffff80 0x7ff8000000000 0x4400000000000 0x4100000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h12 : ¬Fits 50 0x3bfffffffffc0 0x7ff8000000000 0x4400000000000 0x4000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 50 0x3bfffffffffc0 0x7f00000000000 0x4620000000000 0x4000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h14 : ¬Fits 50 0x3bfffffffffc0 0x7f00000000000 0x4400000000000 0x4200000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h15 : ¬Fits 50 0x3bfffffffffe0 0x7f00000000000 0x4400000000000 0x4000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 50 0x3ffffffffffe0 0x7f00000000000 0x4400000000000 0x4000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 50 0x3fffffffffff0 0x7f00000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h18 : ¬Fits 50 0x37fffffffff80 0x7ffff00000000 0x4800000000000 0x4000000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h19 : ¬Fits 50 0x37fffffffff80 0x7ffc000000000 0x4920000000000 0x4000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h20 : ¬Fits 50 0x37fffffffff80 0x7ffc000000000 0x4800000000000 0x4100000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h21 : ¬Fits 50 0x37fffffffffc0 0x7ffc000000000 0x4800000000000 0x4000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 50 0x37fffffffffc0 0x7f80000000000 0x4a40000000000 0x4000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 50
private theorem h23 : ¬Fits 50 0x37fffffffffc0 0x7f80000000000 0x4800000000000 0x4200000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h24 : ¬Fits 50 0x37fffffffffe0 0x7f80000000000 0x4800000000000 0x4000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 50 0x37fffffffffc0 0x7bc0000000000 0x4c80000000000 0x4000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 50
private theorem h26 : ¬Fits 50 0x37fffffffffc0 0x7800000000000 0x4ee4000000000 0x4000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h27 : ¬Fits 50 0x37fffffffffc0 0x7800000000000 0x4c80000000000 0x4200000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h28 : ¬Fits 50 0x37fffffffffe0 0x7800000000000 0x4c80000000000 0x4000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 50 0x37fffffffffc0 0x7bc0000000000 0x4800000000000 0x4400000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h30 : ¬Fits 50 0x37fffffffffc0 0x7800000000000 0x4a40000000000 0x4400000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h31 : ¬Fits 50 0x37fffffffffc0 0x7800000000000 0x4800000000000 0x4620000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h32 : ¬Fits 50 0x37fffffffffe0 0x7800000000000 0x4800000000000 0x4400000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 50 0x37ffffffffff0 0x7800000000000 0x4800000000000 0x4000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 50 0x3fffffffffff0 0x7800000000000 0x4800000000000 0x4000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 50 0x3fffffffffff8 0x7800000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h36 : ¬Fits 50 0x3ffffffffff80 0x6fffd80000000 0x5000000000000 0x4000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h37 : ¬Fits 50 0x3ffffffffff80 0x6ff6000000000 0x5140000000000 0x4000000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h38 : ¬Fits 50 0x3ffffffffff80 0x6ff6000000000 0x5000000000000 0x4100000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h39 : ¬Fits 50 0x3ffffffffffc0 0x6ff6000000000 0x5000000000000 0x4000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 50 0x3ffffffffffc0 0x6ec0000000000 0x5280000000000 0x4000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 50
private theorem h41 : ¬Fits 50 0x3ffffffffffc0 0x6ec0000000000 0x5000000000000 0x4200000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h42 : ¬Fits 50 0x3ffffffffffe0 0x6ec0000000000 0x5000000000000 0x4000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 50 0x3bfffffffffc0 0x6f60000000000 0x5500000000000 0x4000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 50
private theorem h44 : ¬Fits 50 0x3bfffffffffc0 0x6c00000000000 0x57a8000000000 0x4000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 50
private theorem h45 : ¬Fits 50 0x3bfffffffffc0 0x6c00000000000 0x5500000000000 0x4200000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h46 : ¬Fits 50 0x3bfffffffffe0 0x6c00000000000 0x5500000000000 0x4000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 50 0x3ffffffffffe0 0x6c00000000000 0x5500000000000 0x4000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 50 0x3bfffffffffc0 0x6f60000000000 0x5000000000014 0x4400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h49 : ¬Fits 50 0x3bfffffffffc0 0x6c00000000000 0x5280000000014 0x4400000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h50 : ¬Fits 50 0x3bfffffffffc0 0x6c00000000000 0x5000000000014 0x4620000000000 := by
  exact closes_sound 19 _ _ _ _ (by decide +kernel) 50
private theorem h51 : ¬Fits 50 0x3bfffffffffe0 0x6c00000000000 0x5000000000014 0x4400000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 50 0x3ffffffffffe0 0x6c00000000000 0x5000000000000 0x4400000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 50 0x3fffffffffff0 0x6c00000000000 0x5000000000000 0x4000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 50 0x3dfffffffffc0 0x6730000000000 0x5a00000000000 0x4000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h55 : ¬Fits 50 0x3dfffffffffc0 0x6600000000000 0x5ad0000000000 0x4000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h56 : ¬Fits 50 0x3dfffffffffe0 0x6600000000000 0x5a00000000000 0x4000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h57 : ¬Fits 50 0x3ffffffffffe0 0x6600000000000 0x5a00000000000 0x4000000000000 := by
  apply split (p:=45) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 50 0x3ffffffffffc0 0x6300000000000 0x5fa0000000000 0x4000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 50
private theorem h59 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5ffd000000000 0x4000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 50
private theorem h60 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5fa0000000000 0x4200000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h61 : ¬Fits 50 0x3ffffffffffe0 0x6000000000000 0x5fa0000000000 0x4000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 50 0x3ffffffffffc0 0x6300000000000 0x5a00000000000 0x4400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h63 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5ad0000000000 0x4400000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h64 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5a00000000000 0x4620000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h65 : ¬Fits 50 0x3ffffffffffe0 0x6000000000000 0x5a00000000000 0x4400000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 50 0x3fffffffffff0 0x6000000000000 0x5a00000000000 0x4000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 50 0x3ffffffffffc0 0x6730000000000 0x5000000000000 0x4800000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h68 : ¬Fits 50 0x3ffffffffffc0 0x6600000000000 0x5280000000000 0x4800000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 50
private theorem h69 : ¬Fits 50 0x3ffffffffffc0 0x6600000000000 0x5000000000000 0x4a40000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 50
private theorem h70 : ¬Fits 50 0x3ffffffffffe0 0x6600000000000 0x5000000000000 0x4800000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 50 0x3ffffffffffc0 0x6300000000000 0x5500000000000 0x4800000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h72 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x57a8000000000 0x4800000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h73 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5500000000000 0x4a40000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h74 : ¬Fits 50 0x3ffffffffffe0 0x6000000000000 0x5500000000000 0x4800000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 50 0x3ffffffffffc0 0x6300000000000 0x5000000000000 0x4c80000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h76 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5280000000000 0x4c80000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 50
private theorem h77 : ¬Fits 50 0x3ffffffffffc0 0x6000000000000 0x5000000000000 0x4ee4000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 50
private theorem h78 : ¬Fits 50 0x3ffffffffffe0 0x6000000000000 0x5000000000000 0x4c80000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 50 0x3fffffffffff0 0x6000000000000 0x5000000000000 0x4800000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 50 0x3fffffffffff8 0x6000000000000 0x5000000000000 0x4000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 50 0x3fffffffffffc 0x6000000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h82 : ¬Fits 50 0x3fffffffffffe 0x4000000000000 0x4000000000000 0x4000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 50 3 := initial h82
end DxLow50

namespace DxLow51
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 51 0x7ffffffffff80 0xfffffc0000000 0x8000000000000 0x8000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 51
private theorem h1 : ¬Fits 51 0x7ffffffffff80 0xffff000000000 0x8200000000000 0x8000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 51
private theorem h2 : ¬Fits 51 0x7ffffffffffc0 0xffff000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 51 0x7bfffffffff80 0xffff800000000 0x8400000000000 0x8000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h4 : ¬Fits 51 0x7bfffffffff80 0xffe0000000000 0x8610000000000 0x8000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h5 : ¬Fits 51 0x7bfffffffff80 0xffe0000000000 0x8400000000000 0x8200000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h6 : ¬Fits 51 0x7bfffffffffc0 0xffe0000000000 0x8400000000000 0x8000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 51 0x7ffffffffffc0 0xffe0000000000 0x8400000000000 0x8000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 51 0x7ffffffffffe0 0xffe0000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 51 0x77fffffffff80 0xffffc00000000 0x8800000000000 0x8000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h10 : ¬Fits 51 0x77fffffffff80 0xfff0000000000 0x8a20000000000 0x8000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 51
private theorem h11 : ¬Fits 51 0x77fffffffff80 0xfff0000000000 0x8800000000000 0x8200000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h12 : ¬Fits 51 0x77fffffffffc0 0xfff0000000000 0x8800000000000 0x8000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 51 0x77fffffffffc0 0xfe00000000000 0x8c40000000000 0x8000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 51
private theorem h14 : ¬Fits 51 0x77fffffffffc0 0xfe00000000000 0x8800000000000 0x8400000000010 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 51
private theorem h15 : ¬Fits 51 0x77fffffffffe0 0xfe00000000000 0x8800000000000 0x8000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact h14
private theorem h16 : ¬Fits 51 0x7ffffffffffe0 0xfe00000000000 0x8800000000000 0x8000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 51 0x7fffffffffff0 0xfe00000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h18 : ¬Fits 51 0x6ffffffffff80 0xffffe00000000 0x9000000000000 0x8000000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 51
private theorem h19 : ¬Fits 51 0x6ffffffffff80 0xfff8000000000 0x9240000000000 0x8000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 51
private theorem h20 : ¬Fits 51 0x6ffffffffff80 0xfff8000000000 0x9000000000000 0x8200000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 51
private theorem h21 : ¬Fits 51 0x6ffffffffffc0 0xfff8000000000 0x9000000000000 0x8000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 51 0x6ffffffffffc0 0xff00000000000 0x9480000000000 0x8000000000008 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 51
private theorem h23 : ¬Fits 51 0x6ffffffffffc0 0xff00000000000 0x9000000000000 0x8400000000008 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 51
private theorem h24 : ¬Fits 51 0x6ffffffffffe0 0xff00000000000 0x9000000000000 0x8000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 51 0x6ffffffffffc0 0xf780000000000 0x9900000000000 0x8000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 51
private theorem h26 : ¬Fits 51 0x6ffffffffffc0 0xf000000000000 0x9dc8000000000 0x8000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h27 : ¬Fits 51 0x6ffffffffffc0 0xf000000000000 0x9900000000000 0x8400000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h28 : ¬Fits 51 0x6ffffffffffe0 0xf000000000000 0x9900000000000 0x8000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h26
  · intro e0 e1 bit; exact h27
private theorem h29 : ¬Fits 51 0x6ffffffffffc0 0xf780000000000 0x9000000000000 0x8800000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h30 : ¬Fits 51 0x6ffffffffffc0 0xf000000000000 0x9480000000000 0x8800000000008 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 51
private theorem h31 : ¬Fits 51 0x6ffffffffffc0 0xf000000000000 0x9000000000000 0x8c40000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h32 : ¬Fits 51 0x6ffffffffffe0 0xf000000000000 0x9000000000000 0x8800000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 51 0x6fffffffffff0 0xf000000000000 0x9000000000000 0x8000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 51 0x7fffffffffff0 0xf000000000000 0x9000000000000 0x8000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 51 0x7fffffffffff8 0xf000000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h36 : ¬Fits 51 0x7ffffffffff80 0xdfffb00000000 0xa000000000000 0x8000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h37 : ¬Fits 51 0x7ffffffffff80 0xdfec000000000 0xa280000000000 0x8000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 51
private theorem h38 : ¬Fits 51 0x7ffffffffff80 0xdfec000000000 0xa000000000000 0x8200000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 51
private theorem h39 : ¬Fits 51 0x7ffffffffffc0 0xdfec000000000 0xa000000000000 0x8000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h37
  · intro e0 e1 bit; exact h38
private theorem h40 : ¬Fits 51 0x7ffffffffffc0 0xdd80000000000 0xa500000000000 0x8000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 51
private theorem h41 : ¬Fits 51 0x7ffffffffffc0 0xdd80000000000 0xa000000000000 0x8400000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 51
private theorem h42 : ¬Fits 51 0x7ffffffffffe0 0xdd80000000000 0xa000000000000 0x8000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h39
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 51 0x77fffffffffc0 0xdec0000000000 0xaa00000000000 0x8000000000010 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 51
private theorem h44 : ¬Fits 51 0x77fffffffffc0 0xd800000000000 0xaf50000000000 0x8000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h45 : ¬Fits 51 0x77fffffffffc0 0xd800000000000 0xaa00000000000 0x8400000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h46 : ¬Fits 51 0x77fffffffffe0 0xd800000000000 0xaa00000000000 0x8000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h47 : ¬Fits 51 0x7ffffffffffe0 0xd800000000000 0xaa00000000000 0x8000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 51 0x77fffffffffc0 0xdec0000000000 0xa000000000014 0x8800000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 51
private theorem h49 : ¬Fits 51 0x77fffffffffc0 0xd800000000000 0xa500000000014 0x8800000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h50 : ¬Fits 51 0x77fffffffffc0 0xd800000000000 0xa000000000014 0x8c40000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h51 : ¬Fits 51 0x77fffffffffe0 0xd800000000000 0xa000000000014 0x8800000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 51 0x7ffffffffffe0 0xd800000000000 0xa000000000000 0x8800000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h53 : ¬Fits 51 0x7fffffffffff0 0xd800000000000 0xa000000000000 0x8000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h42
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 51 0x7bfffffffffc0 0xce60000000000 0xb400000000000 0x8000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h55 : ¬Fits 51 0x7bfffffffffc0 0xcc00000000000 0xb5a0000000000 0x8000000000020 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 51
private theorem h56 : ¬Fits 51 0x7bfffffffffe0 0xcc00000000000 0xb400000000000 0x8000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h57 : ¬Fits 51 0x7ffffffffffe0 0xcc00000000000 0xb400000000000 0x8000000000000 := by
  apply split (p:=46) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 51 0x7ffffffffffc0 0xc600000000000 0xbf40000000000 0x8000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 51
private theorem h59 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xbffa000000000 0x8000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h60 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xbf40000000000 0x8400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h61 : ¬Fits 51 0x7ffffffffffe0 0xc000000000000 0xbf40000000000 0x8000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 51 0x7ffffffffffc0 0xc600000000000 0xb400000000000 0x8800000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 51
private theorem h63 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xb5a0000000000 0x8800000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h64 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xb400000000000 0x8c40000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h65 : ¬Fits 51 0x7ffffffffffe0 0xc000000000000 0xb400000000000 0x8800000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 51 0x7fffffffffff0 0xc000000000000 0xb400000000000 0x8000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 51 0x7ffffffffffc0 0xce60000000000 0xa000000000000 0x9000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h68 : ¬Fits 51 0x7ffffffffffc0 0xcc00000000000 0xa500000000000 0x9000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 51
private theorem h69 : ¬Fits 51 0x7ffffffffffc0 0xcc00000000000 0xa000000000000 0x9480000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h70 : ¬Fits 51 0x7ffffffffffe0 0xcc00000000000 0xa000000000000 0x9000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 51 0x7ffffffffffc0 0xc600000000000 0xaa00000000000 0x9000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h72 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xaf50000000000 0x9000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h73 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xaa00000000000 0x9480000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h74 : ¬Fits 51 0x7ffffffffffe0 0xc000000000000 0xaa00000000000 0x9000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 51 0x7ffffffffffc0 0xc600000000000 0xa000000000000 0x9900000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h76 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xa500000000000 0x9900000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 51
private theorem h77 : ¬Fits 51 0x7ffffffffffc0 0xc000000000000 0xa000000000000 0x9dc8000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 51
private theorem h78 : ¬Fits 51 0x7ffffffffffe0 0xc000000000000 0xa000000000000 0x9900000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h75
  · intro e0 bit; exact h76
  · intro e0 e1 bit; exact h77
private theorem h79 : ¬Fits 51 0x7fffffffffff0 0xc000000000000 0xa000000000000 0x9000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h70
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 51 0x7fffffffffff8 0xc000000000000 0xa000000000000 0x8000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h79
private theorem h81 : ¬Fits 51 0x7fffffffffffc 0xc000000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h80
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h82 : ¬Fits 51 0x7fffffffffffe 0x8000000000000 0x8000000000000 0x8000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 51 3 := initial h82
end DxLow51

namespace DxLow52
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 52 0xfffffffffff80 0x1fffff80000000 0x10000000000000 0x10000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h1 : ¬Fits 52 0xfffffffffff80 0x1fffe000000000 0x10400000000000 0x10000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 52
private theorem h2 : ¬Fits 52 0xfffffffffffc0 0x1fffe000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 52 0xf7fffffffff80 0x1ffff000000000 0x10800000000000 0x10000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h4 : ¬Fits 52 0xf7fffffffff80 0x1ffc0000000000 0x10c20000000000 0x10000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h5 : ¬Fits 52 0xf7fffffffff80 0x1ffc0000000000 0x10800000000000 0x10400000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h6 : ¬Fits 52 0xf7fffffffffc0 0x1ffc0000000000 0x10800000000000 0x10000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 52 0xfffffffffffc0 0x1ffc0000000000 0x10800000000000 0x10000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 52 0xfffffffffffe0 0x1ffc0000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 52 0xeffffffffff80 0x1ffff800000000 0x11000000000000 0x10000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h10 : ¬Fits 52 0xeffffffffff80 0x1ffe0000000000 0x11440000000000 0x10000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h11 : ¬Fits 52 0xeffffffffff80 0x1ffe0000000000 0x11000000000000 0x10400000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h12 : ¬Fits 52 0xeffffffffffc0 0x1ffe0000000000 0x11000000000000 0x10000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 52 0xe7fffffffff80 0x1fff0000000000 0x11880000000000 0x10000000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h14 : ¬Fits 52 0xe7fffffffff80 0x1fc00000000000 0x11ce2000000000 0x10000000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h15 : ¬Fits 52 0xe7fffffffff80 0x1fc00000000000 0x11880000000000 0x10400000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h16 : ¬Fits 52 0xe7fffffffffc0 0x1fc00000000000 0x11880000000000 0x10000000000030 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 52 0xeffffffffffc0 0x1fc00000000000 0x11880000000000 0x10000000000010 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 52 0xe7fffffffff80 0x1fff0000000000 0x11000000000022 0x10800000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h19 : ¬Fits 52 0xe7fffffffff80 0x1fc00000000000 0x11440000000022 0x10800000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 52
private theorem h20 : ¬Fits 52 0xe7fffffffff80 0x1fc00000000000 0x11000000000022 0x10c20000000010 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 52
private theorem h21 : ¬Fits 52 0xe7fffffffffc0 0x1fc00000000000 0x11000000000022 0x10800000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 52 0xeffffffffffc0 0x1fc00000000000 0x11000000000000 0x10800000000010 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 52 0xeffffffffffe0 0x1fc00000000000 0x11000000000000 0x10000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 52 0xfffffffffffe0 0x1fc00000000000 0x11000000000000 0x10000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 52 0xffffffffffff0 0x1fc00000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h26 : ¬Fits 52 0xdffffffffff80 0x1ffffc00000000 0x12000000000000 0x10000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h27 : ¬Fits 52 0xdffffffffff80 0x1fff0000000000 0x12480000000000 0x10000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h28 : ¬Fits 52 0xdffffffffff80 0x1fff0000000000 0x12000000000000 0x10400000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h29 : ¬Fits 52 0xdffffffffffc0 0x1fff0000000000 0x12000000000000 0x10000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 52 0xdffffffffffc0 0x1fe00000000000 0x12900000000000 0x10000000000008 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 52
private theorem h31 : ¬Fits 52 0xdffffffffffc0 0x1fe00000000000 0x12000000000000 0x10800000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 52
private theorem h32 : ¬Fits 52 0xdffffffffffe0 0x1fe00000000000 0x12000000000000 0x10000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h31
private theorem h33 : ¬Fits 52 0xdffffffffffc0 0x1ef00000000000 0x13200000000000 0x10000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h34 : ¬Fits 52 0xdffffffffffc0 0x1e000000000000 0x13b90000000000 0x10000000000008 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 52
private theorem h35 : ¬Fits 52 0xdffffffffffc0 0x1e000000000000 0x13200000000000 0x10800000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h36 : ¬Fits 52 0xdffffffffffe0 0x1e000000000000 0x13200000000000 0x10000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 52 0xdffffffffffc0 0x1ef00000000000 0x12000000000000 0x11000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h38 : ¬Fits 52 0xdffffffffffc0 0x1e000000000000 0x12900000000000 0x11000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h39 : ¬Fits 52 0xdffffffffffc0 0x1e000000000000 0x12000000000000 0x11880000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h40 : ¬Fits 52 0xdffffffffffe0 0x1e000000000000 0x12000000000000 0x11000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 52 0xdfffffffffff0 0x1e000000000000 0x12000000000000 0x10000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h40
private theorem h42 : ¬Fits 52 0xffffffffffff0 0x1e000000000000 0x12000000000000 0x10000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h41
private theorem h43 : ¬Fits 52 0xffffffffffff8 0x1e000000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h44 : ¬Fits 52 0xfffffffffff80 0x1bfff600000000 0x14000000000000 0x10000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h45 : ¬Fits 52 0xfffffffffff80 0x1bfd8000000000 0x14500000000000 0x10000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 52
private theorem h46 : ¬Fits 52 0xfffffffffff80 0x1bfd8000000000 0x14000000000000 0x10400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h47 : ¬Fits 52 0xfffffffffffc0 0x1bfd8000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 52 0xfffffffffffc0 0x1bb00000000000 0x14a00000000000 0x10000000000000 := by
  exact closes_sound 27 _ _ _ _ (by decide +kernel) 52
private theorem h49 : ¬Fits 52 0xfffffffffffc0 0x1bb00000000000 0x14000000000000 0x10800000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h50 : ¬Fits 52 0xfffffffffffe0 0x1bb00000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h49
private theorem h51 : ¬Fits 52 0xeffffffffffc0 0x1bd80000000000 0x15400000000000 0x10000000000010 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 52
private theorem h52 : ¬Fits 52 0xeffffffffffc0 0x1b000000000000 0x15ea0000000000 0x10000000000010 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 52
private theorem h53 : ¬Fits 52 0xeffffffffffc0 0x1b000000000000 0x15400000000000 0x10800000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h54 : ¬Fits 52 0xeffffffffffe0 0x1b000000000000 0x15400000000000 0x10000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 52 0xfffffffffffe0 0x1b000000000000 0x15400000000000 0x10000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h54
private theorem h56 : ¬Fits 52 0xeffffffffffc0 0x1bd80000000000 0x14000000000014 0x11000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h57 : ¬Fits 52 0xeffffffffffc0 0x1b000000000000 0x14a00000000014 0x11000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h58 : ¬Fits 52 0xeffffffffffc0 0x1b000000000000 0x14000000000014 0x11880000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h59 : ¬Fits 52 0xeffffffffffe0 0x1b000000000000 0x14000000000014 0x11000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h56
  · intro e0 bit; exact h57
  · intro e0 e1 bit; exact h58
private theorem h60 : ¬Fits 52 0xfffffffffffe0 0x1b000000000000 0x14000000000000 0x11000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h61 : ¬Fits 52 0xffffffffffff0 0x1b000000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 52 0xf7fffffffffc0 0x19cc0000000000 0x16800000000000 0x10000000000020 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 52
private theorem h63 : ¬Fits 52 0xf7fffffffffc0 0x19800000000000 0x16b40000000000 0x10000000000020 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 52
private theorem h64 : ¬Fits 52 0xf7fffffffffe0 0x19800000000000 0x16800000000000 0x10000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h65 : ¬Fits 52 0xfffffffffffe0 0x19800000000000 0x16800000000000 0x10000000000000 := by
  apply split (p:=47) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 52 0xfffffffffffc0 0x18c00000000000 0x17e80000000000 0x10000000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 52
private theorem h67 : ¬Fits 52 0xfffffffffff80 0x18600000000000 0x17ff4000000000 0x10000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h68 : ¬Fits 52 0xfffffffffff80 0x18000000000000 0x17fffd00000000 0x10000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h69 : ¬Fits 52 0xfffffffffff80 0x18000000000000 0x17ff4000000000 0x10400000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h70 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x17ff4000000000 0x10000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x17e80000000000 0x10800000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 52
private theorem h72 : ¬Fits 52 0xfffffffffffe0 0x18000000000000 0x17e80000000000 0x10000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 52 0xfffffffffffc0 0x18c00000000000 0x16800000000000 0x11000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h74 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x16b40000000000 0x11000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h75 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x16800000000000 0x11880000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h76 : ¬Fits 52 0xfffffffffffe0 0x18000000000000 0x16800000000000 0x11000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h74
  · intro e0 e1 bit; exact h75
private theorem h77 : ¬Fits 52 0xffffffffffff0 0x18000000000000 0x16800000000000 0x10000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 52 0xfffffffffffc0 0x19cc0000000000 0x14000000000000 0x12000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 52
private theorem h79 : ¬Fits 52 0xfffffffffffc0 0x19800000000000 0x14a00000000000 0x12000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h80 : ¬Fits 52 0xfffffffffffc0 0x19800000000000 0x14000000000000 0x12900000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h81 : ¬Fits 52 0xfffffffffffe0 0x19800000000000 0x14000000000000 0x12000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h78
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h80
private theorem h82 : ¬Fits 52 0xfffffffffffc0 0x18c00000000000 0x15400000000000 0x12000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h83 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x15ea0000000000 0x12000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h84 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x15400000000000 0x12900000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h85 : ¬Fits 52 0xfffffffffffe0 0x18000000000000 0x15400000000000 0x12000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h82
  · intro e0 bit; exact h83
  · intro e0 e1 bit; exact h84
private theorem h86 : ¬Fits 52 0xfffffffffffc0 0x18c00000000000 0x14000000000000 0x13200000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 52
private theorem h87 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x14a00000000000 0x13200000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h88 : ¬Fits 52 0xfffffffffffc0 0x18000000000000 0x14000000000000 0x13b90000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 52
private theorem h89 : ¬Fits 52 0xfffffffffffe0 0x18000000000000 0x14000000000000 0x13200000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h87
  · intro e0 e1 bit; exact h88
private theorem h90 : ¬Fits 52 0xffffffffffff0 0x18000000000000 0x14000000000000 0x12000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h81
  · intro e0 bit; exact h85
  · intro e0 e1 bit; exact h89
private theorem h91 : ¬Fits 52 0xffffffffffff8 0x18000000000000 0x14000000000000 0x10000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h61
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 52 0xffffffffffffc 0x18000000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h93 : ¬Fits 52 0xffffffffffffe 0x10000000000000 0x10000000000000 0x10000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 52 3 := initial h93
end DxLow52

namespace DxLow53
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 53 0x1fffffffffff80 0x3fffff00000000 0x20000000000000 0x20000000000000 := by
  exact closes_sound 27 _ _ _ _ (by decide +kernel) 53
private theorem h1 : ¬Fits 53 0x1fffffffffff80 0x3fffc000000000 0x20800000000000 0x20000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 53
private theorem h2 : ¬Fits 53 0x1fffffffffffc0 0x3fffc000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 53 0x1effffffffff80 0x3fffe000000000 0x21000000000000 0x20000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h4 : ¬Fits 53 0x1effffffffff80 0x3ff80000000000 0x21840000000000 0x20000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h5 : ¬Fits 53 0x1effffffffff80 0x3ff80000000000 0x21000000000000 0x20800000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h6 : ¬Fits 53 0x1effffffffffc0 0x3ff80000000000 0x21000000000000 0x20000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 53 0x1fffffffffffc0 0x3ff80000000000 0x21000000000000 0x20000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 53 0x1fffffffffffe0 0x3ff80000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 53 0x1dffffffffff80 0x3ffff000000000 0x22000000000000 0x20000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h10 : ¬Fits 53 0x1dffffffffff80 0x3ffc0000000000 0x22880000000000 0x20000000000010 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 53
private theorem h11 : ¬Fits 53 0x1dffffffffff80 0x3ffc0000000000 0x22000000000000 0x20800000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h12 : ¬Fits 53 0x1dffffffffffc0 0x3ffc0000000000 0x22000000000000 0x20000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 53 0x1cffffffffff80 0x3ffe0000000000 0x23100000000000 0x20000000000030 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h14 : ¬Fits 53 0x1cffffffffff80 0x3f800000000000 0x239c4000000000 0x20000000000030 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h15 : ¬Fits 53 0x1cffffffffff80 0x3f800000000000 0x23100000000000 0x20800000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h16 : ¬Fits 53 0x1cffffffffffc0 0x3f800000000000 0x23100000000000 0x20000000000030 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 53 0x1dffffffffffc0 0x3f800000000000 0x23100000000000 0x20000000000010 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 53 0x1cffffffffff80 0x3ffe0000000000 0x22000000000022 0x21000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h19 : ¬Fits 53 0x1cffffffffff80 0x3f800000000000 0x22880000000022 0x21000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 53
private theorem h20 : ¬Fits 53 0x1cffffffffff80 0x3f800000000000 0x22000000000022 0x21840000000010 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 53
private theorem h21 : ¬Fits 53 0x1cffffffffffc0 0x3f800000000000 0x22000000000022 0x21000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 53 0x1dffffffffffc0 0x3f800000000000 0x22000000000000 0x21000000000010 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 53 0x1dffffffffffe0 0x3f800000000000 0x22000000000000 0x20000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 53 0x1fffffffffffe0 0x3f800000000000 0x22000000000000 0x20000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 53 0x1ffffffffffff0 0x3f800000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h26 : ¬Fits 53 0x1bffffffffff80 0x3ffff800000000 0x24000000000000 0x20000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h27 : ¬Fits 53 0x1bffffffffff80 0x3ffe0000000000 0x24900000000000 0x20000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h28 : ¬Fits 53 0x1bffffffffff80 0x3ffe0000000000 0x24000000000000 0x20800000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h29 : ¬Fits 53 0x1bffffffffffc0 0x3ffe0000000000 0x24000000000000 0x20000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 53 0x1bffffffffffc0 0x3fc00000000000 0x25200000000000 0x20000000000008 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 53
private theorem h31 : ¬Fits 53 0x1affffffffff80 0x3fff0000000000 0x24000000000024 0x21000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h32 : ¬Fits 53 0x1affffffffff80 0x3fc00000000000 0x24900000000024 0x21000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h33 : ¬Fits 53 0x1affffffffff80 0x3fc00000000000 0x24000000000024 0x21840000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h34 : ¬Fits 53 0x1affffffffffc0 0x3fc00000000000 0x24000000000024 0x21000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h32
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 53 0x1bffffffffffc0 0x3fc00000000000 0x24000000000000 0x21000000000008 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h36 : ¬Fits 53 0x1bffffffffffe0 0x3fc00000000000 0x24000000000000 0x20000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact h35
private theorem h37 : ¬Fits 53 0x1bffffffffffc0 0x3de00000000000 0x26400000000000 0x20000000000008 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 53
private theorem h38 : ¬Fits 53 0x1bffffffffffc0 0x3c000000000000 0x27720000000000 0x20000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h39 : ¬Fits 53 0x1bffffffffffc0 0x3c000000000000 0x26400000000000 0x21000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h40 : ¬Fits 53 0x1bffffffffffe0 0x3c000000000000 0x26400000000000 0x20000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 53 0x1bffffffffff80 0x3df78000000000 0x24000000000000 0x22000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h42 : ¬Fits 53 0x1bffffffffff80 0x3de00000000000 0x24900000000000 0x22000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h43 : ¬Fits 53 0x1bffffffffff80 0x3de00000000000 0x24000000000000 0x22880000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h44 : ¬Fits 53 0x1bffffffffffc0 0x3de00000000000 0x24000000000000 0x22000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 53 0x1bffffffffffc0 0x3c000000000000 0x25200000000000 0x22000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h46 : ¬Fits 53 0x1bffffffffffc0 0x3c000000000000 0x24000000000000 0x23100000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h47 : ¬Fits 53 0x1bffffffffffe0 0x3c000000000000 0x24000000000000 0x22000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h44
  · intro e0 bit; exact h45
  · intro e0 e1 bit; exact h46
private theorem h48 : ¬Fits 53 0x1bfffffffffff0 0x3c000000000000 0x24000000000000 0x20000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h40
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 53 0x1ffffffffffff0 0x3c000000000000 0x24000000000000 0x20000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h48
private theorem h50 : ¬Fits 53 0x1ffffffffffff8 0x3c000000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h51 : ¬Fits 53 0x1fffffffffff80 0x37ffec00000000 0x28000000000000 0x20000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h52 : ¬Fits 53 0x1fffffffffff80 0x37fb0000000000 0x28a00000000000 0x20000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 53
private theorem h53 : ¬Fits 53 0x1fffffffffff80 0x37fb0000000000 0x28000000000000 0x20800000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h54 : ¬Fits 53 0x1fffffffffffc0 0x37fb0000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h51
  · intro e0 bit; exact h52
  · intro e0 e1 bit; exact h53
private theorem h55 : ¬Fits 53 0x1fffffffffffc0 0x37600000000000 0x29400000000000 0x20000000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 53
private theorem h56 : ¬Fits 53 0x1fffffffffffc0 0x37600000000000 0x28000000000000 0x21000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h57 : ¬Fits 53 0x1fffffffffffe0 0x37600000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits 53 0x1dffffffffffc0 0x37b00000000000 0x2a800000000000 0x20000000000010 := by
  exact closes_sound 31 _ _ _ _ (by decide +kernel) 53
private theorem h59 : ¬Fits 53 0x1dffffffffffc0 0x36000000000000 0x2bd40000000000 0x20000000000010 := by
  exact closes_sound 27 _ _ _ _ (by decide +kernel) 53
private theorem h60 : ¬Fits 53 0x1dffffffffffc0 0x36000000000000 0x2a800000000000 0x21000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h61 : ¬Fits 53 0x1dffffffffffe0 0x36000000000000 0x2a800000000000 0x20000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h62 : ¬Fits 53 0x1fffffffffffe0 0x36000000000000 0x2a800000000000 0x20000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h61
private theorem h63 : ¬Fits 53 0x1dffffffffffc0 0x37b00000000000 0x28000000000014 0x22000000000000 := by
  exact closes_sound 27 _ _ _ _ (by decide +kernel) 53
private theorem h64 : ¬Fits 53 0x1dffffffffffc0 0x36000000000000 0x29400000000014 0x22000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h65 : ¬Fits 53 0x1dffffffffffc0 0x36000000000000 0x28000000000014 0x23100000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h66 : ¬Fits 53 0x1dffffffffffe0 0x36000000000000 0x28000000000014 0x22000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits 53 0x1fffffffffffe0 0x36000000000000 0x28000000000000 0x22000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h68 : ¬Fits 53 0x1ffffffffffff0 0x36000000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h62
  · intro e0 e1 bit; exact h67
private theorem h69 : ¬Fits 53 0x1effffffffffc0 0x33980000000000 0x2d000000000000 0x20000000000020 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 53
private theorem h70 : ¬Fits 53 0x1effffffffffc0 0x33000000000000 0x2d680000000000 0x20000000000020 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 53
private theorem h71 : ¬Fits 53 0x1effffffffffe0 0x33000000000000 0x2d000000000000 0x20000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h69
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h72 : ¬Fits 53 0x1fffffffffffe0 0x33000000000000 0x2d000000000000 0x20000000000000 := by
  apply split (p:=48) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h71
private theorem h73 : ¬Fits 53 0x1fffffffffffc0 0x31800000000000 0x2fd00000000000 0x20000000000000 := by
  exact closes_sound 29 _ _ _ _ (by decide +kernel) 53
private theorem h74 : ¬Fits 53 0x1fffffffffff80 0x30c00000000000 0x2ffe8000000000 0x20000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h75 : ¬Fits 53 0x1fffffffffff80 0x30000000000000 0x2ffffa00000000 0x20000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h76 : ¬Fits 53 0x1fffffffffff80 0x30000000000000 0x2ffe8000000000 0x20800000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h77 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x2ffe8000000000 0x20000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x2fd00000000000 0x21000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 53
private theorem h79 : ¬Fits 53 0x1fffffffffffe0 0x30000000000000 0x2fd00000000000 0x20000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h73
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 53 0x1fffffffffffc0 0x31800000000000 0x2d000000000000 0x22000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h81 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x2d680000000000 0x22000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h82 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x2d000000000000 0x23100000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h83 : ¬Fits 53 0x1fffffffffffe0 0x30000000000000 0x2d000000000000 0x22000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 53 0x1ffffffffffff0 0x30000000000000 0x2d000000000000 0x20000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h72
  · intro e0 bit; exact h79
  · intro e0 e1 bit; exact h83
private theorem h85 : ¬Fits 53 0x1fffffffffffc0 0x33980000000000 0x28000000000000 0x24000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h86 : ¬Fits 53 0x1fffffffffffc0 0x33000000000000 0x29400000000000 0x24000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 53
private theorem h87 : ¬Fits 53 0x1fffffffffffc0 0x33000000000000 0x28000000000000 0x25200000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h88 : ¬Fits 53 0x1fffffffffffe0 0x33000000000000 0x28000000000000 0x24000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h85
  · intro e0 bit; exact h86
  · intro e0 e1 bit; exact h87
private theorem h89 : ¬Fits 53 0x1fffffffffffc0 0x31800000000000 0x2a800000000000 0x24000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h90 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x2bd40000000000 0x24000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h91 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x2a800000000000 0x25200000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 53
private theorem h92 : ¬Fits 53 0x1fffffffffffe0 0x30000000000000 0x2a800000000000 0x24000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h89
  · intro e0 bit; exact h90
  · intro e0 e1 bit; exact h91
private theorem h93 : ¬Fits 53 0x1fffffffffffc0 0x31800000000000 0x28000000000000 0x26400000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h94 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x29400000000000 0x26400000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 53
private theorem h95 : ¬Fits 53 0x1fffffffffffc0 0x30000000000000 0x28000000000000 0x27720000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 53
private theorem h96 : ¬Fits 53 0x1fffffffffffe0 0x30000000000000 0x28000000000000 0x26400000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h93
  · intro e0 bit; exact h94
  · intro e0 e1 bit; exact h95
private theorem h97 : ¬Fits 53 0x1ffffffffffff0 0x30000000000000 0x28000000000000 0x24000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h92
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 53 0x1ffffffffffff8 0x30000000000000 0x28000000000000 0x20000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h68
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 53 0x1ffffffffffffc 0x30000000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h50
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h100 : ¬Fits 53 0x1ffffffffffffe 0x20000000000000 0x20000000000000 0x20000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 53 3 := initial h100
end DxLow53

namespace DxLow54
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 54 0x3fffffffffff80 0x7ffffe00000000 0x40000000000000 0x40000000000000 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 54
private theorem h1 : ¬Fits 54 0x3fffffffffff80 0x7fff8000000000 0x41000000000000 0x40000000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 54
private theorem h2 : ¬Fits 54 0x3fffffffffffc0 0x7fff8000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 54 0x3dffffffffff80 0x7fffc000000000 0x42000000000000 0x40000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h4 : ¬Fits 54 0x3dffffffffff80 0x7ff00000000000 0x43080000000000 0x40000000000020 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h5 : ¬Fits 54 0x3dffffffffff80 0x7ff00000000000 0x42000000000000 0x41000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h6 : ¬Fits 54 0x3dffffffffffc0 0x7ff00000000000 0x42000000000000 0x40000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 54 0x3fffffffffffc0 0x7ff00000000000 0x42000000000000 0x40000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 54 0x3fffffffffffe0 0x7ff00000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 54 0x3bffffffffff80 0x7fffe000000000 0x44000000000000 0x40000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h10 : ¬Fits 54 0x3bffffffffff80 0x7ff80000000000 0x45100000000000 0x40000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h11 : ¬Fits 54 0x3bffffffffff80 0x7ff80000000000 0x44000000000000 0x41000000000010 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h12 : ¬Fits 54 0x3bffffffffffc0 0x7ff80000000000 0x44000000000000 0x40000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 54 0x39ffffffffff80 0x7ffc0000000000 0x46200000000000 0x40000000000030 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h14 : ¬Fits 54 0x39ffffffffff80 0x7f000000000000 0x47388000000000 0x40000000000030 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h15 : ¬Fits 54 0x39ffffffffff80 0x7f000000000000 0x46200000000000 0x41000000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 54
private theorem h16 : ¬Fits 54 0x39ffffffffffc0 0x7f000000000000 0x46200000000000 0x40000000000030 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 54 0x3bffffffffffc0 0x7f000000000000 0x46200000000000 0x40000000000010 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 54 0x39ffffffffff80 0x7ffc0000000000 0x44000000000022 0x42000000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 54
private theorem h19 : ¬Fits 54 0x39ffffffffff80 0x7f000000000000 0x45100000000022 0x42000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h20 : ¬Fits 54 0x39ffffffffff80 0x7f000000000000 0x44000000000022 0x43080000000010 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 54
private theorem h21 : ¬Fits 54 0x39ffffffffffc0 0x7f000000000000 0x44000000000022 0x42000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 54 0x3bffffffffffc0 0x7f000000000000 0x44000000000000 0x42000000000010 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 54 0x3bffffffffffe0 0x7f000000000000 0x44000000000000 0x40000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 54 0x3fffffffffffe0 0x7f000000000000 0x44000000000000 0x40000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 54 0x3ffffffffffff0 0x7f000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h26 : ¬Fits 54 0x37ffffffffff80 0x7ffff000000000 0x48000000000000 0x40000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h27 : ¬Fits 54 0x37ffffffffff80 0x7ffc0000000000 0x49200000000000 0x40000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h28 : ¬Fits 54 0x37ffffffffff80 0x7ffc0000000000 0x48000000000000 0x41000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h29 : ¬Fits 54 0x37ffffffffffc0 0x7ffc0000000000 0x48000000000000 0x40000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 54 0x35ffffffffff80 0x7ffe0000000000 0x4a400000000000 0x40000000000028 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h31 : ¬Fits 54 0x35ffffffffff80 0x7f800000000000 0x4b690000000000 0x40000000000028 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 54
private theorem h32 : ¬Fits 54 0x35ffffffffff80 0x7f800000000000 0x4a400000000000 0x41000000000028 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 54
private theorem h33 : ¬Fits 54 0x35ffffffffffc0 0x7f800000000000 0x4a400000000000 0x40000000000028 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 54 0x37ffffffffffc0 0x7f800000000000 0x4a400000000000 0x40000000000008 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 54 0x35ffffffffff80 0x7ffe0000000000 0x48000000000024 0x42000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h36 : ¬Fits 54 0x35ffffffffff80 0x7f800000000000 0x49200000000024 0x42000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h37 : ¬Fits 54 0x35ffffffffff80 0x7f800000000000 0x48000000000024 0x43080000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h38 : ¬Fits 54 0x35ffffffffffc0 0x7f800000000000 0x48000000000024 0x42000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 54 0x37ffffffffffc0 0x7f800000000000 0x48000000000000 0x42000000000008 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h40 : ¬Fits 54 0x37ffffffffffe0 0x7f800000000000 0x48000000000000 0x40000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 54 0x37ffffffffffc0 0x7bc00000000000 0x4c800000000000 0x40000000000008 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 54
private theorem h42 : ¬Fits 54 0x37ffffffffffc0 0x78000000000000 0x4ee40000000000 0x40000000000008 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 54
private theorem h43 : ¬Fits 54 0x37ffffffffffc0 0x78000000000000 0x4c800000000000 0x42000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h44 : ¬Fits 54 0x37ffffffffffe0 0x78000000000000 0x4c800000000000 0x40000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 54 0x37ffffffffff80 0x7bef0000000000 0x48000000000000 0x44000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h46 : ¬Fits 54 0x37ffffffffff80 0x7bc00000000000 0x49200000000000 0x44000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h47 : ¬Fits 54 0x37ffffffffff80 0x7bc00000000000 0x48000000000000 0x45100000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h48 : ¬Fits 54 0x37ffffffffffc0 0x7bc00000000000 0x48000000000000 0x44000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 54 0x37ffffffffffc0 0x78000000000000 0x4a400000000000 0x44000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h50 : ¬Fits 54 0x37ffffffffffc0 0x78000000000000 0x48000000000000 0x46200000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h51 : ¬Fits 54 0x37ffffffffffe0 0x78000000000000 0x48000000000000 0x44000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 54 0x37fffffffffff0 0x78000000000000 0x48000000000000 0x40000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 54 0x3ffffffffffff0 0x78000000000000 0x48000000000000 0x40000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 54 0x3ffffffffffff8 0x78000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h55 : ¬Fits 54 0x3fffffffffff80 0x6fffd800000000 0x50000000000000 0x40000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h56 : ¬Fits 54 0x3fffffffffff80 0x6ff60000000000 0x51400000000000 0x40000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h57 : ¬Fits 54 0x3fffffffffff80 0x6ff60000000000 0x50000000000000 0x41000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h58 : ¬Fits 54 0x3fffffffffffc0 0x6ff60000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 54 0x3fffffffffffc0 0x6ec00000000000 0x52800000000000 0x40000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 54
private theorem h60 : ¬Fits 54 0x3dffffffffff80 0x6ffb0000000000 0x50000000000028 0x42000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h61 : ¬Fits 54 0x3dffffffffff80 0x6ec00000000000 0x51400000000028 0x42000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h62 : ¬Fits 54 0x3dffffffffff80 0x6ec00000000000 0x50000000000028 0x43080000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h63 : ¬Fits 54 0x3dffffffffffc0 0x6ec00000000000 0x50000000000028 0x42000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 54 0x3fffffffffffc0 0x6ec00000000000 0x50000000000000 0x42000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h65 : ¬Fits 54 0x3fffffffffffe0 0x6ec00000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 54 0x3bffffffffffc0 0x6f600000000000 0x55000000000000 0x40000000000010 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 54
private theorem h67 : ¬Fits 54 0x3bffffffffffc0 0x6c000000000000 0x57a80000000000 0x40000000000010 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 54
private theorem h68 : ¬Fits 54 0x3bffffffffffc0 0x6c000000000000 0x55000000000000 0x42000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h69 : ¬Fits 54 0x3bffffffffffe0 0x6c000000000000 0x55000000000000 0x40000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 54 0x3fffffffffffe0 0x6c000000000000 0x55000000000000 0x40000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 54 0x3bffffffffff80 0x6ffd8000000000 0x50000000000014 0x44000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 54
private theorem h72 : ¬Fits 54 0x3bffffffffff80 0x6f600000000000 0x51400000000014 0x44000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h73 : ¬Fits 54 0x3bffffffffff80 0x6f600000000000 0x50000000000014 0x45100000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h74 : ¬Fits 54 0x3bffffffffffc0 0x6f600000000000 0x50000000000014 0x44000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 54 0x3bffffffffffc0 0x6c000000000000 0x52800000000014 0x44000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h76 : ¬Fits 54 0x3bffffffffffc0 0x6c000000000000 0x50000000000014 0x46200000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h77 : ¬Fits 54 0x3bffffffffffe0 0x6c000000000000 0x50000000000014 0x44000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 54 0x3fffffffffffe0 0x6c000000000000 0x50000000000000 0x44000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h79 : ¬Fits 54 0x3ffffffffffff0 0x6c000000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 54 0x3dffffffffff80 0x67bcc000000000 0x5a000000000000 0x40000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h81 : ¬Fits 54 0x3dffffffffff80 0x67300000000000 0x5b680000000000 0x40000000000020 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 54
private theorem h82 : ¬Fits 54 0x3dffffffffff80 0x67300000000000 0x5a000000000000 0x41000000000020 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h83 : ¬Fits 54 0x3dffffffffffc0 0x67300000000000 0x5a000000000000 0x40000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 54 0x3dffffffffffc0 0x66000000000000 0x5ad00000000000 0x40000000000020 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 54
private theorem h85 : ¬Fits 54 0x3dffffffffffe0 0x66000000000000 0x5a000000000000 0x40000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 54 0x3fffffffffffe0 0x66000000000000 0x5a000000000000 0x40000000000000 := by
  apply split (p:=49) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 54 0x3fffffffffffc0 0x63000000000000 0x5fa00000000000 0x40000000000000 := by
  exact closes_sound 29 _ _ _ _ (by decide +kernel) 54
private theorem h88 : ¬Fits 54 0x3fffffffffff80 0x61800000000000 0x5ffd0000000000 0x40000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h89 : ¬Fits 54 0x3fffffffffff80 0x60000000000000 0x5ffff400000000 0x40000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h90 : ¬Fits 54 0x3fffffffffff80 0x60000000000000 0x5ffd0000000000 0x41000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h91 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x5ffd0000000000 0x40000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x5fa00000000000 0x42000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 54
private theorem h93 : ¬Fits 54 0x3fffffffffffe0 0x60000000000000 0x5fa00000000000 0x40000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h92
private theorem h94 : ¬Fits 54 0x3fffffffffffc0 0x63000000000000 0x5a000000000000 0x44000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h95 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x5ad00000000000 0x44000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h96 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x5a000000000000 0x46200000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h97 : ¬Fits 54 0x3fffffffffffe0 0x60000000000000 0x5a000000000000 0x44000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h94
  · intro e0 bit; exact h95
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 54 0x3ffffffffffff0 0x60000000000000 0x5a000000000000 0x40000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact h97
private theorem h99 : ¬Fits 54 0x3fffffffffffc0 0x67300000000000 0x50000000000000 0x48000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h100 : ¬Fits 54 0x3fffffffffffc0 0x66000000000000 0x52800000000000 0x48000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h101 : ¬Fits 54 0x3fffffffffffc0 0x66000000000000 0x50000000000000 0x4a400000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 54
private theorem h102 : ¬Fits 54 0x3fffffffffffe0 0x66000000000000 0x50000000000000 0x48000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h99
  · intro e0 bit; exact h100
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 54 0x3fffffffffffc0 0x63000000000000 0x55000000000000 0x48000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 54
private theorem h104 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x57a80000000000 0x48000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h105 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x55000000000000 0x4a400000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 54
private theorem h106 : ¬Fits 54 0x3fffffffffffe0 0x60000000000000 0x55000000000000 0x48000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 54 0x3fffffffffffc0 0x63000000000000 0x50000000000000 0x4c800000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h108 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x52800000000000 0x4c800000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h109 : ¬Fits 54 0x3fffffffffffc0 0x60000000000000 0x50000000000000 0x4ee40000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 54
private theorem h110 : ¬Fits 54 0x3fffffffffffe0 0x60000000000000 0x50000000000000 0x4c800000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 54 0x3ffffffffffff0 0x60000000000000 0x50000000000000 0x48000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h102
  · intro e0 bit; exact h106
  · intro e0 e1 bit; exact h110
private theorem h112 : ¬Fits 54 0x3ffffffffffff8 0x60000000000000 0x50000000000000 0x40000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h98
  · intro e0 e1 bit; exact h111
private theorem h113 : ¬Fits 54 0x3ffffffffffffc 0x60000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h114 : ¬Fits 54 0x3ffffffffffffe 0x40000000000000 0x40000000000000 0x40000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h113
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 54 3 := initial h114
end DxLow54

namespace DxLow55
open DxLowFirst
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem h0 : ¬Fits 55 0x7fffffffffff80 0xfffffc00000000 0x80000000000000 0x80000000000000 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 55
private theorem h1 : ¬Fits 55 0x7fffffffffff80 0xffff0000000000 0x82000000000000 0x80000000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 55
private theorem h2 : ¬Fits 55 0x7fffffffffffc0 0xffff0000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h0
  · intro e0 bit; exact h1
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h3 : ¬Fits 55 0x7bffffffffff80 0xffff8000000000 0x84000000000000 0x80000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h4 : ¬Fits 55 0x7bffffffffff80 0xffe00000000000 0x86100000000000 0x80000000000020 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h5 : ¬Fits 55 0x7bffffffffff80 0xffe00000000000 0x84000000000000 0x82000000000020 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h6 : ¬Fits 55 0x7bffffffffffc0 0xffe00000000000 0x84000000000000 0x80000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact h5
private theorem h7 : ¬Fits 55 0x7fffffffffffc0 0xffe00000000000 0x84000000000000 0x80000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h6
private theorem h8 : ¬Fits 55 0x7fffffffffffe0 0xffe00000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h9 : ¬Fits 55 0x77ffffffffff80 0xffffc000000000 0x88000000000000 0x80000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h10 : ¬Fits 55 0x77ffffffffff80 0xfff00000000000 0x8a200000000000 0x80000000000010 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 55
private theorem h11 : ¬Fits 55 0x77ffffffffff80 0xfff00000000000 0x88000000000000 0x82000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h12 : ¬Fits 55 0x77ffffffffffc0 0xfff00000000000 0x88000000000000 0x80000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h13 : ¬Fits 55 0x73ffffffffff80 0xfff80000000000 0x8c400000000000 0x80000000000030 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h14 : ¬Fits 55 0x73ffffffffff80 0xfe000000000000 0x8e710000000000 0x80000000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h15 : ¬Fits 55 0x73ffffffffff80 0xfe000000000000 0x8c400000000000 0x82000000000030 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h16 : ¬Fits 55 0x73ffffffffffc0 0xfe000000000000 0x8c400000000000 0x80000000000030 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits 55 0x77ffffffffffc0 0xfe000000000000 0x8c400000000000 0x80000000000010 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h16
private theorem h18 : ¬Fits 55 0x73ffffffffff80 0xfff80000000000 0x88000000000022 0x84000000000010 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h19 : ¬Fits 55 0x73ffffffffff80 0xfe000000000000 0x8a200000000022 0x84000000000010 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h20 : ¬Fits 55 0x73ffffffffff80 0xfe000000000000 0x88000000000022 0x86100000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h21 : ¬Fits 55 0x73ffffffffffc0 0xfe000000000000 0x88000000000022 0x84000000000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h22 : ¬Fits 55 0x77ffffffffffc0 0xfe000000000000 0x88000000000000 0x84000000000010 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h23 : ¬Fits 55 0x77ffffffffffe0 0xfe000000000000 0x88000000000000 0x80000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h22
private theorem h24 : ¬Fits 55 0x7fffffffffffe0 0xfe000000000000 0x88000000000000 0x80000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h23
private theorem h25 : ¬Fits 55 0x7ffffffffffff0 0xfe000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h26 : ¬Fits 55 0x6fffffffffff80 0xffffe000000000 0x90000000000000 0x80000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h27 : ¬Fits 55 0x6fffffffffff80 0xfff80000000000 0x92400000000000 0x80000000000008 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 55
private theorem h28 : ¬Fits 55 0x6fffffffffff80 0xfff80000000000 0x90000000000000 0x82000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h29 : ¬Fits 55 0x6fffffffffffc0 0xfff80000000000 0x90000000000000 0x80000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h26
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h28
private theorem h30 : ¬Fits 55 0x6bffffffffff80 0xfffc0000000000 0x94800000000000 0x80000000000028 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h31 : ¬Fits 55 0x6bffffffffff80 0xff000000000000 0x96d20000000000 0x80000000000028 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 55
private theorem h32 : ¬Fits 55 0x6bffffffffff80 0xff000000000000 0x94800000000000 0x82000000000028 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h33 : ¬Fits 55 0x6bffffffffffc0 0xff000000000000 0x94800000000000 0x80000000000028 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h30
  · intro e0 bit; exact h31
  · intro e0 e1 bit; exact h32
private theorem h34 : ¬Fits 55 0x6fffffffffffc0 0xff000000000000 0x94800000000000 0x80000000000008 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h33
private theorem h35 : ¬Fits 55 0x6bffffffffff80 0xfffc0000000000 0x90000000000024 0x84000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h36 : ¬Fits 55 0x6bffffffffff80 0xff000000000000 0x92400000000024 0x84000000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h37 : ¬Fits 55 0x6bffffffffff80 0xff000000000000 0x90000000000024 0x86100000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h38 : ¬Fits 55 0x6bffffffffffc0 0xff000000000000 0x90000000000024 0x84000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h35
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h37
private theorem h39 : ¬Fits 55 0x6fffffffffffc0 0xff000000000000 0x90000000000000 0x84000000000008 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h38
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h40 : ¬Fits 55 0x6fffffffffffe0 0xff000000000000 0x90000000000000 0x80000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h29
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h39
private theorem h41 : ¬Fits 55 0x6fffffffffffc0 0xf7800000000000 0x99000000000000 0x80000000000008 := by
  exact closes_sound 28 _ _ _ _ (by decide +kernel) 55
private theorem h42 : ¬Fits 55 0x6fffffffffffc0 0xf0000000000000 0x9dc80000000000 0x80000000000008 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 55
private theorem h43 : ¬Fits 55 0x6fffffffffffc0 0xf0000000000000 0x99000000000000 0x84000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h44 : ¬Fits 55 0x6fffffffffffe0 0xf0000000000000 0x99000000000000 0x80000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h41
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact h43
private theorem h45 : ¬Fits 55 0x6fffffffffff80 0xf7de0000000000 0x90000000000000 0x88000000000008 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h46 : ¬Fits 55 0x6fffffffffff80 0xf7800000000000 0x92400000000000 0x88000000000008 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h47 : ¬Fits 55 0x6fffffffffff80 0xf7800000000000 0x90000000000000 0x8a200000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h48 : ¬Fits 55 0x6fffffffffffc0 0xf7800000000000 0x90000000000000 0x88000000000008 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h45
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h47
private theorem h49 : ¬Fits 55 0x6fffffffffffc0 0xf0000000000000 0x94800000000000 0x88000000000008 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h50 : ¬Fits 55 0x6fffffffffffc0 0xf0000000000000 0x90000000000000 0x8c400000000008 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h51 : ¬Fits 55 0x6fffffffffffe0 0xf0000000000000 0x90000000000000 0x88000000000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h52 : ¬Fits 55 0x6ffffffffffff0 0xf0000000000000 0x90000000000000 0x80000000000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h40
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits 55 0x7ffffffffffff0 0xf0000000000000 0x90000000000000 0x80000000000000 := by
  apply split (p:=52) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h52
private theorem h54 : ¬Fits 55 0x7ffffffffffff8 0xf0000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h25
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h55 : ¬Fits 55 0x7fffffffffff80 0xdfffb000000000 0xa0000000000000 0x80000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h56 : ¬Fits 55 0x7fffffffffff80 0xdfec0000000000 0xa2800000000000 0x80000000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 55
private theorem h57 : ¬Fits 55 0x7fffffffffff80 0xdfec0000000000 0xa0000000000000 0x82000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h58 : ¬Fits 55 0x7fffffffffffc0 0xdfec0000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h55
  · intro e0 bit; exact h56
  · intro e0 e1 bit; exact h57
private theorem h59 : ¬Fits 55 0x7fffffffffffc0 0xdd800000000000 0xa5000000000000 0x80000000000000 := by
  exact closes_sound 27 _ _ _ _ (by decide +kernel) 55
private theorem h60 : ¬Fits 55 0x7bffffffffff80 0xdff60000000000 0xa0000000000028 0x84000000000000 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h61 : ¬Fits 55 0x7bffffffffff80 0xdd800000000000 0xa2800000000028 0x84000000000000 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 55
private theorem h62 : ¬Fits 55 0x7bffffffffff80 0xdd800000000000 0xa0000000000028 0x86100000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h63 : ¬Fits 55 0x7bffffffffffc0 0xdd800000000000 0xa0000000000028 0x84000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h60
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h64 : ¬Fits 55 0x7fffffffffffc0 0xdd800000000000 0xa0000000000000 0x84000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h63
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h65 : ¬Fits 55 0x7fffffffffffe0 0xdd800000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h64
private theorem h66 : ¬Fits 55 0x77ffffffffffc0 0xdec00000000000 0xaa000000000000 0x80000000000010 := by
  exact closes_sound 30 _ _ _ _ (by decide +kernel) 55
private theorem h67 : ¬Fits 55 0x77ffffffffffc0 0xd8000000000000 0xaf500000000000 0x80000000000010 := by
  exact closes_sound 27 _ _ _ _ (by decide +kernel) 55
private theorem h68 : ¬Fits 55 0x77ffffffffffc0 0xd8000000000000 0xaa000000000000 0x84000000000010 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h69 : ¬Fits 55 0x77ffffffffffe0 0xd8000000000000 0xaa000000000000 0x80000000000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h66
  · intro e0 bit; exact h67
  · intro e0 e1 bit; exact h68
private theorem h70 : ¬Fits 55 0x7fffffffffffe0 0xd8000000000000 0xaa000000000000 0x80000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits 55 0x77ffffffffff80 0xdffb0000000000 0xa0000000000014 0x88000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h72 : ¬Fits 55 0x77ffffffffff80 0xdec00000000000 0xa2800000000014 0x88000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h73 : ¬Fits 55 0x77ffffffffff80 0xdec00000000000 0xa0000000000014 0x8a200000000000 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 55
private theorem h74 : ¬Fits 55 0x77ffffffffffc0 0xdec00000000000 0xa0000000000014 0x88000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h75 : ¬Fits 55 0x77ffffffffffc0 0xd8000000000000 0xa5000000000014 0x88000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h76 : ¬Fits 55 0x77ffffffffffc0 0xd8000000000000 0xa0000000000014 0x8c400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h77 : ¬Fits 55 0x77ffffffffffe0 0xd8000000000000 0xa0000000000014 0x88000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h74
  · intro e0 bit; exact h75
  · intro e0 e1 bit; exact h76
private theorem h78 : ¬Fits 55 0x7fffffffffffe0 0xd8000000000000 0xa0000000000000 0x88000000000000 := by
  apply split (p:=51) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact h77
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h79 : ¬Fits 55 0x7ffffffffffff0 0xd8000000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h65
  · intro e0 bit; exact h70
  · intro e0 e1 bit; exact h78
private theorem h80 : ¬Fits 55 0x7bffffffffff80 0xcf798000000000 0xb4000000000000 0x80000000000020 := by
  exact closes_sound 20 _ _ _ _ (by decide +kernel) 55
private theorem h81 : ¬Fits 55 0x7bffffffffff80 0xce600000000000 0xb6d00000000000 0x80000000000020 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 55
private theorem h82 : ¬Fits 55 0x7bffffffffff80 0xce600000000000 0xb4000000000000 0x82000000000020 := by
  exact closes_sound 21 _ _ _ _ (by decide +kernel) 55
private theorem h83 : ¬Fits 55 0x7bffffffffffc0 0xce600000000000 0xb4000000000000 0x80000000000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h80
  · intro e0 bit; exact h81
  · intro e0 e1 bit; exact h82
private theorem h84 : ¬Fits 55 0x7bffffffffffc0 0xcc000000000000 0xb5a00000000000 0x80000000000020 := by
  exact closes_sound 25 _ _ _ _ (by decide +kernel) 55
private theorem h85 : ¬Fits 55 0x7bffffffffffe0 0xcc000000000000 0xb4000000000000 0x80000000000020 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h83
  · intro e0 bit; exact h84
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h86 : ¬Fits 55 0x7fffffffffffe0 0xcc000000000000 0xb4000000000000 0x80000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact Bool.noConfusion bit
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact h85
private theorem h87 : ¬Fits 55 0x7fffffffffffc0 0xc6000000000000 0xbf400000000000 0x80000000000000 := by
  exact closes_sound 30 _ _ _ _ (by decide +kernel) 55
private theorem h88 : ¬Fits 55 0x7fffffffffff80 0xc3000000000000 0xbffa0000000000 0x80000000000000 := by
  exact closes_sound 26 _ _ _ _ (by decide +kernel) 55
private theorem h89 : ¬Fits 55 0x7fffffffffff80 0xc0000000000000 0xbfffe800000000 0x80000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h90 : ¬Fits 55 0x7fffffffffff80 0xc0000000000000 0xbffa0000000000 0x82000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h91 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xbffa0000000000 0x80000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h88
  · intro e0 bit; exact h89
  · intro e0 e1 bit; exact h90
private theorem h92 : ¬Fits 55 0x7bffffffffff80 0xc3000000000030 0xbf400000000000 0x84000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h93 : ¬Fits 55 0x7bffffffffff80 0xc0000000000030 0xbffd0000000000 0x84000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h94 : ¬Fits 55 0x7bffffffffff80 0xc0000000000030 0xbf400000000000 0x86100000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h95 : ¬Fits 55 0x7bffffffffffc0 0xc0000000000030 0xbf400000000000 0x84000000000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h92
  · intro e0 bit; exact h93
  · intro e0 e1 bit; exact h94
private theorem h96 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xbf400000000000 0x84000000000000 := by
  apply split (p:=50) (by decide)
  · intro bit; exact h95
  · intro e0 bit; exact Bool.noConfusion bit
  · intro e0 e1 bit; exact Bool.noConfusion bit
private theorem h97 : ¬Fits 55 0x7fffffffffffe0 0xc0000000000000 0xbf400000000000 0x80000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h87
  · intro e0 bit; exact h91
  · intro e0 e1 bit; exact h96
private theorem h98 : ¬Fits 55 0x7fffffffffffc0 0xc6000000000000 0xb4000000000000 0x88000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h99 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xb5a00000000000 0x88000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h100 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xb4000000000000 0x8c400000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h101 : ¬Fits 55 0x7fffffffffffe0 0xc0000000000000 0xb4000000000000 0x88000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h98
  · intro e0 bit; exact h99
  · intro e0 e1 bit; exact h100
private theorem h102 : ¬Fits 55 0x7ffffffffffff0 0xc0000000000000 0xb4000000000000 0x80000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h86
  · intro e0 bit; exact h97
  · intro e0 e1 bit; exact h101
private theorem h103 : ¬Fits 55 0x7fffffffffffc0 0xce600000000000 0xa0000000000000 0x90000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h104 : ¬Fits 55 0x7fffffffffffc0 0xcc000000000000 0xa5000000000000 0x90000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h105 : ¬Fits 55 0x7fffffffffffc0 0xcc000000000000 0xa0000000000000 0x94800000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h106 : ¬Fits 55 0x7fffffffffffe0 0xcc000000000000 0xa0000000000000 0x90000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h103
  · intro e0 bit; exact h104
  · intro e0 e1 bit; exact h105
private theorem h107 : ¬Fits 55 0x7fffffffffffc0 0xc6000000000000 0xaa000000000000 0x90000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h108 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xaf500000000000 0x90000000000000 := by
  exact closes_sound 24 _ _ _ _ (by decide +kernel) 55
private theorem h109 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xaa000000000000 0x94800000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h110 : ¬Fits 55 0x7fffffffffffe0 0xc0000000000000 0xaa000000000000 0x90000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h107
  · intro e0 bit; exact h108
  · intro e0 e1 bit; exact h109
private theorem h111 : ¬Fits 55 0x7fffffffffffc0 0xc6000000000000 0xa0000000000000 0x99000000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h112 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xa5000000000000 0x99000000000000 := by
  exact closes_sound 22 _ _ _ _ (by decide +kernel) 55
private theorem h113 : ¬Fits 55 0x7fffffffffffc0 0xc0000000000000 0xa0000000000000 0x9dc80000000000 := by
  exact closes_sound 23 _ _ _ _ (by decide +kernel) 55
private theorem h114 : ¬Fits 55 0x7fffffffffffe0 0xc0000000000000 0xa0000000000000 0x99000000000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h111
  · intro e0 bit; exact h112
  · intro e0 e1 bit; exact h113
private theorem h115 : ¬Fits 55 0x7ffffffffffff0 0xc0000000000000 0xa0000000000000 0x90000000000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h106
  · intro e0 bit; exact h110
  · intro e0 e1 bit; exact h114
private theorem h116 : ¬Fits 55 0x7ffffffffffff8 0xc0000000000000 0xa0000000000000 0x80000000000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h79
  · intro e0 bit; exact h102
  · intro e0 e1 bit; exact h115
private theorem h117 : ¬Fits 55 0x7ffffffffffffc 0xc0000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h116
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h118 : ¬Fits 55 0x7ffffffffffffe 0x80000000000000 0x80000000000000 0x80000000000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h117
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem result : ¬ TargetSums.Avoidable 55 3 := initial h118
end DxLow55

theorem TargetSums.band_48_55 : ∀ n : Nat, 48 ≤ n → n ≤ 55 → ¬TargetSums.Avoidable n 3 := by
  intro n lo hi
  have h : n=48 ∨ n=49 ∨ n=50 ∨ n=51 ∨ n=52 ∨ n=53 ∨ n=54 ∨ n=55 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact DxLow48.result
  · exact DxLow49.result
  · exact DxLow50.result
  · exact DxLow51.result
  · exact DxLow52.result
  · exact DxLow53.result
  · exact DxLow54.result
  · exact DxLow55.result
