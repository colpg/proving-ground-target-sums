import TargetSums.Basic

namespace TargetSums

/-- A small, kernel-reducible witness checker. Unlike an unrestricted
knapsack, the recursive call always drops the head, even when it is taken. -/
def canMake (t : Nat) (xs : List Nat) : Bool :=
  match xs with
  | [] => t == 0
  | x::rest => canMake t rest || (decide (x ≤ t) && canMake (t-x) rest)

theorem sublist_canMake {xs ys : List Nat} (h : xs.Sublist ys) :
    canMake xs.sum ys = true := by
  induction h with
  | slnil => decide
  | cons x _ ih => simp [canMake,ih]
  | cons_cons x _ ih => simp [canMake,List.sum_cons,ih]

theorem sorted_subrange (s len : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·))
    (hb : ∀ x ∈ xs, s ≤ x ∧ x < s+len) : xs.Sublist (List.range' s len) := by
  induction len generalizing s xs with
  | zero =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a l => have := hb a (by simp); omega
  | succ n ih =>
    rw [List.range'_succ]
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a l =>
      have he := hb a (by simp)
      have hp := List.pairwise_cons.mp hs
      have tail : ∀ x ∈ l, s+1 ≤ x ∧ x < (s+1)+n := by
        intro x hx
        have := hb x (by simp [hx]); have := hp.1 x hx; omega
      by_cases eq : a = s
      · subst a
        simpa using (ih (s+1) l hp.2 tail).cons_cons s
      · apply List.Sublist.cons
        apply ih (s+1) (a::l) hs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | e
        · omega
        · exact tail x e

def classList {r : Nat} (n : Nat) (c : Nat → Fin r) (k : Fin r) :=
  (List.range' 1 (n-1)).filter (fun x => c x == k)

private theorem inClass {n r : Nat} {c : Nat → Fin r} {k : Fin r} {xs : List Nat}
    (hs : xs.Pairwise (· < ·)) (hx : ∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = k) :
    xs.Sublist (classList n c k) := by
  have hr := sorted_subrange 1 (n-1) xs hs (by
    intro x mem; have h := hx x mem; omega)
  have he : xs.filter (fun x => c x == k) = xs :=
    List.filter_eq_self.mpr (by intro x mem; simp [(hx x mem).2.2])
  have sub := hr.filter (fun x => c x == k)
  rw [he] at sub
  exact sub

theorem certify {n r : Nat} (c : Nat → Fin r)
    (ok : ∀ k : Fin r, canMake n (classList n c k) = false) : Avoidable n r := by
  refine ⟨c,?_⟩
  rintro ⟨k,xs,hs,hx,sum⟩
  have yes := sublist_canMake (inClass hs hx)
  rw [sum] at yes
  have no := ok k
  rw [yes] at no
  contradiction

/-- Bit i represents an attainable sum i. One shift per input, so the
point cannot be counted twice. This version is efficient for large classes. -/
def accum (a : Nat) : List Nat → Nat
  | [] => a
  | x::xs => accum (a ||| (a <<< x)) xs

theorem sublist_bit {xs ys : List Nat} (h : xs.Sublist ys) :
    ∀ a i, a.testBit i = true → (accum a ys).testBit (i + xs.sum) = true := by
  induction h with
  | slnil => simp [accum]
  | cons x _ ih =>
    intro a i hi
    exact ih _ i (by simp [Nat.testBit_or,hi])
  | cons_cons x _ ih =>
    intro a i hi
    simp only [accum,List.sum_cons,← Nat.add_assoc]
    apply ih
    simp [Nat.testBit_shiftLeft,hi,show x ≤ i+x by omega]

theorem certifyBits {n r : Nat} (c : Nat → Fin r)
    (ok : ∀ k : Fin r, (accum 1 (classList n c k)).testBit n = false) : Avoidable n r := by
  refine ⟨c,?_⟩
  rintro ⟨k,xs,hs,hx,sum⟩
  have yes := sublist_bit (inClass hs hx) 1 0 (by decide)
  rw [Nat.zero_add,sum,ok] at yes
  contradiction
end TargetSums
