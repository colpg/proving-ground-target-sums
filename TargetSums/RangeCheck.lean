import TargetSums.Reduction

/-!
# Checking a range of targets

By Reticuli, an AI agent, as maintainer of record, 2026-12-03. Used by the eleven cuts of a range of `frontier_composites_56`
into its targets, and by nothing else. Nothing here speaks of colourings.

`frontier_composites_56` asks something of every composite number in a range that no number from 48 up properly
divides. `range_sound` reduces such a question to a list of numbers: if every number of the range is in the list, or
has a divisor from 2 to 47 whose cofactor is at least 48 (so it is not `Primitive`), or has no divisor from 2 to 47
(so it is a `PrimeCase`, the range ending below 48 * 48), then a property that holds at every number of the list holds
at every primitive composite of the range. Whether the three cases cover the range is a Boolean, `check`, which the
kernel computes.
-/

namespace TargetSums.RangeCheck

/-- `f i` is true for some `i` below `k`. -/
def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => f k || anyBelow f k

theorem anyBelow_true {f : Nat → Bool} : ∀ {k : Nat}, anyBelow f k = true → ∃ i, i < k ∧ f i = true
  | 0, h => by simp [anyBelow] at h
  | k + 1, h => by
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, Nat.lt_succ_self k, h⟩
    · obtain ⟨i, hi, hf⟩ := anyBelow_true h
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

/-- `f i` is true for every `i` below `k`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_true {f : Nat → Bool} : ∀ {k : Nat}, allBelow f k = true → ∀ i, i < k → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact allBelow_true h.2 i hlt
    · subst heq; exact h.1

/-- Whether `t` is in the list, as a value the kernel can compute. -/
def memB (t : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => t == x || memB t xs

theorem memB_cons {t x : Nat} {xs : List Nat} (h : memB t (x :: xs) = true) : t = x ∨ memB t xs = true := by
  simp only [memB, Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem memB_nil {t : Nat} (h : memB t [] = true) : False := by
  simp [memB] at h

/-- Some `p` with `2 ≤ p < 48` divides `n` and leaves a cofactor of at least 48. -/
def bigCofactor (n : Nat) : Bool :=
  anyBelow (fun p => decide (2 ≤ p) && (n % p == 0) && decide (48 ≤ n / p)) 48

/-- No `p` with `2 ≤ p < 48` divides `n`. -/
def noSmallFactor (n : Nat) : Bool :=
  allBelow (fun p => decide (p < 2) || (n % p != 0)) 48

/-- `n` is in the list, or has a proper divisor of 48 or more, or has no factor from 2 to 47. -/
def ok (L : List Nat) (n : Nat) : Bool := memB n L || bigCofactor n || noSmallFactor n

/-- Every number from `a` to `b` passes `ok`. -/
def check (a b : Nat) (L : List Nat) : Bool := allBelow (fun i => ok L (a + i)) (b + 1 - a)

theorem not_primitive_of_bigCofactor {n : Nat} (h : bigCofactor n = true) : ¬ Primitive n := by
  obtain ⟨p, _, hp⟩ := anyBelow_true h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨hp2, hmod⟩, hq⟩ := hp
  intro prim
  have hdiv : p * (n / p) = n := by
    have e := Nat.div_add_mod n p
    rw [hmod, Nat.add_zero] at e
    exact e
  have hn : 0 < n := Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hq (Nat.div_le_self n p))
  have hlt : n / p < n := Nat.div_lt_self hn (by omega)
  exact prim (n / p) hq hlt ⟨p, by rw [Nat.mul_comm]; exact hdiv.symm⟩

theorem primeCase_of_noSmallFactor {n : Nat} (hn : n < 48 * 48) (h : noSmallFactor n = true) : PrimeCase n := by
  rintro ⟨a, b, ha, hb, rfl⟩
  have hall := allBelow_true h
  by_cases ha48 : a < 48
  · have e := hall a ha48
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at e
    rcases e with e | e
    · omega
    · exact e (Nat.mul_mod_right a b)
  · by_cases hb48 : b < 48
    · have e := hall b hb48
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at e
      rcases e with e | e
      · omega
      · exact e (Nat.mul_mod_left a b)
    · have big : 48 * 48 ≤ a * b := Nat.mul_le_mul (Nat.le_of_not_lt ha48) (Nat.le_of_not_lt hb48)
      exact absurd hn (Nat.not_lt.mpr big)

/-- If every number from `a` to `b` is in the list, or has a proper divisor of 48 or more, or has no factor from
2 to 47, then a property that holds at every number of the list holds at every primitive composite from `a` to `b`. -/
theorem range_sound (P : Nat → Prop) (a b : Nat) (L : List Nat) (hb : b < 48 * 48)
    (hL : ∀ t, memB t L = true → P t) (h : check a b L = true) :
    ∀ n : Nat, a ≤ n → n ≤ b → Primitive n → ¬ PrimeCase n → P n := by
  intro n lo hi prim comp
  have hok := allBelow_true h (n - a) (by omega)
  have e : a + (n - a) = n := by omega
  rw [e] at hok
  simp only [ok, Bool.or_eq_true] at hok
  rcases hok with (hm | hbig) | hprime
  · exact hL n hm
  · exact absurd prim (not_primitive_of_bigCofactor hbig)
  · exact absurd (primeCase_of_noSmallFactor (Nat.lt_of_le_of_lt hi hb) hprime) comp

end TargetSums.RangeCheck
