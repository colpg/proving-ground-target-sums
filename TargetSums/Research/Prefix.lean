import TargetSums.Basic

/-!
# The prefix criterion

A one-colour set that sums to `n` and whose members are at most `m` is, when `m < n`, a one-colour
set among 1, ..., n - 1. So a target is not avoidable as soon as some prefix 1, ..., m of the numbers
below it cannot be coloured. `research/prefix-criterion.md` tabulates the least such `m` for three
colours and the targets from 40 to 117.

Nothing here is deep. The module names the statement so that a table of prefixes, a search, or an
answer can refer to one lemma. It is not imported by the registered problems or cuts.
-/

namespace TargetSums.Prefix

/-- A one-colour sum to `n` whose members are at most `m`. -/
def RepresentedWithin (m n : Nat) {r : Nat} (c : Nat → Fin r) : Prop :=
  ∃ (k : Fin r) (xs : List Nat), xs.Pairwise (· < ·) ∧
    (∀ x ∈ xs, 0 < x ∧ x ≤ m ∧ c x = k) ∧ xs.sum = n

/-- The numbers 1, ..., m can be given `r` colours with no one-colour sum to `n`. -/
def PrefixAvoidable (m n r : Nat) : Prop := ∃ c : Nat → Fin r, ¬ RepresentedWithin m n c

theorem represented_of_within {m n r : Nat} (hm : m < n) {c : Nat → Fin r}
    (h : RepresentedWithin m n c) : Represented n c := by
  obtain ⟨k, xs, sorted, inside, total⟩ := h
  refine ⟨k, xs, sorted, ?_, total⟩
  intro x hx
  obtain ⟨pos, le, colour⟩ := inside x hx
  exact ⟨pos, Nat.lt_of_le_of_lt le hm, colour⟩

theorem within_of_represented {n r : Nat} {c : Nat → Fin r}
    (h : Represented n c) : RepresentedWithin (n - 1) n c := by
  obtain ⟨k, xs, sorted, inside, total⟩ := h
  refine ⟨k, xs, sorted, ?_, total⟩
  intro x hx
  obtain ⟨pos, lt, colour⟩ := inside x hx
  exact ⟨pos, by omega, colour⟩

/-- A colouring that avoids on a prefix avoids on every shorter one. -/
theorem mono {m m' n r : Nat} (h : m ≤ m') (a : PrefixAvoidable m' n r) :
    PrefixAvoidable m n r := by
  obtain ⟨c, no⟩ := a
  refine ⟨c, ?_⟩
  rintro ⟨k, xs, sorted, inside, total⟩
  apply no
  refine ⟨k, xs, sorted, ?_, total⟩
  intro x hx
  obtain ⟨pos, le, colour⟩ := inside x hx
  exact ⟨pos, Nat.le_trans le h, colour⟩

/-- An avoiding colouring avoids on every prefix. -/
theorem of_avoidable {m n r : Nat} (hm : m < n) (a : Avoidable n r) :
    PrefixAvoidable m n r := by
  obtain ⟨c, no⟩ := a
  exact ⟨c, fun h => no (represented_of_within hm h)⟩

/-- **The prefix criterion.** If the numbers 1, ..., m, with `m < n`, cannot be given `r` colours
with no one-colour sum to `n`, then `n` is not avoidable with `r` colours. -/
theorem not_avoidable {m n r : Nat} (hm : m < n) (h : ¬ PrefixAvoidable m n r) :
    ¬ Avoidable n r :=
  fun a => h (of_avoidable hm a)

/-- At the full length the two notions are the same. -/
theorem avoidable_iff {n r : Nat} (hn : 0 < n) : Avoidable n r ↔ PrefixAvoidable (n - 1) n r := by
  constructor
  · exact of_avoidable (by omega)
  · rintro ⟨c, no⟩
    exact ⟨c, fun h => no (within_of_represented h)⟩

/-- Only the colours of 1, ..., m matter: two colourings that agree there are represented together. -/
theorem congr_colouring {m n r : Nat} {c d : Nat → Fin r} (same : ∀ x, 0 < x → x ≤ m → c x = d x)
    (h : RepresentedWithin m n c) : RepresentedWithin m n d := by
  obtain ⟨k, xs, sorted, inside, total⟩ := h
  refine ⟨k, xs, sorted, ?_, total⟩
  intro x hx
  obtain ⟨pos, le, colour⟩ := inside x hx
  exact ⟨pos, le, (same x pos le).symm.trans colour⟩

end TargetSums.Prefix
