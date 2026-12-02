import TargetSums.Reference
import TargetSums.Witness
import TargetSums.Reduction
import TargetSums.Half

abbrev TargetSums.upper42.Statement : Prop := TargetSums.Avoidable 42 4
abbrev TargetSums.lower42.Statement : Prop := ¬ TargetSums.Avoidable 42 3
abbrev TargetSums.exact42.Statement : Prop := TargetSums.Exact 42 4
abbrev TargetSums.exact43.Statement : Prop := TargetSums.Exact 43 3
abbrev TargetSums.exact47.Statement : Prop := TargetSums.Exact 47 3
abbrev TargetSums.upper101.Statement : Prop := TargetSums.Avoidable 101 4
abbrev TargetSums.lower101.Statement : Prop := ¬ TargetSums.Avoidable 101 3
abbrev TargetSums.exact101.Statement : Prop := TargetSums.Exact 101 4
/-- The sole open-level statement. 47's attainability is a separate finite problem,
not a prerequisite: an avoiding example at any n ≥ 48 refutes this immediately. -/
abbrev TargetSums.after47.Statement : Prop := ∀ n : Nat, 48 ≤ n → ¬ TargetSums.Avoidable n 3

namespace TargetSums

theorem refutation_iff :
    (¬ after47.Statement) ↔ ∃ n : Nat, 48 ≤ n ∧ Avoidable n 3 := by
  unfold after47.Statement
  constructor
  · intro h
    apply Classical.byContradiction
    intro no; exact h fun n hn hcol => no ⟨n,hn,hcol⟩
  · rintro ⟨n,hn,a⟩ h
    exact h n hn a
end TargetSums

abbrev TargetSums.band_48_55.Statement : Prop :=
  ∀ n : Nat, 48 ≤ n → n ≤ 55 → ¬TargetSums.Avoidable n 3
abbrev TargetSums.frontier_primes_56.Statement : Prop :=
  ∀ p : Nat, 56 ≤ p → TargetSums.PrimeCase p → ¬TargetSums.Avoidable p 3
abbrev TargetSums.frontier_composites_56.Statement : Prop :=
  ∀ n : Nat, 56 ≤ n → n ≤ 2209 → TargetSums.Primitive n →
    ¬TargetSums.PrimeCase n → ¬TargetSums.Avoidable n 3
