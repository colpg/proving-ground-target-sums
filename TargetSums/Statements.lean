import TargetSums.Reference
import TargetSums.Witness
import TargetSums.Reduction

namespace TargetSums
def upper42.Statement := Avoidable 42 4
def lower42.Statement := ¬ Avoidable 42 3
def exact42.Statement := Exact 42 4
def exact43.Statement := Exact 43 3
def exact47.Statement := Exact 47 3
def upper101.Statement := Avoidable 101 4
def lower101.Statement := ¬ Avoidable 101 3
def exact101.Statement := Exact 101 4
/-- The sole open-level statement. 47's attainability is a separate finite problem,
not a prerequisite: an avoiding example at any n ≥ 48 refutes this immediately. -/
def after47.Statement : Prop := ∀ n : Nat, 48 ≤ n → ¬ Avoidable n 3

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
