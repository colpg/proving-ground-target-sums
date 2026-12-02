import TargetSums.Statements
namespace Checks
def colour (n x : Nat) : Fin 4 :=
  if x % 2 = 0 then 0 else if n ≤ 3*x then 1 else
  if x ≤ (if n ≤ 103 then 15 else 17) then 2 else 3
theorem upper_seven (n : Nat) (h : n ∈ ([97,99,101,103,105,107,109] : List Nat)) :
    TargetSums.Avoidable n 4 := by
  apply TargetSums.certifyBits (colour n)
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
end Checks
