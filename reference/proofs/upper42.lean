import TargetSums.Statements
namespace TargetSums
private def colour (x : Nat) : Fin 4 :=
  if x ∈ ([1,3,4,6,7,8,9] : List Nat) then 0 else
  if x ∈ ([5,10,11,12,13] : List Nat) then 1 else
  if x ∈ ([2,14,15,16,17,18,19,20] : List Nat) then 2 else 3
theorem upper42 : upper42.Statement := by
  exact certify colour (by decide)
end TargetSums
