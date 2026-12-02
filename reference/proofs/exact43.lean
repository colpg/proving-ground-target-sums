import TargetSums.Statements
namespace TargetSums
private def colour (x : Nat) : Fin 3 :=
  if x ∈ ([1,3,4,5,7,9,11] : List Nat) then 0 else
  if x ∈ ([2,6,8,10,12,14,16,18,20,22,24,26,28,30] : List Nat) then 1 else 2
theorem exact43 : exact43.Statement := by
  refine exact_of_adjacent ?_ (two_forced 43 (by decide))
  exact certify colour (by decide)
end TargetSums
