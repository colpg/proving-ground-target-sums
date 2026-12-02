import TargetSums.Statements
namespace TargetSums
private def colour (x : Nat) : Fin 3 :=
  if x ∈ ([1,3,5,7,9,11,13] : List Nat) then 0 else
  if x ∈ ([2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32] : List Nat) then 1 else 2
theorem exact47 : exact47.Statement := by
  refine exact_of_adjacent ?_ (two_forced 47 (by decide))
  exact certify colour (by decide)
end TargetSums
