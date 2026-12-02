import TargetSums.Statements
namespace TargetSums
private def scheme (x : Nat) : Fin 4 :=
  if x % 2 = 0 then 0 else if 101 ≤ 3*x then 1 else if x ≤ 15 then 2 else 3
theorem upper101 : upper101.Statement := certifyBits scheme (by decide)
end TargetSums
