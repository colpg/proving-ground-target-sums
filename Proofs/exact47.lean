import TargetSums.Statements

namespace KardashevExact47
-- Bit x is set in the mask of the class assigned to x.
private def color (x : Nat) : Fin 3 :=
  if Nat.testBit 0x200000002aaa x then 0 else
  if Nat.testBit 0x555555555554 x then 1 else
  2

private theorem avoids : TargetSums.Avoidable 47 3 :=
  TargetSums.certifyBits color (by decide +kernel)
end KardashevExact47

theorem TargetSums.exact47 : TargetSums.exact47.Statement :=
  TargetSums.exact_of_adjacent KardashevExact47.avoids (TargetSums.two_forced 47 (by decide))
