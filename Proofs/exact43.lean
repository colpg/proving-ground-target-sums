import TargetSums.Statements

namespace KardashevExact43
-- Bit x is set in the mask of the class assigned to x.
private def color (x : Nat) : Fin 3 :=
  if Nat.testBit 0xabe x then 0 else
  if Nat.testBit 0x7d555555540 x then 1 else
  2

private theorem avoids : TargetSums.Avoidable 43 3 :=
  TargetSums.certifyBits color (by decide +kernel)
end KardashevExact43

theorem TargetSums.exact43 : TargetSums.exact43.Statement :=
  TargetSums.exact_of_adjacent KardashevExact43.avoids (TargetSums.two_forced 43 (by decide))
