import TargetSums.Statements

namespace KardashevUpper42
-- Bit x is set in the mask of the class assigned to x.
private def color (x : Nat) : Fin 4 :=
  if Nat.testBit 0x1fe x then 0 else
  if Nat.testBit 0x3fc4b016e00 x then 1 else
  if Nat.testBit 0x3b43e9000 x then 2 else
  3

private theorem avoids : TargetSums.Avoidable 42 4 :=
  TargetSums.certifyBits color (by decide +kernel)
end KardashevUpper42

theorem TargetSums.upper42 : TargetSums.upper42.Statement :=
  KardashevUpper42.avoids
