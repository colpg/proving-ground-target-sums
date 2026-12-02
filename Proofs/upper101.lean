import TargetSums.Statements

namespace KardashevUpper101
-- Bit x is set in the mask of the class assigned to x.
private def color (x : Nat) : Fin 4 :=
  if Nat.testBit 0x15555555555555555555555554 x then 0 else
  if Nat.testBit 0xaaaaaaaaaaaaaaaa800000000 x then 1 else
  if Nat.testBit 0x22a2aa x then 2 else
  3

private theorem avoids : TargetSums.Avoidable 101 4 :=
  TargetSums.certifyBits color (by decide +kernel)
end KardashevUpper101

theorem TargetSums.upper101 : TargetSums.upper101.Statement :=
  KardashevUpper101.avoids
