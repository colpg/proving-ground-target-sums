import TargetSums.Statements.prime_range_2053_4401_by_verified_ranges
import TargetSums.Statements

theorem TargetSums.prime_range_2053_4401_by_verified_ranges
    (h0 : TargetSums.prime_range_2053_2699.Statement)
    (h1 : TargetSums.prime_range_2700_3099.Statement)
    (h2 : TargetSums.prime_range_3100_4401.Statement)
    : TargetSums.prime_range_2053_4401.Statement := by
  intro p lo hi prime
  by_cases low : p ≤ 2699
  · exact h0 p lo low prime
  by_cases middle : p ≤ 3099
  · exact h1 p (by omega) middle prime
  exact h2 p (by omega) hi prime
