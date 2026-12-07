import TargetSums.Statements.prime_range_2700_3099_by_finite_intervals
import TargetSums.Statements.prime_range_2053_4401_by_verified_ranges

theorem TargetSums.prime_range_2700_3099_by_finite_intervals
    (h0 : TargetSums.prime_range_2700_2753.Statement)
    (h1 : TargetSums.prime_range_2754_2837.Statement)
    (h2 : TargetSums.prime_range_2838_2917.Statement)
    (h3 : TargetSums.prime_range_2918_3011.Statement)
    (h4 : TargetSums.prime_range_3012_3099.Statement)
    : TargetSums.prime_range_2700_3099.Statement := by
  intro p lo hi prime
  by_cases le0 : p≤2753
  · exact h0 p (by omega) le0 prime
  by_cases le1 : p≤2837
  · exact h1 p (by omega) le1 prime
  by_cases le2 : p≤2917
  · exact h2 p (by omega) le2 prime
  by_cases le3 : p≤3011
  · exact h3 p (by omega) le3 prime
  exact h4 p (by omega) hi prime
