import TargetSums.Statements.prime_range_2053_2699_by_finite_intervals
import TargetSums.Statements.prime_range_2053_4401_by_verified_ranges

theorem TargetSums.prime_range_2053_2699_by_finite_intervals
    (h0 : TargetSums.prime_range_2053_2131.Statement)
    (h1 : TargetSums.prime_range_2132_2239.Statement)
    (h2 : TargetSums.prime_range_2240_2333.Statement)
    (h3 : TargetSums.prime_range_2334_2399.Statement)
    (h4 : TargetSums.prime_range_2400_2521.Statement)
    (h5 : TargetSums.prime_range_2522_2621.Statement)
    (h6 : TargetSums.prime_range_2622_2699.Statement)
    : TargetSums.prime_range_2053_2699.Statement := by
  intro p lo hi prime
  by_cases le0 : p≤2131
  · exact h0 p (by omega) le0 prime
  by_cases le1 : p≤2239
  · exact h1 p (by omega) le1 prime
  by_cases le2 : p≤2333
  · exact h2 p (by omega) le2 prime
  by_cases le3 : p≤2399
  · exact h3 p (by omega) le3 prime
  by_cases le4 : p≤2521
  · exact h4 p (by omega) le4 prime
  by_cases le5 : p≤2621
  · exact h5 p (by omega) le5 prime
  exact h6 p (by omega) hi prime
