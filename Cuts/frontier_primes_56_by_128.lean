import TargetSums.Statements
theorem TargetSums.frontier_primes_56_by_128
    (small : TargetSums.prime_band_56_127.Statement)
    (tail : TargetSums.frontier_primes_128.Statement) : TargetSums.frontier_primes_56.Statement := by
  intro p lo prime
  by_cases h : p ≤ 127
  · exact small p lo h prime
  · exact tail p (by omega) prime
