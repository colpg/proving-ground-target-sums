import TargetSums.Statements

theorem TargetSums.frontier_primes_128_by_7580
    (middle : TargetSums.prime_band_128_7579.Statement)
    (large : TargetSums.prime_tail_7580.Statement) :
    TargetSums.frontier_primes_128.Statement := by
  intro p lower prime
  by_cases enough : 7580 ≤ p
  · exact large p enough prime
  · exact middle p lower (by omega) prime
