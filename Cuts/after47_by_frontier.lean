import TargetSums.Statements

theorem TargetSums.after47_by_frontier
    (band : TargetSums.band_48_55.Statement)
    (primes : TargetSums.frontier_primes_56.Statement)
    (composites : TargetSums.frontier_composites_56.Statement) :
    TargetSums.after47.Statement := by
  apply TargetSums.frontier_reduction.mpr
  constructor
  · intro p hp prime
    by_cases h : p ≤ 55
    · exact band p hp h
    · exact primes p (by omega) prime
  · intro n hn bound prim composite
    by_cases h : n ≤ 55
    · exact band n hn h
    · exact composites n (by omega) bound prim composite
