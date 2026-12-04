import TargetSums.Statements

theorem TargetSums.prime_band_128_7579_by_6938_and_7021
    (low : TargetSums.prime_band_128_6937.Statement)
    (middle : TargetSums.prime_band_6938_7020.Statement)
    (high : TargetSums.prime_band_7021_7579.Statement) :
    TargetSums.prime_band_128_7579.Statement := by
  intro p a b prime
  by_cases upper : 7021 ≤ p
  · exact high p upper b prime
  by_cases near : 6938 ≤ p
  · exact middle p near (by omega) prime
  · exact low p a (by omega) prime
