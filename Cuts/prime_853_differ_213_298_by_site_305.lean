import TargetSums.Statements.prime_853_differ_213_298_by_site_305
import TargetSums.Statements.prime_cases_853_857_by_two_sites

theorem TargetSums.prime_853_differ_213_298_by_site_305
    (h0 : TargetSums.prime_853_differ_213_298_first_305.Statement)
    (h1 : TargetSums.prime_853_differ_213_298_second_305.Statement)
    (h2 : TargetSums.prime_853_differ_213_298_third_305.Statement)
    : TargetSums.prime_853_differ_213_298.Statement := by
  intro f different
  by_cases first : f 305 = f 213
  · exact h0 f different first
  · by_cases second : f 305 = f 298
    · exact h1 f different second
    · exact h2 f different first second
