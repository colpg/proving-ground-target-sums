import TargetSums.Statements.prime_cases_853_857_by_two_sites
import TargetSums.Statements

theorem TargetSums.prime_cases_853_857_by_two_sites
    (h0 : TargetSums.prime_853_agree_213_298.Statement)
    (h1 : TargetSums.prime_853_differ_213_298.Statement)
    (h2 : TargetSums.prime_857_agree_214_299.Statement)
    (h3 : TargetSums.prime_857_differ_214_299.Statement)
    : TargetSums.prime_cases_853_857.Statement := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · rintro ⟨f, avoids⟩
    by_cases h : f 213 = f 298
    · exact avoids (h0 f h)
    · exact avoids (h1 f h)
  · rintro ⟨f, avoids⟩
    by_cases h : f 214 = f 299
    · exact avoids (h2 f h)
    · exact avoids (h3 f h)
