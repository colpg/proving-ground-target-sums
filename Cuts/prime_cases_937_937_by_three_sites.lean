import TargetSums.Statements.prime_cases_937_937_by_three_sites
import TargetSums.Statements

theorem TargetSums.prime_cases_937_937_by_three_sites
    (h0 : TargetSums.prime_937_agree_234_327.Statement)
    (h1 : TargetSums.prime_937_differ_234_327_first_334.Statement)
    (h2 : TargetSums.prime_937_differ_234_327_second_334.Statement)
    (h3 : TargetSums.prime_937_differ_234_327_third_334.Statement)
    : TargetSums.prime_cases_937_937.Statement := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl
  · rintro ⟨f, avoids⟩
    by_cases h : f 234 = f 327
    · exact avoids (h0 f h)
    · by_cases first : f 334 = f 234
      · exact avoids (h1 f h first)
      · by_cases second : f 334 = f 327
        · exact avoids (h2 f h second)
        · exact avoids (h3 f h first second)
