import TargetSums.Statements.prime_1117_1123_from_singletons
import TargetSums.Statements.prime_range_1022_1320_by_prime_pairs

theorem TargetSums.prime_1117_1123_from_singletons
    (a : TargetSums.prime_single_1117.Statement)
    (b : TargetSums.prime_single_1123.Statement) :
    TargetSums.prime_cases_1117_1123.Statement := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact a
  · exact b
