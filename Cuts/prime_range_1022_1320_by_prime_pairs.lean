import TargetSums.Statements.prime_range_1022_1320_by_prime_pairs
import TargetSums.Statements.prime_range_948_2052_by_low_cases

namespace TargetSums.FinitePairs1022Through1320
private def divisor (x : Nat) : Nat := ([2,3,2,5,2,13,2,3,2,0,2,0,2,3,2,17,2,0,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,11,2,0,2,3,2,29,2,5,2,3,2,13,2,23,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,11,2,3,2,5,2,0,2,3,2,19,2,0,2,3,2,7,2,0,2,3,2,11,2,5,2,3,2,17,2,7,2,3,2,5,2,31,2,3,2,0,2,0,2,3,2,13,2,19,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,11,2,3,2,0] : List Nat)[x-1022]?.getD 0

theorem listed (x : Nat) (lo : 1022 ≤ x) (hi : x ≤ 1181) (pr : TargetSums.PrimeCase x) :
    x ∈ ([1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181] : List Nat) := by
  have proof : ∀ i : Fin 160, let v := 1022+i.val
      let d := divisor v
      v ∈ ([1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181] : List Nat) ∨ (2 ≤ d ∧ 2 ≤ v/d ∧ v=d*(v/d)) := by decide +kernel
  let i : Fin 160 := ⟨x-1022,by omega⟩
  have eq : 1022+i.val=x := by dsimp [i]; omega
  have h := proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem | ⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
end TargetSums.FinitePairs1022Through1320

theorem TargetSums.prime_range_1022_1320_by_prime_pairs
    (h0 : TargetSums.prime_cases_1031_1033.Statement)
    (h1 : TargetSums.prime_cases_1039_1049.Statement)
    (h2 : TargetSums.prime_cases_1051_1061.Statement)
    (h3 : TargetSums.prime_cases_1063_1069.Statement)
    (h4 : TargetSums.prime_cases_1087_1091.Statement)
    (h5 : TargetSums.prime_cases_1093_1097.Statement)
    (h6 : TargetSums.prime_cases_1103_1109.Statement)
    (h7 : TargetSums.prime_cases_1117_1123.Statement)
    (h8 : TargetSums.prime_cases_1129_1151.Statement)
    (h9 : TargetSums.prime_cases_1153_1163.Statement)
    (h10 : TargetSums.prime_cases_1171_1181.Statement)
    (h11 : TargetSums.prime_range_1182_1320.Statement)
    : TargetSums.prime_range_1022_1320.Statement := by
  intro x lower upper prime
  by_cases early : x ≤ 1181
  · have h := TargetSums.FinitePairs1022Through1320.listed x lower early prime
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 1031 (by decide)
    · exact h0 1033 (by decide)
    · exact h1 1039 (by decide)
    · exact h1 1049 (by decide)
    · exact h2 1051 (by decide)
    · exact h2 1061 (by decide)
    · exact h3 1063 (by decide)
    · exact h3 1069 (by decide)
    · exact h4 1087 (by decide)
    · exact h4 1091 (by decide)
    · exact h5 1093 (by decide)
    · exact h5 1097 (by decide)
    · exact h6 1103 (by decide)
    · exact h6 1109 (by decide)
    · exact h7 1117 (by decide)
    · exact h7 1123 (by decide)
    · exact h8 1129 (by decide)
    · exact h8 1151 (by decide)
    · exact h9 1153 (by decide)
    · exact h9 1163 (by decide)
    · exact h10 1171 (by decide)
    · exact h10 1181 (by decide)
  · exact h11 x (by omega) upper prime
