import TargetSums.Statements.prime_range_948_2052_by_low_cases
import TargetSums.Statements
private def divisor (x:Nat):=([2,13,2,3,2,0,2,5,2,3,2,7,2,31,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,11,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,0,2,3,2,7,2,17,2,3,2,19,2,0,2,3,2,0,2,5,2,3,2,0,2,0]:List Nat)[x-948]?.getD 0
private theorem listed (x:Nat) (lo:948≤x) (hi:x≤1021) (pr:TargetSums.PrimeCase x):x∈([953,967,971,977,983,991,997,1009,1013,1019,1021]:List Nat):=by
  have proof:∀i:Fin 74,let x:=948+i.val;let d:=divisor x;x∈([953,967,971,977,983,991,997,1009,1013,1019,1021]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 74:=⟨x-948,by omega⟩
  have eq:948+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_range_948_2052_by_low_cases
    (h0:TargetSums.prime_cases_953_967.Statement)
    (h1:TargetSums.prime_cases_971_977.Statement)
    (h2:TargetSums.prime_cases_983_983.Statement)
    (h3:TargetSums.prime_cases_991_991.Statement)
    (h4:TargetSums.prime_cases_997_1009.Statement)
    (h5:TargetSums.prime_cases_1013_1013.Statement)
    (h6:TargetSums.prime_cases_1019_1019.Statement)
    (h7:TargetSums.prime_cases_1021_1021.Statement)
    (h8:TargetSums.prime_range_1022_1320.Statement)
    (h9:TargetSums.prime_range_1321_1600.Statement)
    (h10:TargetSums.prime_range_1601_1850.Statement)
    (h11:TargetSums.prime_range_1851_2052.Statement)
    :TargetSums.prime_range_948_2052.Statement:=by
  intro x lo hi pr
  by_cases small:x≤1021
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 953 (by decide)
    · exact h0 967 (by decide)
    · exact h1 971 (by decide)
    · exact h1 977 (by decide)
    · exact h2 983 (by decide)
    · exact h3 991 (by decide)
    · exact h4 997 (by decide)
    · exact h4 1009 (by decide)
    · exact h5 1013 (by decide)
    · exact h6 1019 (by decide)
    · exact h7 1021 (by decide)
  · have above : 1022 ≤ x := by omega
    by_cases below0 : x ≤ 1320
    · exact h8 x (by omega) below0 pr
    by_cases below1 : x ≤ 1600
    · exact h9 x (by omega) below1 pr
    by_cases below2 : x ≤ 1850
    · exact h10 x (by omega) below2 pr
    exact h11 x (by omega) hi pr
