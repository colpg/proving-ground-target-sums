import TargetSums.Statements.prime_range_3100_4401_by_counting_intervals
import TargetSums.Statements.prime_range_2053_4401_by_verified_ranges

private theorem countingSites4160 (p : Nat) (lo : 4160≤p) (hi : p≤4197)
    (prime : TargetSums.PrimeCase p) : p ∈ ([4177] : List Nat) := by
  have table : ∀ i : Fin 38, let x := 4160+i.val
      let d := ([2,3,2,23,2,5,2,3,2,11,2,43,2,3,2,5,2,0,2,3,2,37,2,47,2,3,2,53,2,59,2,3,2,7,2,5,2,3] : List Nat)[i.val]?.getD 0
      x ∈ ([4177] : List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)) := by decide +kernel
  let i : Fin 38 := ⟨p-4160,by omega⟩
  have eq : 4160+i.val=p := by dsimp [i]; omega
  have yes := table i
  dsimp only at yes
  rw [eq] at yes
  rcases yes with member | ⟨a,b,factor⟩
  · exact member
  · exact (prime ⟨_,_,a,b,factor⟩).elim

private theorem countingSites4236 (p : Nat) (lo : 4236≤p) (hi : p≤4247)
    (prime : TargetSums.PrimeCase p) : p ∈ ([4241,4243] : List Nat) := by
  have table : ∀ i : Fin 12, let x := 4236+i.val
      let d := ([2,19,2,3,2,0,2,0,2,3,2,31] : List Nat)[i.val]?.getD 0
      x ∈ ([4241,4243] : List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)) := by decide +kernel
  let i : Fin 12 := ⟨p-4236,by omega⟩
  have eq : 4236+i.val=p := by dsimp [i]; omega
  have yes := table i
  dsimp only at yes
  rw [eq] at yes
  rcases yes with member | ⟨a,b,factor⟩
  · exact member
  · exact (prime ⟨_,_,a,b,factor⟩).elim

theorem TargetSums.prime_range_3100_4401_by_counting_intervals
    (h0 : TargetSums.prime_range_3100_3299.Statement)
    (h1 : TargetSums.prime_range_3300_3499.Statement)
    (h2 : TargetSums.prime_range_3500_3599.Statement)
    (h3 : TargetSums.prime_range_3600_3699.Statement)
    (h4 : TargetSums.prime_range_3700_3939.Statement)
    (h5 : TargetSums.prime_range_3940_4159.Statement)
    (h6 : TargetSums.prime_cases_4177_4177.Statement)
    (h7 : TargetSums.prime_range_4198_4235.Statement)
    (h8 : TargetSums.prime_cases_4241_4243.Statement)
    (h9 : TargetSums.prime_range_4248_4285.Statement)
    (h10 : TargetSums.prime_range_4286_4346.Statement)
    (h11 : TargetSums.prime_range_4347_4401.Statement)
    : TargetSums.prime_range_3100_4401.Statement := by
  intro p lo hi prime
  by_cases le0 : p≤3299
  · exact h0 p (by omega) le0 prime
  by_cases le1 : p≤3499
  · exact h1 p (by omega) le1 prime
  by_cases le2 : p≤3599
  · exact h2 p (by omega) le2 prime
  by_cases le3 : p≤3699
  · exact h3 p (by omega) le3 prime
  by_cases le4 : p≤3939
  · exact h4 p (by omega) le4 prime
  by_cases le5 : p≤4159
  · exact h5 p (by omega) le5 prime
  by_cases le6 : p≤4197
  · exact h6 p (countingSites4160 p (by omega) le6 prime)
  by_cases le7 : p≤4235
  · exact h7 p (by omega) le7 prime
  by_cases le8 : p≤4247
  · exact h8 p (countingSites4236 p (by omega) le8 prime)
  by_cases le9 : p≤4285
  · exact h9 p (by omega) le9 prime
  by_cases le10 : p≤4346
  · exact h10 p (by omega) le10 prime
  exact h11 p (by omega) hi prime
