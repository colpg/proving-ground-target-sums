import TargetSums.Statements
private def divisor (x:Nat):=([2,3,2,7,2,13,2,3,2,0,2,17,2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,0]:List Nat)[x-788]?.getD 0
private theorem listed (x:Nat) (lo:788≤x) (hi:x≤839) (pr:TargetSums.PrimeCase x):x∈([797,809,811,821,823,827,829,839]:List Nat):=by
  have proof:∀i:Fin 52,let x:=788+i.val;let d:=divisor x;x∈([797,809,811,821,823,827,829,839]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 52:=⟨x-788,by omega⟩
  have eq:788+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_788_6732_by_low_cases
    (h0:TargetSums.prime_cases_797_797.Statement)
    (h1:TargetSums.prime_cases_809_809.Statement)
    (h2:TargetSums.prime_cases_811_811.Statement)
    (h3:TargetSums.prime_cases_821_821.Statement)
    (h4:TargetSums.prime_cases_823_823.Statement)
    (h5:TargetSums.prime_cases_827_827.Statement)
    (h6:TargetSums.prime_cases_829_829.Statement)
    (h7:TargetSums.prime_cases_839_839.Statement)
    (h8:TargetSums.prime_band_840_6732.Statement)
    :TargetSums.prime_band_788_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤839
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 797 (by decide)
    · exact h1 809 (by decide)
    · exact h2 811 (by decide)
    · exact h3 821 (by decide)
    · exact h4 823 (by decide)
    · exact h5 827 (by decide)
    · exact h6 829 (by decide)
    · exact h7 839 (by decide)
  · exact h8 x (by omega) hi pr
