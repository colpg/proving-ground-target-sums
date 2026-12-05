import TargetSums.Statements
private def divisor (x:Nat):=([2,19,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,13,2,0,2,3,2,0,2,5,2,3,2,0,2,17,2,3,2,5,2,0,2,3,2,0,2,13,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,19,2,0,2,3,2,0,2,5,2,3,2,0,2,11,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,0]:List Nat)[x-360]?.getD 0
private theorem listed (x:Nat) (lo:360≤x) (hi:x≤491) (pr:TargetSums.PrimeCase x):x∈([367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491]:List Nat):=by
  have proof:∀i:Fin 132,let x:=360+i.val;let d:=divisor x;x∈([367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 132:=⟨x-360,by omega⟩
  have eq:360+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_360_6732_by_low_cases
    (h0:TargetSums.prime_cases_367_379.Statement)
    (h1:TargetSums.prime_cases_383_397.Statement)
    (h2:TargetSums.prime_cases_401_419.Statement)
    (h3:TargetSums.prime_cases_421_433.Statement)
    (h4:TargetSums.prime_cases_439_449.Statement)
    (h5:TargetSums.prime_cases_457_463.Statement)
    (h6:TargetSums.prime_cases_467_479.Statement)
    (h7:TargetSums.prime_cases_487_491.Statement)
    (h8:TargetSums.prime_band_492_6732.Statement)
    :TargetSums.prime_band_360_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤491
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 367 (by decide)
    · exact h0 373 (by decide)
    · exact h0 379 (by decide)
    · exact h1 383 (by decide)
    · exact h1 389 (by decide)
    · exact h1 397 (by decide)
    · exact h2 401 (by decide)
    · exact h2 409 (by decide)
    · exact h2 419 (by decide)
    · exact h3 421 (by decide)
    · exact h3 431 (by decide)
    · exact h3 433 (by decide)
    · exact h4 439 (by decide)
    · exact h4 443 (by decide)
    · exact h4 449 (by decide)
    · exact h5 457 (by decide)
    · exact h5 461 (by decide)
    · exact h5 463 (by decide)
    · exact h6 467 (by decide)
    · exact h6 479 (by decide)
    · exact h7 487 (by decide)
    · exact h7 491 (by decide)
  · exact h8 x (by omega) hi pr
