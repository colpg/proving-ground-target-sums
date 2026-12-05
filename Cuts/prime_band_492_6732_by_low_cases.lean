import TargetSums.Statements
private def divisor (x:Nat):=([2,17,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,11,2,3,2,0,2,0,2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,19,2,7,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0]:List Nat)[x-492]?.getD 0
private theorem listed (x:Nat) (lo:492≤x) (hi:x≤577) (pr:TargetSums.PrimeCase x):x∈([499,503,509,521,523,541,547,557,563,569,571,577]:List Nat):=by
  have proof:∀i:Fin 86,let x:=492+i.val;let d:=divisor x;x∈([499,503,509,521,523,541,547,557,563,569,571,577]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 86:=⟨x-492,by omega⟩
  have eq:492+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_492_6732_by_low_cases
    (h0:TargetSums.prime_cases_499_503.Statement)
    (h1:TargetSums.prime_cases_509_521.Statement)
    (h2:TargetSums.prime_cases_523_541.Statement)
    (h3:TargetSums.prime_cases_547_557.Statement)
    (h4:TargetSums.prime_cases_563_563.Statement)
    (h5:TargetSums.prime_cases_569_569.Statement)
    (h6:TargetSums.prime_cases_571_571.Statement)
    (h7:TargetSums.prime_cases_577_577.Statement)
    (h8:TargetSums.prime_band_578_6732.Statement)
    :TargetSums.prime_band_492_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤577
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 499 (by decide)
    · exact h0 503 (by decide)
    · exact h1 509 (by decide)
    · exact h1 521 (by decide)
    · exact h2 523 (by decide)
    · exact h2 541 (by decide)
    · exact h3 547 (by decide)
    · exact h3 557 (by decide)
    · exact h4 563 (by decide)
    · exact h5 569 (by decide)
    · exact h6 571 (by decide)
    · exact h7 577 (by decide)
  · exact h8 x (by omega) hi pr
