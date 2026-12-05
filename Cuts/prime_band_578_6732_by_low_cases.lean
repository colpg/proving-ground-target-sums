import TargetSums.Statements
private def divisor (x:Nat):=([2,3,2,7,2,11,2,3,2,0,2,19,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,0,2,0]:List Nat)[x-578]?.getD 0
private theorem listed (x:Nat) (lo:578≤x) (hi:x≤619) (pr:TargetSums.PrimeCase x):x∈([587,593,599,601,607,613,617,619]:List Nat):=by
  have proof:∀i:Fin 42,let x:=578+i.val;let d:=divisor x;x∈([587,593,599,601,607,613,617,619]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 42:=⟨x-578,by omega⟩
  have eq:578+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_578_6732_by_low_cases
    (h0:TargetSums.prime_cases_587_587.Statement)
    (h1:TargetSums.prime_cases_593_593.Statement)
    (h2:TargetSums.prime_cases_599_599.Statement)
    (h3:TargetSums.prime_cases_601_601.Statement)
    (h4:TargetSums.prime_cases_607_607.Statement)
    (h5:TargetSums.prime_cases_613_613.Statement)
    (h6:TargetSums.prime_cases_617_617.Statement)
    (h7:TargetSums.prime_cases_619_619.Statement)
    (h8:TargetSums.prime_band_620_6732.Statement)
    :TargetSums.prime_band_578_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤619
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 587 (by decide)
    · exact h1 593 (by decide)
    · exact h2 599 (by decide)
    · exact h3 601 (by decide)
    · exact h4 607 (by decide)
    · exact h5 613 (by decide)
    · exact h6 617 (by decide)
    · exact h7 619 (by decide)
  · exact h8 x (by omega) hi pr
