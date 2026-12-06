import TargetSums.Statements
private def divisor (x:Nat):=([2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2,17,2,3,2,0,2,19,2,3,2,7,2,0,2,3,2,23,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,17,2,0]:List Nat)[x-674]?.getD 0
private theorem listed (x:Nat) (lo:674≤x) (hi:x≤733) (pr:TargetSums.PrimeCase x):x∈([677,683,691,701,709,719,727,733]:List Nat):=by
  have proof:∀i:Fin 60,let x:=674+i.val;let d:=divisor x;x∈([677,683,691,701,709,719,727,733]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 60:=⟨x-674,by omega⟩
  have eq:674+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_674_6732_by_low_cases
    (h0:TargetSums.prime_cases_677_677.Statement)
    (h1:TargetSums.prime_cases_683_683.Statement)
    (h2:TargetSums.prime_cases_691_691.Statement)
    (h3:TargetSums.prime_cases_701_701.Statement)
    (h4:TargetSums.prime_cases_709_709.Statement)
    (h5:TargetSums.prime_cases_719_719.Statement)
    (h6:TargetSums.prime_cases_727_727.Statement)
    (h7:TargetSums.prime_cases_733_733.Statement)
    (h8:TargetSums.prime_band_734_6732.Statement)
    :TargetSums.prime_band_674_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤733
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 677 (by decide)
    · exact h1 683 (by decide)
    · exact h2 691 (by decide)
    · exact h3 701 (by decide)
    · exact h4 709 (by decide)
    · exact h5 719 (by decide)
    · exact h6 727 (by decide)
    · exact h7 733 (by decide)
  · exact h8 x (by omega) hi pr
