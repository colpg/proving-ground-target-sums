import TargetSums.Statements
private def divisor (x:Nat):=([2,3,2,7,2,5,2,3,2,17,2,0,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,0,2,11,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,23,2,3,2,11,2,0]:List Nat)[x-620]?.getD 0
private theorem listed (x:Nat) (lo:620≤x) (hi:x≤673) (pr:TargetSums.PrimeCase x):x∈([631,641,643,647,653,659,661,673]:List Nat):=by
  have proof:∀i:Fin 54,let x:=620+i.val;let d:=divisor x;x∈([631,641,643,647,653,659,661,673]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 54:=⟨x-620,by omega⟩
  have eq:620+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_620_6732_by_low_cases
    (h0:TargetSums.prime_cases_631_631.Statement)
    (h1:TargetSums.prime_cases_641_641.Statement)
    (h2:TargetSums.prime_cases_643_643.Statement)
    (h3:TargetSums.prime_cases_647_647.Statement)
    (h4:TargetSums.prime_cases_653_653.Statement)
    (h5:TargetSums.prime_cases_659_659.Statement)
    (h6:TargetSums.prime_cases_661_661.Statement)
    (h7:TargetSums.prime_cases_673_673.Statement)
    (h8:TargetSums.prime_band_674_6732.Statement)
    :TargetSums.prime_band_620_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤673
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 631 (by decide)
    · exact h1 641 (by decide)
    · exact h2 643 (by decide)
    · exact h3 647 (by decide)
    · exact h4 653 (by decide)
    · exact h5 659 (by decide)
    · exact h6 661 (by decide)
    · exact h7 673 (by decide)
  · exact h8 x (by omega) hi pr
