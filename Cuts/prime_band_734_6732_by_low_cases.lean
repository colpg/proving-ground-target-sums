import TargetSums.Statements
private def divisor (x:Nat):=([2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,13,2,0,2,3,2,0,2,5,2,3,2,19,2,11,2,3,2,5,2,0]:List Nat)[x-734]?.getD 0
private theorem listed (x:Nat) (lo:734≤x) (hi:x≤787) (pr:TargetSums.PrimeCase x):x∈([739,743,751,757,761,769,773,787]:List Nat):=by
  have proof:∀i:Fin 54,let x:=734+i.val;let d:=divisor x;x∈([739,743,751,757,761,769,773,787]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 54:=⟨x-734,by omega⟩
  have eq:734+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_734_6732_by_low_cases
    (h0:TargetSums.prime_cases_739_739.Statement)
    (h1:TargetSums.prime_cases_743_743.Statement)
    (h2:TargetSums.prime_cases_751_751.Statement)
    (h3:TargetSums.prime_cases_757_757.Statement)
    (h4:TargetSums.prime_cases_761_761.Statement)
    (h5:TargetSums.prime_cases_769_769.Statement)
    (h6:TargetSums.prime_cases_773_773.Statement)
    (h7:TargetSums.prime_cases_787_787.Statement)
    (h8:TargetSums.prime_band_788_6732.Statement)
    :TargetSums.prime_band_734_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤787
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 739 (by decide)
    · exact h1 743 (by decide)
    · exact h2 751 (by decide)
    · exact h3 757 (by decide)
    · exact h4 761 (by decide)
    · exact h5 769 (by decide)
    · exact h6 773 (by decide)
    · exact h7 787 (by decide)
  · exact h8 x (by omega) hi pr
