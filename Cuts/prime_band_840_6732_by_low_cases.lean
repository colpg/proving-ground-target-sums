import TargetSums.Statements
private def divisor (x:Nat):=([2,29,2,3,2,5,2,7,2,3,2,23,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,11,2,13,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,19,2,5,2,3,2,29,2,17,2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,23,2,3,2,0]:List Nat)[x-840]?.getD 0
private theorem listed (x:Nat) (lo:840≤x) (hi:x≤947) (pr:TargetSums.PrimeCase x):x∈([853,857,859,863,877,881,883,887,907,911,919,929,937,941,947]:List Nat):=by
  have proof:∀i:Fin 108,let x:=840+i.val;let d:=divisor x;x∈([853,857,859,863,877,881,883,887,907,911,919,929,937,941,947]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 108:=⟨x-840,by omega⟩
  have eq:840+i.val=x:=by dsimp [i];omega
  have h:=proof i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|⟨a,b,f⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,f⟩).elim
theorem TargetSums.prime_band_840_6732_by_low_cases
    (h0:TargetSums.prime_cases_853_857.Statement)
    (h1:TargetSums.prime_cases_859_863.Statement)
    (h2:TargetSums.prime_cases_877_881.Statement)
    (h3:TargetSums.prime_cases_883_887.Statement)
    (h4:TargetSums.prime_cases_907_911.Statement)
    (h5:TargetSums.prime_cases_919_929.Statement)
    (h6:TargetSums.prime_cases_937_937.Statement)
    (h7:TargetSums.prime_cases_941_947.Statement)
    (h8:TargetSums.prime_range_948_2052.Statement)
    (h9:TargetSums.prime_range_2053_4401.Statement)
    (h10:TargetSums.prime_range_4402_4738.Statement)
    (h11:TargetSums.prime_range_4739_6732.Statement)
    :TargetSums.prime_band_840_6732.Statement:=by
  intro x lo hi pr
  by_cases small:x≤947
  · have h:=listed x lo small pr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 853 (by decide)
    · exact h0 857 (by decide)
    · exact h1 859 (by decide)
    · exact h1 863 (by decide)
    · exact h2 877 (by decide)
    · exact h2 881 (by decide)
    · exact h3 883 (by decide)
    · exact h3 887 (by decide)
    · exact h4 907 (by decide)
    · exact h4 911 (by decide)
    · exact h5 919 (by decide)
    · exact h5 929 (by decide)
    · exact h6 937 (by decide)
    · exact h7 941 (by decide)
    · exact h7 947 (by decide)
  · have above : 948 ≤ x := by omega
    by_cases below0 : x ≤ 2052
    · exact h8 x (by omega) below0 pr
    by_cases below1 : x ≤ 4401
    · exact h9 x (by omega) below1 pr
    by_cases below2 : x ≤ 4738
    · exact h10 x (by omega) below2 pr
    exact h11 x (by omega) hi pr
