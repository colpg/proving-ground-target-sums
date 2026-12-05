import TargetSums.Statements
private def divisor (p:Nat):=([2,11,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,7,2,17,2,3,2,0,2,5,2,3,2,13,2,7,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,11,2,3,2,17,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0]:List Nat)[p-252]?.getD 0
private theorem listed (p:Nat) (lo:252≤p) (hi:p≤359) (pr:TargetSums.PrimeCase p):p∈([257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359]:List Nat):=by
  have table:∀i:Fin 108, let x:=252+i.val; let d:=divisor x; x∈([257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359]:List Nat) ∨ (2≤d ∧ 2≤x/d ∧ x=d*(x/d)):=by decide +kernel
  let i:Fin 108:=⟨p-252,by omega⟩
  have eq:252+i.val=p:=by dsimp [i];omega
  have result:=table i
  dsimp only at result
  rw [eq] at result
  rcases result with mem|⟨a,b,e⟩
  · exact mem
  · exact (pr ⟨_,_,a,b,e⟩).elim
theorem TargetSums.prime_band_252_6732_by_low_cases
    (h0:TargetSums.prime_cases_257_269.Statement)
    (h1:TargetSums.prime_cases_271_281.Statement)
    (h2:TargetSums.prime_cases_283_293.Statement)
    (h3:TargetSums.prime_cases_307_311.Statement)
    (h4:TargetSums.prime_cases_313_317.Statement)
    (h5:TargetSums.prime_cases_331_337.Statement)
    (h6:TargetSums.prime_cases_347_349.Statement)
    (h7:TargetSums.prime_cases_353_359.Statement)
    (h8:TargetSums.prime_band_360_6732.Statement)
    : TargetSums.prime_band_252_6732.Statement:=by
  intro p lo hi pr
  by_cases small:p≤359
  · have mem:=listed p lo small pr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 257 (by decide)
    · exact h0 263 (by decide)
    · exact h0 269 (by decide)
    · exact h1 271 (by decide)
    · exact h1 277 (by decide)
    · exact h1 281 (by decide)
    · exact h2 283 (by decide)
    · exact h2 293 (by decide)
    · exact h3 307 (by decide)
    · exact h3 311 (by decide)
    · exact h4 313 (by decide)
    · exact h4 317 (by decide)
    · exact h5 331 (by decide)
    · exact h5 337 (by decide)
    · exact h6 347 (by decide)
    · exact h6 349 (by decide)
    · exact h7 353 (by decide)
    · exact h7 359 (by decide)
  · exact h8 p (by omega) hi pr
