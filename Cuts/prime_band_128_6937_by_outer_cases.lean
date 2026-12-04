import TargetSums.Statements
private def lowerBandFactor (p : Nat) : Nat := ([0,0,0,0,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,11,2,0,2,3,2,5,2,7,2,3,2,13,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,13,2,3,2,0] : List Nat)[p]?.getD 0
private theorem lowerBandList (p : Nat) (lo : 128≤p) (hi : p≤251) (pr : TargetSums.PrimeCase p) : p ∈ ([131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List Nat) := by
  have cert : ∀ m : Fin 252, let x:=m.val; let a:=lowerBandFactor x; x<128 ∨ x∈([131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List Nat) ∨ (2≤a ∧ 2≤x/a ∧ x=a*(x/a)) := by decide +kernel
  rcases cert ⟨p,by omega⟩ with small|yes|⟨a,b,eq⟩
  · change p<128 at small; omega
  · exact yes
  · exact (pr ⟨_,_,a,b,eq⟩).elim
theorem TargetSums.prime_band_128_6937_by_outer_cases
    (h0 : TargetSums.prime_cases_131_151.Statement)
    (h1 : TargetSums.prime_cases_157_173.Statement)
    (h2 : TargetSums.prime_cases_179_191.Statement)
    (h3 : TargetSums.prime_cases_193_199.Statement)
    (h4 : TargetSums.prime_cases_211_223.Statement)
    (h5 : TargetSums.prime_cases_227_229.Statement)
    (h6 : TargetSums.prime_cases_233_239.Statement)
    (h7 : TargetSums.prime_cases_241_251.Statement)
    (h8 : TargetSums.prime_band_252_6732.Statement)
    (h9 : TargetSums.prime_band_6733_6937.Statement)
    : TargetSums.prime_band_128_6937.Statement := by
  intro p lo hi pr
  by_cases low : p≤251
  · have mem:=lowerBandList p lo low pr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 131 (by decide)
    · exact h0 137 (by decide)
    · exact h0 139 (by decide)
    · exact h0 149 (by decide)
    · exact h0 151 (by decide)
    · exact h1 157 (by decide)
    · exact h1 163 (by decide)
    · exact h1 167 (by decide)
    · exact h1 173 (by decide)
    · exact h2 179 (by decide)
    · exact h2 181 (by decide)
    · exact h2 191 (by decide)
    · exact h3 193 (by decide)
    · exact h3 197 (by decide)
    · exact h3 199 (by decide)
    · exact h4 211 (by decide)
    · exact h4 223 (by decide)
    · exact h5 227 (by decide)
    · exact h5 229 (by decide)
    · exact h6 233 (by decide)
    · exact h6 239 (by decide)
    · exact h7 241 (by decide)
    · exact h7 251 (by decide)
  by_cases mid : p≤6732
  · exact h8 p (by omega) mid pr
  · exact h9 p (by omega) hi pr
