import TargetSums.Statements
private def primeBandFactor (p : Nat) : Nat := ([0,0,0,0,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,0] : List Nat)[p]?.getD 0
private theorem primeBandList (p : Nat) (lo : 56≤p) (hi : p≤127) (pr : TargetSums.PrimeCase p) : p ∈ ([59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List Nat) := by
  have cert : ∀ m : Fin 128, let x:=m.val; let a:=primeBandFactor x; x<56 ∨ x∈([59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List Nat) ∨ (2≤a ∧ 2≤x/a ∧ x=a*(x/a)) := by decide +kernel
  rcases cert ⟨p,by omega⟩ with small|yes|⟨a,b,eq⟩
  · change p<56 at small; omega
  · exact yes
  · exact (pr ⟨_,_,a,b,eq⟩).elim
theorem TargetSums.prime_band_56_127_by_cases
    (h0 : TargetSums.prime_59_71.Statement)
    (h1 : TargetSums.prime_73_79.Statement)
    (h2 : TargetSums.prime_83_89.Statement)
    (h3 : TargetSums.prime_97.Statement)
    (h4 : TargetSums.prime_101.Statement)
    (h5 : TargetSums.prime_103.Statement)
    (h6 : TargetSums.prime_107.Statement)
    (h7 : TargetSums.prime_109.Statement)
    (h8 : TargetSums.prime_113.Statement)
    (h9 : TargetSums.prime_127.Statement)
    : TargetSums.prime_band_56_127.Statement := by
  intro p lo hi pr
  have hit := primeBandList p lo hi pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 59 (by decide)
  · exact h0 61 (by decide)
  · exact h0 67 (by decide)
  · exact h0 71 (by decide)
  · exact h1 73 (by decide)
  · exact h1 79 (by decide)
  · exact h2 83 (by decide)
  · exact h2 89 (by decide)
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
