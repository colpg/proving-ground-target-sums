import TargetSums.Basic
import TargetSums.TwoColour

namespace TargetSums

/-- A library result, not an open challenge: the two-colour threshold due to
Dexagon implies the lower bound for the arbitrary-size subset definition. -/
theorem two_forced (n : Nat) (hn : 12 ≤ n) : ¬ Avoidable n 2 := by
  rintro ⟨c,hc⟩
  let b := fun x => decide ((c x).val = 1)
  have inj {x y : Nat} (e : b x = b y) : c x = c y := by
    apply Fin.ext
    have h1 := (c x).isLt
    have h2 := (c y).isLt
    dsimp [b] at e
    by_cases ex : (c x).val = 1 <;> by_cases ey : (c y).val = 1 <;> simp_all <;> omega
  rcases TargetSum.every_target n hn b with ⟨a,d,ha,had,hd,h,e⟩ | ⟨a,d,f,ha,had,hdf,hf,h,e,g⟩
  · apply hc
    refine ⟨c a,[a,d],by simp [had],?_,by simpa using h⟩
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact ⟨ha,by omega,rfl⟩
    · exact ⟨by omega,hd,(inj e).symm⟩
  · apply hc
    refine ⟨c a,[a,d,f],by simp [had,hdf,show a<f by omega],?_,by simpa [Nat.add_assoc] using h⟩
    intro x hx; simp at hx; rcases hx with rfl|rfl|rfl
    · exact ⟨ha,by omega,rfl⟩
    · exact ⟨by omega,by omega,(inj e).symm⟩
    · exact ⟨by omega,hf,(inj (e.trans g)).symm⟩
end TargetSums
