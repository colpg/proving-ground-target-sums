import TargetSums.Basic

namespace TargetSums

/-- Distinct, same-colour summands strictly below half the target. -/
def MadeBelowHalf (n : Nat) {r : Nat} (c : Nat → Fin r) (k : Fin r) (s : Nat) : Prop :=
  ∃ xs : List Nat, xs.Pairwise (· < ·) ∧ xs.sum = s ∧
    ∀ x ∈ xs, 0 < x ∧ 2*x < n ∧ c x = k

private theorem elem_le_total {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|tail
    · omega
    · have := ih tail; omega

/-- Reticuli's half-domain criterion. If n is even the midpoint is in the
upper part; its complementary sum n/2 is tested in the lower part. The
complement is strictly positive (the empty subset does not obstruct). -/
theorem avoidable_iff_half {n r : Nat} (hn : 2 ≤ n) :
    Avoidable n r ↔ ∃ c : Nat → Fin r,
      (∀ k, ¬ MadeBelowHalf n c k n) ∧
      (∀ s, 0 < s → 2*s ≤ n → ∃ k, ¬ MadeBelowHalf n c k s) := by
  constructor
  · rintro ⟨c,no⟩
    refine ⟨c,?_,?_⟩
    · rintro k ⟨xs,sorted,total,ok⟩
      exact no ⟨k,xs,sorted,fun x hx => by
        obtain ⟨pos,sm,col⟩ := ok x hx
        exact ⟨pos,by omega,col⟩,total⟩
    · intro s pos sm
      let z := n-s
      refine ⟨c z,?_⟩
      rintro ⟨xs,sorted,total,ok⟩
      apply no
      refine ⟨c z,xs++[z],List.pairwise_append.mpr ⟨sorted,by simp,?_⟩,?_,?_⟩
      · intro x hx y hy
        have hy' : y=z := by simpa using hy
        have xsm := (ok x hx).2.1
        dsimp [z] at *; omega
      · intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · obtain ⟨xp,xsm,col⟩ := ok x hx; exact ⟨xp,by omega,col⟩
        · have eq : x=z := by simpa using hx
          subst x
          exact ⟨by dsimp [z]; omega,by dsimp [z]; omega,rfl⟩
      · simp [List.sum_append,total,z]; omega
  · rintro ⟨c,no,missing⟩
    classical
    let valid := fun x : Nat => x<n ∧ n≤2*x
    have gap (x : Nat) (hx : valid x) : ∃ k, ¬MadeBelowHalf n c k (n-x) := by
      obtain ⟨lo,hi⟩ := hx
      exact missing _ (by omega) (by omega)
    let f := fun x => if hx : valid x then (gap x hx).choose else c x
    have small {x : Nat} (hx : 2*x<n) : f x=c x := by
      have h : ¬valid x := fun v => (Nat.not_le_of_lt hx) v.2
      simp [f,h]
    refine ⟨f,?_⟩
    rintro ⟨k,xs,sorted,inside,total⟩
    rcases List.eq_nil_or_concat xs with rfl|⟨ys,z,e⟩
    · simp at total; omega
    simp only [List.concat_eq_append] at e
    subst xs
    obtain ⟨sy,_,order⟩ := List.pairwise_append.mp sorted
    have tz : ys.sum+z=n := by simpa [List.sum_append] using total
    have hz := inside z (by simp)
    have low (x : Nat) (hx : x ∈ ys) : 0 < x ∧ 2*x<n ∧ c x=k := by
      obtain ⟨pos,_,col⟩ := inside x (List.mem_append_left _ hx)
      have xz := order x hx z (by simp)
      have xs := elem_le_total hx
      have xsm : 2*x<n := by omega
      exact ⟨pos,xsm,(small xsm).symm.trans col⟩
    by_cases zlow : 2*z<n
    · apply no k
      refine ⟨ys++[z],sorted,total,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact low x hx
      · have eq : x=z := by simpa using hx
        subst x
        exact ⟨hz.1,zlow,(small zlow).symm.trans hz.2.2⟩
    · have val : valid z := ⟨hz.2.1,by omega⟩
      have nc := (gap z val).choose_spec
      have fk : (gap z val).choose=k := by simpa [f,val] using hz.2.2
      rw [fk] at nc
      exact nc ⟨ys,sy,by omega,low⟩

end TargetSums
