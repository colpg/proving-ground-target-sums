import Std.Tactic
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 10000
namespace TargetSum

/-- No repetition; zero, n and integers greater than n cannot occur. -/
def Hit (n : Nat) (c : Nat → Bool) : Prop :=
  (∃ a b, 0 < a ∧ a < b ∧ b < n ∧ a + b = n ∧ c a = c b) ∨
  (∃ a b d, 0 < a ∧ a < b ∧ b < d ∧ d < n ∧ a + b + d = n ∧ c a = c b ∧ c b = c d)

private theorem obstruction12 : ∀ (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Bool),
    (x1 ≠ x11) →
    (x2 ≠ x10) →
    (x3 ≠ x9) →
    (x4 ≠ x8) →
    (x5 ≠ x7) →
    (¬ (x1 = x2 ∧ x2 = x9)) →
    (¬ (x1 = x3 ∧ x3 = x8)) →
    (¬ (x1 = x4 ∧ x4 = x7)) →
    (¬ (x1 = x5 ∧ x5 = x6)) →
    (¬ (x2 = x3 ∧ x3 = x7)) →
    (¬ (x2 = x4 ∧ x4 = x6)) →
    (¬ (x3 = x4 ∧ x4 = x5)) →
    False := by decide

private theorem twelve (c : Nat → Bool) : Hit 12 c := by
  apply Classical.byContradiction
  intro h
  apply obstruction12 (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)
  · exact fun e => h (.inl ⟨1, 11, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inl ⟨2, 10, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inl ⟨3, 9, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inl ⟨4, 8, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inl ⟨5, 7, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨1, 2, 9, by decide, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨1, 3, 8, by decide, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨1, 4, 7, by decide, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨1, 5, 6, by decide, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨2, 3, 7, by decide, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨2, 4, 6, by decide, by decide, by decide, by decide, rfl, e⟩)
  · exact fun e => h (.inr ⟨3, 4, 5, by decide, by decide, by decide, by decide, rfl, e⟩)

private theorem third : ∀ (a b d : Bool), a ≠ d → b ≠ d → a = b := by decide

/-- A same-colour pair below the midpoint forces its sum to have that colour. -/
private theorem extend {n : Nat} {c : Nat → Bool} (h : ¬ Hit n c)
    (a b : Nat) (ha : 0 < a) (hab : a < b) (hs : 2*(a+b) < n)
    (e : c a = c b) : c (a+b) = c a := by
  let d := n - (a+b)
  have hd : a+b < d := by dsimp [d]; omega
  have hd' : d < n := by dsimp [d]; omega
  have he : a+b+d = n := by dsimp [d]; omega
  apply third _ _ (c d)
  · exact fun p => h (.inl ⟨a+b, d, by omega, hd, hd', he, p⟩)
  · exact fun p => h (.inr ⟨a, b, d, ha, hab, by omega, hd', he, e, e.symm.trans p⟩)

private theorem six : ∀ (a b c d e f : Bool),
    (a = b → c = a) → (a = c → d = a) → (a = d → e = a) →
    (b = c → e = b) → (a = e → f = a) → (b = d → f = b) →
    d = c ∧ e = c ∧ f = c := by decide

/-- Every target n≥12 forces a monochromatic pair or triple, not just some subset. -/
theorem every_target (n : Nat) (hn : 12 ≤ n) (c : Nat → Bool) : Hit n c := by
  by_cases twelveEq : n = 12
  · subst n; exact twelve c
  apply Classical.byContradiction
  intro h
  have E := extend h
  obtain ⟨h4,h5,h6⟩ := six (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    (E 1 2 (by decide) (by decide) (by omega))
    (E 1 3 (by decide) (by decide) (by omega))
    (E 1 4 (by decide) (by decide) (by omega))
    (E 2 3 (by decide) (by decide) (by omega))
    (E 1 5 (by decide) (by decide) (by omega))
    (E 2 4 (by decide) (by decide) (by omega))
  have block : ∀ m : Nat, 3 ≤ m → 2*m < n → c m = c 3 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro lo hi
      by_cases s : m ≤ 6
      · have cases' : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
        rcases cases' with rfl | rfl | rfl | rfl <;> first | rfl | assumption
      · have b := ih (m-3) (by omega) (by omega) (by omega)
        have v := E 3 (m-3) (by decide) (by omega) (by omega) b.symm
        rwa [show 3 + (m-3) = m by omega] at v
  let p := (n-1)/2
  let q := n - 3 - p
  have e₁ : c q = c 3 := block q (by dsimp [q,p]; omega) (by dsimp [q,p]; omega)
  have e₂ : c p = c 3 := block p (by dsimp [p]; omega) (by dsimp [p]; omega)
  exact h (.inr ⟨3,q,p,by decide,by dsimp [q,p]; omega,by dsimp [q,p]; omega,
    by dsimp [p]; omega, by dsimp [q,p]; omega, e₁.symm, e₁.trans e₂.symm⟩)

def sums : List Nat → List Nat
  | [] => [0]
  | a :: xs => sums xs ++ (sums xs).map (a + ·)

theorem sublist_sum {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ∈ sums ys := by
  induction h with
  | slnil => decide
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def red : List Nat := [1,3,4,5,9]
def blue : List Nat := [2,6,7,8,10]

theorem colours_cover : ∀ x : Fin 11, 0 < x.val → (x.val ∈ red ↔ x.val ∉ blue) := by decide

/-- Both lists are in increasing order; every subset has a sublist in that order. -/
theorem eleven_avoids {xs : List Nat} (h : xs.Sublist red ∨ xs.Sublist blue) : xs.sum ≠ 11 := by
  rintro eq
  rcases h with h | h
  · exact (by decide : 11 ∉ sums red) (eq ▸ sublist_sum h)
  · exact (by decide : 11 ∉ sums blue) (eq ▸ sublist_sum h)

#print axioms every_target
#print axioms eleven_avoids
end TargetSum
