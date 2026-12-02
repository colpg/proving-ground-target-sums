import TargetSums.Basic

namespace TargetSums

/-- No factorisation with both factors greater than one. Used only at n ≥ 48. -/
def PrimeCase (n : Nat) : Prop := ¬ ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ n = a*b

/-- If all proper divisors are small, this particular n cannot be disposed
of by multiplying an already forced target in the range from 48 upwards. -/
def Primitive (n : Nat) : Prop := ∀ m : Nat, 48 ≤ m → m < n → ¬ m ∣ n

theorem frontier_reduction :
    (∀ n : Nat, 48 ≤ n → ¬ Avoidable n 3) ↔
    ((∀ p : Nat, 48 ≤ p → PrimeCase p → ¬ Avoidable p 3) ∧
     (∀ n : Nat, 48 ≤ n → n ≤ 2209 → Primitive n → ¬ PrimeCase n → ¬ Avoidable n 3)) := by
  constructor
  · exact fun h => ⟨fun p hp _ => h p hp,fun n hn _ _ _ => h n hn⟩
  rintro ⟨primes,small⟩ n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases prime : PrimeCase n
    · exact primes n hn prime
    by_cases prim : Primitive n
    · have factors : ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ n = a*b :=
        Classical.byContradiction prime
      obtain ⟨a,b,ha,hb,rfl⟩ := factors
      have fa : a < a*b := by
        have e := Nat.mul_lt_mul_of_pos_left (show 1<b by omega) (show 0<a by omega)
        simpa using e
      have fb : b < a*b := by
        have e := Nat.mul_lt_mul_of_pos_right (show 1<a by omega) (show 0<b by omega)
        simpa using e
      have aa : a ≤ 47 := by
        apply Classical.byContradiction
        intro neg; exact prim a (by omega) fa ⟨b,rfl⟩
      have bb : b ≤ 47 := by
        apply Classical.byContradiction
        intro neg; exact prim b (by omega) fb ⟨a,Nat.mul_comm a b⟩
      exact small (a*b) hn (Nat.mul_le_mul aa bb) prim prime
    · unfold Primitive at prim
      have e : ∃ m : Nat, 48 ≤ m ∧ m < n ∧ m ∣ n := by
        apply Classical.byContradiction
        intro no; exact prim fun m hm lt dv => no ⟨m,hm,lt,dv⟩
      obtain ⟨m,hm,lt,d,hd⟩ := e
      have pos : 0 < d := by
        by_cases z : d=0
        · simp [z] at hd; omega
        · omega
      rw [hd,Nat.mul_comm]
      exact forced_multiple d pos (ih m lt hm)

end TargetSums
