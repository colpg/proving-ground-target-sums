import TargetSums.Research.SparseSupport

namespace TargetSums.SparseSupport

/-- Keep only entries off the progression of multiples of p. -/
def offAxis (p x : Nat) : Bool := decide (¬p ∣ x)

private theorem off_mod (p : Nat) (xs : List Nat) :
    (xs.filter (offAxis p)).sum % p = xs.sum % p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases dx : p ∣ x
    · simp only [List.filter_cons, offAxis, dx, List.sum_cons]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dx, Nat.zero_add, Nat.mod_mod]
      exact ih
    · have keep : offAxis p x = true := by simp [offAxis, dx]
      simp only [List.filter_cons,keep,↓reduceIte,List.sum_cons]
      rw [Nat.add_mod, ih, ← Nat.add_mod]

private theorem divide_total (p : Nat) (xs : List Nat) (h : ∀ x ∈ xs, p ∣ x) :
    (xs.map (· / p)).sum * p = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [Nat.div_mul_cancel (h x (by simp)),ih (fun y hy => h y (by simp [hy]))]

private theorem unit_of_not_dvd {p x : Nat} (prime : PrimeCase p) (hp : 0 < p)
    (hx : ¬p ∣ x) : Nat.Coprime p x := by
  let g := Nat.gcd p x
  have gd : g ∣ p := Nat.gcd_dvd_left _ _
  have gx : g ∣ x := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have gl : g < p := by
    have le := Nat.le_of_dvd hp gd
    have ne : g ≠ p := by intro e; rw [e] at gx; exact hx gx
    omega
  change g = 1
  apply Classical.byContradiction; intro ne
  obtain ⟨k,hk⟩ := gd
  have big : 2 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => cases k with
      | zero => simp at hk; omega
      | succ k => omega
  exact prime ⟨g,k,by omega,big,hk⟩

/-- If m is avoidable with r ≥ 2 colours, a sufficiently small set of
off-axis entries cannot force m*p at a prime p. The on-axis entries may be
as numerous as desired. This only colours the specified support. -/
theorem sparse_prime_lift {m p r : Nat} (hr : 2 ≤ r) (prime : PrimeCase p)
    (hp : 0 < p) (avoid : Avoidable m r) (s : List Nat)
    (legal : ∀ x ∈ s, 0 < x ∧ x < m*p)
    (large : ((s.filter (offAxis p)).length+1)^(s.filter (offAxis p)).length < p) :
    ∃ g : Nat → Fin r, ∀ xs : List Nat, xs.Sublist s → xs.Pairwise (· < ·) →
      (∃ k, ∀ x ∈ xs, g x = k) → xs.sum ≠ m*p := by
  classical
  obtain ⟨base, noBase⟩ := avoid
  obtain ⟨shade, noMultiple⟩ := sparse_units_no_multiple p (s.filter (offAxis p)) large
    (fun x hx => unit_of_not_dvd prime hp (of_decide_eq_true (List.mem_filter.mp hx).2))
  let paint : Bool → Fin r := fun b => if b then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have inject : ∀ {a b}, paint a = paint b → a = b := by
    intro a b h; have := congrArg Fin.val h
    cases a <;> cases b <;> simp_all [paint]
  let g := fun x => if p ∣ x then base (x/p) else paint (shade x)
  refine ⟨g,?_⟩
  intro xs sub sorted mono eqsum
  obtain ⟨k,hk⟩ := mono
  by_cases ex : ∃ z ∈ xs, ¬p ∣ z
  · obtain ⟨z,hz,dz⟩ := ex
    have zmem : z ∈ xs.filter (offAxis p) := List.mem_filter.mpr ⟨hz,by simp [offAxis,dz]⟩
    apply noMultiple (xs.filter (offAxis p)) (sub.filter (offAxis p))
    · refine ⟨shade z,?_⟩
      intro y hy
      obtain ⟨inxs,good⟩ := List.mem_filter.mp hy
      have dy : ¬p ∣ y := of_decide_eq_true good
      apply inject
      have e := (hk y inxs).trans (hk z hz).symm
      simpa [g,dy,dz] using e
    · intro e; rw [e] at zmem; cases zmem
    · apply Nat.dvd_of_mod_eq_zero
      rw [off_mod,eqsum]; simp
  · have all : ∀ x ∈ xs, p ∣ x := by
      intro x hx; apply Classical.byContradiction; intro dx; exact ex ⟨x,hx,dx⟩
    apply noBase
    refine ⟨k,xs.map (·/p),List.pairwise_map.mpr ?_,?_,?_⟩
    · apply sorted.imp_of_mem
      intro x y hx hy xy
      have e := Nat.div_mul_cancel (all x hx)
      have f := Nat.div_mul_cancel (all y hy)
      have lt : x/p*p < y/p*p := by simpa only [e,f] using xy
      exact Nat.lt_of_mul_lt_mul_right lt
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨pos,lt⟩ := legal x (sub.subset hx)
      have e := Nat.div_mul_cancel (all x hx)
      refine ⟨?_,(Nat.div_lt_iff_lt_mul hp).mpr lt,?_⟩
      · apply Nat.pos_of_ne_zero; intro z
        rw [z,Nat.zero_mul] at e; omega
      · simpa [g,all x hx] using hk x hx
    · exact Nat.eq_of_mul_eq_mul_right hp ((divide_total p xs all).trans eqsum)

end TargetSums.SparseSupport
