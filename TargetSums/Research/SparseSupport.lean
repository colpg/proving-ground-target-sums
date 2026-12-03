import TargetSums.Reduction

namespace TargetSums.SparseSupport

private def pack (base : Nat) (digit : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => digit x + base * pack base digit xs

private theorem pack_lt (b : Nat) (f : Nat → Nat) (_hb : 0 < b)
    (hf : ∀ x, f x < b) (xs : List Nat) : pack b f xs < b ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have h := Nat.mul_le_mul_left b (show pack b f xs + 1 ≤ b ^ xs.length from ih)
    simp only [Nat.mul_add, Nat.mul_one] at h
    simp only [pack, List.length_cons, Nat.pow_succ, Nat.mul_comm (b ^ _)]
    have := hf x
    omega

private theorem same_digits (b : Nat) (f g : Nat → Nat) (hb : 0 < b)
    (hf : ∀ x, f x < b) (hg : ∀ x, g x < b) (xs : List Nat)
    (h : pack b f xs = pack b g xs) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change f x + b * _ = g x + b * _ at h
    have hi := congrArg (· / b) h
    have lo := congrArg (· % b) h
    simp [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf x), Nat.div_eq_of_lt (hg x)] at hi
    simp [Nat.mod_eq_of_lt (hf x), Nat.mod_eq_of_lt (hg x)] at lo
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · exact lo
    · exact ih hi y h'

private theorem collision (p k : Nat) (h : k < p) (f : Nat → Nat) (bound : ∀ a < p, f a < k) :
    ∃ a b, a < b ∧ b < p ∧ f a = f b := by
  apply Classical.byContradiction; intro no
  have nd : ((List.range p).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro a b _ hb hab heq
    exact no ⟨a,b,hab,List.mem_range.mp hb,heq⟩
  have hle := nd.length_le_of_subset (l₂ := List.range k) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (bound x (List.mem_range.mp hx)))
  simp at hle; omega

private theorem distinct_residues {p a b x : Nat} (hu : Nat.Coprime p x)
    (lt : a < b) (hp : b < p) : (a*x)%p ≠ (b*x)%p := by
  intro eq
  obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp eq
  have hx : p ∣ (b-a)*x := by
    have hle : j*p ≤ i*p := by
      have := Nat.mul_le_mul_right x (Nat.le_of_lt lt); omega
    refine ⟨i-j, ?_⟩
    rw [Nat.sub_mul, Nat.mul_comm p (i-j), Nat.sub_mul]
    omega
  have d := hu.dvd_of_dvd_mul_right hx
  have := Nat.le_of_dvd (show 0 < b-a by omega) d
  omega

private theorem residue_total (p d : Nat) (xs : List Nat) :
    (xs.map (fun x => d*x%p)).sum % p = (d*xs.sum)%p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

private theorem sum_gap (A B : Nat → Nat) (q : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, A x < B x ∧ B x ≤ A x + q) :
    (xs.map A).sum + xs.length ≤ (xs.map B).sum ∧
      (xs.map B).sum ≤ (xs.map A).sum + xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- One colouring excludes every multiple of the modulus simultaneously.
The nonempty proviso matters: the empty sum is divisible by every modulus. -/
theorem sparse_units_no_multiple (p : Nat) (s : List Nat)
    (large : (s.length+1)^s.length < p) (units : ∀ x ∈ s, Nat.Coprime p x) :
    ∃ c : Nat → Bool, ∀ xs : List Nat, xs.Sublist s →
      (∃ k, ∀ x ∈ xs, c x = k) → xs ≠ [] → ¬ p ∣ xs.sum := by
  let m := s.length
  let b := m+1
  let q := p/b
  let R := fun d x : Nat => (d*x)%p
  let F := fun d x : Nat => R d x / (q+1)
  have bp : 0 < b := Nat.succ_pos _
  have pp : 0 < p := Nat.zero_lt_of_lt large
  have dec := Nat.div_add_mod p b
  have rem := Nat.mod_lt p bp
  have Flt : ∀ d x, F d x < b := by
    intro d x
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr
    have h := Nat.mod_lt (d*x) pp
    change (d*x)%p < b*(p/b+1)
    rw [Nat.mul_add,Nat.mul_one]; omega
  obtain ⟨a,d,ad,dp,eq⟩ := collision p (b^m) large
    (fun d => pack b (F d) s) (fun d _ => pack_lt b (F d) bp (Flt d) s)
  have same := same_digits b (F a) (F d) bp (Flt a) (Flt d) s eq
  have near : ∀ x ∈ s, R a x ≤ R d x + q ∧ R d x ≤ R a x + q := by
    intro x hx
    have hq : R a x / (q+1) = R d x / (q+1) := same x hx
    have ha := Nat.div_add_mod (R a x) (q+1)
    have hd := Nat.div_add_mod (R d x) (q+1)
    rw [hq] at ha
    have ar : (R a x) % (q+1) < q+1 := Nat.mod_lt _ (Nat.succ_pos q)
    have dr : (R d x) % (q+1) < q+1 := Nat.mod_lt _ (Nat.succ_pos q)
    omega
  refine ⟨fun x => decide (R a x < R d x), ?_⟩
  intro xs sub mono nonempty dvd
  have lens := sub.length_le
  have small : xs.length*q < p := by
    have le : xs.length*q ≤ m*q := Nat.mul_le_mul_right q lens
    have hdiv : (m+1)*q ≤ p := by change b*(p/b) ≤ p; omega
    change xs.length ≤ m at lens
    rw [Nat.succ_mul] at hdiv
    by_cases z : q=0
    · simpa [z] using pp
    · exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero z)) hdiv)
  have lenpos : 0 < xs.length := by
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons => simp
  have divides (y : Nat) : p ∣ (xs.map (R y)).sum := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show (xs.map (R y)).sum % p = y*xs.sum%p from residue_total _ _ _]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd dvd y)
  have impossible (A B : Nat → Nat) (ha : p ∣ (xs.map A).sum) (hb : p ∣ (xs.map B).sum)
      (h : ∀ x ∈ xs, A x < B x ∧ B x ≤ A x + q) : False := by
    obtain ⟨l,u⟩ := sum_gap A B q xs h
    have dv := Nat.dvd_sub hb ha
    have := Nat.le_of_dvd (show 0 < (xs.map B).sum - (xs.map A).sum by omega) dv
    omega
  obtain ⟨k,hk⟩ := mono
  cases k with
  | true =>
    apply impossible (R a) (R d) (divides a) (divides d)
    intro x hx
    exact ⟨of_decide_eq_true (hk x hx), (near x (sub.subset hx)).2⟩
  | false =>
    apply impossible (R d) (R a) (divides d) (divides a)
    intro x hx
    have h := of_decide_eq_false (hk x hx)
    have ne := distinct_residues (units x (sub.subset hx)) ad dp
    change R a x ≠ R d x at ne
    exact ⟨by omega,(near x (sub.subset hx)).1⟩

/-- The original target-p statement, as a corollary of simultaneous avoidance. -/
theorem sparse_units (p : Nat) (s : List Nat)
    (large : (s.length+1)^s.length < p) (units : ∀ x ∈ s, Nat.Coprime p x) :
    ∃ c : Nat → Bool, ∀ xs : List Nat, xs.Sublist s →
      (∃ k, ∀ x ∈ xs, c x = k) → xs.sum ≠ p := by
  obtain ⟨c, hc⟩ := sparse_units_no_multiple p s large units
  refine ⟨c, ?_⟩
  intro xs sub mono eqsum
  have pos := Nat.zero_lt_of_lt large
  have nonempty : xs ≠ [] := by intro e; subst xs; simp at eqsum; omega
  exact hc xs sub mono nonempty (eqsum ▸ Nat.dvd_refl p)

private theorem prime_unit {p x : Nat} (prime : PrimeCase p) (pos : 0 < x) (lt : x < p) :
    Nat.Coprime p x := by
  let g := Nat.gcd p x
  have gd : g ∣ p := Nat.gcd_dvd_left _ _
  have gx : g ∣ x := Nat.gcd_dvd_right _ _
  have gl : g < p := Nat.lt_of_le_of_lt (Nat.le_of_dvd pos gx) lt
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ pos
  change g = 1
  apply Classical.byContradiction; intro ne
  obtain ⟨k,hk⟩ := gd
  have big : 2 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      cases k with
      | zero => simp at hk; omega
      | succ k => omega
  exact prime ⟨g,k,by omega,big,hk⟩

/-- On a prime target p, an m-vertex support with (m+1)^m < p can be
two-coloured to avoid every monochromatic sublist summing to p. This is not
a colouring of the whole interval and is not a refutation of after47. -/
theorem sparse_prime {p : Nat} (prime : PrimeCase p) (s : List Nat)
    (legal : ∀ x ∈ s, 0 < x ∧ x < p) (large : (s.length+1)^s.length < p) :
    ∃ c : Nat → Bool, ∀ xs : List Nat, xs.Sublist s →
      (∃ k, ∀ x ∈ xs, c x = k) → xs.sum ≠ p :=
  sparse_units p s large (fun x hx => prime_unit prime (legal x hx).1 (legal x hx).2)

end TargetSums.SparseSupport
