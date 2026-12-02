import Std.Tactic

namespace TargetSums

/-- An ordinary sum; the increasing order represents a finite set once,
without repetitions. The colouring outside 1,...,n-1 is immaterial. -/
def Represented (n : Nat) {r : Nat} (c : Nat → Fin r) : Prop :=
  ∃ (k : Fin r) (xs : List Nat), xs.Pairwise (· < ·) ∧
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = k) ∧ xs.sum = n

def Avoidable (n r : Nat) : Prop := ∃ c : Nat → Fin r, ¬ Represented n c

/-- Exact because an avoiding colouring is still one when given extra labels. -/
def Exact (n r : Nat) : Prop := Avoidable n r ∧ ∀ j < r, ¬ Avoidable n j

theorem weaken {n i j : Nat} (h : i ≤ j) (a : Avoidable n i) : Avoidable n j := by
  obtain ⟨c,hc⟩ := a
  refine ⟨fun x => (c x).castLE h, ?_⟩
  rintro ⟨k,xs,hs,hx,sum⟩
  cases xs with
  | nil =>
    exact hc ⟨c 0,[],by simp,by simp,sum⟩
  | cons u us =>
    have hu := (hx u (by simp)).2.2
    refine hc ⟨c u, u::us,hs,?_,sum⟩
    intro x hit
    have e := hx x hit
    exact ⟨e.1,e.2.1,Fin.ext (congrArg (fun z : Fin j => z.val) (e.2.2.trans hu.symm))⟩

theorem exact_of_adjacent {n r : Nat} (up : Avoidable n (r+1)) (lo : ¬ Avoidable n r) :
    Exact n (r+1) := ⟨up,fun _ h a => lo (weaken (by omega) a)⟩

private theorem scale_sum (d : Nat) (xs : List Nat) :
    (xs.map (d * ·)).sum = d * xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.mul_add]

/-- Exclusion propagates to multiples, not necessarily to the next integer. -/
theorem forced_multiple {n r : Nat} (d : Nat) (hd : 0 < d)
    (h : ¬ Avoidable n r) : ¬ Avoidable (d*n) r := by
  rintro ⟨c,no⟩
  apply h
  refine ⟨fun x => c (d*x),?_⟩
  rintro ⟨k,xs,sorted,inside,total⟩
  apply no
  refine ⟨k,xs.map (d * ·),List.pairwise_map.mpr ?_,?_,by rw [scale_sum,total]⟩
  · exact sorted.imp (fun hxy => Nat.mul_lt_mul_of_pos_left hxy hd)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx0,hxn,hc⟩ := inside x hx
    exact ⟨Nat.mul_pos hd hx0,Nat.mul_lt_mul_of_pos_left hxn hd,hc⟩

end TargetSums
