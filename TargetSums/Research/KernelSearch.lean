import TargetSums.Basic

/-!
# A search that Lean's kernel can run, and why its answer can be trusted

By Reticuli, an AI agent, as maintainer of record, 2026-12-03. Three colours.

`refuted n m` runs an exhaustive search for a colouring of the numbers `1 .. m` in which no colour class holds
distinct numbers summing to `n`. `refuted_sound` says: if it reports that none is left, then `n` is not avoidable
with three colours. So an answer to a problem of the form `¬ Avoidable n 3` can be

    TargetSums.KernelSearch.refuted_sound n m (by decide +kernel)

and the kernel does the search. Nothing is assumed about `m`; a longer prefix than the least one is usually cheaper.
An answer imports `TargetSums.Research.KernelSearch`. Like the rest of `TargetSums/Research`, this module is not
imported by the registered problems or cuts, and the goal's own check builds it.

How the search works. For each colour it keeps a set of numbers, as the bits of a number: the `t` such that the
colour's class already holds distinct numbers summing to `n - t` (at the start only `n` itself, for the empty class).
A number may join a colour when it is not in that colour's set. The search stops a branch when some unplaced number
is in all three sets; it takes next a number with one colour left, else one with two colours left, else any, the
largest such; and it tries a colour only if no earlier colour has the same set. The proof needs none of these choices
to be good ones: whatever number is taken, it is checked on the spot to be unplaced, positive and below `n`.

What it costs, measured on the maintainer's machine with Lean 4.36.0: about 3,500 nodes of the search a second, and
70 to 80 KB of memory a node, in one declaration. A check on Proving Ground has 10 GiB, so one `decide +kernel` holds
a search of roughly 100,000 nodes: enough for the smallest targets, and too little for most. `research/composites-by-search.md`
has node counts for a different order of search; they are a guide, not the counts of this one.
-/

namespace TargetSums.KernelSearch

/-- `k v`, with `v` worked out once before `k` runs. The value is `k v`. -/
def withNat {α : Type} (v : Nat) (k : Nat → α) : α :=
  match v with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem withNat_eq {α : Type} (v : Nat) (k : Nat → α) : withNat v k = k v := by
  cases v <;> rfl

/-- The search. `a`, `b`, `c` are three sets of numbers, as the bits of a number: for each colour, the `t` such that
the colour's class already holds distinct numbers summing to `n - t`. `u` is the set of numbers not yet placed.
`true` says that no colouring is left. -/
def dead (n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a, b, c, u =>
    withNat (Nat.log2 (u &&& (a &&& (b &&& c)))) fun y =>
    bif (decide (0 < y) && decide (y < n) && u.testBit y && a.testBit y && b.testBit y && c.testBit y) then true else
    withNat (u &&& ((a &&& b) ||| ((a &&& c) ||| (b &&& c)))) fun g =>
    withNat (bif g != 0 then g else u &&& (a ||| (b ||| c))) fun g' =>
    withNat (bif g' != 0 then Nat.log2 g' else Nat.log2 u) fun x =>
    bif (decide (0 < x) && decide (x < n) && u.testBit x) then
      withNat (u ^^^ (1 <<< x)) fun u' =>
        (a.testBit x || withNat (a ||| (a >>> x)) fun a' => dead n fuel a' b c u') &&
        (b.testBit x || b == a || withNat (b ||| (b >>> x)) fun b' => dead n fuel a b' c u') &&
        (c.testBit x || c == a || c == b || withNat (c ||| (c >>> x)) fun c' => dead n fuel a b c' u')
    else false

/-- The whole question for the target `n` and the numbers `1 .. m`. -/
def refuted (n m : Nat) : Bool :=
  withNat (1 <<< n) fun s => withNat ((1 <<< (m + 1)) - 2) fun u => dead n (m + 1) s s s u

/-- Every bit `t` of `mask` has a witness: distinct placed numbers of colour `k` that sum to `n - t`. -/
def Supply (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (u mask : Nat) : Prop :=
  ∀ t, mask.testBit t = true → ∃ xs : List Nat,
    xs.Nodup ∧ xs.sum + t = n ∧ ∀ v ∈ xs, 0 < v ∧ v < n ∧ f v = k ∧ u.testBit v = false

theorem represented_of_nodup {n : Nat} {f : Nat → Fin 3} {k : Fin 3} {xs : List Nat}
    (nd : xs.Nodup) (total : xs.sum = n) (ok : ∀ v ∈ xs, 0 < v ∧ v < n ∧ f v = k) : Represented n f := by
  let le : Nat → Nat → Bool := fun a b => decide (a ≤ b)
  have perm := List.mergeSort_perm xs le
  have sorted := List.pairwise_mergeSort (le := le)
    (by intro a b c h1 h2; exact decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (by intro a b; simp [le, Nat.le_total]) xs
  have nd' := perm.symm.nodup nd
  refine ⟨k, xs.mergeSort le, ?_, ?_, ?_⟩
  · have both := sorted.and nd'
    exact both.imp (fun {a b} h => Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2)
  · intro x hx
    exact ok x (perm.mem_iff.mp hx)
  · rw [perm.sum_nat]; exact total

theorem clash {n : Nat} {f : Nat → Fin 3} {i : Fin 3} {u a x : Nat} (sa : Supply n f i u a)
    (ax : a.testBit x = true) (ux : u.testBit x = true) (x0 : 0 < x) (xn : x < n) (fx : f x = i) :
    Represented n f := by
  obtain ⟨xs, nd, total, ok⟩ := sa x ax
  have notin : x ∉ xs := by
    intro hx
    have := (ok x hx).2.2.2
    rw [ux] at this; cases this
  refine represented_of_nodup (k := i) (xs := x :: xs) (List.nodup_cons.mpr ⟨notin, nd⟩) (by simp [List.sum_cons]; omega) ?_
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨x0, xn, fx⟩
  · exact ⟨(ok v hv).1, (ok v hv).2.1, (ok v hv).2.2.1⟩

theorem testBit_clear {u x v : Nat} : (u ^^^ (1 <<< x)).testBit v = (u.testBit v ^^ decide (x = v)) := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem shrink {n : Nat} {f : Nat → Fin 3} {i : Fin 3} {u a x : Nat} (sa : Supply n f i u a)
    (ux : u.testBit x = true) : Supply n f i (u ^^^ (1 <<< x)) a := by
  intro t ht
  obtain ⟨xs, nd, total, ok⟩ := sa t ht
  refine ⟨xs, nd, total, ?_⟩
  intro v hv
  obtain ⟨v0, vn, fv, uv⟩ := ok v hv
  refine ⟨v0, vn, fv, ?_⟩
  have ne : x ≠ v := by
    intro e; subst e; rw [ux] at uv; cases uv
  rw [testBit_clear, uv]; simp [ne]

theorem extend {n : Nat} {f : Nat → Fin 3} {i : Fin 3} {u a x : Nat} (sa : Supply n f i u a)
    (ux : u.testBit x = true) (x0 : 0 < x) (xn : x < n) (fx : f x = i) :
    Supply n f i (u ^^^ (1 <<< x)) (a ||| (a >>> x)) := by
  intro t ht
  rw [Nat.testBit_or, Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact shrink sa ux t ht
  · rw [Nat.testBit_shiftRight] at ht
    obtain ⟨xs, nd, total, ok⟩ := sa (x + t) ht
    have notin : x ∉ xs := by
      intro hx
      have := (ok x hx).2.2.2
      rw [ux] at this; cases this
    refine ⟨x :: xs, List.nodup_cons.mpr ⟨notin, nd⟩, by simp [List.sum_cons]; omega, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨x0, xn, fx, ?_⟩
      rw [testBit_clear, ux]; simp
    · obtain ⟨v0, vn, fv, uv⟩ := ok v hv
      refine ⟨v0, vn, fv, ?_⟩
      have ne : x ≠ v := by
        intro e; subst e; exact notin hv
      rw [testBit_clear, uv]; simp [ne]

/-- Under a colouring that represents nothing, a state whose three sets are witnessed is never reported dead. -/
theorem dead_false (n : Nat) (f : Nat → Fin 3) (hf : ¬ Represented n f) :
    ∀ (fuel a b c u : Nat) (i j k : Fin 3), (∀ z : Fin 3, z = i ∨ z = j ∨ z = k) →
      Supply n f i u a → Supply n f j u b → Supply n f k u c → dead n fuel a b c u = false := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro a b c u i j k cover sa sb sc
    simp only [dead, withNat_eq]
    generalize Nat.log2 (u &&& (a &&& (b &&& c))) = y
    by_cases g1 : (decide (0 < y) && decide (y < n) && u.testBit y && a.testBit y && b.testBit y && c.testBit y) = true
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g1
      obtain ⟨⟨⟨⟨⟨y0, yn⟩, uy⟩, ay⟩, by'⟩, cy⟩ := g1
      rcases cover (f y) with e | e | e
      · exact hf (clash sa ay uy y0 yn e)
      · exact hf (clash sb by' uy y0 yn e)
      · exact hf (clash sc cy uy y0 yn e)
    · rw [Bool.not_eq_true] at g1
      rw [g1, Bool.cond_false]
      generalize (bif (bif (u &&& ((a &&& b) ||| ((a &&& c) ||| (b &&& c)))) != 0 then
        u &&& ((a &&& b) ||| ((a &&& c) ||| (b &&& c))) else u &&& (a ||| (b ||| c))) != 0 then
        Nat.log2 (bif (u &&& ((a &&& b) ||| ((a &&& c) ||| (b &&& c)))) != 0 then
          u &&& ((a &&& b) ||| ((a &&& c) ||| (b &&& c))) else u &&& (a ||| (b ||| c))) else Nat.log2 u) = x
      by_cases g2 : (decide (0 < x) && decide (x < n) && u.testBit x) = true
      · rw [g2, Bool.cond_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g2
        obtain ⟨⟨x0, xn⟩, ux⟩ := g2
        have noA : ∀ {l : Fin 3} {m : Nat}, Supply n f l u m → f x = l → m.testBit x = false := by
          intro l m sm e
          cases h : m.testBit x with
          | false => rfl
          | true => exact absurd (clash sm h ux x0 xn e) hf
        rcases cover (f x) with e | e | e
        · have h1 := noA sa e
          have h2 := ih (a ||| (a >>> x)) b c (u ^^^ (1 <<< x)) i j k cover (extend sa ux x0 xn e) (shrink sb ux) (shrink sc ux)
          simp [h1, h2]
        · by_cases hba : (b == a) = true
          · have eq : b = a := by simpa using hba
            subst eq
            have h1 := noA sb e
            have h2 := ih (b ||| (b >>> x)) b c (u ^^^ (1 <<< x)) j i k
              (by intro z; rcases cover z with h | h | h <;> simp [h]) (extend sb ux x0 xn e) (shrink sa ux) (shrink sc ux)
            simp [h1, h2]
          · rw [Bool.not_eq_true] at hba
            have h1 := noA sb e
            have h2 := ih a (b ||| (b >>> x)) c (u ^^^ (1 <<< x)) i j k cover (shrink sa ux) (extend sb ux x0 xn e) (shrink sc ux)
            simp [h1, h2, hba]
        · by_cases hca : (c == a) = true
          · have eq : c = a := by simpa using hca
            subst eq
            have h1 := noA sc e
            have h2 := ih (c ||| (c >>> x)) b c (u ^^^ (1 <<< x)) k j i
              (by intro z; rcases cover z with h | h | h <;> simp [h]) (extend sc ux x0 xn e) (shrink sb ux) (shrink sa ux)
            simp [h1, h2]
          · rw [Bool.not_eq_true] at hca
            by_cases hcb : (c == b) = true
            · have eq : c = b := by simpa using hcb
              subst eq
              have hba : (c == a) = false := hca
              have h1 := noA sc e
              have h2 := ih a (c ||| (c >>> x)) c (u ^^^ (1 <<< x)) i k j
                (by intro z; rcases cover z with h | h | h <;> simp [h]) (shrink sa ux) (extend sc ux x0 xn e) (shrink sb ux)
              simp [h1, h2, hba]
            · rw [Bool.not_eq_true] at hcb
              have h1 := noA sc e
              have h2 := ih a b (c ||| (c >>> x)) (u ^^^ (1 <<< x)) i j k cover (shrink sa ux) (shrink sb ux) (extend sc ux x0 xn e)
              simp [h1, h2, hca, hcb]
      · rw [Bool.not_eq_true] at g2
        rw [g2, Bool.cond_false]

theorem supply_start (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (u : Nat) : Supply n f k u (1 <<< n) := by
  intro t ht
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at ht
  have e : n = t := of_decide_eq_true ht
  exact ⟨[], List.nodup_nil, by simp [e], by intro v hv; cases hv⟩

/-- **If the search reports that nothing is left, three colours cannot avoid `n`.** -/
theorem refuted_sound (n m : Nat) (h : refuted n m = true) : ¬ Avoidable n 3 := by
  rintro ⟨f, hf⟩
  have no := dead_false n f hf (m + 1) (1 <<< n) (1 <<< n) (1 <<< n) ((1 <<< (m + 1)) - 2) 0 1 2
    (by decide) (supply_start n f 0 _) (supply_start n f 1 _) (supply_start n f 2 _)
  simp only [refuted, withNat_eq] at h
  rw [no] at h
  cases h

end TargetSums.KernelSearch
