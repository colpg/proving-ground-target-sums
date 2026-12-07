import TargetSums.Statements.prime_range_4739_6732_by_colour_geometry
import TargetSums.Statements

namespace TargetSums.SparseColours

abbrev TwoPairs (d : Nat) (xs : List Nat) : Prop :=
  ∃ a b : Nat, [a, a + d, b, b + d].Nodup ∧ [a, a + d, b, b + d] ⊆ xs

abbrev Separated (ys : List Nat) : Prop :=
  (∀ v ∈ ys, v + 1 ∉ ys) ∧ (∀ v ∈ ys, v + 2 ∉ ys)

abbrev Sites (xs : List Nat) (c : Nat → Fin 3) (k : Fin 3) : Prop :=
  ∀ v ∈ xs, 12 ≤ v ∧ v < 372 ∧ c v = k

abbrev Early (xs : List Nat) := xs.filter (fun v => decide (v < 105 ∧ v % 3 ≠ 0))
abbrev Units (xs : List Nat) := xs.filter (fun v => decide (v % 3 ≠ 0))

abbrev CoreStatement : Prop :=
  ∀ xs : List Nat, xs.Nodup → ¬TwoPairs 1 xs → ¬TwoPairs 2 xs →
    ∃ ys : List Nat, ys.Sublist xs ∧ xs.length ≤ ys.length + 2 ∧ Separated ys

abbrev EarlyStatement : Prop :=
  ∀ (n : Nat), 3808 ≤ n → n ≤ 6442 → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs ys : List Nat),
    xs.Nodup → 120 ≤ xs.length → Sites xs c k → ¬TwoPairs 1 xs → ¬TwoPairs 2 xs →
    ys.Sublist xs → 118 ≤ ys.length → Separated ys → 2 ≤ (Early ys).length → Represented n c

abbrev LateStatement : Prop :=
  ∀ (n : Nat), 4100 ≤ n → n ≤ 5903 → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs ys : List Nat),
    xs.Nodup → Sites xs c k → ys.Sublist xs → 118 ≤ ys.length → Separated ys →
    (Early ys).length ≤ 1 → 3 ≤ (Units xs).length → Represented n c

abbrev FullStatement : Prop :=
  ∀ (n : Nat), 4100 ≤ n → n ≤ 5903 → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs : List Nat),
    xs.Nodup → 120 ≤ xs.length → Sites xs c k → ¬TwoPairs 1 xs → ¬TwoPairs 2 xs →
    3 ≤ (Units xs).length → Represented n c

end TargetSums.SparseColours

namespace TargetSums.LowerGeometry
open TargetSums.SparseColours

abbrev Adjacent (lo hi : Nat) : Prop :=
  ∀ (n : Nat), lo ≤ n → n ≤ hi → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs : List Nat),
    xs.Nodup → 120 ≤ xs.length → Sites xs c k → TwoPairs 1 xs → Represented n c

abbrev StepTwo (lo hi : Nat) : Prop :=
  ∀ (n : Nat), lo ≤ n → n ≤ hi → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs : List Nat),
    xs.Nodup → 120 ≤ xs.length → Sites xs c k → ¬TwoPairs 1 xs → TwoPairs 2 xs → Represented n c

abbrev Nonmultiples (lo hi : Nat) : Prop :=
  ∀ (n : Nat), lo ≤ n → n ≤ hi → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs : List Nat),
    xs.Nodup → 119 ≤ xs.length → Sites xs c k → (∀ v ∈ xs, v % 3 ≠ 0) → Represented n c

abbrev Large (lo hi : Nat) : Prop :=
  ∀ (n : Nat), lo ≤ n → n ≤ hi → ∀ (c : Nat → Fin 3) (k : Fin 3) (xs : List Nat),
    xs.Nodup → 120 ≤ xs.length → Sites xs c k → Represented n c ∨ (Units xs).length ≤ 2

theorem large_or_sparse (adjacent : Adjacent 4739 5903) (two : StepTwo 4739 5903)
    (sparse : FullStatement) : Large 4739 5903 := by
  intro n lo hi c k xs distinct many sites
  by_cases a : TwoPairs 1 xs
  · exact Or.inl (adjacent n lo hi c k xs distinct many sites a)
  by_cases b : TwoPairs 2 xs
  · exact Or.inl (two n lo hi c k xs distinct many sites a b)
  by_cases few : (Units xs).length ≤ 2
  · exact Or.inr few
  · exact Or.inl (sparse n (by omega) hi c k xs distinct many sites a b (by omega))

end TargetSums.LowerGeometry

set_option maxRecDepth 8192
private def nonmultiples (xs : List Nat) := xs.filter (fun v => decide (v % 3 ≠ 0))
private def Sites (xs : List Nat) (c : Nat → Fin 3) (k : Fin 3) : Prop :=
  ∀ v ∈ xs, 12 ≤ v ∧ v < 372 ∧ c v = k
private def tint (c:Nat→Fin 3) (k:Fin 3) (xs:List Nat):=xs.filter (fun v=>c v==k)
private theorem counts (c:Nat→Fin 3) (xs:List Nat):
    (tint c 0 xs).length+(tint c 1 xs).length+(tint c 2 xs).length=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have exhaustive:∀k:Fin 3,k=0∨k=1∨k=2:=by decide
    rcases exhaustive (c x) with e|e|e <;> simp [tint,List.filter,e] at * <;> omega

private theorem colour_pigeonhole (L U : Nat) (main : TargetSums.LowerGeometry.Large L U)
    (units : TargetSums.LowerGeometry.Nonmultiples L U) (n : Nat) (lo : L ≤ n) (hi : n ≤ U)
    (c : Nat → Fin 3) : TargetSums.Represented n c := by
  let xs:=List.range' 12 360
  have frame : xs.Nodup := List.nodup_range' 1
  have geo (v) (hv:v∈xs):12≤v ∧ v<372:=by
    obtain ⟨i,lf,e⟩:=List.mem_range'.mp hv;omega
  let all:=fun k:Fin 3=>tint c k xs
  have span: (all 0).length+(all 1).length+(all 2).length=360:=by simpa [all,xs] using counts c xs
  have large:∃k:Fin 3,120≤(all k).length:=by
    by_cases h:120≤(all 0).length
    · exact ⟨0,h⟩
    by_cases g:120≤(all 1).length
    · exact ⟨1,g⟩
    exact ⟨2,by omega⟩
  obtain ⟨k,bulk⟩:=large
  have sites:Sites (all k) c k:=by
    intro v hv
    have m:=List.mem_filter.mp hv
    exact ⟨(geo v m.1).1,(geo v m.1).2,by simpa using m.2⟩
  rcases main n lo hi c k (all k) (List.filter_sublist.nodup frame) bulk sites with hit|rare
  · exact hit
  let us:=nonmultiples xs
  let unitc:=fun k:Fin 3=>tint c k us
  have card : us.length = 240 := rfl
  have allU:(unitc 0).length+(unitc 1).length+(unitc 2).length=240:=(counts c us).trans card
  have same (j:Fin 3):unitc j=nonmultiples (all j):=by
    dsimp [unitc,us,all,nonmultiples,tint]
    simp only [List.filter_filter];congr 1;funext x;apply Bool.and_comm
  change (nonmultiples (all k)).length ≤ 2 at rare
  rw [←same] at rare
  have next:∃j:Fin 3,119≤(unitc j).length:=by
    by_cases a:119≤(unitc 0).length
    · exact ⟨0,a⟩
    by_cases b:119≤(unitc 1).length
    · exact ⟨1,b⟩
    by_cases d:119≤(unitc 2).length
    · exact ⟨2,d⟩
    have options:∀q:Fin 3,q=0∨q=1∨q=2:=by decide
    rcases options k with e|e|e <;> subst k <;> omega
  obtain ⟨j,enough⟩:=next
  have mem (v) (hv:v∈unitc j):v∈xs ∧ v%3≠0 ∧ c v=j:=by
    have m:=List.mem_filter.mp hv
    have f:v∈xs ∧ v%3≠0:=by simpa [us,nonmultiples] using m.1
    exact ⟨f.1,f.2,by simpa using m.2⟩
  exact units n lo hi c j (unitc j) (List.filter_sublist.nodup (List.filter_sublist.nodup frame)) enough
    (fun v hv=>⟨(geo v (mem v hv).1).1,(geo v (mem v hv).1).2,(mem v hv).2.2⟩)
    (fun v hv=>(mem v hv).2.1)

namespace TargetSums.PrimeInterval

private def divisor (n : Nat) : Nat :=
  ([2, 5, 2, 3, 2, 19, 2, 23, 2, 3, 2, 5, 2, 61, 2, 3, 2, 31] : List Nat)[n - 5904]?.getD 0

theorem no_prime_5904_through_5921 (n : Nat) (lower : 5904 ≤ n) (upper : n ≤ 5921) :
    ¬ TargetSums.PrimeCase n := by
  have certificates : ∀ i : Fin 18, let v := 5904 + i.val
      let d := divisor v
      2 ≤ d ∧ 2 ≤ v / d ∧ v = d * (v / d) := by decide +kernel
  let i : Fin 18 := ⟨n - 5904, by omega⟩
  have position : 5904 + i.val = n := by dsimp [i]; omega
  have facts := certificates i
  dsimp only at facts
  rw [position] at facts
  exact fun prime => prime ⟨divisor n, n / divisor n, facts⟩

theorem shorten_lower_range :
    (∀ p : Nat, 4739 ≤ p → p ≤ 5921 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3) ↔
    (∀ p : Nat, 4739 ≤ p → p ≤ 5903 → TargetSums.PrimeCase p → ¬ TargetSums.Avoidable p 3) := by
  constructor
  · intro wide p lo hi prime
    exact wide p lo (by omega) prime
  · intro short p lo hi prime
    by_cases endpoint : p ≤ 5903
    · exact short p lo endpoint prime
    · exact (no_prime_5904_through_5921 p (by omega) hi prime).elim

end TargetSums.PrimeInterval

theorem TargetSums.prime_range_4739_6732_by_colour_geometry
    (adjacent : TargetSums.prime_range_4739_5903_adjacent.Statement)
    (two : TargetSums.prime_range_4739_5903_step_two.Statement)
    (sparse : TargetSums.prime_range_4100_5903_sparse.Statement)
    (units : TargetSums.prime_range_4739_5903_nonmultiples.Statement)
    (mid_large : TargetSums.prime_range_5922_6441_large_class.Statement)
    (mid_units : TargetSums.prime_range_5922_6441_nonmultiples.Statement)
    (upper : TargetSums.prime_range_6442_6732.Statement)
    : TargetSums.prime_range_4739_6732.Statement := by
  intro n lo hi prime
  by_cases low : n ≤ 5903
  · rintro ⟨c, avoid⟩
    exact avoid (colour_pigeonhole 4739 5903
      (TargetSums.LowerGeometry.large_or_sparse adjacent two sparse) units n lo low c)
  by_cases gap : n ≤ 5921
  · exact (TargetSums.PrimeInterval.no_prime_5904_through_5921 n (by omega) gap prime).elim
  by_cases mid : n ≤ 6441
  · rintro ⟨c, avoid⟩
    exact avoid (colour_pigeonhole 5922 6441 mid_large mid_units n (by omega) mid c)
  · exact upper n (by omega) hi prime
