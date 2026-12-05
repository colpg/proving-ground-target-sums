import TargetSums.Statements
set_option linter.unusedSectionVars false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace TargetSums.D6733
def add (a v : Nat) := a ||| (a <<< v)
def finish : List Nat → Nat → Nat
  | [], a => a
  | x::xs, a => finish xs (add a x)
theorem recover (xs : List Nat) (a s : Nat) (hs : (finish xs a).testBit s = true) :
    ∃ t, a.testBit t = true ∧ ∃ ys : List Nat, ys.Sublist xs ∧ t+ys.sum=s := by
  induction xs generalizing a with
  | nil => exact ⟨s,hs,[],.slnil,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,bit,ys,sub,total⟩ := ih (add a x) hs
    rw [add,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with keep|take
    · exact ⟨t,keep,ys,sub.cons x,total⟩
    · rw [Nat.testBit_shiftLeft] at take
      by_cases h : x ≤ t
      · simp only [decide_eq_true h,Bool.true_and] at take
        exact ⟨t-x,take,x::ys,sub.cons_cons x,by simp only [List.sum_cons];omega⟩
      · simp [h] at take
def units := (List.range 40).map (fun j => 8+3*j)
def segment := (2^2192-1) <<< 72
def verify : List Nat → Nat → Nat → Bool
  | [], a, _ => a &&& segment == segment
  | x::xs, a, h =>
    verify xs (add a x) h && (if h=0 then true else verify xs a (h-1))
theorem sound (keep : Nat → Bool) (xs : List Nat) (a h : Nat)
    (checked : verify xs a h = true)
    (missing : (xs.filter (fun x => !keep x)).length ≤ h) :
    (finish (xs.filter keep) a) &&& segment = segment := by
  induction xs generalizing a h with
  | nil => exact of_decide_eq_true (by simpa [verify,finish] using checked)
  | cons x xs ih =>
    obtain ⟨present,absent⟩ := Bool.and_eq_true_iff.mp checked
    cases k : keep x
    · have m : (xs.filter (fun v => !keep v)).length+1 ≤ h := by simpa [k] using missing
      have pos : h ≠ 0 := by omega
      have next := ih a (h-1) (by simpa [pos] using absent) (by omega)
      simpa [k] using next
    · have m : (xs.filter (fun v => !keep v)).length ≤ h := by simpa [k] using missing
      simpa [k,finish] using ih (add a x) h present m
theorem rail (cert : verify units 1 3 = true) (keep : Nat → Bool)
    (few : (units.filter (fun x => !keep x)).length ≤ 3)
    (s : Nat) (lo : 72 ≤ s) (hi : s ≤ 2263) :
    ∃ xs : List Nat, xs.Sublist (units.filter keep) ∧ xs.sum=s := by
  have eq := congrArg (fun a : Nat => a.testBit s) (sound keep units 1 3 cert few)
  have yes : segment.testBit s = true := by
    simp only [segment,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  simp only [Nat.testBit_and,yes,Bool.and_true] at eq
  obtain ⟨t,bit,xs,sub,val⟩ := recover _ _ _ eq
  have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp bit
  exact ⟨xs,sub,by omega⟩
end TargetSums.D6733
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
namespace TargetSums.D6733
theorem three_missing : verify units 1 3 = true := by decide +kernel
theorem rail_interval (keep : Nat → Bool) (few : (units.filter (fun x => !keep x)).length ≤ 3)
    (s : Nat) (lo : 72 ≤ s) (hi : s ≤ 2263) :
    ∃ xs : List Nat, xs.Sublist (units.filter keep) ∧ xs.sum=s := rail three_missing keep few s lo hi
end TargetSums.D6733
set_option maxRecDepth 20000
namespace TargetSums.S6733.DensePairs
def Made (ok : Nat → Prop) (free : List Nat) (s : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, ok x ∧ x ∉ free) ∧ xs.sum = s
def Prog (ok : Nat → Prop) (free : List Nat) (base d len : Nat) : Prop :=
  ∀ i ≤ len, Made ok free (base + d*i)
def UnitResidue (d r : Nat) : Prop :=
  0<d ∧ d≤4 ∧ ∀ a : Fin 4, a.val<d → ∃ j : Fin 4, j.val<d ∧ (j.val*r)%d=a.val
end TargetSums.S6733.DensePairs
namespace TargetSums.S6733.DensePairs
abbrev K : Nat := 57
abbrev W : Nat := 408
abbrev V : Nat := 18*K
abbrev M : Nat := W+V
abbrev Seeds : Nat := 5
abbrev Steps : Nat := 55
abbrev U0 : Nat := 2
end TargetSums.S6733.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.DensePairs
structure Frame (ok : Nat → Prop) (u : Nat) (xs : List Nat) : Prop where
  nodup : xs.Nodup
  good : ∀ x∈xs, ok x
  bound : ∀ x∈xs, W*u≤x ∧ x<M*u
def plan (d : Nat) : Nat → Nat → Nat → Bool
  | 0, a, _ => decide (M ≤ a)
  | k+1, a, spent =>
    let q := (V+d*a-1)/(d*a)
    let b := ((4*K-2*Seeds)*U0-spent-1)/(d*q*U0)
    decide (0<a ∧ 0<b ∧ V≤q*(d*a) ∧ (q*(d*b))*U0+(spent+1)≤(4*K-2*Seeds)*U0)
      && plan d k (a+b) (spent+2)
end TargetSums.S6733.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.DensePairs
def lower : Nat → Nat
  | 0 | 1 | 2 => 1
  | 3 | 4 => 2
  | _ => 3
def upper : Nat → Nat
  | 0 => 2
  | 1 | 3 => 3
  | _ => 5
def vertex (u b o : Nat) := W*u+6*b+o
def kind (b : Nat) : Nat → Nat
  | 0 | 3 => 0
  | 1 | 5 => 1
  | 4 => 2
  | _ => 3+b%2
def gap : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 4
def residue : Nat → Nat
  | 0 => 0
  | 2 => 2
  | 4 => 3
  | _ => 1
def entries (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :=
  bs.flatMap fun b => [vertex u b (lower (sel b)),vertex u b (upper (sel b))]
end TargetSums.S6733.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.DensePairs
def four (u b : Nat) := [vertex u b 1,vertex u b 2,vertex u b 3,vertex u b 5]
def stock (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (ids : List Nat) :=
  (ids.flatMap (four u)).filter fun x=>c x==k
def tagOK (j par : Nat) (a b c e : Bool) : Bool :=
  match j with
  | 0 => (a && b)||(b && c)
  | 1 => (a && c)||(c && e)
  | 2 => b && e
  | 3 => decide (par=0) && a && e
  | _ => decide (par=1) && a && e
def hit (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (j b : Nat) : Bool :=
  tagOK j (b%2) (c (vertex u b 1)==k) (c (vertex u b 2)==k)
    (c (vertex u b 3)==k) (c (vertex u b 5)==k)
end TargetSums.S6733.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.DensePairs
end TargetSums.S6733.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.DensePairs
def bottom (u : Nat) := (Seeds*u+(Steps+3))*(M*u)
end TargetSums.S6733.DensePairs
set_option maxRecDepth 20000
namespace TargetSums.S6733.PackedPairs
def Made (ok : Nat → Prop) (free : List Nat) (s : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, ok x ∧ x ∉ free) ∧ xs.sum = s
def Prog (ok : Nat → Prop) (free : List Nat) (base d len : Nat) : Prop :=
  ∀ i ≤ len, Made ok free (base + d*i)
theorem zeroMade (ok : Nat → Prop) (free : List Nat) : Made ok free 0 :=
  ⟨[],by simp,by simp,rfl⟩
theorem made_perm {ok : Nat → Prop} {f g : List Nat} {s : Nat}
    (p : f.Perm g) (h : Made ok f s) : Made ok g s := by
  obtain ⟨l,nd,good,total⟩ := h
  exact ⟨l,nd,fun x hx => ⟨(good x hx).1,fun h => (good x hx).2 (p.symm.subset h)⟩,total⟩
theorem add_selected {ok : Nat → Prop} {p r ys : List Nat} {s : Nat}
    (m : Made ok (p++r) s) (nd : (p++r).Nodup) (sel : ys.Sublist p)
    (good : ∀ x ∈ p, ok x) : Made ok r (s+ys.sum) := by
  obtain ⟨xs,nx,okx,total⟩ := m
  have parts := List.nodup_append.mp nd
  refine ⟨xs++ys,List.nodup_append.mpr ⟨nx,sel.nodup parts.1,?_⟩,?_,by simp [total]⟩
  · intro x hx y hy eq
    subst y
    exact (okx x hx).2 (List.mem_append_left _ (sel.subset hy))
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ⟨(okx x hx).1,fun hr => (okx x hx).2 (List.mem_append_right _ hr)⟩
    · exact ⟨good x (sel.subset hx),fun ht=>parts.2.2 x (sel.subset hx) x ht rfl⟩
theorem grow_pair {ok : Nat → Prop} {pool tail : List Nat} {x y base d len gap : Nat}
    (perm : pool.Perm (x::y::tail)) (nd : pool.Nodup) (hx : ok x) (hy : ok y)
    (diff : y=x+d*gap) (overlap : gap ≤ len+1) (p : Prog ok pool base d len) :
    Prog ok tail (base+x) d (len+gap) := by
  intro i hi
  have nd' : ([x,y]++tail).Nodup := perm.nodup_iff.mp nd
  have good : ∀ z∈[x,y],ok z := by simpa using And.intro hx hy
  by_cases small : i≤len
  · have sub : [x].Sublist [x,y] := List.Sublist.cons_cons _ (List.nil_sublist _)
    have h := add_selected (made_perm perm (p i small)) nd' sub good
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  · have h := add_selected (made_perm perm (p (i-gap) (by omega))) nd'
        (show [y].Sublist [x,y] from List.Sublist.cons x (List.Sublist.refl _)) good
    have e : d*(i-gap)+d*gap=d*i := by rw [←Nat.mul_add]; congr 1; omega
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
    rw [diff] at h
    exact (show base+d*(i-gap)+(x+d*gap)=base+x+d*i by omega) ▸ h
theorem sum_congr_residue {d r : Nat} {xs : List Nat}
    (same : ∀ x∈xs, x%d=r%d) : xs.sum%d=(xs.length*r)%d := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_mod, same x (by simp), ih (fun y hy=>same y (by simp [hy])),
        Nat.add_comm (r%d), ←Nat.add_mod]
theorem sum_le {xs : List Nat} {v : Nat} (h : ∀ x∈xs,x≤v) : xs.sum≤xs.length*v := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have h1:=h x (by simp)
    have h2:=ih fun y hy=>h y (by simp [hy])
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
theorem sum_ge {xs : List Nat} {v : Nat} (h : ∀ x∈xs,v≤x) : xs.length*v≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have h1:=h x (by simp)
    have h2:=ih fun y hy=>h y (by simp [hy])
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
def UnitResidue (d r : Nat) : Prop :=
  0<d ∧ d≤4 ∧ ∀ a : Fin 4, a.val<d → ∃ j : Fin 4, j.val<d ∧ (j.val*r)%d=a.val
theorem choose_residue {d r : Nat} (unit : UnitResidue d r) (z : Nat) :
    ∃ j, j<d ∧ (j*r)%d=z%d := by
  have lt := Nat.mod_lt z unit.1
  have bound := unit.2.1
  obtain ⟨j,small,eq⟩ := unit.2.2 ⟨z%d,by omega⟩ lt
  exact ⟨j.val, small, eq⟩
theorem absorb {ok : Nat → Prop} {xs : List Nat} {lo hi cap : Nat} (width : lo+cap≤hi)
    (nd : xs.Nodup) (good : ∀ x∈xs,ok x ∧ x≤cap)
    (interval : ∀ n,lo≤n → n≤hi → Made ok xs n) :
    ∀ n,lo≤n → n≤hi+xs.sum → Made ok [] n := by
  induction xs generalizing hi with
  | nil => simpa using interval
  | cons x tail ih =>
    have prop:=good x (by simp)
    have ok' : ∀ z∈[x],ok z := by simpa using prop.1
    have extend : ∀ n,lo≤n → n≤hi+x → Made ok tail n := by
      intro n lb ub
      by_cases b : n≤hi
      · have h:=add_selected (p:=[x]) (r:=tail) (interval n lb b) nd (List.nil_sublist [x]) ok'
        simpa using h
      · have h:=add_selected (p:=[x]) (r:=tail) (interval (n-x) (by omega) (by omega)) nd (List.Sublist.refl [x]) ok'
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
        exact (show n-x+x=n by omega) ▸ h
    have both:=ih (hi:=hi+x) (by omega) (List.nodup_cons.mp nd).2 (fun z hz=>good z (by simp [hz])) extend
    intro n nl nh
    apply both n nl
    simp only [List.sum_cons] at nh
    omega
private theorem sum_perm {l m : List Nat} (h : l.Perm m) : l.sum=m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h k => exact h.trans k
theorem made_represents {n : Nat} {c : Nat → Fin 3} {k : Fin 3}
    (h : Made (fun x=>0<x ∧ x<n ∧ c x=k) [] n) : Represented n c := by
  obtain ⟨l,nd,good,tot⟩:=h
  let leq := fun a b : Nat=>decide (a≤b)
  have perm:=List.mergeSort_perm l leq
  have order : (l.mergeSort leq).Pairwise (· ≤ ·) := by
    simpa [leq] using List.pairwise_mergeSort (le:=leq)
      (by intro a b c hab hbc;simpa [leq] using Nat.le_trans (by simpa [leq] using hab) (by simpa [leq] using hbc))
      (by intro a b; simp [leq]; omega) l
  have unique : (l.mergeSort leq).Nodup:=perm.nodup_iff.mpr nd
  exact ⟨k,_,(order.and unique).imp (fun h=>Nat.lt_of_le_of_ne h.1 h.2),
    fun x hx=>(good x (perm.subset hx)).1,(sum_perm perm).trans tot⟩
def Allowed (w x : Nat) : Prop :=
  let r:=(x-w)%6
  r=1 ∨ r=2 ∨ r=3 ∨ r=5
def Trace (origin tail : List Nat) (n base top : Nat) : Prop :=
  ∃ xs:List Nat, xs.length=n ∧ base+xs.sum=top ∧ (xs++tail).Nodup ∧ xs++tail⊆origin
theorem trace_start {xs:List Nat} (nd:xs.Nodup) (base:Nat) : Trace xs xs 0 base base :=
  ⟨[],by simp,by simp,by simpa using nd,by simp⟩
theorem trace_step {xs tail rest:List Nat} {x y n base top:Nat}
    (pm:xs.Perm (x::y::tail)) (nd:xs.Nodup) (h:Trace tail rest n (base+x) top) :
    Trace xs rest (n+1) base top := by
  obtain ⟨l,len,total,clean,inside⟩:=h
  have ord:=pm.nodup_iff.mp nd
  refine ⟨x::l,by simp [len],by simp;omega,?_,?_⟩
  · change (x::(l++rest)).Nodup
    exact List.nodup_cons.mpr ⟨fun hy=>(List.nodup_cons.mp ord).1
      (List.mem_cons_of_mem _ (inside hy)),clean⟩
  · intro z hz
    apply pm.symm.subset
    change z∈x::(l++rest) at hz
    rcases List.mem_cons.mp hz with e|later
    · simp [e]
    · simp [inside later]
end TargetSums.S6733.PackedPairs
namespace TargetSums.S6733.PackedPairs
class Setting where
  k : Nat
  seed : Nat
  offset : Nat
  steps : Nat
  kpos : 0<k
  wpos : 0<offset
abbrev K [c:Setting] := c.k
abbrev W [c:Setting] := 12*c.offset
abbrev V [Setting] := 18*K
abbrev M [Setting] := W+V
abbrev Seeds [c:Setting] := c.seed
abbrev Steps [c:Setting] := c.steps
abbrev U0 : Nat := 1
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.PackedPairs
variable [cfg : Setting]
structure Frame (ok : Nat → Prop) (u : Nat) (xs : List Nat) : Prop where
  nodup : xs.Nodup
  good : ∀ x∈xs, ok x
  bound : ∀ x∈xs, W*u≤x ∧ x<M*u
theorem Frame.restrict {ok : Nat → Prop} {u : Nat} {xs ys : List Nat}
    (f : Frame ok u xs) (sub : ys⊆xs) (nd : ys.Nodup) : Frame ok u ys :=
  ⟨nd,fun x hx=>f.good x (sub hx),fun x hx=>f.bound x (sub hx)⟩
def plan (d : Nat) : Nat → Nat → Nat → Bool
  | 0, a, _ => decide (M ≤ a)
  | k+1, a, spent =>
    let q := (V+d*a-1)/(d*a)
    let b := ((4*K-2*Seeds)*U0-spent-1)/(d*q*U0)
    decide (0<a ∧ 0<b ∧ V≤q*(d*a) ∧ (q*(d*b))*U0+(spent+1)≤(4*K-2*Seeds)*U0)
      && plan d k (a+b) (spent+2)
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.PackedPairs
variable [cfg : Setting]
def lower : Nat → Nat
  | 0 | 1 | 2 => 1
  | 3 | 4 => 2
  | _ => 3
def upper : Nat → Nat
  | 0 => 2
  | 1 | 3 => 3
  | _ => 5
def vertex (u b o : Nat) := W*u+6*b+o
def kind (b : Nat) : Nat → Nat
  | 0 | 3 => 0
  | 1 | 5 => 1
  | 4 => 2
  | _ => 3+b%2
def gap : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 4
def residue : Nat → Nat
  | 0 => 0
  | 2 => 2
  | 4 => 3
  | _ => 1
def entries (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :=
  bs.flatMap fun b => [vertex u b (lower (sel b)),vertex u b (upper (sel b))]
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.PackedPairs
variable [cfg : Setting]
def four (u b : Nat) := [vertex u b 1,vertex u b 2,vertex u b 3,vertex u b 5]
def stock (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (ids : List Nat) :=
  (ids.flatMap (four u)).filter fun x=>c x==k
def tagOK (j par : Nat) (a b c e : Bool) : Bool :=
  match j with
  | 0 => (a && b)||(b && c)
  | 1 => (a && c)||(c && e)
  | 2 => b && e
  | 3 => decide (par=0) && a && e
  | _ => decide (par=1) && a && e
def hit (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (j b : Nat) : Bool :=
  tagOK j (b%2) (c (vertex u b 1)==k) (c (vertex u b 2)==k)
    (c (vertex u b 3)==k) (c (vertex u b 5)==k)
theorem extract {want haveItems : List Nat} (un : want.Nodup) (sub : want⊆haveItems) :
    ∃ rest, haveItems.Perm (want++rest) := by
  induction want generalizing haveItems with
  | nil => exact ⟨haveItems,.refl _⟩
  | cons x xs ih =>
    have hx:=sub (by simp : x∈x::xs)
    have next : xs⊆haveItems.erase x := by
      intro y hy
      have ne:y≠x:=by rintro rfl;exact (List.nodup_cons.mp un).1 hy
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    obtain ⟨rest,perm⟩ := ih (List.nodup_cons.mp un).2 next
    exact ⟨rest,(List.perm_cons_erase hx).trans (perm.cons x)⟩
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.PackedPairs
variable [cfg : Setting]
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 15000
namespace TargetSums.S6733.PackedPairs
def triangle : Nat→Nat
  | 0 => 0
  | n+1 => triangle n+n
theorem triangle_mono {a b : Nat} (h:a≤b) : triangle a≤triangle b := by
  induction b with
  | zero =>
    have z:a=0:=by omega
    simp [z]
  | succ b ih =>
    by_cases s:a≤b
    · have sm:=ih s; simp only [triangle];omega
    · have e:a=b+1:=by omega
      simp [e]
private theorem sorted_weight (xs : List Nat) (ord : xs.Pairwise (· < ·)) (w : Nat)
    (low : ∀ x∈xs, w≤x) : xs.length*w+triangle xs.length≤xs.sum := by
  induction xs generalizing w with
  | nil => simp [triangle]
  | cons x xs ih =>
    have lx:=low x (by simp)
    have tail := ih (List.pairwise_cons.mp ord).2 (w+1)
      (fun z hz=>by have h: x<z:=(List.pairwise_cons.mp ord).1 z hz;omega)
    simp only [List.length_cons,List.sum_cons,triangle,Nat.add_mul,Nat.one_mul] at *
    rw [Nat.mul_add,Nat.mul_one] at tail
    omega
private theorem weight_perm {a b : List Nat} (p:a.Perm b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simpa using ih
  | swap => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j
theorem distinct_weight {xs : List Nat} {w : Nat} (nd : xs.Nodup)
    (low : ∀ x∈xs, w≤x) : xs.length*w+triangle xs.length≤xs.sum := by
  let leq := fun a b : Nat=>decide (a≤b)
  let ys := xs.mergeSort leq
  have perm : ys.Perm xs := List.mergeSort_perm xs leq
  have ordered : ys.Pairwise (· ≤ ·) := by
    simpa [ys,leq] using List.pairwise_mergeSort (le:=leq)
      (by intro a b c hab hbc;simpa [leq] using Nat.le_trans (by simpa [leq] using hab) (by simpa [leq] using hbc))
      (by intro a b; simp [leq];omega) xs
  have un : ys.Nodup := perm.nodup_iff.mpr nd
  have ans:=sorted_weight ys ((ordered.and un).imp fun h => Nat.lt_of_le_of_ne h.1 h.2) w
    (fun x hx=>low x (perm.subset hx))
  rwa [perm.length_eq,weight_perm perm] at ans
end TargetSums.S6733.PackedPairs
set_option maxHeartbeats 2500000
namespace TargetSums.S6733.PackedPairs
def rank (w x : Nat) :=
  let a:=x-w
  4*(a/6)+(if a%6≤3 then a%6-1 else 3)
def packed (w start : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => w+1+start+2*(start/4)+(start%4)/3+packed w (start+1) n
private theorem mirror_sum {m:Nat} (xs:List Nat) (le:∀ x∈xs,x≤m) :
    xs.sum+(xs.map (m-·)).sum=xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have l:=le x (by simp)
    have t:=ih (fun y hy=>le y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
theorem upper_mass {xs:List Nat} {m:Nat} (pos:0<m) (nd:xs.Nodup)
    (le:∀ x∈xs,x<m) : xs.sum+xs.length+triangle xs.length≤xs.length*m := by
  let z:=m-1
  have mEq:m=z+1:=by dsimp [z];omega
  have lbs:∀x∈xs,x≤z:=fun x hx=>by have h:=le x hx;omega
  have un:(xs.map (z-·)).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne same
    have a:=lbs x hx
    have b:=lbs y hy
    exact ne (by omega)))
  have lower:=distinct_weight (w:=0) un (by simp)
  have sum:=mirror_sum xs lbs
  simp only [List.length_map,Nat.mul_zero,Nat.zero_add] at lower
  rw [mEq,Nat.mul_add,Nat.mul_one]
  omega
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.S6733.PackedPairs
def remaining [Setting] (d t : Nat) := 4*K-2*Seeds-2*(d-1)-2*t
end TargetSums.S6733.PackedPairs
set_option maxRecDepth 12000
namespace TargetSums.S6733.LocalOdds
def value (i : Nat) := 2*i+1
def Hit (p : Nat) (f : Nat→Bool) : Prop :=
  ∃ (k:Bool) (indices:List Nat), indices.Pairwise (·<·) ∧ (indices.length=3 ∨ indices.length=5) ∧
    (∀ i∈indices, p≤5*value i+28 ∧ 2*value i<p ∧ f i=k) ∧ (indices.map value).sum=p
private theorem crossing {f : Nat→Bool} {a : Bool} (n : Nat) (start:f 0≠a) (finish:f n=a) :
    ∃ i<n, f i≠a ∧ f (i+1)=a := by
  induction n with
  | zero => exact (start finish).elim
  | succ n ih =>
    by_cases h:f n=a
    · obtain ⟨i,lo,old,new⟩:=ih h
      exact ⟨i,by omega,old,new⟩
    · exact ⟨n,by omega,h,finish⟩
private theorem opposed {m i j : Nat} (f : Nat→Bool)
    (sep:i+2≤j) (bound:i+2*j+4≤m) (ll:2*m+1≤5*value i+28) (hh:m<2*(i+j+2))
    (diff:f i≠f (i+1)) (left:f i=f (j+1)) (right:f (i+1)=f j) :
    Hit (2*m+1) f := by
  let z:=m-i-j-2
  have zz:j+1<z:=by dsimp [z];omega
  have total:i+j+2+z=m:=by dsimp [z];omega
  by_cases q:f z=f i
  · refine ⟨f i,[i,j+1,z],?_,by simp,?_,?_⟩
    · simp;omega
    · intro x hx
      rcases (by simpa using hx : x=i ∨ x=j+1 ∨ x=z) with rfl|rfl|rfl <;> dsimp [value] at * <;> first | exact ⟨by omega,by omega,rfl⟩ | exact ⟨by omega,by omega,left.symm⟩ | exact ⟨by omega,by omega,q⟩
    · simp [value];omega
  · have c:f z=f (i+1):=by cases a:f i <;> cases b:f (i+1) <;> cases d:f z <;> simp_all
    refine ⟨f (i+1),[i+1,j,z],?_,by simp,?_,?_⟩
    · simp;omega
    · intro x hx
      rcases (by simpa using hx : x=i+1 ∨ x=j ∨ x=z) with rfl|rfl|rfl <;> dsimp [value] at * <;> first | exact ⟨by omega,by omega,rfl⟩ | exact ⟨by omega,by omega,right.symm⟩ | exact ⟨by omega,by omega,c⟩
    · simp [value];omega
theorem separated_changes {m i j : Nat} (f : Nat→Bool)
    (sep:i+3≤j) (bound:i+2*j+5≤m) (ll:2*m+1≤5*value i+28) (hh:m<2*(i+j+1)) (balanced:4*j+4≤m+2*i)
    (first:f i≠f (i+1)) (last:f j≠f (j+1)) : Hit (2*m+1) f := by
  by_cases dir : f i=f j
  · let t:=j-(i+1)
    have endeq:i+1+t=j:=by dsimp [t];omega
    obtain ⟨h,ht,old,new⟩:=crossing (f:=fun h=>f (i+1+h)) (a:=f i) t
      (by simpa using Ne.symm first) (by simpa only [endeq] using dir.symm)
    let w:=i+1+h
    have lim:w+1≤j:=by dsimp [w,t] at *;omega
    have pre : f w=f (i+1):=by
      change f w≠f i at old
      cases a:f i <;> cases b:f (i+1) <;> cases d:f w <;> simp_all
    have post:f (w+1)=f i:=by simpa only [w,Nat.add_assoc] using new
    by_cases useLower:i+2≤w ∧ m<2*(i+w+2)
    · exact opposed (j:=w) f useLower.1 (by omega) ll useLower.2 first post.symm pre.symm
    · apply opposed (i:=w) (j:=j) f (by dsimp [w] at *;omega) (by dsimp [w] at *;omega) (by dsimp [value] at *;omega) (by dsimp [w] at *;omega)
      · intro e;exact first (post.symm.trans (e.symm.trans pre))
      · have p':f (i+1)=f (j+1):=by
          cases a:f i <;> cases b:f (i+1) <;> cases c:f j <;> cases e:f (j+1) <;> simp_all
        exact pre.trans p'
      · exact post.trans dir
  · have ends:f i=f (j+1) ∧ f (i+1)=f j:=by
      cases a:f i <;> cases b:f (i+1) <;> cases c:f j <;> cases d:f (j+1) <;> simp_all
    exact opposed f (by omega) (by omega) ll (by omega) first ends.1 ends.2
private theorem rigid (f : Nat→Bool) (b w : Nat) :
    (∀ i, b≤i → i<b+w → f i=f (i+1)) → ∀ i, b≤i → i≤b+w → f i=f b := by
  intro eq i lo hi
  induction i with
  | zero => have e:b=0:=by omega
            simp [e]
  | succ i ih =>
    by_cases same:i+1=b
    · rw [same]
    · exact (eq i (by omega) (by omega)).symm.trans (ih (by omega) (by omega))
private theorem local_hit {m b w : Nat} {f : Nat→Bool} (xs : List Nat) (ord:xs.Pairwise (·<·))
    (small : ∀ x∈xs,x≤w) (total : (xs.map (fun x=>value (b+x))).sum=2*m+1)
    (room : 2*m+1≤5*value b+28 ∧ 2*value (b+w)<2*m+1) (arity:xs.length=3 ∨ xs.length=5) (same : ∀ i, b≤i → i≤b+w → f i=f b) : Hit (2*m+1) f := by
  refine ⟨f b,xs.map (b+·),List.pairwise_map.mpr (ord.imp (by intro x y lt;omega)),by simpa using arity,?_,?_⟩
  · intro i h
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
    have l:=small x hx
    exact ⟨by dsimp [value] at *;omega,by dsimp [value] at *;omega,same _ (by omega) (by omega)⟩
  · simpa only [List.map_map,Function.comp_def] using total
private theorem switch_or {m b w : Nat} (f : Nat→Bool) (room:2*m+1≤5*value b+28 ∧ 2*value (b+w)<2*m+1) (xs : List Nat) (arity:xs.length=3 ∨ xs.length=5)
    (ord:xs.Pairwise (·<·)) (small : ∀ x∈xs,x≤w)
    (total : (xs.map (fun x=>value (b+x))).sum=2*m+1) (avoid:¬Hit (2*m+1) f) :
    ∃ i, b≤i ∧ i<b+w ∧ f i≠f (i+1) := by
  apply Classical.byContradiction
  intro none
  have same:=rigid f b w (fun i lo hi=>Classical.byContradiction (fun ne=>none ⟨i,lo,hi,ne⟩))
  exact avoid (local_hit xs ord small total room arity same)
theorem large_odd (m : Nat) (hm:182≤m) (f : Nat→Bool) : Hit (2*m+1) f := by
  let a:=(m-4)/3
  let b:=(m-12)/5
  have aCases : m=3*a+4 ∨ m=3*a+5 ∨ m=3*a+6 := by dsimp [a];omega
  have bCases : m=5*b+12 ∨ m=5*b+13 ∨ m=5*b+14 ∨ m=5*b+15 ∨ m=5*b+16 := by dsimp [b];omega
  have gaps : b+7≤a ∧ b+2*a+13≤m := by dsimp [a,b];omega
  apply Classical.byContradiction
  intro avoid
  have pickA : ∃ j, a≤j ∧ j<a+3 ∧ f j≠f (j+1) := by
    have room:2*m+1≤5*value a+28 ∧ 2*value (a+3)<2*m+1:=by dsimp [a,value];omega
    rcases aCases with q|q|q
    · apply switch_or f room [0,1,2] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
    · apply switch_or f room [0,1,3] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
    · apply switch_or f room [0,2,3] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
  have pickB : ∃ i, b≤i ∧ i<b+5 ∧ f i≠f (i+1) := by
    have room:2*m+1≤5*value b+28 ∧ 2*value (b+5)<2*m+1:=by dsimp [b,value];omega
    rcases bCases with q|q|q|q|q
    · apply switch_or f room [0,1,2,3,4] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
    · apply switch_or f room [0,1,2,3,5] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
    · apply switch_or f room [0,1,2,4,5] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
    · apply switch_or f room [0,1,3,4,5] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
    · apply switch_or f room [0,2,3,4,5] (by decide) (by decide) (by decide) _ avoid
      simp [value];omega
  obtain ⟨i,lo,hi,changed⟩:=pickB
  obtain ⟨j,lo',hi',changed'⟩:=pickA
  exact avoid (separated_changes f (by omega) (by omega) (by dsimp [b,value] at *;omega) (by dsimp [a,b] at *;omega) (by dsimp [a,b] at *;omega) changed changed')
end TargetSums.S6733.LocalOdds
namespace TargetSums.S6733.LocalOdds
private theorem third_label : ∀ k j : Fin 3, j≠k →
    ∃ q : Fin 3, ∀ x : Fin 3, x≠k → x≠j → x=q := by decide
theorem mixed (p : Nat) (lower:365≤p) (odd:p%2=1)
    (c : Nat→Fin 3) (avoids:¬Represented p c) (k:Fin 3) :
    ∃ xs : List Nat, xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
      (∀ x∈xs, x%2=1 ∧ p≤5*x+28 ∧ 2*x<p ∧ c x≠k) ∧ xs.sum=p ∧
      (∀ j : Fin 3, j≠k → ∃ x∈xs,c x=j) := by
  let f:=fun i=>decide (c (value i)=k)
  have eq:2*(p/2)+1=p:=by omega
  have hit:Hit p f:=eq ▸ large_odd (p/2) (by omega) f
  obtain ⟨tag,ys,order,arity,sites,total⟩:=hit
  let xs:=ys.map value
  have ord:xs.Pairwise (·<·):=List.pairwise_map.mpr (order.imp (by intro x y h;simp [value];omega))
  have site (x:Nat) (hx:x∈xs) : x%2=1 ∧ p≤5*x+28 ∧ 2*x<p ∧ decide (c x=k)=tag := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    have t:=sites i hi
    exact ⟨by simp [value],t⟩
  have repr (q:Fin 3) (all:∀ x∈xs,c x=q) : Represented p c := by
    refine ⟨q,xs,ord,?_,total⟩
    intro x hx
    have h:=site x hx
    exact ⟨by omega,by omega,all x hx⟩
  cases tag with
  | true =>
    exact (avoids (repr k (fun x hx=>of_decide_eq_true (site x hx).2.2.2))).elim
  | false =>
    have excluded (x:Nat) (hx:x∈xs):c x≠k:=of_decide_eq_false (site x hx).2.2.2
    refine ⟨xs,ord,by simpa [xs] using arity,fun x hx=>⟨(site x hx).1,(site x hx).2.1,
      (site x hx).2.2.1,excluded x hx⟩,total,?_⟩
    intro j ne
    obtain ⟨q,other⟩:=third_label k j ne
    apply Classical.byContradiction
    intro absent
    exact avoids (repr q (fun x hx=>other _ (excluded x hx) (fun eq=>absent ⟨x,hx,eq⟩)))
end TargetSums.S6733.LocalOdds
theorem TargetSums.S6733.localized_odd_sums :
  (∀ p : Nat, 365≤p → p%2=1 → ∀ f : Nat→Bool, ∃ (k:Bool) (xs:List Nat),
    xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
    (∀ i∈xs, p≤5*(2*i+1)+28 ∧ 2*(2*i+1)<p ∧ f i=k) ∧
    (xs.map (fun i=>2*i+1)).sum=p) ∧
  (∀ p : Nat, 365≤p → p%2=1 → ∀ c : Nat→Fin 3, ¬TargetSums.Represented p c →
    ∀ k:Fin 3, ∃ xs : List Nat, xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
    (∀ x∈xs, x%2=1 ∧ p≤5*x+28 ∧ 2*x<p ∧ c x≠k) ∧ xs.sum=p ∧
    (∀ j:Fin 3, j≠k → ∃ x∈xs, c x=j)) := by
  refine ⟨?_,TargetSums.S6733.LocalOdds.mixed⟩
  intro p lo odd f
  have eq:2*(p/2)+1=p:=by omega
  exact eq ▸ TargetSums.S6733.LocalOdds.large_odd (p/2) (by omega) f
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.CyclicCapacity
def bound (span d a b:Nat) := let w:=d*(a+b+1)
  (span/w)*(d*b)+min (d*b) (span%w)
private theorem least {P:Nat→Prop} (nonempty:∃ x,P x) : ∃ i,P i ∧ ∀ j,P j→i≤j := by
  classical
  obtain ⟨x,hx⟩:=nonempty
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases lower:∃ j,j<x ∧ P j
    · obtain ⟨j,lo,h⟩:=lower;exact ih j lo h
    · exact ⟨x,hx,fun j hj=>Nat.le_of_not_gt (fun lt=>lower ⟨j,lt,hj⟩)⟩
private theorem unpair {q t c r s:Nat} (cp:0<c) (hr:r<c) (hs:s<c)
    (eq:q*c+r=t*c+s) : q=t ∧ r=s := by
  have re:=congrArg (·%c) eq
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at re
  exact ⟨Nat.eq_of_mul_eq_mul_right cp (show q*c=t*c by omega),re⟩
theorem pair {xs:List Nat} {w span d a b:Nat} (nd:xs.Nodup) (hd:0<d) (hb:0<b) (fit:b≤a+1)
    (inside:∀ x∈xs,w≤x ∧ x-w<span) (many:bound span d a b<xs.length) :
    ∃ x∈xs,∃ y∈xs,∃ g, y=x+d*g ∧ b≤g ∧ g≤a+1 := by
  classical
  apply Classical.byContradiction
  intro none
  let L:=a+b+1
  let width:=d*L
  let s:=d*b
  have wp:0<width:=Nat.mul_pos hd (by dsimp [L];omega)
  have sp:0<s:=Nat.mul_pos hd hb
  let Q:=fun x:Nat=>(x-w)/width
  let O:=fun x:Nat=>(x-w)%width
  let I:=fun x:Nat=>O x/d
  let R:=fun x:Nat=>O x%d
  have ord (x:Nat) : I x<L := (Nat.div_lt_iff_lt_mul hd).mpr (by
    simpa only [Nat.mul_comm,width,O] using Nat.mod_lt (x-w) wp)
  have dec (x:Nat) (hx:x∈xs) : x=w+width*Q x+d*I x+R x := by
    have f:=Nat.mod_add_div (x-w) width
    have g:=Nat.mod_add_div (O x) d
    have h: w≤x:=(inside x hx).1
    change O x+width*Q x=x-w at f
    change R x+d*I x=O x at g
    omega
  have reject (x y:Nat) (hx:x∈xs) (hy:y∈xs) (q:Q x=Q y) (r:R x=R y)
      (lo:I x+b≤I y) (hi:I y≤I x+(a+1)): False := by
    let g:=I y-I x
    have add:I x+g=I y:=by dsimp [g];omega
    have eq:=congrArg (d*·) add
    rw [Nat.mul_add] at eq
    have j:=dec x hx
    have k:=dec y hy
    rw [q,r] at j
    exact none ⟨x,hx,y,hy,g,by omega,by dsimp [g];omega,by dsimp [g];omega⟩
  let A:=fun q r i:Nat=>∃x∈xs,Q x=q ∧ R x=r ∧ I x=i
  let start:=fun q r:Nat=>if h:∃ i,A q r i then Classical.choose (least h) else 0
  have anchor (x:Nat) (hx:x∈xs) : A (Q x) (R x) (start (Q x) (R x)) ∧ start (Q x) (R x)≤I x := by
    have h:∃ i,A (Q x) (R x) i:=⟨I x,x,hx,rfl,rfl,rfl⟩
    simp only [start,dite_eq_left h]
    exact ⟨(Classical.choose_spec (least h)).1,(Classical.choose_spec (least h)).2 _ ⟨x,hx,rfl,rfl,rfl⟩⟩
  let gap:=fun x:Nat=>I x-start (Q x) (R x)
  let digit:=fun x:Nat=>if gap x<b then gap x else gap x-(a+1)
  have side (x:Nat) (hx:x∈xs) : gap x<b ∨ a+1<gap x := by
    obtain ⟨⟨v,hv,q,r,i⟩,lo⟩:=anchor x hx
    by_cases h:gap x<b
    · exact Or.inl h
    · right;dsimp [gap] at *
      apply Nat.lt_of_not_ge
      intro bad
      exact reject v x hv hx q r (by omega) (by omega)
  have digitBound (x:Nat) (hx:x∈xs) : digit x<b := by
    have a1:=side x hx
    have j:=ord x
    dsimp [digit,gap,L] at *
    split <;> omega
  have sameDigit (x y:Nat) (hx:x∈xs) (hy:y∈xs) (q:Q x=Q y) (r:R x=R y) (e:digit x=digit y) : x=y := by
    have j:=dec x hx
    have k:=dec y hy
    rw [q,r] at j
    have lx:=(anchor x hx).2; rw [q,r] at lx
    have ly:=(anchor y hy).2
    have sx:=side x hx; have sy:=side y hy
    simp only [digit,gap,q,r] at e sx sy
    by_cases same:I x=I y
    · rw [same] at j;omega
    · exfalso
      split at e <;> split at e
      all_goals first | exact reject x y hx hy q r (by omega) (by omega)
                      | exact reject y x hy hx q.symm r.symm (by omega) (by omega)
                      | omega
  let last:=span/width
  let tail:=span%width
  let tag:=fun x:Nat=>if Q x=last ∧ tail<s then O x else digit x*d+R x
  have localTag (x:Nat) (hx:x∈xs):tag x<s ∧ (Q x=last → tag x<min s tail) := by
    have k:=Nat.mod_add_div (x-w) width
    have v:=Nat.mod_add_div span width
    have t: x-w<span:=(inside x hx).2
    change O x+width*Q x=x-w at k
    change tail+width*last=span at v
    have mul:=Nat.mul_le_mul_right d (show digit x+1≤b from digitBound x hx)
    rw [Nat.succ_mul] at mul
    have rem:R x<d:=Nat.mod_lt _ hd
    have ds:digit x*d+R x<s:=by dsimp [s];rw [Nat.mul_comm d b];omega
    dsimp only [tag]
    split
    next h => have e:=h.1;rw [e] at k;omega
    next h =>
      refine ⟨ds,?_⟩
      intro e
      have le:s≤tail:=Nat.le_of_not_gt (fun bad=>h ⟨e,bad⟩)
      exact Nat.lt_min.mpr ⟨ds,Nat.lt_of_lt_of_le ds le⟩
  let key:=fun x:Nat=>Q x*s+tag x
  have small (x:Nat) (hx:x∈xs) : key x<bound span d a b := by
    have q:Q x≤last:=Nat.div_le_div_right (Nat.le_of_lt (inside x hx).2)
    have lo:=localTag x hx
    change Q x*s+tag x<last*s+min s tail
    by_cases e:Q x=last
    · have t:=lo.2 e;rw [e];omega
    · have h:=Nat.mul_le_mul_right s (show Q x+1≤last by omega)
      rw [Nat.succ_mul] at h;omega
  have inject (x y:Nat) (hx:x∈xs) (hy:y∈xs) (eq:key x=key y) : x=y := by
    obtain ⟨q,v⟩:=unpair sp (localTag x hx).1 (localTag y hy).1 eq
    simp only [tag,q] at v
    split at v
    · have e:=dec x hx;have f:=dec y hy
      have factor:=Nat.mod_add_div (O x) d
      have other:=Nat.mod_add_div (O y) d
      change R x+d*I x=O x at factor;change R y+d*I y=O y at other
      rw [q] at e;omega
    · obtain ⟨dig,rem⟩:=unpair hd (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) v
      exact sameDigit x y hx hy q rem dig
  have unique:(xs.map key).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne e;exact ne (inject x y hx hy e)))
  have card:=unique.length_le_of_subset (l₂:=List.range (bound span d a b)) (by
    intro j hj;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hj;exact List.mem_range.mpr (small x hx))
  simp only [List.length_map,List.length_range] at card
  omega
end TargetSums.S6733.CyclicCapacity
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.Harvest
open TargetSums.S6733.PackedPairs
private theorem low_count {xs:List Nat} {a v d:Nat} (nd:xs.Nodup)
    (upper:∀ x∈xs,x<v) (short:a<v) (room:v+d≤a+1+xs.length) :
    d≤(xs.filter (fun x=>decide (x≤a+1))).length := by
  let f:=fun x:Nat=>decide (x≤a+1)
  let big:=xs.filter (fun x=>!f x)
  let small:=xs.filter f
  have pm:=List.filter_append_perm f xs
  have sz:=pm.length_eq
  change (small++big).length=xs.length at sz
  rw [List.length_append] at sz
  have bounds (x:Nat) (hx:x∈big):a+2≤x ∧ x<v:=by
    have h:=List.mem_filter.mp hx
    have val:¬x≤a+1:=by simpa [f] using h.2
    exact ⟨by omega,upper x h.1⟩
  have nod:(big.map (·-(a+2))).Nodup:=List.pairwise_map.mpr (List.filter_sublist.nodup nd |>.imp_of_mem (by
    intro x y hx hy ne eq
    have i:=bounds x hx;have j:=bounds y hy
    exact ne (by omega)))
  have bound:=nod.length_le_of_subset (l₂:=List.range (v-(a+2))) (by
    intro i hi;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    have both:=bounds x hx;exact List.mem_range.mpr (by omega))
  simp only [List.length_map,List.length_range] at bound
  by_cases border:a+1=v
  · have eq:small=xs:=List.filter_eq_self.mpr (fun x hx=>by simpa [f] using (show x≤a+1 by have:=upper x hx;omega))
    -- At the last missing step there must still be d entries to use.
    dsimp [small] at eq
    change d≤small.length
    by_cases enough:d≤xs.length
    · simpa [small,f,eq] using enough
    · omega
  · change d≤small.length;omega
private theorem zero_group {xs:List Nat} {d:Nat} (hd:0<d) (plenty:d≤xs.length) :
    ∃ ys:List Nat,ys.Sublist xs ∧ 0<ys.length ∧ ys.length≤d ∧ d∣ys.sum := by
  classical
  let rem:=fun i:Nat=>(xs.take i).sum%d
  have collision:∃ i<d+1,∃ j<d+1,i<j ∧ rem i=rem j:=by
    apply Classical.byContradiction;intro h
    have nd:((List.range (d+1)).map rem).Nodup:=List.pairwise_map.mpr (List.nodup_range.imp_of_mem (by
      intro i j hi hj ne e
      have ii:=List.mem_range.mp hi;have jj:=List.mem_range.mp hj
      by_cases lt:i<j
      · exact h ⟨i,ii,j,jj,lt,e⟩
      · exact h ⟨j,jj,i,ii,by omega,e.symm⟩))
    have z:=nd.length_le_of_subset (l₂:=List.range d) (by
      intro i hi;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hi;exact List.mem_range.mpr (Nat.mod_lt _ hd))
    simp only [List.length_map,List.length_range] at z;omega
  obtain ⟨i,hi,j,hj,lt,e⟩:=collision
  let seg:=(xs.drop i).take (j-i)
  have sub:seg.Sublist xs:=(List.take_sublist _ _).trans (List.drop_sublist _ _)
  have len:seg.length=j-i:=by dsimp [seg];rw [List.length_take,List.length_drop];omega
  have eq:xs.take j=xs.take i++seg:=by
    have ind:i+(j-i)=j:=by omega
    simpa only [ind,seg] using (List.take_add (l:=xs) (i:=i) (j:=j-i))
  have z:(xs.take j).sum=(xs.take i).sum+seg.sum:=by rw [eq,List.sum_append]
  have dv: d∣(xs.take j).sum-(xs.take i).sum:=Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
  rw [z,Nat.add_sub_cancel_left] at dv
  exact ⟨seg,sub,by omega,by omega,dv⟩
private theorem extend {xs ys rest : List Nat} {ok:Nat→Prop} {d base a q:Nat}
    (pm:xs.Perm (ys++rest)) (nd:xs.Nodup) (good:∀ x∈xs,ok x)
    (sum:ys.sum=d*q) (over:q≤a+1) (p:Prog ok xs base d a) :
    Prog ok rest base d (a+q) := by
  intro i hi
  have gd:∀x∈ys,ok x:=fun x hx=>good x (pm.symm.subset (List.mem_append_left _ hx))
  by_cases h:i≤a
  · have h':=add_selected (made_perm pm (p i h)) (pm.nodup_iff.mp nd) (List.nil_sublist ys) gd
    simpa using h'
  · have h':=add_selected (made_perm pm (p (i-q) (by omega))) (pm.nodup_iff.mp nd) (List.Sublist.refl ys) gd
    have e:d*(i-q)+d*q=d*i:=by rw [←Nat.mul_add];congr 1;omega
    rw [sum] at h'
    exact (show base+d*(i-q)+d*q=base+d*i by omega) ▸ h'
theorem finish {ok:Nat→Prop} {xs:List Nat} {v d a base:Nat} (hd:0<d) (nd:xs.Nodup)
    (good:∀ x∈xs,ok x ∧ d≤x ∧ x<v) (room:v≤a ∨ v+d≤a+1+xs.length)
    (pr:Prog ok xs base d a) :
    ∃ rest z, rest⊆xs ∧ rest.Nodup ∧ v≤z ∧ Prog ok rest base d z ∧ d*z+rest.sum=d*a+xs.sum := by
  by_cases large:v≤a
  · exact ⟨xs,a,fun _ h=>h,nd,large,pr,rfl⟩
  have rm:=room.resolve_left large
  let sm:=xs.filter (fun x=>decide (x≤a+1))
  have many:d≤sm.length:=low_count nd (fun x hx=>(good x hx).2.2) (by omega) (by omega)
  obtain ⟨grp,sg,nonempty,size,q,sz⟩:=zero_group hd many
  have sub:grp.Sublist xs:=sg.trans List.filter_sublist
  obtain ⟨rest,perm⟩:=sub.exists_perm_append
  have take:∀x∈grp,x≤a+1:=fun x hx=>of_decide_eq_true (List.mem_filter.mp (sg.subset hx)).2
  have low:=sum_ge (v:=d) (xs:=grp) (fun x hx=>(good x (sub.subset hx)).2.1)
  have high:=sum_le (xs:=grp) take
  have unit:grp.length≤q:=Nat.le_of_mul_le_mul_left (c:=d) (by simpa only [Nat.mul_comm grp.length d,sz] using low) hd
  have big:=Nat.mul_le_mul_right (a+1) size
  have overlap:q≤a+1:=Nat.le_of_mul_le_mul_left (c:=d) (by omega) hd
  have next:=extend perm nd (fun x hx=>(good x hx).1) sz overlap pr
  have restIn:rest⊆xs:=fun x hx=>perm.symm.subset (List.mem_append_right grp hx)
  have szs:=perm.length_eq
  rw [List.length_append] at szs
  obtain ⟨rr,z,subset,clean,reached,prog,weight⟩:=finish (xs:=rest) (v:=v) hd
    (List.nodup_append.mp (perm.nodup_iff.mp nd)).2.1 (fun x hx=>good x (restIn hx))
    (Or.inr (by omega)) next
  have tot:=perm.sum_nat
  rw [List.sum_append,sz] at tot
  rw [Nat.mul_add] at weight
  exact ⟨rr,z,fun _ hx=>restIn (subset hx),clean,reached,prog,by omega⟩
termination_by xs.length
decreasing_by simp_all only [List.length_append] <;> omega
end TargetSums.S6733.Harvest
namespace TargetSums.S6733.Harvest
open TargetSums.S6733.PackedPairs
end TargetSums.S6733.Harvest
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace TargetSums.S6733.Nine
open TargetSums.S6733.PackedPairs
variable [cfg:Setting]
def site (u b i:Nat) := W*u+9*(b/2)+4*(b%2)+i
def lower : Nat→Nat | 0=>1 | 1=>1 | 2=>1 | 3=>2 | 4=>2 | _=>3
def upper : Nat→Nat | 0=>2 | 1=>3 | 2=>4 | 3=>3 | 4=>4 | _=>4
def kind (b:Nat) : Nat→Nat
  | 0=>0
  | 1=>if b%4<2 then 1 else 4
  | 2=>if b%2=0 then 2 else 3
  | 3=>0
  | 4=>if b%4<2 then 4 else 1
  | _=>0
def gap : Nat→Nat | 0=>1 | 1=>2 | 2=>3 | 3=>3 | _=>2
def residue : Nat→Nat | 0=>0 | 1=>1 | 2=>1 | 3=>2 | _=>0
theorem geometry (u b s:Nat) (hs:s<6) :
    let j:=kind b s
    0<lower s ∧ lower s<upper s ∧ upper s≤4 ∧ j<5 ∧
    site u b (upper s)=site u b (lower s)+gap j ∧
    site u b (lower s)%gap j=residue j ∧ site u b (upper s)%gap j=residue j := by
  have choices:s=0∨s=1∨s=2∨s=3∨s=4∨s=5:=by omega
  have mods:b%4=0∨b%4=1∨b%4=2∨b%4=3:=by omega
  have par:b%2=(b%4)%2:=(Nat.mod_mod_of_dvd b (by decide : 2∣4)).symm
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases mods with m|m|m|m <;>
    simp [kind,lower,upper,gap,residue,site,W,Nat.mul_assoc,par,m] <;> omega
theorem unit_kind (j:Nat) (hj:j<4):UnitResidue (gap j) (residue j):=by
  have cases:j=0∨j=1∨j=2∨j=3:=by omega
  rcases cases with rfl|rfl|rfl|rfl <;> unfold UnitResidue <;> decide +kernel
theorem small_gap (j:Nat) : gap j≤3:=by
  cases j with | zero=>decide | succ j=>cases j with | zero=>decide | succ j=>cases j with | zero=>decide | succ j=>cases j <;> simp [gap]
def entries (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :=
  bs.flatMap fun b => [site u b (lower (sel b)),site u b (upper (sel b))]
theorem entry_mem {u x : Nat} {sel : Nat → Fin 6} {bs : List Nat} (h : x∈entries u sel bs) :
    ∃ b∈bs, x=site u b (lower (sel b)) ∨ x=site u b (upper (sel b)) := by
  simpa [entries] using List.mem_flatMap.mp h
theorem entries_length (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :
    (entries u sel bs).length=2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (site u b (lower (sel b))::site u b (upper (sel b))::entries u sel bs).length=2*(bs.length+1)
    simp [ih];omega
theorem entries_unique {u : Nat} {sel : Nat→Fin 6} {bs : List Nat} (nd:bs.Nodup) :
    (entries u sel bs).Nodup := by
  induction bs with
  | nil => simp [entries]
  | cons b bs ih =>
    have hb: b∉bs := (List.nodup_cons.mp nd).1
    obtain ⟨l0,lh,h5,_⟩:=geometry u b (sel b) (sel b).isLt
    have fresh (off : Nat) (low:0<off) (hi:off≤4) : site u b off ∉ entries u sel bs := by
      intro member
      obtain ⟨a,ha,eq|eq⟩:=entry_mem member
      all_goals
        obtain ⟨a0,ah,a5,_⟩ := geometry u a (sel a) (sel a).isLt
        apply hb
        have same : a=b := by unfold site at eq;omega
        simpa [same] using ha
    change (site u b (lower (sel b))::site u b (upper (sel b))::entries u sel bs).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fresh _ (by omega) h5,ih (List.nodup_cons.mp nd).2⟩⟩
    simp only [List.mem_cons,not_or]
    exact ⟨by unfold site;omega,fresh _ l0 (by omega)⟩
end TargetSums.S6733.Nine
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace TargetSums.S6733.Nine
open TargetSums.S6733.PackedPairs
variable [cfg:Setting]
def valid (w x:Nat) : Prop := 0<(x-w)%9
def five (u b : Nat) := [site u b 1,site u b 2,site u b 3,site u b 4]
def stock (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (ids : List Nat) :=
  (ids.flatMap (five u)).filter fun x=>c x==k
private theorem five_bounds {u b x : Nat} (h:x∈five u b) :
    ∃ off, 1≤off ∧ off≤4 ∧ x=site u b off := by
  simp [five] at h
  rcases h with h|h|h|h <;> subst x
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨2,by decide,by decide,rfl⟩
  · exact ⟨3,by decide,by decide,rfl⟩
  · exact ⟨4,by decide,by decide,rfl⟩
theorem five_unique (u : Nat) {ids : List Nat} (nd : ids.Nodup) : (ids.flatMap (five u)).Nodup := by
  induction ids with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih (List.nodup_cons.mp nd).2,?_⟩
    · simp [five,site]
    · intro x hx y hy eq
      obtain ⟨o,lo,hi,xv⟩:=five_bounds hx
      obtain ⟨b',hb',hy'⟩:=List.mem_flatMap.mp hy
      obtain ⟨o',lo',hi',yv⟩:=five_bounds hy'
      have same : b=b' := by simp only [site] at xv yv;omega
      exact (List.nodup_cons.mp nd).1 (same ▸ hb')
def candidates : List Nat := [0,1,2,3,4,5]
def hit (u:Nat) (c:Nat→Fin 3) (k:Fin 3) (j b:Nat):Bool :=
  candidates.any (fun i=>decide (kind b i=j) && ((c (site u b (lower i))==k) && (c (site u b (upper i))==k)))
private theorem local_count (u b:Nat) (c:Nat→Fin 3) (k:Fin 3) :
  (stock u c k [b]).length≤1+(hit u c k 0 b).toNat+(hit u c k 1 b).toNat+(hit u c k 2 b).toNat+(hit u c k 3 b).toNat+(hit u c k 4 b).toNat := by
  have ms:b%4=0∨b%4=1∨b%4=2∨b%4=3:=by omega
  have par:b%2=(b%4)%2:=(Nat.mod_mod_of_dvd b (by decide:2∣4)).symm
  rcases ms with m|m|m|m <;> cases h1:(c (site u b 1)==k) <;> cases h2:(c (site u b 2)==k) <;> cases h3:(c (site u b 3)==k) <;> cases h4:(c (site u b 4)==k) <;>
    simp [stock,five,hit,candidates,kind,lower,upper,par,m,h1,h2,h3,h4,List.filter] <;> decide
theorem stock_count (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (bs : List Nat) :
    (stock u c k bs).length≤bs.length+(bs.filter (hit u c k 0)).length+
      (bs.filter (hit u c k 1)).length+(bs.filter (hit u c k 2)).length+
      (bs.filter (hit u c k 3)).length+(bs.filter (hit u c k 4)).length := by
  induction bs with
  | nil => simp [stock]
  | cons b bs ih =>
    have one:=local_count u b c k
    have eq : stock u c k (b::bs)=stock u c k [b]++stock u c k bs := by simp [stock]
    have len (f : Nat→Bool) : ((b::bs).filter f).length=(bs.filter f).length+(f b).toNat := by
      cases h:f b <;> simp [List.filter,h]
    rw [eq,List.length_append]
    simp only [len,List.length_cons]
    omega
theorem good_pair {u b j:Nat} {c:Nat→Fin 3} {k:Fin 3} (_hj:j<5) (h:hit u c k j b=true):
  ∃ t:Fin 6,kind b t=j ∧ c (site u b (lower t))=k ∧ c (site u b (upper t))=k := by
  obtain ⟨i,member,ok⟩:=List.any_eq_true.mp h
  have g:=Bool.and_eq_true_iff.mp ok
  have colors:=Bool.and_eq_true_iff.mp g.2
  have small:i<6:=by simp [candidates] at member;omega
  exact ⟨⟨i,small⟩,of_decide_eq_true g.1,beq_iff_eq.mp colors.1,beq_iff_eq.mp colors.2⟩
end TargetSums.S6733.Nine
set_option maxHeartbeats 2500000
namespace TargetSums.S6733.Nine
open TargetSums.S6733.PackedPairs
def rank (w x : Nat) :=
  let a:=x-w
  8*(a/9)+(a%9-1)
private theorem rank_strict {w x y : Nat} (lx:w≤x) (ly:w≤y)
    (ax:valid w x) (ay:valid w y) (lt:x<y) : rank w x<rank w y := by
  dsimp [rank,valid] at *
  omega
private theorem indexed_lower {w x : Nat} (lo:w≤x) (ax:valid w x) :
    w+1+rank w x+(rank w x)/8≤x := by
  dsimp [rank,valid] at *
  omega
def packed (w start : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => w+1+start+start/8+packed w (start+1) n
theorem packed_step (w j n : Nat) : packed w j n≤packed w j (n+1) := by
  induction n generalizing j with
  | zero => simp [packed]
  | succ n ih =>
    exact Nat.add_le_add_left (ih (j+1)) _
theorem packed_mono {w j a b:Nat} (le:a≤b) : packed w j a≤packed w j b := by
  induction b with
  | zero => have e:a=0:=by omega
            simp [e]
  | succ b ih =>
    by_cases prior:a≤b
    · exact Nat.le_trans (ih prior) (packed_step ..)
    · have e:a=b+1:=by omega
      simp [e]
private theorem sorted_pack (xs:List Nat) (w i:Nat) (ordered:xs.Pairwise (·<·))
    (good:∀x∈xs,w≤x ∧ valid w x ∧ i≤rank w x) :
    packed w i xs.length ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simp [packed]
  | cons x xs ih =>
    have g:=good x (by simp)
    have t:=indexed_lower g.1 g.2.1
    have h:=ih (i+1) (List.pairwise_cons.mp ordered).2 (by
      intro y hy
      have b:=good y (by simp [hy])
      have r:=rank_strict g.1 b.1 g.2.1 b.2.1 ((List.pairwise_cons.mp ordered).1 y hy)
      exact ⟨b.1,b.2.1,by omega⟩)
    simp only [List.sum_cons,List.length_cons,packed]
    omega
private theorem packed_sum_perm {xs ys:List Nat} (perm:xs.Perm ys) : xs.sum=ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simpa using ih
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b
theorem allowed_mass {xs:List Nat} {w:Nat} (nd:xs.Nodup)
    (allowed:∀x∈xs,w≤x ∧ valid w x) : packed w 0 xs.length≤xs.sum := by
  let cmp:=fun a b:Nat=>decide (a≤b)
  let ys:=xs.mergeSort cmp
  have perm:ys.Perm xs:=List.mergeSort_perm xs cmp
  have ordered:ys.Pairwise (·≤·):=by
    simpa [ys,cmp] using List.pairwise_mergeSort (le:=cmp)
      (by intro a b c h k;simpa [cmp] using Nat.le_trans (by simpa [cmp] using h) (by simpa [cmp] using k))
      (by intro a b;simp [cmp];omega) xs
  have strict:=ordered.and (perm.nodup_iff.mpr nd)
  have mass:=sorted_pack ys w 0 (strict.imp (fun h=>Nat.lt_of_le_of_ne h.1 h.2))
    (fun x hx=>⟨(allowed x (perm.subset hx)).1,(allowed x (perm.subset hx)).2,by omega⟩)
  rwa [perm.length_eq,packed_sum_perm perm] at mass
end TargetSums.S6733.Nine
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.Grid
open TargetSums.S6733.PackedPairs
variable [cfg:Setting]
class Policy where
  height:Nat
  full:Bool
abbrev H [p:Policy] := p.height
abbrev broad [p:Policy] := p.full
def permitted [Policy] (w x:Nat) : Prop := broad=true ∨ Nine.valid w x
def blocks [Setting] := List.range (4*K)
def smallStock (c:Nat→Fin 3) (k:Fin 3) := Nine.stock 1 c k blocks
def interval [Setting] := (List.range V).map (W+·)
def bigStock (c:Nat→Fin 3) (k:Fin 3) := interval.filter (fun x=>c x==k)
def threshold [Setting] := 4*K+5*Seeds-1
theorem small_info {c:Nat→Fin 3} {k:Fin 3} {x:Nat} (h:x∈smallStock c k) :
    c x=k ∧ W≤x ∧ x<M ∧ Nine.valid W x := by
  obtain ⟨site,col⟩:=List.mem_filter.mp h
  obtain ⟨b,hb,mem⟩:=List.mem_flatMap.mp site
  have bl:b<4*K:=List.mem_range.mp hb
  have who:c x=k:=beq_iff_eq.mp col
  simp [Nine.five] at mem
  refine ⟨who,?_⟩
  rcases mem with e|e|e|e <;> rw [e] <;> dsimp [Nine.site,M,V,Nine.valid] <;> omega
theorem small_unique (c:Nat→Fin 3) (k:Fin 3) : (smallStock c k).Nodup :=
  List.filter_sublist.nodup (Nine.five_unique 1 List.nodup_range)
theorem big_info {c:Nat→Fin 3} {k:Fin 3} {x:Nat} (hx:x∈bigStock c k) :
    c x=k ∧ W≤x ∧ x<M := by
  obtain ⟨rng,col⟩:=List.mem_filter.mp hx
  obtain ⟨z,hz,eq⟩:=List.mem_map.mp rng
  have lim:=List.mem_range.mp hz
  exact ⟨beq_iff_eq.mp col,by omega,by dsimp [M];omega⟩
theorem big_unique (c:Nat→Fin 3) (k:Fin 3) : (bigStock c k).Nodup :=
  List.filter_sublist.nodup (List.pairwise_map.mpr (List.nodup_range.imp (by intro x y ne eq;exact ne (by omega))))
theorem included {c:Nat→Fin 3} {k:Fin 3}:smallStock c k⊆bigStock c k:=by
  intro x hx
  obtain ⟨col,lo,hi,_⟩:=small_info hx
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x-W,List.mem_range.mpr ?_,by omega⟩,by simp [col]⟩
  dsimp [M] at hi;omega
end TargetSums.S6733.Grid
set_option maxHeartbeats 4000000
namespace TargetSums.S6733.Grid
open TargetSums.S6733.PackedPairs Nine
variable [cfg:Setting]
def reserveBlocks (j:Nat) := if j=4 then 0 else Nine.gap j/2
variable [Policy]
def Ready (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤M ∧ x%d=r%d) ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
def Stocked (n:Nat) (c:Nat→Fin 3) (k:Fin 3) (all:List Nat) : Prop :=
  H≤all.length ∧ all.Nodup ∧ ∀x∈all,(0<x ∧ x<n ∧ c x=k) ∧ W≤x ∧ x<M ∧ permitted W x
end TargetSums.S6733.Grid
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace TargetSums.S6733.ModTerminal
open TargetSums.S6733.PackedPairs
def ready (v d a count:Nat) : Prop := v≤a ∨ v+d≤a+1+count ∨
  ((d=2 ∨ d=3) ∧ v≤d*(a+1) ∧ v+d*(d+1)≤a+d*count ∧ (d=2 ∨ 2*v+4≤3*(a+1)+3*count))
instance (v d a c:Nat) : Decidable (ready v d a c):= by unfold ready;infer_instance
theorem more {v d a old new:Nat} (h:old≤new) (prior:ready v d a old) : ready v d a new:=by
  have times:=Nat.mul_le_mul_left d h
  dsimp [ready] at prior ⊢
  rcases prior with big|fit|⟨small,first,one,last⟩
  · exact Or.inl big
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨small,first,by omega,by omega⟩)
private theorem uniform {xs:List Nat} {v a d r:Nat} (nd:xs.Nodup) (upper:∀x∈xs,x<v)
    (hd:d=2 ∨ d=3) (below:a<v) (same:∀x∈xs,x%d=r)
    (room:v+d*(d+1)≤a+d*xs.length) :
    ∃ g:List Nat,g.Nodup ∧ g⊆xs ∧ g.length=d ∧ d∣g.sum ∧ g.sum≤d*(a+1) := by
  let f:=fun x:Nat=>decide (x≤a+1)
  let sm:=xs.filter f
  let big:=xs.filter (fun x=>!f x)
  have sizes:sm.length+big.length=xs.length:=(by
    have e: (sm++big).length=xs.length:=(List.filter_append_perm f xs).length_eq
    simpa only [List.length_append] using e)
  let low:=(a+2)/d
  let high:=(v-1)/d+1
  have limits (x:Nat) (hx:x∈big):low≤x/d ∧ x/d<high:=by
    have h:=List.mem_filter.mp hx
    have lt:=upper x h.1
    have ge:¬x≤a+1:=by simpa [f] using h.2
    rcases hd with rfl|rfl <;> dsimp [low,high] <;> omega
  have un:(big.map (fun x=>x/d-low)).Nodup:=List.pairwise_map.mpr (List.filter_sublist.nodup nd |>.imp_of_mem (by
    intro x y hx hy ne e
    have xl:=limits x hx;have yl:=limits y hy
    have sx:=same x (List.mem_filter.mp hx).1;have sy:=same y (List.mem_filter.mp hy).1
    rcases hd with rfl|rfl <;> exact ne (by omega)))
  have outside:=un.length_le_of_subset (l₂:=List.range (high-low)) (by
    intro i hi;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    have clip:=limits x hx;exact List.mem_range.mpr (by omega))
  simp only [List.length_map,List.length_range] at outside
  have count:d≤sm.length:=by
    rcases hd with rfl|rfl <;> dsimp [high,low] at outside <;> omega
  let g:=sm.take d
  have sub:g.Sublist xs:=(List.take_sublist _ sm).trans List.filter_sublist
  have gl:g.length=d:=by simp [g,List.length_take,Nat.min_eq_left count]
  have eq:=sum_congr_residue (xs:=g) (r:=r) (d:=d) (fun x hx=>by
    have h:=same x (sub.subset hx)
    rw [←h,Nat.mod_mod])
  rw [gl,Nat.mul_mod_right] at eq
  have mass:=sum_le (xs:=g) (v:=a+1) (fun x hx=>of_decide_eq_true (List.mem_filter.mp ((List.take_sublist d sm).subset hx)).2)
  rw [gl] at mass
  exact ⟨g,sub.nodup nd,sub.subset,gl,Nat.dvd_of_mod_eq_zero eq,mass⟩
private theorem small_entry {xs:List Nat} {v:Nat} (nd:xs.Nodup) (upper:∀x∈xs,x<v) (pos:0<xs.length) :
    ∃ x∈xs,x+xs.length≤v := by
  classical
  have sizeV:=nd.length_le_of_subset (l₂:=List.range v) (fun x hx=>List.mem_range.mpr (upper x hx))
  simp only [List.length_range] at sizeV
  apply Classical.byContradiction;intro no
  let base:=v-xs.length+1
  have low (x) (hx:x∈xs):base≤x:=by
    have hi:¬x+xs.length≤v:=fun l=>no ⟨x,hx,l⟩
    dsimp [base];omega
  have un:(xs.map (·-base)).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq;have xx:=low x hx;have yy:=low y hy;exact ne (by omega)))
  have bound:=un.length_le_of_subset (l₂:=List.range (v-base)) (by
    intro i hi;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi;have h:=upper x hx;have e:=low x hx
    exact List.mem_range.mpr (by omega))
  simp only [List.length_map,List.length_range] at bound
  dsimp [base] at bound;omega
private theorem least_class {xs:List Nat} {v r:Nat} (nd:xs.Nodup) (pos:0<xs.length)
    (all:∀x∈xs,x<v ∧ x%3=r) : ∃ x∈xs, x+3*xs.length≤v+2:=by
  let qs:=xs.map (fun x=>x/3)
  let stop:=(v-1-r)/3+1
  have unique:qs.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq;have hx':=all x hx;have hy':=all y hy;exact ne (by omega)))
  have range (q) (hq:q∈qs):q<stop:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
    have h:=all x hx;dsimp [stop];omega
  have sz:qs.length=xs.length:=by simp [qs]
  obtain ⟨q,hq,small⟩:=small_entry unique range (by omega)
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
  have h:=all x hx
  dsimp [stop] at small
  exact ⟨x,hx,by omega⟩
private theorem choose {xs:List Nat} {v a d:Nat} (nd:xs.Nodup) (upper:∀x∈xs,x<v)
    (hd:d=2 ∨ d=3) (short:a<v) (first:v≤d*(a+1)) (room:v+d*(d+1)≤a+d*xs.length)
    (extra:d=2 ∨ 2*v+4≤3*(a+1)+3*xs.length) :
    ∃ g:List Nat,g.Nodup ∧ g⊆xs ∧ 0<g.length ∧ g.length≤d ∧ d∣g.sum ∧ g.sum≤d*(a+1) := by
  classical
  by_cases zero:∃x∈xs,x%d=0
  · obtain ⟨x,hx,z⟩:=zero
    exact ⟨[x],by simp,by simpa using hx,by simp,by simp;omega,
      by simpa using Nat.dvd_of_mod_eq_zero z,by simpa using Nat.le_trans (Nat.le_of_lt (upper x hx)) first⟩
  have nz (x:Nat) (hx:x∈xs): x%d≠0:=fun e=>zero ⟨x,hx,e⟩
  by_cases one:∃r,∀x∈xs,x%d=r
  · obtain ⟨r,all⟩:=one
    obtain ⟨g,clean,sub,l,dv,sm⟩:=uniform nd upper hd short all room
    exact ⟨g,clean,sub,by omega,by omega,dv,sm⟩
  rcases hd with rfl|rfl
  · exact (one ⟨1,fun x hx=>by have:=nz x hx;omega⟩).elim
  let f:=fun z:Nat=>decide (z%3=1)
  let lo:=xs.filter f
  let hi:=xs.filter (fun z=>!f z)
  have lengths:lo.length+hi.length=xs.length:=by
    have q: (lo++hi).length=xs.length:=(List.filter_append_perm f xs).length_eq
    simpa only [List.length_append] using q
  have lh (x) (hx:x∈lo):x∈xs ∧ x%3=1:=by
    have e:=List.mem_filter.mp hx
    exact ⟨e.1,of_decide_eq_true e.2⟩
  have hh (x) (hx:x∈hi):x∈xs ∧ x%3=2:=by
    have e:=List.mem_filter.mp hx
    have ne:¬x%3=1:=by simpa [f] using e.2
    have z:=nz x e.1
    exact ⟨e.1,by omega⟩
  have lp:0<lo.length:=by
    apply Classical.byContradiction;intro empty
    have noLow:lo=[]:=List.length_eq_zero_iff.mp (by omega)
    apply one;refine ⟨2,?_⟩;intro x hx
    have bad:x%3≠1:=by
      intro h;have mem:x∈lo:=List.mem_filter.mpr ⟨hx,by simp [f,h]⟩
      rw [noLow] at mem;cases mem
    have z:=nz x hx;omega
  have hp:0<hi.length:=by
    apply Classical.byContradiction;intro empty
    have noHigh:hi=[]:=List.length_eq_zero_iff.mp (by omega)
    apply one;refine ⟨1,?_⟩;intro x hx
    apply Classical.byContradiction;intro h
    have mem:x∈hi:=List.mem_filter.mpr ⟨hx,by simp [f,h]⟩
    rw [noHigh] at mem;cases mem
  obtain ⟨x,hx0,sx⟩:=least_class (List.filter_sublist.nodup nd) lp (r:=1) (fun z hz=>⟨upper z (lh z hz).1,(lh z hz).2⟩)
  obtain ⟨y,hy0,sy⟩:=least_class (List.filter_sublist.nodup nd) hp (r:=2) (fun z hz=>⟨upper z (hh z hz).1,(hh z hz).2⟩)
  change x+3*lo.length≤v+2 at sx
  change y+3*hi.length≤v+2 at sy
  have ⟨hx,a1⟩:=lh x hx0
  have ⟨hy,b1⟩:=hh y hy0
  have op:y%3≠x%3:=by omega
  have different:x≠y:=fun e=>op (e ▸ rfl)
  have rem:(x+y)%3=0:=by
    have e:(x%3=1 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=1):=by omega
    rcases e with e|e <;> simp [Nat.add_mod,e.1,e.2]
  refine ⟨[x,y],by simpa using different,?_,by simp,by simp,by simpa using Nat.dvd_of_mod_eq_zero rem,?_⟩
  · intro z hz;rcases (show z=x ∨ z=y by simpa using hz) with rfl|rfl <;> assumption
  · simp;omega
private theorem extend {xs ys rest : List Nat} {ok:Nat→Prop} {d base a q:Nat}
    (pm:xs.Perm (ys++rest)) (nd:xs.Nodup) (good:∀ x∈xs,ok x)
    (sum:ys.sum=d*q) (over:q≤a+1) (p:Prog ok xs base d a) :
    Prog ok rest base d (a+q) := by
  intro i hi
  have gd:∀x∈ys,ok x:=fun x hx=>good x (pm.symm.subset (List.mem_append_left _ hx))
  by_cases h:i≤a
  · have h':=add_selected (made_perm pm (p i h)) (pm.nodup_iff.mp nd) (List.nil_sublist ys) gd
    simpa using h'
  · have h':=add_selected (made_perm pm (p (i-q) (by omega))) (pm.nodup_iff.mp nd) (List.Sublist.refl ys) gd
    have e:d*(i-q)+d*q=d*i:=by rw [←Nat.mul_add];congr 1;omega
    rw [sum] at h'
    exact (show base+d*(i-q)+d*q=base+d*i by omega) ▸ h'
theorem finish [cfg:Setting] {ok:Nat→Prop} {xs:List Nat} {v d a base:Nat} (hd:0<d) (nd:xs.Nodup)
    (good:∀x∈xs,ok x ∧ d*d≤x ∧ x<v) (cond:ready v d a xs.length) (p:Prog ok xs base d a) :
    ∃ rest z, rest⊆xs ∧ rest.Nodup ∧ v≤z ∧ Prog ok rest base d z ∧ d*z+rest.sum=d*a+xs.sum := by
  by_cases earlier:v≤a ∨ v+d≤a+1+xs.length
  · have dlow:d≤d*d:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1≤d by omega)
    exact Harvest.finish hd nd (fun x hx=>⟨(good x hx).1,Nat.le_trans dlow (good x hx).2.1,(good x hx).2.2⟩) earlier p
  obtain ⟨small,first,room,extra⟩:=((cond.resolve_left (fun h=>earlier (Or.inl h))).resolve_left (fun h=>earlier (Or.inr h)))
  have short:a<v:=by omega
  obtain ⟨grp,un,sub,positive,count,⟨q,weight⟩,cost⟩:=choose nd (fun x hx=>(good x hx).2.2) small short first room extra
  obtain ⟨rest,pm⟩:=extract un sub
  have len:=pm.length_eq
  simp only [List.length_append] at len
  have rsub:rest⊆xs:=fun x hx=>pm.symm.subset (List.mem_append_right grp hx)
  have low:=sum_ge (xs:=grp) (v:=d*d) (fun x hx=>(good x (sub hx)).2.1)
  rw [weight] at low cost
  have overlap:q≤a+1:=Nat.le_of_mul_le_mul_left cost hd
  have next:=extend pm nd (fun x hx=>(good x hx).1) weight overlap p
  have newready:ready v d (a+q) rest.length:=by
    apply Or.inr;apply Or.inr
    rcases small with rfl|rfl <;> refine ⟨by decide,by omega,by omega,?_⟩
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  obtain ⟨rs,z,pass,clean,reach,prog,bal⟩:=finish hd (List.nodup_append.mp (pm.nodup_iff.mp nd)).2.1
    (fun x hx=>good x (rsub hx)) newready next
  have sum:=pm.sum_nat;rw [List.sum_append,weight] at sum
  rw [Nat.mul_add] at bal
  exact ⟨rs,z,fun _ hx=>rsub (pass hx),clean,reach,prog,by omega⟩
termination_by xs.length
decreasing_by simp_all only [List.length_append] <;> omega
end TargetSums.S6733.ModTerminal
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.Grid
open TargetSums.S6733.PackedPairs Grid
variable [cfg:Setting] [pol:Grid.Policy]
def countBelow (x:Nat) := if broad then x else 8*(x/9)+(x%9-1)
def goodOffset (x:Nat) : Prop := broad=true ∨ 0<x%9
private theorem count_strict {x y:Nat} (h:goodOffset x) (lt:x<y) : countBelow x < countBelow y := by
  cases he:broad <;> simp [countBelow,goodOffset,he] at * <;> omega
private theorem recover {x y:Nat} (hx:goodOffset x) (hy:goodOffset y)
    (eq:countBelow x=countBelow y) : x=y := by
  by_cases l:x<y
  · have:=count_strict hx l;omega
  by_cases g:y<x
  · have:=count_strict hy g;omega
  omega
def cslot (s x:Nat) := if s%9=0 then countBelow x else x
def reachWidth (a b d:Nat) := d*b*((a+1)/b+1)
def capacity (span s w:Nat) := (span/w)*cslot s s + cslot s (min s (span%w))
private theorem slot_good {s x:Nat} (unit:s%9=0) (h:goodOffset x) : goodOffset (x%s) := by
  have dv : 9∣s := Nat.dvd_of_mod_eq_zero unit
  have eq:=Nat.mod_mod_of_dvd x dv
  simpa only [goodOffset,eq] using h
private theorem collision {xs:List Nat} (nd:xs.Nodup) (key:Nat→Nat) {n:Nat}
    (many:n<xs.length) (small:∀x∈xs,key x<n) : ∃ x∈xs, ∃ y∈xs, x<y ∧ key x=key y := by
  classical
  apply Classical.byContradiction
  intro none
  have nd' : (xs.map key).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    by_cases lt:x<y
    · exact none ⟨x,hx,y,hy,lt,eq⟩
    · exact none ⟨y,hy,x,hx,by omega,eq.symm⟩))
  have count:=nd'.length_le_of_subset (l₂:=List.range n) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    exact List.mem_range.mpr (small x hx))
  simp at count
  omega
private theorem slot_lt {s x y:Nat} (h : goodOffset x) (xy:x<y) :
    cslot s x < cslot s y := by
  unfold cslot
  split
  · exact count_strict h xy
  · exact xy
theorem short_pair {ok:Nat→Prop} {d a b span:Nat} {xs:List Nat}
    (frame:Frame ok 1 xs) (elig:∀x∈xs,permitted W x) (hd:0<d) (hb:0<b)
    (inside:∀x∈xs,x-W<span) (many:capacity span (d*b) (reachWidth a b d)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<W+span := by
  let s:=d*b
  let cells:=(a+1)/b+1
  let w:=s*cells
  let C:=cslot s s
  let key:=fun x:Nat=>((x-W)/w)*C+cslot s ((x-W)%s)
  have hs:0<s:=Nat.mul_pos hd hb
  have hc:0<cells:=Nat.zero_lt_succ _
  have hw:0<w:=Nat.mul_pos hs hc
  have Cpos:0<C:=by
    dsimp [C,cslot]
    split
    next h => cases he:broad <;> simp [countBelow,he] <;> omega
    next => exact hs
  have range (x) (hx:x∈xs) : W≤x ∧ x-W<span := by
    have z:=frame.bound x hx
    exact ⟨by simpa only [Nat.mul_one] using z.1,inside x hx⟩
  have go (x) (hx:x∈xs) : goodOffset (x-W) := elig x hx
  have sr (x) (hx:x∈xs) : cslot s ((x-W)%s)<C := by
    by_cases div:s%9=0
    · exact slot_lt (slot_good div (go x hx)) (Nat.mod_lt _ hs)
    · simp only [C,cslot,ite_eq_right div];exact Nat.mod_lt _ hs
  have cover (x) (hx:x∈xs) : key x<capacity span s w := by
    let z:=x-W
    have l:z<span:=(range x hx).2
    have rem:=sr x hx
    have le:z/w≤span/w:=Nat.div_le_div_right (show z≤span by omega)
    by_cases e:z/w=span/w
    · have zz:=Nat.mod_add_div z w
      have vv:=Nat.mod_add_div span w
      rw [e] at zz
      have lt:z%w<span%w:=by omega
      have dsw:s∣w:=⟨cells,rfl⟩
      have modEq:(z%w)%s=z%s:=Nat.mod_mod_of_dvd z dsw
      have modle:=Nat.mod_le (z%w) s
      rw [modEq] at modle
      have bound:z%s<min s (span%w):=Nat.lt_min.mpr ⟨Nat.mod_lt _ hs,by omega⟩
      have rest:cslot s (z%s)<cslot s (min s (span%w)):=by
        by_cases div:s%9=0
        · exact slot_lt (slot_good div (go x hx)) bound
        · simpa only [cslot,ite_eq_right div] using bound
      change (z/w)*C+cslot s (z%s)<(span/w)*C+_
      rw [e];omega
    · have lt:z/w+1≤span/w:=by omega
      have mm:=Nat.mul_le_mul_right C lt
      rw [Nat.succ_mul] at mm
      change (z/w)*C+cslot s (z%s)<(span/w)*C+_
      change cslot s (z%s)<C at rem
      omega
  obtain ⟨x,hx,y,hy,lt,same⟩:=collision frame.nodup key many cover
  let X:=x-W
  let Y:=y-W
  have xl:=range x hx
  have yl:=range y hy
  have xy:X<Y:=by dsimp [X,Y];omega
  have e:X/w*C+cslot s (X%s)=Y/w*C+cslot s (Y%s):=same
  have rx:=sr x hx
  have ry:=sr y hy
  change cslot s (X%s)<C at rx
  change cslot s (Y%s)<C at ry
  have modEq:cslot s (X%s)=cslot s (Y%s):=by
    have h:=congrArg (· % C) e
    simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt rx,Nat.mod_eq_of_lt ry] using h
  have divEq:X/w=Y/w:=by
    have eq:X/w*C=Y/w*C:=by omega
    exact Nat.eq_of_mul_eq_mul_right Cpos eq
  have sf:X%s=Y%s:=by
    by_cases div:s%9=0
    · exact recover (slot_good div (go x hx)) (slot_good div (go y hy))
        (by simpa only [cslot,ite_eq_left div] using modEq)
    · simpa only [cslot,ite_eq_right div] using modEq
  obtain ⟨j,jEq⟩:=Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sf.symm)
  have jp:0<j:=by
    by_cases z:j=0
    · simp [z] at jEq;omega
    · omega
  have xw:=Nat.mod_add_div X w
  have yw:=Nat.mod_add_div Y w
  rw [divEq] at xw
  have yr:=Nat.mod_lt Y hw
  have narrow:s*j<s*cells:=by change s*j<w;omega
  have limited:j<cells:=Nat.lt_of_mul_lt_mul_left narrow
  have jb:j*b≤a+1:=by
    have le:j≤(a+1)/b:=by dsimp [cells] at limited;omega
    exact (Nat.le_div_iff_mul_le hb).mp le
  have bpos:=Nat.mul_le_mul_left b (show 1≤j by omega)
  have sfj:d*(b*j)=Y-X:=by rw [jEq];simp [s,Nat.mul_assoc]
  have diff:y=x+d*(b*j):=by rw [sfj];dsimp [X,Y];omega
  have hy' : y∈xs.erase x := (List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,b*j,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x),
    diff,by simpa using bpos,by simpa [Nat.mul_comm] using jb,by
      have gapMin:b≤b*j:=by simpa using bpos
      have inc:=Nat.mul_le_mul_left d gapMin
      omega⟩
theorem wheel_pair {ok:Nat→Prop} {d a b span:Nat} {xs:List Nat}
    (frame:Frame ok 1 xs) (elig:∀x∈xs,permitted W x) (hd:0<d) (hb:0<b)
    (fit:b≤a+1) (inside:∀x∈xs,x-W<span) (many:min (capacity span (d*b) (reachWidth a b d)) (CyclicCapacity.bound span d a b)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<W+span := by
  by_cases old:capacity span (d*b) (reachWidth a b d)<xs.length
  · exact short_pair frame elig hd hb inside old
  have improved:CyclicCapacity.bound span d a b<xs.length:=by omega
  obtain ⟨x,hx,y,hy,g,e,lo,up⟩:=CyclicCapacity.pair frame.nodup hd hb fit
    (w:=W) (fun t ht=>⟨by simpa only [Nat.mul_one] using (frame.bound t ht).1,inside t ht⟩) improved
  have xlt:x<y:=by have :=Nat.mul_pos hd (show 0<g by omega);omega
  have ymin:=inside y hy
  have ylo:=((frame.bound y hy).1)
  simp only [Nat.mul_one] at ylo
  have cost:=Nat.mul_le_mul_left d lo
  have hy':y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,g,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x),e,lo,up,by omega⟩
private theorem cut_lengths (f:Nat→Bool) (ls:List Nat) : (ls.filter f).length+(ls.filter (fun x=> !f x)).length=ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih => cases h:f x <;> simp [List.filter,h] at * <;> omega
theorem clipped_pair {ok:Nat→Prop} {d a b span:Nat} {xs:List Nat}
    (frame:Frame ok 1 xs) (elig:∀x∈xs,permitted W x) (hd:0<d) (hb:0<b)
    (fit:b≤a+1) (hs:span≤V)
    (many:min (capacity span (d*b) (reachWidth a b d)) (CyclicCapacity.bound span d a b)+(countBelow V-countBelow span)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<W+span := by
  let lower:=xs.filter (fun x=>decide (x-W<span))
  let upper:=xs.filter (fun x=>!decide (x-W<span))
  have parts:lower.length+upper.length=xs.length:=by
    exact cut_lengths _ _
  have subL:lower⊆xs:=List.filter_sublist.subset
  have subH:upper⊆xs:=List.filter_sublist.subset
  have co (x) (hx:x∈upper) : countBelow span≤countBelow (x-W) ∧ countBelow (x-W)<countBelow V := by
    have base:=frame.bound x (subH hx)
    have e:=List.mem_filter.mp hx
    have ge:span≤x-W:=by simpa using e.2
    have ub:x-W<V:=by simp only [M,Nat.mul_one] at base;omega
    refine ⟨?_,count_strict (elig x (subH hx)) ub⟩
    cases he:broad <;> simp [countBelow,he] <;> omega
  let label:=fun x:Nat=>countBelow (x-W)-countBelow span
  have nd : (upper.map label).Nodup := List.pairwise_map.mpr
    (((List.filter_sublist (p:=fun x=>!decide (x-W<span))).nodup frame.nodup).imp_of_mem (by
      intro x y hx hy ne eq
      have cx:=co x hx
      have cy:=co y hy
      have xx:=frame.bound x (subH hx)
      have yy:=frame.bound y (subH hy)
      have ux:=elig x (subH hx)
      have uy:=elig y (subH hy)
      have rr:countBelow (x-W)=countBelow (y-W):=by dsimp [label] at eq;omega
      have same:=recover ux uy rr
      simp only [Nat.mul_one] at xx yy
      exact ne (by omega)))
  have nshort:=nd.length_le_of_subset (l₂:=List.range (countBelow V-countBelow span)) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    have z:=co x hx
    apply List.mem_range.mpr
    dsimp [label];omega)
  simp only [List.length_map,List.length_range] at nshort
  have fr:=frame.restrict subL (List.filter_sublist.nodup frame.nodup)
  obtain ⟨x,y,g,tail,order,eq,lo,up,cost⟩:=wheel_pair (a:=a) (span:=span) fr
    (fun x hx=>elig x (subL hx)) hd hb fit (fun x hx=>of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
  have xh:=subL (order.symm.subset (List.mem_cons_self (a:=x) (l:=y::tail)))
  have yh:=subL (order.symm.subset (show y∈x::y::tail by simp))
  have separate:x<y:=by have nz:=Nat.mul_pos hd (show 0<g by omega);omega
  have hy' : y∈xs.erase x := (List.mem_erase_of_ne (by omega)).mpr yh
  exact ⟨x,y,g,_,(List.perm_cons_erase xh).trans ((List.perm_cons_erase hy').cons x),eq,lo,up,cost⟩
def endWidth : List (Nat×Nat)→Nat→Nat
  | [],a=>a
  | (b,_)::tail,a=>endWidth tail (a+b)
def cutTrip (d : Nat) : List (Nat×Nat)→Nat→Nat→Bool
  | [],a,used=>decide (ModTerminal.ready M d a (H-2*Seeds-used))
  | (b,u)::tail,a,used=>decide (0<b ∧ b≤a+1 ∧ u≤V ∧ min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+(countBelow V-countBelow u)+used<H-2*Seeds) &&
    cutTrip d tail (a+b) (used+2)
def tripCost (d:Nat) : List (Nat×Nat) → Nat
  | []=>0
  | (b,u)::tail=> (W+u-d*b-1)+tripCost d tail
end TargetSums.S6733.Grid
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.S6733.Grid
open TargetSums.S6733.PackedPairs
def guaranteed [Setting] [Policy] (l:Nat) := if broad then l*W+triangle l else Nine.packed W 0 l
def fiveRemaining [Setting] [Policy] (d t : Nat) := H-2*Seeds-(d-1)-2*t
end TargetSums.S6733.Grid
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.GridEven
open TargetSums.S6733.PackedPairs Grid
variable [cfg:Setting] [pol:Grid.Policy]
abbrev EW [c:Setting] := 6*c.offset
abbrev EV [c:Setting] := 9*c.k
abbrev EM [Setting] := EW+EV
def EAllowed (w x:Nat) : Prop := broad=true ∨ 0<(x-w)%9
structure EFrame (ok : Nat → Prop) (u : Nat) (xs : List Nat) : Prop where
  nodup : xs.Nodup
  good : ∀ x∈xs, ok x
  bound : ∀ x∈xs, EW*u≤x ∧ x<EM*u
theorem EFrame.restrict {ok : Nat → Prop} {u : Nat} {xs ys : List Nat}
    (f : EFrame ok u xs) (sub : ys⊆xs) (nd : ys.Nodup) : EFrame ok u ys :=
  ⟨nd,fun x hx=>f.good x (sub hx),fun x hx=>f.bound x (sub hx)⟩
def countBelow (x:Nat) := if broad then x else 8*(x/9)+(x%9-1)
def goodOffset (x:Nat) : Prop := broad=true ∨ 0<x%9
private theorem count_strict {x y:Nat} (h:goodOffset x) (lt:x<y) : countBelow x < countBelow y := by
  cases he:broad <;> simp [countBelow,goodOffset,he] at * <;> omega
private theorem recover {x y:Nat} (hx:goodOffset x) (hy:goodOffset y)
    (eq:countBelow x=countBelow y) : x=y := by
  by_cases l:x<y
  · have:=count_strict hx l;omega
  by_cases g:y<x
  · have:=count_strict hy g;omega
  omega
def cslot (s x:Nat) := if s%9=0 then countBelow x else x
def reachWidth (a b d:Nat) := d*b*((a+1)/b+1)
def capacity (span s w:Nat) := (span/w)*cslot s s + cslot s (min s (span%w))
private theorem slot_good {s x:Nat} (unit:s%9=0) (h:goodOffset x) : goodOffset (x%s) := by
  have dv : 9∣s := Nat.dvd_of_mod_eq_zero unit
  have eq:=Nat.mod_mod_of_dvd x dv
  simpa only [goodOffset,eq] using h
private theorem collision {xs:List Nat} (nd:xs.Nodup) (key:Nat→Nat) {n:Nat}
    (many:n<xs.length) (small:∀x∈xs,key x<n) : ∃ x∈xs, ∃ y∈xs, x<y ∧ key x=key y := by
  classical
  apply Classical.byContradiction
  intro none
  have nd' : (xs.map key).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    by_cases lt:x<y
    · exact none ⟨x,hx,y,hy,lt,eq⟩
    · exact none ⟨y,hy,x,hx,by omega,eq.symm⟩))
  have count:=nd'.length_le_of_subset (l₂:=List.range n) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    exact List.mem_range.mpr (small x hx))
  simp at count
  omega
private theorem slot_lt {s x y:Nat} (h : goodOffset x) (xy:x<y) :
    cslot s x < cslot s y := by
  unfold cslot
  split
  · exact count_strict h xy
  · exact xy
theorem short_pair {ok:Nat→Prop} {d a b span:Nat} {xs:List Nat}
    (frame:EFrame ok 1 xs) (elig:∀x∈xs,EAllowed EW x) (hd:0<d) (hb:0<b)
    (inside:∀x∈xs,x-EW<span) (many:capacity span (d*b) (reachWidth a b d)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<EW+span := by
  let s:=d*b
  let cells:=(a+1)/b+1
  let w:=s*cells
  let C:=cslot s s
  let key:=fun x:Nat=>((x-EW)/w)*C+cslot s ((x-EW)%s)
  have hs:0<s:=Nat.mul_pos hd hb
  have hc:0<cells:=Nat.zero_lt_succ _
  have hw:0<w:=Nat.mul_pos hs hc
  have Cpos:0<C:=by
    dsimp [C,cslot]
    split
    next h => cases he:broad <;> simp [countBelow,he] <;> omega
    next => exact hs
  have range (x) (hx:x∈xs) : EW≤x ∧ x-EW<span := by
    have z:=frame.bound x hx
    exact ⟨by simpa only [Nat.mul_one] using z.1,inside x hx⟩
  have go (x) (hx:x∈xs) : goodOffset (x-EW) := elig x hx
  have sr (x) (hx:x∈xs) : cslot s ((x-EW)%s)<C := by
    by_cases div:s%9=0
    · exact slot_lt (slot_good div (go x hx)) (Nat.mod_lt _ hs)
    · simp only [C,cslot,ite_eq_right div];exact Nat.mod_lt _ hs
  have cover (x) (hx:x∈xs) : key x<capacity span s w := by
    let z:=x-EW
    have l:z<span:=(range x hx).2
    have rem:=sr x hx
    have le:z/w≤span/w:=Nat.div_le_div_right (show z≤span by omega)
    by_cases e:z/w=span/w
    · have zz:=Nat.mod_add_div z w
      have vv:=Nat.mod_add_div span w
      rw [e] at zz
      have lt:z%w<span%w:=by omega
      have dsw:s∣w:=⟨cells,rfl⟩
      have modEq:(z%w)%s=z%s:=Nat.mod_mod_of_dvd z dsw
      have modle:=Nat.mod_le (z%w) s
      rw [modEq] at modle
      have bound:z%s<min s (span%w):=Nat.lt_min.mpr ⟨Nat.mod_lt _ hs,by omega⟩
      have rest:cslot s (z%s)<cslot s (min s (span%w)):=by
        by_cases div:s%9=0
        · exact slot_lt (slot_good div (go x hx)) bound
        · simpa only [cslot,ite_eq_right div] using bound
      change (z/w)*C+cslot s (z%s)<(span/w)*C+_
      rw [e];omega
    · have lt:z/w+1≤span/w:=by omega
      have mm:=Nat.mul_le_mul_right C lt
      rw [Nat.succ_mul] at mm
      change (z/w)*C+cslot s (z%s)<(span/w)*C+_
      change cslot s (z%s)<C at rem
      omega
  obtain ⟨x,hx,y,hy,lt,same⟩:=collision frame.nodup key many cover
  let X:=x-EW
  let Y:=y-EW
  have xl:=range x hx
  have yl:=range y hy
  have xy:X<Y:=by dsimp [X,Y];omega
  have e:X/w*C+cslot s (X%s)=Y/w*C+cslot s (Y%s):=same
  have rx:=sr x hx
  have ry:=sr y hy
  change cslot s (X%s)<C at rx
  change cslot s (Y%s)<C at ry
  have modEq:cslot s (X%s)=cslot s (Y%s):=by
    have h:=congrArg (· % C) e
    simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt rx,Nat.mod_eq_of_lt ry] using h
  have divEq:X/w=Y/w:=by
    have eq:X/w*C=Y/w*C:=by omega
    exact Nat.eq_of_mul_eq_mul_right Cpos eq
  have sf:X%s=Y%s:=by
    by_cases div:s%9=0
    · exact recover (slot_good div (go x hx)) (slot_good div (go y hy))
        (by simpa only [cslot,ite_eq_left div] using modEq)
    · simpa only [cslot,ite_eq_right div] using modEq
  obtain ⟨j,jEq⟩:=Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sf.symm)
  have jp:0<j:=by
    by_cases z:j=0
    · simp [z] at jEq;omega
    · omega
  have xw:=Nat.mod_add_div X w
  have yw:=Nat.mod_add_div Y w
  rw [divEq] at xw
  have yr:=Nat.mod_lt Y hw
  have narrow:s*j<s*cells:=by change s*j<w;omega
  have limited:j<cells:=Nat.lt_of_mul_lt_mul_left narrow
  have jb:j*b≤a+1:=by
    have le:j≤(a+1)/b:=by dsimp [cells] at limited;omega
    exact (Nat.le_div_iff_mul_le hb).mp le
  have bpos:=Nat.mul_le_mul_left b (show 1≤j by omega)
  have sfj:d*(b*j)=Y-X:=by rw [jEq];simp [s,Nat.mul_assoc]
  have diff:y=x+d*(b*j):=by rw [sfj];dsimp [X,Y];omega
  have hy' : y∈xs.erase x := (List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,b*j,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x),
    diff,by simpa using bpos,by simpa [Nat.mul_comm] using jb,by
      have gapMin:b≤b*j:=by simpa using bpos
      have inc:=Nat.mul_le_mul_left d gapMin
      omega⟩
theorem wheel_pair {ok:Nat→Prop} {d a b span:Nat} {xs:List Nat}
    (frame:EFrame ok 1 xs) (elig:∀x∈xs,EAllowed EW x) (hd:0<d) (hb:0<b)
    (fit:b≤a+1) (inside:∀x∈xs,x-EW<span) (many:min (capacity span (d*b) (reachWidth a b d)) (CyclicCapacity.bound span d a b)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<EW+span := by
  by_cases old:capacity span (d*b) (reachWidth a b d)<xs.length
  · exact short_pair frame elig hd hb inside old
  have improved:CyclicCapacity.bound span d a b<xs.length:=by omega
  obtain ⟨x,hx,y,hy,g,e,lo,up⟩:=CyclicCapacity.pair frame.nodup hd hb fit
    (w:=EW) (fun t ht=>⟨by simpa only [Nat.mul_one] using (frame.bound t ht).1,inside t ht⟩) improved
  have xlt:x<y:=by have :=Nat.mul_pos hd (show 0<g by omega);omega
  have ymin:=inside y hy
  have ylo:=((frame.bound y hy).1)
  simp only [Nat.mul_one] at ylo
  have cost:=Nat.mul_le_mul_left d lo
  have hy':y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,g,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x),e,lo,up,by omega⟩
private theorem cut_lengths (f:Nat→Bool) (ls:List Nat) : (ls.filter f).length+(ls.filter (fun x=> !f x)).length=ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih => cases h:f x <;> simp [List.filter,h] at * <;> omega
theorem clipped_pair {ok:Nat→Prop} {d a b span:Nat} {xs:List Nat}
    (frame:EFrame ok 1 xs) (elig:∀x∈xs,EAllowed EW x) (hd:0<d) (hb:0<b)
    (fit:b≤a+1) (hs:span≤EV)
    (many:min (capacity span (d*b) (reachWidth a b d)) (CyclicCapacity.bound span d a b)+(countBelow EV-countBelow span)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<EW+span := by
  let lower:=xs.filter (fun x=>decide (x-EW<span))
  let upper:=xs.filter (fun x=>!decide (x-EW<span))
  have parts:lower.length+upper.length=xs.length:=by
    exact cut_lengths _ _
  have subL:lower⊆xs:=List.filter_sublist.subset
  have subH:upper⊆xs:=List.filter_sublist.subset
  have co (x) (hx:x∈upper) : countBelow span≤countBelow (x-EW) ∧ countBelow (x-EW)<countBelow EV := by
    have base:=frame.bound x (subH hx)
    have e:=List.mem_filter.mp hx
    have ge:span≤x-EW:=by simpa using e.2
    have ub:x-EW<EV:=by simp only [EM,Nat.mul_one] at base;omega
    refine ⟨?_,count_strict (elig x (subH hx)) ub⟩
    cases he:broad <;> simp [countBelow,he] <;> omega
  let label:=fun x:Nat=>countBelow (x-EW)-countBelow span
  have nd : (upper.map label).Nodup := List.pairwise_map.mpr
    (((List.filter_sublist (p:=fun x=>!decide (x-EW<span))).nodup frame.nodup).imp_of_mem (by
      intro x y hx hy ne eq
      have cx:=co x hx
      have cy:=co y hy
      have xx:=frame.bound x (subH hx)
      have yy:=frame.bound y (subH hy)
      have ux:=elig x (subH hx)
      have uy:=elig y (subH hy)
      have rr:countBelow (x-EW)=countBelow (y-EW):=by dsimp [label] at eq;omega
      have same:=recover ux uy rr
      simp only [Nat.mul_one] at xx yy
      exact ne (by omega)))
  have nshort:=nd.length_le_of_subset (l₂:=List.range (countBelow EV-countBelow span)) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    have z:=co x hx
    apply List.mem_range.mpr
    dsimp [label];omega)
  simp only [List.length_map,List.length_range] at nshort
  have fr:=frame.restrict subL (List.filter_sublist.nodup frame.nodup)
  obtain ⟨x,y,g,tail,order,eq,lo,up,cost⟩:=wheel_pair (a:=a) (span:=span) fr
    (fun x hx=>elig x (subL hx)) hd hb fit (fun x hx=>of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
  have xh:=subL (order.symm.subset (List.mem_cons_self (a:=x) (l:=y::tail)))
  have yh:=subL (order.symm.subset (show y∈x::y::tail by simp))
  have separate:x<y:=by have nz:=Nat.mul_pos hd (show 0<g by omega);omega
  have hy' : y∈xs.erase x := (List.mem_erase_of_ne (by omega)).mpr yh
  exact ⟨x,y,g,_,(List.perm_cons_erase xh).trans ((List.perm_cons_erase hy').cons x),eq,lo,up,cost⟩
def cutTrip (d : Nat) : List (Nat×Nat)→Nat→Nat→Bool
  | [],a,_=>decide (EM≤a)
  | (b,u)::tail,a,used=>decide (0<b ∧ b≤a+1 ∧ u≤EV ∧ min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+(countBelow EV-countBelow u)+used<H) &&
    cutTrip d tail (a+b) (used+2)
def tripCost (d:Nat) : List (Nat×Nat) → Nat
  | []=>0
  | (b,u)::tail=> (EW+u-d*b-1)+tripCost d tail
theorem run_cut {ok:Nat→Prop} {d:Nat} (hd:0<d) (schedule:List (Nat×Nat))
    (a spent:Nat) {base:Nat} {xs:List Nat} (checked:cutTrip d schedule a spent=true)
    (frame:EFrame ok 1 xs) (eligible:∀ x∈xs,EAllowed EW x)
    (room:H≤xs.length+spent) (p:Prog ok xs base d a) :
    ∃ ys top, EFrame ok 1 ys ∧ ys.length+2*schedule.length=xs.length ∧
      base+schedule.length*EW≤top ∧ top≤base+tripCost d schedule ∧
      Prog ok ys top d EM ∧ Trace xs ys schedule.length base top := by
  induction schedule generalizing a base xs spent with
  | nil =>
    have h:EM≤a:=of_decide_eq_true checked
    exact ⟨xs,base,frame,by simp,by simp,by simp [tripCost],(fun i hi=>p i (by omega)),trace_start frame.nodup base⟩
  | cons pair tail ih =>
    obtain ⟨b,u⟩:=pair
    obtain ⟨yes,more⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨bp,bFit,uBound,fit⟩:=of_decide_eq_true yes
    obtain ⟨x,y,g,rest,pm,eq,floor,over,price⟩:=clipped_pair (a:=a) (span:=u) frame eligible hd bp bFit uBound (by omega)
    have sz:=pm.length_eq
    simp only [List.length_cons] at sz
    have sx:=pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::rest))
    have sy:=pm.symm.subset (show y∈x::y::rest by simp)
    have sub:rest⊆xs:=fun z hz=>pm.symm.subset (by simp [hz])
    have fr:=frame.restrict sub (List.nodup_cons.mp (List.nodup_cons.mp (pm.nodup_iff.mp frame.nodup)).2).2
    have pr:=grow_pair pm frame.nodup (frame.good x sx) (frame.good y sy) eq over p
    obtain ⟨ys,top,ff,len,lo,hi,prog,trace⟩:=ih (a+b) (spent+2) more fr
      (fun z hz=>eligible z (sub hz)) (by omega) (base:=base+x) (fun i h=>pr i (by omega))
    have bound:=frame.bound x sx
    simp only [Nat.mul_one] at bound
    simp only [List.length_cons,tripCost]
    refine ⟨ys,top,ff,by omega,?_,?_,prog,trace_step pm frame.nodup trace⟩
    · rw [Nat.succ_mul];omega
    · omega
end TargetSums.S6733.GridEven
set_option maxHeartbeats 4000000
namespace TargetSums.S6733.GridEven
open TargetSums.S6733.PackedPairs Grid
variable [cfg:Setting] [pol:Policy]
private theorem twice_sum (xs:List Nat) : (xs.map (2*·)).sum=2*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem even_band {lo hi n:Nat} (nlo:lo≤n) (nhi:n≤hi)
    (route:List (Nat×Nat)) (check:cutTrip 1 route 0 0=true)
    (lower:4*tripCost 1 route≤lo)
    (upper:let l:=H-route.length
           hi≤2*(l*EW+triangle l+EM))
    {c:Nat→Fin 3} {k:Fin 3} {all:List Nat} (stock:Grid.Stocked n c k all)
    (even:∀x∈all,x%2=0) {o:Nat} (reserve:(o=0 ∧ n%2=0) ∨ (n%2=1 ∧ o%2=1 ∧ 2*o<n ∧ c o=k)) :
    Represented n c := by
  let vals:=all.map (·/2)
  let ok:=fun v:Nat=>0<2*v ∧ 2*v<n ∧ c (2*v)=k
  have small (v) (hv:v∈vals) : ok v ∧ EW≤v ∧ v<EM ∧ EAllowed EW v := by
    obtain ⟨x,hx,eq⟩:=List.mem_map.mp hv
    subst v
    have par:=even x hx
    have info:=stock.2.2 x hx
    have dbl:2*(x/2)=x:=by omega
    refine ⟨by simpa only [ok,dbl] using info.1,?_⟩
    have low:=info.2.1
    have high:=info.2.2.1
    have good:=info.2.2.2
    change broad=true ∨ 0<(x-W)%9 at good
    change EW≤x/2 ∧ x/2<EM ∧ (broad=true ∨ 0<(x/2-EW)%9)
    dsimp [EW,EM,EV,W,M,V,K] at *
    rcases good with wide|restricted
    · exact ⟨by omega,by omega,Or.inl wide⟩
    · exact ⟨by omega,by omega,Or.inr (by omega)⟩
  have un:vals.Nodup:=List.pairwise_map.mpr (stock.2.1.imp_of_mem (by
    intro x y hx hy ne eq
    have p:=even x hx
    have q:=even y hy
    exact ne (by omega)))
  have fr:EFrame ok 1 vals:=⟨un,fun x hx=>(small x hx).1,by
    intro x hx
    simpa only [Nat.mul_one] using And.intro (small x hx).2.1 (small x hx).2.2.1⟩
  have count:H≤vals.length:=by simpa [vals] using stock.1
  have start:Prog ok vals 0 1 0:=by
    intro i h;have z:i=0:=by omega
    simpa [z] using zeroMade ok vals
  obtain ⟨ys,top,fy,sz,_,cost,prog,saved,len,sum,clean,sub⟩:=run_cut (d:=1) (by decide) route 0 0 check fr
    (fun x hx=>(small x hx).2.2.2) (by omega) start
  have interval : ∀ z,top≤z → z≤top+EM → Made ok ys z:=by
    intro z a b
    have h:=prog (z-top) (by omega)
    simp only [Nat.one_mul] at h
    exact (show top+(z-top)=z by omega) ▸ h
  have total:=absorb (show top+EM≤top+EM from Nat.le_refl _) fy.nodup
    (fun x hx=>⟨fy.good x hx,by have z:=fy.bound x hx;simp only [Nat.mul_one] at z;omega⟩) interval
  let L:=H-route.length
  have size:L≤(saved++ys).length:=by dsimp [L];rw [List.length_append,len];omega
  have mass:=distinct_weight (w:=EW) clean (fun x hx=>(small x (sub hx)).2.1)
  have wgt:=Nat.mul_le_mul_right EW size
  have tri:=triangle_mono size
  rw [List.sum_append] at mass
  simp only [Nat.zero_add] at sum cost
  let q:=(n-o)/2
  have eq:2*q+o=n:=by dsimp [q];rcases reserve with h|h <;> omega
  have oSmall:2*o≤n:=by rcases reserve with h|h <;> omega
  have u:hi≤2*(L*EW+triangle L+EM):=upper
  obtain ⟨xs,du,goods,sumxs⟩:=total q (by omega) (by omega)
  have clean2:(xs.map (2*·)).Nodup:=List.pairwise_map.mpr (du.imp (by intro x y ne eq;exact ne (by omega)))
  rcases reserve with absent|real
  · apply made_represents (k:=k)
    refine ⟨xs.map (2*·),clean2,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact ⟨(goods x hx).1,by simp⟩
    · rw [twice_sum,sumxs];omega
  · have fresh:o∉xs.map (2*·):=by
      intro yes;obtain ⟨x,hx,e⟩:=List.mem_map.mp yes
      omega
    apply made_represents (k:=k)
    refine ⟨o::xs.map (2*·),List.nodup_cons.mpr ⟨fresh,clean2⟩,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with e|h
      · subst y
        exact ⟨⟨by omega,by omega,real.2.2.2⟩,by simp⟩
      · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
        exact ⟨(goods x hx).1,by simp⟩
    · rw [List.sum_cons,twice_sum,sumxs];omega
end TargetSums.S6733.GridEven
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace TargetSums.S6733.Grid
open TargetSums.S6733.PackedPairs
end TargetSums.S6733.Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace TargetSums.S6733.Sliding
def block (f:Nat→Nat) (s:Nat) : Nat → List Nat
  | 0=>[]
  | k+1=>f s :: block f (s+1) k
private theorem mem_block {f:Nat→Nat} {x s k:Nat} (hx:x∈block f s k) :
    ∃ i, s≤i ∧ i<s+k ∧ f i=x := by
  induction k generalizing s with
  | zero=>simp [block] at hx
  | succ k ih=>
    rcases List.mem_cons.mp hx with eq|hit
    · exact ⟨s,by omega,by omega,eq.symm⟩
    · obtain ⟨j,b,e,z⟩:=ih hit
      exact ⟨j,by omega,by omega,z⟩
private theorem at_block (f:Nat→Nat) {s i k:Nat} (l:s≤i) (h:i<s+k) : f i ∈ block f s k := by
  induction k generalizing s with
  | zero=>omega
  | succ k ih=>
    by_cases e:s=i
    · subst i;exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (s:=s+1) (by omega) (by omega))
private theorem clean_block {f:Nat→Nat} {m:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (s k:Nat) (room:s+k≤m) : (block f s k).Nodup := by
  induction k generalizing s with
  | zero=>simp [block]
  | succ k ih=>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (s+1) (by omega)⟩
    intro mem
    obtain ⟨j,lower,upper,same⟩:=mem_block mem
    have := inc s j (by omega) (by omega)
    omega
theorem block_last (f:Nat→Nat) (s k:Nat) : block f s (k+1)=block f s k++[f (s+k)] := by
  induction k generalizing s with
  | zero=>simp [block]
  | succ k ih=>
    change f s::block f (s+1) (k+1)=f s::(block f (s+1) k++[f (s+(k+1))])
    rw [ih]
    rw [show s+1+k=s+(k+1) by omega]
private theorem bridge {P:Nat→Prop} {a:Nat} (f:Nat→Nat) (s k:Nat)
    (one:∀ i, s≤i→i≤s+k→∀ v,f i≤v→v≤f i+a→P v)
    (step:∀ i,s≤i→i<s+k→f (i+1)≤f i+a+1) :
    ∀ v,f s≤v→v≤f (s+k)+a→P v := by
  induction k with
  | zero=>simpa using one s (by omega) (by omega)
  | succ k ih=>
    intro v low high
    by_cases first:v≤f (s+k)+a
    · exact ih (fun i l h=>one i l (by omega)) (fun i l h=>step i l (by omega)) v low first
    · have z:=step (s+k) (by omega) (by omega)
      exact one (s+k.succ) (by omega) (by omega) v (by simpa [Nat.add_assoc] using (show f (s+k+1)≤v by omega)) high
def Covered (f:Nat→Nat) (m a v:Nat) : Prop :=
  ∃ l:List Nat, l.Nodup ∧ (∀ x∈l, ∃ i,i<m ∧ f i=x) ∧ l.sum≤v ∧ v≤l.sum+a
private theorem slide_one {f:Nat→Nat} {m a:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (gap:∀ i,i+1<m→f (i+1)≤f i+a+1)
    (s k:Nat) (room:s+k<m) :
    ∀ v,(block f s k).sum≤v→v≤(block f (s+1) k).sum+a→Covered f m a v := by
  let row:=block f s (k+1)
  have nd:row.Nodup:=clean_block inc s (k+1) (by omega)
  have len_sum (j:Nat) (l:s≤j) (h:j≤s+k): (row.erase (f j)).sum+f j=row.sum := by
    have mem:f j∈row:=at_block f l (by omega)
    have eq:=(List.perm_cons_erase mem).sum_nat
    simp only [List.sum_cons] at eq
    omega
  have last:row.sum=(block f s k).sum+f (s+k):=by simp [row,block_last f s k]
  have fst:row.sum=f s+(block f (s+1) k).sum:=rfl
  let pos:=fun i:Nat=>(row.erase (f (s+(k-i)))).sum
  have cert (i:Nat) (hi:i≤k) (v:Nat) (lv:pos i≤v) (uv:v≤pos i+a):Covered f m a v:=by
    refine ⟨_,nd.erase _,?_,lv,uv⟩
    intro x hx
    obtain ⟨j,_,b,e⟩:=mem_block (List.mem_of_mem_erase hx)
    exact ⟨j,by omega,e⟩
  have step (i:Nat) (_:0≤i) (hi:i<0+k):pos (i+1)≤pos i+a+1:=by
    let j:=s+(k-(i+1))
    have ej:s+(k-i)=j+1:=by dsimp [j];omega
    have g:=gap j (by dsimp [j];omega)
    have left:=len_sum (j+1) (by dsimp [j];omega) (by dsimp [j];omega)
    have right:=len_sum j (by dsimp [j];omega) (by dsimp [j];omega)
    change (row.erase (f j)).sum≤(row.erase (f (s+(k-i)))).sum+a+1
    rw [ej];omega
  intro v lo hi
  apply bridge pos 0 k (fun i _ h=>cert i (by omega)) step v
  · have := len_sum (s+k) (by omega) (by omega)
    simp only [pos,Nat.sub_zero];omega
  · have := len_sum s (by omega) (by omega)
    simp only [pos,Nat.zero_add,Nat.sub_self,Nat.add_zero];omega
theorem fixed_cardinality {f:Nat→Nat} {m a:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (gap:∀ i,i+1<m→f (i+1)≤f i+a+1)
    (k:Nat) (size:k≤m) :
    ∀ v,(block f 0 k).sum≤v→v≤(block f (m-k) k).sum+a→Covered f m a v := by
  have upto (s:Nat) (limit:s+k≤m) : ∀ v,(block f 0 k).sum≤v→v≤(block f s k).sum+a→Covered f m a v:=by
    induction s with
    | zero=>
      intro v lo hi
      refine ⟨block f 0 k,clean_block inc _ _ limit,?_,lo,hi⟩
      intro x hx
      obtain ⟨i,_,h,e⟩:=mem_block hx
      exact ⟨i,by omega,e⟩
    | succ s ih=>
      intro v lo hi
      by_cases before:v≤(block f s k).sum+a
      · exact ih (by omega) v lo before
      · exact slide_one inc gap s k (by omega) v (by omega) hi
  exact upto (m-k) (by omega)
end TargetSums.S6733.Sliding
set_option maxHeartbeats 2000000
namespace TargetSums.S6733.Sliding
def ramp (s k:Nat) : Nat := (block id s k).sum
theorem apart {f:Nat→Nat} {m:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (s t:Nat) (lt:s+t<m): f s+t≤f (s+t) := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have h:=ih (by omega)
    have g:=inc (s+t) (s+(t+1)) (by omega) lt
    omega
private theorem shift_sum {f:Nat→Nat} {m:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (s t k:Nat) (room:s+t+k≤m):
    (block f s k).sum+k*t≤(block f (s+t) k).sum := by
  induction k generalizing s with
  | zero=>simp [block]
  | succ k ih=>
    have h:=ih (s+1) (by omega)
    have item:=apart inc s t (by omega)
    rw [show s+1+t=s+t+1 by omega] at h
    simp only [block,List.sum_cons,Nat.succ_mul];omega
private theorem sum_bounds {f:Nat→Nat} {m b c:Nat} (h:∀i,i<m→b+i≤f i ∧ f i≤c+i)
    (s k:Nat) (room:s+k≤m) :
    k*b+ramp s k≤(block f s k).sum ∧ (block f s k).sum≤k*c+ramp s k := by
  induction k generalizing s with
  | zero=>simp [block,ramp]
  | succ k ih=>
    have prior:=ih (s+1) (by omega)
    have hh:=h s (by omega)
    simp only [ramp,block,List.sum_cons,Nat.succ_mul,id_eq] at prior ⊢
    omega
private theorem parabola {k j m:Nat} (lo:k≤j) (hi:j+k≤m) : k*(m-k)≤j*(m-j) := by
  let v:=m-j-k
  have e:m-k=j+v:=by dsimp [v];omega
  have b:m-j=k+v:=by dsimp [v];omega
  rw [e,b,Nat.mul_add,Nat.mul_add,Nat.mul_comm k j]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right v lo) _
theorem dense_window {f:Nat→Nat} {m M a k:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (bounds:∀i,i<m→a+2≤f i ∧ f i<M)
    (gapBound:M≤2*a+m+2) (half:2*k≤m) (touch:M≤a+k*(m-k)):
    ∀ v,k*(M-m)+ramp 0 k≤v→v≤a+(m-k)*(a+2)+ramp k (m-k)→Covered f m a v := by
  by_cases empty:m=0
  · subst m
    have ek:k=0:=by omega
    subst k
    simp only [ramp,block,List.sum_nil,Nat.zero_mul,Nat.zero_sub,Nat.add_zero] at *
    intro v _ upper
    exact ⟨[],by simp,by simp,by simp,by simpa using upper⟩
  have info (i:Nat) (hi:i<m) : a+2+i≤f i ∧ f i≤(M-m)+i := by
    have base:=(bounds 0 (by omega)).1
    have low:=apart inc 0 i (by omega)
    have e:i+(m-1-i)=m-1:=by omega
    have tail:=apart inc i (m-1-i) (by omega)
    rw [e] at tail
    have high:=(bounds (m-1) (by omega)).2
    simp only [Nat.zero_add] at low
    omega
  have gaps (i:Nat) (hi:i+1<m):f (i+1)≤f i+a+1:=by
    have left:=(info i (by omega)).1
    have right:=(info (i+1) hi).2
    have dw:=((info 0 (by omega)).1)
    have tail:=apart inc 0 (m-1) (by omega)
    have last:=(bounds (m-1) (by omega)).2
    simp only [Nat.zero_add] at tail
    omega
  have intervals (j:Nat) (start:k≤j) (stop:j+k≤m):
      ∀v,(block f 0 k).sum≤v→v≤(block f (m-j) j).sum+a→Covered f m a v:=by
    induction j with
    | zero=>
      have eq:k=0:=by omega
      subst k
      exact fixed_cardinality inc gaps 0 (by omega)
    | succ j ih=>
      by_cases same:k=j+1
      · subst k;exact fixed_cardinality inc gaps _ (by omega)
      have last:=shift_sum inc 0 (m-j) j (by omega)
      simp only [Nat.zero_add] at last
      have covers:=parabola (k:=k) (j:=j) (m:=m) (by omega) (by omega)
      have next:(block f 0 (j+1)).sum=(block f 0 j).sum+f j:=by simp [block_last f 0 j]
      have upper:=(bounds j (by omega)).2
      intro v low high
      by_cases previous:v≤(block f (m-j) j).sum+a
      · exact ih (by omega) (by omega) v low previous
      · exact fixed_cardinality inc gaps (j+1) (by omega) v (by omega) high
  have low:=(sum_bounds info 0 k (by omega)).2
  have high:=(sum_bounds info k (m-k) (by omega)).1
  have e:m-(m-k)=k:=by omega
  intro v lv uv
  apply intervals (m-k) (by omega) (by omega) v (by omega)
  rw [e];omega
end TargetSums.S6733.Sliding
set_option maxHeartbeats 3500000
namespace TargetSums.S6733.Sliding
open PackedPairs
def pickK (M a m:Nat):Nat :=
  ((List.range 12).find? (fun k=>decide (0<k ∧ 2*k≤m ∧ M≤a+k*(m-k)))).getD (m+1)
def Stop (M w a l extra hi:Nat):Prop:=∀u:Fin (l+1),
    let z:=a+u.val*w
    let m:=l-u.val
    let k:=pickK M z m
    M≤z+m+1 ∨ M≤2*z+m+2 ∧ 2*k≤m ∧ M≤z+k*(m-k) ∧
        k*(M-m)+ramp 0 k≤extra ∧ hi≤z+(m-k)*(z+2)+ramp k (m-k)
instance (M w a l extra hi:Nat):Decidable (Stop M w a l extra hi):=by unfold Stop;infer_instance
private theorem add_one {ok:Nat→Prop} {x b a:Nat} {ys:List Nat}
    (nodup:(x::ys).Nodup) (good:ok x) (small:x≤a+1) (p:Prog ok (x::ys) b 1 a):
    Prog ok ys b 1 (a+x) := by
  have valid:∀v∈[x],ok v:=by simpa using good
  intro j le
  by_cases h:j≤a
  · have z:=add_selected (p j h) (p:=[x]) nodup (List.nil_sublist _) valid
    simpa using z
  · have z:=add_selected (p (j-x) (by omega)) (p:=[x]) nodup (List.Sublist.refl [x]) valid
    simp only [Nat.one_mul,List.sum_cons,List.sum_nil,Nat.add_zero] at z ⊢
    exact (show b+(j-x)+x=b+j by omega) ▸ z
theorem finish {ok:Nat→Prop} {M w a l extra hi top n:Nat} (checks:Stop M w a l extra hi)
    (low:top+extra≤n) (high:n≤hi) (ys:List Nat) (size:ys.length=l) (nd:ys.Nodup)
    (bounds:∀ x∈ys,ok x ∧ w≤x ∧ x<M) (cap:n≤top+a+ys.sum) (p:Prog ok ys top 1 a):
    Made ok [] n := by
  let cmp:=fun x y:Nat=>decide (x≤y)
  let sorted:=ys.mergeSort cmp
  have perm:sorted.Perm ys:=List.mergeSort_perm ys cmp
  have order:sorted.Pairwise (·≤·):=by
    simpa [sorted,cmp] using List.pairwise_mergeSort (le:=cmp)
      (by intro b c d h g;simpa [cmp] using Nat.le_trans (by simpa [cmp] using h) (by simpa [cmp] using g))
      (by intro b c;simp [cmp];omega) ys
  have clean:=perm.nodup_iff.mpr nd
  have strict:sorted.Pairwise (·<·):=(order.and clean).imp (fun h=>Nat.lt_of_le_of_ne h.1 h.2)
  have go (xs:List Nat) (used width:Nat) (done:used+xs.length=l) (wide:a+used*w≤width)
      (ord:xs.Pairwise (·<·)) (un:xs.Nodup) (good:∀x∈xs,ok x ∧ w≤x ∧ x<M)
      (enough:n≤top+width+xs.sum) (pr:Prog ok xs top 1 width) : Made ok [] n:=by
    induction xs generalizing used width with
    | nil=>
      have left:=pr (n-top) (by simp only [List.sum_nil,Nat.add_zero] at enough;omega)
      simpa only [Nat.one_mul,Nat.add_sub_of_le (show top≤n by omega)] using left
    | cons x xs ih=>
      have here:=good x List.mem_cons_self
      have hl:used+(xs.length+1)=l:=done
      have right:=List.pairwise_cons.mp ord
      by_cases small:x≤width+1
      · apply ih (used+1) (width+x) (by omega) (by rw [Nat.succ_mul];omega) right.2
          (List.nodup_cons.mp un).2 (fun v hv=>good v (List.mem_cons_of_mem _ hv)) _ (add_one un here.1 small pr)
        simp only [List.sum_cons] at enough;omega
      let m:=xs.length+1
      let z:=a+used*w
      let f:=fun i:Nat=>(x::xs)[i]?.getD 0
      have get (i:Nat) (lt:i<m): f i=(x::xs)[i]'lt := by simp [f,List.getElem?_eq_getElem (show i<(x::xs).length from lt)]
      have inc (i j:Nat) (ij:i<j) (jt:j<m):f i<f j:=by
        rw [get i (by omega),get j jt]
        exact ord.rel_getElem_of_lt (by exact (show i<m by omega)) jt ij
      have all (i:Nat) (lt:i<m):f i∈x::xs:=by rw [get i lt];exact List.getElem_mem ..
      have first:f 0=x:=rfl
      have bb (i:Nat) (lt:i<m): z+2≤f i ∧ f i<M:=by
        have e:=good _ (all i lt)
        have lower:x≤f i:=by
          by_cases ii:i=0
          · subst i;rw [first];exact Nat.le_refl _
          · have h:=inc 0 i (by omega) lt
            rw [first] at h;omega
        dsimp [z];omega
      let j:=pickK M z m
      obtain hk|⟨mag,hj,touch,price,capacity⟩:=checks ⟨used,by omega⟩
      · have mx:m≤(x::xs).length:=Nat.le_refl _
        have atEnd:=apart inc 0 (m-1) (by dsimp [m];omega)
        simp only [Nat.zero_add,first] at atEnd
        have h:=(bb (m-1) (by dsimp [m];omega)).2
        change M≤a+used*w+(l-used)+1 at hk
        dsimp [m] at *;omega
      · have rem:l-used=m:=by dsimp [m];omega
        change M≤2*z+(l-used)+2 at mag
        change 2*pickK M z (l-used)≤l-used at hj
        change M≤z+pickK M z (l-used)*((l-used)-pickK M z (l-used)) at touch
        change pickK M z (l-used)*(M-(l-used))+ramp 0 (pickK M z (l-used))≤extra at price
        change hi≤z+((l-used)-pickK M z (l-used))*(z+2)+ramp (pickK M z (l-used)) ((l-used)-pickK M z (l-used)) at capacity
        rw [rem] at mag hj touch price capacity
        obtain ⟨l',nul,sites,left,right'⟩:=dense_window inc bb mag hj touch (n-top) (by omega) (by omega)
        obtain ⟨made,nm,hmem,weight⟩:=pr (n-top-l'.sum) (by dsimp [z] at right';omega)
        have included:l'⊆x::xs:=by intro v hv;obtain ⟨i,lt,e⟩:=sites v hv;exact e ▸ all i lt
        refine ⟨made++l',List.nodup_append.mpr ⟨nm,nul,?_⟩,?_,?_⟩
        · intro v hv b hb eq;subst b;exact (hmem v hv).2 (included hb)
        · intro v hv
          refine ⟨?_,by simp⟩
          rcases List.mem_append.mp hv with h|h
          · exact (hmem v h).1
          · exact (good _ (included h)).1
        · simp only [List.sum_append,Nat.one_mul] at weight ⊢;omega
  apply go sorted 0 a (by simpa [size] using perm.length_eq) (by simp) strict clean (fun v hv=>bounds v (perm.subset hv))
  · simpa only [perm.sum_nat] using cap
  · intro i hh;exact made_perm perm.symm (p i hh)
end TargetSums.S6733.Sliding
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace TargetSums.S6733.Grid
open PackedPairs
variable [cfg:Setting] [pol:Policy]
def stepTrip (d : Nat) : List (Nat×Nat)→Nat→Nat→Bool
  | [],a,used=>true
  | (b,u)::tail,a,used=>decide (0<b ∧ b≤a+1 ∧ u≤V ∧ min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+(countBelow V-countBelow u)+used<H-2*Seeds) &&
    stepTrip d tail (a+b) (used+2)
theorem run_path {ok:Nat→Prop} {d:Nat} (hd:0<d) (schedule:List (Nat×Nat))
    (a spent:Nat) {base:Nat} {xs:List Nat} (checked:stepTrip d schedule a spent=true)
    (frame:Frame ok 1 xs) (eligible:∀ x∈xs,permitted W x)
    (room:H-2*Seeds≤xs.length+spent) (p:Prog ok xs base d a) :
    ∃ ys top, Frame ok 1 ys ∧ ys.length+2*schedule.length=xs.length ∧
      base+schedule.length*W≤top ∧ top≤base+tripCost d schedule ∧
      Prog ok ys top d (endWidth schedule a) ∧ Trace xs ys schedule.length base top := by
  induction schedule generalizing a base xs spent with
  | nil =>
    exact ⟨xs,base,frame,by simp,by simp,by simp [tripCost],p,trace_start frame.nodup base⟩
  | cons pair tail ih =>
    obtain ⟨b,u⟩:=pair
    obtain ⟨yes,more⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨bp,bFit,uBound,fit⟩:=of_decide_eq_true yes
    obtain ⟨x,y,g,rest,pm,eq,floor,over,price⟩:=clipped_pair (a:=a) (span:=u) frame eligible hd bp bFit uBound (by omega)
    have sz:=pm.length_eq
    simp only [List.length_cons] at sz
    have sx:=pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::rest))
    have sy:=pm.symm.subset (show y∈x::y::rest by simp)
    have sub:rest⊆xs:=fun z hz=>pm.symm.subset (by simp [hz])
    have fr:=frame.restrict sub (List.nodup_cons.mp (List.nodup_cons.mp (pm.nodup_iff.mp frame.nodup)).2).2
    have pr:=grow_pair pm frame.nodup (frame.good x sx) (frame.good y sy) eq over p
    obtain ⟨ys,top,ff,len,lo,hi,prog,trace⟩:=ih (a+b) (spent+2) more fr
      (fun z hz=>eligible z (sub hz)) (by omega) (base:=base+x) (fun i h=>pr i (by omega))
    have bound:=frame.bound x sx
    simp only [Nat.mul_one] at bound
    simp only [List.length_cons,tripCost]
    refine ⟨ys,top,ff,by omega,?_,?_,prog,trace_step pm frame.nodup trace⟩
    · rw [Nat.succ_mul];omega
    · omega
end TargetSums.S6733.Grid
namespace TargetSums.S6733.Grid
open PackedPairs
def topCost [Setting] (t cost:Nat):Nat:=min ((Seeds+t)*M-((Seeds+t)+triangle (Seeds+t)))
    (Seeds*M-(Seeds+triangle Seeds)+cost)
def routeCheck [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ ((Seeds+t+(d-1))*M≤lo+(Seeds+t)+triangle (Seeds+t) ∨
        Seeds*M+tripCost d r+(d-1)*M≤lo+Seeds+triangle Seeds) ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (routeCheck lo hi d r) := by
  unfold routeCheck;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs
end TargetSums.S6733.Grid
namespace TargetSums.S6733.Grid
open PackedPairs
end TargetSums.S6733.Grid
namespace TargetSums.S6733.Grid
open PackedPairs
end TargetSums.S6733.Grid
namespace TargetSums.S6733.Grid
open PackedPairs
theorem pair_price {x y d m:Nat} (small:1<d ∧ d≤3)
    (separate:[x,x+d,y,y+d].Nodup) (same:x%d=y%d)
    (hx:x+d<m) (hy:y+d<m) : x+y+4*d+2≤2*m:=by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,not_false_eq_true,and_true,not_or] at separate
  rcases (show d=2 ∨ d=3 by omega) with rfl|rfl <;> omega
theorem seed_price [Setting] {bs:List Nat} {sel:Nat→Fin 6} {d:Nat}
    (two:bs.length=2) (small:1<d ∧ d≤3) (clean:(Nine.entries 1 sel bs).Nodup)
    (bounded:∀v∈Nine.entries 1 sel bs,v<M)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (class_:∃r,∀b∈bs,Nine.site 1 b (Nine.lower (sel b))%d=r) :
    (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+4*d+2≤2*M:=by
  obtain ⟨r,hr⟩:=class_
  obtain ⟨i,j,rfl⟩ : ∃ i j,bs=[i,j] := by
    cases bs with
    | nil=>simp at two
    | cons i t=>cases t with
      | nil=>simp at two
      | cons j t=>
        have l:t.length=0:=by simpa using two
        exact ⟨i,j,by rw [List.length_eq_zero_iff.mp l]⟩
  let x:=Nine.site 1 i (Nine.lower (sel i))
  let y:=Nine.site 1 j (Nine.lower (sel j))
  have gi:=geometry i (by simp)
  have gj:=geometry j (by simp)
  have ei:Nine.entries 1 sel [i,j]=[x,x+d,y,y+d]:=by simp [Nine.entries,x,y,gi,gj]
  rw [ei] at clean bounded
  have price:=pair_price small clean ((hr i (by simp)).trans (hr j (by simp)).symm)
    (bounded (x+d) (by simp)) (bounded (y+d) (by simp))
  simpa [x,y] using price
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Nine
open TargetSums.S6733.PackedPairs
variable [cfg:Setting]
theorem seed_exact {ok : Nat → Prop} {u d : Nat} {sel : Nat→Fin 6} (bs tail : List Nat)
    (frame : Frame ok u (entries u sel bs++tail))
    (equal : ∀ b∈bs, site u b (upper (sel b))=site u b (lower (sel b))+d) :
    ∀ base len : Nat, Prog ok (entries u sel bs++tail) base d len →
      ∃ top, base+bs.length*(W*u)≤top ∧ top≤base+bs.length*(M*u) ∧
        Prog ok tail top d (len+bs.length) ∧ Trace (entries u sel bs++tail) tail bs.length base top ∧
        top=base+(bs.map (fun b=>site u b (lower (sel b)))).sum := by
  induction bs with
  | nil => intro base len prog; exact ⟨base,by simp,by simp,by simpa [entries] using prog,by simpa [entries] using trace_start frame.nodup base,by simp⟩
  | cons b bs ih =>
    intro base len prog
    let x := site u b (lower (sel b))
    let y := site u b (upper (sel b))
    let rest := entries u sel bs++tail
    change Frame ok u (x::y::rest) at frame
    change Prog ok (x::y::rest) base d len at prog
    have hx:x∈x::y::rest:=by simp
    have hy:y∈x::y::rest:=by simp
    have df : y=x+d*1 := by simpa [x,y] using equal b (by simp)
    have pp:=grow_pair (List.Perm.refl _) frame.nodup (frame.good x hx) (frame.good y hy) df (by omega) prog
    have smaller := frame.restrict (ys:=rest) (fun z hz=>by simp [hz])
      (List.nodup_cons.mp (List.nodup_cons.mp frame.nodup).2).2
    obtain ⟨top,lo,hi,done,track,actual⟩:=ih smaller (fun b hb=>equal b (by simp [hb])) (base+x) (len+1) pp
    have bounds:=frame.bound x hx
    refine ⟨top,?_,?_,?_,trace_step (List.Perm.refl _) frame.nodup track,?_⟩
    · change base+(bs.length+1)*(W*u)≤top
      rw [Nat.add_mul,Nat.one_mul];omega
    · change top≤base+(bs.length+1)*(M*u)
      rw [Nat.add_mul,Nat.one_mul];omega
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done
    · simp only [List.map_cons,List.sum_cons]
      dsimp [x] at actual
      omega
end TargetSums.S6733.Nine
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def PriceReady (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x<M ∧ x%d=r%d) ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (Seeds=2 → 1<d → base+4*d+2≤2*M) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
def pricedRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ 2*M+tripCost d r+(d-1)*(M-1)≤lo+4*d+2 ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (pricedRoute lo hi d r) := by
  unfold pricedRoute;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
namespace TargetSums.S6733.Grid
open PackedPairs Nine
end TargetSums.S6733.Grid
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
theorem reserve_distance [cfg : Setting] {a b j : Nat} {s t : Fin 6}
    (ab : a<b) (ca : Nine.kind a s=j) (cb : Nine.kind b t=j) (g:Nine.gap j=3) :
    Nine.site 1 a (Nine.lower s)+9≤Nine.site 1 b (Nine.lower t) := by
  have choice {z u : Nat} (small : u<6) (h:Nine.gap (Nine.kind z u)=3) :
      u=2 := by
    have opts:u=0∨u=1∨u=2∨u=3∨u=4∨u=5:=by omega
    by_cases par:z%4<2 <;> rcases opts with e|e|e|e|e|e <;> subst u <;> first | rfl | simp [Nine.kind,Nine.gap,par] at h
  have sa:=choice s.isLt (ca ▸ g)
  have st:=choice t.isLt (cb ▸ g)
  simp only [sa,st,Nine.lower,Nine.kind] at ca cb ⊢
  unfold Nine.site;split at ca <;> split at cb <;> omega
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Harvest
open TargetSums.S6733.PackedPairs
end TargetSums.S6733.Harvest
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def combinedPrice (d : Nat) := if d=3 then 1478 else 1099
def ReserveReady (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base cap:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    cap<M ∧ UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤cap ∧ x%d=r%d) ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (1<d → base+res.sum≤combinedPrice d) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
def reserveRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ combinedPrice d+tripCost d r≤lo ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (reserveRoute lo hi d r) := by
  unfold reserveRoute;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg : Setting]
theorem abundant_groups (req:Nat→Nat) (c:Nat→Fin 3) (k:Fin 3)
    (need:4*K+(req 0-1)+(req 1-1)+(req 2-1)+(req 3-1)+(req 4-1)<(smallStock c k).length) :
    ∃ (j:Nat) (sel:Nat→Fin 6) (ids:List Nat),j<5 ∧ ids.Pairwise (· < ·) ∧ req j≤ids.length ∧
      (∀b∈ids,Nine.kind b (sel b)=j) ∧ Nine.entries 1 sel ids⊆smallStock c k := by
  classical
  let hits:=fun j=>blocks.filter (Nine.hit 1 c k j)
  have many:=Nine.stock_count 1 c k blocks
  have bl:blocks.length=4*K:=by simp [blocks]
  change (smallStock c k).length≤blocks.length+(hits 0).length+(hits 1).length+(hits 2).length+(hits 3).length+(hits 4).length at many
  have found : ∃ j, j<5 ∧ req j≤(hits j).length := by
    by_cases h0:req 0≤(hits 0).length
    · exact ⟨0,by decide,h0⟩
    by_cases h1:req 1≤(hits 1).length
    · exact ⟨1,by decide,h1⟩
    by_cases h2:req 2≤(hits 2).length
    · exact ⟨2,by decide,h2⟩
    by_cases h3:req 3≤(hits 3).length
    · exact ⟨3,by decide,h3⟩
    exact ⟨4,by decide,by omega⟩
  obtain ⟨j,jl,nj⟩:=found
  let sel:=fun b => if h:Nine.hit 1 c k j b=true then (Nine.good_pair jl h).choose else (0 : Fin 6)
  have info (b) (hb:b∈hits j) : Nine.kind b (sel b)=j ∧ c (Nine.site 1 b (Nine.lower (sel b)))=k ∧ c (Nine.site 1 b (Nine.upper (sel b)))=k := by
    have h:Nine.hit 1 c k j b=true:=(List.mem_filter.mp hb).2
    simpa only [sel,dite_eq_left h] using (Nine.good_pair jl h).choose_spec
  refine ⟨j,sel,hits j,jl,List.pairwise_lt_range.filter _,nj,fun b hb=>(info b hb).1,?_⟩
  intro x hx
  obtain ⟨b,hb,which⟩:=Nine.entry_mem hx
  have inBlock: b∈blocks := (List.mem_filter.mp hb).1
  have actual:=info b hb
  have elig : ∀ s : Fin 6, Nine.site 1 b (Nine.lower s)∈Nine.five 1 b ∧ Nine.site 1 b (Nine.upper s)∈Nine.five 1 b := by
    intro s
    have lim:=s.isLt
    have cas:s.val=0∨s.val=1∨s.val=2∨s.val=3∨s.val=4∨s.val=5:=by omega
    rcases cas with h|h|h|h|h|h <;> simp [Nine.five,Nine.lower,Nine.upper,h]
  rcases which with e|e
  · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,inBlock,e ▸ (elig (sel b)).1⟩,by simp [e,actual.2.1]⟩
  · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,inBlock,e ▸ (elig (sel b)).2⟩,by simp [e,actual.2.2]⟩
theorem abundant_stride {xs : List Nat} {f : Nat→Nat} {s : Nat}
    (sort : xs.Pairwise (·<·)) (space : ∀ a∈xs, ∀ b∈xs, a<b → f a+s≤f b)
    (i t : Nat) (hi:i+t<xs.length) : f (xs.get ⟨i,by omega⟩) + t*s ≤ f (xs.get ⟨i+t,hi⟩) := by
  induction t with
  | zero=> simp
  | succ t ih=>
    have prior:=ih (by omega)
    have ord:=List.pairwise_iff_getElem.mp sort (i+t) (i+(t+1)) (by omega) hi (by omega)
    have step:=space _ (List.getElem_mem ..) _ (List.getElem_mem ..) ord
    change f (xs.get ⟨i,by omega⟩) + (t+1)*s ≤ f (xs.get ⟨i+(t+1),hi⟩)
    change f (xs.get ⟨i+t,by omega⟩)+s≤f (xs.get ⟨i+(t+1),hi⟩) at step
    rw [Nat.succ_mul]
    omega
theorem abundant_gap_two {a b j : Nat} {s t : Fin 6} (ab:a<b)
    (ca:Nine.kind a s=j) (cb:Nine.kind b t=j) (g:Nine.gap j=2) :
    Nine.site 1 a (Nine.lower s)+4 ≤ Nine.site 1 b (Nine.lower t) := by
  have la:=Nine.geometry 1 a s s.isLt
  have lb:=Nine.geometry 1 b t t.isLt
  simp only [ca,cb,g] at la lb
  simp only [Nine.site,Nat.mul_one] at la lb ⊢
  omega
def demand [p:Policy] (j:Nat) := if j=0 then 2 else if p.full then (if j=2 ∨ j=3 then 4 else 2) else 9
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Harvest
open TargetSums.S6733.PackedPairs
def Covers (d allowance:Nat) (res:List Nat) : Prop :=
  ∀ z, ∃ ys:List Nat, ys.Sublist res ∧ ys.sum%d=z%d ∧ ys.sum≤allowance
theorem covers_same {d r:Nat} {res:List Nat} (unit:UnitResidue d r)
    (nres:res.length=d-1) (same:∀ x∈res,x%d=r%d) : Covers d res.sum res := by
  intro z
  obtain ⟨j,jd,rem⟩:=choose_residue unit z
  have sub:=List.take_sublist j res
  have sz:(res.take j).length=j:=by simp [List.length_take,nres];omega
  refine ⟨res.take j,sub,?_,?_⟩
  · rw [sum_congr_residue (r:=r) (fun x hx=>same x (sub.subset hx)),sz,rem]
  · have eq:=congrArg List.sum (List.take_append_drop j res)
    rw [List.sum_append] at eq
    omega
theorem covers_mixed {a b cap:Nat} (smallA:a≤cap) (smallB:b≤cap)
    (nzA:a%3≠0) (nzB:b%3≠0) (apart:a%3≠b%3) : Covers 3 cap [a,b] := by
  intro z
  by_cases zero:z%3=0
  · exact ⟨[],by simp,by simp [zero],by simp⟩
  by_cases one:z%3=a%3
  · exact ⟨[a],by simp,by simpa using one.symm,by simpa using smallA⟩
  · exact ⟨[b],by simp,by simp;omega,by simpa using smallB⟩
end TargetSums.S6733.Harvest
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def flexPrice [p : Policy] (d : Nat) := if d=3 then (if p.full then 1259 else 1283) else if p.full then 1099 else 945
def FlexReady (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base cap allowance:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    cap<M ∧ UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤cap) ∧ Harvest.Covers d allowance res ∧ allowance≤(d-1)*cap ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (1<d → base+allowance≤flexPrice d) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
def flexRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ flexPrice d+tripCost d r≤lo ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (flexRoute lo hi d r) := by
  unfold flexRoute;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def nearPrice [p : Policy] (d : Nat) := if d=3 then (if p.full then 1238 else 1280) else if p.full then 1099 else 935
def NearReady (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base cap allowance:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    cap<M ∧ UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤cap) ∧ Harvest.Covers d allowance res ∧ allowance≤(d-1)*cap ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (1<d → base+allowance≤nearPrice d) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
def nearRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ nearPrice d+tripCost d r≤lo ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (nearRoute lo hi d r) := by
  unfold nearRoute;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
set_option maxHeartbeats 3000000
namespace TargetSums.S6733.Grid
def CheapTwo (all ban:List Nat) (q:Nat) : Prop :=
  ∃ a∈all, ∃ b∈all, a≠b ∧ a∉ban ∧ b∉ban ∧ a≤q ∧ b≤q ∧ a%3=b%3 ∧ 0<a%3
end TargetSums.S6733.Grid
set_option maxHeartbeats 6000000
namespace TargetSums.S6733.GridEven
open PackedPairs Grid
end TargetSums.S6733.GridEven
set_option maxHeartbeats 6000000
namespace TargetSums.S6733.GridEven
open PackedPairs Grid
private theorem near_triple_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem near_thirds {n:Nat} (nlo:3649≤n) (nhi:n≤7021) (c:Nat→Fin 3) (k:Fin 3)
    (all res:List Nat) (many:69≤all.length) (nd:all.Nodup)
    (good:∀x∈all,24≤x ∧ x<384 ∧ x%3=0 ∧ c x=k)
    (unit : UnitResidue 3 r) (rlen:res.length=2) (cleanR:res.Nodup) (budget:res.sum≤763)
    (reserve:∀x∈res,c x=k ∧ 0<x ∧ x<n ∧ x%3=r%3) : Represented n c := by
  letI buck : Setting := ⟨14,2,1,0,by decide,by decide⟩
  letI pol : Policy := ⟨69,true⟩
  let route:List (Nat×Nat):=[(1, 116), (2, 120), (4, 126), (6, 112), (9, 111), (12, 104), (28, 126), (18, 108), (52, 126)]
  have check:cutTrip 1 route 0 0=true:=by decide +kernel
  have lower:3*tripCost 1 route+763≤3649:=by decide +kernel
  have upper:7021≤3*((H-route.length)*8+triangle (H-route.length)+EM):=by decide +kernel
  let vals:=all.map (·/3)
  let ok:=fun v:Nat=>0<3*v ∧ 3*v<n ∧ c (3*v)=k
  have small (v) (hv:v∈vals):ok v ∧ EW≤v ∧ v<EM ∧ EAllowed EW v:=by
    obtain ⟨x,hx,e⟩:=List.mem_map.mp hv
    subst v
    have h:=good x hx
    have div:3*(x/3)=x:=by omega
    refine ⟨by dsimp only [ok];rw [div];exact ⟨by omega,by omega,h.2.2.2⟩,?_,?_,Or.inl rfl⟩
    · change 6≤x/3; omega
    · change x/3<132; omega
  have un:vals.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    have a:=good x hx
    have b:=good y hy
    exact ne (by omega)))
  have fr:EFrame ok 1 vals:=⟨un,fun x hx=>(small x hx).1,by
    intro x hx
    simpa only [Nat.mul_one] using And.intro (small x hx).2.1 (small x hx).2.2.1⟩
  have count:H≤vals.length:=by change 69≤(all.map (·/3)).length; simpa using many
  have start:Prog ok vals 0 1 0:=by
    intro i h;have z:i=0:=by omega
    simpa [z] using zeroMade ok vals
  obtain ⟨ys,top,fy,sz,_,cost,prog,saved,len,sum,clean,sub⟩:=run_cut (d:=1) (by decide) route 0 0 check fr
    (fun x hx=>(small x hx).2.2.2) (by omega) start
  have interval : ∀ z,top≤z → z≤top+EM → Made ok ys z:=by
    intro z a b
    have h:=prog (z-top) (by omega)
    simp only [Nat.one_mul] at h
    exact (show top+(z-top)=z by omega) ▸ h
  have total:=absorb (show top+EM≤top+EM from Nat.le_refl _) fy.nodup
    (fun x hx=>⟨fy.good x hx,by have z:=fy.bound x hx;simp only [Nat.mul_one] at z;omega⟩) interval
  let L:=H-route.length
  have size:L≤(saved++ys).length:=by dsimp [L];rw [List.length_append,len];omega
  have eight (v:Nat) (hv:v∈vals):8≤v:=by
    obtain ⟨x,hx,e⟩:=List.mem_map.mp hv
    have h:=good x hx
    omega
  have mass:=distinct_weight (w:=8) clean (fun x hx=>eight x (sub hx))
  have wgt:=Nat.mul_le_mul_right 8 size
  have tri:=triangle_mono size
  rw [List.sum_append] at mass
  simp only [Nat.zero_add] at sum cost
  obtain ⟨j,jd,remainder⟩:=choose_residue unit n
  let sel:=res.take j
  have subset:sel⊆res:=(List.take_sublist ..).subset
  have card:sel.length=j:=by simp [sel,List.length_take,rlen];omega
  have mod:sel.sum%3=n%3:=by
    rw [sum_congr_residue (r:=r) (fun x hx=>(reserve x (subset hx)).2.2.2),card,remainder]
  have sumBound:sel.sum≤763:=by
    have split:=congrArg List.sum (List.take_append_drop j res)
    rw [List.sum_append] at split
    change (res.take j).sum≤763; omega
  let q:=(n-sel.sum)/3
  have eq:3*q+sel.sum=n:=by dsimp [q]; omega
  have lim:7021≤3*(L*8+triangle L+EM):=upper
  obtain ⟨xs,du,goods,sumxs⟩:=total q (by omega) (by omega)
  have clean3:(xs.map (3*·)).Nodup:=List.pairwise_map.mpr (du.imp (by intro x y ne e;exact ne (by omega)))
  have nz:r%3≠0:=by
    obtain ⟨i,_,hi⟩:=choose_residue unit 1
    intro e
    rw [Nat.mul_mod,e] at hi
    simp at hi
  have disj:(sel++xs.map (3*·)).Nodup:=by
    apply List.nodup_append.mpr
    refine ⟨(List.take_sublist ..).nodup cleanR,clean3,?_⟩
    intro x hx y hy e
    obtain ⟨i,_,ei⟩:=List.mem_map.mp hy
    have hx':=(reserve x (subset hx)).2.2.2
    omega
  apply made_represents (k:=k)
  refine ⟨sel++xs.map (3*·),disj,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · have v:=reserve y (subset h)
      exact ⟨⟨v.2.1,v.2.2.1,v.1⟩,by simp⟩
    · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
      exact ⟨(goods x hx).1,by simp⟩
  · rw [List.sum_append,near_triple_sum,sumxs];omega
end TargetSums.S6733.GridEven
set_option maxHeartbeats 4000000
namespace TargetSums.S6733.Grid
def Mixed (all ban:List Nat) : Prop :=
  ∃ a∈all,∃ b∈all,a∉ban ∧ b∉ban ∧ a%3≠0 ∧ b%3≠0 ∧ a%3≠b%3
end TargetSums.S6733.Grid
set_option maxHeartbeats 4000000
namespace TargetSums.S6733.Grid
theorem near_count_at {all ban:List Nat} {q limit:Nat}
    (highCount:∀r:Nat,r=1∨r=2→((List.range 384).filter (fun x=>decide (q<x ∧ x%3=r))).length≤limit) (nd:all.Nodup) (many:69+4+1+limit≤all.length)
    (four:ban.length=4) (bounds:∀x∈all,x<384) (one:¬Mixed all ban) (none:¬CheapTwo all ban q) :
    ∃ pool:List Nat,pool⊆all ∧ pool.Nodup ∧ 69≤pool.length ∧ ∀x∈pool,x%3=0 := by
  obtain ⟨r,choice,agree⟩:∃ r:Nat,(r=1 ∨ r=2) ∧ ∀x∈all,x∉ban→x%3≠0→x%3=r:=by
    by_cases any:∃x∈all,x∉ban ∧ x%3≠0
    · obtain ⟨a,ga,aa,nz⟩:=any
      refine ⟨a%3,by omega,?_⟩
      intro b gb bb nb
      exact Classical.byContradiction (fun h=>one ⟨b,gb,a,ga,bb,aa,nb,nz,h⟩)
    · exact ⟨1,Or.inl rfl,fun b gb bb nz=>False.elim (any ⟨b,gb,bb,nz⟩)⟩
  let small:=all.filter (fun x=>decide (x≤q ∧ x∉ban ∧ x%3=r))
  have few:small.length≤1:=by
    have mem (x) (h:x∈small):x∈all ∧ x≤q ∧ x∉ban ∧ x%3=r:=by simpa [small] using h
    have un:small.Nodup:=List.filter_sublist.nodup nd
    cases e:small with
    | nil=>simp
    | cons a t=>cases t with
      | nil=>simp
      | cons b tail=>
        have ha:=mem a (by simp [e])
        have hb:=mem b (by simp [e])
        have ne:a≠b:=by rw [e] at un;exact fun v=>(List.nodup_cons.mp un).1 (by simp [v])
        exact False.elim (none ⟨a,ha.1,b,hb.1,ne,ha.2.2.1,hb.2.2.1,ha.2.1,hb.2.1,by omega,by omega⟩)
  let high:=(List.range 384).filter (fun x=>decide (q<x ∧ x%3=r))
  have hlen:high.length≤limit:=highCount r choice
  let bad:=fun x:Nat=>decide (x%3≠0)
  let rest:=all.filter bad
  let pool:=all.filter (fun x=> !bad x)
  have incl:rest⊆ban++high++small:=by
    intro x hx
    have ax:x∈all∧x%3≠0:=by simpa [rest,bad] using hx
    simp only [List.mem_append]
    by_cases previous:x∈ban
    · exact Or.inl (Or.inl previous)
    have color:=agree x ax.1 previous ax.2
    by_cases below:x≤q
    · exact Or.inr (by simp [small,ax.1,below,previous,color])
    · exact Or.inl (Or.inr (by simp [high,bounds x ax.1,color,Nat.lt_of_not_ge below]))
  have count:(rest++pool).length=all.length:=(List.filter_append_perm bad all).length_eq
  have lim:rest.length≤(ban++high++small).length:=(List.filter_sublist.nodup nd).length_le_of_subset incl
  simp only [List.length_append] at count lim
  refine ⟨pool,List.filter_sublist.subset,List.filter_sublist.nodup nd,by omega,?_⟩
  intro x hx
  simpa [pool,bad] using (List.mem_filter.mp hx).2
theorem sparse_even_count {all ban:List Nat} (nd:all.Nodup) (many:118≤all.length)
    (bounds:∀x∈all,x<384 ∧ 0<(x-24)%9) (even:∀x∈ban,x%2=0)
    (none:¬∃o∈all,o%2=1 ∧ o≤323 ∧ o∉ban) :
    ∃ pool:List Nat,pool⊆all ∧ pool.Nodup ∧ 91≤pool.length ∧ ∀x∈pool,x%2=0 := by
  let odd:=fun x:Nat=>decide (x%2=1)
  let bad:=all.filter odd
  let pool:=all.filter (fun x=> !odd x)
  let high:=(List.range 384).filter (fun x=>decide (323<x ∧ x%2=1 ∧ 0<(x-24)%9))
  have sub:bad⊆high:=by
    intro x hx
    have ax:x∈all∧x%2=1:=by simpa [bad,odd] using hx
    have nx:x∉ban:=fun mem=>by have h:=even x mem;omega
    have lower:323<x:=Nat.lt_of_not_ge (fun z=>none ⟨x,ax.1,ax.2,z,nx⟩)
    have bound:=bounds x ax.1
    simp [high,bound.1,bound.2,ax.2,lower]
  have cost:bad.length≤high.length:=(List.filter_sublist.nodup nd).length_le_of_subset sub
  have len:high.length=27:=by decide +kernel
  have count:(bad++pool).length=all.length:=(List.filter_append_perm odd all).length_eq
  rw [List.length_append] at count
  refine ⟨pool,List.filter_sublist.subset,List.filter_sublist.nodup nd,by omega,?_⟩
  intro x hx
  have z:¬x%2=1:=by simpa [pool,odd] using (List.mem_filter.mp hx).2
  omega
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def thirdPrice [p : Policy] (d : Nat) := if d=3 then (if p.full then 1355 else 1367) else if p.full then 1099 else 983
def ThirdReady (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base cap:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    cap<M ∧ UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤cap ∧ x%d=r%d) ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (1<d → base+res.sum≤thirdPrice d) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
def thirdRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ thirdPrice d+tripCost d r≤lo ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (thirdRoute lo hi d r) := by
  unfold thirdRoute;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def EvenNinetyOne (n : Nat) (c : Nat→Fin 3) : Prop :=
  ∃ (k : Fin 3) (xs:List Nat), 91≤xs.length ∧ xs.Nodup ∧
    (∀x∈xs,(0<x ∧ x<n ∧ c x=k) ∧ W≤x ∧ x<M ∧ permitted W x) ∧
    ∀x∈xs,x%2=0
end TargetSums.S6733.Grid
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
theorem four_block_spacing {a b j : Nat} {s t : Fin 6} (ab:a+4≤b)
    (ca:Nine.kind a s=j) (cb:Nine.kind b t=j) (g:Nine.gap j=2) :
    Nine.site 1 a (Nine.lower s)+18 ≤ Nine.site 1 b (Nine.lower t) := by
  have la:=Nine.geometry 1 a s s.isLt
  have lb:=Nine.geometry 1 b t t.isLt
  simp only [ca,cb,g] at la lb
  simp only [Nine.site,Nat.mul_one] at la lb ⊢
  omega
def thirdDemand [p:Policy] (j:Nat) := if j=0 then 2 else if j=2 ∨ j=3 then 4 else if p.full then 2 else 15
end TargetSums.S6733.Grid
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def flexDemand [p:Policy] (j:Nat) := if j=0 then 2 else if j=2 ∨ j=3 then 2 else if p.full then 2 else 18
end TargetSums.S6733.Grid
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
def fallbackOK [cfg:Setting] [p:Policy] (lo hi:Nat) (er:List (Nat×Nat)) : Prop :=
  letI alt : Policy := ⟨91,p.full⟩
  GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
    hi≤2*((91-er.length)*GridEven.EW+triangle (91-er.length)+GridEven.EM)
instance [Setting] [Policy] (lo hi:Nat) (er:List (Nat×Nat)) : Decidable (fallbackOK lo hi er) := by
  unfold fallbackOK; infer_instance
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
end TargetSums.S6733.Grid
set_option maxHeartbeats 8000000
namespace TargetSums.S6733.Grid.Cover
def radix : Nat → List Nat → List Nat
  | 0,xs=>xs
  | n+1,xs=>radix n (xs.filter (fun x=> !(x.testBit n))) ++ radix n (xs.filter (fun x=> x.testBit n))
theorem mem_radix {v:Nat} (n:Nat) (xs:List Nat) : v∈radix n xs ↔ v∈xs := by
  induction n generalizing xs with
  | zero=>rfl
  | succ n ih=>
    simp only [radix,List.mem_append,ih,List.mem_filter]
    cases h:v.testBit n <;> simp [h]
def offsets (size:Nat) (full:Bool) :=
  (List.range size).filter (fun x=>full || decide (0<x%9))
def compatible (d a b u x y:Nat) : Prop :=
  x<y ∧ y<u ∧ y=x+d*((y-x)/d) ∧ b≤(y-x)/d ∧ (y-x)/d≤a+1
instance (d a b u x y:Nat) : Decidable (compatible d a b u x y) := by
  unfold compatible; infer_instance
def good (size d a b u available:Nat) (full:Bool) (bins:List (List Nat)) : Prop :=
  bins.length<available ∧ (radix 9 bins.flatten)=offsets size full ∧
    bins.all (fun bin=>decide (bin.Pairwise (compatible d a b u)))=true
instance (size d a b u available:Nat) (full:Bool) (bins:List (List Nat)) :
    Decidable (good size d a b u available full bins) := by unfold good;infer_instance
private theorem orientation {R:Nat→Nat→Prop} {xs:List Nat} {v w:Nat}
    (ordered:xs.Pairwise R) (hv:v∈xs) (hw:w∈xs) (ne:v≠w) : R v w ∨ R w v := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    obtain ⟨head,rest⟩:=List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hv with e|t <;> rcases List.mem_cons.mp hw with f|z
    · exact False.elim (ne (e.trans f.symm))
    · exact Or.inl (e ▸ head w z)
    · exact Or.inr (f ▸ head v t)
    · exact ih rest t z
theorem table_pair {xs:List Nat} {origin size d a b u available:Nat} {full:Bool} {bins:List (List Nat)}
    (cert:good size d a b u available full bins) (nd:xs.Nodup) (many:available≤xs.length)
    (bound:∀x∈xs,origin≤x ∧ x<origin+size ∧ (full=true ∨ 0<(x-origin)%9)) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<origin+u := by
  obtain ⟨count,same,ordered⟩:=cert
  let belongs:=fun v:Nat => fun g:List Nat => decide (v-origin∈g)
  let key:=fun v:Nat=>bins.findIdx (belongs v)
  have small (v) (hv:v∈xs):key v<bins.length:=by
    obtain ⟨lo,hi,ok⟩:=bound v hv
    have inside:v-origin∈offsets size full:=by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by omega),by rcases ok with h|h <;> simp [h]⟩
    rw [←same] at inside
    obtain ⟨g,hg,hv⟩:=List.mem_flatten.mp ((mem_radix 9 bins.flatten).mp inside)
    exact List.findIdx_lt_length_of_exists ⟨g,hg,by simpa [belongs] using hv⟩
  have hit : ∃ x∈xs, ∃ y∈xs, x<y ∧ key x=key y := by
    apply Classical.byContradiction
    intro no
    have un:(xs.map key).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
      intro x y hx hy ne eq
      by_cases h:x<y
      · exact no ⟨x,hx,y,hy,h,eq⟩
      · exact no ⟨y,hy,x,hx,by omega,eq.symm⟩))
    have len:=un.length_le_of_subset (l₂:=List.range bins.length) (by
      intro t ht;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ht
      exact List.mem_range.mpr (small x hx))
    simp only [List.length_range,List.length_map] at len
    omega
  obtain ⟨x,hx,y,hy,lt,eq⟩:=hit
  have member (v) (hv:v∈xs):v-origin∈bins[key v]'(small v hv):=
    of_decide_eq_true (List.findIdx_getElem (p:=belongs v) (w:=small v hv))
  have mx:=member x hx
  have my:=member y hy
  have indices : (⟨key x,small x hx⟩ : Fin bins.length) = ⟨key y,small y hy⟩ := Fin.ext eq
  have sameBin := congrArg (fun i:Fin bins.length => bins[i.val]'i.isLt) indices
  rw [show bins[key x]'(small x hx)=bins[key y]'(small y hy) from sameBin] at mx
  have o:=of_decide_eq_true (List.all_eq_true.mp ordered _ (List.getElem_mem (small y hy)))
  have xl:=(bound x hx).1
  have yl:=(bound y hy).1
  have before:x-origin<y-origin:=by omega
  have expected : compatible d a b u (x-origin) (y-origin) := by
    rcases orientation o mx my (by omega) with a|a
    · exact a
    · have back:=a.1;omega
  obtain ⟨_,last,gap,floor,over⟩:=expected
  have price:=Nat.mul_le_mul_left d floor
  have yet:y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,_,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase yet).cons x),by omega,floor,over,by omega⟩
end TargetSums.S6733.Grid.Cover
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
namespace TargetSums.S6733.Grid.Cover
open PackedPairs
private def g0 : List (List Nat) := [[1,3,5,7],[2,4,6,8],[10,12,14,16],[11,13,15,17],[19,21,23,25],[20,22,24,26],[28,30,32,34],[29,31,33,35],[37,39,41,43],[38,40,42,44],[46,48,50,52],[47,49,51,53],[55,57,59,61],[56,58,60,62],[64,66,68,70],[65,67,69,71],[73,75,77,79],[74,76,78,80],[82,84,86,88],[83,85,87,89],[91,93,95,97],[92,94,96,98],[100,102,104,106],[101,103,105,107],[109,111,113,115],[110,112,114,116],[118,120,122,124],[119,121,123,125],[127,129,131,133],[128,130,132,134],[136,138,140,142],[137,139,141,143],[145,147,149,151],[146,148,150,152],[154,156,158,160],[155,157,159,161],[163,165,167,169],[164,166,168,170],[172,174,176,178],[173,175,177,179],[181,183,185,187],[182,184,186,188],[190,192,194,196],[191,193,195,197],[199,201,203,205],[200,202,204,206],[208,210,212,214],[209,211,213,215],[217,219,221,223],[218,220,222,224],[226,228,230,232],[227,229,231,233],[235,237,239,241],[236,238,240,242],[244,246,248,250],[245,247,249,251],[253,255,257,259],[254,256,258,260],[262,264,266,268],[263,265,267,269],[271,273,275,277],[272,274,276,278],[280,282,284,286],[281,283,285,287],[289,291,293,295],[290,292,294,296],[298,300,302,304],[299,301,303,305],[307,309,311],[308,310,312],[313],[314],[316],[317],[318],[319],[320],[321],[322],[323],[325],[326],[327],[328],[329],[330],[331],[332],[334],[335],[336],[337],[338],[339],[340],[341],[343],[344],[345],[346],[347],[348],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g0 : good 360 2 2 1 313 113 false g0 := by decide +kernel
private def g1 : List (List Nat) := [[1,3,5,7],[2,4,6,8,10],[11,13,15,17,19],[12,14,16,20],[21,23,25,29],[22,24,26,28,30],[31,33,35,37,39],[32,34,38,40],[41,43,47,49],[42,44,46,48,50],[51,53,55,57,59],[52,56,58,60],[61,65,67,69],[62,64,66,68,70],[71,73,75,77,79],[74,76,78,80,82],[83,85,87,89,91],[84,86,88,92],[93,95,97,101],[94,96,98,100,102],[103,105,107,109,111],[104,106,110,112],[113,115,119,121],[114,116,118,120,122],[123,125,127,129,131],[124,128,130,132],[133,137,139,141],[134,136,138,140,142],[143,145,147,149,151],[146,148,150,152,154],[155,157,159,161,163],[156,158,160,164],[165,167,169,173],[166,168,170,172,174],[175,177,179,181,183],[176,178,182,184],[185,187,191,193],[186,188,190,192,194],[195,197,199,201,203],[196,200,202,204],[205,209,211,213],[206,208,210,212,214],[215,217,219,221,223],[218,220,222,224,226],[227,229,231,233,235],[228,230,232,236],[237,239,241,245],[238,240,242,244,246],[247,249,251,253,255],[248,250,254,256],[257,259,263,265],[258,260,262,264,266],[267,269,271,273,275],[268,272,274,276],[277,281,283,285],[278,280,282,284,286],[287,289,291,293,295],[290,292,294,296,298],[299,301,303],[300,302],[304],[305],[307],[308],[309],[310],[311],[312],[313],[314],[316],[317],[318],[319],[320],[321],[322],[323],[325],[326],[327],[328],[329],[330],[331],[332],[334],[335],[336],[337],[338],[339],[340],[341],[343],[344],[345],[346],[347],[348],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g1 : good 360 2 3 1 304 111 false g1 := by decide +kernel
private def g2 : List (List Nat) := [[1,5,11],[2,6,10,14],[3,7,13],[4,8,12,16],[15,19,23],[17,21,25,29],[20,24,28,32],[22,26,30,34],[31,35,39,43],[33,37,41],[38,42,46,50],[40,44,48,52],[47,51,55,59],[49,53,57,61],[56,60,64,68],[58,62,66,70],[65,69,73,77],[67,71,75,79],[74,78,82,86],[76,80,84,88],[83,87,91,95],[85,89,93,97],[92,96,100,104],[94,98,102,106],[101,105,109,113],[103,107,111,115],[110,114,118,122],[112,116,120,124],[119,123,127,131],[121,125,129,133],[128,132,136,140],[130,134,138,142],[137,141,145,149],[139,143,147,151],[146,150,154,158],[148,152,156,160],[155,159,163,167],[157,161,165,169],[164,168,172,176],[166,170,174,178],[173,177,181,185],[175,179,183,187],[182,186,190,194],[184,188,192,196],[191,195,199,203],[193,197,201,205],[200,204,208,212],[202,206,210,214],[209,213,217,221],[211,215,219,223],[218,222,226,230],[220,224,228,232],[227,231,235,239],[229,233,237,241],[236,240,244,248],[238,242,246,250],[245,249,253,257],[247,251,255,259],[254,258,262,266],[256,260,264,268],[263,267,271,275],[265,269,273,277],[272,276,280,284],[274,278,282,286],[281,285,289,293],[283,287,291,295],[290,294,298,302],[292,296,300,304],[299,303,307,311],[301,305,309,313],[308,312,316,320],[310,314,318,322],[317,321],[319,323],[325],[326],[327],[328],[329],[330],[331],[332],[334],[335],[336],[337],[338],[339],[340],[341],[343],[344],[345],[346],[347],[348],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g2 : good 360 2 5 2 324 107 false g2 := by decide +kernel
private def g3 : List (List Nat) := [[1,23,47,69,91],[2,24,46,68,92],[3,25,49,71,93],[4,26,48,70,94],[5,29,51,73,95],[6,28,50,74,96],[7,31,53,75,97],[8,30,52,76,98],[10,32,56,78,100],[11,33,55,77,101],[12,34,58,80,102],[13,35,57,79,103],[14,38,60,82,104],[15,37,59,83,105],[16,40,62,84,106],[17,39,61,85,107],[19,41,65,87,109],[20,42,64,86,110],[21,43,67,89,111],[22,44,66,88,112],[113,137,159,181,203],[114,136,158,182,204],[115,139,161,183,205],[116,138,160,184,206],[118,140,164,186,208],[119,141,163,185,209],[120,142,166,188,210],[121,143,165,187,211],[122,146,168,190,212],[123,145,167,191,213],[124,148,170,192,214],[125,147,169,193,215],[127,149,173,195,217],[128,150,172,194,218],[129,151,175,197,219],[130,152,174,196,220],[131,155,177,199,221],[132,154,176,200,222],[133,157,179,201,223],[134,156,178,202,224],[226,248,272,294,316],[227,249,271,293,317],[228,250,274,296,318],[229,251,273,295,319],[230,254,276,298,320],[231,253,275,299,321],[232,256,278,300,322],[233,255,277,301,323],[235,257,281,303],[236,258,280,302],[237,259,283,305],[238,260,282,304],[239,263,285,307],[240,262,284,308],[241,265,287,309],[242,264,286,310],[244,266,290,312],[245,267,289,311],[246,268,292,314],[247,269,291,313],[325],[326],[327],[328],[329],[330],[331],[332],[334],[335],[336],[337],[338],[339],[340],[341],[343],[344],[345],[346],[347],[348],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g3 : good 360 2 44 11 324 93 false g3 := by decide +kernel
private def g4 : List (List Nat) := [[1,29,57,85,113],[2,30,58,86,114],[3,31,59,87,115],[4,32,60,88,116],[5,33,61,89],[6,34,62,92],[7,35,65,93],[8,38,66,94],[10,40,68,96],[11,39,67,95,123],[12,42,70,98],[13,41,69,97,125],[14,44,74,102],[15,43,71,101],[16,46,76,104],[17,47,75,103],[19,49,77,105],[20,48,78,106],[21,51,79,107],[22,50,80,110],[23,53,83,111],[24,52,82,112],[25,55,91,119],[26,56,84,118],[28,64,100,128],[37,73,109,137],[120,148,176,204,232],[121,149,177,205,233],[122,150,178,206],[124,152,182,210],[127,155,183,211,239],[129,157,185,213,241],[130,158,186,214,242],[131,159,187,215],[132,160,188,218],[133,161,191,219],[134,164,192,220],[136,166,194,222],[138,168,196,224],[139,167,195,223,251],[140,170,200,228],[141,169,197,227],[142,172,202,230],[143,173,201,229],[145,175,203,231],[146,174,208,236],[147,179,209,237],[151,181,217,245],[154,184,212,240],[156,190,226,254],[163,193,221,249],[165,199,235,263],[238,266,294,322],[244,272,300,328],[246,274,302,330],[247,275,303,331],[248,276,304,332],[250,278,308,336],[253,281,309,337],[255,283,311,339],[256,284,312,340],[257,285,313,341],[258,286,314,344],[259,287,317,345],[260,290,318,346],[262,292,320],[264,296,326],[265,293,321],[267,295,323],[268,298,334],[269,299,327],[271,301,329],[273,305,335],[277,307,343],[280,310,338],[282,316],[289,319],[291,325],[347],[348],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g4 : good 360 2 55 14 347 91 false g4 := by decide +kernel
private def g5 : List (List Nat) := [[1,47,91,137],[2,46,92,136],[3,49,93,139],[4,48,94,138],[5,51,95,141],[6,50,96,140],[7,53,97,143],[8,52,98,142],[10,56,100,146],[11,55,101,145],[12,58,102,148],[13,57,103,147],[14,60,104,150],[15,59,105,149],[16,62,106,152],[17,61,107,151],[19,65,109,155],[20,64,110,154],[21,67,111,157],[22,66,112,156],[23,69,113,159],[24,68,114,158],[25,71,115,161],[26,70,116,160],[28,74,118,164],[29,73,119,163],[30,76,120,166],[31,75,121,165],[32,78,122,168],[33,77,123,167],[34,80,124,170],[35,79,125,169],[37,83,127,173],[38,82,128,172],[39,85,129,175],[40,84,130,174],[41,87,131,177],[42,86,132,176],[43,89,133,179],[44,88,134,178],[181,227,271,317],[182,226,272,316],[183,229,273,319],[184,228,274,318],[185,231,275,321],[186,230,276,320],[187,233,277,323],[188,232,278,322],[190,236,280,326],[191,235,281,325],[192,238,282,328],[193,237,283,327],[194,240,284,330],[195,239,285,329],[196,242,286,332],[197,241,287,331],[199,245,289,335],[200,244,290,334],[201,247,291,337],[202,246,292,336],[203,249,293,339],[204,248,294,338],[205,251,295,341],[206,250,296,340],[208,254,298,344],[209,253,299,343],[210,256,300,346],[211,255,301,345],[212,258,302,348],[213,257,303,347],[214,260,304,350],[215,259,305,349],[217,263,307],[218,262,308],[219,265,309],[220,264,310],[221,267,311],[222,266,312],[223,269,313],[224,268,314],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g5 : good 360 2 69 22 351 89 false g5 := by decide +kernel
private def g6 : List (List Nat) := [[1,43,85,127,169],[2,44,86,128,170],[3,47,89,131,173],[4,46,88,130,172],[5,49,91,133,175],[6,48,92,134,176],[7,51,93,137,179],[8,50,94,136,178],[10,52,96,138,182],[11,53,95,139,181],[12,56,98,140,184],[13,55,97,141,183],[14,58,100,142,186],[15,57,101,143,185],[16,60,102,146,188],[17,59,103,145,187],[19,61,105,147,191],[20,62,104,148,190],[21,65,107,149,193],[22,64,106,150,192],[23,67,109,151,195],[24,66,110,152,194],[25,69,111,155,197],[26,68,112,154,196],[28,70,114,156,200],[29,71,113,157,199],[30,74,116,158,202],[31,73,115,159,201],[32,76,118,160,204],[33,75,119,161,203],[34,78,120,164,206],[35,77,121,163,205],[37,79,123,165,209],[38,80,122,166,208],[39,83,125,167,211],[40,82,124,168,210],[41,87,129,177,219],[42,84,132,174,218],[212,254,296,338],[213,255,299,341],[214,256,298,340],[215,257,301,343],[217,259,303,345],[220,262,304,346],[221,263,305,347],[222,264,308],[223,265,307],[224,266,310],[226,268,312],[227,269,311],[228,272,314],[229,271,313],[230,274,316],[231,273,317],[232,276,318],[233,275,319],[235,277,321],[236,278,320],[237,281,323],[238,280,322],[239,283,325],[240,282,326],[241,285,327],[242,284,328],[244,286,330],[245,287,329],[246,290,332],[247,289,331],[248,292,334],[249,291,335],[250,294,336],[251,293,337],[253,295,339],[258,300,344],[260,302,348],[267,309],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g6 : good 360 2 91 21 349 87 false g6 := by decide +kernel
private def g7 : List (List Nat) := [[1,43,85,127,169,211],[2,44,86,128,170,212],[3,47,89,131,173,215],[4,46,88,130,172,214],[5,49,91,133,175,217],[6,48,92,134,176,218],[7,51,93,137,179,221],[8,50,94,136,178,220],[10,52,96,138,182,224],[11,53,95,139,181,223],[12,56,98,140,184,226],[13,55,97,141,183,227],[14,58,100,142,186,228],[15,57,101,143,185,229],[16,60,102,146,188,230],[17,59,103,145,187,231],[19,61,105,147,191,233],[20,62,104,148,190,232],[21,65,107,149,193,235],[22,64,106,150,192,236],[23,67,109,151,195,237],[24,66,110,152,194,238],[25,69,111,155,197,239],[26,68,112,154,196,240],[28,70,114,156,200,242],[29,71,113,157,199,241],[30,74,116,158,202,244],[31,73,115,159,201,245],[32,76,118,160,204,246],[33,75,119,161,203,247],[34,78,120,164,206,248],[35,77,121,163,205,249],[37,79,123,165,209,251],[38,80,122,166,208,250],[39,83,125,167,213,255],[40,82,124,168,210,254],[41,87,129,177,219,263],[42,84,132,174,222,264],[253,295,337],[256,298,340],[257,299,341],[258,300,344],[259,301,343],[260,302,346],[262,304,348],[265,307,349],[266,308,350],[267,309],[268,310],[269,311],[271,313],[272,314],[273,317],[274,316],[275,319],[276,318],[277,321],[278,320],[280,322],[281,323],[282,326],[283,325],[284,328],[285,327],[286,330],[287,329],[289,331],[290,332],[291,335],[292,334],[293,339],[294,336],[296,338],[303,345],[305,347],[312],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g7 : good 360 2 112 21 351 85 false g7 := by decide +kernel
private def g8 : List (List Nat) := [[1,39,77,115,155,193,231,269],[2,40,78,116,154,192,230,268],[3,41,79,119,157,195,233,271],[4,42,80,118,156,194,232,272],[5,43,83,121,159,197,235,273],[6,44,82,120,158,196,236,274],[7,47,85,123,161,199,237,275],[8,46,84,122,160,200,238,276],[10,48,86,124,164,202,240,278],[11,49,87,125,163,201,239,277],[12,50,88,128,166,204,242,280],[13,51,89,127,165,203,241,281],[14,52,92,130,168,206,244,282],[15,53,91,129,167,205,245,283],[16,56,94,132,170,208,246,284],[17,55,93,131,169,209,247,285],[19,57,95,133,173,211,249,287],[20,58,96,134,172,210,248,286],[21,59,97,137,175,213,251,289],[22,60,98,136,174,212,250,290],[23,61,101,139,177,215,253,291],[24,62,100,138,176,214,254,292],[25,65,103,141,179,217,255,293],[26,64,102,140,178,218,256,294],[28,66,104,142,182,220,258,296],[29,67,105,143,181,219,257,295],[30,68,106,146,184,222,260,298],[31,69,107,145,183,221,259,299],[32,70,110,148,186,224,262,300],[33,71,109,147,185,223,263,301],[34,74,112,150,188,226,264,302],[35,73,111,149,187,227,265,303],[37,75,113,151,191,229,267,305],[38,76,114,152,190,228,266,304],[307],[308],[309],[310],[311],[312],[313],[314],[316],[317],[318],[319],[320],[321],[322],[323],[325],[326],[327],[328],[329],[330],[331],[332],[334],[335],[336],[337],[338],[339],[340],[341],[343],[344],[345],[346],[347],[348],[349],[350],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g8 : good 360 2 133 19 306 83 false g8 := by decide +kernel
private def g9 : List (List Nat) := [[1,79,157,235,313],[2,80,158,236,314],[3,83,161,239,317],[4,82,160,238,316],[5,85,163,241,319],[6,84,164,242,320],[7,87,165,245,323],[8,86,166,244,322],[10,88,168,246,326],[11,89,167,247,325],[12,92,170,248,328],[13,91,169,249,327],[14,94,172,250,330],[15,93,173,251,329],[16,96,174,254,332],[17,95,175,253,331],[19,97,177,255,335],[20,98,176,256,334],[21,101,179,257,337],[22,100,178,258,336],[23,103,181,259,339],[24,102,182,260,338],[25,105,183,263,341],[26,104,184,262,340],[28,106,186,264,344],[29,107,185,265,343],[30,110,188,266,346],[31,109,187,267,345],[32,112,190,268,348],[33,111,191,269,347],[34,114,192,272,350],[35,113,193,271,349],[37,115,195,273],[38,116,194,274],[39,119,197,275],[40,118,196,276],[41,121,199,277],[42,120,200,278],[43,123,201,281],[44,122,202,280],[46,124,204,282],[47,125,203,283],[48,128,206,284],[49,127,205,285],[50,130,208,286],[51,129,209,287],[52,132,210,290],[53,131,211,289],[55,133,213,291],[56,134,212,292],[57,137,215,293],[58,136,214,294],[59,139,217,295],[60,138,218,296],[61,141,219,299],[62,140,220,298],[64,142,222,300],[65,143,221,301],[66,146,224,302],[67,145,223,303],[68,148,226,304],[69,147,227,305],[70,150,228,308],[71,149,229,307],[73,151,231,309],[74,152,230,310],[75,155,233,311],[76,154,232,312],[77,159,237,321],[78,156,240,318],[352],[353],[354],[355],[356],[357],[358],[359]]
private theorem cert_g9 : good 360 2 197 39 351 79 false g9 := by decide +kernel
variable [cfg:Setting] [pol:Policy]
def tableSpan (d a used b u:Nat) :=
  if d=2 ∧ a=2 ∧ used=1 ∧ b=1 ∧ u=327 then 313 else
  if d=2 ∧ a=3 ∧ used=3 ∧ b=1 ∧ u=306 then 304 else
  if d=2 ∧ a=5 ∧ used=7 ∧ b=2 ∧ u=336 then 324 else
  if d=2 ∧ a=44 ∧ used=21 ∧ b=11 ∧ u=331 then 324 else
  if d=2 ∧ a=55 ∧ used=23 ∧ b=14 ∧ u=354 then 347 else
  if d=2 ∧ a=69 ∧ used=25 ∧ b=22 ∧ u=360 then 351 else
  if d=2 ∧ a=91 ∧ used=27 ∧ b=21 ∧ u=358 then 349 else
  if d=2 ∧ a=112 ∧ used=29 ∧ b=21 ∧ u=360 then 351 else
  if d=2 ∧ a=133 ∧ used=31 ∧ b=19 ∧ u=354 then 306 else
  if d=2 ∧ a=197 ∧ used=35 ∧ b=39 ∧ u=360 then 351 else
  u
def paid (d a used b u:Nat) := if W=24 ∧ M=384 ∧ broad=false ∧ 118≤H ∧ Seeds=2 then tableSpan d a used b u else u
theorem pick {ok:Nat→Prop} {d a b u used:Nat} {xs:List Nat}
    (room:H-2*Seeds≤xs.length+used) (frame:Frame ok 1 xs) (elig:∀x∈xs,permitted W x)
    (hd:0<d) (hb:0<b) (fit:b≤a+1) (hs:u≤V)
    (many:min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+(countBelow V-countBelow u)<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b≤gap ∧ gap≤a+1 ∧ x+d*b<W+paid d a used b u := by
  unfold paid
  split
  next config =>
    obtain ⟨w,m,sp,height,seeds⟩:=config
    have inTable (v) (hv:v∈xs):W≤v ∧ v<W+360 ∧ (false=true ∨ 0<(v-W)%9):=by
      have bound:=frame.bound v hv
      simp only [Nat.mul_one] at bound
      have allow:=elig v hv
      change broad=true ∨ 0<(v-W)%9 at allow
      rw [sp] at allow
      exact ⟨bound.1,by omega,allow⟩
    have available:118-4-used≤xs.length:=by omega
    unfold tableSpan
    by_cases h:d=2 ∧ a=2 ∧ used=1 ∧ b=1 ∧ u=327
    · rw [if_pos h]
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
      exact table_pair cert_g0 frame.nodup available inTable
    · rw [if_neg h]
      by_cases h:d=2 ∧ a=3 ∧ used=3 ∧ b=1 ∧ u=306
      · rw [if_pos h]
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
        exact table_pair cert_g1 frame.nodup available inTable
      · rw [if_neg h]
        by_cases h:d=2 ∧ a=5 ∧ used=7 ∧ b=2 ∧ u=336
        · rw [if_pos h]
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
          exact table_pair cert_g2 frame.nodup available inTable
        · rw [if_neg h]
          by_cases h:d=2 ∧ a=44 ∧ used=21 ∧ b=11 ∧ u=331
          · rw [if_pos h]
            obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
            exact table_pair cert_g3 frame.nodup available inTable
          · rw [if_neg h]
            by_cases h:d=2 ∧ a=55 ∧ used=23 ∧ b=14 ∧ u=354
            · rw [if_pos h]
              obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
              exact table_pair cert_g4 frame.nodup available inTable
            · rw [if_neg h]
              by_cases h:d=2 ∧ a=69 ∧ used=25 ∧ b=22 ∧ u=360
              · rw [if_pos h]
                obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
                exact table_pair cert_g5 frame.nodup available inTable
              · rw [if_neg h]
                by_cases h:d=2 ∧ a=91 ∧ used=27 ∧ b=21 ∧ u=358
                · rw [if_pos h]
                  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
                  exact table_pair cert_g6 frame.nodup available inTable
                · rw [if_neg h]
                  by_cases h:d=2 ∧ a=112 ∧ used=29 ∧ b=21 ∧ u=360
                  · rw [if_pos h]
                    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
                    exact table_pair cert_g7 frame.nodup available inTable
                  · rw [if_neg h]
                    by_cases h:d=2 ∧ a=133 ∧ used=31 ∧ b=19 ∧ u=354
                    · rw [if_pos h]
                      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
                      exact table_pair cert_g8 frame.nodup available inTable
                    · rw [if_neg h]
                      by_cases h:d=2 ∧ a=197 ∧ used=35 ∧ b=39 ∧ u=360
                      · rw [if_pos h]
                        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
                        exact table_pair cert_g9 frame.nodup available inTable
                      · rw [if_neg h]
                        exact clipped_pair frame elig hd hb fit hs many
  next _ => exact clipped_pair frame elig hd hb fit hs many
end TargetSums.S6733.Grid.Cover
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def coverReserve [p:Policy] (d:Nat) := if d=3 then (if p.full then 487 else 529) else 383
theorem cover_upper_sublist (bs:List Nat) (sel:Nat→Fin 6) :
    (bs.map (fun b=>Nine.site 1 b (Nine.upper (sel b)))).Sublist (Nine.entries 1 sel bs) := by
  induction bs with
  | nil=>exact List.Sublist.slnil
  | cons b tail ih=>exact (ih.cons_cons _).cons _
theorem cover_upper_sum (bs:List Nat) (sel:Nat→Fin 6) {d:Nat}
    (step:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d) :
    (bs.map (fun b=>Nine.site 1 b (Nine.upper (sel b)))).sum =
      (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+bs.length*d := by
  induction bs with
  | nil=>simp
  | cons b tail ih=>
    have h:=ih (fun x hx=>step x (by simp [hx]))
    have first:=step b (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
def crowdDemand [p:Policy] (j:Nat) :=
  if p.full=true ∧ H=120 ∧ (j=2 ∨ j=3) then 10 else flexDemand j
def crowdPrice [p:Policy] (d:Nat) :=
  if d=3 ∧ p.full=true ∧ H=120 then 1112 else nearPrice d
def CoverStock (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base cap allowance:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    cap<M ∧ UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤cap) ∧ Harvest.Covers d allowance res ∧ allowance≤(d-1)*cap ∧ allowance≤coverReserve d ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (1<d → base+allowance≤crowdPrice d) ∧
    (∃ up:List Nat, up.length=Seeds ∧ up.sum=base+Seeds*d ∧ (up++pool).Nodup ∧ (∀ x∈up,x<M)) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
theorem cover_seed {n d r cap allowance:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (coverage:Harvest.Covers d allowance res) (perCap:allowance≤(d-1)*cap) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (boundCap:cap<M) (cheap:∀x∈res,x≤cap)
    (cost:1<d → (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+allowance≤crowdPrice d) (allowed:allowance≤coverReserve d) :
    CoverStock n c := by
  obtain ⟨tail,pm⟩:=extract clean colors
  let sites:=Nine.entries 1 sel bs++tail
  have total:all.Perm (res++sites):=by simpa only [List.append_assoc,sites] using pm
  have nd:=total.nodup_iff.mp stock.2.1
  let ok:=fun x=>0<x ∧ x<n ∧ c x=k
  let free:=fun x=>ok x ∧ x∉res
  have members (x) (hx:x∈res++sites):=stock.2.2 x (total.symm.subset hx)
  have fr:Frame free 1 sites:=by
    refine ⟨(List.nodup_append.mp nd).2.1,?_,?_⟩
    · intro x hx
      exact ⟨(members x (List.mem_append_right res hx)).1,
        fun hr=>(List.nodup_append.mp nd).2.2 x hr x hx rfl⟩
    · intro x hx
      have e:=members x (List.mem_append_right res hx)
      simpa only [Nat.mul_one] using And.intro e.2.1 e.2.2.1
  have start:Prog free sites 0 d 0:=by
    intro i h;have q:i=0:=by omega
    simpa [q] using zeroMade free sites
  obtain ⟨base,_,_,p,track,actual⟩:=Nine.seed_exact bs tail fr geometry 0 0 start
  obtain ⟨init,len,sum,un,sub⟩:=track
  have alen:=total.length_eq
  simp only [sites,List.length_append,Nine.entries_length,count,rlen] at alen
  have countAll:=stock.1
  refine ⟨k,d,r,base,cap,allowance,res,tail,boundCap,unit,smallD,rlen,(List.nodup_append.mp nd).1,?_,coverage,perCap,allowed,
    fr.restrict (fun x hx=>List.mem_append_right _ hx) (List.nodup_append.mp fr.nodup).2.1,
    by omega,by simpa [count] using p,?_,?_,init,len.trans count,by simpa using sum,un,?_⟩
  · intro x hx
    have z:=members x (List.mem_append_left _ hx)
    exact ⟨z.1,cheap x hx⟩
  · intro large
    rw [actual,Nat.zero_add]
    exact cost large
  · let up:=bs.map (fun b=>Nine.site 1 b (Nine.upper (sel b)))
    have sl:up.Sublist (Nine.entries 1 sel bs):=cover_upper_sublist bs sel
    have keep:(up++tail).Sublist sites:=sl.append_right tail
    refine ⟨up,by simp [up,count],?_,keep.nodup fr.nodup,?_⟩
    · have val:=cover_upper_sum bs sel geometry
      rw [count] at val
      dsimp only [up]
      omega
    · intro x hx
      have v:=fr.bound x (keep.subset (List.mem_append_left tail hx))
      simpa only [Nat.mul_one] using v.2
  · intro x hx
    exact (members x (List.mem_append_right res (sub hx))).2
theorem cover_same {n d r cap:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (rmod:∀x∈res,x%d=r%d) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (boundCap:cap<M) (cheap:∀x∈res,x≤cap)
    (cost:1<d → (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+res.sum≤crowdPrice d) (maximum:res.sum≤coverReserve d) :
    CoverStock n c := by
  have bound:=sum_le (xs:=res) cheap
  rw [rlen] at bound
  exact cover_seed (allowance:=res.sum) stock unit smallD rlen (Harvest.covers_same unit rlen rmod)
    bound count colors clean geometry boundCap cheap cost maximum
end TargetSums.S6733.Grid
set_option maxHeartbeats 6000000
namespace TargetSums.S6733.Grid.Cover
open PackedPairs
variable [cfg:Setting] [pol:Policy]
def marked (q:Nat) : List (Nat×Nat)→Nat
  | []=>0
  | (_,u)::tail=>(if q≤u then 1 else 0)+marked q tail
def gapTotal (q d:Nat) : List (Nat×Nat)→Nat
  | []=>0
  | (b,u)::tail=>(if q≤u then d*b else 0)+gapTotal q d tail
def otherCost (q d:Nat) : List (Nat×Nat)→Nat→Nat→Nat
  | [],_,_=>0
  | (b,u)::tail,a,used=>(if q≤u then 0 else W+paid d a used b u-d*b-1)+otherCost q d tail (a+b) (used+2)
def totalCost (q d:Nat) (route:List (Nat×Nat)) :=
  let k:=marked q route
  otherCost q d route Seeds (d-1)+k*M-(k+triangle k+gapTotal q d route)
theorem marked_run {ok:Nat→Prop} {d:Nat} (hd:0<d) (q:Nat) (schedule:List (Nat×Nat))
    (a spent:Nat) {base:Nat} {xs:List Nat} (checked:cutTrip d schedule a spent=true)
    (frame:Frame ok 1 xs) (eligible:∀ x∈xs,permitted W x)
    (room:H-2*Seeds≤xs.length+spent) (prog:Prog ok xs base d a) :
    ∃ ys top, Frame ok 1 ys ∧ ys.length+2*schedule.length=xs.length ∧
      base+schedule.length*W≤top ∧ Prog ok ys top d (endWidth schedule a) ∧
      ModTerminal.ready M d (endWidth schedule a) ys.length ∧ Trace xs ys schedule.length base top ∧
      ∃ highs:List Nat, highs.Nodup ∧ highs⊆xs ∧ highs.length=marked q schedule ∧
        top+gapTotal q d schedule≤base+otherCost q d schedule a spent+highs.sum := by
  induction schedule generalizing a base xs spent with
  | nil =>
    have h:ModTerminal.ready M d a (H-2*Seeds-spent):=of_decide_eq_true checked
    exact ⟨xs,base,frame,by simp,by simp,prog,
      ModTerminal.more (show H-2*Seeds-spent≤xs.length by omega) h,trace_start frame.nodup base,
      [],by simp,by simp,rfl,by simp [gapTotal,otherCost]⟩
  | cons step tail ih =>
    obtain ⟨b,u⟩:=step
    obtain ⟨yes,more⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨bp,bFit,uBound,fit⟩:=of_decide_eq_true yes
    obtain ⟨x,y,g,rest,pm,eq,floor,over,price⟩:=pick (used:=spent) (a:=a) (u:=u) room frame eligible hd bp bFit uBound (by omega)
    have sz:=pm.length_eq
    simp only [List.length_cons] at sz
    have sx:=pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::rest))
    have sy:=pm.symm.subset (show y∈x::y::rest by simp)
    have sub:rest⊆xs:=fun z hz=>pm.symm.subset (by simp [hz])
    have ndall:=pm.nodup_iff.mp frame.nodup
    have fr:=frame.restrict sub (List.nodup_cons.mp (List.nodup_cons.mp ndall).2).2
    have pr:=grow_pair pm frame.nodup (frame.good x sx) (frame.good y sy) eq over prog
    obtain ⟨ys,top,ff,len,lo,made,finished,trace,highs,hn,hs,hl,cost⟩:=ih (a+b) (spent+2) more fr
      (fun z hz=>eligible z (sub hz)) (by omega) (base:=base+x) (fun i h=>pr i (by omega))
    have bound:=frame.bound x sx
    simp only [Nat.mul_one] at bound
    refine ⟨ys,top,ff,by simp only [List.length_cons];omega,?_,made,finished,trace_step pm frame.nodup trace,?_⟩
    · simp only [List.length_cons];rw [Nat.succ_mul];omega
    · by_cases use:q≤u
      · refine ⟨y::highs,List.nodup_cons.mpr ⟨fun h=>(List.nodup_cons.mp (List.nodup_cons.mp ndall).2).1 (hs h),hn⟩,?_,?_,?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|inside
          · exact sy
          · exact sub (hs inside)
        · simp [marked,use,hl,Nat.add_comm]
        · have gain:=Nat.mul_le_mul_left d floor
          simp only [gapTotal,otherCost,if_pos use,List.sum_cons,Nat.zero_add]
          omega
      · exact ⟨highs,hn,fun _ h=>sub (hs h),by simp [marked,use,hl],by
                 simp only [gapTotal,otherCost,if_neg use,Nat.zero_add];omega⟩
def combined (q d:Nat) (route:List (Nat×Nat)) :=
  let k:=marked q route+Seeds
  coverReserve d+otherCost q d route Seeds (d-1)+k*M-(k+triangle k+gapTotal q d route+Seeds*d)
theorem run {ok:Nat→Prop} {d:Nat} (hd:0<d) (q:Nat) (route:List (Nat×Nat))
    {base:Nat} {xs:List Nat} (checked:cutTrip d route Seeds (d-1)=true)
    (frame:Frame ok 1 xs) (eligible:∀ x∈xs,permitted W x)
    (room:H-2*Seeds≤xs.length+(d-1)) (p:Prog ok xs base d Seeds)
    {allowance:Nat} (maximum:allowance≤coverReserve d) {init:List Nat} (ilen:init.length=Seeds) (isum:init.sum=base+Seeds*d)
    (together:(init++xs).Nodup) (small:∀v∈init,v<M) :
    ∃ ys top, Frame ok 1 ys ∧ ys.length+2*route.length=xs.length ∧
      base+route.length*W≤top ∧ top≤base+totalCost q d route ∧ top+allowance≤combined q d route ∧
      Prog ok ys top d (endWidth route Seeds) ∧ ModTerminal.ready M d (endWidth route Seeds) ys.length ∧ Trace xs ys route.length base top := by
  obtain ⟨ys,top,fr,len,lo,progress,ready,trace,highs,nd,sub,hnum,price⟩:=
    marked_run hd q route Seeds (d-1) checked frame eligible room p
  have positive:0<M:=by have k:=cfg.kpos;change 0<12*cfg.offset+18*cfg.k;omega
  have tight:=upper_mass positive nd (fun x hx=>by simpa only [Nat.mul_one] using (frame.bound x (sub hx)).2)
  rw [hnum] at tight
  have joint:(init++highs).Nodup:=List.nodup_append.mpr
    ⟨(List.nodup_append.mp together).1,nd,fun x hx y hy=>(List.nodup_append.mp together).2.2 x hx y (sub hy)⟩
  have jointMass:=upper_mass positive joint (fun x hx=>by
    rcases List.mem_append.mp hx with left|right
    · exact small x left
    · simpa only [Nat.mul_one] using (frame.bound x (sub right)).2)
  rw [List.length_append,ilen,hnum,Nat.add_comm Seeds,List.sum_append,isum] at jointMass
  exact ⟨ys,top,fr,len,lo,by unfold totalCost;dsimp only;omega,by unfold combined;dsimp only;omega,progress,ready,trace⟩
end TargetSums.S6733.Grid.Cover
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid
open PackedPairs Nine
theorem cover_full_even {all entries : List Nat}
    (nd:all.Nodup) (many:120≤all.length) (sites:entries.length=4)
    (bound:∀x∈all,x<384)
    (missing:¬∃o∈all,o%2=1 ∧ o≤341 ∧ o∉entries) :
    ∃ evens : List Nat, evens⊆all ∧ evens.Nodup ∧ 95≤evens.length ∧ ∀x∈evens,x%2=0 := by
  let odd:=fun x:Nat=>decide (x%2=1)
  let odds:=all.filter odd
  let evens:=all.filter (fun x=> !odd x)
  let high:=(List.range 21).map (fun i:Nat=>343+2*i)
  have part:(odds++evens).length=all.length:=(List.filter_append_perm odd all).length_eq
  have sub:odds⊆entries++high:=by
    intro x hx
    obtain ⟨inAll,yes⟩:=List.mem_filter.mp hx
    have par:x%2=1:=of_decide_eq_true yes
    by_cases h:x≤341
    · apply List.mem_append_left
      exact Classical.byContradiction (fun no=>missing ⟨x,inAll,par,h,no⟩)
    · apply List.mem_append_right
      have mx:=bound x inAll
      exact List.mem_map.mpr ⟨(x-343)/2,List.mem_range.mpr (by omega),by omega⟩
  have l:odds.length≤(entries++high).length:=(List.filter_sublist.nodup nd).length_le_of_subset sub
  simp only [List.length_append] at part l
  have h:high.length=21:=by simp [high]
  refine ⟨evens,List.filter_sublist.subset,List.filter_sublist.nodup nd,by omega,?_⟩
  intro x hx
  have f:= (List.mem_filter.mp hx).2
  simp only [Bool.not_eq_true',odd,decide_eq_false_iff_not] at f
  omega
variable [cfg:Setting] [pol:Policy]
def CoverEven (n : Nat) (c : Nat→Fin 3) : Prop :=
  ∃ (k : Fin 3) (xs:List Nat), (if pol.full then 95 else 91)≤xs.length ∧ xs.Nodup ∧
    (∀x∈xs,(0<x ∧ x<n ∧ c x=k) ∧ W≤x ∧ x<M ∧ permitted W x) ∧
    ∀x∈xs,x%2=0
def coverFallback [cfg:Setting] [p:Policy] (lo hi:Nat) (er:List (Nat×Nat)) : Prop :=
  letI alt : Policy := ⟨(if p.full then 95 else 91),p.full⟩
  GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
    hi≤2*(((if p.full then 95 else 91)-er.length)*GridEven.EW+triangle ((if p.full then 95 else 91)-er.length)+GridEven.EM)
instance [Setting] [Policy] (lo hi:Nat) (er:List (Nat×Nat)) : Decidable (coverFallback lo hi er) := by
  unfold coverFallback; infer_instance
theorem cover_choose {n:Nat} (big:M<n) (nlo:3649≤n) (nhi:n≤7021) (wlo:24≤W) (precise:W=24) (sparseMass:pol.full=false→118≤H) (two:Seeds=2) (ceiling:M=384) (height:116≤H) (broadMass:pol.full=true→120≤H)
    (c:Nat→Fin 3) (k:Fin 3) (all:List Nat)
    (need:4*K+(crowdDemand 0-1)+(crowdDemand 1-1)+(crowdDemand 2-1)+(crowdDemand 3-1)+(crowdDemand 4-1)<(smallStock c k).length) (whole:H≤all.length) (nd:all.Nodup)
    (within:smallStock c k⊆all)
    (good:∀x∈all,c x=k ∧ W≤x ∧ x<M ∧ permitted W x) :
    CoverStock n c ∨ (CoverEven n c ∨ Represented n c) := by
  classical
  obtain ⟨j,sel,group,jl,sorted,glen,label,sub⟩ := abundant_groups crowdDemand c k need
  have inside:Nine.entries 1 sel group⊆all:=fun x hx=>within (sub hx)
  have wp:0<W:=Nat.mul_pos (by decide :0<12) cfg.wpos
  have stock:Stocked n c k all:=⟨whole,nd,by
    intro x hx
    have e:=good x hx
    exact ⟨⟨by omega,by omega,e.1⟩,e.2⟩⟩
  let d:=Nine.gap j
  let r:=Nine.residue j
  let low:=fun i=>Nine.site 1 i (Nine.lower (sel i))
  let high:=fun i=>Nine.site 1 i (Nine.upper (sel i))
  have geom (b) (hg:b∈group) : high b=low b+d ∧ low b%d=r ∧ high b%d=r := by
    have t:=(Nine.geometry 1 b (sel b) (sel b).isLt).2.2.2.2
    simpa only [label b hg,d,r,low,high] using t
  have contained {bs:List Nat} (incl:bs⊆group) : Nine.entries 1 sel bs⊆all := by
    intro x hx
    obtain ⟨b,mem,v⟩:=Nine.entry_mem hx
    apply inside
    apply List.mem_flatMap.mpr
    exact ⟨b,incl mem,by rcases v with v|v <;> simp [v]⟩
  have required:2≤crowdDemand j:=by
    unfold crowdDemand
    split
    · decide
    · unfold flexDemand;split <;> first | decide | split <;> first | decide | split <;> decide
  have lowerG:2≤group.length:=by omega
  let a0:=group.get ⟨0,by omega⟩
  let a1:=group.get ⟨1,by omega⟩
  have h0:a0∈group:=List.get_mem ..
  have h1:a1∈group:=List.get_mem ..
  have first:a0<a1:=List.pairwise_iff_getElem.mp sorted 0 1 (by omega) (by omega) (by decide)
  let bs:List Nat:=[a0,a1]
  have len:bs.length=2:=rfl
  have ltSeeds:bs.length=Seeds:=len.trans two.symm
  have bsIn:bs⊆group:=by intro i hi;rcases (show i=a0 ∨ i=a1 by simpa [bs] using hi) with rfl|rfl <;> assumption
  have cert:=contained bsIn
  have unique:(Nine.entries 1 sel bs).Nodup:=Nine.entries_unique (by simp [bs,Nat.ne_of_lt first])
  have top (b) (hb:b∈group):high b<M:=by
    have e:high b∈Nine.entries 1 sel group:=List.mem_flatMap.mpr ⟨b,hb,by simp [high]⟩
    exact (good _ (inside e)).2.2.1
  have sizeD:=Nine.small_gap j
  have which:d=1∨d=2∨d=3:=by
    have opts:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases opts with e|e|e|e|e <;> simp [d,Nine.gap,e]
  rcases which with one|twoGap|three
  · left
    apply cover_same (d:=1) (r:=0) (cap:=0) (bs:=bs) (sel:=sel) (res:=[]) stock
      (Nine.unit_kind 0 (by decide)) (by decide) rfl (by simp) ltSeeds (by simpa using cert) (by simpa using unique)
      (fun i h=>by simpa only [one] using (geom i (bsIn h)).1) (by omega) (by simp) ?_ (by simp [coverReserve])
    omega
  · have points:∀i∈bs,high i=low i+2:=fun i h=>by simpa only [twoGap] using (geom i (bsIn h)).1
    have price:=seed_price (d:=2) len (by decide) unique
      (fun x h=>(good x (cert h)).2.2.1) points
      ⟨r,fun i h=>by simpa only [twoGap] using (geom i (bsIn h)).2.1⟩
    let budget:=fun o=>low a0+(low a1+0)+o≤crowdPrice 2
    by_cases cheap:∃o∈all,o%2=1 ∧ o∉Nine.entries 1 sel bs ∧ budget o
    · left
      obtain ⟨o,om,par,apart,paid⟩:=cheap
      have both:([o]++Nine.entries 1 sel bs)⊆all:=by
        intro x hx
        simp only [List.singleton_append,List.mem_cons] at hx
        exact hx.elim (fun e=>e ▸ om) (fun h=>cert h)
      apply cover_same (d:=2) (r:=1) (cap:=o) (bs:=bs) (sel:=sel) (res:=[o]) stock
        (Nine.unit_kind 1 (by decide)) (by decide) rfl (by simpa using par) ltSeeds both
        (by simpa using List.nodup_cons.mpr ⟨apart,unique⟩) points (good o om).2.2.1 (by simp) ?_ (by have v:=(good o om).2.2.1;simp [coverReserve];omega)
      intro _;exact paid
    · have four:(Nine.entries 1 sel bs).length=4:=by rw [Nine.entries_length,len]
      have finish {ev:List Nat} (incl:ev⊆all) (und:ev.Nodup) (cnt:(if pol.full then 95 else 91)≤ev.length) (even:∀x∈ev,x%2=0) :
          CoverStock n c ∨ CoverEven n c ∨ Represented n c:=
        Or.inr (Or.inl ⟨k,ev,cnt,und,fun x h=>stock.2.2 x (incl h),even⟩)
      cases full:pol.full with
      | true=>
        have absent:¬∃o∈all,o%2=1 ∧ o≤341 ∧ o∉Nine.entries 1 sel bs:=by
          rintro ⟨o,om,par,oc,fresh⟩
          apply cheap ⟨o,om,par,fresh,?_⟩
          change low a0+(low a1+0)+o≤crowdPrice 2
          change low a0+(low a1+0)+4*2+2≤2*M at price
          simp [crowdPrice,nearPrice,full];omega
        obtain ⟨ev,sub,un,ct,par⟩:=cover_full_even nd (Nat.le_trans (broadMass full) whole) four
          (fun x h=>by have t:=(good x h).2.2.1;omega) absent
        exact finish sub un (by simpa [full] using ct) par
      | false=>
        have which:j=1∨j=4:=by
          have opts:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
          rcases opts with e|e|e|e|e <;> simp_all [d,Nine.gap]
        have size:18≤group.length:=by
          have h:crowdDemand j=18:=by rcases which with e|e <;> simp [crowdDemand,flexDemand,e,full]
          omega
        let z:=group.get ⟨2,by omega⟩
        let last:=group.get ⟨17,by omega⟩
        have gz:z∈group:=List.get_mem ..
        have gl:last∈group:=List.get_mem ..
        have eg : ∀i∈group, high i=low i+2 ∧ low i%2=r :=
          fun i h=>by have t:=geom i h;rw [twoGap] at t;exact ⟨t.1,t.2.1⟩
        have sep:∀a∈group,∀b∈group,a<b → low a+4≤low b:=
          fun a ha b hb h=>abundant_gap_two h (label a ha) (label b hb) twoGap
        have spacing (i:Nat) (hi:i+4<group.length):
            low (group.get ⟨i,by omega⟩)+18≤low (group.get ⟨i+4,hi⟩):=by
          have apart:group.get ⟨i,by omega⟩+4*1≤group.get ⟨i+4,hi⟩:=
            abundant_stride (f:=fun x=>x) sorted (fun x _ y _ h=>by omega) i 4 hi
          exact four_block_spacing (by simpa using apart) (label _ (List.get_mem ..)) (label _ (List.get_mem ..)) twoGap
        have q0:=spacing 0 (by omega)
        have q4:=spacing 4 (by omega)
        have q8:=spacing 8 (by omega)
        have q12:=spacing 12 (by omega)
        have q1:=spacing 1 (by omega)
        have q5:=spacing 5 (by omega)
        have q9:=spacing 9 (by omega)
        have q13:=spacing 13 (by omega)
        have q2:=spacing 2 (by omega)
        have q6:=spacing 6 (by omega)
        have q10:=spacing 10 (by omega)
        have q16:=abundant_stride sorted sep 16 1 (by omega)
        have q14:=abundant_stride sorted sep 14 3 (by omega)
        simp only [Nat.reduceAdd,Nat.reduceMul] at q0 q1 q2 q4 q5 q6 q8 q9 q10 q12 q13 q14 q16
        have x0:low a0+76≤low last:=by dsimp only [a0,last];omega
        have x1:low a1+72≤low last:=by dsimp only [a1,last];omega
        have x2:low z+66≤low last:=by dsimp only [z,last];omega
        have endcap:=top last gl
        have endpair:=eg last gl
        rcases which with odd|even
        · have rr:r=1:=by simp [r,odd,Nine.residue]
          have mem:low z∈all:=inside (List.mem_flatMap.mpr ⟨z,gz,by simp [low]⟩)
          have h01:=sep a0 h0 a1 h1 first
          have h12:low a1+4≤low z:=abundant_stride sorted sep 1 1 (by omega)
          have e0:=eg a0 h0
          have e1:=eg a1 h1
          have ez:=eg z gz
          have fresh:low z∉Nine.entries 1 sel bs:=by
            change low z∉[low a0,high a0,low a1,high a1]
            simp only [List.mem_cons,List.mem_nil_iff,or_false];omega
          exact False.elim (cheap ⟨low z,mem,by omega,fresh,by simp [budget,crowdPrice,nearPrice,full];omega⟩)
        · have rr:r=0:=by simp [r,even,Nine.residue]
          have ev:∀x∈Nine.entries 1 sel bs,x%2=0:=by
            intro x hx
            obtain ⟨b,hb,e⟩:=Nine.entry_mem hx
            have p:=eg b (bsIn hb)
            rcases e with e|e <;> change _ at e <;> first | change x=low b at e | change x=high b at e
            all_goals omega
          have absent:¬∃o∈all,o%2=1 ∧ o≤323 ∧ o∉Nine.entries 1 sel bs:=by
            rintro ⟨o,om,par,oc,fresh⟩
            exact cheap ⟨o,om,par,fresh,by simp [budget,crowdPrice,nearPrice,full];omega⟩
          obtain ⟨vals,sub,un,ct,par⟩:=sparse_even_count nd (Nat.le_trans (sparseMass full) whole)
            (fun x h=>by
              have v:=good x h
              have sp:0<(x-W)%9:=v.2.2.2.resolve_left (by change ¬pol.full=true;rw [full];decide)
              rw [precise] at sp
              exact ⟨by omega,sp⟩) ev absent
          exact finish sub un (by simpa [full] using ct) par
  · have opts:j=2∨j=3:=by
      have all:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
      rcases all with e|e|e|e|e <;> simp_all [d,Nine.gap]
    have rr:UnitResidue 3 r:=by
      have hj:j<4:=by omega
      simpa only [←three,d,r] using Nine.unit_kind j hj
    have rmod:r%3=r:=by rcases opts with e|e <;> simp [r,e,Nine.residue]
    have e0:=geom a0 h0
    have e1:=geom a1 h1
    rw [three] at e0 e1
    have distance:low a0+9≤low a1:=reserve_distance first (label _ h0) (label _ h1) three
    have endcap:=top a1 h1
    have sp:low a0+(low a1+0)≤751:=by omega
    have strong (f:pol.full=true) (sz:H=120):low a0+(low a1+0)≤625:=by
      have many:10≤group.length:=by
        have reg:crowdDemand j=10:=by rcases opts with e|e <;> simp [crowdDemand,e,f,sz]
        omega
      let last:=group.get ⟨9,by omega⟩
      have mem:last∈group:=List.get_mem ..
      have sep:∀i∈group,∀j'∈group,i<j'→low i+9≤low j':=
        fun i hi j' hj lt=>reserve_distance lt (label i hi) (label j' hj) three
      have gap0:=abundant_stride sorted sep 0 9 (by omega)
      have gap1:=abundant_stride sorted sep 1 8 (by omega)
      have v:=top last mem
      have geomLast:high last=low last+3:=by simpa only [three] using (geom last mem).1
      change low a0+9*9≤low last at gap0
      change low a1+8*9≤low last at gap1
      omega
    have ingredients (u v:Nat) (gu:u∈all) (gv:v∈all):[u,v]++Nine.entries 1 sel bs⊆all:=by
      intro x hx
      simp only [List.cons_append,List.nil_append,List.mem_cons] at hx
      rcases hx with rfl|rfl|h
      · exact gu
      · exact gv
      · exact cert h
    have points:∀i∈bs,high i=low i+3:=fun i h=>by simpa only [three] using (geom i (bsIn h)).1
    by_cases mixed:Mixed all (Nine.entries 1 sel bs)
    · left
      obtain ⟨u,gu,v,gv,ua,va,nu,nv,diff⟩:=mixed
      have ne:u≠v:=by intro eq;exact diff (eq ▸ rfl)
      have ub: u≤383:=by have h:=(good u gu).2.2.1;omega
      have vb: v≤383:=by have h:=(good v gv).2.2.1;omega
      have uniq:([u,v]++Nine.entries 1 sel bs).Nodup:=by simp [ne,ua,va,unique]
      apply cover_seed (d:=3) (r:=1) (cap:=383) (allowance:=383) (bs:=bs) (sel:=sel) (res:=[u,v]) stock
        (Nine.unit_kind 2 (by decide)) (by decide) rfl (Harvest.covers_mixed ub vb nu nv diff)
        (by decide) ltSeeds (ingredients u v gu gv) uniq points (by omega) ?_ ?_ (by cases e:pol.full <;> simp [coverReserve,e])
      · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
      · intro _;change low a0+(low a1+0)+383≤crowdPrice 3
        by_cases h:pol.full=true ∧ H=120
        · have z:=strong h.1 h.2;simp [crowdPrice,h.1,h.2];omega
        · rw [show crowdPrice 3=nearPrice 3 by simp [crowdPrice,h]];cases e:pol.full <;> simp [nearPrice,e] <;> omega
    · let cap:Nat:=if pol.full then 245 else 266
      by_cases cheap:CheapTwo all (Nine.entries 1 sel bs) cap
      · left
        obtain ⟨u,gu,v,gv,ne,ua,va,ub,vb,e,pos⟩:=cheap
        have unitReserve:UnitResidue 3 (u%3):=by
          have h:u%3=1∨u%3=2:=by omega
          rcases h with h|h
          · rw [h];exact Nine.unit_kind 2 (by decide)
          · rw [h];exact Nine.unit_kind 3 (by decide)
        have uniq:([u,v]++Nine.entries 1 sel bs).Nodup:=by simp [ne,ua,va,unique]
        apply cover_same (d:=3) (r:=u%3) (cap:=cap) (bs:=bs) (sel:=sel) (res:=[u,v]) stock
          unitReserve (by decide) rfl ?_ ltSeeds (ingredients u v gu gv) uniq points (by dsimp [cap];split <;> omega) ?_ ?_ (by change u+(v+0)≤coverReserve 3;cases h:pol.full <;> simp [coverReserve,cap,h] at ub vb ⊢ <;> omega)
        · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
        · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
        · intro _;change low a0+(low a1+0)+(u+(v+0))≤crowdPrice 3
          by_cases h:pol.full=true ∧ H=120
          · have z:=strong h.1 h.2
            simp [crowdPrice,cap,h.1,h.2] at ub vb ⊢
            omega
          · rw [show crowdPrice 3=nearPrice 3 by simp [crowdPrice,h]];cases e:pol.full <;> simp [nearPrice,cap,e] at ub vb ⊢ <;> omega
      · right;right
        have four:(Nine.entries 1 sel bs).length=4:=by rw [Nine.entries_length,len]
        let lim:Nat:=if pol.full then 46 else 39
        have highCount (t:Nat) (ht:t=1∨t=2):((List.range 384).filter (fun x=>decide (cap<x ∧ x%3=t))).length≤lim:=by
          cases e:pol.full <;> rcases ht with rfl|rfl <;> simp only [cap,lim,e,Bool.false_eq_true,ite_false,ite_true] <;> decide +kernel
        have stockSize:69+4+1+lim≤all.length:=by
          cases e:pol.full <;> simp [lim,e]
          · omega
          · have h:=broadMass e;omega
        obtain ⟨pool,subpool,un,pop,mult⟩:=near_count_at highCount nd stockSize four
          (fun x h=>by have h':=(good x h).2.2.1;omega) mixed cheap
        have hA : low a0∈all ∧ high a0∈all:=⟨inside (List.mem_flatMap.mpr ⟨a0,h0,by simp [low]⟩),inside (List.mem_flatMap.mpr ⟨a0,h0,by simp [high]⟩)⟩
        apply GridEven.near_thirds nlo nhi c k pool [low a0,high a0] pop un ?_ rr rfl ?_ ?_ ?_
        · intro x hx
          have v:=good x (subpool hx)
          exact ⟨by omega,by omega,mult x hx,v.1⟩
        · simp [show low a0≠high a0 by omega]
        · change low a0+(high a0+0)≤763;omega
        · intro x hx
          rcases (show x=low a0∨x=high a0 by simpa using hx) with rfl|rfl
          · have v:=good _ hA.1;exact ⟨v.1,by omega,by omega,by omega⟩
          · have v:=good _ hA.2;exact ⟨v.1,by omega,by omega,by omega⟩
def coverCut [p:Policy] (d:Nat) := if p.full then (if d=3 then 351 else 350) else 361
def coverRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ (crowdPrice d+Cover.totalCost (coverCut d) d r≤lo ∨ Cover.combined (coverCut d) d r≤lo) ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (coverRoute lo hi d r) := by
  unfold coverRoute;dsimp only;split <;>infer_instance
end TargetSums.S6733.Grid
namespace TargetSums.S6733.Grid
open PackedPairs Nine
end TargetSums.S6733.Grid
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
namespace TargetSums.S6733.Harvest
open TargetSums.S6733.PackedPairs
theorem continuous_one_less {ok:Nat→Prop} {chosen rest:List Nat} {base d allowance len:Nat}
    (large:1<d) (nd:(chosen++rest).Nodup) (cover:Covers d allowance chosen)
    (good:∀x∈chosen,ok x) (prog:Prog ok (chosen++rest) base d len) :
    ∀ n,base+allowance-1≤n → n≤base+d*len → Made ok rest n:=by
  intro n lo hi
  have dp:0<d:=by omega
  obtain ⟨oneVals,_,oneResidue,oneCap⟩:=cover 1
  rw [Nat.mod_eq_of_lt large] at oneResidue
  have haveOne:0<allowance:=by
    have le:=Nat.mod_le oneVals.sum d
    omega
  obtain ⟨zs,sub,rmod,bound⟩:=cover (n-base)
  let s:=zs.sum
  have sn:s≤n-base:=by
    change zs.sum≤n-base
    apply Classical.byContradiction
    intro tooBig
    have off:zs.sum-(n-base)=1:=by omega
    have divides:=Nat.sub_mod_eq_zero_of_mod_eq rmod
    rw [off,Nat.mod_eq_of_lt large] at divides
    omega
  have dz:(n-base-s)%d=0:=Nat.sub_mod_eq_zero_of_mod_eq rmod.symm
  have eq:=Nat.mod_add_div (n-base-s) d
  rw [dz,Nat.zero_add] at eq
  let i:=(n-base-s)/d
  have eq' : d*i=n-base-s := eq
  have ic : i≤len := by
    apply Nat.le_of_mul_le_mul_left (c:=d)
    · omega
    · exact dp
  have result:=add_selected (prog i ic) nd sub good
  change Made ok rest (base+d*i+s) at result
  exact (show base+d*i+s=n by omega) ▸ result
end TargetSums.S6733.Harvest
namespace TargetSums.S6733.Grid.Margin
open PackedPairs Nine
def coverRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ (crowdPrice d+Cover.totalCost (coverCut d) d r≤lo+1 ∨ Cover.combined (coverCut d) d r≤lo+1) ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (coverRoute lo hi d r) := by
  unfold coverRoute;dsimp only;split <;>infer_instance
private theorem cover_mass [Setting] [Policy] {xs:List Nat} (nd:xs.Nodup)
    (bnd:∀x∈xs,W≤x ∧ permitted W x):guaranteed xs.length≤xs.sum:=by
  cases ww:broad
  · have weights:=Nine.allowed_mass nd (fun x hx=>⟨(bnd x hx).1,((bnd x hx).2).resolve_left (by rw [ww];decide)⟩)
    simpa [guaranteed,ww] using weights
  · simpa [guaranteed,ww] using distinct_weight (w:=W) nd (fun x hx=>(bnd x hx).1)
theorem margin_ready [cfg:Setting] [pol:Policy] (lo hi:Nat) (route:Nat→List (Nat×Nat)) (twoSeeds:Seeds=2) (room:M<lo) (origin:9≤W)
    (checked:∀i:Fin 4,0<i.val→coverRoute lo hi i.val (route i.val))
    {n:Nat} (lower:lo≤n) (upper:n≤hi) {c:Nat→Fin 3} (ready:CoverStock n c): Represented n c:=by
  obtain ⟨k,d,r,base,cap,allowance,res,pool,capBound,unit,smallD,nres,nd,resgood,coverage,reserved,maximum,frame,psize,pg,sharp,⟨up,uplen,upsum,upjoint,upsmall⟩,init,ilen,isum,idup,ibounds⟩:=ready
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  have dpos:=unit.1
  have dmax:=unit.2.1
  have rules:=checked ⟨d,by omega⟩ dpos
  by_cases one:d=1
  · subst d
    let sched:=route 1
    let t:=sched.length
    let l:=fiveRemaining 1 t
    let a:=endWidth sched Seeds
    let cost:=topCost t (tripCost 1 sched)
    change stepTrip 1 sched Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧ Sliding.Stop M W a l (lo-cost) hi at rules
    obtain ⟨yes,cheap,high,stop⟩:=rules
    obtain ⟨ys,top,fy,sz,minB,money,progress,saved,slen,ssum,sdup,sub⟩:=
      run_path (by decide:0<1) sched Seeds 0 yes frame (fun x hx=>(ibounds x (List.mem_append_right init hx)).2.2) (by omega) pg
    have count:l≤ys.length:=by dsimp [l,fiveRemaining,t];omega
    let stock:=ys.take l
    have take:stock.Sublist ys:=List.take_sublist ..
    have length:stock.length=l:=by simp [stock,List.length_take,Nat.min_eq_left count]
    let pick:=init++saved
    have size:pick.length=Seeds+t:=by simp [pick,ilen,slen,t]
    have weights:pick.sum=top:=by simp [pick,isum];omega
    have joint:(pick++ys).Nodup:=by
      change ((init++saved)++ys).Nodup
      rw [List.append_assoc]
      exact List.nodup_append.mpr ⟨(List.nodup_append.mp idup).1,sdup,
        fun x hx y hy=>(List.nodup_append.mp idup).2.2 x hx y (sub hy)⟩
    have incl:pick++ys⊆init++pool:=by
      change (init++saved)++ys⊆init++pool
      rw [List.append_assoc]
      intro v h
      rcases List.mem_append.mp h with u|v'
      · exact List.mem_append_left _ u
      · exact List.mem_append_right _ (sub v')
    have bounds (x:Nat) (hx:x∈pick++ys):W≤x ∧ x<M ∧ permitted W x:=ibounds x (incl hx)
    have posM:0<M:=by have k:=cfg.kpos;change 0<12*cfg.offset+18*cfg.k;omega
    have top1:=upper_mass posM (List.nodup_append.mp joint).1 (fun x hx=>(bounds x (List.mem_append_left ys hx)).2.1)
    rw [weights,size] at top1
    have top2:=upper_mass posM (List.nodup_append.mp idup).1 (fun x hx=>(ibounds x (List.mem_append_left pool hx)).2.1)
    rw [ilen,isum] at top2
    have up:top≤cost:=by
      change top≤min _ _
      apply Nat.le_min.mpr;constructor <;> omega
    have sl:(pick++stock).Sublist (pick++ys):=take.append_left pick
    have mass:=cover_mass (sl.nodup joint) (fun x hx=>⟨(bounds x (sl.subset hx)).1,(bounds x (sl.subset hx)).2.2⟩)
    rw [List.length_append,List.sum_append,weights,size,length] at mass
    have prog:Prog ok stock top 1 a:=by
      intro i hi
      obtain ⟨xs,un,v,tot⟩:=progress i hi
      exact ⟨xs,un,fun x hx=>⟨(v x hx).1.1,fun h=>(v x hx).2 (take.subset h)⟩,tot⟩
    exact made_represents (Sliding.finish stop (by omega) upper stock length (take.nodup fy.nodup)
       (fun x hx=>by have h:=fy.bound x (take.subset hx);exact ⟨(fy.good x (take.subset hx)).1,by simpa using h⟩)
       (by omega) prog)
  · simp only [coverRoute,ite_eq_right one] at rules
    obtain ⟨routeOK,low,high⟩:=rules
    have slots : (H-2*Seeds)*1≤pool.length+(d-1) := by
      simp only [Nat.mul_one] at psize ⊢;omega
    have ePool (x:Nat) (hx:x∈pool) : permitted W x:=(ibounds x (List.mem_append_right init hx)).2.2
    simp only [Nat.mul_one] at slots
    obtain ⟨ys,top,fy,sz,minB,money,jointPrice,progress,ended,saved,slen,ssum,sdup,sub⟩:=
      Cover.run dpos (coverCut d) (route d) routeOK frame ePool slots pg maximum uplen upsum upjoint upsmall
    have bounded (x:Nat) (hx:x∈ys) : (ok x ∧ x∉res) ∧ d*d≤x ∧ x<M:=by
      have bx:=fy.bound x hx
      simp only [Nat.mul_one] at bx
      have square:d*d≤3*3:=Nat.mul_le_mul smallD smallD
      exact ⟨fy.good x hx,by omega,bx.2⟩
    obtain ⟨rr,z,rsub,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=M) dpos fy.nodup bounded ended progress
    have clean : (res++rr).Nodup := List.nodup_append.mpr ⟨nd,rnd,by
      intro x hx y hy eq
      subst y
      exact (fy.good x (rsub hy)).2 hx⟩
    have actual : Prog ok (res++rr) top d z := by
      intro i ix
      obtain ⟨l,un,all,total⟩:=saturated i ix
      refine ⟨l,un,?_,total⟩
      intro x hx
      obtain ⟨⟨ox,rx⟩,yx⟩:=all x hx
      exact ⟨ox,fun h=>(List.mem_append.mp h).elim rx yx⟩
    have inter:=Harvest.continuous_one_less (by omega) clean coverage
      (fun x hx=>(resgood x hx).1) actual
    have wid:(top+allowance)+M≤top+d*z:=by
      have capSmall:=Nat.mul_le_mul_left (d-1) (show cap≤M by omega)
      have e:(d-1)*M+M=d*M:=by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
      have h:=Nat.mul_le_mul_left d reach
      omega
    have wid2:top+allowance-1+M≤top+d*z:=by omega
    have entire:=absorb wid2 rnd (fun x hx=>And.intro (fy.good x (rsub hx)).1
      (show x≤M by have v:=(fy.bound x (rsub hx)).2;simp only [Nat.mul_one] at v;omega)) inter
    let t:=(route d).length
    let l:=fiveRemaining d t
    change (crowdPrice d+Cover.totalCost (coverCut d) d (route d)≤lo+1 ∨ Cover.combined (coverCut d) d (route d)≤lo+1) at low
    change hi≤guaranteed (Seeds+t+l)+d*(endWidth (route d) Seeds) at high
    have count:l≤ys.length:=by dsimp [l,fiveRemaining,t];omega
    let pick:=init++saved
    have size:pick.length=Seeds+t:=by simp [pick,ilen,slen,t]
    have weights:pick.sum=top:=by simp [pick,isum];omega
    have joint:(pick++ys).Nodup:=by
      change ((init++saved)++ys).Nodup
      rw [List.append_assoc]
      exact List.nodup_append.mpr ⟨(List.nodup_append.mp idup).1,sdup,
        fun x hx y hy=> (List.nodup_append.mp idup).2.2 x hx y (sub hy)⟩
    have bounds (x:Nat) (hx:x∈pick++ys): W≤x ∧ x<M ∧ permitted W x := by
      apply ibounds
      change x∈(init++saved)++ys at hx
      rw [List.append_assoc] at hx
      rcases List.mem_append.mp hx with up|down
      · exact List.mem_append_left _ up
      · exact List.mem_append_right _ (sub down)
    have posM : 0<M:=by
      have k:=cfg.kpos
      change 0<12*cfg.offset+18*cfg.k
      omega
    have lowSum:=upper_mass posM (List.nodup_append.mp joint).1
      (fun x hx=>(bounds x (List.mem_append_left ys hx)).2.1)
    rw [weights,size] at lowSum
    have len:Seeds+t+l≤(pick++ys).length:=by rw [List.length_append,size];omega
    have capped:guaranteed (Seeds+t+l)≤(pick++ys).sum:=by
      cases ww:broad
      · have upperSum:=Nine.allowed_mass joint (fun x hx=>⟨(bounds x hx).1,
            ((bounds x hx).2.2).resolve_left (by rw [ww];decide)⟩)
        simpa [guaranteed,ww] using Nat.le_trans (Nine.packed_mono len) upperSum
      · have allSum:=distinct_weight (w:=W) joint (fun x hx=>(bounds x hx).1)
        have llo:=Nat.mul_le_mul_right W len
        have tri:=triangle_mono len
        simp only [guaranteed,ww,ite_true]
        omega
    rw [List.sum_append,weights] at capped
    have seedUpper:=upper_mass posM (List.nodup_append.mp idup).1
      (fun x hx=>by have z:=ibounds x (List.mem_append_left pool hx);simpa only [Nat.mul_one] using z.2.1)
    rw [ilen,isum] at seedUpper
    have seedCap:=sharp (by omega)
    have suff:top+allowance≤lo+1:=by rcases low with h|h <;> omega
    apply made_represents
    exact entire n (by omega) (by omega)
end TargetSums.S6733.Grid.Margin
namespace TargetSums.S6733.Grid.Margin
open PackedPairs Nine
theorem margin_combine [cfg:Setting] [pol:Policy] {lo hi n:Nat}
    (ceiling:M=384) (many:116≤H) (broadMass:pol.full=true→120≤H) (wlo:24≤W) (precise:W=24) (sparseMass:pol.full=false→118≤H) (lo3:3649≤lo) (hi3:hi≤7021) (two:Seeds=2) (base:365≤lo) (room:M<lo) (origin:9≤W)
    (route:Nat→List (Nat×Nat)) (er:List (Nat×Nat))
    (regular:∀i:Fin 4,0<i.val→coverRoute lo hi i.val (route i.val))
    (norm:coverFallback lo hi er)
    (a:lo≤n) (b:n≤hi) (c:Nat→Fin 3) (no:¬Represented n c) (which:Fin 3) (pool:List Nat)
    (need:4*K+(crowdDemand 0-1)+(crowdDemand 1-1)+(crowdDemand 2-1)+(crowdDemand 3-1)+(crowdDemand 4-1)<(smallStock c which).length) (total:H≤pool.length) (nd:pool.Nodup)
    (inc:smallStock c which⊆pool) (good:∀x∈pool,c x=which ∧ W≤x ∧ x<M ∧ permitted W x) : False := by
  rcases cover_choose (by omega:M<n) (by omega) (by omega) wlo precise sparseMass two ceiling many broadMass c which pool need total nd inc good with ready|(⟨k,all,cnt,un,sites,even⟩|done)
  · exact no (margin_ready lo hi route two room origin regular a b ready)
  · letI alt : Policy := ⟨(if pol.full then 95 else 91),pol.full⟩
    have stock:Stocked n c k all:=⟨cnt,un,sites⟩
    change GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
      hi≤2*(((if pol.full then 95 else 91)-er.length)*GridEven.EW+triangle ((if pol.full then 95 else 91)-er.length)+GridEven.EM) at norm
    by_cases parity:n%2=0
    · exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even (o:=0) (Or.inl ⟨rfl,parity⟩))
    · have odd:n%2=1:=by omega
      obtain ⟨m,ne⟩:=(show ∀ k:Fin 3, ∃ m:Fin 3, m≠k by decide) k
      obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.S6733.localized_odd_sums.2 n (by omega) odd c no m
      obtain ⟨y,hy,col⟩:=both k ne.symm
      have site:=loc y hy
      exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even
        (Or.inr ⟨odd,site.1,site.2.2.1,col⟩))
  · exact no done
end TargetSums.S6733.Grid.Margin
namespace TargetSums.D6733
open TargetSums.S6733 TargetSums.S6733.PackedPairs
def bucket (xs:List Nat) (r:Nat) := xs.filter (fun v => decide (v%3=r))
theorem member {xs:List Nat} {x r:Nat} (h:x∈bucket xs r) : x∈xs ∧ x%3=r := by
  simpa [bucket] using List.mem_filter.mp h
theorem counts3 (xs:List Nat) :
    (bucket xs 0).length+(bucket xs 1).length+(bucket xs 2).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have cases : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    rcases cases with e|e|e <;> simp [bucket,e] at * <;> omega
theorem residue_sum (xs:List Nat) (r:Nat) (same:∀ x∈xs,x%3=r) :
    xs.sum%3=(xs.length*r)%3 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=same x (by simp)
    have next:=ih (fun v h=>same v (by simp [h]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    calc
      (x+xs.sum)%3 = (x%3+xs.sum%3)%3 := Nat.add_mod _ _ _
      _ = (xs.length*r+r)%3 := by
        rw [hx,next,Nat.add_comm]
        exact Nat.mod_add_mod _ _ _
theorem extras [cfg:Setting] {xs:List Nat} (nd:xs.Nodup) (many:84≤xs.length)
    (only:(bucket xs 0).length≤80) (bounds:∀ x∈xs,24≤x ∧ x≤383) (n:Nat) :
    ∃ ys:List Nat, ys.Nodup ∧ ys⊆xs ∧ 288≤ys.sum ∧ ys.sum≤5362 ∧ ys.sum%3=n%3 := by
  have tally:=counts3 xs
  obtain ⟨r,hr,ct⟩ : ∃ r:Nat,(r=1 ∨ r=2) ∧ 2≤(bucket xs r).length := by
    by_cases a:2≤(bucket xs 1).length
    · exact ⟨1,Or.inl rfl,a⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
  have table : ∀ r z:Fin 3, r.val≠0 → ∃ m:Fin 3,(m.val*r.val)%3=z.val := by decide
  have rlt:r<3 := by omega
  obtain ⟨m,how⟩:=table ⟨r,rlt⟩ ⟨n%3,by omega⟩ (by change r≠0;omega)
  let some := (bucket xs r).take m.val
  have len:some.length=m.val := by simp [some,Nat.min_eq_left (show m.val≤(bucket xs r).length by omega)]
  have sub:some⊆bucket xs r := (List.take_sublist ..).subset
  have sx:some⊆xs := fun v hv=>(member (sub hv)).1
  have sdeep:some.Nodup := (List.take_sublist ..).nodup (nd.filter _)
  obtain ⟨rest,perm⟩ := extract sdeep sx
  have restCount:=perm.length_eq
  simp only [List.length_append,len] at restCount
  have tally2:=counts3 rest
  obtain ⟨u,uc⟩ : ∃ u,12≤(bucket rest u).length := by
    by_cases a:12≤(bucket rest 0).length
    · exact ⟨0,a⟩
    by_cases a:12≤(bucket rest 1).length
    · exact ⟨1,a⟩
    · exact ⟨2,by omega⟩
  let dozen := (bucket rest u).take 12
  have dl:dozen.length=12 := by simp [dozen,Nat.min_eq_left uc]
  have ds:dozen⊆bucket rest u := (List.take_sublist ..).subset
  have dr:dozen⊆rest := fun v hv=>(member (ds hv)).1
  have parts := List.nodup_append.mp (perm.nodup_iff.mp nd)
  have dd:dozen.Nodup := (List.take_sublist ..).nodup (parts.2.1.filter _)
  have joint:(some++dozen).Nodup := List.nodup_append.mpr ⟨sdeep,dd,fun x hx y hy=>parts.2.2 x hx y (dr hy)⟩
  have all:(some++dozen)⊆xs := by
    intro v hv;rcases List.mem_append.mp hv with left|right
    · exact sx left
    · exact perm.symm.subset (List.mem_append_right some (dr right))
  have lower:=PackedPairs.sum_ge (xs:=dozen) (v:=24) (fun x hx=>(bounds x (all (List.mem_append_right some hx))).1)
  have upper:=PackedPairs.sum_le (xs:=some++dozen) (v:=383) (fun x hx=>(bounds x (all hx)).2)
  have little:=residue_sum some r (fun x hx=>(member (sub hx)).2)
  have zeros:=residue_sum dozen u (fun x hx=>(member (ds hx)).2)
  rw [dl] at zeros lower;rw [len] at little
  have dz:dozen.sum%3=0:=by omega
  change (m.val*r)%3=n%3 at how
  refine ⟨_,joint,all,?_,?_,?_⟩
  · rw [List.sum_append];omega
  · rw [List.length_append,len,dl] at upper;omega
  · rw [List.sum_append,Nat.add_mod,little,how,dz,Nat.add_zero,Nat.mod_mod]
end TargetSums.D6733
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace TargetSums.D6733
open TargetSums.S6733 TargetSums.S6733.PackedPairs TargetSums.S6733.Grid
local instance geometry : Setting := ⟨20,2,2,0,by decide,by decide⟩
def sparse := blocks.flatMap (Nine.five 1)
def railSites := units.map (3*·)
theorem arrangement : (sparse++railSites).Perm interval := by decide +kernel
theorem count_zero : (bucket sparse 0).length=80 := by decide +kernel
theorem unique : (sparse++railSites).Nodup := by decide +kernel
theorem units_len : units.length=40 := by decide
theorem grid_bounds : ∀ v∈railSites,24≤v ∧ v≤383 := by decide +kernel
theorem scale_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,Nat.mul_add]
theorem exceptional {n:Nat} (lo:5578≤n) (hi:n≤7021) (c:Nat→Fin 3) (k:Fin 3)
    (size:122≤(bigStock c k).length) (few: (smallStock c k).length≤85)
    (enough:84≤(smallStock c k).length) : Represented n c := by
  let keep := fun v : Nat => c (3*v) == k
  let color := fun v : Nat => c v == k
  let small := smallStock c k
  have base : small = sparse.filter color := rfl
  have nodes := (arrangement.filter color).length_eq
  rw [List.filter_append,List.length_append,←base] at nodes
  change small.length + (railSites.filter color).length = (bigStock c k).length at nodes
  have across : (railSites.filter color).length=(units.filter keep).length := by
    simp [railSites,keep,color,List.filter_map,Function.comp_def]
  have total := (List.filter_append_perm keep units).length_eq
  rw [List.length_append,units_len] at total
  rw [across] at nodes
  have holes : (units.filter (fun x=>!keep x)).length≤3 := by change small.length≤85 at few;omega
  have smallSub : small⊆sparse := fun v h=>(List.mem_filter.mp (base ▸ h)).1
  have ns:small.Nodup := small_unique c k
  have bound0:(bucket small 0).length≤80 := by
    rw [←count_zero]
    have clean : (bucket small 0).Nodup := ns.filter _
    exact clean.length_le_of_subset (List.filter_subset _ smallSub)
  have goodSmall (v:Nat) (hv:v∈small) : c v=k ∧ 24≤v ∧ v≤383 := by
    obtain ⟨col,L,U,_⟩:=small_info hv
    change 24≤v at L;change v<384 at U
    exact ⟨col,L,by omega⟩
  obtain ⟨extra,ndExtra,fromSmall,lb,ub,residue⟩:=extras ns enough bound0 (fun v hv=>(goodSmall v hv).2) n
  let s:=(n-extra.sum)/3
  have eq:3*s+extra.sum=n := by dsimp [s];omega
  obtain ⟨part,inside,amount⟩:=rail_interval keep holes s (by omega) (by omega)
  let grid:=part.map (3*·)
  have pg : part.Sublist units := inside.trans (List.filter_sublist ..)
  have gridIn : grid.Sublist railSites := pg.map (3*·)
  have uniq:=List.nodup_append.mp unique
  have together:(extra++grid).Nodup := List.nodup_append.mpr ⟨ndExtra,gridIn.nodup uniq.2.1,fun x hx y hy=>uniq.2.2 x (smallSub (fromSmall hx)) y (gridIn.subset hy)⟩
  have gridCol (x:Nat) (hx:x∈grid) : c x=k := by
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
    have keepv:= (List.mem_filter.mp (inside.subset hv)).2
    exact beq_iff_eq.mp keepv
  apply PackedPairs.made_represents (k:=k)
  refine ⟨extra++grid,together,?_,?_⟩
  · intro x hx
    have mem : 0<x ∧ x<n ∧ c x=k := by
      rcases List.mem_append.mp hx with a|b
      · obtain ⟨who,L,H⟩:=goodSmall x (fromSmall a)
        exact ⟨by omega,by omega,who⟩
      · obtain ⟨L,H⟩:=grid_bounds x (gridIn.subset b)
        exact ⟨by omega,by omega,gridCol x b⟩
    exact ⟨mem,by simp⟩
  · rw [List.sum_append];change extra.sum+(part.map (3*·)).sum=n
    rw [scale_sum,amount];omega
end TargetSums.D6733
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid.Margin
open PackedPairs Nine
section
variable [cfg:Setting] [pol:Policy]
end
end TargetSums.S6733.Grid.Margin
set_option maxRecDepth 80000
set_option maxHeartbeats 90000000
namespace TargetSums.D6733
def highSites (r : Nat) := (List.range 384).filter (fun x => decide (222<x ∧ x%3=r))
def highSegment := (2^4422-1) <<< 2600
namespace Blocks
def Below (a b : Nat) := ∀ s, a.testBit s = true → b.testBit s = true

theorem addBelow {a b : Nat} (h : Below a b) (x : Nat) : Below (add a x) (add b x) := by
  intro s bit
  simp only [add, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at bit ⊢
  exact bit.elim (fun y => Or.inl (h _ y)) (fun y => Or.inr ⟨y.1, h _ y.2⟩)

theorem leftBelow {u v a : Nat} (h : Below u a) : Below (u &&& v) a := by
  intro s bit
  rw [Nat.testBit_and, Bool.and_eq_true] at bit
  exact h s bit.1

theorem rightBelow {u v a : Nat} (h : Below v a) : Below (u &&& v) a := by
  intro s bit
  rw [Nat.testBit_and, Bool.and_eq_true] at bit
  exact h s bit.2

def step : List Nat → (Nat → Nat) → Nat → Nat
  | [], f, h => f h
  | x::xs, f, 0 => step xs (fun j => add (f j) x) 0
  | x::xs, f, h+1 => step xs (fun j => add (f j) x) (h+1) &&& step xs f h

theorem step_sound (keep : Nat → Bool) (xs : List Nat) (f : Nat → Nat) (a h j : Nat)
    (balance : (xs.filter (fun x => !keep x)).length + j = h) (base : Below (f j) a) :
    Below (step xs f h) (finish (xs.filter keep) a) := by
  induction xs generalizing a f h with
  | nil => simpa [step, finish, ←balance] using base
  | cons x xs ih =>
    cases k : keep x
    · have e : (xs.filter (fun x => !keep x)).length + 1 + j = h := by simpa [k] using balance
      cases h with
      | zero => omega
      | succ t =>
        simp only [step, List.filter_cons, k, Bool.false_eq_true, ↓reduceIte]
        exact rightBelow (ih f a t (by omega) base)
    · have e : (xs.filter (fun x => !keep x)).length + j = h := by simpa [k] using balance
      have result := ih (fun l => add (f l) x) (add a x) h e (addBelow base x)
      cases h with
      | zero => simpa [step, k, finish] using result
      | succ t =>
        simp only [step, List.filter_cons, k, ↓reduceIte, finish]
        exact leftBelow result

def flat : List (List Nat) → List Nat
  | [] => []
  | b::bs => flat bs ++ b

def stock : List (List Nat) → Nat → Nat
  | [], _ => 1
  | b::bs, h => step b (stock bs) h

theorem finish_join (u v : List Nat) (a : Nat) : finish (u++v) a = finish v (finish u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons x u ih => exact ih (add a x)

theorem stock_sound (keep : Nat → Bool) (bs : List (List Nat)) (h : Nat)
    (few : ((flat bs).filter (fun x => !keep x)).length ≤ h) :
    Below (stock bs h) (finish ((flat bs).filter keep) 1) := by
  induction bs generalizing h with
  | nil => exact fun _ bit => bit
  | cons b bs ih =>
    simp only [flat, List.filter_append, List.length_append] at few
    simp only [flat, stock, List.filter_append, finish_join]
    let j := h - (b.filter (fun x => !keep x)).length
    apply step_sound keep b (stock bs) _ h j
    · dsimp [j]; omega
    · apply ih; dsimp [j]; omega
def batches (r : Nat) :=
  (List.range 7).reverse.map (fun k => ((highSites r).drop (8*k)).take 8)
theorem present (r : Nat) (hr : r=1 ∨ r=2) : flat (batches r) = highSites r := by
  rcases hr with rfl | rfl <;> decide +kernel
theorem lowMask : (stock (batches 1) 3 &&& highSegment) = highSegment := by decide +kernel
theorem highMask : (stock (batches 2) 3 &&& highSegment) = highSegment := by decide +kernel
theorem robust_interval (r : Nat) (rr : r=1 ∨ r=2) (keep : Nat → Bool)
    (few : ((highSites r).filter (fun x => !keep x)).length ≤ 3)
    (n : Nat) (lo : 2600≤n) (hi : n≤7021) :
    ∃ xs : List Nat, xs.Sublist ((highSites r).filter keep) ∧ xs.sum=n := by
  have cert : stock (batches r) 3 &&& highSegment = highSegment := Or.elim rr (fun e => e ▸ lowMask) (fun e => e ▸ highMask)
  have bit := congrArg (fun a : Nat => a.testBit n) cert
  have yes : highSegment.testBit n = true := by
    simp only [highSegment,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  simp only [Nat.testBit_and,yes,Bool.and_true] at bit
  have guaranteed := stock_sound keep (batches r) 3 (by simpa [present r rr] using few)
  rw [present r rr] at guaranteed
  obtain ⟨t,first,xs,sub,val⟩ := recover _ _ _ (guaranteed n bit)
  have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp first
  exact ⟨xs,sub,by omega⟩
end Blocks
end TargetSums.D6733
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
namespace TargetSums.D6733
open S6733 S6733.PackedPairs
theorem high_stock {r n:Nat} (rr:r=1∨r=2) (lo:2600≤n) (hi:n≤7021)
    (c:Nat→Fin 3) (k:Fin 3) (all:List Nat) (nd:all.Nodup) (pop:120≤all.length)
    (good:∀x∈all,0<x ∧ x<384 ∧ c x=k) (agree:∀x∈all,x%3≠0→x%3=r)
    (fewSmall:¬∃u∈all,∃v∈all,u≠v ∧ u≤222 ∧ v≤222 ∧ u%3=r ∧ v%3=r) :
    Represented n c ∨ ∃ pool:List Nat,pool⊆all ∧ pool.Nodup ∧ 69≤pool.length ∧ ∀x∈pool,x%3=0 := by
  classical
  let nonzero:=fun x:Nat=>decide (x%3≠0)
  let nz:=all.filter nonzero
  let pool:=all.filter (fun x=>!nonzero x)
  have counts:nz.length+pool.length=all.length:=by
    simpa only [nz,pool,List.length_append] using (List.filter_append_perm nonzero all).length_eq
  by_cases enough:69≤pool.length
  · refine Or.inr ⟨pool,List.filter_sublist.subset,List.filter_sublist.nodup nd,enough,?_⟩
    intro x hx;simpa [pool,nonzero] using (List.mem_filter.mp hx).2
  left
  let below:=fun x:Nat=>decide (x≤222)
  let small:=nz.filter below
  let large:=nz.filter (fun x=>!below x)
  have nzn:nz.Nodup:=List.filter_sublist.nodup nd
  have sizes:small.length+large.length=nz.length:=by
    simpa only [small,large,List.length_append] using (List.filter_append_perm below nz).length_eq
  have nzMem (x) (hx:x∈nz): x∈all ∧ x%3=r := by
    have E:x∈all ∧ x%3≠0:=by simpa [nz,nonzero] using hx
    exact ⟨E.1,agree x E.1 E.2⟩
  have few:small.length≤1:=by
    have mem (x) (hx:x∈small):x∈all ∧ x%3=r ∧ x≤222:=by
      have hx':x∈nz ∧ x≤222:=by simpa [small,below] using hx
      have z:=nzMem x hx'.1
      exact ⟨z.1,z.2,hx'.2⟩
    have un:small.Nodup:=List.filter_sublist.nodup nzn
    cases e:small with
    | nil=>simp
    | cons a t=>cases t with
      | nil=>simp
      | cons b t=>
        have aa:=mem a (by simp [e])
        have bb:=mem b (by simp [e])
        have ne:a≠b:=by rw [e] at un;exact fun v=>(List.nodup_cons.mp un).1 (by simp [v])
        exact False.elim (fewSmall ⟨a,aa.1,b,bb.1,ne,aa.2.2,bb.2.2,aa.2.1,bb.2.1⟩)
  let use:=fun x:Nat=>decide (x∈all)
  have sub:large⊆(highSites r).filter use:=by
    intro x hx
    have hx':x∈nz ∧ 222<x:=by simpa [large,below] using hx
    have z:=nzMem x hx'.1
    have bound: x<384:=(good x z.1).2.1
    simp [highSites,use,z.1,z.2,hx'.2,bound]
  have cap:large.length≤((highSites r).filter use).length:=(List.filter_sublist.nodup nzn).length_le_of_subset sub
  have size:(highSites r).length=54:=by rcases rr with rfl|rfl <;> decide +kernel
  have total:= (List.filter_append_perm use (highSites r)).length_eq
  rw [List.length_append,size] at total
  have missing:((highSites r).filter (fun x=>!use x)).length≤3:=by omega
  obtain ⟨xs,sub,amount⟩:=Blocks.robust_interval r rr use missing n lo hi
  have unique:(highSites r).Nodup:=List.filter_sublist.nodup List.nodup_range
  apply PackedPairs.made_represents (k:=k)
  refine ⟨xs,sub.nodup (List.filter_sublist.nodup unique),?_,amount⟩
  intro x hx
  have inAll:x∈all:=of_decide_eq_true (List.mem_filter.mp (sub.subset hx)).2
  have h:=good x inAll
  exact ⟨⟨h.1,by omega,h.2.2⟩,by simp⟩
end TargetSums.D6733
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid.Rail
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def crowdDemand [p:Policy] (j:Nat) :=
  if p.full=true ∧ H=120 ∧ (j=2 ∨ j=3) then (if j=2 then 12 else 13) else if j=4 ∧ p.full=false then 19 else flexDemand j
def crowdPrice [p:Policy] (d:Nat) :=
  if d=3 ∧ p.full=true ∧ H=120 then 1000 else if d=2 ∧ p.full=false then 929 else nearPrice d
def CoverStock (n:Nat) (c:Nat→Fin 3) : Prop :=
  ∃ (k:Fin 3) (d r base cap allowance:Nat) (res pool:List Nat),
    let ok:=fun x=>0<x ∧ x<n ∧ c x=k
    let free:=fun x=>ok x ∧ x∉res
    cap<M ∧ UnitResidue d r ∧ d≤3 ∧ res.length=d-1 ∧ res.Nodup ∧
    (∀x∈res,ok x ∧ x≤cap) ∧ Harvest.Covers d allowance res ∧ allowance≤(d-1)*cap ∧ allowance≤coverReserve d ∧ Frame free 1 pool ∧
    H≤pool.length+2*Seeds+(d-1) ∧ Prog free pool base d Seeds ∧
    (1<d → base+allowance≤crowdPrice d) ∧
    (∃ up:List Nat, up.length=Seeds ∧ up.sum=base+Seeds*d ∧ (up++pool).Nodup ∧ (∀ x∈up,x<M)) ∧
    ∃ init:List Nat, init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
      ∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x
theorem cover_seed {n d r cap allowance:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (coverage:Harvest.Covers d allowance res) (perCap:allowance≤(d-1)*cap) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (boundCap:cap<M) (cheap:∀x∈res,x≤cap)
    (cost:1<d → (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+allowance≤crowdPrice d) (allowed:allowance≤coverReserve d) :
    CoverStock n c := by
  obtain ⟨tail,pm⟩:=extract clean colors
  let sites:=Nine.entries 1 sel bs++tail
  have total:all.Perm (res++sites):=by simpa only [List.append_assoc,sites] using pm
  have nd:=total.nodup_iff.mp stock.2.1
  let ok:=fun x=>0<x ∧ x<n ∧ c x=k
  let free:=fun x=>ok x ∧ x∉res
  have members (x) (hx:x∈res++sites):=stock.2.2 x (total.symm.subset hx)
  have fr:Frame free 1 sites:=by
    refine ⟨(List.nodup_append.mp nd).2.1,?_,?_⟩
    · intro x hx
      exact ⟨(members x (List.mem_append_right res hx)).1,
        fun hr=>(List.nodup_append.mp nd).2.2 x hr x hx rfl⟩
    · intro x hx
      have e:=members x (List.mem_append_right res hx)
      simpa only [Nat.mul_one] using And.intro e.2.1 e.2.2.1
  have start:Prog free sites 0 d 0:=by
    intro i h;have q:i=0:=by omega
    simpa [q] using zeroMade free sites
  obtain ⟨base,_,_,p,track,actual⟩:=Nine.seed_exact bs tail fr geometry 0 0 start
  obtain ⟨init,len,sum,un,sub⟩:=track
  have alen:=total.length_eq
  simp only [sites,List.length_append,Nine.entries_length,count,rlen] at alen
  have countAll:=stock.1
  refine ⟨k,d,r,base,cap,allowance,res,tail,boundCap,unit,smallD,rlen,(List.nodup_append.mp nd).1,?_,coverage,perCap,allowed,
    fr.restrict (fun x hx=>List.mem_append_right _ hx) (List.nodup_append.mp fr.nodup).2.1,
    by omega,by simpa [count] using p,?_,?_,init,len.trans count,by simpa using sum,un,?_⟩
  · intro x hx
    have z:=members x (List.mem_append_left _ hx)
    exact ⟨z.1,cheap x hx⟩
  · intro large
    rw [actual,Nat.zero_add]
    exact cost large
  · let up:=bs.map (fun b=>Nine.site 1 b (Nine.upper (sel b)))
    have sl:up.Sublist (Nine.entries 1 sel bs):=cover_upper_sublist bs sel
    have keep:(up++tail).Sublist sites:=sl.append_right tail
    refine ⟨up,by simp [up,count],?_,keep.nodup fr.nodup,?_⟩
    · have val:=cover_upper_sum bs sel geometry
      rw [count] at val
      dsimp only [up]
      omega
    · intro x hx
      have v:=fr.bound x (keep.subset (List.mem_append_left tail hx))
      simpa only [Nat.mul_one] using v.2
  · intro x hx
    exact (members x (List.mem_append_right res (sub hx))).2
theorem cover_same {n d r cap:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (rmod:∀x∈res,x%d=r%d) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (boundCap:cap<M) (cheap:∀x∈res,x≤cap)
    (cost:1<d → (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+res.sum≤crowdPrice d) (maximum:res.sum≤coverReserve d) :
    CoverStock n c := by
  have bound:=sum_le (xs:=res) cheap
  rw [rlen] at bound
  exact cover_seed (allowance:=res.sum) stock unit smallD rlen (Harvest.covers_same unit rlen rmod)
    bound count colors clean geometry boundCap cheap cost maximum
theorem cover_choose {n:Nat} (big:M<n) (nlo:3649≤n) (nhi:n≤7021) (wlo:24≤W) (precise:W=24) (sparseMass:pol.full=false→118≤H) (two:Seeds=2) (ceiling:M=384) (height:116≤H) (broadMass:pol.full=true→120≤H)
    (c:Nat→Fin 3) (k:Fin 3) (all:List Nat)
    (need:4*K+(crowdDemand 0-1)+(crowdDemand 1-1)+(crowdDemand 2-1)+(crowdDemand 3-1)+(crowdDemand 4-1)<(smallStock c k).length) (whole:H≤all.length) (nd:all.Nodup)
    (within:smallStock c k⊆all)
    (good:∀x∈all,c x=k ∧ W≤x ∧ x<M ∧ permitted W x) :
    CoverStock n c ∨ (CoverEven n c ∨ Represented n c) := by
  classical
  obtain ⟨j,sel,group,jl,sorted,glen,label,sub⟩ := abundant_groups crowdDemand c k need
  have inside:Nine.entries 1 sel group⊆all:=fun x hx=>within (sub hx)
  have wp:0<W:=Nat.mul_pos (by decide :0<12) cfg.wpos
  have stock:Stocked n c k all:=⟨whole,nd,by
    intro x hx
    have e:=good x hx
    exact ⟨⟨by omega,by omega,e.1⟩,e.2⟩⟩
  let d:=Nine.gap j
  let r:=Nine.residue j
  let low:=fun i=>Nine.site 1 i (Nine.lower (sel i))
  let high:=fun i=>Nine.site 1 i (Nine.upper (sel i))
  have geom (b) (hg:b∈group) : high b=low b+d ∧ low b%d=r ∧ high b%d=r := by
    have t:=(Nine.geometry 1 b (sel b) (sel b).isLt).2.2.2.2
    simpa only [label b hg,d,r,low,high] using t
  have contained {bs:List Nat} (incl:bs⊆group) : Nine.entries 1 sel bs⊆all := by
    intro x hx
    obtain ⟨b,mem,v⟩:=Nine.entry_mem hx
    apply inside
    apply List.mem_flatMap.mpr
    exact ⟨b,incl mem,by rcases v with v|v <;> simp [v]⟩
  have required:2≤crowdDemand j:=by
    unfold crowdDemand
    split
    · split <;> decide
    · split
      · decide
      · unfold flexDemand;split <;> first | decide | split <;> first | decide | split <;> decide
  have lowerG:2≤group.length:=by omega
  let a0:=group.get ⟨0,by omega⟩
  let a1:=group.get ⟨1,by omega⟩
  have h0:a0∈group:=List.get_mem ..
  have h1:a1∈group:=List.get_mem ..
  have first:a0<a1:=List.pairwise_iff_getElem.mp sorted 0 1 (by omega) (by omega) (by decide)
  let bs:List Nat:=[a0,a1]
  have len:bs.length=2:=rfl
  have ltSeeds:bs.length=Seeds:=len.trans two.symm
  have bsIn:bs⊆group:=by intro i hi;rcases (show i=a0 ∨ i=a1 by simpa [bs] using hi) with rfl|rfl <;> assumption
  have cert:=contained bsIn
  have unique:(Nine.entries 1 sel bs).Nodup:=Nine.entries_unique (by simp [bs,Nat.ne_of_lt first])
  have top (b) (hb:b∈group):high b<M:=by
    have e:high b∈Nine.entries 1 sel group:=List.mem_flatMap.mpr ⟨b,hb,by simp [high]⟩
    exact (good _ (inside e)).2.2.1
  have sizeD:=Nine.small_gap j
  have which:d=1∨d=2∨d=3:=by
    have opts:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases opts with e|e|e|e|e <;> simp [d,Nine.gap,e]
  rcases which with one|twoGap|three
  · left
    apply cover_same (d:=1) (r:=0) (cap:=0) (bs:=bs) (sel:=sel) (res:=[]) stock
      (Nine.unit_kind 0 (by decide)) (by decide) rfl (by simp) ltSeeds (by simpa using cert) (by simpa using unique)
      (fun i h=>by simpa only [one] using (geom i (bsIn h)).1) (by omega) (by simp) ?_ (by simp [coverReserve])
    omega
  · have points:∀i∈bs,high i=low i+2:=fun i h=>by simpa only [twoGap] using (geom i (bsIn h)).1
    have price:=seed_price (d:=2) len (by decide) unique
      (fun x h=>(good x (cert h)).2.2.1) points
      ⟨r,fun i h=>by simpa only [twoGap] using (geom i (bsIn h)).2.1⟩
    let budget:=fun o=>low a0+(low a1+0)+o≤crowdPrice 2
    by_cases cheap:∃o∈all,o%2=1 ∧ o∉Nine.entries 1 sel bs ∧ budget o
    · left
      obtain ⟨o,om,par,apart,paid⟩:=cheap
      have both:([o]++Nine.entries 1 sel bs)⊆all:=by
        intro x hx
        simp only [List.singleton_append,List.mem_cons] at hx
        exact hx.elim (fun e=>e ▸ om) (fun h=>cert h)
      apply cover_same (d:=2) (r:=1) (cap:=o) (bs:=bs) (sel:=sel) (res:=[o]) stock
        (Nine.unit_kind 1 (by decide)) (by decide) rfl (by simpa using par) ltSeeds both
        (by simpa using List.nodup_cons.mpr ⟨apart,unique⟩) points (good o om).2.2.1 (by simp) ?_ (by have v:=(good o om).2.2.1;simp [coverReserve];omega)
      intro _;exact paid
    · have four:(Nine.entries 1 sel bs).length=4:=by rw [Nine.entries_length,len]
      have finish {ev:List Nat} (incl:ev⊆all) (und:ev.Nodup) (cnt:(if pol.full then 95 else 91)≤ev.length) (even:∀x∈ev,x%2=0) :
          CoverStock n c ∨ CoverEven n c ∨ Represented n c:=
        Or.inr (Or.inl ⟨k,ev,cnt,und,fun x h=>stock.2.2 x (incl h),even⟩)
      cases full:pol.full with
      | true=>
        have absent:¬∃o∈all,o%2=1 ∧ o≤341 ∧ o∉Nine.entries 1 sel bs:=by
          rintro ⟨o,om,par,oc,fresh⟩
          apply cheap ⟨o,om,par,fresh,?_⟩
          change low a0+(low a1+0)+o≤crowdPrice 2
          change low a0+(low a1+0)+4*2+2≤2*M at price
          simp [crowdPrice,nearPrice,full];omega
        obtain ⟨ev,sub,un,ct,par⟩:=cover_full_even nd (Nat.le_trans (broadMass full) whole) four
          (fun x h=>by have t:=(good x h).2.2.1;omega) absent
        exact finish sub un (by simpa [full] using ct) par
      | false=>
        have which:j=1∨j=4:=by
          have opts:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
          rcases opts with e|e|e|e|e <;> simp_all [d,Nine.gap]
        have size:18≤group.length:=by
          have h:18≤crowdDemand j:=by rcases which with e|e <;> simp [crowdDemand,flexDemand,e,full]
          omega
        let z:=group.get ⟨2,by omega⟩
        let last:=group.get ⟨17,by omega⟩
        have gz:z∈group:=List.get_mem ..
        have gl:last∈group:=List.get_mem ..
        have eg : ∀i∈group, high i=low i+2 ∧ low i%2=r :=
          fun i h=>by have t:=geom i h;rw [twoGap] at t;exact ⟨t.1,t.2.1⟩
        have sep:∀a∈group,∀b∈group,a<b → low a+4≤low b:=
          fun a ha b hb h=>abundant_gap_two h (label a ha) (label b hb) twoGap
        have spacing (i:Nat) (hi:i+4<group.length):
            low (group.get ⟨i,by omega⟩)+18≤low (group.get ⟨i+4,hi⟩):=by
          have apart:group.get ⟨i,by omega⟩+4*1≤group.get ⟨i+4,hi⟩:=
            abundant_stride (f:=fun x=>x) sorted (fun x _ y _ h=>by omega) i 4 hi
          exact four_block_spacing (by simpa using apart) (label _ (List.get_mem ..)) (label _ (List.get_mem ..)) twoGap
        have q0:=spacing 0 (by omega)
        have q4:=spacing 4 (by omega)
        have q8:=spacing 8 (by omega)
        have q12:=spacing 12 (by omega)
        have q1:=spacing 1 (by omega)
        have q5:=spacing 5 (by omega)
        have q9:=spacing 9 (by omega)
        have q13:=spacing 13 (by omega)
        have q2:=spacing 2 (by omega)
        have q6:=spacing 6 (by omega)
        have q10:=spacing 10 (by omega)
        have q16:=abundant_stride sorted sep 16 1 (by omega)
        have q14:=abundant_stride sorted sep 14 3 (by omega)
        simp only [Nat.reduceAdd,Nat.reduceMul] at q0 q1 q2 q4 q5 q6 q8 q9 q10 q12 q13 q14 q16
        have x0:low a0+76≤low last:=by dsimp only [a0,last];omega
        have x1:low a1+72≤low last:=by dsimp only [a1,last];omega
        have x2:low z+66≤low last:=by dsimp only [z,last];omega
        have endcap:=top last gl
        have endpair:=eg last gl
        rcases which with odd|even
        · have rr:r=1:=by simp [r,odd,Nine.residue]
          have mem:low z∈all:=inside (List.mem_flatMap.mpr ⟨z,gz,by simp [low]⟩)
          have h01:=sep a0 h0 a1 h1 first
          have h12:low a1+4≤low z:=abundant_stride sorted sep 1 1 (by omega)
          have e0:=eg a0 h0
          have e1:=eg a1 h1
          have ez:=eg z gz
          have fresh:low z∉Nine.entries 1 sel bs:=by
            change low z∉[low a0,high a0,low a1,high a1]
            simp only [List.mem_cons,List.mem_nil_iff,or_false];omega
          exact False.elim (cheap ⟨low z,mem,by omega,fresh,by simp [budget,crowdPrice,nearPrice,full];omega⟩)
        · have rr:r=0:=by simp [r,even,Nine.residue]
          have more:19≤group.length:=by
            have h:crowdDemand j=19:=by simp [crowdDemand,even,full]
            omega
          let final:=group.get ⟨18,by omega⟩
          have gf:final∈group:=List.get_mem ..
          have moreGap:low last+4≤low final:=abundant_stride sorted sep 17 1 (by omega)
          have finalCap:=top final gf
          have finalGeom:=eg final gf
          have ev:∀x∈Nine.entries 1 sel bs,x%2=0:=by
            intro x hx
            obtain ⟨b,hb,e⟩:=Nine.entry_mem hx
            have p:=eg b (bsIn hb)
            rcases e with e|e <;> change _ at e <;> first | change x=low b at e | change x=high b at e
            all_goals omega
          have absent:¬∃o∈all,o%2=1 ∧ o≤323 ∧ o∉Nine.entries 1 sel bs:=by
            rintro ⟨o,om,par,oc,fresh⟩
            exact cheap ⟨o,om,par,fresh,by simp [budget,crowdPrice,nearPrice,full];omega⟩
          obtain ⟨vals,sub,un,ct,par⟩:=sparse_even_count nd (Nat.le_trans (sparseMass full) whole)
            (fun x h=>by
              have v:=good x h
              have sp:0<(x-W)%9:=v.2.2.2.resolve_left (by change ¬pol.full=true;rw [full];decide)
              rw [precise] at sp
              exact ⟨by omega,sp⟩) ev absent
          exact finish sub un (by simpa [full] using ct) par
  · have opts:j=2∨j=3:=by
      have all:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
      rcases all with e|e|e|e|e <;> simp_all [d,Nine.gap]
    have rr:UnitResidue 3 r:=by
      have hj:j<4:=by omega
      simpa only [←three,d,r] using Nine.unit_kind j hj
    have rmod:r%3=r:=by rcases opts with e|e <;> simp [r,e,Nine.residue]
    have e0:=geom a0 h0
    have e1:=geom a1 h1
    rw [three] at e0 e1
    have distance:low a0+9≤low a1:=reserve_distance first (label _ h0) (label _ h1) three
    have endcap:=top a1 h1
    have sp:low a0+(low a1+0)≤751:=by omega
    have abundant (f:pol.full=true) (sz:H=120): (if j=2 then 12 else 13)≤group.length:=by
      have eq:crowdDemand j=(if j=2 then 12 else 13):=by simp [crowdDemand,f,sz,opts]
      omega
    have sep:∀i∈group,∀j'∈group,i<j'→low i+9≤low j':=
      fun i hi j' hj lt=>reserve_distance lt (label i hi) (label j' hj) three
    have earlyCap (hj:j=2) (z) (hz:z∈group):low z≤376:=by
      have lab:Nine.kind z (sel z)=2:=(label z hz).trans hj
      have kindForm (x:Nat) (sx:x<6) (lab:Nine.kind z x=2) : x=2 ∧ z%2=0 := by
        have opts:x=0∨x=1∨x=2∨x=3∨x=4∨x=5:=by omega
        rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> by_cases parity:z%2=0 <;> by_cases quarter:z%4<2 <;> simp_all [Nine.kind]
      obtain ⟨src,par⟩:=kindForm (sel z) (sel z).isLt lab
      have eql:low z=25+9*(z/2):=by simp [low,src,Nine.lower,Nine.site,precise,par];omega
      have endcap:=top z hz
      have step:high z=low z+3:=by simpa only [three] using (geom z hz).1
      omega
    have strong (f:pol.full=true) (sz:H=120):low a0+(low a1+0)≤(if j=2 then 563 else 553):=by
      have many:=abundant f sz
      by_cases hj:j=2
      · simp only [hj,ite_true] at many ⊢
        let z:=group.get ⟨11,by omega⟩
        have mem:z∈group:=List.get_mem ..
        have g0:low a0+11*9≤low z:=abundant_stride sorted sep 0 11 (by omega)
        have g1:low a1+10*9≤low z:=abundant_stride sorted sep 1 10 (by omega)
        have bound:=earlyCap hj z mem
        omega
      · simp only [hj,ite_false] at many ⊢
        let z:=group.get ⟨12,by omega⟩
        have mem:z∈group:=List.get_mem ..
        have g0:low a0+12*9≤low z:=abundant_stride sorted sep 0 12 (by omega)
        have g1:low a1+11*9≤low z:=abundant_stride sorted sep 1 11 (by omega)
        have bound:=top z mem
        have step:high z=low z+3:=by simpa only [three] using (geom z mem).1
        omega
    have ingredients (u v:Nat) (gu:u∈all) (gv:v∈all):[u,v]++Nine.entries 1 sel bs⊆all:=by
      intro x hx
      simp only [List.cons_append,List.nil_append,List.mem_cons] at hx
      rcases hx with rfl|rfl|h
      · exact gu
      · exact gv
      · exact cert h
    have points:∀i∈bs,high i=low i+3:=fun i h=>by simpa only [three] using (geom i (bsIn h)).1
    by_cases mixed:Mixed all (Nine.entries 1 sel bs)
    · left
      obtain ⟨u,gu,v,gv,ua,va,nu,nv,diff⟩:=mixed
      have ne:u≠v:=by intro eq;exact diff (eq ▸ rfl)
      have ub: u≤383:=by have h:=(good u gu).2.2.1;omega
      have vb: v≤383:=by have h:=(good v gv).2.2.1;omega
      have uniq:([u,v]++Nine.entries 1 sel bs).Nodup:=by simp [ne,ua,va,unique]
      apply cover_seed (d:=3) (r:=1) (cap:=383) (allowance:=383) (bs:=bs) (sel:=sel) (res:=[u,v]) stock
        (Nine.unit_kind 2 (by decide)) (by decide) rfl (Harvest.covers_mixed ub vb nu nv diff)
        (by decide) ltSeeds (ingredients u v gu gv) uniq points (by omega) ?_ ?_ (by cases e:pol.full <;> simp [coverReserve,e])
      · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
      · intro _;change low a0+(low a1+0)+383≤crowdPrice 3
        by_cases h:pol.full=true ∧ H=120
        · have z:=strong h.1 h.2;simp [crowdPrice,h.1,h.2];split at z <;> omega
        · rw [show crowdPrice 3=nearPrice 3 by simp [crowdPrice,h]];cases e:pol.full <;> simp [nearPrice,e] <;> omega
    · let tight:=pol.full=true ∧ H=120 ∧ 222<low a0
      let cap:Nat:=if tight then 222 else if pol.full then 245 else 266
      have capBound:cap≤(if pol.full then 245 else 266):=by
        by_cases t:tight <;> cases f:pol.full <;> simp [cap,t,f]
      have ceilingA:cap≤266:=by cases f:pol.full <;> simp [f] at capBound <;> omega
      have agree (f:pol.full=true) (sz:H=120):∀x∈all,x%3≠0→x%3=r:=by
        have enough:=abundant f sz
        have sz2:2<group.length:=by split at enough <;> omega
        let z:=group.get ⟨2,sz2⟩
        have mem:z∈group:=List.get_mem ..
        have rz:low z%3=r:=by simpa only [three] using (geom z mem).2.1
        have nr:r≠0:=by rcases opts with e|e <;> simp [r,e,Nine.residue]
        have x0:low a0+18≤low z:=abundant_stride sorted sep 0 2 (by omega)
        have x1:low a1+9≤low z:=abundant_stride sorted sep 1 1 (by omega)
        have apart:low z∉Nine.entries 1 sel bs:=by
          change low z∉[low a0,high a0,low a1,high a1]
          simp only [List.mem_cons,List.mem_nil_iff,or_false];omega
        have belongs:low z∈all:=inside (List.mem_flatMap.mpr ⟨z,mem,by simp [low]⟩)
        intro x hx nz
        by_cases used:x∈Nine.entries 1 sel bs
        · change x∈[low a0,high a0,low a1,high a1] at used
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at used
          rcases used with e|e|e|e <;> omega
        · apply Classical.byContradiction
          intro diff
          exact mixed ⟨x,hx,low z,belongs,used,apart,nz,by omega,by omega⟩
      by_cases cheap:CheapTwo all (Nine.entries 1 sel bs) cap
      · left
        obtain ⟨u,gu,v,gv,ne,ua,va,ub,vb,e,pos⟩:=cheap
        have unitReserve:UnitResidue 3 (u%3):=by
          have h:u%3=1∨u%3=2:=by omega
          rcases h with h|h
          · rw [h];exact Nine.unit_kind 2 (by decide)
          · rw [h];exact Nine.unit_kind 3 (by decide)
        have uniq:([u,v]++Nine.entries 1 sel bs).Nodup:=by simp [ne,ua,va,unique]
        apply cover_same (d:=3) (r:=u%3) (cap:=cap) (bs:=bs) (sel:=sel) (res:=[u,v]) stock
          unitReserve (by decide) rfl ?_ ltSeeds (ingredients u v gu gv) uniq points (by omega) ?_ ?_ (by change u+(v+0)≤coverReserve 3;cases h:pol.full <;> simp [coverReserve,h] at capBound ⊢ <;> omega)
        · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
        · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
        · intro _;change low a0+(low a1+0)+(u+(v+0))≤crowdPrice 3
          by_cases h:pol.full=true ∧ H=120
          · have bound:=strong h.1 h.2
            simp [crowdPrice,h.1,h.2]
            simp [h.1] at capBound
            by_cases big:222<low a0
            · have t:tight:=⟨h.1,h.2,big⟩
              have eq:cap=222:=by simp [cap,t]
              by_cases hj:j=2
              · have same:=agree h.1 h.2 u gu (by omega)
                have rz:r=1:=by simp [r,hj,Nine.residue]
                simp only [hj,ite_true] at bound
                omega
              · simp only [hj,ite_false] at bound
                omega
            · have enough:=abundant h.1 h.2
              have sz2:11<group.length:=by split at enough <;> omega
              let z:=group.get ⟨11,sz2⟩
              have gap:low a1+90≤low z:=abundant_stride sorted sep 1 10 (by omega)
              have mem:z∈group:=List.get_mem ..
              have upper:=top z mem
              have step:high z=low z+3:=by simpa only [three] using (geom z mem).1
              omega
          · rw [show crowdPrice 3=nearPrice 3 by simp [crowdPrice,h]]
            cases e:pol.full <;> simp [nearPrice,e] at capBound ⊢ <;> omega
      · right;right
        have either : Represented n c ∨ ∃ pool:List Nat,pool⊆all ∧ pool.Nodup ∧ 69≤pool.length ∧ ∀x∈pool,x%3=0 := by
          by_cases nt:tight
          · have capEq:cap=222:=by simp [cap,nt]
            have popBig:120≤all.length:=by have h:=nt.2.1;omega
            have residues:r=1∨r=2:=by rcases opts with e|e <;> simp [r,e,Nine.residue]
            have clear (x:Nat) (hx:x≤222):x∉Nine.entries 1 sel bs:=by
              have large:=nt.2.2
              change x∉[low a0,high a0,low a1,high a1]
              simp only [List.mem_cons,List.mem_nil_iff,or_false];omega
            apply TargetSums.D6733.high_stock residues (by omega) nhi c k all nd popBig
                (fun x hx=>by have E:=good x hx;exact ⟨by omega,by omega,E.1⟩)
                (agree nt.1 nt.2.1)
            rintro ⟨u,gu,v,gv,ne,ub,vb,ru,rv⟩
            exact cheap ⟨u,gu,v,gv,ne,clear u ub,clear v vb,by omega,by omega,by omega,by omega⟩
          case neg =>
            right
            have four:(Nine.entries 1 sel bs).length=4:=by rw [Nine.entries_length,len]
            let lim:Nat:=if pol.full then 46 else 39
            have highCount (t:Nat) (ht:t=1∨t=2):((List.range 384).filter (fun x=>decide (cap<x ∧ x%3=t))).length≤lim:=by
              cases e:pol.full <;> rcases ht with rfl|rfl <;> simp only [cap,lim,nt,e,Bool.false_eq_true,ite_false,ite_true] <;> decide +kernel
            have stockSize:69+4+1+lim≤all.length:=by
              cases e:pol.full <;> simp [lim,e]
              · omega
              · have h:=broadMass e;omega
            exact near_count_at highCount nd stockSize four
              (fun x h=>by have h':=(good x h).2.2.1;omega) mixed cheap
        rcases either with ready|⟨pool,subpool,un,pop,mult⟩
        · exact ready
        have hA : low a0∈all ∧ high a0∈all:=⟨inside (List.mem_flatMap.mpr ⟨a0,h0,by simp [low]⟩),inside (List.mem_flatMap.mpr ⟨a0,h0,by simp [high]⟩)⟩
        apply GridEven.near_thirds nlo nhi c k pool [low a0,high a0] pop un ?_ rr rfl ?_ ?_ ?_
        · intro x hx
          have v:=good x (subpool hx)
          exact ⟨by omega,by omega,mult x hx,v.1⟩
        · simp [show low a0≠high a0 by omega]
        · change low a0+(high a0+0)≤763;omega
        · intro x hx
          rcases (show x=low a0∨x=high a0 by simpa using hx) with rfl|rfl
          · have v:=good _ hA.1;exact ⟨v.1,by omega,by omega,by omega⟩
          · have v:=good _ hA.2;exact ⟨v.1,by omega,by omega,by omega⟩
end TargetSums.S6733.Grid.Rail
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
namespace TargetSums.S6733.Grid.Rail
open PackedPairs Nine
def coverRoute [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)) : Prop:=
    let t:=r.length
    let l:=fiveRemaining d t
    let a:=endWidth r Seeds
    if d=1 then
      let cost:=topCost t (tripCost d r)
      stepTrip d r Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧
      Sliding.Stop M W a l (lo-cost) hi
    else
      cutTrip d r Seeds (d-1)=true ∧ (crowdPrice d+Cover.totalCost (coverCut d) d r≤lo+1 ∨ Cover.combined (coverCut d) d r≤lo+1) ∧ hi≤guaranteed (Seeds+t+l)+d*a
instance [Setting] [Policy] (lo hi d:Nat) (r:List (Nat×Nat)):Decidable (coverRoute lo hi d r) := by
  unfold coverRoute;dsimp only;split <;>infer_instance
private theorem cover_mass [Setting] [Policy] {xs:List Nat} (nd:xs.Nodup)
    (bnd:∀x∈xs,W≤x ∧ permitted W x):guaranteed xs.length≤xs.sum:=by
  cases ww:broad
  · have weights:=Nine.allowed_mass nd (fun x hx=>⟨(bnd x hx).1,((bnd x hx).2).resolve_left (by rw [ww];decide)⟩)
    simpa [guaranteed,ww] using weights
  · simpa [guaranteed,ww] using distinct_weight (w:=W) nd (fun x hx=>(bnd x hx).1)
theorem margin_ready [cfg:Setting] [pol:Policy] (lo hi:Nat) (route:Nat→List (Nat×Nat)) (twoSeeds:Seeds=2) (room:M<lo) (origin:9≤W)
    (checked:∀i:Fin 4,0<i.val→coverRoute lo hi i.val (route i.val))
    {n:Nat} (lower:lo≤n) (upper:n≤hi) {c:Nat→Fin 3} (ready:CoverStock n c): Represented n c:=by
  obtain ⟨k,d,r,base,cap,allowance,res,pool,capBound,unit,smallD,nres,nd,resgood,coverage,reserved,maximum,frame,psize,pg,sharp,⟨up,uplen,upsum,upjoint,upsmall⟩,init,ilen,isum,idup,ibounds⟩:=ready
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  have dpos:=unit.1
  have dmax:=unit.2.1
  have rules:=checked ⟨d,by omega⟩ dpos
  by_cases one:d=1
  · subst d
    let sched:=route 1
    let t:=sched.length
    let l:=fiveRemaining 1 t
    let a:=endWidth sched Seeds
    let cost:=topCost t (tripCost 1 sched)
    change stepTrip 1 sched Seeds 0=true ∧ cost≤lo ∧ hi≤guaranteed (Seeds+t+l)+a ∧ Sliding.Stop M W a l (lo-cost) hi at rules
    obtain ⟨yes,cheap,high,stop⟩:=rules
    obtain ⟨ys,top,fy,sz,minB,money,progress,saved,slen,ssum,sdup,sub⟩:=
      run_path (by decide:0<1) sched Seeds 0 yes frame (fun x hx=>(ibounds x (List.mem_append_right init hx)).2.2) (by omega) pg
    have count:l≤ys.length:=by dsimp [l,fiveRemaining,t];omega
    let stock:=ys.take l
    have take:stock.Sublist ys:=List.take_sublist ..
    have length:stock.length=l:=by simp [stock,List.length_take,Nat.min_eq_left count]
    let pick:=init++saved
    have size:pick.length=Seeds+t:=by simp [pick,ilen,slen,t]
    have weights:pick.sum=top:=by simp [pick,isum];omega
    have joint:(pick++ys).Nodup:=by
      change ((init++saved)++ys).Nodup
      rw [List.append_assoc]
      exact List.nodup_append.mpr ⟨(List.nodup_append.mp idup).1,sdup,
        fun x hx y hy=>(List.nodup_append.mp idup).2.2 x hx y (sub hy)⟩
    have incl:pick++ys⊆init++pool:=by
      change (init++saved)++ys⊆init++pool
      rw [List.append_assoc]
      intro v h
      rcases List.mem_append.mp h with u|v'
      · exact List.mem_append_left _ u
      · exact List.mem_append_right _ (sub v')
    have bounds (x:Nat) (hx:x∈pick++ys):W≤x ∧ x<M ∧ permitted W x:=ibounds x (incl hx)
    have posM:0<M:=by have k:=cfg.kpos;change 0<12*cfg.offset+18*cfg.k;omega
    have top1:=upper_mass posM (List.nodup_append.mp joint).1 (fun x hx=>(bounds x (List.mem_append_left ys hx)).2.1)
    rw [weights,size] at top1
    have top2:=upper_mass posM (List.nodup_append.mp idup).1 (fun x hx=>(ibounds x (List.mem_append_left pool hx)).2.1)
    rw [ilen,isum] at top2
    have up:top≤cost:=by
      change top≤min _ _
      apply Nat.le_min.mpr;constructor <;> omega
    have sl:(pick++stock).Sublist (pick++ys):=take.append_left pick
    have mass:=cover_mass (sl.nodup joint) (fun x hx=>⟨(bounds x (sl.subset hx)).1,(bounds x (sl.subset hx)).2.2⟩)
    rw [List.length_append,List.sum_append,weights,size,length] at mass
    have prog:Prog ok stock top 1 a:=by
      intro i hi
      obtain ⟨xs,un,v,tot⟩:=progress i hi
      exact ⟨xs,un,fun x hx=>⟨(v x hx).1.1,fun h=>(v x hx).2 (take.subset h)⟩,tot⟩
    exact made_represents (Sliding.finish stop (by omega) upper stock length (take.nodup fy.nodup)
       (fun x hx=>by have h:=fy.bound x (take.subset hx);exact ⟨(fy.good x (take.subset hx)).1,by simpa using h⟩)
       (by omega) prog)
  · simp only [coverRoute,ite_eq_right one] at rules
    obtain ⟨routeOK,low,high⟩:=rules
    have slots : (H-2*Seeds)*1≤pool.length+(d-1) := by
      simp only [Nat.mul_one] at psize ⊢;omega
    have ePool (x:Nat) (hx:x∈pool) : permitted W x:=(ibounds x (List.mem_append_right init hx)).2.2
    simp only [Nat.mul_one] at slots
    obtain ⟨ys,top,fy,sz,minB,money,jointPrice,progress,ended,saved,slen,ssum,sdup,sub⟩:=
      Cover.run dpos (coverCut d) (route d) routeOK frame ePool slots pg maximum uplen upsum upjoint upsmall
    have bounded (x:Nat) (hx:x∈ys) : (ok x ∧ x∉res) ∧ d*d≤x ∧ x<M:=by
      have bx:=fy.bound x hx
      simp only [Nat.mul_one] at bx
      have square:d*d≤3*3:=Nat.mul_le_mul smallD smallD
      exact ⟨fy.good x hx,by omega,bx.2⟩
    obtain ⟨rr,z,rsub,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=M) dpos fy.nodup bounded ended progress
    have clean : (res++rr).Nodup := List.nodup_append.mpr ⟨nd,rnd,by
      intro x hx y hy eq
      subst y
      exact (fy.good x (rsub hy)).2 hx⟩
    have actual : Prog ok (res++rr) top d z := by
      intro i ix
      obtain ⟨l,un,all,total⟩:=saturated i ix
      refine ⟨l,un,?_,total⟩
      intro x hx
      obtain ⟨⟨ox,rx⟩,yx⟩:=all x hx
      exact ⟨ox,fun h=>(List.mem_append.mp h).elim rx yx⟩
    have inter:=Harvest.continuous_one_less (by omega) clean coverage
      (fun x hx=>(resgood x hx).1) actual
    have wid:(top+allowance)+M≤top+d*z:=by
      have capSmall:=Nat.mul_le_mul_left (d-1) (show cap≤M by omega)
      have e:(d-1)*M+M=d*M:=by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
      have h:=Nat.mul_le_mul_left d reach
      omega
    have wid2:top+allowance-1+M≤top+d*z:=by omega
    have entire:=absorb wid2 rnd (fun x hx=>And.intro (fy.good x (rsub hx)).1
      (show x≤M by have v:=(fy.bound x (rsub hx)).2;simp only [Nat.mul_one] at v;omega)) inter
    let t:=(route d).length
    let l:=fiveRemaining d t
    change (crowdPrice d+Cover.totalCost (coverCut d) d (route d)≤lo+1 ∨ Cover.combined (coverCut d) d (route d)≤lo+1) at low
    change hi≤guaranteed (Seeds+t+l)+d*(endWidth (route d) Seeds) at high
    have count:l≤ys.length:=by dsimp [l,fiveRemaining,t];omega
    let pick:=init++saved
    have size:pick.length=Seeds+t:=by simp [pick,ilen,slen,t]
    have weights:pick.sum=top:=by simp [pick,isum];omega
    have joint:(pick++ys).Nodup:=by
      change ((init++saved)++ys).Nodup
      rw [List.append_assoc]
      exact List.nodup_append.mpr ⟨(List.nodup_append.mp idup).1,sdup,
        fun x hx y hy=> (List.nodup_append.mp idup).2.2 x hx y (sub hy)⟩
    have bounds (x:Nat) (hx:x∈pick++ys): W≤x ∧ x<M ∧ permitted W x := by
      apply ibounds
      change x∈(init++saved)++ys at hx
      rw [List.append_assoc] at hx
      rcases List.mem_append.mp hx with up|down
      · exact List.mem_append_left _ up
      · exact List.mem_append_right _ (sub down)
    have posM : 0<M:=by
      have k:=cfg.kpos
      change 0<12*cfg.offset+18*cfg.k
      omega
    have lowSum:=upper_mass posM (List.nodup_append.mp joint).1
      (fun x hx=>(bounds x (List.mem_append_left ys hx)).2.1)
    rw [weights,size] at lowSum
    have len:Seeds+t+l≤(pick++ys).length:=by rw [List.length_append,size];omega
    have capped:guaranteed (Seeds+t+l)≤(pick++ys).sum:=by
      cases ww:broad
      · have upperSum:=Nine.allowed_mass joint (fun x hx=>⟨(bounds x hx).1,
            ((bounds x hx).2.2).resolve_left (by rw [ww];decide)⟩)
        simpa [guaranteed,ww] using Nat.le_trans (Nine.packed_mono len) upperSum
      · have allSum:=distinct_weight (w:=W) joint (fun x hx=>(bounds x hx).1)
        have llo:=Nat.mul_le_mul_right W len
        have tri:=triangle_mono len
        simp only [guaranteed,ww,ite_true]
        omega
    rw [List.sum_append,weights] at capped
    have seedUpper:=upper_mass posM (List.nodup_append.mp idup).1
      (fun x hx=>by have z:=ibounds x (List.mem_append_left pool hx);simpa only [Nat.mul_one] using z.2.1)
    rw [ilen,isum] at seedUpper
    have seedCap:=sharp (by omega)
    have suff:top+allowance≤lo+1:=by rcases low with h|h <;> omega
    apply made_represents
    exact entire n (by omega) (by omega)
end TargetSums.S6733.Grid.Rail
namespace TargetSums.S6733.Grid.Rail
open PackedPairs Nine
theorem margin_combine [cfg:Setting] [pol:Policy] {lo hi n:Nat}
    (ceiling:M=384) (many:116≤H) (broadMass:pol.full=true→120≤H) (wlo:24≤W) (precise:W=24) (sparseMass:pol.full=false→118≤H) (lo3:3649≤lo) (hi3:hi≤7021) (two:Seeds=2) (base:365≤lo) (room:M<lo) (origin:9≤W)
    (route:Nat→List (Nat×Nat)) (er:List (Nat×Nat))
    (regular:∀i:Fin 4,0<i.val→coverRoute lo hi i.val (route i.val))
    (norm:coverFallback lo hi er)
    (a:lo≤n) (b:n≤hi) (c:Nat→Fin 3) (no:¬Represented n c) (which:Fin 3) (pool:List Nat)
    (need:4*K+(crowdDemand 0-1)+(crowdDemand 1-1)+(crowdDemand 2-1)+(crowdDemand 3-1)+(crowdDemand 4-1)<(smallStock c which).length) (total:H≤pool.length) (nd:pool.Nodup)
    (inc:smallStock c which⊆pool) (good:∀x∈pool,c x=which ∧ W≤x ∧ x<M ∧ permitted W x) : False := by
  rcases cover_choose (by omega:M<n) (by omega) (by omega) wlo precise sparseMass two ceiling many broadMass c which pool need total nd inc good with ready|(⟨k,all,cnt,un,sites,even⟩|done)
  · exact no (margin_ready lo hi route two room origin regular a b ready)
  · letI alt : Policy := ⟨(if pol.full then 95 else 91),pol.full⟩
    have stock:Stocked n c k all:=⟨cnt,un,sites⟩
    change GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
      hi≤2*(((if pol.full then 95 else 91)-er.length)*GridEven.EW+triangle ((if pol.full then 95 else 91)-er.length)+GridEven.EM) at norm
    by_cases parity:n%2=0
    · exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even (o:=0) (Or.inl ⟨rfl,parity⟩))
    · have odd:n%2=1:=by omega
      obtain ⟨m,ne⟩:=(show ∀ k:Fin 3, ∃ m:Fin 3, m≠k by decide) k
      obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.S6733.localized_odd_sums.2 n (by omega) odd c no m
      obtain ⟨y,hy,col⟩:=both k ne.symm
      have site:=loc y hy
      exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even
        (Or.inr ⟨odd,site.1,site.2.2.1,col⟩))
  · exact no done
end TargetSums.S6733.Grid.Rail
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.S6733.Grid.Margin
open PackedPairs Nine
section
variable [cfg:Setting] [pol:Policy]
private theorem dense_three_counts (xs:List Nat) (c:Nat→Fin 3):
    (xs.filter (fun x=>c x==0)).length+(xs.filter (fun x=>c x==1)).length+
      (xs.filter (fun x=>c x==2)).length=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have exhaustive:∀ k:Fin 3,k=0∨k=1∨k=2:=by decide
    rcases exhaustive (c x) with e|e|e <;> simp [List.filter,e] <;> omega
private theorem dense_five_len (bs:List Nat) : (bs.flatMap (Nine.five 1)).length=4*bs.length := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [Nine.five,List.flatMap_cons,ih];omega
private theorem dense_small_counts (c:Nat→Fin 3):
    (smallStock c 0).length+(smallStock c 1).length+(smallStock c 2).length=16*K:=by
  have n:=dense_three_counts (blocks.flatMap (Nine.five 1)) c
  have f:=dense_five_len (cfg:=cfg) blocks
  simp only [blocks,List.length_range] at f
  dsimp only [smallStock,Nine.stock]
  rw [n];dsimp only [blocks];rw [f];omega
private theorem dense_big_counts (c:Nat→Fin 3):
    (bigStock c 0).length+(bigStock c 1).length+(bigStock c 2).length=18*K:=by
  have n:=dense_three_counts interval c
  dsimp only [bigStock]
  rw [n];simp [interval,V]
theorem rail_selection (twenty:K=20) (c:Nat→Fin 3) :
    (∃k,119≤(smallStock c k).length) ∨
    (∃k,120≤(bigStock c k).length ∧ 107≤(smallStock c k).length) ∨
    (∃k,122≤(bigStock c k).length ∧ 84≤(smallStock c k).length) ∨ (∃k,121≤(bigStock c k).length ∧ 86≤(smallStock c k).length) := by
  classical
  let s:=fun k:Fin 3=>(smallStock c k).length
  let b:=fun k:Fin 3=>(bigStock c k).length
  have sc:s 0+s 1+s 2=320:=by simpa only [s,twenty] using dense_small_counts c
  have bc:b 0+b 1+b 2=360:=by simpa only [b,twenty] using dense_big_counts c
  change (∃k,119≤s k) ∨ (∃k,120≤b k ∧ 107≤s k) ∨ (∃k,122≤b k ∧ 84≤s k) ∨ (∃k,121≤b k ∧ 86≤s k)
  by_cases a:∃k,119≤s k
  · exact Or.inl a
  have s0:s 0<119:=by apply Nat.lt_of_not_ge;intro h;exact a ⟨0,h⟩
  have s1:s 1<119:=by apply Nat.lt_of_not_ge;intro h;exact a ⟨1,h⟩
  have s2:s 2<119:=by apply Nat.lt_of_not_ge;intro h;exact a ⟨2,h⟩
  right
  by_cases rich:∃k,120≤b k ∧ 107≤s k
  · exact Or.inl rich
  right
  have a0:¬(120≤b 0 ∧ 107≤s 0):=fun h=>rich ⟨0,h⟩
  have a1:¬(120≤b 1 ∧ 107≤s 1):=fun h=>rich ⟨1,h⟩
  have a2:¬(120≤b 2 ∧ 107≤s 2):=fun h=>rich ⟨2,h⟩
  by_cases high:∃i,122≤b i
  · obtain ⟨i,hi⟩:=high
    left; refine ⟨i,hi,?_⟩
    rcases (show i=0 ∨ i=1 ∨ i=2 by exact (show ∀i:Fin 3,i=0 ∨ i=1 ∨ i=2 by decide) i) with rfl|rfl|rfl <;> omega
  right
  apply Classical.byContradiction
  intro no
  have u0:b 0<122:=by exact Nat.lt_of_not_ge (fun h=>high ⟨0,h⟩)
  have u1:b 1<122:=by exact Nat.lt_of_not_ge (fun h=>high ⟨1,h⟩)
  have u2:b 2<122:=by exact Nat.lt_of_not_ge (fun h=>high ⟨2,h⟩)
  have f0:¬(121≤b 0 ∧ 86≤s 0):=fun h=>no ⟨0,h⟩
  have f1:¬(121≤b 1 ∧ 86≤s 1):=fun h=>no ⟨1,h⟩
  have f2:¬(121≤b 2 ∧ 86≤s 2):=fun h=>no ⟨2,h⟩
  omega
end
theorem whole_rail (n:Nat) (a:6733≤n) (b:n≤7021):¬Avoidable n 3:=by
  letI cfg0 : Setting := ⟨20,2,2,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  letI selectionPolicy : Policy := ⟨120,true⟩
  rcases rail_selection (by decide) c with ⟨k,heavy⟩|(⟨k,heavy,seed⟩|(⟨k,heavy,seed⟩|⟨k,heavy,seed⟩))
  · letI policy0 : Policy := ⟨119,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1,323),(1,303),(2,349),(3,360),(4,358),(5,350),(7,356),(10,360),(9,313),(9,306),(18,345),(18,329),(30,360),(29,359)]
      | 2=>[(1,326),(1,305),(2,350),(2,321),(2,305),(4,353),(5,348),(7,359),(9,341),(11,353),(15,357),(15,359),(22,359),(21,357),(21,359),(45,357),(45,359)]
      | _=>[(1,329),(1,308),(2,354),(2,322),(3,324),(4,354),(5,349),(6,340),(9,360),(9,336),(15,347),(15,349),(15,351),(30,354),(30,356),(30,358)]
    let er:List (Nat×Nat):=[(1, 180), (1, 131), (2, 153), (4, 171), (9, 178), (18, 180), (18, 147), (31, 165), (36, 169), (72, 180)]
    have regular:∀i:Fin 4,0<i.val→Rail.coverRoute 6733 7021 i.val (route i.val):=by
      rintro ⟨i,hi⟩ hp
      change 0<i at hp
      have e:i=1 ∨ i=2 ∨ i=3:=by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [route,cfg0,policy0] <;> decide +kernel
    apply Rail.margin_combine (cfg:=cfg0) (pol:=policy0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) route er regular (by decide +kernel) a b c no k (smallStock c k) (by change 118<(smallStock c k).length; omega) heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI policy0 : Policy := ⟨120,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 327), (1, 309), (2, 349), (3, 359), (4, 357), (5, 350), (7, 355), (7, 329), (11, 349), (9, 317), (14, 335), (23, 359), (30, 359), (28, 355)]
      | 2=>[(1, 328), (1, 310), (2, 350), (3, 360), (4, 358), (5, 356), (7, 356), (7, 330), (11, 350), (16, 360), (13, 344), (23, 360), (22, 358), (22, 360), (43, 360), (42, 360)]
      | _=>[(1, 331), (1, 312), (2, 353), (1, 292), (3, 354), (4, 353), (4, 331), (6, 351), (8, 359), (10, 355), (10, 357), (15, 359), (14, 355), (14, 357), (28, 359), (27, 358), (27, 360)]
    let er:List (Nat×Nat):=[(1, 172), (2, 176), (3, 159), (5, 162), (8, 158), (13, 161), (17, 149), (40, 180), (27, 156), (76, 180)]
    have regular:∀i:Fin 4,0<i.val→Rail.coverRoute 6733 7021 i.val (route i.val):=by
      rintro ⟨i,hi⟩ hp
      change 0<i at hp
      have e:i=1 ∨ i=2 ∨ i=3:=by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [route,cfg0,policy0] <;> decide +kernel
    apply Rail.margin_combine (cfg:=cfg0) (pol:=policy0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) route er regular (by decide +kernel) a b c no k (bigStock c k) (by change 106<(smallStock c k).length; omega) heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩
  · by_cases room : 86≤(smallStock c k).length
    case neg => exact no (TargetSums.D6733.exceptional (by omega) b c k heavy (by omega) seed)
    letI policy0 : Policy := ⟨122,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 327), (1, 309), (2, 349), (3, 359), (4, 357), (5, 350), (7, 355), (7, 329), (11, 349), (9, 317), (14, 335), (23, 359), (30, 359), (28, 355)]
      | 2=>[(1, 328), (1, 310), (2, 350), (3, 360), (4, 358), (5, 356), (7, 356), (7, 330), (11, 350), (16, 360), (13, 344), (23, 360), (22, 358), (22, 360), (43, 360), (42, 360)]
      | _=>[(1, 329), (1, 310), (2, 351), (3, 359), (3, 334), (5, 360), (4, 317), (8, 355), (11, 360), (5, 308), (15, 355), (15, 357), (15, 359), (29, 358), (29, 360), (28, 359)]
    let er:List (Nat×Nat):=[(1, 172), (2, 176), (3, 159), (5, 162), (8, 158), (13, 161), (17, 149), (40, 180), (27, 156), (76, 180)]
    have regular:∀i:Fin 4,0<i.val→coverRoute 6733 7021 i.val (route i.val):=by
      rintro ⟨i,hi⟩ hp
      change 0<i at hp
      have e:i=1 ∨ i=2 ∨ i=3:=by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [route,cfg0,policy0] <;> decide +kernel
    apply margin_combine (cfg:=cfg0) (pol:=policy0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) route er regular (by decide +kernel) a b c no k (bigStock c k) (by change 85<(smallStock c k).length; omega) heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩
  · letI policy0 : Policy := ⟨121,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1,326),(1,308),(2,348),(3,358),(4,356),(2,292),(6,352),(7,342),(11,359),(14,360),(13,329),(23,358),(30,358),(30,360)]
      | 2=>[(1,327),(1,309),(2,349),(3,359),(4,357),(5,355),(7,355),(7,329),(12,357),(16,359),(10,325),(23,359),(22,357),(22,359),(43,359),(42,359)]
      | _=>[(1,330),(1,311),(2,352),(3,360),(3,335),(4,340),(5,348),(8,356),(6,316),(10,354),(15,356),(15,358),(15,360),(29,359),(28,358),(28,360)]
    let er:List (Nat×Nat):=[(1, 172), (2, 176), (3, 159), (5, 162), (8, 158), (13, 161), (17, 149), (40, 180), (27, 156), (76, 180)]
    have regular:∀i:Fin 4,0<i.val→coverRoute 6733 7021 i.val (route i.val):=by
      rintro ⟨i,hi⟩ hp
      change 0<i at hp
      have e:i=1 ∨ i=2 ∨ i=3:=by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [route,cfg0,policy0] <;> decide +kernel
    apply margin_combine (cfg:=cfg0) (pol:=policy0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) route er regular (by decide +kernel) a b c no k (bigStock c k) (by change 85<(smallStock c k).length; omega) heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩
end TargetSums.S6733.Grid.Margin
theorem TargetSums.span_6733_6937 (n : Nat) (lo : 6733≤n) (hi : n≤6937) : ¬TargetSums.Avoidable n 3 :=
  TargetSums.S6733.Grid.Margin.whole_rail n lo (by omega)

theorem TargetSums.prime_band_6733_6937 : TargetSums.prime_band_6733_6937.Statement :=
  fun p lo hi _ => TargetSums.span_6733_6937 p lo hi
