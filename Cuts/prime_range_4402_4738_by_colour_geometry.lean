import TargetSums.Statements.prime_range_4402_4738_by_colour_geometry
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

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
namespace TargetSums.OddPairMatching
abbrev Edge := Nat × Nat
def verts : List Edge → List Nat
  | []=>[]
  | (x,y)::es=>x::y::verts es
theorem verts_sub {a b:List Edge} (h:a.Sublist b) : (verts a).Sublist (verts b) := by
  induction h with
  | slnil => exact .slnil
  | cons e _ ih=>exact (ih.cons e.2).cons e.1
  | cons_cons e _ ih=>exact (ih.cons_cons e.2).cons_cons e.1
theorem choose_sub (es:List Edge) (pick:Edge→Nat) (part:∀e,pick e=e.1∨pick e=e.2) :
    (es.map pick).Sublist (verts es) := by
  induction es with
  | nil=>exact .slnil
  | cons e es ih=>
    simp only [List.map_cons,verts]
    rcases part e with a|a
    · rw [a];exact (ih.cons e.2).cons_cons e.1
    · rw [a];exact (ih.cons_cons e.2).cons e.1
theorem vert_mem {x:Nat} {es:List Edge} : x∈verts es ↔ ∃e∈es,x=e.1∨x=e.2 := by
  induction es with
  | nil=>simp [verts]
  | cons e es ih=>simp [verts,ih,or_assoc]
theorem vert_sum (es:List Edge) (price:Nat) (one:∀e∈es,e.1+e.2=price) :
    (verts es).sum=es.length*price := by
  induction es with
  | nil=>simp [verts]
  | cons e es ih=>
    have h:=one e (by simp)
    have t:=ih (fun e he=>one e (by simp [he]))
    simp only [verts,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem collect {bank:List Nat} {price:Nat} (es:List Edge)
    (un:(verts es).Nodup) (sites:verts es⊆bank) (amount:∀e∈es,e.1+e.2=price)
    (ban:List Nat) (k:Nat) (enough:ban.length+k≤es.length) :
    ∃xs:List Nat,xs.Nodup ∧ xs⊆bank ∧ (∀x∈xs,x∉ban) ∧ xs.sum=k*price ∧ xs.length=2*k := by
  let keep:=fun e:Edge=>decide (e.1∉ban ∧ e.2∉ban)
  let bad:=es.filter (fun e=>!keep e)
  let pick:=fun e:Edge=>if e.1∈ban then e.1 else e.2
  have choose:∀e:Edge,pick e=e.1∨pick e=e.2:=by intro e;unfold pick;split <;> simp
  have sub:(bad.map pick).Sublist (verts es):=(choose_sub bad pick choose).trans (verts_sub List.filter_sublist)
  have inside:bad.map pick⊆ban:=by
    intro x hx
    obtain ⟨e,eb,rfl⟩:=List.mem_map.mp hx
    have wrong:e.1∈ban ∨ e.2∈ban:=by simpa [bad,keep] using (List.mem_filter.mp eb).2
    unfold pick;split <;> simp_all
  have bound:bad.length≤ban.length:=by simpa only [List.length_map] using (sub.nodup un).length_le_of_subset inside
  have total:=(List.filter_append_perm keep es).length_eq
  rw [List.length_append] at total
  change (es.filter keep).length+bad.length=es.length at total
  let take:=(es.filter keep).take k
  have ts:take.Sublist (es.filter keep):=List.take_sublist ..
  have below:take.Sublist es:=ts.trans List.filter_sublist
  have ct:take.length=k:=by simp [take,Nat.min_eq_left (show k≤(es.filter keep).length by omega)]
  have vsub:=verts_sub below
  have vc (v:List Edge):(verts v).length=2*v.length:=by induction v with
    | nil=>simp [verts]
    | cons e v ih=>simp [verts,ih];omega
  refine ⟨verts take,vsub.nodup un,fun x hx=>sites (vsub.subset hx),?_,?_,by rw [vc,ct]⟩
  · intro x hx
    obtain ⟨e,em,hx⟩:=vert_mem.mp hx
    have good:e.1∉ban∧e.2∉ban:=of_decide_eq_true (List.mem_filter.mp (ts.subset em)).2
    rcases hx with rfl|rfl
    · exact good.1
    · exact good.2
  · rw [vert_sum take price (fun e he=>amount e (below.subset he)),ct]
theorem disjoint_edges {ids:List Nat} (f g:Nat→Nat) (nd:ids.Nodup)
    (injF:∀i∈ids,∀j∈ids,f i=f j→i=j)
    (injG:∀i∈ids,∀j∈ids,g i=g j→i=j)
    (cross:∀i∈ids,∀j∈ids,f i<g j) :
    (verts (ids.map (fun i=>(f i,g i)))).Nodup:=by
  induction ids with
  | nil=>simp [verts]
  | cons i tail ih=>
    have here:i∈i::tail:=by simp
    have inc (j) (hj:j∈tail):j∈i::tail:=by simp [hj]
    have un:=List.nodup_cons.mp nd
    have rest:=ih un.2 (fun a ha b hb=>injF a (inc a ha) b (inc b hb))
      (fun a ha b hb=>injG a (inc a ha) b (inc b hb))
      (fun a ha b hb=>cross a (inc a ha) b (inc b hb))
    have absentF:f i∉verts (tail.map (fun j=>(f j,g j))):=by
      intro seen
      obtain ⟨z,zm,eq⟩:=vert_mem.mp seen
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp zm
      rcases eq with a|a
      · exact un.1 ((injF i here j (inc j hj) a) ▸ hj)
      · have h:=cross i here j (inc j hj);change f i=g j at a;omega
    have absentG:g i∉verts (tail.map (fun j=>(f j,g j))):=by
      intro seen
      obtain ⟨z,zm,eq⟩:=vert_mem.mp seen
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp zm
      rcases eq with a|a
      · have h:=cross j (inc j hj) i here;change g i=f j at a;omega
      · exact un.1 ((injG i here j (inc j hj) a) ▸ hj)
    simp only [List.map_cons,verts,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨Nat.ne_of_lt (cross i here i here),absentF⟩,absentG,rest⟩
end TargetSums.OddPairMatching
namespace TargetSums.FreeGrid.Grid.AdaptiveOddPairs
open TargetSums.OddPairMatching
end TargetSums.FreeGrid.Grid.AdaptiveOddPairs
set_option maxRecDepth 20000
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.DensePairs
end TargetSums.FreeGrid.DensePairs
set_option maxRecDepth 20000
namespace TargetSums.FreeGrid.PackedPairs
def Made (ok : Nat → Prop) (free : List Nat) (s : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, ok x ∧ x ∉ free) ∧ xs.sum = s
def Prog (ok : Nat → Prop) (free : List Nat) (base d len : Nat) : Prop :=
  ∀ i ≤ len, Made ok free (base + d*i)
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
end TargetSums.FreeGrid.PackedPairs
namespace TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.FreeGrid.PackedPairs
variable [cfg : Setting]
structure Frame (ok : Nat → Prop) (u : Nat) (xs : List Nat) : Prop where
  nodup : xs.Nodup
  good : ∀ x∈xs, ok x
  bound : ∀ x∈xs, W*u≤x ∧ x<M*u
theorem Frame.restrict {ok : Nat → Prop} {u : Nat} {xs ys : List Nat}
    (f : Frame ok u xs) (sub : ys⊆xs) (nd : ys.Nodup) : Frame ok u ys :=
  ⟨nd,fun x hx=>f.good x (sub hx),fun x hx=>f.bound x (sub hx)⟩
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.FreeGrid.PackedPairs
variable [cfg : Setting]
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.PackedPairs
variable [cfg : Setting]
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
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.FreeGrid.PackedPairs
variable [cfg : Setting]
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 15000
namespace TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.PackedPairs
set_option maxHeartbeats 2500000
namespace TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 12000
namespace TargetSums.FreeGrid.LocalOdds
end TargetSums.FreeGrid.LocalOdds
namespace TargetSums.FreeGrid.LocalOdds
end TargetSums.FreeGrid.LocalOdds
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.CyclicCapacity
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
end TargetSums.FreeGrid.CyclicCapacity
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.Harvest
open TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.Harvest
namespace TargetSums.FreeGrid.Harvest
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Harvest
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option maxRecDepth 15000
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
def gap : Nat→Nat | 0=>1 | 1=>2 | 2=>3 | 3=>3 | _=>2
def residue : Nat→Nat | 0=>0 | 1=>1 | 2=>1 | 3=>2 | _=>0
theorem unit_kind (j:Nat) (hj:j<4):UnitResidue (gap j) (residue j):=by
  have cases:j=0∨j=1∨j=2∨j=3:=by omega
  rcases cases with rfl|rfl|rfl|rfl <;> unfold UnitResidue <;> decide +kernel
end TargetSums.FreeGrid.Nine
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option maxRecDepth 15000
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
def valid (w x:Nat) : Prop := 0<(x-w)%9
end TargetSums.FreeGrid.Nine
set_option maxHeartbeats 2500000
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Nine
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
class Policy where
  height:Nat
  full:Bool
abbrev broad [p:Policy] := p.full
def permitted [Policy] (w x:Nat) : Prop := broad=true ∨ Nine.valid w x
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs Nine
variable [cfg:Setting]
variable [Policy]
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace TargetSums.FreeGrid.ModTerminal
open TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.ModTerminal
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs Grid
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
def endWidth : List (Nat×Nat)→Nat→Nat
  | [],a=>a
  | (b,_)::tail,a=>endWidth tail (a+b)
def tripCost (d:Nat) : List (Nat×Nat) → Nat
  | []=>0
  | (b,u)::tail=> (W+u-d*b-1)+tripCost d tail
end TargetSums.FreeGrid.Grid
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.GridEven
open TargetSums.FreeGrid.PackedPairs Grid
variable [cfg:Setting] [pol:Grid.Policy]
end TargetSums.FreeGrid.GridEven
set_option maxHeartbeats 4000000
namespace TargetSums.FreeGrid.GridEven
open TargetSums.FreeGrid.PackedPairs Grid
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.GridEven
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace TargetSums.FreeGrid.Sliding
end TargetSums.FreeGrid.Sliding
set_option maxHeartbeats 2000000
namespace TargetSums.FreeGrid.Sliding
end TargetSums.FreeGrid.Sliding
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.Sliding
open PackedPairs
end TargetSums.FreeGrid.Sliding
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace TargetSums.FreeGrid.Grid
open PackedPairs
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
end TargetSums.FreeGrid.Nine
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Harvest
open TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.Harvest
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Harvest
open TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.Harvest
namespace TargetSums.FreeGrid.Grid.Margin
open PackedPairs Nine
end TargetSums.FreeGrid.Grid.Margin
namespace TargetSums.FreeGrid.Grid.Margin
open PackedPairs Nine
end TargetSums.FreeGrid.Grid.Margin
namespace TargetSums.FreeGrid.Grid.ShortEdges
def Edges (g:Nat) (xs:List Nat):Prop:=∃a b:Nat,[a,a+g,b,b+g].Nodup ∧ [a,a+g,b,b+g]⊆xs
def BlockUnique (xs:List Nat):Prop:=∀x∈xs,∀y∈xs,x/3=y/3→x=y
theorem erase (g:Nat) (pos:0<g) (pool:List Nat) (nd:pool.Nodup) (no:¬Edges g pool):
    ∃core:List Nat,core.Sublist pool ∧ pool.length≤core.length+1 ∧ ∀x∈core,x+g∉core:=by
  classical
  let edges:=pool.filter (fun x=>decide (x+g∈pool))
  by_cases empty:edges=[]
  · refine ⟨pool,.refl _,by omega,?_⟩
    intro x hx hy
    have he:x∈edges:=List.mem_filter.mpr ⟨hx,decide_eq_true hy⟩
    simp [empty] at he
  let t:=edges.min empty
  have h:=List.mem_filter.mp (List.min_mem empty : t∈edges)
  have avail:t+g∈pool:=of_decide_eq_true h.2
  let core:=pool.erase (t+g)
  have sub:core.Sublist pool:=List.erase_sublist ..
  refine ⟨core,sub,?_,?_⟩
  · change pool.length≤(pool.erase (t+g)).length+1
    rw [List.length_erase_of_mem avail];omega
  · intro x hx hy
    have he:x∈edges:=List.mem_filter.mpr ⟨sub.subset hx,decide_eq_true (sub.subset hy)⟩
    have floor:t≤x:=List.min_le_of_mem he
    have missing:t+g∉core:=nd.not_mem_erase
    have ne:x≠t:=fun e=>missing (e ▸ hy)
    have sep:x≠t+g:=fun e=>missing (e ▸ hx)
    have d2:t≠x:=Ne.symm ne
    have d3:t≠x+g:=by omega
    have d4:t+g≠x:=Ne.symm sep
    have clean:[t,t+g,x,x+g].Nodup:=by simp [d2,d3,d4,Nat.ne_of_gt pos]
    apply no
    refine ⟨t,x,clean,?_⟩
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact h.1
    · exact avail
    · exact sub.subset hx
    · exact sub.subset hy
theorem count_blocks {xs:List Nat} (nd:xs.Nodup) (f:Nat→Nat) (a k:Nat)
    (window:∀v∈xs,a≤f v ∧ f v<a+k) (inj:∀x∈xs,∀y∈xs,f x=f y→x=y):xs.length≤k:=by
  have du:(xs.map f).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq;exact ne (inj x hx y hy eq)))
  have into:xs.map f⊆List.range' a k:=by
    intro t ht
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ht
    have b:=window v hv
    exact List.mem_range'.mpr ⟨f v-a,by omega,by omega⟩
  simpa using du.length_le_of_subset into
theorem equal_or_close {x y k:Nat} (ne:x≠y) (same:x/k=y/k) (pos:0<k):
    (x<y ∧ y<x+k) ∨ (y<x ∧ x<y+k):=by
  have a:=Nat.mod_add_div x k
  have b:=Nat.mod_add_div y k
  have m:=Nat.mod_lt x pos
  have n:=Nat.mod_lt y pos
  rw [←same] at b
  omega
theorem blocks_of_short {xs:List Nat} (one:∀v∈xs,v+1∉xs)
    (more:(∀v∈xs,v+2∉xs) ∨ (∀v∈xs,v%3≠0)):BlockUnique xs:=by
  intro x hx y hy same
  apply Classical.byContradiction;intro neq
  have a:=one x hx
  have b:=one y hy
  rcases more with two|units
  · have u:=two x hx
    have v:=two y hy
    rcases equal_or_close neq same (by decide:0<3) with p|p
    · rcases (show y=x+1 ∨ y=x+2 by omega) with e|e <;> subst y <;> contradiction
    · rcases (show x=y+1 ∨ x=y+2 by omega) with e|e <;> subst x <;> contradiction
  · have u:=units x hx;have v:=units y hy
    rcases (show x=y+1 ∨ y=x+1 by omega) with e|e
    · exact b (e ▸ hx)
    · exact a (e ▸ hy)
end TargetSums.FreeGrid.Grid.ShortEdges
namespace TargetSums.FreeGrid.Grid.ShortEdges
open PackedPairs
theorem partition (xs:List Nat) (p:Nat→Bool):
    (xs.filter p).length+(xs.filter (fun x=>!p x)).length=xs.length:=by
  simpa using (List.filter_append_perm p xs).length_eq
def nonmultiples (xs:List Nat):=xs.filter (fun v=>decide (v%3≠0))
def multiples (xs:List Nat):=xs.filter (fun v=>decide (v%3=0))
end TargetSums.FreeGrid.Grid.ShortEdges
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
def Sites (all:List Nat) (c:Nat→Fin 3) (k:Fin 3):Prop:=∀v∈all,12≤v ∧ v<372 ∧ c v=k
theorem lift {all:List Nat} {c:Nat→Fin 3} {k:Fin 3} {n:Nat} (lo:372≤n)
    (sites:Sites all c k) (made:∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n):Represented n c:=by
  obtain ⟨xs,un,sub,sm⟩:=made
  apply made_represents (k:=k)
  refine ⟨xs,un,?_,sm⟩
  intro v hv
  have h:=sites v (sub hv)
  exact ⟨⟨by omega,by omega,h.2.2⟩,by simp⟩
end TargetSums.FreeGrid.Grid.ShiftColor
namespace TargetSums.FreeGrid.Grid.IntervalCharge
open ShortEdges
theorem third {xs:List Nat} (nd:xs.Nodup) (M:Nat) (small:∀v∈xs,v<M) (one:¬Edges 1 xs) (two:¬Edges 2 xs) (t:Nat):
    (xs.filter (fun x=>decide (t≤x))).length≤(M-t+2)/3+2:=by
  let ys:=xs.filter (fun x=>decide (t≤x))
  have inc:ys⊆xs:=List.filter_sublist.subset
  have oneY:¬Edges 1 ys:=by rintro ⟨i,j,du,sub⟩;exact one ⟨i,j,du,fun _ h=>inc (sub h)⟩
  obtain ⟨a,sa,la,n1⟩:=erase 1 (by decide) ys (List.filter_sublist.nodup nd) oneY
  have twoA:¬Edges 2 a:=by rintro ⟨i,j,du,sub⟩;exact two ⟨i,j,du,fun _ h=>inc (sa.subset (sub h))⟩
  obtain ⟨b,sb,lb,n2⟩:=erase 2 (by decide) a (sa.nodup (List.filter_sublist.nodup nd)) twoA
  have b1 (x) (hx:x∈b):x+1∉b:=fun hy=>n1 x (sb.subset hx) (sb.subset hy)
  have bounds (x) (hx:x∈b):t≤x ∧ x<M:=by
    have h:=sa.subset (sb.subset hx)
    exact ⟨of_decide_eq_true (List.mem_filter.mp h).2,small x (inc h)⟩
  have count:=count_blocks ((sb.trans sa).nodup (List.filter_sublist.nodup nd)) (fun v=>(v-t)/3) 0 ((M-t+2)/3)
    (fun x hx=>by have e:=bounds x hx;omega) (by
      intro x hx y hy eq
      have bx:=bounds x hx;have by':=bounds y hy
      by_cases same:x=y
      · exact same
      rcases (show x+1=y ∨ y+1=x ∨ x+2=y ∨ y+2=x by omega) with h|h|h|h
      · exact False.elim ((b1 x hx) (h ▸ hy))
      · exact False.elim ((b1 y hy) (h ▸ hx))
      · exact False.elim ((n2 x hx) (h ▸ hy))
      · exact False.elim ((n2 y hy) (h ▸ hx)))
  change ys.length≤_;omega
end TargetSums.FreeGrid.Grid.IntervalCharge
namespace TargetSums.FreeGrid.Grid.ExactTailCount
open PackedPairs ShortEdges
theorem length_bound {xs:List Nat} (nd:xs.Nodup) (M t:Nat) (small:∀v∈xs,v<M):
    (xs.filter (fun v=>decide (t≤v))).length≤M-t:=by
  let ys:=xs.filter (fun v=>decide (t≤v))
  have incl:ys⊆List.range' t (M-t):=by
    intro v hv
    have m:v∈xs ∧ t≤v:=by simpa [ys] using hv
    have top:=small v m.1
    exact List.mem_range'.mpr ⟨v-t,by omega,by omega⟩
  have cap:ys.length≤(List.range' t (M-t)).length:=(List.filter_sublist.nodup nd).length_le_of_subset incl
  simpa [ys] using cap
end TargetSums.FreeGrid.Grid.ExactTailCount
namespace TargetSums.FreeGrid.Grid.ShiftOddSlide
open PackedPairs
theorem first_two {xs:List Nat} (nd:xs.Nodup) (size:2≤xs.length):∃u v:Nat,u∈xs ∧ v∈xs ∧ u≠v:=by
  match xs with
  | u::v::tl=>exact ⟨u,v,by simp,by simp,fun e=>(List.nodup_cons.mp nd).1 (by simp [e])⟩
  | []|[_]=>simp at size
end TargetSums.FreeGrid.Grid.ShiftOddSlide
namespace TargetSums.FreeGrid.Grid.SaturatedTriples
open PackedPairs ShortEdges
private theorem spaced {xs:List Nat} (nd:xs.Nodup) (lo hi:Nat) (bounds:∀v∈xs,lo≤v ∧ v<hi)
    (one:∀v∈xs,v+1∉xs) (two:∀v∈xs,v+2∉xs):
    xs.length≤(hi-lo+2)/3:=by
  apply count_blocks nd (fun v=>(v-lo)/3) 0 ((hi-lo+2)/3)
  · intro v hv;have h:=bounds v hv;omega
  · intro x hx y hy eq
    have bx:=bounds x hx;have by':=bounds y hy
    by_cases same:x=y
    · exact same
    rcases (show x+1=y ∨ y+1=x ∨ x+2=y ∨ y+2=x by omega) with h|h|h|h
    · exact False.elim ((one x hx) (h ▸ hy))
    · exact False.elim ((one y hy) (h ▸ hx))
    · exact False.elim ((two x hx) (h ▸ hy))
    · exact False.elim ((two y hy) (h ▸ hx))
private theorem both {xs:List Nat} (t k:Nat) (grid:∀i:Nat,i≤k→t+3*i∈xs)
    {x y:Nat} (xx:x∈xs) (yy:y∈xs) (ne:x≠y) (gx:t≤x ∧ x≤t+3*k ∧ (x-t)%3≠0)
    (gy:t≤y ∧ y≤t+3*k ∧ (y-t)%3≠0): Edges 1 xs ∨ Edges 2 xs:=by
  let a:=t+3*((x-t)/3)
  let b:=t+3*((y-t)/3)
  have ax:a∈xs:=grid _ (by omega)
  have bx:b∈xs:=grid _ (by omega)
  have au:a+3∈xs:=by
    have m:=grid ((x-t)/3+1) (by omega)
    exact (show t+3*((x-t)/3+1)=a+3 by dsimp [a];omega) ▸ m
  have bu:b+3∈xs:=by
    have m:=grid ((y-t)/3+1) (by omega)
    exact (show t+3*((y-t)/3+1)=b+3 by dsimp [b];omega) ▸ m
  have unitx:x=a+1 ∨ x=a+2:=by dsimp [a];omega
  have unity:y=b+1 ∨ y=b+2:=by dsimp [b];omega
  have sameMod:(a-t)%3=0 ∧ (b-t)%3=0 ∧ t≤a ∧ t≤b:=by dsimp [a,b];omega
  have build (d i j:Nat) (hp:0<d) (ij:i≠j) (l:i+d≠j) (r:j+d≠i)
      (i0:i∈xs) (i1:i+d∈xs) (j0:j∈xs) (j1:j+d∈xs):Edges d xs:=by
    refine ⟨i,j,?_,?_⟩
    · simp [List.nodup_cons] <;> omega
    · intro v hv
      rcases (show v=i ∨ v=i+d ∨ v=j ∨ v=j+d by simpa using hv) with h|h|h|h <;> subst v <;> assumption
  rcases unitx with x1|x2 <;> rcases unity with y1|y2
  · exact Or.inl (build 1 a b (by decide) (by omega) (by omega) (by omega) ax (x1 ▸ xx) bx (y1 ▸ yy))
  · by_cases meet:a=b+3
    · exact Or.inr (build 2 x b (by decide) (by omega) (by omega) (by omega) xx (by simpa only [x1,Nat.add_assoc] using au) bx (y2 ▸ yy))
    · exact Or.inl (build 1 a y (by decide) (by omega) (by omega) (by omega) ax (x1 ▸ xx) yy (by simpa only [y2,Nat.add_assoc] using bu))
  · by_cases meet:b=a+3
    · exact Or.inr (build 2 a y (by decide) (by omega) (by omega) (by omega) ax (x2 ▸ xx) yy (by simpa only [y1,Nat.add_assoc] using bu))
    · exact Or.inl (build 1 x b (by decide) (by omega) (by omega) (by omega) xx (by simpa only [x2,Nat.add_assoc] using au) bx (y1 ▸ yy))
  · exact Or.inl (build 1 x y (by decide) (by omega) (by omega) (by omega) xx (by simpa only [x2,Nat.add_assoc] using au) yy (by simpa only [y2,Nat.add_assoc] using bu))
theorem critical {xs:List Nat} (nd:xs.Nodup) (t k:Nat) (bounds:∀v∈xs,t≤v ∧ v≤t+3*k)
    (no:¬Edges 1 xs) (no2:¬Edges 2 xs):xs.length≤k+2:=by
  apply Classical.byContradiction;intro bad
  obtain ⟨a,sa,la,n1⟩:=erase 1 (by decide) xs nd no
  have n2a:¬Edges 2 a:=by rintro ⟨i,j,un,ins⟩;exact no2 ⟨i,j,un,fun _ h=>sa.subset (ins h)⟩
  obtain ⟨b,sb,lb,n2⟩:=erase 2 (by decide) a (sa.nodup nd) n2a
  have bn:b.Nodup:=(sb.trans sa).nodup nd
  have inside:b⊆xs:=(sb.trans sa).subset
  have b1 (v) (hv:v∈b):v+1∉b:=fun h=>n1 v (sb.subset hv) (sb.subset h)
  have grid (i:Nat) (hi:i≤k):t+3*i∈xs:=by
    apply inside;apply Classical.byContradiction;intro missing
    let yes:=b.filter (fun v=>decide (v<t+3*i))
    let rest:=b.filter (fun v=>!decide (v<t+3*i))
    have split:yes.length+rest.length=b.length:=partition ..
    have subY:yes⊆b:=List.filter_sublist.subset
    have subR:rest⊆b:=List.filter_sublist.subset
    have countY:=spaced (xs:=yes) (List.filter_sublist.nodup bn) t (t+3*i) (fun v hv=>
      ⟨(bounds v (inside (subY hv))).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩)
      (fun v hv h=>b1 v (subY hv) (subY h)) (fun v hv h=>n2 v (subY hv) (subY h))
    have countR:=spaced (xs:=rest) (List.filter_sublist.nodup bn) (t+3*i+1) (t+3*k+1) (fun v hv=>by
      have eq:v∈b ∧ ¬v<t+3*i:=by simpa [rest] using hv
      have top:=(bounds v (inside eq.1)).2
      have ne:v≠t+3*i:=fun e=>missing (e ▸ eq.1)
      omega) (fun v hv h=>b1 v (subR hv) (subR h)) (fun v hv h=>n2 v (subR hv) (subR h))
    omega
  let ds:=xs.filter (fun v=>decide ((v-t)%3=0))
  let us:=xs.filter (fun v=>!decide ((v-t)%3=0))
  have split:ds.length+us.length=xs.length:=partition ..
  have spec (v) (hv:v∈ds):v∈xs ∧ (v-t)%3=0:=by simpa [ds] using hv
  have cap:=count_blocks (xs:=ds) (List.filter_sublist.nodup nd) (fun v=>(v-t)/3) 0 (k+1)
    (fun v hv=>by have g:=bounds v (spec v hv).1;omega) (by
      intro x hx y hy e;have a:=spec x hx;have b:=spec y hy;have sx:=bounds x a.1;have sy:=bounds y b.1;omega)
  obtain ⟨x,y,hx,hy,ne⟩:=ShiftOddSlide.first_two (xs:=us) (List.filter_sublist.nodup nd) (by omega)
  have ux:x∈xs ∧ (x-t)%3≠0:=by simpa [us] using hx
  have uy:y∈xs ∧ (y-t)%3≠0:=by simpa [us] using hy
  have bx:=bounds x ux.1;have by':=bounds y uy.1
  exact (both t k grid ux.1 uy.1 ne ⟨bx.1,bx.2,ux.2⟩ ⟨by'.1,by'.2,uy.2⟩).elim no no2
theorem upper {xs:List Nat} (nd:xs.Nodup) (M:Nat) (small:∀v∈xs,v<M)
    (no:¬Edges 1 xs) (no2:¬Edges 2 xs) (t:Nat):
    (xs.filter (fun v=>decide (t≤v))).length≤min (M-t) ((M-t+1)/3+2):=by
  apply Nat.le_min.mpr;refine ⟨ExactTailCount.length_bound nd M t small,?_⟩
  have prior:=IntervalCharge.third nd M small no no2 t
  by_cases rem:(M-t)%3=1
  · let ys:=xs.filter (fun v=>decide (t≤v))
    have sub:ys⊆xs:=List.filter_sublist.subset
    have bound (v) (hv:v∈ys):t≤v ∧ v≤t+3*((M-t)/3):=by
      have top:=small v (sub hv);have low:t≤v:=of_decide_eq_true (List.mem_filter.mp hv).2;omega
    have a:=critical (xs:=ys) (List.filter_sublist.nodup nd) t ((M-t)/3) bound
      (by rintro ⟨x,y,un,ins⟩;exact no ⟨x,y,un,fun _ h=>sub (ins h)⟩)
      (by rintro ⟨x,y,un,ins⟩;exact no2 ⟨x,y,un,fun _ h=>sub (ins h)⟩)
    change ys.length≤_;omega
  · omega
end TargetSums.FreeGrid.Grid.SaturatedTriples
namespace TargetSums.FreeGrid.Grid.SpacedRoute
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def thirdOutside (u:Nat) := min (360-u) ((360-u+1)/3+2)
def Outside (cap:Nat→Nat) (pool:List Nat) :=
  ∀ (ss:List Nat),ss.Nodup→ss⊆pool→∀u,(ss.filter (fun v=>decide (12+u≤v))).length≤cap u
theorem third {all pool:List Nat} (inc:pool⊆all) (bound:∀v∈all,v<372)
    (no:¬ShortEdges.Edges 1 all) (no2:¬ShortEdges.Edges 2 all):Outside thirdOutside pool:=by
  intro ss nd sub u
  have sa:ss⊆all:=fun x h=>inc (sub h)
  have none:¬ShortEdges.Edges 1 ss:=by rintro ⟨x,y,e,m⟩;exact no ⟨x,y,e,fun _ h=>sa (m h)⟩
  have two:¬ShortEdges.Edges 2 ss:=by rintro ⟨x,y,e,m⟩;exact no2 ⟨x,y,e,fun _ h=>sa (m h)⟩
  have h:=SaturatedTriples.upper nd 372 (fun x hx=>bound x (sa hx)) none two (12+u)
  unfold thirdOutside;omega
def valid (cap:Nat→Nat) (d:Nat):List (Nat×Nat)→Nat→Nat→Bool
  | [],_,_=>true
  | (b,u)::tail,a,left=>decide (0<b ∧ b≤a+1 ∧ u≤360 ∧
      min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+cap u<left) &&
      valid cap d tail (a+b) (left-2)
theorem pick {ok:Nat→Prop} {d a b u:Nat} {xs:List Nat} {cap:Nat→Nat}
    (fr:Frame ok 1 xs) (occ:Outside cap xs) (hd:0<d) (hb:0<b) (fit:b≤a+1)
    (many:min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+cap u<xs.length):
    ∃ x y g rest,xs.Perm (x::y::rest) ∧ y=x+d*g ∧ b≤g ∧ g≤a+1 ∧ x+d*b<W+u:=by
  let lo:=xs.filter (fun v=>!decide (12+u≤v))
  let hi:=xs.filter (fun v=>decide (12+u≤v))
  have counts:hi.length+lo.length=xs.length:=by
    simpa [lo,hi] using (List.filter_append_perm (fun v:Nat=>decide (12+u≤v)) xs).length_eq
  have capHi:hi.length≤cap u:=occ xs fr.nodup (fun _ h=>h) u
  have inc:lo⊆xs:=List.filter_sublist.subset
  have f:=fr.restrict inc (List.filter_sublist.nodup fr.nodup)
  have bounds (v) (hv:v∈lo):v-W<u:=by
    have m:v∈xs ∧ ¬12+u≤v:=by simpa [lo] using hv
    have bnd:=fr.bound v m.1
    change 12*1≤v ∧ _ at bnd
    change v-12<u;omega
  obtain ⟨x,y,g,tail,pm,eq,l,h,price⟩:=wheel_pair (a:=a) (span:=u) f (fun _ _=>Or.inl rfl)
    hd hb fit bounds (by omega)
  have xh:=inc (pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::tail)))
  have yh:=inc (pm.symm.subset (show y∈x::y::tail by simp))
  have ne:x<y:=by have q:=Nat.mul_pos hd (show 0<g by omega);omega
  have ry:y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr yh
  exact ⟨x,y,g,_,(List.perm_cons_erase xh).trans ((List.perm_cons_erase ry).cons x),eq,l,h,price⟩
theorem run {ok:Nat→Prop} {d:Nat} (hd:0<d) (cap:Nat→Nat) (route:List (Nat×Nat))
    (a count:Nat) {base:Nat} {xs:List Nat} (check:valid cap d route a count=true)
    (frame:Frame ok 1 xs) (tailCap:Outside cap xs) (room:count≤xs.length) (pg:Prog ok xs base d a):
    ∃ ys top,Frame ok 1 ys ∧ ys.length+2*route.length=xs.length ∧ base+route.length*W≤top ∧
      top≤base+tripCost d route ∧ Prog ok ys top d (endWidth route a) ∧ Trace xs ys route.length base top:=by
  induction route generalizing a count base xs with
  | nil=>exact ⟨xs,base,frame,by simp,by simp,by simp [tripCost],pg,trace_start frame.nodup base⟩
  | cons step route ih=>
    obtain ⟨b,u⟩:=step
    obtain ⟨okStep,more⟩:=Bool.and_eq_true_iff.mp check
    obtain ⟨bp,bFit,_,fit⟩:=of_decide_eq_true okStep
    obtain ⟨x,y,g,rest,pm,eq,lb,ub,price⟩:=pick (a:=a) (u:=u) frame tailCap hd bp bFit (by omega)
    have len:=pm.length_eq
    simp only [List.length_cons] at len
    have sx:=pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::rest))
    have sy:=pm.symm.subset (show y∈x::y::rest by simp)
    have sub:rest⊆xs:=fun z hz=>pm.symm.subset (by simp [hz])
    have fr:=frame.restrict sub (List.nodup_cons.mp (List.nodup_cons.mp (pm.nodup_iff.mp frame.nodup)).2).2
    have pr:=grow_pair pm frame.nodup (frame.good x sx) (frame.good y sy) eq ub pg
    have reduced:Outside cap rest:=fun ss nd sel i=>tailCap ss nd (fun _ h=>sub (sel h)) i
    obtain ⟨ys,top,ff,sz,lo,hi,progress,trace⟩:=ih (a+b) (count-2) more fr reduced (by omega)
      (base:=base+x) (fun i h=>pr i (by omega))
    have lower:=frame.bound x sx
    simp only [Nat.mul_one] at lower
    simp only [List.length_cons,tripCost]
    refine ⟨ys,top,ff,by omega,?_,by omega,progress,trace_step pm frame.nodup trace⟩
    rw [Nat.succ_mul];omega
end TargetSums.FreeGrid.Grid.SpacedRoute
namespace TargetSums.FreeGrid.Grid.SmallThirdBase
open TargetSums.OddPairMatching
def sites : List Nat := List.range' 4 27
theorem in_sites {x:Nat} (lo:4≤x) (hi:x≤30):x∈sites:=List.mem_range'.mpr ⟨x-4,by omega,by omega⟩
private theorem pick (s slots:Nat) (lo:7+2*slots≤s) (hi:s+2*slots≤61)
    (ban:List Nat) (k:Nat) (room:ban.length+k≤slots):
    ∃ xs:List Nat, xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=k*s ∧ xs.length=2*k := by
  let a:=max 4 (s-30)
  let left:=fun i:Nat=>a+i
  let right:=fun i:Nat=>s-left i
  let es:List Edge:=(List.range slots).map (fun i=>(left i,right i))
  have bounds (i) (h:i∈List.range slots) :
      4≤left i ∧ left i≤30 ∧ 4≤right i ∧ right i≤30 := by
    have n:=List.mem_range.mp h
    dsimp only [left,right,a]
    omega
  have cross (i) (hi:i∈List.range slots) (j) (hj:j∈List.range slots):left i<right j:=by
    have u:=List.mem_range.mp hi;have v:=List.mem_range.mp hj
    dsimp only [left,right,a];omega
  have nd:(verts es).Nodup:=disjoint_edges left right List.nodup_range
    (fun i _ j _ eq=>by dsimp [left] at eq;omega)
    (fun i hi j hj eq=>by have x:=bounds i hi;have y:=bounds j hj;dsimp [right,left] at eq x y;omega) cross
  have good:verts es⊆sites:=by
    intro x hx
    obtain ⟨e,he,h⟩:=vert_mem.mp hx
    obtain ⟨i,hin,rfl⟩:=List.mem_map.mp he
    obtain ⟨l,u,v,w⟩:=bounds i hin
    rcases h with e|e
    · exact e ▸ in_sites l u
    · exact e ▸ in_sites v w
  have amount (e) (he:e∈es):e.1+e.2=s:=by
    obtain ⟨i,h,rfl⟩:=List.mem_map.mp he
    have pos:=cross i h i h
    change left i < s-left i at pos
    change left i + (s-left i)=s
    omega
  exact collect es nd good amount ban k (by simpa [es] using room)
private structure Choice where
  u : Nat
  a : Nat
  v : Nat
  b : Nat
private def slots (s:Nat) := min ((s-7)/2) ((61-s)/2)
private def valid (n h:Nat) (p:Choice) : Prop :=
  7≤p.u ∧ p.u≤61 ∧ 7≤p.v ∧ p.v≤61 ∧
  h+p.a≤slots p.u ∧ h+2*p.a+p.b≤slots p.v ∧ p.a*p.u+p.b*p.v=n
private instance (n h:Nat) (p:Choice) : Decidable (valid n h p) := by
  unfold valid
  infer_instance
private def choice (n code:Nat) : Choice :=
  let m:=code/2
  let s:=n/m
  let k:=n%m
  if code%2=0 then ⟨s+1,k,s,m-k⟩ else ⟨s,m-k,s+1,k⟩
private theorem realize (n h:Nat) (p:Choice) (checked:valid n h p)
    (ban:List Nat) (size:ban.length≤h) :
    ∃ xs:List Nat,xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=n:=by
  obtain ⟨ul,uu,vl,vu,hu,hv,total⟩:=checked
  have bound (s:Nat) (lo:7≤s) (hi:s≤61):
      7+2*slots s≤s ∧ s+2*slots s≤61:=by dsimp [slots];omega
  have U:=bound p.u ul uu
  have V:=bound p.v vl vu
  obtain ⟨xs,xu,xi,xa,xsSum,xl⟩:=pick p.u (slots p.u) U.1 U.2 ban p.a (by omega)
  obtain ⟨ys,yu,yi,ya,ysSum,_⟩:=pick p.v (slots p.v) V.1 V.2 (xs++ban) p.b
    (by rw [List.length_append];omega)
  refine ⟨xs++ys,List.nodup_append.mpr ⟨xu,yu,?_⟩,fun _ h=>(List.mem_append.mp h).elim (xi ·) (yi ·),?_,?_⟩
  · intro x hx y hy eq
    exact ya y hy (List.mem_append_left _ (eq ▸ hx))
  · intro x hx
    rcases List.mem_append.mp hx with f|f
    · exact xa x f
    · exact fun m=>ya x f (List.mem_append_right _ m)
  · rw [List.sum_append,xsSum,ysSum,total]
private def plan : Array Nat := #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 6, 6, 8, 6, 8, 8, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 8, 8, 8, 9, 8, 8, 10, 9, 8, 8, 10, 10, 8, 10, 10, 10, 8, 10, 10, 10, 10, 10, 11, 10, 10, 10, 10, 11, 10, 10, 10, 11, 11, 10, 10, 10, 12, 11, 10, 10, 12, 12, 11, 10, 10, 12, 12, 12, 10, 13, 12, 12, 12, 10, 13, 13, 12, 12, 12, 14, 13, 13, 12, 12, 12, 15, 14, 13, 12]
private theorem table : ∀k:Fin 221, valid (20+k.val) 3 (choice (20+k.val) (plan[k.val]!)):=by decide +kernel
theorem dense {xs:List Nat} (nd:xs.Nodup) (part:xs⊆sites) (many:24≤xs.length) (n:Nat) (lo:20≤n) (hi:n≤240):
    ∃ys:List Nat,ys.Nodup ∧ ys⊆xs ∧ ys.sum=n:=by
  let pred:=fun x:Nat=>decide (x∈xs)
  let miss:=sites.filter (fun x=>!pred x)
  let live:=sites.filter pred
  have total:live.length+miss.length=27:=by simpa [live,miss,sites] using (List.filter_append_perm pred sites).length_eq
  have sub:xs⊆live:=fun _ h=>List.mem_filter.mpr ⟨part h,decide_eq_true h⟩
  have count:=nd.length_le_of_subset sub
  let k:Fin 221:=⟨n-20,by omega⟩
  have eq:n=20+k.val:=by dsimp [k];omega
  have cert:=table k
  rw [←eq] at cert
  obtain ⟨ys,un,dom,avoid,sum⟩:=realize n 3 _ cert miss (by omega)
  refine ⟨ys,un,?_,sum⟩
  intro x hx
  apply Classical.byContradiction;intro no
  exact avoid x hx (List.mem_filter.mpr ⟨dom hx,by simp [pred,no]⟩)
end TargetSums.FreeGrid.Grid.SmallThirdBase
set_option maxHeartbeats 6000000
namespace TargetSums.FreeGrid.GridEven
open PackedPairs Grid
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
private theorem eqSum {xs ys:List Nat} (perm:xs.Perm ys):xs.sum=ys.sum:=by
  induction perm with
  | nil=>rfl
  | cons _ _ ih=>simp [ih]
  | swap=>simp [Nat.add_left_comm]
  | trans _ _ ih jh=>exact ih.trans jh
private theorem tiny_triple_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem complement_third_bank {n:Nat} (nlo:4100≤n) (nhi:n≤5903) (c:Nat→Fin 3) (k:Fin 3)
    (all res:List Nat) (many:60≤all.length) (nd:all.Nodup) (lowerBank:24≤(all.filter (fun v=>decide (v<93))).length)
    (good:∀x∈all,12≤x ∧ x<372 ∧ x%3=0 ∧ c x=k)
    (unit : UnitResidue 3 r) (rlen:res.length=2) (cleanR:res.Nodup) (budget:res.sum≤763)
    (reserve:∀x∈res,c x=k ∧ 0<x ∧ x<n ∧ x%3=r%3) : Represented n c := by
  let vals:=all.map (·/3)
  let ok:=fun v:Nat=>0<3*v ∧ 3*v<n ∧ c (3*v)=k
  have valueInfo (v) (hv:v∈vals):ok v ∧ 4≤v ∧ v≤123:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
    have h:=good x hx
    have mul:3*(x/3)=x:=by omega
    exact ⟨by dsimp only [ok];rw [mul];exact ⟨by omega,by omega,h.2.2.2⟩,by omega,by omega⟩
  have ndv:vals.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    have a:=good x hx;have b:=good y hy
    exact ne (by omega)))
  let low:=vals.filter (fun v=>decide (v<31))
  let high:=vals.filter (fun v=>!decide (v<31))
  have sizes:low.length+high.length=vals.length:=by
    simpa [low,high] using (List.filter_append_perm (fun v:Nat=>decide (v<31)) vals).length_eq
  have equiv:low=(all.filter (fun v=>decide (v<93))).map (·/3):=by
    dsimp [low,vals]
    rw [List.filter_map]
    congr 1; apply List.filter_congr;intro x hx
    simp [Function.comp_def];omega
  have ln:24≤low.length:=by rw [equiv,List.length_map];exact lowerBank
  have below (v) (hv:v∈low):v∈vals ∧ v<31:=by simpa [low] using hv
  have above (v) (hv:v∈high):v∈vals ∧ 31≤v:=by
    have a:v∈vals ∧ ¬v<31:=by simpa [high] using hv
    exact ⟨a.1,by omega⟩
  have inset:low⊆SmallThirdBase.sites:=fun v h=>SmallThirdBase.in_sites (valueInfo v (below v h).1).2.1 (by have a:=below v h;omega)
  have lowNd:low.Nodup:=List.filter_sublist.nodup ndv
  have hn:high.Nodup:=List.filter_sublist.nodup ndv
  have small:=lowNd.length_le_of_subset inset
  have card:SmallThirdBase.sites.length=27:=rfl
  have vn:vals.length=all.length:=by simp [vals]
  obtain ⟨removed,wholeLow⟩:=PackedPairs.extract lowNd inset
  have lcap:=eqSum wholeLow
  rw [List.sum_append] at lcap
  have absolute:SmallThirdBase.sites.sum=459:=by decide +kernel
  have lowerMass:=distinct_weight (w:=4) lowNd (fun v hv=>(valueInfo v (below v hv).1).2.1)
  have lowTri:=triangle_mono ln
  change 276≤triangle low.length at lowTri
  have lowerWeight:=Nat.mul_le_mul_right 4 ln
  have global:=distinct_weight (w:=4) ndv (fun v hv=>(valueInfo v hv).2.1)
  have allCount:60≤vals.length:=by omega
  have tri:=triangle_mono allCount
  change 1770≤triangle vals.length at tri
  have weights:=Nat.mul_le_mul_right 4 allCount
  have together:=eqSum (List.filter_append_perm (fun v:Nat=>decide (v<31)) vals)
  change (low++high).sum=vals.sum at together
  rw [List.sum_append] at together
  have interval (z:Nat) (lo:20≤z) (hi:z≤low.sum-20):Made ok high z:=by
    have realize (xs:List Nat) (un:xs.Nodup) (ins:xs⊆low) (sm:xs.sum=z):Made ok high z:=by
      refine ⟨xs,un,?_,sm⟩
      intro v hv
      have b:=below v (ins hv)
      exact ⟨(valueInfo v b.1).1,fun h=>by have a:=above v h;omega⟩
    by_cases close:z≤240
    · obtain ⟨xs,un,part,sum⟩:=SmallThirdBase.dense lowNd inset ln z lo close
      exact realize xs un part sum
    obtain ⟨ys,yu,part,sum⟩:=SmallThirdBase.dense lowNd inset ln (low.sum-z) (by omega) (by omega)
    obtain ⟨xs,split⟩:=PackedPairs.extract yu part
    have nu:=(List.nodup_append.mp (split.nodup_iff.mp lowNd)).2.1
    have e:=eqSum split
    rw [List.sum_append,sum] at e
    exact realize xs nu (fun _ h=>split.symm.subset (List.mem_append_right _ h)) (by omega)
  have total:=absorb (cap:=124) (by omega:20+124≤low.sum-20) hn
    (fun x hx=>⟨(valueInfo x (above x hx).1).1,by have a:=valueInfo x (above x hx).1;omega⟩) interval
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
  · rw [List.sum_append,tiny_triple_sum,sumxs];omega
end TargetSums.FreeGrid.GridEven
namespace TargetSums.FreeGrid.Grid.Dense118Edges
open ShortEdges
theorem small_three {xs:List Nat} (nd:xs.Nodup) (many:118≤xs.length)
    (bounds:∀v∈xs,12≤v ∧ v<372) (blocks:BlockUnique xs)
    (one:∀v∈xs,v+1∉xs) (two:∀v∈xs,v+2<60→v+2∉xs):
    Edges 3 (xs.filter (fun v=>decide (v<60))):=by
  classical
  let low:=xs.filter (fun v=>decide (v<60))
  let high:=xs.filter (fun v=>!decide (v<60))
  have total:low.length+high.length=xs.length:=by
    simpa [low,high] using (List.filter_append_perm (fun v:Nat=>decide (v<60)) xs).length_eq
  have big (v) (hv:v∈high):v∈xs ∧ 60≤v:=by simpa [high] using hv
  have highSize:high.length≤104:=count_blocks (List.filter_sublist.nodup nd) (·/3) 20 104
    (fun v hv=>by have a:=big v hv;have b:=bounds v a.1;omega)
    (fun x hx y hy=>blocks x (big x hx).1 y (big y hy).1)
  apply Classical.byContradiction;intro no
  obtain ⟨core,sub,room,three⟩:=erase 3 (by decide) low (List.filter_sublist.nodup nd) no
  have get (v) (hv:v∈core):v∈xs ∧ v<60:=by simpa [low] using sub.subset hv
  have inject (x) (hx:x∈core) (y) (hy:y∈core) (same:x/4=y/4):x=y:=by
    apply Classical.byContradiction;intro ne
    have drop (v w:Nat) (hv:v∈core) (hw:w∈core) (h:v<w ∧ w<v+4):False:=by
      have v0:=get v hv;have w0:=get w hw
      rcases (show w=v+1 ∨ w=v+2 ∨ w=v+3 by omega) with e|e|e
      · subst w;exact one v v0.1 w0.1
      · subst w;exact two v v0.1 w0.2 w0.1
      · subst w;exact three v hv hw
    exact (equal_or_close ne same (by decide:0<4)).elim (drop x y hx hy) (drop y x hy hx)
  have size:core.length≤12:=count_blocks (sub.nodup (List.filter_sublist.nodup nd)) (·/4) 3 12
    (fun v hv=>by have a:=get v hv;have b:=bounds v a.1;omega) inject
  omega
end TargetSums.FreeGrid.Grid.Dense118Edges
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
def shortUnits (xs:List Nat):=xs.filter (fun v=>decide (v<105 ∧ v%3≠0))
theorem shortBank {n:Nat} (lo:4100≤n) (hi:n≤5903) {c:Nat→Fin 3} {k:Fin 3}
    {all xs:List Nat} (nd:all.Nodup) (sites:Sites all c k) (inc:xs⊆all) (du:xs.Nodup)
    (length:118≤xs.length) (blocks:BlockUnique xs) (few:(shortUnits xs).length≤1) (many:60≤(multiples xs).length) (rich:3≤(nonmultiples all).length):Represented n c:=by
  let ms:=multiples xs
  have mn:ms.Nodup:=List.filter_sublist.nodup du
  have goods (v) (hv:v∈ms):12≤v ∧ v<372 ∧ v%3=0 ∧ c v=k:=by
    have h:v∈xs ∧ v%3=0:=by simpa [ms,multiples] using hv
    have g:=sites v (inc h.1)
    exact ⟨g.1,g.2.1,h.2,g.2.2⟩
  let ls:=xs.filter (fun x=>decide (x<93))
  let hs:=xs.filter (fun x=>!decide (x<93))
  have sp:ls.length+hs.length=xs.length:=partition ..
  have top (v) (hv:v∈hs):v∈xs ∧ 93≤v:=by
    have a:v∈xs ∧ ¬v<93:=by simpa [hs] using hv
    exact ⟨a.1,by omega⟩
  have cap:hs.length≤93:=count_blocks (List.filter_sublist.nodup du) (·/3) 31 93 (fun v hv=>by
    have b:=top v hv;have g:=sites v (inc b.1);omega) (fun x hx y hy=>blocks x (top x hx).1 y (top y hy).1)
  have p:(multiples ls).length+(nonmultiples ls).length=ls.length:=partition ..
  have num:(nonmultiples ls).length≤(shortUnits xs).length:=(List.filter_sublist.nodup (List.filter_sublist.nodup du)).length_le_of_subset (by
    intro v hv;have b:v∈xs ∧ v%3≠0 ∧ v<93:=by simpa [nonmultiples,ls,and_assoc,and_left_comm,and_comm] using hv
    exact List.mem_filter.mpr ⟨b.1,decide_eq_true ⟨by omega,b.2.1⟩⟩)
  have same:multiples ls=ms.filter (fun x=>decide (x<93)):=by
    dsimp [multiples,ls,ms];simp only [List.filter_filter];congr 1;funext x;apply Bool.and_comm
  rw [same] at p
  have low:24≤(ms.filter (fun x=>decide (x<93))).length:=by omega
  let us:=nonmultiples all
  have un:us.Nodup:=List.filter_sublist.nodup nd
  have good (w) (hw:w∈us):w∈all ∧ w%3≠0:=by simpa [us,nonmultiples] using hw
  have use (u v:Nat) (hu:u∈us) (hv:v∈us) (diff:u≠v) (same:u%3=v%3):Represented n c:=by
    have a:=good u hu;have b:=good v hv
    have su:=sites u a.1;have sv:=sites v b.1
    have selected:=fun (r:Nat) (ra:u%3=r%3) (unit:UnitResidue 3 r)=>GridEven.complement_third_bank lo hi c k ms [u,v] many mn low goods unit rfl (by simp [diff])
      (by simp;omega) (by
        intro w hw
        rcases (show w=u ∨ w=v by simpa using hw) with rfl|rfl
        · exact ⟨su.2.2,by omega,by omega,ra⟩
        · exact ⟨sv.2.2,by omega,by omega,same ▸ ra⟩)
    rcases (show u%3=1 ∨ u%3=2 by omega) with p|p
    · exact selected 1 p (Nine.unit_kind 2 (by decide))
    · exact selected 2 p (Nine.unit_kind 3 (by decide))
  change 3≤us.length at rich
  match us with
  | a::b::e::tl=>
    have m:=List.nodup_cons.mp un
    have m2:=List.nodup_cons.mp m.2
    have ab:a≠b:=fun eq=>m.1 (by simp [eq])
    have ae:a≠e:=fun eq=>m.1 (by simp [eq])
    have be:b≠e:=fun eq=>m2.1 (by simp [eq])
    have aa:=good a (by simp);have bb:=good b (by simp);have ee:=good e (by simp)
    rcases (show a%3=b%3 ∨ a%3=e%3 ∨ b%3=e%3 by omega) with h|h|h
    · exact use a b (by simp) (by simp) ab h
    · exact use a e (by simp) (by simp) ae h
    · exact use b e (by simp) (by simp) be h
  | []|[_]|[_,_]=>simp at rich
end TargetSums.FreeGrid.Grid.ShiftColor
namespace TargetSums.FreeGrid.GridEven.LongBank
open PackedPairs Grid
private theorem sum_cap (xs:List Nat) (cap:Nat) (safe:∀x∈xs,x≤cap):xs.sum≤cap*xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h:=safe x (by simp)
    have tail:=ih (fun y hy=>safe y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.mul_succ];omega
private theorem growth (xs:List Nat) (safe:∀x∈xs,x≤371) (t:Nat):
    (xs.take (t+3)).sum≤(xs.take t).sum+1113:=by
  induction t generalizing xs with
  | zero=>
    have h:=sum_cap (xs.take 3) 371 (fun v hv=>safe v ((List.take_sublist ..).subset hv))
    have l:(xs.take 3).length≤3:=by rw [List.length_take];exact Nat.min_le_left ..
    simp only [Nat.zero_add,List.take_zero,List.sum_nil];omega
  | succ t ih=>
    cases xs with
    | nil=>simp
    | cons x xs=>
      have hind:=ih xs (fun y hy=>safe y (by simp [hy]))
      change x+(xs.take (t+3)).sum≤x+(xs.take t).sum+1113
      omega
private theorem climb (f:Nat→Nat) (k n reach:Nat) (first:f 0+60≤n) (room:1173≤reach)
    (step:∀i,f (i+1)≤f i+1113) (last:n≤f k+reach):
    ∃i≤k,f i+60≤n ∧ n≤f i+reach:=by
  induction k with
  | zero=>exact ⟨0,by omega,first,last⟩
  | succ k ih=>
    by_cases done:n≤f k+reach
    · obtain ⟨i,l,h,t⟩:=ih done;exact ⟨i,by omega,h,t⟩
    · have inc:=step k;exact ⟨k+1,by omega,by omega,last⟩
theorem choose {n m r:Nat} (unit:UnitResidue 3 r) (low:4100≤n) (high:n≤5903)
    (vals res:List Nat) (len:vals.length=m) (nd:vals.Nodup) (pos:∀v∈vals,4≤v)
    (small:28≤m) (stock:40≤m ∧ 29≤res.length ∨ 39≤res.length)
    (rnod:res.Nodup) (info:∀w∈res,105≤w ∧ w≤371 ∧ w%3=r%3):
    ∃sel:List Nat, sel.Nodup ∧ sel⊆res ∧ sel.sum%3=n%3 ∧ sel.sum+60≤n ∧ n+60≤sel.sum+3*vals.sum:=by
  obtain ⟨j,jd,remainder⟩:=choose_residue unit n
  let k:=(res.length-j)/3
  let f:=fun i=>(res.take (j+3*i)).sum
  have validJ:j≤res.length:=by rcases stock with ⟨_,sz⟩|sz <;> omega
  have full:j+3*k≤res.length:=by dsimp [k];omega
  have lost:res.length≤j+3*k+2:=by dsimp [k];omega
  have mass:=distinct_weight (w:=4) nd pos
  have length28:28≤vals.length:=by omega
  have tw:=triangle_mono length28
  change 378≤triangle vals.length at tw
  have bank:490≤vals.sum:=by omega
  have bound:=sum_cap (res.take j) 371 (fun v h=>(info v ((List.take_sublist ..).subset h)).2.1)
  have l0:(res.take j).length=j:=by simp [Nat.min_eq_left validJ]
  have first:f 0+60≤n:=by simp only [f,Nat.mul_zero,Nat.add_zero];omega
  have step (i:Nat):f (i+1)≤f i+1113:=by
    have e:=growth res (fun x hx=>(info x hx).2.1) (j+3*i)
    simpa [f,Nat.mul_add,Nat.add_assoc] using e
  have fullSize:(res.take (j+3*k)).length=j+3*k:=by simp [Nat.min_eq_left full]
  have value:=distinct_weight (w:=105) ((List.take_sublist (j+3*k) res).nodup rnod)
    (fun v h=>(info v ((List.take_sublist ..).subset h)).1)
  have last:n≤f k+(3*vals.sum-60):=by
    dsimp [f]
    rcases stock with ⟨big,enough⟩|enough
    · have m40:40≤vals.length:=by omega
      have a:=triangle_mono m40;change 780≤triangle vals.length at a
      have l27:27≤(res.take (j+3*k)).length:=by omega
      have b:=triangle_mono l27;change 351≤triangle (res.take (j+3*k)).length at b
      omega
    · have l37:37≤(res.take (j+3*k)).length:=by omega
      have a:=triangle_mono l37;change 666≤triangle (res.take (j+3*k)).length at a
      omega
  obtain ⟨i,le,lb,ub⟩:=climb f k n (3*vals.sum-60) first (by omega) step last
  let sel:=res.take (j+3*i)
  have sub:sel⊆res:=(List.take_sublist ..).subset
  have l:sel.length=j+3*i:=by simp [sel,Nat.min_eq_left (show j+3*i≤res.length by omega)]
  have mod:sel.sum%3=n%3:=by
    rw [sum_congr_residue (r:=r) (fun x hx=>(info x (sub hx)).2.2),l]
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
    exact remainder
  exact ⟨sel,(List.take_sublist ..).nodup rnod,sub,mod,lb,by change n≤sel.sum+(3*vals.sum-60) at ub;omega⟩
end TargetSums.FreeGrid.GridEven.LongBank
set_option maxHeartbeats 6000000
namespace TargetSums.FreeGrid.GridEven
open PackedPairs Grid
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
private theorem longBank_eqSum {xs ys:List Nat} (perm:xs.Perm ys):xs.sum=ys.sum:=by
  induction perm with
  | nil=>rfl
  | cons _ _ ih=>simp [ih]
  | swap=>simp [Nat.add_left_comm]
  | trans _ _ ih jh=>exact ih.trans jh
private theorem longBank_tiny_triple_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem long_third_bank {n:Nat} (nlo:4100≤n) (nhi:n≤5903) (c:Nat→Fin 3) (k:Fin 3)
    (all res:List Nat) (many:28≤all.length) (nd:all.Nodup) (lowerBank:24≤(all.filter (fun v=>decide (v<93))).length)
    (good:∀x∈all,12≤x ∧ x<372 ∧ x%3=0 ∧ c x=k)
    (unit : UnitResidue 3 r) (stock:40≤all.length ∧ 29≤res.length ∨ 39≤res.length) (cleanR:res.Nodup)
    (reserve:∀x∈res,c x=k ∧ 105≤x ∧ x<372 ∧ x%3=r%3) : Represented n c := by
  let vals:=all.map (·/3)
  let ok:=fun v:Nat=>0<3*v ∧ 3*v<n ∧ c (3*v)=k
  have valueInfo (v) (hv:v∈vals):ok v ∧ 4≤v ∧ v≤123:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
    have h:=good x hx
    have mul:3*(x/3)=x:=by omega
    exact ⟨by dsimp only [ok];rw [mul];exact ⟨by omega,by omega,h.2.2.2⟩,by omega,by omega⟩
  have ndv:vals.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    have a:=good x hx;have b:=good y hy
    exact ne (by omega)))
  let low:=vals.filter (fun v=>decide (v<31))
  let high:=vals.filter (fun v=>!decide (v<31))
  have sizes:low.length+high.length=vals.length:=by
    simpa [low,high] using (List.filter_append_perm (fun v:Nat=>decide (v<31)) vals).length_eq
  have equiv:low=(all.filter (fun v=>decide (v<93))).map (·/3):=by
    dsimp [low,vals]
    rw [List.filter_map]
    congr 1; apply List.filter_congr;intro x hx
    simp [Function.comp_def];omega
  have ln:24≤low.length:=by rw [equiv,List.length_map];exact lowerBank
  have below (v) (hv:v∈low):v∈vals ∧ v<31:=by simpa [low] using hv
  have above (v) (hv:v∈high):v∈vals ∧ 31≤v:=by
    have a:v∈vals ∧ ¬v<31:=by simpa [high] using hv
    exact ⟨a.1,by omega⟩
  have inset:low⊆SmallThirdBase.sites:=fun v h=>SmallThirdBase.in_sites (valueInfo v (below v h).1).2.1 (by have a:=below v h;omega)
  have lowNd:low.Nodup:=List.filter_sublist.nodup ndv
  have hn:high.Nodup:=List.filter_sublist.nodup ndv
  have small:=lowNd.length_le_of_subset inset
  have card:SmallThirdBase.sites.length=27:=rfl
  have vn:vals.length=all.length:=by simp [vals]
  obtain ⟨removed,wholeLow⟩:=PackedPairs.extract lowNd inset
  have lcap:=longBank_eqSum wholeLow
  rw [List.sum_append] at lcap
  have absolute:SmallThirdBase.sites.sum=459:=by decide +kernel
  have lowerMass:=distinct_weight (w:=4) lowNd (fun v hv=>(valueInfo v (below v hv).1).2.1)
  have lowTri:=triangle_mono ln
  change 276≤triangle low.length at lowTri
  have lowerWeight:=Nat.mul_le_mul_right 4 ln
  have together:=longBank_eqSum (List.filter_append_perm (fun v:Nat=>decide (v<31)) vals)
  change (low++high).sum=vals.sum at together
  rw [List.sum_append] at together
  have interval (z:Nat) (lo:20≤z) (hi:z≤low.sum-20):Made ok high z:=by
    have realize (xs:List Nat) (un:xs.Nodup) (ins:xs⊆low) (sm:xs.sum=z):Made ok high z:=by
      refine ⟨xs,un,?_,sm⟩
      intro v hv
      have b:=below v (ins hv)
      exact ⟨(valueInfo v b.1).1,fun h=>by have a:=above v h;omega⟩
    by_cases close:z≤240
    · obtain ⟨xs,un,part,sum⟩:=SmallThirdBase.dense lowNd inset ln z lo close
      exact realize xs un part sum
    obtain ⟨ys,yu,part,sum⟩:=SmallThirdBase.dense lowNd inset ln (low.sum-z) (by omega) (by omega)
    obtain ⟨xs,split⟩:=PackedPairs.extract yu part
    have nu:=(List.nodup_append.mp (split.nodup_iff.mp lowNd)).2.1
    have e:=longBank_eqSum split
    rw [List.sum_append,sum] at e
    exact realize xs nu (fun _ h=>split.symm.subset (List.mem_append_right _ h)) (by omega)
  have total:=absorb (cap:=124) (by omega:20+124≤low.sum-20) hn
    (fun x hx=>⟨(valueInfo x (above x hx).1).1,by have a:=valueInfo x (above x hx).1;omega⟩) interval
  obtain ⟨sel,sn,subset,mod,cap,room⟩:=LongBank.choose unit nlo nhi vals res vn ndv (fun v hv=>(valueInfo v hv).2.1)
    many stock cleanR (fun w hw=>by have e:=reserve w hw;exact ⟨e.2.1,by omega,e.2.2.2⟩)
  let q:=(n-sel.sum)/3
  have eq:3*q+sel.sum=n:=by dsimp [q]; omega
  obtain ⟨xs,du,goods,sumxs⟩:=total q (by omega) (by omega)
  have clean3:(xs.map (3*·)).Nodup:=List.pairwise_map.mpr (du.imp (by intro x y ne e;exact ne (by omega)))
  have nz:r%3≠0:=by
    obtain ⟨i,_,hi⟩:=choose_residue unit 1
    intro e
    rw [Nat.mul_mod,e] at hi
    simp at hi
  have disj:(sel++xs.map (3*·)).Nodup:=by
    apply List.nodup_append.mpr
    refine ⟨sn,clean3,?_⟩
    intro x hx y hy e
    obtain ⟨i,_,ei⟩:=List.mem_map.mp hy
    have hx':=(reserve x (subset hx)).2.2.2
    omega
  apply made_represents (k:=k)
  refine ⟨sel++xs.map (3*·),disj,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · have v:=reserve y (subset h)
      exact ⟨⟨by omega,by omega,v.1⟩,by simp⟩
    · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
      exact ⟨(goods x hx).1,by simp⟩
  · rw [List.sum_append,longBank_tiny_triple_sum,sumxs];omega
end TargetSums.FreeGrid.GridEven
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
theorem allBank {n:Nat} (lo:4100≤n) (hi:n≤5903) {c:Nat→Fin 3} {k:Fin 3}
    {all xs:List Nat} (nd:all.Nodup) (sites:Sites all c k) (inc:xs⊆all) (du:xs.Nodup)
    (length:118≤xs.length) (blocks:BlockUnique xs) (few:(shortUnits xs).length≤1)
    (rich:3≤(nonmultiples all).length):Represented n c:=by
  let ms:=multiples xs
  by_cases dense:60≤ms.length
  · exact shortBank lo hi nd sites inc du length blocks few dense rich
  have mn:ms.Nodup:=List.filter_sublist.nodup du
  have geo (v) (h:v∈xs):12≤v ∧ v<372 ∧ c v=k:=sites v (inc h)
  have goods (v) (h:v∈ms):12≤v ∧ v<372 ∧ v%3=0 ∧ c v=k:=by
    have f:v∈xs ∧ v%3=0:=by simpa [ms,multiples] using h
    have g:=geo v f.1;exact ⟨g.1,g.2.1,f.2,g.2.2⟩
  have lowCount (t:Nat) (small:t≤35):
      t≤(ms.filter (fun v=>decide (v<3*t))).length+7:=by
    let ls:=xs.filter (fun x=>decide (x<3*t))
    let hs:=xs.filter (fun x=>!decide (x<3*t))
    have count:ls.length+hs.length=xs.length:=partition ..
    have top (v) (hv:v∈hs):v∈xs ∧ 3*t≤v:=by simpa [hs] using hv
    have cap:hs.length≤124-t:=count_blocks (List.filter_sublist.nodup du) (·/3) t (124-t)
      (fun v hv=>by have h:=top v hv;have g:=geo v h.1;omega) (fun x hx y hy=>blocks x (top x hx).1 y (top y hy).1)
    have part:(multiples ls).length+(nonmultiples ls).length=ls.length:=partition ..
    have sub:nonmultiples ls⊆shortUnits xs:=by
      intro v hv
      have f:v∈ls ∧ v%3≠0:=by simpa [nonmultiples] using hv
      have h:v∈xs ∧ v<3*t:=by simpa [ls] using f.1
      exact List.mem_filter.mpr ⟨h.1,decide_eq_true ⟨by omega,f.2⟩⟩
    have num:=((List.filter_sublist.nodup (List.filter_sublist.nodup du)):(nonmultiples ls).Nodup).length_le_of_subset sub
    have same:multiples ls=ms.filter (fun x=>decide (x<3*t)):=by
      dsimp [multiples,ls,ms];simp only [List.filter_filter];congr 1;funext x;apply Bool.and_comm
    change (nonmultiples ls).length≤(shortUnits xs).length at num
    rw [same] at part;omega
  have l93:=lowCount 31 (by decide)
  change 31≤(ms.filter (fun v=>decide (v<93))).length+7 at l93
  have l105:=lowCount 35 (by decide)
  change 35≤(ms.filter (fun v=>decide (v<105))).length+7 at l105
  have sub105: (ms.filter (fun v=>decide (v<105))).length≤ms.length:=List.length_filter_le ..
  let us:=nonmultiples xs
  let big:=us.filter (fun v=>decide (105≤v))
  let early:=us.filter (fun v=>!decide (105≤v))
  have total:ms.length+us.length=xs.length:=partition ..
  have sep:big.length+early.length=us.length:=partition ..
  have smallSub:early⊆shortUnits xs:=by
    intro v hv
    have f:v∈us ∧ v<105:=by simpa [early] using hv
    have g:v∈xs ∧ v%3≠0:=by simpa [us,nonmultiples] using f.1
    exact List.mem_filter.mpr ⟨g.1,decide_eq_true ⟨f.2,g.2⟩⟩
  have ub:=((List.filter_sublist.nodup (List.filter_sublist.nodup du)):early.Nodup).length_le_of_subset smallSub
  change early.length≤(shortUnits xs).length at ub
  have clean:big.Nodup:=List.filter_sublist.nodup (List.filter_sublist.nodup du)
  have access (v:Nat) (hv:v∈big):v∈xs ∧ 105≤v ∧ v%3≠0:=by
    have f:v∈us ∧ 105≤v:=by simpa [big] using hv
    have g:v∈xs ∧ v%3≠0:=by simpa [us,nonmultiples] using f.1
    exact ⟨g.1,f.2,g.2⟩
  have use (pool:List Nat) (pd:pool.Nodup) (part:pool⊆big) (heavy:big.length≤2*pool.length)
      (r:Nat) (unit:UnitResidue 3 r) (same:∀v∈pool,v%3=r%3):Represented n c:=by
    have stock:40≤ms.length ∧ 29≤pool.length ∨ 39≤pool.length:=by omega
    apply GridEven.long_third_bank lo hi c k ms pool (by omega) mn (by omega) goods unit stock pd
    intro v hv
    have e:=access v (part hv);have s:=geo v e.1
    exact ⟨s.2.2,e.2.1,s.2.1,same v hv⟩
  let ones:=big.filter (fun v=>decide (v%3=1))
  let twos:=big.filter (fun v=>!decide (v%3=1))
  have sizes:ones.length+twos.length=big.length:=partition ..
  by_cases greater:big.length≤2*ones.length
  · exact use ones (List.filter_sublist.nodup clean) List.filter_sublist.subset greater 1 (Nine.unit_kind 2 (by decide))
      (fun _ h=>of_decide_eq_true (List.mem_filter.mp h).2)
  · apply use twos (List.filter_sublist.nodup clean) List.filter_sublist.subset (by omega) 2 (Nine.unit_kind 3 (by decide))
    intro v hv;have f:v∈big ∧ v%3≠1:=by simpa [twos] using hv
    have e:=access v f.1;omega
end TargetSums.FreeGrid.Grid.ShiftColor
namespace TargetSums.FreeGrid.Grid.CloserThirds
open PackedPairs ShortEdges
def early (xs:List Nat):=xs.filter (fun v=>decide (v<105 ∧ v%3≠0))
private theorem early_spec {xs:List Nat} {v:Nat} (h:v∈early xs):v∈xs ∧ v<105 ∧ v%3≠0:=by simpa [early] using h
theorem multiple_edges {xs:List Nat} (nd:xs.Nodup) (many:118≤xs.length) (bounds:∀v∈xs,12≤v ∧ v<372)
    (blocks:BlockUnique xs) (k:Nat) (small:k≤15) (room:(early xs).length+4≤k):
    Edges 3 (multiples (xs.filter (fun v=>decide (v<12+6*k)))):=by
  let low:=xs.filter (fun v=>decide (v<12+6*k))
  let high:=xs.filter (fun v=>!decide (v<12+6*k))
  have allCount:low.length+high.length=xs.length:=partition ..
  have hi (v) (hv:v∈high):v∈xs ∧ 12+6*k≤v:=by simpa [high] using hv
  have hiBound:high.length≤120-2*k:=count_blocks (List.filter_sublist.nodup nd) (·/3) (4+2*k) (120-2*k)
    (fun v hv=>by have mem:=hi v hv;have g:=bounds v mem.1;omega)
    (fun x hx y hy=>blocks x (hi x hx).1 y (hi y hy).1)
  let units:=nonmultiples low
  let ms:=multiples low
  have split:ms.length+units.length=low.length:=partition ..
  have smallUnits:units⊆early xs:=by
    intro v hv;have m:v∈low ∧ v%3≠0:=by simpa [units,nonmultiples] using hv
    have l:v∈xs ∧ v<12+6*k:=by simpa [low] using m.1
    exact List.mem_filter.mpr ⟨l.1,decide_eq_true ⟨by omega,m.2⟩⟩
  have unitCount:=((List.filter_sublist.nodup (List.filter_sublist.nodup nd)):units.Nodup).length_le_of_subset smallUnits
  change units.length≤(early xs).length at unitCount
  have mult (v) (hv:v∈ms):12≤v ∧ v<12+6*k ∧ v%3=0:=by
    have m:v∈low ∧ v%3=0:=by simpa [ms,multiples] using hv
    have l:v∈xs ∧ v<12+6*k:=by simpa [low] using m.1
    exact ⟨(bounds v l.1).1,l.2,m.2⟩
  change Edges 3 ms
  apply Classical.byContradiction;intro no
  have mn:ms.Nodup:=List.filter_sublist.nodup (List.filter_sublist.nodup nd)
  obtain ⟨core,sub,gap,none⟩:=erase 3 (by decide) ms mn no
  have cnt:core.length≤k:=count_blocks (sub.nodup mn) (·/6) 2 k
    (fun v hv=>by have m:=mult v (sub.subset hv);omega) (by
      intro v hv w hw same
      have vm:=mult v (sub.subset hv);have wm:=mult w (sub.subset hw)
      by_cases eq:v=w
      · exact eq
      rcases (show w=v+3 ∨ v=w+3 by omega) with eqv|eqv
      · exact False.elim (none v hv (eqv ▸ hw))
      · exact False.elim (none w hw (eqv ▸ hv)))
  omega
theorem better {xs:List Nat} (nd:xs.Nodup) (many:118≤xs.length) (bounds:∀v∈xs,12≤v ∧ v<372)
    (blocks:BlockUnique xs) (one:∀v∈xs,v+1∉xs) (two:∀v∈xs,v+2<72→v+2∉xs)
    (available:2≤(early xs).length):
    ∃u v x y:Nat,u%3≠0 ∧ v%3≠0 ∧ [u,v,x,x+3,y,y+3].Nodup ∧
      [u,v,x,x+3,y,y+3]⊆xs ∧ x+y+u+v≤314:=by
  have finish (u v x y:Nat) (um:u∈xs) (vm:v∈xs) (ur:u%3≠0) (vr:v%3≠0)
      (seed:[x,x+3,y,y+3].Nodup) (sub:[x,x+3,y,y+3]⊆xs) (uv:u≠v)
      (ua:u∉[x,x+3,y,y+3]) (va:v∉[x,x+3,y,y+3]) (price:x+y+u+v≤314):
      ∃u v x y:Nat,u%3≠0 ∧ v%3≠0 ∧ [u,v,x,x+3,y,y+3].Nodup ∧ [u,v,x,x+3,y,y+3]⊆xs ∧ x+y+u+v≤314:=by
    refine ⟨u,v,x,y,ur,vr,List.nodup_cons.mpr ⟨by simpa using And.intro uv ua,List.nodup_cons.mpr ⟨va,seed⟩⟩,?_,price⟩
    intro w hw;rcases List.mem_cons.mp hw with e|e
    · exact e ▸ um
    · exact (List.mem_cons.mp e).elim (fun h=>h ▸ vm) (fun h=>sub h)
  have different (u v:Nat) (a:u∈xs) (b:v∈xs) (uv:u≠v):u/3≠v/3:=fun h=>uv (blocks u a v b h)
  have disjoint (x y:Nat) (du:[x,x+3,y,y+3].Nodup):x≠y ∧ x+3≠y ∧ y+3≠x:=by
    have a:=(List.nodup_cons.mp du).1
    have b:=(List.nodup_cons.mp (List.nodup_cons.mp du).2).1
    exact ⟨fun e=>a (by simp [e]),fun e=>b (by simp [e]),fun e=>a (by simp [←e])⟩
  have distance (x y:Nat) (du:[x,x+3,y,y+3].Nodup) (inc:[x,x+3,y,y+3]⊆xs)
      (low:x+3<72 ∧ y+3<72):x+6≤y ∨ y+6≤x:=by
    have apart:=disjoint x y du
    have gap (v w:Nat) (hv:v∈xs) (hw:w∈xs) (less:w<72):v+1≠w ∧ v+2≠w:=by
      exact ⟨fun e=>one v hv (e ▸ hw),fun e=>two v hv (by omega) (e ▸ hw)⟩
    have a:=gap x y (inc (by simp)) (inc (by simp)) (by omega)
    have b:=gap y x (inc (by simp)) (inc (by simp)) (by omega)
    have c:=gap (x+3) y (inc (by simp)) (inc (by simp)) (by omega)
    have d:=gap (y+3) x (inc (by simp)) (inc (by simp)) (by omega)
    omega
  have en:(early xs).Nodup:=List.filter_sublist.nodup nd
  by_cases plenty:6≤(early xs).length
  · obtain ⟨x,y,du,inside⟩:=Dense118Edges.small_three nd many bounds blocks one (fun v hv lt=>two v hv (by omega))
    let seed:List Nat:=[x,x+3,y,y+3]
    have seedSize:seed.length=4:=rfl
    let used:=(early xs).filter (fun v=>decide (v∈seed))
    let avail:=(early xs).filter (fun v=>!decide (v∈seed))
    have counts:used.length+avail.length=(early xs).length:=partition ..
    have paid:used.length≤seed.length:=(List.filter_sublist.nodup en).length_le_of_subset
      (fun _ h=>of_decide_eq_true (List.mem_filter.mp h).2)
    obtain ⟨u,v,um,vm,uv⟩:=ShiftOddSlide.first_two (xs:=avail) (List.filter_sublist.nodup en) (by omega)
    have iu:u∈early xs ∧ u∉seed:=by simpa [avail] using um
    have iv:v∈early xs ∧ v∉seed:=by simpa [avail] using vm
    have a:=early_spec iu.1;have b:=early_spec iv.1
    have g (w) (hw:w∈seed):w∈xs ∧ w<60:=by simpa using inside hw
    have xx:=g (x+3) (by simp [seed]);have yy:=g (y+3) (by simp [seed])
    have sep:=disjoint x y du;have uvb:=different u v a.1 b.1 uv
    have spaced:=distance x y du (fun w h=>(g w h).1) ⟨by omega,by omega⟩
    exact finish u v x y a.1 b.1 a.2.2 b.2.2 du (fun w h=>(g w h).1) uv iu.2 iv.2 (by omega)
  have mk (k:Nat) (small:k≤15) (room:(early xs).length+4≤k):∃x y:Nat,[x,x+3,y,y+3].Nodup ∧
      ∀w∈[x,x+3,y,y+3],w∈xs ∧ w<12+6*k ∧ w%3=0:=by
    obtain ⟨x,y,du,inside⟩:=multiple_edges nd many bounds blocks k small room
    refine ⟨x,y,du,?_⟩
    intro w hw;have g:=inside hw;simpa [multiples,and_assoc,and_left_comm,and_comm] using g
  have build (k:Nat) (hk:k≤9) (room:(early xs).length+4≤k) (u v:Nat) (um:u∈early xs) (vm:v∈early xs)
      (uv:u≠v) (wallet:u+v+12*k≤302):
      ∃u v x y:Nat,u%3≠0 ∧ v%3≠0 ∧ [u,v,x,x+3,y,y+3].Nodup ∧
        [u,v,x,x+3,y,y+3]⊆xs ∧ x+y+u+v≤314:=by
    obtain ⟨x,y,du,g⟩:=mk k (by omega) room
    have a:=early_spec um;have b:=early_spec vm
    have xx:=g (x+3) (by simp);have yy:=g (y+3) (by simp)
    have sep:=disjoint x y du;have uvb:=different u v a.1 b.1 uv
    have spaced:=distance x y du (fun w h=>(g w h).1) ⟨by omega,by omega⟩
    exact finish u v x y a.1 b.1 a.2.2 b.2.2 du (fun w h=>(g w h).1) uv
      (fun h=>a.2.2 (g _ h).2.2) (fun h=>b.2.2 (g _ h).2.2) (by omega)
  by_cases few:(early xs).length≤4
  · obtain ⟨u,v,um,vm,uv⟩:=ShiftOddSlide.first_two en available
    have a:=early_spec um;have b:=early_spec vm;have uvb:=different u v a.1 b.1 uv
    exact build 8 (by decide) (by omega) u v um vm uv (by omega)
  let low:=(early xs).filter (fun w=>decide (w<96))
  let high:=(early xs).filter (fun w=>!decide (w<96))
  have num:low.length+high.length=(early xs).length:=partition ..
  have hi (w) (hw:w∈high):w∈xs ∧ 96≤w ∧ w<105:=by
    have m:w∈early xs ∧ 96≤w:=by simpa [high] using hw
    have e:=early_spec m.1
    exact ⟨e.1,m.2,e.2.1⟩
  have limit:=count_blocks (List.filter_sublist.nodup en:high.Nodup) (·/3) 32 3
    (fun w hw=>by have z:=hi w hw;omega) (fun x hx y hy=>blocks x (hi x hx).1 y (hi y hy).1)
  change high.length≤3 at limit
  obtain ⟨u,v,ua,va,uv⟩:=ShiftOddSlide.first_two (xs:=low) (List.filter_sublist.nodup en) (by omega)
  have left:u∈early xs ∧ u<96:=by simpa [low] using ua
  have right:v∈early xs ∧ v<96:=by simpa [low] using va
  exact build 9 (by decide) (by omega) u v left.1 right.1 uv (by omega)
end TargetSums.FreeGrid.Grid.CloserThirds
namespace TargetSums.FreeGrid.Grid.ShiftSmallThird
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
theorem cover (u v:Nat) (hu:u%3≠0) (hv:v%3≠0):Harvest.Covers 3 (u+v) [u,v]:=by
  by_cases same:u%3=v%3
  · have f:u%3=1 ∨ u%3=2:=by omega
    rcases f with h|h
    · have unit:UnitResidue 3 1:=Nine.unit_kind 2 (by decide)
      simpa using Harvest.covers_same (res:=[u,v]) unit rfl (by simp [h,←same])
    · have unit:UnitResidue 3 2:=Nine.unit_kind 3 (by decide)
      simpa using Harvest.covers_same (res:=[u,v]) unit rfl (by simp [h,←same])
  · exact Harvest.covers_mixed (by omega) (by omega) hu hv same
end TargetSums.FreeGrid.Grid.ShiftSmallThird
namespace TargetSums.FreeGrid.Grid.SpacedThird
open PackedPairs ShiftSmallThird
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def route:List (Nat×Nat):=[(1,107),(1,86),(2,272),(2,134),(3,212),(4,236),(5,242),(6,230),(7,200),(9,242),(14,338),(12,200),(18,260),(26,338),(28,359),(27,358)]
theorem broad {n:Nat} (lo:3808≤n) (hi:n≤6442) (all:List Nat) (nd:all.Nodup)
    (many:120≤all.length) (geo:∀v∈all,12≤v ∧ v<372) (no:¬ShortEdges.Edges 1 all) (no2:¬ShortEdges.Edges 2 all)
    (u v x y:Nat) (hu:u%3≠0) (hv:v%3≠0)
    (un:[u,v,x,x+3,y,y+3].Nodup) (inside:[u,v,x,x+3,y,y+3]⊆all)
    (budget:x+y+u+v≤314):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let rs:=route
  have rules:SpacedRoute.valid SpacedRoute.thirdOutside 3 rs 2 114=true:=by decide +kernel
  have lenR:rs.length=16:=rfl
  have wide:endWidth rs 2=167:=by decide +kernel
  have bounds (v) (hv:v∈all):12≤v ∧ v<372 ∧ permitted W v:=⟨(geo v hv).1,(geo v hv).2,Or.inl rfl⟩
  let ok:=fun i=>i∈all
  let res:List Nat:=[u,v]
  let free:=fun i=>ok i ∧ i∉res
  let seed:List Nat:=[x,x+3,y,y+3]
  obtain ⟨pool,perm⟩:=extract un inside
  have full:=perm.nodup_iff.mp nd
  have origin:all.Perm ((res++seed)++pool):=perm
  have dfull:((res++seed)++pool).Nodup:=full
  have clean:=List.nodup_append.mp dfull
  have left:=List.nodup_append.mp clean.1
  have psub:pool⊆all:=fun _ hp=>perm.symm.subset (List.mem_append_right _ hp)
  have fr:Frame free 1 pool:=by
    refine ⟨clean.2.1,?_,?_⟩
    · intro w hp
      exact ⟨psub hp,fun hr=>clean.2.2 _ (List.mem_append_left _ hr) _ hp rfl⟩
    · intro w hp;change 12≤w ∧ w<372
      exact ⟨(bounds w (psub hp)).1,(bounds w (psub hp)).2.1⟩
  have first:[x,y].Sublist seed:=.cons_cons x (.cons (x+3) (.cons_cons y (List.nil_sublist _)))
  have second:[x+3,y].Sublist seed:=.cons x (.cons_cons (x+3) (.cons_cons y (List.nil_sublist _)))
  have third:[x+3,y+3].Sublist seed:=.cons x (.cons_cons (x+3) (.cons y (List.Sublist.refl _)))
  have produce (xs:List Nat) (h:xs.Sublist seed):Made free pool xs.sum:=by
    refine ⟨xs,h.nodup left.2.1,?_,rfl⟩
    intro w hw
    have m:=h.subset hw
    have both:w∈res++seed:=List.mem_append_right _ m
    exact ⟨⟨inside both,fun hr=>left.2.2 _ hr _ m rfl⟩,fun hp=>clean.2.2 _ both _ hp rfl⟩
  have gg:Prog free pool (x+y) 3 2:=by
    intro i hi
    rcases (show i=0∨i=1∨i=2 by omega) with rfl|rfl|rfl
    · simpa using produce _ first
    · have e:[x+3,y].sum=x+y+3*1:=by simp;omega
      rw [←e];exact produce _ second
    · have e:[x+3,y+3].sum=x+y+3*2:=by simp;omega
      rw [←e];exact produce _ third
  have count:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  have occ:=SpacedRoute.third psub (fun v hv=>(geo v hv).2) no no2
  obtain ⟨ys,top,fy,len,bot,upper,pg,trace⟩:=
    SpacedRoute.run (by decide:0<3) _ rs 2 114 rules fr occ (by omega) gg
  have price:tripCost 3 rs=3495:=by decide +kernel
  rw [price] at upper
  rw [lenR] at len trace bot
  rw [wide] at pg
  have ready:ModTerminal.ready 372 3 167 ys.length:=
    ModTerminal.more (by omega : 82≤ys.length) (by decide)
  have fees:top+(u+v)≤n+1:=by omega
  obtain ⟨saved,slen,ssum,sdup,sub⟩:=trace
  have bounded (w) (hw:w∈ys):free w ∧ 3*3≤w ∧ w<372:=by
    have z:=bounds w (fy.good w hw).1;exact ⟨fy.good w hw,by omega,z.2.1⟩
  obtain ⟨rr,width,part,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=372) (by decide:0<3) fy.nodup bounded ready pg
  have together:(res++rr).Nodup:=List.nodup_append.mpr ⟨left.1,rnd,fun a ha b hb e=>(fy.good b (part hb)).2 (e ▸ ha)⟩
  have protect:Prog ok (res++rr) top 3 width:=by
    intro i hi
    obtain ⟨xs,un,g,total⟩:=saturated i hi
    exact ⟨xs,un,fun w hw=>⟨(g w hw).1.1,fun hz=>(List.mem_append.mp hz).elim (g w hw).1.2 (g w hw).2⟩,total⟩
  have inter:=Harvest.continuous_one_less (by decide:1<3) together (cover u v hu hv)
    (fun w hw=>inside (List.mem_append_left seed hw)) protect
  have uc:=(bounds u (inside (by simp))).2.1
  have vc:=(bounds v (inside (by simp))).2.1
  have whole:=absorb (show top+(u+v)-1+372≤top+3*width by omega) rnd
    (fun w hw=>⟨(fy.good w (part hw)).1,by have z:=bounded w (part hw);omega⟩) inter
  have joint:([x,y]++(saved++ys)).Nodup:=List.nodup_append.mpr ⟨first.nodup left.2.1,sdup,by
    intro i hi j hj;exact clean.2.2 _ (List.mem_append_right res (first.subset hi)) _ (sub hj)⟩
  have low (i) (hi:i∈[x,y]++(saved++ys)):12≤i:=by
    rcases List.mem_append.mp hi with h|h
    · exact (bounds _ (inside (List.mem_append_right res (first.subset h)))).1
    · exact (bounds _ (psub (sub h))).1
  have size:100≤([x,y]++(saved++ys)).length:=by
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  have mass:=distinct_weight (w:=12) joint low
  have tri:=triangle_mono size
  change 4950≤triangle ([x,y]++(saved++ys)).length at tri
  have wgt:=Nat.mul_le_mul_right 12 size
  simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at mass
  obtain ⟨xs,un,valid,sm⟩:=whole n (by omega) (by omega)
  exact ⟨xs,un,fun _ hw=>(valid _ hw).1,sm⟩
end TargetSums.FreeGrid.Grid.SpacedThird
namespace TargetSums.SparseColours
open TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.Grid.ShortEdges
theorem take_core : CoreStatement := by
  intro xs distinct noOne noTwo
  obtain ⟨a, aSub, firstLoss, gapOne⟩ := erase 1 (by decide) xs distinct noOne
  have noTwoA : ¬ Edges 2 a := by
    rintro ⟨x, y, disjoint, members⟩
    exact noTwo ⟨x, y, disjoint, fun _ h => aSub.subset (members h)⟩
  obtain ⟨b, bSub, secondLoss, gapTwo⟩ := erase 2 (by decide) a (aSub.nodup distinct) noTwoA
  exact ⟨b, bSub.trans aSub, by omega, fun v hv next => gapOne v (bSub.subset hv) (bSub.subset next), gapTwo⟩
theorem covers_early : EarlyStatement := by
  intro n lower upper c k xs ys distinct enough sites noOne noTwo sub many gap early
  have geo (v) (hv : v ∈ xs) : 12 ≤ v ∧ v < 372 := ⟨(sites v hv).1, (sites v hv).2.1⟩
  have blocks := blocks_of_short gap.1 (Or.inl gap.2)
  obtain ⟨u,v,x,y,um,vm,clean,members,price⟩ :=
    CloserThirds.better (sub.nodup distinct) many (fun v h => geo v (sub.subset h))
      blocks gap.1 (fun v h _ => gap.2 v h) early
  exact ShiftColor.lift (by omega) sites
    (SpacedThird.broad lower upper xs distinct enough geo noOne noTwo u v x y um vm clean
      (fun _ h => sub.subset (members h)) price)
theorem covers_late : LateStatement := by
  intro n lower upper c k xs ys distinct sites sub many gap few rich
  exact ShiftColor.allBank lower upper distinct sites sub.subset (sub.nodup distinct) many
    (blocks_of_short gap.1 (Or.inl gap.2)) few rich
theorem join_cases (core : CoreStatement) (early : EarlyStatement) (late : LateStatement) :
    FullStatement := by
  intro n lower upper c k xs distinct enough sites noOne noTwo rich
  obtain ⟨ys, sub, loss, gap⟩ := core xs distinct noOne noTwo
  by_cases choice : 2 ≤ (Early ys).length
  · exact early n (by omega) (by omega) c k xs ys distinct enough sites noOne noTwo sub
      (by omega) gap choice
  · exact late n lower upper c k xs ys distinct sites sub (by omega) gap (by omega) rich
theorem covers_sparse : FullStatement := join_cases take_core covers_early covers_late
end TargetSums.SparseColours
theorem TargetSums.sparse_colour_covers_sparse : TargetSums.SparseColours.FullStatement := TargetSums.SparseColours.covers_sparse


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

end TargetSums.LowerGeometry

namespace TargetSums.LowerGeometry
open TargetSums.SparseColours
theorem large_or_sparse_4402 (adjacent : Adjacent 4402 4738) (two : StepTwo 4402 4738)
    (sparse : FullStatement) : Large 4402 4738 := by
  intro n lo hi c k xs distinct many sites
  by_cases a : TwoPairs 1 xs
  · exact Or.inl (adjacent n lo hi c k xs distinct many sites a)
  by_cases b : TwoPairs 2 xs
  · exact Or.inl (two n lo hi c k xs distinct many sites a b)
  by_cases few : (Units xs).length ≤ 2
  · exact Or.inr few
  · exact Or.inl (sparse n (by omega) (by omega) c k xs distinct many sites a b (by omega))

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

theorem TargetSums.prime_range_4402_4738_by_colour_geometry
    (adjacent : TargetSums.prime_range_4402_4738_adjacent.Statement)
    (two : TargetSums.prime_range_4402_4738_step_two.Statement)
    (units : TargetSums.prime_range_4402_4738_nonmultiples.Statement)
    : TargetSums.prime_range_4402_4738.Statement := by
  intro n lo hi _ missing
  obtain ⟨c, avoids⟩ := missing
  exact avoids (colour_pigeonhole 4402 4738
    (TargetSums.LowerGeometry.large_or_sparse_4402 adjacent two TargetSums.sparse_colour_covers_sparse) units n lo hi c)
