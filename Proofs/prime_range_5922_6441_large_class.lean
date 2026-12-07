import TargetSums.Statements.prime_range_4739_6732_by_colour_geometry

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
abbrev Seeds [c:Setting] := c.seed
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
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.PackedPairs
set_option maxRecDepth 12000
namespace TargetSums.FreeGrid.LocalOdds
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
end TargetSums.FreeGrid.LocalOdds
namespace TargetSums.FreeGrid.LocalOdds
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
end TargetSums.FreeGrid.LocalOdds
theorem TargetSums.FreeGrid.localized_odd_sums :
  (∀ p : Nat, 365≤p → p%2=1 → ∀ f : Nat→Bool, ∃ (k:Bool) (xs:List Nat),
    xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
    (∀ i∈xs, p≤5*(2*i+1)+28 ∧ 2*(2*i+1)<p ∧ f i=k) ∧
    (xs.map (fun i=>2*i+1)).sum=p) ∧
  (∀ p : Nat, 365≤p → p%2=1 → ∀ c : Nat→Fin 3, ¬TargetSums.Represented p c →
    ∀ k:Fin 3, ∃ xs : List Nat, xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
    (∀ x∈xs, x%2=1 ∧ p≤5*x+28 ∧ 2*x<p ∧ c x≠k) ∧ xs.sum=p ∧
    (∀ j:Fin 3, j≠k → ∃ x∈xs, c x=j)) := by
  refine ⟨?_,TargetSums.FreeGrid.LocalOdds.mixed⟩
  intro p lo odd f
  have eq:2*(p/2)+1=p:=by omega
  exact eq ▸ TargetSums.FreeGrid.LocalOdds.large_odd (p/2) (by omega) f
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
end TargetSums.FreeGrid.Nine
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
class Policy where
  height:Nat
  full:Bool
abbrev H [p:Policy] := p.height
abbrev broad [p:Policy] := p.full
def permitted [Policy] (w x:Nat) : Prop := broad=true ∨ Nine.valid w x
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs Nine
variable [cfg:Setting]
variable [Policy]
def Stocked (n:Nat) (c:Nat→Fin 3) (k:Fin 3) (all:List Nat) : Prop :=
  H≤all.length ∧ all.Nodup ∧ ∀x∈all,(0<x ∧ x<n ∧ c x=k) ∧ W≤x ∧ x<M ∧ permitted W x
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
end TargetSums.FreeGrid.Grid
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
def guaranteed [Setting] [Policy] (l:Nat) := if broad then l*W+triangle l else Nine.packed W 0 l
def fiveRemaining [Setting] [Policy] (d t : Nat) := H-2*Seeds-(d-1)-2*t
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.GridEven
open TargetSums.FreeGrid.PackedPairs Grid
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
end TargetSums.FreeGrid.GridEven
set_option maxHeartbeats 4000000
namespace TargetSums.FreeGrid.GridEven
open TargetSums.FreeGrid.PackedPairs Grid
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
end TargetSums.FreeGrid.GridEven
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace TargetSums.FreeGrid.Sliding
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
end TargetSums.FreeGrid.Sliding
set_option maxHeartbeats 2000000
namespace TargetSums.FreeGrid.Sliding
def ramp (s k:Nat) : Nat := (block id s k).sum
theorem apart {f:Nat→Nat} {m:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (s t:Nat) (lt:s+t<m): f s+t≤f (s+t) := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have h:=ih (by omega)
    have g:=inc (s+t) (s+(t+1)) (by omega) lt
    omega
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
def stepTrip (d : Nat) : List (Nat×Nat)→Nat→Nat→Bool
  | [],a,used=>true
  | (b,u)::tail,a,used=>decide (0<b ∧ b≤a+1 ∧ u≤V ∧ min (capacity u (d*b) (reachWidth a b d)) (CyclicCapacity.bound u d a b)+(countBelow V-countBelow u)+used<H-2*Seeds) &&
    stepTrip d tail (a+b) (used+2)
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs
def topCost [Setting] (t cost:Nat):Nat:=min ((Seeds+t)*M-((Seeds+t)+triangle (Seeds+t)))
    (Seeds*M-(Seeds+triangle Seeds)+cost)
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
set_option maxHeartbeats 8000000
namespace TargetSums.FreeGrid.Grid.Cover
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
end TargetSums.FreeGrid.Grid.Cover
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.Cover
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
end TargetSums.FreeGrid.Grid.Cover
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.Cover
open PackedPairs
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid.Cover
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
end TargetSums.FreeGrid.Grid
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.OmittedCover
open PackedPairs
private def bins0 : List (List Nat) := [[312],[314],[316],[318],[320],[322],[326],[328],[330],[332],[334],[336],[338],[340],[344],[346],[348],[350],[352],[354],[356],[358],[304,308,310],[296,298,300,302],[290,292,294],[280,282,284,286],[272,274,276,278],[262,264,266,268],[254,256,258,260],[244,246,248,250],[236,238,240,242],[226,228,230,232],[218,220,222,224],[208,210,212,214],[200,202,204,206],[190,192,194,196],[182,184,186,188],[172,174,176,178],[164,166,168,170],[154,156,158,160],[146,148,150,152],[136,138,140,142],[128,130,132,134],[118,120,122,124],[110,112,114,116],[100,102,104,106],[92,94,96,98],[82,84,86,88],[74,76,78,80],[64,66,68,70],[56,58,60,62],[46,48,50,52],[38,40,42,44],[28,30,32,34],[20,22,24,26],[10,12,14,16],[2,4,6,8],[313],[317],[319],[321],[323],[325],[327],[329],[331],[335],[337],[339],[341],[343],[345],[347],[349],[353],[355],[357],[359],[305,307,309,311],[299,301,303],[289,291,293,295],[281,283,285,287],[271,273,275,277],[263,265,267,269],[253,255,257,259],[245,247,249,251],[235,237,239,241],[227,229,231,233],[217,219,221,223],[209,211,213,215],[199,201,203,205],[191,193,195,197],[181,183,185,187],[173,175,177,179],[163,165,167,169],[155,157,159,161],[145,147,149,151],[137,139,141,143],[127,129,131,133],[119,121,123,125],[109,111,113,115],[101,103,105,107],[91,93,95,97],[83,85,87,89],[73,75,77,79],[65,67,69,71],[55,57,59,61],[47,49,51,53],[37,39,41,43],[29,31,33,35],[19,21,23,25],[11,13,15,17],[1,3,5,7]]
private theorem valid0 : Cover.good 360 2 2 1 312 114 false bins0:=by decide +kernel
private def bins1 : List (List Nat) := [[304],[308],[310],[312],[314],[316],[318],[320],[322],[326],[328],[330],[332],[334],[336],[338],[340],[344],[346],[348],[350],[352],[354],[356],[358],[294,296,298,300,302],[284,286,290,292],[274,276,278,280,282],[264,266,268,272],[254,256,258,260,262],[242,244,246,248,250],[232,236,238,240],[222,224,226,228,230],[212,214,218,220],[202,204,206,208,210],[192,194,196,200],[182,184,186,188,190],[170,172,174,176,178],[160,164,166,168],[150,152,154,156,158],[140,142,146,148],[130,132,134,136,138],[120,122,124,128],[110,112,114,116,118],[98,100,102,104,106],[88,92,94,96],[78,80,82,84,86],[68,70,74,76],[58,60,62,64,66],[48,50,52,56],[38,40,42,44,46],[26,28,30,32,34],[16,20,22,24],[6,8,10,12,14],[2,4],[303],[305],[307],[309],[311],[313],[317],[319],[321],[323],[325],[327],[329],[331],[335],[337],[339],[341],[343],[345],[347],[349],[353],[355],[357],[359],[293,295,299,301],[283,285,287,289,291],[273,275,277,281],[263,265,267,269,271],[251,253,255,257,259],[241,245,247,249],[231,233,235,237,239],[221,223,227,229],[211,213,215,217,219],[201,203,205,209],[191,193,195,197,199],[179,181,183,185,187],[169,173,175,177],[159,161,163,165,167],[149,151,155,157],[139,141,143,145,147],[129,131,133,137],[119,121,123,125,127],[107,109,111,113,115],[97,101,103,105],[87,89,91,93,95],[77,79,83,85],[67,69,71,73,75],[57,59,61,65],[47,49,51,53,55],[35,37,39,41,43],[25,29,31,33],[15,17,19,21,23],[5,7,11,13],[1,3]]
private theorem valid1 : Cover.good 360 2 3 1 303 112 false bins1:=by decide +kernel
private def bins2 : List (List Nat):=[[344],[346],[348],[350],[352],[354],[356],[358],[254,276,298,320],[256,278,300,322],[258,280,302,326],[260,282,304,328],[262,284,308,330],[264,286,310,332],[266,290,312,334],[268,292,314,336],[272,294,316,338],[274,296,318,340],[164,186,208,230],[166,188,210,232],[168,190,212,236],[170,192,214,238],[172,194,218,240],[174,196,220,242],[176,200,222,244],[178,202,224,246],[182,204,226,248],[184,206,228,250],[74,96,118,140],[76,98,120,142],[78,100,122,146],[80,102,124,148],[82,104,128,150],[84,106,130,152],[86,110,132,154],[88,112,134,156],[92,114,136,158],[94,116,138,160],[2,24,46,68],[4,26,48,70],[6,28,50],[8,30,52],[10,32,56],[12,34,58],[14,38,60],[16,40,62],[20,42,64],[22,44,66],[345],[347],[349],[353],[355],[357],[359],[255,277,301,323],[257,281,303,325],[259,283,305,327],[263,285,307,329],[265,287,309,331],[267,289,311,335],[269,291,313,337],[271,293,317,339],[273,295,319,341],[275,299,321,343],[165,187,211,233],[167,191,213,235],[169,193,215,237],[173,195,217,239],[175,197,219,241],[177,199,221,245],[179,201,223,247],[181,203,227,249],[183,205,229,251],[185,209,231,253],[75,97,121,143],[77,101,123,145],[79,103,125,147],[83,105,127,149],[85,107,129,151],[87,109,131,155],[89,111,133,157],[91,113,137,159],[93,115,139,161],[95,119,141,163],[1,23,47,69],[3,25,49,71],[5,29,51,73],[7,31,53],[11,33,55],[13,35,57],[15,37,59],[17,39,61],[19,41,65],[21,43,67]]
private theorem valid2 : Cover.good 360 2 35 11 344 96 false bins2:=by decide +kernel
private def bins3 : List (List Nat):=[[354],[356],[358],[228,260,292,322],[230,262,294,326],[232,264,296,328],[236,266,298,330],[238,268,300,332],[240,272,302,334],[242,274,304,336],[244,276,308,338],[246,278,310,340],[248,280,312,344],[250,282,314,346],[254,284,316,348],[256,286,318,350],[258,290,320,352],[102,134,166,196],[104,136,168,200],[106,138,170,202],[110,140,172,204],[112,142,174,206],[114,146,176,208],[116,148,178,210],[118,150,182,212],[120,152,184,214],[122,154,186,218],[124,156,188,220],[128,158,190,222],[130,160,192,224],[132,164,194,226],[2,32,64,96],[4,34,66,98],[6,38,68,100],[8,40,70],[10,42,74],[12,44,76],[14,46,78],[16,48,80],[20,50,82],[22,52,84],[24,56,86],[26,58,88],[28,60,92],[30,62,94],[353],[355],[357],[359],[227,257,289,321],[229,259,291,323],[231,263,293,325],[233,265,295,327],[235,267,299,329],[237,269,301,331],[239,271,303,335],[241,273,305,337],[245,275,307,339],[247,277,309,341],[249,281,311,343],[251,283,313,345],[253,285,317,347],[255,287,319,349],[101,131,163,195],[103,133,165,197],[105,137,167,199],[107,139,169,201],[109,141,173,203],[111,143,175,205],[113,145,177,209],[115,147,179,211],[119,149,181,213],[121,151,183,215],[123,155,185,217],[125,157,187,219],[127,159,191,221],[129,161,193,223],[1,33,65,95],[3,35,67,97],[5,37,69],[7,39,71],[11,41,73],[13,43,75],[15,47,77],[17,49,79],[19,51,83],[21,53,85],[23,55,87],[25,57,89],[29,59,91],[31,61,93]]
private theorem valid3 : Cover.good 360 2 61 15 353 92 false bins3:=by decide +kernel
private def bins4 : List (List Nat):=[[350],[352],[354],[356],[358],[170,214,260,304],[172,218,262,308],[174,220,264,310],[176,222,266,312],[178,224,268,314],[182,226,272,316],[184,228,274,318],[186,230,276,320],[188,232,278,322],[190,236,280,326],[192,238,282,328],[194,240,284,330],[196,242,286,332],[200,244,290,334],[202,246,292,336],[204,248,294,338],[206,250,296,340],[208,254,298,344],[210,256,300,346],[212,258,302,348],[2,46,92,136],[4,48,94,138],[6,50,96,140],[8,52,98,142],[10,56,100,146],[12,58,102,148],[14,60,104,150],[16,62,106,152],[20,64,110,154],[22,66,112,156],[24,68,114,158],[26,70,116,160],[28,74,118,164],[30,76,120,166],[32,78,122,168],[34,80,124],[38,82,128],[40,84,130],[42,86,132],[44,88,134],[353],[355],[357],[359],[173,217,263,307],[175,219,265,309],[177,221,267,311],[179,223,269,313],[181,227,271,317],[183,229,273,319],[185,231,275,321],[187,233,277,323],[191,235,281,325],[193,237,283,327],[195,239,285,329],[197,241,287,331],[199,245,289,335],[201,247,291,337],[203,249,293,339],[205,251,295,341],[209,253,299,343],[211,255,301,345],[213,257,303,347],[215,259,305,349],[1,47,91,137],[3,49,93,139],[5,51,95,141],[7,53,97,143],[11,55,101,145],[13,57,103,147],[15,59,105,149],[17,61,107,151],[19,65,109,155],[21,67,111,157],[23,69,113,159],[25,71,115,161],[29,73,119,163],[31,75,121,165],[33,77,123,167],[35,79,125,169],[37,83,127],[39,85,129],[41,87,131],[43,89,133]]
private theorem valid4 : Cover.good 360 2 76 22 350 90 false bins4:=by decide +kernel
private def bins5 : List (List Nat):=[[348],[350],[352],[354],[356],[358],[134,176,220,262,304],[136,178,222,264,308],[138,182,224,266,310],[140,184,226,268,312],[142,186,228,272,314],[146,188,230,274,316],[148,190,232,276,318],[150,192,236,278,320],[152,194,238,280,322],[154,196,240,282,326],[156,200,242,284,328],[158,202,244,286,330],[160,204,246,290,332],[164,206,248,292,334],[166,208,250,294,336],[168,210,254,296,338],[170,212,256,298,340],[172,214,258,300,344],[174,218,260,302,346],[2,44,86,130],[4,46,88,132],[6,48,92],[8,50,94],[10,52,96],[12,56,98],[14,58,100],[16,60,102],[20,62,104],[22,64,106],[24,66,110],[26,68,112],[28,70,114],[30,74,116],[32,76,118],[34,78,120],[38,80,122],[40,82,124],[42,84,128],[349],[353],[355],[357],[359],[137,179,221,265,307],[139,181,223,267,309],[141,183,227,269,311],[143,185,229,271,313],[145,187,231,273,317],[147,191,233,275,319],[149,193,235,277,321],[151,195,237,281,323],[155,197,239,283,325],[157,199,241,285,327],[159,201,245,287,329],[161,203,247,289,331],[163,205,249,291,335],[165,209,251,293,337],[167,211,253,295,339],[169,213,255,299,341],[173,215,257,301,343],[175,217,259,303,345],[177,219,263,305,347],[1,43,87,129],[3,47,89,131],[5,49,91,133],[7,51,93],[11,53,95],[13,55,97],[15,57,101],[17,59,103],[19,61,105],[21,65,107],[23,67,109],[25,69,111],[29,71,113],[31,73,115],[33,75,119],[35,77,121],[37,79,123],[39,83,125],[41,85,127]]
private theorem valid5 : Cover.good 360 2 98 21 348 88 false bins5:=by decide +kernel
private def bins6 : List (List Nat):=[[350],[352],[354],[356],[358],[94,136,178,222,264,308],[96,138,182,224,266,310],[98,140,184,226,268,312],[100,142,186,228,272,314],[102,146,188,230,274,316],[104,148,190,232,276,318],[106,150,192,236,278,320],[110,152,194,238,280,322],[112,154,196,240,282,326],[114,156,200,242,284,328],[116,158,202,244,286,330],[118,160,204,246,290,332],[120,164,206,248,292,334],[122,166,208,250,294,336],[124,168,210,254,296,338],[128,170,212,256,298,340],[130,172,214,258,300,344],[132,174,218,260,302,346],[134,176,220,262,304,348],[2,44,86],[4,46,88],[6,48,92],[8,50],[10,52],[12,56],[14,58],[16,60],[20,62],[22,64],[24,66],[26,68],[28,70],[30,74],[32,76],[34,78],[38,80],[40,82],[42,84],[353],[355],[357],[359],[95,139,181,223,267,309],[97,141,183,227,269,311],[101,143,185,229,271,313],[103,145,187,231,273,317],[105,147,191,233,275,319],[107,149,193,235,277,321],[109,151,195,237,281,323],[111,155,197,239,283,325],[113,157,199,241,285,327],[115,159,201,245,287,329],[119,161,203,247,289,331],[121,163,205,249,291,335],[123,165,209,251,293,337],[125,167,211,253,295,339],[127,169,213,255,299,341],[129,173,215,257,301,343],[131,175,217,259,303,345],[133,177,219,263,305,347],[137,179,221,265,307,349],[1,43,87],[3,47,89],[5,49,91],[7,51,93],[11,53],[13,55],[15,57],[17,59],[19,61],[21,65],[23,67],[25,69],[29,71],[31,73],[33,75],[35,77],[37,79],[39,83],[41,85]]
private theorem valid6 : Cover.good 360 2 119 21 350 86 false bins6:=by decide +kernel
private def bins7 : List (List Nat):=[[326],[328],[330],[332],[334],[336],[338],[340],[344],[346],[348],[350],[352],[354],[356],[358],[308,312,316,320],[310,314,318,322],[290,294,298,302],[292,296,300,304],[272,276,280,284],[274,278,282,286],[254,258,262,266],[256,260,264,268],[236,240,244,248],[238,242,246,250],[218,222,226,230],[220,224,228,232],[200,204,208,212],[202,206,210,214],[182,186,190,194],[184,188,192,196],[164,168,172,176],[166,170,174,178],[146,150,154,158],[148,152,156,160],[128,132,136,140],[130,134,138,142],[110,114,118,122],[112,116,120,124],[92,96,100,104],[94,98,102,106],[74,78,82,86],[76,80,84,88],[56,60,64,68],[58,62,66,70],[38,42,46,50],[40,44,48,52],[20,24,28,32],[22,26,30,34],[2,6,10,14],[4,8,12,16],[323],[325],[327],[329],[331],[335],[337],[339],[341],[343],[345],[347],[349],[353],[355],[357],[359],[309,313,319],[311,317,321],[295,301,305],[299,303,307],[281,285,289,293],[283,287,291],[263,267,271,275],[265,269,273,277],[245,249,253,257],[247,251,255,259],[227,231,235,239],[229,233,237,241],[209,213,217,221],[211,215,219,223],[191,195,199,203],[193,197,201,205],[173,177,181,185],[175,179,183,187],[155,159,163,167],[157,161,165,169],[137,141,145,149],[139,143,147,151],[119,123,127,131],[121,125,129,133],[101,105,109,113],[103,107,111,115],[83,87,91,95],[85,89,93,97],[65,69,73,77],[67,71,75,79],[47,51,55,59],[49,53,57,61],[29,33,37,41],[31,35,39,43],[11,15,19,23],[13,17,21,25],[1,5],[3,7]]
private theorem valid7 : Cover.good 360 2 5 2 323 108 false bins7:=by decide +kernel
variable [cfg:Setting] [pol:Policy]
def paid (d a used b u:Nat) :=
  if W=24 ∧ M=384 ∧ broad=false ∧ 119≤H ∧ Seeds=2 then
    if d=2 ∧ a=5 ∧ used=7 ∧ b=2 ∧ u=335 then 323
    else if d=2 ∧ a=2 ∧ used=1 ∧ b=1 ∧ u=326 then 312
    else if d=2 ∧ a=3 ∧ used=3 ∧ b=1 ∧ u=305 then 303
    else if d=2 ∧ a=35 ∧ used=19 ∧ b=11 ∧ u=353 then 344
    else if d=2 ∧ a=61 ∧ used=23 ∧ b=15 ∧ u=359 then 353
    else if d=2 ∧ a=76 ∧ used=25 ∧ b=22 ∧ u=359 then 350
    else if d=2 ∧ a=98 ∧ used=27 ∧ b=21 ∧ u=357 then 348
    else if d=2 ∧ a=119 ∧ used=29 ∧ b=21 ∧ u=359 then 350
    else Cover.paid d a used b u
  else Cover.paid d a used b u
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
    have available:119-4-used≤xs.length:=by omega
    by_cases special:d=2 ∧ a=5 ∧ used=7 ∧ b=2 ∧ u=335
    · rw [if_pos special]
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=special
      exact Cover.table_pair valid7 frame.nodup available inTable
    · rw [if_neg special]
      by_cases h:d=2 ∧ a=2 ∧ used=1 ∧ b=1 ∧ u=326
      · rw [if_pos h]
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
        exact Cover.table_pair valid0 frame.nodup available inTable
      · rw [if_neg h]
        by_cases h':d=2 ∧ a=3 ∧ used=3 ∧ b=1 ∧ u=305
        · rw [if_pos h']
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h'
          exact Cover.table_pair valid1 frame.nodup available inTable
        · rw [if_neg h']
          by_cases last:d=2 ∧ a=35 ∧ used=19 ∧ b=11 ∧ u=353
          · rw [if_pos last]
            obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=last
            exact Cover.table_pair valid2 frame.nodup available inTable
          · rw [if_neg last]
            by_cases next:d=2 ∧ a=61 ∧ used=23 ∧ b=15 ∧ u=359
            · rw [if_pos next]
              obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=next
              exact Cover.table_pair valid3 frame.nodup available inTable
            · rw [if_neg next]
              by_cases case4:d=2 ∧ a=76 ∧ used=25 ∧ b=22 ∧ u=359
              · rw [if_pos case4]
                obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=case4
                exact Cover.table_pair valid4 frame.nodup available inTable
              · rw [if_neg case4]
                by_cases case5:d=2 ∧ a=98 ∧ used=27 ∧ b=21 ∧ u=357
                · rw [if_pos case5]
                  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=case5
                  exact Cover.table_pair valid5 frame.nodup available inTable
                · rw [if_neg case5]
                  by_cases case6:d=2 ∧ a=119 ∧ used=29 ∧ b=21 ∧ u=359
                  · rw [if_pos case6]
                    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=case6
                    exact Cover.table_pair valid6 frame.nodup available inTable
                  · rw [if_neg case6];exact Cover.pick room frame elig hd hb fit hs many
  next _ => exact Cover.pick room frame elig hd hb fit hs many
def marked (q:Nat) : List (Nat×Nat)→Nat
  | []=>0
  | (_,u)::tail=>(if q≤u then 1 else 0)+marked q tail
def gapTotal (q d:Nat) : List (Nat×Nat)→Nat
  | []=>0
  | (b,u)::tail=>(if q≤u then d*b else 0)+gapTotal q d tail
def otherCost (q d:Nat) : List (Nat×Nat)→Nat→Nat→Nat
  | [],_,_=>0
  | (b,u)::tail,a,used=>(if q≤u then 0 else W+paid d a used b u-d*b-1)+otherCost q d tail (a+b) (used+2)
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
end TargetSums.FreeGrid.Grid.OmittedCover
set_option maxHeartbeats 5000000
namespace TargetSums.FreeGrid.Grid.SiteCharges
open PackedPairs
abbrev Profile:=List (Nat×Nat)
def value : Profile→Nat→Nat
  | [],_=>0
  | (t,w)::rest,x=>(if t≤x then w else 0)+value rest x
theorem mono (p:Profile) {a b:Nat} (h:a≤b):value p a≤value p b:=by
  induction p with
  | nil=>simp [value]
  | cons z p ih=>obtain ⟨t,w⟩:=z;by_cases l:t≤a <;> by_cases r:t≤b <;> simp [value,l,r] <;> omega
def mass (p:Profile) (xs:List Nat):Nat:=(xs.map (value p)).sum
theorem perm_mass (p:Profile) {xs ys:List Nat} (h:xs.Perm ys):mass p xs=mass p ys:=(h.map _).sum_nat
def window : Profile→Nat→Nat→Nat
  | [],_,_=>0
  | (t,w)::rest,v,n=>w*(min n (v+n-t))+window rest v n
theorem window_succ (p:Profile) (v n:Nat):window p v (n+1)=value p v+window p (v+1) n:=by
  induction p with
  | nil=>simp [window,value]
  | cons z p ih=>
    obtain ⟨t,w⟩:=z
    change w*min (n+1) (v+(n+1)-t)+window p v (n+1)=
      ((if t≤v then w else 0)+value p v)+(w*min n (v+1+n-t)+window p (v+1) n)
    rw [ih]
    by_cases pt:t≤v
    · have b:min (n+1) (v+(n+1)-t)=min n (v+1+n-t)+1:=by omega
      rw [b,Nat.mul_add,Nat.mul_one,if_pos pt];omega
    · have b:min (n+1) (v+(n+1)-t)=min n (v+1+n-t):=by omega
      rw [b,if_neg pt];omega
theorem window_zero (p:Profile) (v:Nat):window p v 0=0:=by induction p with
  | nil=>rfl
  | cons z xs ih=>cases z;simp [window,ih]
theorem bounded (p:Profile) (base:Nat) (ys:List Nat) (ord:ys.Pairwise (·<·)) (lo:∀x∈ys,base≤x):
    window p base ys.length≤mass p ys:=by
  induction ys generalizing base with
  | nil=>simp [mass,window_zero]
  | cons x xs ih=>
    have first:=lo x List.mem_cons_self
    have st:=List.pairwise_cons.mp ord
    have tail:=ih (base+1) st.2 (fun y hy=>by have h:=st.1 y hy;omega)
    have cost:=mono p first
    rw [List.length_cons,window_succ]
    change value p base+window p (base+1) xs.length≤value p x+mass p xs
    omega
theorem ranked (p:Profile) (ys:List Nat) (ord:ys.Pairwise (·<·)) (i:Nat) (room:i<ys.length):
    window p (ys[i]?.getD 0) (ys.length-i)≤mass p ys:=by
  induction ys generalizing i with
  | nil=>simp at room
  | cons x xs ih=>
    have st:=List.pairwise_cons.mp ord
    cases i with
    | zero=>
      have low (a) (ha:a∈x::xs):x≤a:=(List.mem_cons.mp ha).elim (fun e=>by omega) (fun ht=>Nat.le_of_lt (st.1 _ ht))
      simpa only [List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero] using bounded p x (x::xs) ord low
    | succ i=>
      have tl:=ih st.2 i (by simp only [List.length_cons] at room;omega)
      simp only [List.getElem?_cons_succ,List.length_cons,Nat.succ_sub_succ_eq_sub,mass,List.map_cons,List.sum_cons] at tl ⊢
      omega
def highest (p:Profile) (gap:Nat):List Nat→Nat
  | []=>0
  | x::xs=>max (4*x-(value p x+value p (x+gap))) (highest p gap xs)
def fee (p:Profile) (lo cap gap:Nat):Nat:=highest p gap (List.range' lo (cap+1-lo))
theorem bound_pair (p:Profile) {x y lo cap gap:Nat} (inside:lo≤x) (top:x≤cap) (far:x+gap≤y):
    4*x≤fee p lo cap gap+value p x+value p y:=by
  have member:x∈List.range' lo (cap+1-lo):=List.mem_range'.mpr ⟨x-lo,by omega,by simp;omega⟩
  have hl (xs:List Nat) (hx:x∈xs):4*x-(value p x+value p (x+gap))≤highest p gap xs:=by
    induction xs with
    | nil=>simp at hx
    | cons a xs ih=>
      change _≤max _ (highest p gap xs)
      rcases List.mem_cons.mp hx with h|h
      · subst a;omega
      · have r:=ih h;omega
  have k:=hl _ member
  have large:=mono p far
  unfold fee
  omega
def fees (p:Profile) [Setting] (d:Nat):List (Nat×Nat)→Nat
  | []=>0
  | (b,u)::xs=>fee p W (W+u-d*b-1) (d*b)+fees p d xs
end TargetSums.FreeGrid.Grid.SiteCharges
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.SiteCharges
open PackedPairs
variable [cfg:Setting] [pol:Policy]
theorem every_path {ok:Nat→Prop} {d:Nat} (hd:0<d) (schedule:List (Nat×Nat))
    (a spent:Nat) {base:Nat} {xs:List Nat} (checked:stepTrip d schedule a spent=true)
    (frame:Frame ok 1 xs) (eligible:∀ x∈xs,permitted W x)
    (room:H-2*Seeds≤xs.length+spent) (p:Prog ok xs base d a) :
    ∃ ys top, Frame ok 1 ys ∧ ys.length+2*schedule.length=xs.length ∧
      base+schedule.length*W≤top ∧ top≤base+tripCost d schedule ∧
      (∀q,4*top+mass q ys≤4*base+fees q d schedule+mass q xs) ∧
      Prog ok ys top d (endWidth schedule a) ∧ Trace xs ys schedule.length base top := by
  induction schedule generalizing a base xs spent with
  | nil =>
    exact ⟨xs,base,frame,by simp,by simp,by simp [tripCost],by intro q;simp [fees],p,trace_start frame.nodup base⟩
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
    obtain ⟨ys,top,ff,len,lo,hi,account,prog,trace⟩:=ih (a+b) (spent+2) more fr
      (fun z hz=>eligible z (sub hz)) (by omega) (base:=base+x) (fun i h=>pr i (by omega))
    have bound:=frame.bound x sx
    simp only [Nat.mul_one] at bound
    simp only [List.length_cons,tripCost,fees]
    refine ⟨ys,top,ff,by omega,?_,?_,?_,prog,trace_step pm frame.nodup trace⟩
    · rw [Nat.succ_mul];omega
    · omega
    · intro q
      have boundAccount:=account q
      have splitMass:=perm_mass q pm
      change mass q xs=value q x+(value q y+mass q rest) at splitMass
      have order:x+d*b≤y:=by have h:=Nat.mul_le_mul_left d floor;omega
      have edge:=bound_pair q (gap:=d*b) bound.1 (show x≤W+u-d*b-1 by omega) order
      omega
theorem mass_sub (q:Profile) {xs ys:List Nat} (h:xs.Sublist ys):mass q xs≤mass q ys:=by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons _ _ ih=>simp only [mass,List.map_cons,List.sum_cons] at ih ⊢;omega
  | cons_cons _ _ ih=>simp only [mass,List.map_cons,List.sum_cons] at ih ⊢;omega
end TargetSums.FreeGrid.Grid.SiteCharges
set_option maxHeartbeats 5000000
namespace TargetSums.FreeGrid.CardinalityJoin
open PackedPairs Sliding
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
theorem dense_rank_window {f:Nat→Nat} {m M a k:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (bounds:∀i,i<m→a+2≤f i ∧ f i<M)
    (gapBound:M≤2*a+m+2) (half:2*k≤m) (touch:M≤a+m+1+k*(m-1-k)):
    ∀ v,(block f 0 k).sum≤v→v≤a+(m-k)*(a+2)+ramp k (m-k)→Covered f m a v := by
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
      have covers:=parabola (k:=k) (j:=j) (m:=m-1) (by omega) (by omega)
      have count:m≤M:=by
        have r:=apart inc 0 (m-1) (by omega)
        have b:=(bounds (m-1) (by omega)).2
        simp only [Nat.zero_add] at r;omega
      have expand:j*(m-j)=j*(m-1-j)+j:=by
        rw [show m-j=(m-1-j)+1 by omega,Nat.mul_succ]
      have upper: f j≤a+j*(m-j)+1:=by
        have h:=(info j (by omega)).2
        omega
      have next:(block f 0 (j+1)).sum=(block f 0 j).sum+f j:=by simp [block_last f 0 j]
      intro v low high
      by_cases previous:v≤(block f (m-j) j).sum+a
      · exact ih (by omega) (by omega) v low previous
      · exact fixed_cardinality inc gaps (j+1) (by omega) v (by omega) high
  have high:=(sum_bounds info k (m-k) (by omega)).1
  have e:m-(m-k)=k:=by omega
  intro v lv uv
  apply intervals (m-k) (by omega) (by omega) v (by omega)
  rw [e];omega
def pick (M a m:Nat):Nat:=
  ((List.range (m+1)).find? fun k=>decide (0<k ∧ 2*k≤m ∧ M≤a+m+1+k*(m-1-k))).getD (m+1)
end TargetSums.FreeGrid.CardinalityJoin
set_option maxHeartbeats 8500000
namespace TargetSums.FreeGrid.RankedEndpoint
open PackedPairs Sliding Grid
def upperSum (v k:Nat):Nat:=(block (fun i=>v-(k-1-i)) 0 k).sum
private theorem block_le (f g:Nat→Nat) (s k:Nat) (pt:∀i,s≤i→i<s+k→f i≤g i):
    (block f s k).sum≤(block g s k).sum:=by
  induction k generalizing s with
  | zero=>simp [block]
  | succ k ih=>
    have z:=pt s (Nat.le_refl _) (by omega)
    have h:=ih (s+1) (fun i lo hi=>pt i (by omega) (by omega))
    simp only [block,List.sum_cons];omega
theorem ranked_sum {f:Nat→Nat} {m k:Nat} (inc:∀i j,i<j→j<m→f i<f j)
    (positive:0<k) (room:k≤m):(block f 0 k).sum≤upperSum (f (k-1)) k:=by
  apply block_le;intro i _ valid
  have z:i+(k-1-i)=k-1:=by omega
  have h:=apart inc i (k-1-i) (by omega)
  rw [z] at h;omega
end TargetSums.FreeGrid.RankedEndpoint
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.D1Numbers6529
open PackedPairs Nine
section
end
section
def r120:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1,327),(1,309),(2,349),(3,359),(4,357),(2,293),(6,359),(8,355),(11,360),(13,354),(13,330),(23,359),(30,359),(28,355)]
      | 2=>[(1, 328), (1, 310), (2, 350), (3, 360), (4, 358), (5, 356), (7, 356), (7, 330), (11, 350), (16, 360), (13, 344), (23, 360), (22, 358), (22, 360), (43, 360), (42, 360)]
      | _=>[(1, 331), (1, 312), (2, 353), (1, 292), (3, 354), (4, 353), (4, 331), (6, 351), (8, 359), (10, 355), (10, 357), (15, 359), (14, 355), (14, 357), (28, 359), (27, 358), (27, 360)]
end
section
end
section
end
end TargetSums.FreeGrid.Grid.D1Numbers6529
set_option maxHeartbeats 6000000
namespace TargetSums.FreeGrid.Grid.LookbackPath
open PackedPairs OmittedCover
variable [cfg:Setting] [pol:Policy]
def unitCost (d a spent b u:Nat):Nat:=W+OmittedCover.paid d a spent b u-d*b-1
def prefixWidth : List (Nat×Nat)→Nat→Nat
  | [],a=>a
  | [_],a=>a
  | h::j::tail,a=>prefixWidth (j::tail) (a+h.1)
def prefixPrice (d:Nat) : List (Nat×Nat)→Nat→Nat→Nat
  | [],_,_=>0
  | [_],_,_=>0
  | h::j::tail,a,spent=>unitCost d a spent h.1 h.2+prefixPrice d (j::tail) (a+h.1) (spent+2)
def lastPrice (d:Nat) : List (Nat×Nat)→Nat→Nat→Nat
  | [],_,_=>0
  | [h],a,spent=>unitCost d a spent h.1 h.2
  | h::j::tail,a,spent=>lastPrice d (j::tail) (a+h.1) (spent+2)
def Before (ok:Nat→Prop) (d a spent base:Nat) (route:List (Nat×Nat)) (ys:List Nat) (top:Nat):Prop:=
  route≠[]→∃ old x, top=old+x ∧ old≤base+prefixPrice d route a spent ∧ x≤lastPrice d route a spent ∧ Prog ok ys old d (prefixWidth route a)
theorem run {ok:Nat→Prop} {d:Nat} (hd:0<d) (q:Nat) (schedule:List (Nat×Nat))
    (a spent:Nat) {base:Nat} {xs:List Nat} (checked:cutTrip d schedule a spent=true)
    (frame:Frame ok 1 xs) (eligible:∀ x∈xs,permitted W x)
    (room:H-2*Seeds≤xs.length+spent) (prog:Prog ok xs base d a) :
    ∃ ys top, Frame ok 1 ys ∧ ys.length+2*schedule.length=xs.length ∧
      base+schedule.length*W≤top ∧ Prog ok ys top d (endWidth schedule a) ∧
      ModTerminal.ready M d (endWidth schedule a) ys.length ∧ Trace xs ys schedule.length base top ∧
      Before ok d a spent base schedule ys top ∧ ∃ highs:List Nat, highs.Nodup ∧ highs⊆xs ∧ highs.length=marked q schedule ∧
        top+gapTotal q d schedule≤base+otherCost q d schedule a spent+highs.sum := by
  induction schedule generalizing a base xs spent with
  | nil =>
    have h:ModTerminal.ready M d a (H-2*Seeds-spent):=of_decide_eq_true checked
    exact ⟨xs,base,frame,by simp,by simp,prog,
      ModTerminal.more (show H-2*Seeds-spent≤xs.length by omega) h,trace_start frame.nodup base,(fun no=>(no rfl).elim),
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
    obtain ⟨ys,top,ff,len,lo,made,finished,trace,prior,highs,hn,hs,hl,cost⟩:=ih (a+b) (spent+2) more fr
      (fun z hz=>eligible z (sub hz)) (by omega) (base:=base+x) (fun i h=>pr i (by omega))
    have bound:=frame.bound x sx
    simp only [Nat.mul_one] at bound
    refine ⟨ys,top,ff,by simp only [List.length_cons];omega,?_,made,finished,trace_step pm frame.nodup trace,?_,?_⟩
    · simp only [List.length_cons];rw [Nat.succ_mul];omega
    · intro _
      have cheap:x≤unitCost d a spent b u:=by unfold unitCost;omega
      cases tail with
      | nil=>
        obtain ⟨keep,sz,sm,_,inc⟩:=trace
        have empty:keep=[]:=List.length_eq_zero_iff.mp sz
        simp only [empty,List.sum_nil,Nat.add_zero] at sm
        refine ⟨base,x,sm.symm,by simp [prefixPrice],cheap,?_⟩
        change Prog ok ys base d a
        intro i hi;obtain ⟨l,un,loc,ss⟩:=prog i hi
        exact ⟨l,un,fun v hv=>⟨(loc v hv).1,fun hy=>(loc v hv).2 (sub (inc (List.mem_append_right keep hy)))⟩,ss⟩
      | cons j tail=>
        obtain ⟨old,xx,eq0,early,last,pg⟩:=prior (by simp)
        refine ⟨old,xx,eq0,?_,last,pg⟩
        change old≤base+(unitCost d a spent b u+prefixPrice d (j::tail) (a+b) (spent+2))
        omega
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
end TargetSums.FreeGrid.Grid.LookbackPath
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
namespace TargetSums.DenseRail.EqualPairs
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
end TargetSums.DenseRail.EqualPairs
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
namespace TargetSums.FreeGrid.Grid.OddStarter
open PackedPairs
theorem program {ok:Nat→Prop} (all:List Nat) (nd:all.Nodup) (good:∀v∈all,ok v)
    (z x y:Nat) (un:[z,x,x+2,y,y+2].Nodup) (inside:[z,x,x+2,y,y+2]⊆all):
    ∃pool:List Nat,all.Perm ([z,x,x+2,y,y+2]++pool) ∧
      Prog (fun v=>ok v ∧ v≠z) pool (x+y) 2 2 ∧
      ([x,y]++pool).Nodup ∧ ([x+2,y+2]++pool).Nodup:=by
  letI : Setting := ⟨20,2,2,0,by decide,by decide⟩
  obtain ⟨pool,perm⟩:=PackedPairs.extract un inside
  have total:=perm.nodup_iff.mp nd
  let seed:List Nat:=[x,x+2,y,y+2]
  have initial:[x,y].Sublist seed:=.cons_cons x (.cons (x+2) (.cons_cons y (List.nil_sublist _)))
  have middle:[x+2,y].Sublist seed:=.cons x (.cons_cons (x+2) (.cons_cons y (List.nil_sublist _)))
  have finalPair:[x+2,y+2].Sublist seed:=.cons x (.cons_cons (x+2) (.cons y (List.Sublist.refl _)))
  have seedND:seed.Nodup:=(List.nodup_cons.mp un).2
  have free:= (List.nodup_append.mp total).2.2
  have produce (xs:List Nat) (h:xs.Sublist seed):Made (fun v=>ok v ∧ v≠z) pool xs.sum:=by
    refine ⟨xs,h.nodup seedND,?_,rfl⟩
    intro v hv
    have sv:=h.subset hv
    have allSites:v∈[z,x,x+2,y,y+2]:=List.mem_cons_of_mem z sv
    refine ⟨⟨good _ (inside allSites),?_⟩,fun hp=>free _ allSites _ hp rfl⟩
    intro e
    exact (List.nodup_cons.mp un).1 (e ▸ sv)
  have subset:seed.Sublist [z,x,x+2,y,y+2]:=(List.Sublist.refl seed).cons z
  refine ⟨pool,perm,?_,((initial.trans subset).append_right pool).nodup total,((finalPair.trans subset).append_right pool).nodup total⟩
  intro i room
  have cases:i=0∨i=1∨i=2:=by omega
  rcases cases with rfl|rfl|rfl
  · simpa using produce _ initial
  · have e:[x+2,y].sum=x+y+2*1:=by simp;omega
    rw [←e];exact produce _ middle
  · have e:[x+2,y+2].sum=x+y+2*2:=by simp;omega
    rw [←e];exact produce _ finalPair
end TargetSums.FreeGrid.Grid.OddStarter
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
set_option maxHeartbeats 6000000
namespace TargetSums.FreeGrid.GridEven
open PackedPairs Grid
private theorem bank68_triple_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem third_bank68 {n:Nat} (nlo:3790≤n) (nhi:n≤6442) (c:Nat→Fin 3) (k:Fin 3)
    (all res:List Nat) (many:68≤all.length) (nd:all.Nodup)
    (good:∀x∈all,18≤x ∧ x<372 ∧ x%3=0 ∧ c x=k)
    (unit : UnitResidue 3 r) (rlen:res.length=2) (cleanR:res.Nodup) (budget:res.sum≤763)
    (reserve:∀x∈res,c x=k ∧ 0<x ∧ x<n ∧ x%3=r%3) : Represented n c := by
  letI buck : Setting := ⟨14,2,1,0,by decide,by decide⟩
  letI pol : Policy := ⟨68,true⟩
  let route:List (Nat×Nat):=[(1,120),(2,124),(3,112),(6,126),(9,122),(14,126),(21,114),(26,126),(50,126)]
  have check:cutTrip 1 route 0 0=true:=by decide +kernel
  have lower:3*tripCost 1 route+763≤3790:=by decide +kernel
  have upper:6442≤3*((H-route.length)*6+triangle (H-route.length)+EM):=by decide +kernel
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
  have count:H≤vals.length:=by change 68≤(all.map (·/3)).length; simpa using many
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
  have eight (v:Nat) (hv:v∈vals):6≤v:=by
    obtain ⟨x,hx,e⟩:=List.mem_map.mp hv
    have h:=good x hx
    omega
  have mass:=distinct_weight (w:=6) clean (fun x hx=>eight x (sub hx))
  have wgt:=Nat.mul_le_mul_right 6 size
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
  have lim:6442≤3*(L*6+triangle L+EM):=upper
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
  · rw [List.sum_append,bank68_triple_sum,sumxs];omega
end TargetSums.FreeGrid.GridEven
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
def Sites (all:List Nat) (c:Nat→Fin 3) (k:Fin 3):Prop:=∀v∈all,12≤v ∧ v<372 ∧ c v=k
theorem lift {all:List Nat} {c:Nat→Fin 3} {k:Fin 3} {n:Nat} (lo:372≤n)
    (sites:Sites all c k) (made:∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n):Represented n c:=by
  obtain ⟨xs,un,sub,sm⟩:=made
  apply made_represents (k:=k)
  refine ⟨xs,un,?_,sm⟩
  intro v hv
  have h:=sites v (sub hv)
  exact ⟨⟨by omega,by omega,h.2.2⟩,by simp⟩
theorem bank {n:Nat} (lo:3790≤n) (hi:n≤6442) {c:Nat→Fin 3} {k:Fin 3}
    {all xs:List Nat} (nd:all.Nodup) (sites:Sites all c k) (inc:xs⊆all) (du:xs.Nodup)
    (many:70≤(multiples xs).length) (rich:3≤(nonmultiples all).length):Represented n c:=by
  let ms:=multiples xs
  let big:=ms.filter (fun v=>decide (18≤v))
  let low:=ms.filter (fun v=>!decide (18≤v))
  have split:big.length+low.length=ms.length:=partition ..
  have mn:ms.Nodup:=List.filter_sublist.nodup du
  have atSite (v) (hv:v∈ms):v∈xs ∧ v%3=0:=by simpa [ms,multiples] using hv
  have only:low⊆[12,15]:=by
    intro v hv
    have m:v∈ms ∧ v<18:=by simpa [low] using hv
    have b:=atSite v m.1;have g:=sites v (inc b.1)
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have lim:low.length≤2:=(List.filter_sublist.nodup mn).length_le_of_subset only
  change 70≤ms.length at many
  have heavy:68≤big.length:=by omega
  have goods (v) (hv:v∈big):18≤v ∧ v<372 ∧ v%3=0 ∧ c v=k:=by
    have e:v∈ms ∧ 18≤v:=by simpa [big] using hv
    have a:=atSite v e.1;have b:=sites v (inc a.1);exact ⟨e.2,b.2.1,a.2,b.2.2⟩
  let us:=nonmultiples all
  have un:us.Nodup:=List.filter_sublist.nodup nd
  have good (w) (hw:w∈us):w∈all ∧ w%3≠0:=by simpa [us,nonmultiples] using hw
  have use (u v:Nat) (hu:u∈us) (hv:v∈us) (diff:u≠v) (same:u%3=v%3):Represented n c:=by
    have a:=good u hu;have b:=good v hv
    have su:=sites u a.1;have sv:=sites v b.1
    have selected:=fun (r:Nat) (ra:u%3=r%3) (unit:UnitResidue 3 r)=>GridEven.third_bank68 lo hi c k big [u,v] heavy
      (List.filter_sublist.nodup mn) goods unit rfl (by simp [diff])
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
namespace TargetSums.FreeGrid.Grid.SeparatedPrices
open ShortEdges SiteCharges
def limit (M:Nat) : Profile → Nat
  | [] => 0
  | (t,w)::p => w*((M-t+1)/2+1)+limit M p
theorem tail_count {xs:List Nat} (nd:xs.Nodup) (no:¬Edges 1 xs)
    (M t:Nat) (small:∀x∈xs,x<M):
    (xs.filter (fun x=>decide (t≤x))).length≤(M-t+1)/2+1:=by
  let ys:=xs.filter (fun x=>decide (t≤x))
  have inc:ys⊆xs:=List.filter_sublist.subset
  have none:¬Edges 1 ys:=by
    rintro ⟨a,b,h,p⟩
    exact no ⟨a,b,h,fun v hv=>inc (p hv)⟩
  obtain ⟨core,sub,room,apart⟩:=erase 1 (by decide) ys (List.filter_sublist.nodup nd) none
  have bounds (v) (hv:v∈core):t≤v ∧ v<M:=by
    have h:=sub.subset hv
    exact ⟨of_decide_eq_true (List.mem_filter.mp h).2,small v (inc h)⟩
  have cap:=count_blocks (sub.nodup (List.filter_sublist.nodup nd)) (fun v=>(v-t)/2) 0 ((M-t+1)/2)
    (fun v hv=>by have b:=bounds v hv;omega) (by
      intro x hx y hy same
      have sx:=bounds x hx;have sy:=bounds y hy
      by_cases eq:x=y
      · exact eq
      rcases (show x+1=y ∨ y+1=x by omega) with e|e
      · exact False.elim ((apart x hx) (e ▸ hy))
      · exact False.elim ((apart y hy) (e ▸ hx)))
  change ys.length≤_
  omega
private theorem charge_cons (t w:Nat) (p:Profile) (xs:List Nat):
    mass ((t,w)::p) xs = w*(xs.filter (fun x=>decide (t≤x))).length+mass p xs:=by
  induction xs with
  | nil=>simp [mass]
  | cons x xs ih=>
    change ((if t≤x then w else 0)+value p x)+mass ((t,w)::p) xs=_
    rw [ih]
    by_cases ht:t≤x <;> simp [ht,mass,Nat.mul_succ] <;> omega
theorem bound {xs:List Nat} (nd:xs.Nodup) (no:¬Edges 1 xs) (M:Nat) (small:∀x∈xs,x<M)
    (p:Profile):mass p xs≤limit M p:=by
  induction p with
  | nil=>
    have zero (ys:List Nat):mass [] ys=0:=by
      induction ys with
      | nil=>rfl
      | cons y ys ih=>change 0+mass [] ys=0;omega
    rw [zero];exact Nat.zero_le _
  | cons e p ih=>
    obtain ⟨t,w⟩:=e
    have amount:=Nat.mul_le_mul_left w (tail_count nd no M t small)
    rw [charge_cons];change _≤w*((M-t+1)/2+1)+limit M p
    omega
def ramp (start length:Nat):Profile:=(List.range' (start+1) length).map (fun x=>(x,1))
theorem clip {M:Nat} (T:Nat) (q:Profile) (h:∀i:Fin M,i.val≤T+value q i.val)
    (xs:List Nat) (small:∀x∈xs,x<M):xs.sum≤xs.length*T+mass q xs:=by
  induction xs with
  | nil=>simp [mass]
  | cons x xs ih=>
    have one:=h ⟨x,small x List.mem_cons_self⟩
    have rest:=ih (fun y hy=>small y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul,mass,List.map_cons] at *
    omega
end TargetSums.FreeGrid.Grid.SeparatedPrices
namespace TargetSums.FreeGrid.Grid.IntervalCharge
open ShortEdges SiteCharges
def total (cap:Nat→Nat):Profile→Nat
  | []=>0
  | (t,w)::p=>w*cap t+total cap p
theorem bound {xs:List Nat} (cap:Nat→Nat) (h:∀t,(xs.filter (fun x=>decide (t≤x))).length≤cap t)
    (p:Profile):mass p xs≤total cap p:=by
  have next (t w:Nat) (q:Profile) (ys:List Nat):
      mass ((t,w)::q) ys=w*(ys.filter (fun x=>decide (t≤x))).length+mass q ys:=by
    induction ys with
    | nil=>simp [mass]
    | cons x ys ih=>
      change ((if t≤x then w else 0)+value q x)+mass ((t,w)::q) ys=_
      rw [ih]
      by_cases ht:t≤x <;> simp [ht,mass,Nat.mul_succ] <;> omega
  induction p with
  | nil=>
    have z (ys:List Nat):mass [] ys=0:=by
      induction ys with
      | nil=>rfl
      | cons y ys ih=>change 0+mass [] ys=0;omega
    rw [z];exact Nat.zero_le _
  | cons e p ih=>
    obtain ⟨t,w⟩:=e
    have c:=Nat.mul_le_mul_left w (h t)
    rw [next];change _≤w*cap t+total cap p;omega
def below (T:Nat) (xs:List Nat):=xs.filter (fun v=>decide (v<T))
private theorem segment {xs:List Nat} (nd:xs.Nodup) (t M:Nat) (h:∀x∈xs,t≤x ∧ x<M):xs.length≤M-t:=
  count_blocks nd id t (M-t) (fun x hx=>by have e:=h x hx;change t≤x ∧ x<t+(M-t);omega)
    (fun _ _ _ _ eq=>eq)
def prefixCap (M T t:Nat):=min (M-t) ((T-t+1)/2+1+(M-T))
theorem prefix_count {xs:List Nat} (nd:xs.Nodup) {M T:Nat} (small:∀x∈xs,x<M) (none:¬Edges 1 (below T xs)) (t:Nat):
    (xs.filter (fun x=>decide (t≤x))).length≤prefixCap M T t:=by
  let tail:=xs.filter (fun x=>decide (t≤x))
  let a:=tail.filter (fun v=>decide (v<T))
  let b:=tail.filter (fun v=>!decide (v<T))
  have split:a.length+b.length=tail.length:=by
    simpa [a,b] using (List.filter_append_perm (fun v:Nat=>decide (v<T)) tail).length_eq
  have td:tail.Nodup:=List.filter_sublist.nodup nd
  have base (v) (hv:v∈tail):v∈xs ∧ t≤v:=by simpa [tail] using hv
  have box:=segment td t M (fun v hv=>⟨(base v hv).2,small v (base v hv).1⟩)
  have aa (v) (hv:v∈a):v∈tail ∧ v<T:=by simpa [a] using hv
  have bb (v) (hv:v∈b):v∈tail ∧ T≤v:=by simpa [b] using hv
  have inc:a⊆below T xs:=fun v hv=>List.mem_filter.mpr ⟨(base v (aa v hv).1).1,decide_eq_true (aa v hv).2⟩
  have na:¬Edges 1 a:=by rintro ⟨i,j,du,sub⟩; exact none ⟨i,j,du,fun _ h=>inc (sub h)⟩
  have lower:=SeparatedPrices.tail_count (xs:=a) (List.filter_sublist.nodup td) na T t (fun v hv=>(aa v hv).2)
  have eq:a.filter (fun x=>decide (t≤x))=a:=List.filter_eq_self.mpr (fun v hv=>decide_eq_true (base v (aa v hv).1).2)
  rw [eq] at lower
  have rhs:=segment (List.filter_sublist.nodup td:b.Nodup) T M (fun v hv=>⟨(bb v hv).2,small v (base v (bb v hv).1).1⟩)
  change b.length≤M-T at rhs
  change a.length≤(T-t+1)/2+1 at lower
  change tail.length≤prefixCap M T t
  exact Nat.le_min.mpr ⟨box,by omega⟩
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
namespace TargetSums.FreeGrid.Grid.ShiftOddSlide
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
private theorem forget {ok:Nat→Prop} {s:Nat} {xs ys:List Nat}
    (sub:ys⊆xs) (m:Made ok xs s):Made ok ys s:=by
  obtain ⟨l,nd,good,total⟩:=m
  exact ⟨l,nd,fun x hx=>⟨(good x hx).1,fun h=>(good x hx).2 (sub h)⟩,total⟩
theorem first_two {xs:List Nat} (nd:xs.Nodup) (size:2≤xs.length):∃u v:Nat,u∈xs ∧ v∈xs ∧ u≠v:=by
  match xs with
  | u::v::tl=>exact ⟨u,v,by simp,by simp,fun e=>(List.nodup_cons.mp nd).1 (by simp [e])⟩
  | []|[_]=>simp at size
theorem anchors (od:List Nat) (nd:od.Nodup) (many:71≤od.length) (loc:∀w∈od,12≤w ∧ w<372 ∧ w%2=1)
    (cut:Nat) (cap:((List.range 372).filter (fun w=>decide (w%2=1 ∧ cut<w))).length+2≤od.length):
    ∃u v p q:Nat,u∈od ∧ v∈od ∧ p∈od ∧ q∈od ∧ u≠v ∧ u≠q ∧ p≠q ∧ u+v≤2*cut-2 ∧ 294≤p+q:=by
  let low:=od.filter (fun w=>decide (w≤cut))
  let high:=od.filter (fun w=>!decide (w≤cut))
  have count:low.length+high.length=od.length:=by
    simpa [low,high] using (List.filter_append_perm (fun w:Nat=>decide (w≤cut)) od).length_eq
  have subset:high⊆(List.range 372).filter (fun w=>decide (w%2=1 ∧ cut<w)):=by
    intro w hw
    have m:w∈od ∧ cut<w:=by simpa [high] using hw
    have e:=loc w m.1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e.2.1,decide_eq_true ⟨e.2.2,m.2⟩⟩
  have bound:=(List.filter_sublist.nodup nd).length_le_of_subset subset
  change high.length≤_ at bound
  obtain ⟨u,v,um,vm,ne⟩:=first_two (xs:=low) (List.filter_sublist.nodup nd) (by omega)
  have a:u∈od ∧ u≤cut:=by simpa [low] using um
  have b:v∈od ∧ v≤cut:=by simpa [low] using vm
  obtain ⟨rest,perm⟩:=extract (by simp [ne]:[u,v].Nodup) (by simpa using And.intro a.1 b.1:[u,v]⊆od)
  have ns:=List.nodup_append.mp (perm.nodup_iff.mp nd)
  have sub:rest⊆od:=fun _ hw=>perm.symm.subset (List.mem_append_right _ hw)
  have cnt:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at cnt
  let up:=rest.filter (fun w=>decide (147≤w))
  let dn:=rest.filter (fun w=>!decide (147≤w))
  have split:up.length+dn.length=rest.length:=by
    simpa [up,dn] using (List.filter_append_perm (fun w:Nat=>decide (147≤w)) rest).length_eq
  let domain:=(List.range' 12 135).filter (fun w=>decide (w%2=1))
  have small:domain.length=67:=by decide +kernel
  have inc:dn⊆domain:=by
    intro w hw
    have e:w∈rest ∧ w<147:=by simpa [dn] using hw
    have g:=loc w (sub e.1)
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨w-12,by omega,by omega⟩,decide_eq_true g.2.2⟩
  have lim:=(List.filter_sublist.nodup ns.2.1).length_le_of_subset inc
  change dn.length≤domain.length at lim
  obtain ⟨p,q,pm,qm,pq⟩:=first_two (xs:=up) (List.filter_sublist.nodup ns.2.1) (by omega)
  have hp:p∈rest ∧ 147≤p:=by simpa [up] using pm
  have hq:q∈rest ∧ 147≤q:=by simpa [up] using qm
  have au:=loc u a.1;have bv:=loc v b.1
  exact ⟨u,v,p,q,a.1,b.1,sub hp.1,sub hq.1,ne,ns.2.2 _ (by simp) _ hq.1,pq,by omega,by omega⟩
theorem pairs {ok:Nat→Prop} {od pool:List Nat} {a base n cut:Nat}
    (nd:od.Nodup) (many:71≤od.length) (loc:∀w∈od,ok w ∧ 12≤w ∧ w<372 ∧ w%2=1)
    (part:od⊆pool) (cap:((List.range 372).filter (fun w=>decide (w%2=1 ∧ cut<w))).length+2≤od.length)
    (width:182≤a) (low:base+(2*cut-2)≤n) (even:(n-base)%2=0) (high:n≤base+2*a+294)
    (pg:Prog ok pool base 2 a):Made ok [] n:=by
  obtain ⟨u,v,p,q,um,vm,pm,qm,uv,uq,pq,small,big⟩:=anchors od nd many (fun w hw=>(loc w hw).2) cut cap
  have make (i j) (im:i∈od) (jm:j∈od) (ne:i≠j) (bottom:base+i+j≤n) (top:n≤base+i+j+2*a):Made ok [] n:=by
    have fi:=loc i im;have fj:=loc j jm
    let e:=(n-base-i-j)/2
    have before:=pg e (by dsimp [e];omega)
    have use:Made ok ([i,j]++[]) (base+2*e):=forget (by simpa using And.intro (part im) (part jm)) before
    have ready:=add_selected use (by simpa using ne) (List.Sublist.refl [i,j]) (by simpa using And.intro fi.1 fj.1)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at ready
    exact (show base+2*e+(i+j)=n by dsimp [e];omega) ▸ ready
  have au:=loc u um;have bv:=loc v vm;have ap:=loc p pm;have bq:=loc q qm
  by_cases first:n≤base+u+v+2*a
  · exact make u v um vm uv (by omega) first
  by_cases mix:n≤base+u+q+2*a
  · exact make u q um qm uq (by omega) mix
  exact make p q pm qm pq (by omega) (by omega)
end TargetSums.FreeGrid.Grid.ShiftOddSlide
namespace TargetSums.FreeGrid.SingletonJoin
open PackedPairs Sliding
def start (k v z m:Nat):Nat:=if k=2 ∧ v≤z+m then v else RankedEndpoint.upperSum v k
theorem window {f:Nat→Nat} {m M a k:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (bounds:∀i,i<m→a+2≤f i ∧ f i<M)
    (gapBound:M≤2*a+m+2) (pos:0<k) (half:2*k≤m) (touch:M≤a+m+1+k*(m-1-k))
    (n:Nat) (low:start k (f (k-1)) a m≤n) (high:n≤a+(m-k)*(a+2)+ramp k (m-k)):
    Covered f m a n:=by
  have original:=CardinalityJoin.dense_rank_window inc bounds gapBound half touch n
  by_cases easy:(block f 0 k).sum≤n
  · exact original easy high
  have estimate:=RankedEndpoint.ranked_sum inc pos (show k≤m by omega)
  have both:k=2 ∧ f (k-1)≤a+m:=by
    apply Classical.byContradiction;intro no
    simp only [start,if_neg no] at low
    omega
  obtain ⟨rfl,good⟩:=both
  change f 1≤a+m at good
  have paid:f 1≤n:=by simpa [start,good] using low
  have mn:2≤m:=by omega
  have empty:¬m=0:=by omega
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
  have first:=inc 0 1 (by decide) (by omega)
  have endB:=apart inc 1 (m-2) (by omega)
  have index:1+(m-2)=m-1:=by omega
  rw [index] at endB
  have price:(block f 0 2).sum=f 0+f 1:=by simp [block]
  have single:=fixed_cardinality inc gaps 1 (by omega) n
  apply single
  · simpa [block] using (show f 0≤n by omega)
  · simp only [block,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
end TargetSums.FreeGrid.SingletonJoin
set_option maxRecDepth 50000
set_option maxHeartbeats 90000000
namespace TargetSums.FreeGrid.Grid.ShiftConsecutive120
open PackedPairs SiteCharges
abbrev route:=D1Numbers6529.r120 1
def q1:Profile:=[(258, 4), (259, 122), (352, 2), (353, 2), (354, 2), (355, 2), (356, 2), (357, 2), (358, 2), (359, 2), (360, 2), (361, 2), (362, 2), (363, 2), (364, 2), (365, 2), (366, 4), (368, 2), (369, 2), (370, 4)]
def q2:Profile:=[(352, 2), (353, 2), (354, 2), (355, 2), (356, 2), (357, 2), (358, 2), (359, 2), (360, 2), (361, 2), (362, 2), (363, 2), (364, 2), (365, 2), (366, 2), (367, 2), (368, 2), (369, 2), (370, 4)]
end TargetSums.FreeGrid.Grid.ShiftConsecutive120
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.BudgetedStarts
open PackedPairs Nine
open SiteCharges (Profile)
def Starts [Setting] [Policy] (ok:Nat→Prop) (pay:Profile→Nat):Prop:=
  ∃(pool init:List Nat) (base:Nat),Frame ok 1 pool ∧ H-2*Seeds≤pool.length ∧
  Prog ok pool base 1 Seeds ∧ init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
  (∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x) ∧
  ∀q:Profile,4*base+SiteCharges.mass q pool≤pay q
end TargetSums.FreeGrid.Grid.BudgetedStarts
namespace TargetSums.FreeGrid.Grid.PrefixStart
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
def pay (cap:Nat) (credit:SiteCharges.Profile→Nat) (q:SiteCharges.Profile):=2*SiteCharges.fee q 12 cap 1+credit q
theorem starts [pol:Policy] (all:List Nat) (nd:all.Nodup) (many:H≤all.length)
    (bounds:∀v∈all,12≤v ∧ v<372 ∧ permitted W v) (x y:Nat)
    (un:[x,x+1,y,y+1].Nodup) (inside:[x,x+1,y,y+1]⊆all) (cap:Nat) (cx:x≤cap) (cy:y≤cap) (credit:SiteCharges.Profile→Nat) (stock:∀q,SiteCharges.mass q all≤credit q):
    BudgetedStarts.Starts (fun v=>v∈all) (pay cap credit):=by
  let seed:List Nat:=[x,x+1,y,y+1]
  have first:[x,y].Sublist seed:=.cons_cons x (.cons (x+1) (.cons_cons y (List.nil_sublist _)))
  have second:[x+1,y].Sublist seed:=.cons x (.cons_cons (x+1) (.cons_cons y (List.nil_sublist _)))
  have third:[x+1,y+1].Sublist seed:=.cons x (.cons_cons (x+1) (.cons y (List.Sublist.refl _)))
  obtain ⟨pool,perm⟩:=extract un inside
  have full:=perm.nodup_iff.mp nd
  have sub:pool⊆all:=fun _ h=>perm.symm.subset (List.mem_append_right _ h)
  have fg:Frame (fun v=>v∈all) 1 pool:=by
    refine ⟨(List.nodup_append.mp full).2.1,fun _ hv=>sub hv,?_⟩
    intro v hv
    change 12≤v ∧ v<372
    exact ⟨(bounds v (sub hv)).1,(bounds v (sub hv)).2.1⟩
  have count:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  have produce (xs:List Nat) (h:xs.Sublist seed):Made (fun v=>v∈all) pool xs.sum:=by
    refine ⟨xs,h.nodup un,?_,rfl⟩
    intro v hv
    exact ⟨inside (h.subset hv),fun hp=>(List.nodup_append.mp full).2.2 _ (h.subset hv) _ hp rfl⟩
  have small:∀v∈seed++pool,v<372:=fun v hv=>(bounds v (perm.symm.subset hv)).2.1
  have gg:Prog (fun v=>v∈all) pool (x+y) 1 2:=by
    intro i hi
    have cases:i=0∨i=1∨i=2:=by omega
    rcases cases with rfl|rfl|rfl
    · simpa using produce _ first
    · have e:[x+1,y].sum=x+y+1*1:=by simp;omega
      rw [←e];exact produce _ second
    · have e:[x+1,y+1].sum=x+y+1*2:=by simp;omega
      rw [←e];exact produce _ third
  refine ⟨pool,[x,y],x+y,fg,?_,gg,rfl,by simp,(first.append_right _).nodup full,?_,?_⟩
  · change H-2*2≤pool.length;omega
  · intro v hv
    exact bounds v (perm.symm.subset ((first.append_right _).subset hv))
  · intro q
    have xp:=bounds x (inside (by simp))
    have xq:=bounds (x+1) (inside (by simp))
    have yp:=bounds y (inside (by simp))
    have yq:=bounds (y+1) (inside (by simp))
    have xa:=SiteCharges.bound_pair q (lo:=12) (cap:=cap) (gap:=1) xp.1 cx (Nat.le_refl (x+1))
    have ya:=SiteCharges.bound_pair q (lo:=12) (cap:=cap) (gap:=1) yp.1 cy (Nat.le_refl (y+1))
    have seedPay:4*(x+y)≤2*SiteCharges.fee q 12 cap 1+SiteCharges.mass q seed:=by
      simp only [seed,SiteCharges.mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
    have total:=SiteCharges.perm_mass q perm
    change SiteCharges.mass q all=SiteCharges.mass q (seed++pool) at total
    have add:SiteCharges.mass q (seed++pool)=SiteCharges.mass q seed+SiteCharges.mass q pool:=by simp [SiteCharges.mass,List.sum_append]
    have available:=stock q
    unfold pay
    omega
end TargetSums.FreeGrid.Grid.PrefixStart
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
set_option maxHeartbeats 8500000
namespace TargetSums.FreeGrid.SingletonEndpoint
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile value mass window ranked)
def paid (limit b1 b2:Nat) (q1 q2:Profile) (v m k:Nat):Nat:=
  min limit (min ((b1-window q1 v (m-k+1))/4) ((b2-window q2 v (m-k+1))/4))
def Stop (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  let k:=CardinalityJoin.pick M z m
  M≤z+m+1 ∨ M≤2*z+m+2 ∧ 0<k ∧ 2*k≤m ∧ M≤z+m+1+k*(m-1-k) ∧
    hi≤z+(m-k)*(z+2)+ramp k (m-k) ∧ ∀v:Fin M,z+k+1≤v.val→v.val+(m-k)<M→
    paid limit b1 b2 q1 q2 v.val m k+SingletonJoin.start k v.val z m≤lo
instance (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Decidable (Stop M w a l limit b1 b2 q1 q2 lo hi):=by
  unfold Stop;infer_instance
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
theorem finish {ok:Nat→Prop} {M w a l limit b1 b2 lo hi top n:Nat} {q1 q2:Profile}
    (checks:Stop M w a l limit b1 b2 q1 q2 lo hi) (cheap:top≤limit) (loTop:top≤lo)
    (lower:lo≤n) (high:n≤hi) (ys:List Nat) (size:ys.length=l) (nd:ys.Nodup)
    (c1:4*top+mass q1 ys≤b1) (c2:4*top+mass q2 ys≤b2)
    (bounds:∀x∈ys,ok x ∧ w≤x ∧ x<M) (cap:n≤top+a+ys.sum) (p:Prog ok ys top 1 a):
    Made ok [] n:=by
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
      (charge1:4*top+mass q1 xs≤b1) (charge2:4*top+mass q2 xs≤b2) (enough:n≤top+width+xs.sum) (pr:Prog ok xs top 1 width) : Made ok [] n:=by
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
          (List.nodup_cons.mp un).2 (fun v hv=>good v (List.mem_cons_of_mem _ hv)) (by simp only [mass,List.map_cons,List.sum_cons] at charge1 ⊢;omega) (by simp only [mass,List.map_cons,List.sum_cons] at charge2 ⊢;omega) _ (add_one un here.1 small pr)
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
      let j:=CardinalityJoin.pick M z m
      have rem:l-used=m:=by dsimp [m];omega
      have stop:=checks ⟨used,by omega⟩
      change M≤z+(l-used)+1 ∨ _ at stop
      rw [rem] at stop
      rcases stop with direct|⟨geometry,pos,room,touch,capacity,prices⟩
      · have tailEnd:=apart inc 0 (m-1) (by dsimp [m];omega)
        simp only [Nat.zero_add,first] at tailEnd
        have smallEnd:=(bb (m-1) (by dsimp [m];omega)).2
        dsimp [m,z] at *;omega
      · change 0<j at pos
        change 2*j≤m at room
        change M≤z+m+1+j*(m-1-j) at touch
        change hi≤z+(m-j)*(z+2)+ramp j (m-j) at capacity
        let v:=f (j-1)
        have inside:j-1<m:=by omega
        have vM:v<M:=(bb (j-1) inside).2
        have lowV:=apart inc 0 (j-1) (by omega)
        have start:=(bb 0 (by omega)).1
        simp only [Nat.zero_add] at lowV
        have vLo:z+j+1≤v:=by dsimp [v];omega
        have above:=apart inc (j-1) (m-j) (by omega)
        have endM:=(bb (j-1+(m-j)) (by omega)).2
        have vTail:v+(m-j)<M:=by dsimp [v];omega
        have payment:=prices ⟨v,vM⟩ vLo vTail
        change paid limit b1 b2 q1 q2 v m j+SingletonJoin.start j v z m≤lo at payment
        have massBound (q:Profile):window q v (m-j+1)≤mass q (x::xs):=by
          have h:=ranked q (x::xs) ord (j-1) inside
          have same:(x::xs).length-(j-1)=m-j+1:=by change m-(j-1)=m-j+1;omega
          rw [same] at h
          exact h
        have held:top≤paid limit b1 b2 q1 q2 v m j:=by
          have h1:=massBound q1
          have h2:=massBound q2
          exact Nat.le_min.mpr ⟨cheap,Nat.le_min.mpr ⟨by omega,by omega⟩⟩
        obtain ⟨l',nul,sites,left,right'⟩:=SingletonJoin.window inc bb geometry pos room touch (n-top) (by change SingletonJoin.start j v z m≤n-top;omega) (by omega)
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
  · have eq:mass q1 sorted=mass q1 ys:=(perm.map (value q1)).sum_nat
    rw [eq];exact c1
  · have eq:mass q2 sorted=mass q2 ys:=(perm.map (value q2)).sum_nat
    rw [eq];exact c2
  · simpa only [perm.sum_nat] using cap
  · intro i hh;exact made_perm perm.symm (p i hh)
end TargetSums.FreeGrid.SingletonEndpoint
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.SingletonStarts
open PackedPairs Nine
open SiteCharges (Profile)
private theorem cover_mass [Setting] [Policy] {xs:List Nat} (nd:xs.Nodup)
    (bnd:∀x∈xs,W≤x ∧ permitted W x):guaranteed xs.length≤xs.sum:=by
  cases ww:broad
  · have weights:=Nine.allowed_mass nd (fun x hx=>⟨(bnd x hx).1,((bnd x hx).2).resolve_left (by rw [ww];decide)⟩)
    simpa [guaranteed,ww] using weights
  · simpa [guaranteed,ww] using distinct_weight (w:=W) nd (fun x hx=>(bnd x hx).1)
abbrev Starts [Setting] [Policy] := @BudgetedStarts.Starts _ _
def Route [Setting] [Policy] (pay:Profile→Nat) (r:List (Nat×Nat)) (q1 q2:Profile) (b1 b2 lo hi:Nat):Prop:=
  stepTrip 1 r Seeds 0=true ∧ hi≤guaranteed (Seeds+r.length+fiveRemaining 1 r.length)+endWidth r Seeds ∧
  topCost r.length (tripCost 1 r)≤lo ∧ pay q1+SiteCharges.fees q1 1 r≤b1 ∧ pay q2+SiteCharges.fees q2 1 r≤b2 ∧
  SingletonEndpoint.Stop M W (endWidth r Seeds) (fiveRemaining 1 r.length) (topCost r.length (tripCost 1 r)) b1 b2 q1 q2 lo hi
theorem from_route [cfg:Setting] [pol:Policy] {ok:Nat→Prop} {lo hi n:Nat} (lower:lo≤n) (upper:n≤hi)
    (sched:List (Nat×Nat)) {q1 q2:Profile} {b1 b2:Nat} {pay:Profile→Nat} (route:Route pay sched q1 q2 b1 b2 lo hi) (start:Starts ok pay):Made ok [] n:=by
  obtain ⟨pool,init,base,frame,slots,pg,ilen,isum,idup,ibounds,chargedSeed⟩:=start
  let t:=sched.length
  let l:=fiveRemaining 1 t
  let a:=endWidth sched Seeds
  obtain ⟨yes,high,cheap,cost1,cost2,stop⟩:=route
  change hi≤guaranteed (Seeds+t+l)+a at high
  obtain ⟨ys,top,fy,sz,minB,money,account,progress,saved,slen,ssum,sdup,sub⟩:=
    SiteCharges.every_path (by decide:0<1) sched Seeds 0 yes frame (fun x hx=>(ibounds x (List.mem_append_right init hx)).2.2) (by omega) pg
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
  have up:top≤topCost t (tripCost 1 sched):=by
    change top≤min _ _
    apply Nat.le_min.mpr;constructor <;> omega
  have sl:(pick++stock).Sublist (pick++ys):=take.append_left pick
  have gross:=cover_mass (sl.nodup joint) (fun x hx=>⟨(bounds x (sl.subset hx)).1,(bounds x (sl.subset hx)).2.2⟩)
  rw [List.length_append,List.sum_append,weights,size,length] at gross
  have prog:Prog ok stock top 1 a:=by
    intro i hi
    obtain ⟨xs,un,v,tot⟩:=progress i hi
    exact ⟨xs,un,fun x hx=>⟨(v x hx).1,fun h=>(v x hx).2 (take.subset h)⟩,tot⟩
  have valid (x:Nat) (hx:x∈stock):ok x ∧ W≤x ∧ x<M:=by
    have h:=fy.bound x (take.subset hx);exact ⟨fy.good x (take.subset hx),by simpa using h⟩
  have rate (q:Profile):4*top+SiteCharges.mass q stock≤pay q+SiteCharges.fees q 1 sched:=by
    have e:=account q
    have seed:=chargedSeed q
    have paid:=SiteCharges.mass_sub q take
    omega
  exact SingletonEndpoint.finish stop up (Nat.le_trans up cheap) lower upper stock length (take.nodup fy.nodup) (Nat.le_trans (rate q1) cost1) (Nat.le_trans (rate q2) cost2) valid (by omega) prog
end TargetSums.FreeGrid.Grid.SingletonStarts
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
private def wideEvenRoute:List (Nat×Nat):=[(1,168),(2,172),(4,176),(6,162),(10,162),(14,150),(28,180),(41,180),(80,180)]
theorem evenStockWide {n:Nat} (lo:5556≤n) (hi:n≤6442) {c:Nat→Fin 3} {k:Fin 3}
    {xs:List Nat} (nd:xs.Nodup) (many:97≤xs.length) (sites:Sites xs c k) (even:∀v∈xs,v%2=0):Represented n c:=by
  letI : Policy:=⟨97,true⟩
  have stock:Stocked n c k xs:=by
    refine ⟨many,nd,?_⟩
    intro v hv;have s:=sites v hv
    exact ⟨⟨by omega,by omega,s.2.2⟩,s.1,s.2.1,Or.inl rfl⟩
  have checked:GridEven.cutTrip 1 wideEvenRoute 0 0=true:=by decide +kernel
  have low:4*GridEven.tripCost 1 wideEvenRoute≤5556:=by decide +kernel
  have high:6442≤2*((H-wideEvenRoute.length)*GridEven.EW+triangle (H-wideEvenRoute.length)+GridEven.EM):=by decide +kernel
  by_cases parity:n%2=0
  · exact GridEven.even_band lo hi wideEvenRoute checked low high stock even (o:=0) (Or.inl ⟨rfl,parity⟩)
  · have p:n%2=1:=by omega
    apply Classical.byContradiction;intro no
    obtain ⟨m,ne⟩:=(show ∀k:Fin 3,∃m:Fin 3,m≠k by decide) k
    obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.FreeGrid.localized_odd_sums.2 n (by omega) p c no m
    obtain ⟨v,hv,col⟩:=both k ne.symm
    have h:=loc v hv
    exact no (GridEven.even_band lo hi wideEvenRoute checked low high stock even (Or.inr ⟨p,h.1,h.2.2.1,col⟩))
theorem spareEven97 {rest:List Nat} (nd:rest.Nodup) (many:116≤rest.length)
    (bound:∀v∈rest,v<372) (no:¬∃v∈rest,v%2=1 ∧ v≤333):
    ∃ev:List Nat,ev⊆rest ∧ ev.Nodup ∧ 97≤ev.length ∧ ∀v∈ev,v%2=0:=by
  let ev:=rest.filter (fun v=>decide (v%2=0))
  let od:=rest.filter (fun v=>!decide (v%2=0))
  have sizes:ev.length+od.length=rest.length:=by
    simpa [ev,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) rest).length_eq
  let domain:=(List.range 19).map (fun i=>335+2*i)
  have dom:od⊆domain:=by
    intro v hv
    have m:v∈rest ∧ v%2≠0:=by simpa [od] using hv
    have p:v%2=1:=by omega
    have top:=bound v m.1
    have high:¬v≤333:=fun e=>no ⟨v,m.1,p,e⟩
    exact List.mem_map.mpr ⟨(v-335)/2,List.mem_range.mpr (by omega),by omega⟩
  have limit:=(List.filter_sublist.nodup nd).length_le_of_subset dom
  change od.length≤domain.length at limit
  have sz:domain.length=19:=rfl
  exact ⟨ev,List.filter_sublist.subset,List.filter_sublist.nodup nd,by omega,fun v hv=>of_decide_eq_true (List.mem_filter.mp hv).2⟩
end TargetSums.FreeGrid.Grid.ShiftColor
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
namespace TargetSums.FreeGrid.Grid.CheapOddAnchors
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
private theorem forget {ok:Nat→Prop} {s:Nat} {xs ys:List Nat}
    (sub:ys⊆xs) (m:Made ok xs s):Made ok ys s:=by
  obtain ⟨l,nd,good,total⟩:=m
  exact ⟨l,nd,fun x hx=>⟨(good x hx).1,fun h=>(good x hx).2 (sub h)⟩,total⟩
theorem first_two {xs:List Nat} (nd:xs.Nodup) (size:2≤xs.length):∃u v:Nat,u∈xs ∧ v∈xs ∧ u≠v:=by
  match xs with
  | u::v::tl=>exact ⟨u,v,by simp,by simp,fun e=>(List.nodup_cons.mp nd).1 (by simp [e])⟩
  | []|[_]=>simp at size
theorem anchors (od:List Nat) (nd:od.Nodup) (many:71≤od.length) (loc:∀w∈od,12≤w ∧ w<372 ∧ w%2=1)
    (cut:Nat) (cap:2≤(od.filter (fun w=>decide (w≤cut))).length):
    ∃u v p q:Nat,u∈od ∧ v∈od ∧ p∈od ∧ q∈od ∧ u≠v ∧ u≠q ∧ p≠q ∧ u+v≤2*cut-2 ∧ 294≤p+q:=by
  let low:=od.filter (fun w=>decide (w≤cut))
  obtain ⟨u,v,um,vm,ne⟩:=first_two (xs:=low) (List.filter_sublist.nodup nd) cap
  have a:u∈od ∧ u≤cut:=by simpa [low] using um
  have b:v∈od ∧ v≤cut:=by simpa [low] using vm
  obtain ⟨rest,perm⟩:=extract (by simp [ne]:[u,v].Nodup) (by simpa using And.intro a.1 b.1:[u,v]⊆od)
  have ns:=List.nodup_append.mp (perm.nodup_iff.mp nd)
  have sub:rest⊆od:=fun _ hw=>perm.symm.subset (List.mem_append_right _ hw)
  have cnt:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at cnt
  let up:=rest.filter (fun w=>decide (147≤w))
  let dn:=rest.filter (fun w=>!decide (147≤w))
  have split:up.length+dn.length=rest.length:=by
    simpa [up,dn] using (List.filter_append_perm (fun w:Nat=>decide (147≤w)) rest).length_eq
  let domain:=(List.range' 12 135).filter (fun w=>decide (w%2=1))
  have small:domain.length=67:=by decide +kernel
  have inc:dn⊆domain:=by
    intro w hw
    have e:w∈rest ∧ w<147:=by simpa [dn] using hw
    have g:=loc w (sub e.1)
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨w-12,by omega,by omega⟩,decide_eq_true g.2.2⟩
  have lim:=(List.filter_sublist.nodup ns.2.1).length_le_of_subset inc
  change dn.length≤domain.length at lim
  obtain ⟨p,q,pm,qm,pq⟩:=first_two (xs:=up) (List.filter_sublist.nodup ns.2.1) (by omega)
  have hp:p∈rest ∧ 147≤p:=by simpa [up] using pm
  have hq:q∈rest ∧ 147≤q:=by simpa [up] using qm
  have au:=loc u a.1;have bv:=loc v b.1
  exact ⟨u,v,p,q,a.1,b.1,sub hp.1,sub hq.1,ne,ns.2.2 _ (by simp) _ hq.1,pq,by omega,by omega⟩
theorem pairs {ok:Nat→Prop} {od pool:List Nat} {a base n cut:Nat}
    (nd:od.Nodup) (many:71≤od.length) (loc:∀w∈od,ok w ∧ 12≤w ∧ w<372 ∧ w%2=1)
    (part:od⊆pool) (cap:2≤(od.filter (fun w=>decide (w≤cut))).length)
    (width:182≤a) (low:base+(2*cut-2)≤n) (even:(n-base)%2=0) (high:n≤base+2*a+294)
    (pg:Prog ok pool base 2 a):Made ok [] n:=by
  obtain ⟨u,v,p,q,um,vm,pm,qm,uv,uq,pq,small,big⟩:=anchors od nd many (fun w hw=>(loc w hw).2) cut cap
  have make (i j) (im:i∈od) (jm:j∈od) (ne:i≠j) (bottom:base+i+j≤n) (top:n≤base+i+j+2*a):Made ok [] n:=by
    have fi:=loc i im;have fj:=loc j jm
    let e:=(n-base-i-j)/2
    have before:=pg e (by dsimp [e];omega)
    have use:Made ok ([i,j]++[]) (base+2*e):=forget (by simpa using And.intro (part im) (part jm)) before
    have ready:=add_selected use (by simpa using ne) (List.Sublist.refl [i,j]) (by simpa using And.intro fi.1 fj.1)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at ready
    exact (show base+2*e+(i+j)=n by dsimp [e];omega) ▸ ready
  have au:=loc u um;have bv:=loc v vm;have ap:=loc p pm;have bq:=loc q qm
  by_cases first:n≤base+u+v+2*a
  · exact make u v um vm uv (by omega) first
  by_cases mix:n≤base+u+q+2*a
  · exact make u q um qm uq (by omega) mix
  exact make p q pm qm pq (by omega) (by omega)
end TargetSums.FreeGrid.Grid.CheapOddAnchors
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.WeightedShift
open PackedPairs SiteCharges
def firstRoute:List (Nat×Nat):=[(1,328),(1,310),(2,350),(3,360),(4,358),(5,356),(7,356),(7,330),(11,350),(16,360),(13,344),(23,360),(22,358),(22,360),(43,360)]
end TargetSums.FreeGrid.Grid.WeightedShift
namespace TargetSums.FreeGrid.Grid.WiderParity
open PackedPairs
private theorem forget {ok:Nat→Prop} {s:Nat} {xs ys:List Nat}
    (sub:ys⊆xs) (m:Made ok xs s):Made ok ys s:=by
  obtain ⟨l,nd,good,total⟩:=m
  exact ⟨l,nd,fun x hx=>⟨(good x hx).1,fun h=>(good x hx).2 (sub h)⟩,total⟩
private theorem one {ok:Nat→Prop} {s x:Nat} {xs:List Nat}
    (inxs:x∈xs) (gx:ok x) (m:Made ok xs s):Made ok [] (s+x):=by
  have m':Made ok ([x]++[]) s:=forget (by simpa using inxs) m
  have result:=add_selected m' (by simp) (List.Sublist.refl [x]) (by simpa using gx)
  simpa using result
private theorem grow {ok:Nat→Prop} {a b:Nat} (xs:List Nat) (nd:xs.Nodup) (wide:180≤a)
    (small:∀v∈xs,ok v ∧ v%2=0 ∧ v≤360) (pg:Prog ok xs b 2 a):
    ∃w,2*w=2*a+xs.sum ∧ Prog ok [] b 2 w:=by
  induction xs generalizing a with
  | nil=>exact ⟨a,by simp,pg⟩
  | cons x xs ih=>
    have f:=small x List.mem_cons_self
    have to:Prog ok xs b 2 (a+x/2):=by
      intro j hj
      have vm:∀v∈[x],ok v:=by simpa using f.1
      by_cases near:j≤a
      · exact (by simpa using add_selected (pg j near) (p:=[x]) nd (List.nil_sublist _) vm)
      · have h:=add_selected (pg (j-x/2) (by omega)) (p:=[x]) nd (List.Sublist.refl _) vm
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
        exact (show b+2*(j-x/2)+x=b+2*j by omega) ▸ h
    obtain ⟨w,eq,done⟩:=ih (a:=a+x/2) (List.nodup_cons.mp nd).2 (by omega) (fun v hv=>small v (List.mem_cons_of_mem _ hv)) to
    exact ⟨w,by simp only [List.sum_cons];omega,done⟩
theorem finish {ok:Nat→Prop} {ys:List Nat} {a base x z n:Nat}
    (size:85≤ys.length) (nd:ys.Nodup) (good:∀v∈ys,ok v ∧ 12≤v ∧ v<372)
    (reserve:ok z) (odd:z%2=1) (zmax:z<372) (last:x≤287)
    (width:182≤a) (early:base+420≤n) (near:n≤base+x+z)
    (prev:Prog ok (z::ys) base 2 a):Made ok [] n:=by
  by_cases e:(n-base)%2=1
  · let k:=(n-base-z)/2
    have made:=one List.mem_cons_self reserve (prev k (by dsimp [k];omega))
    exact (show base+2*k+z=n by dsimp [k];omega) ▸ made
  have even:(n-base)%2=0:=by omega
  let ev:=ys.filter (fun v=>decide (v%2=0))
  let od:=ys.filter (fun v=>!decide (v%2=0))
  have counts:ev.length+od.length=ys.length:=by
    simpa [ev,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) ys).length_eq
  have ge (v) (hv:v∈ev):ok v ∧ v%2=0 ∧ 12≤v ∧ v<372:=by
    have f:=List.mem_filter.mp hv;have b:=good v f.1
    exact ⟨b.1,of_decide_eq_true f.2,b.2⟩
  have sube:ev⊆ys:=List.filter_sublist.subset
  have go (v) (hv:v∈od):ok v ∧ 12≤v ∧ v<372 ∧ v%2=1:=by
    have f:v∈ys ∧ v%2≠0:=by simpa [od] using hv
    have b:=good v f.1;exact ⟨b.1,b.2.1,b.2.2,by omega⟩
  have odPool:od⊆z::ys:=fun _ h=>List.mem_cons_of_mem _ (List.mem_filter.mp h).1
  have extendPick (k:Nat) (how:k≤ev.length) (small:∀v∈ev,v≤360) (tar:n≤base+2*a+2*(6*k+triangle k)):Made ok [] n:=by
    let pick:=ev.take k
    have incl:pick.Sublist ys:=(List.take_sublist k ev).trans List.filter_sublist
    have pl:pick.length=k:=by simp [pick,List.length_take,Nat.min_eq_left how]
    have pn:=incl.nodup nd
    have vs (v) (hv:v∈pick):ok v ∧ v%2=0 ∧ 12≤v ∧ v<372:=ge v ((List.take_sublist k ev).subset hv)
    have pp:Prog ok pick base 2 a:=fun i hi=>forget (fun v hv=>List.mem_cons_of_mem _ (incl.subset hv)) (prev i hi)
    obtain ⟨w,eq,done⟩:=grow pick pn (by omega) (fun v hv=>⟨(vs v hv).1,(vs v hv).2.1,small v ((List.take_sublist k ev).subset hv)⟩) pp
    let vals:=pick.map (·/2)
    have vn:vals.Nodup:=List.pairwise_map.mpr (pn.imp_of_mem (by
      intro x y hx hy ne same;have fx:=vs x hx;have fy:=vs y hy;exact ne (by omega)))
    have wt:=distinct_weight (w:=6) vn (fun v hv=>by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;have b:=vs x hx;omega)
    have vv:vals.length=k:=by simpa [vals] using pl
    rw [vv] at wt
    have twice (xs:List Nat) (evens:∀v∈xs,v%2=0):2*(xs.map (·/2)).sum=xs.sum:=by
      induction xs with
      | nil=>rfl
      | cons x xs ih=>
        have e:=evens x (by simp);have h:=ih (fun y hy=>evens y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons,List.sum_cons,Nat.mul_add];omega
    have sm:2*vals.sum=pick.sum:=twice pick (fun v hv=>(vs v hv).2.1)
    exact (show base+2*((n-base)/2)=n by omega) ▸ done ((n-base)/2) (by omega)
  have single (v) (hv:v∈ev) (fits:n≤base+v+2*a):Made ok [] n:=by
    have s:=ge v hv
    let i:=(n-base-v)/2
    have val:=one (List.mem_cons_of_mem z (sube hv)) s.1 (prev i (by dsimp [i];omega))
    exact (show base+2*i+v=n by dsimp [i];omega) ▸ val
  by_cases plenty:13≤ev.length
  · by_cases large:∃v∈ev,300≤v
    · obtain ⟨v,hv,large⟩:=large;exact single v hv (by omega)
    · exact extendPick 13 plenty (fun v hv=>by have sm:¬300≤v:=fun k=>large ⟨v,hv,k⟩;omega)
        (by change n≤base+2*a+312;omega)
  have anchorHi: n≤base+2*a+294:=by omega
  by_cases high:base+464≤n
  · have tab:((List.range 372).filter (fun w=>decide (w%2=1 ∧ 233<w))).length=69:=by decide +kernel
    exact ShiftOddSlide.pairs (od:=od) (cut:=233) (List.filter_sublist.nodup nd) (by omega) go odPool (by omega) width
      (by omega) even anchorHi prev
  by_cases large:∃v∈ev,100≤v
  · obtain ⟨v,hv,large⟩:=large;exact single v hv (by omega)
  have lowEven (v) (hv:v∈ev):v≤360:=by have sm:¬100≤v:=fun k=>large ⟨v,hv,k⟩;omega
  by_cases seven:7≤ev.length
  · exact extendPick 7 seven lowEven (by change n≤base+2*a+126;omega)
  by_cases enough:base+432≤n
  · have tab:((List.range 372).filter (fun w=>decide (w%2=1 ∧ 217<w))).length=77:=by decide +kernel
    exact ShiftOddSlide.pairs (od:=od) (cut:=217) (List.filter_sublist.nodup nd) (by omega) go odPool (by omega) width
      (by omega) even anchorHi prev
  by_cases five:5≤ev.length
  · exact extendPick 5 five lowEven (by change n≤base+2*a+80;omega)
  by_cases enough:base+424≤n
  · have tab:((List.range 372).filter (fun w=>decide (w%2=1 ∧ 213<w))).length=79:=by decide +kernel
    exact ShiftOddSlide.pairs (od:=od) (cut:=213) (List.filter_sublist.nodup nd) (by omega) go odPool (by omega) width
      (by omega) even anchorHi prev
  by_cases four:4≤ev.length
  · exact extendPick 4 four lowEven (by change n≤base+2*a+60;omega)
  have tab:((List.range 372).filter (fun w=>decide (w%2=1 ∧ 211<w))).length=80:=by decide +kernel
  exact ShiftOddSlide.pairs (od:=od) (cut:=211) (List.filter_sublist.nodup nd) (by omega) go odPool (by omega) width
    (by omega) even anchorHi prev
end TargetSums.FreeGrid.Grid.WiderParity
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.ReservePrice
open PackedPairs SiteCharges
abbrev firstRoute:=WeightedShift.firstRoute
def q:Profile:=[(310,6),(313,4),(314,2),(316,6),(319,4),(320,2),(322,6),(325,4),(326,2),(328,6),(331,4),(332,2),(334,6),(337,4),(338,2),(340,6),(343,4),(344,2),(346,6),(349,4),(350,2),(352,6),(355,4),(356,2),(358,6),(361,4),(362,2),(364,6),(367,4),(368,2),(370,6)]
end TargetSums.FreeGrid.Grid.ReservePrice
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.ReservePrice
open PackedPairs SiteCharges
theorem charge0:fee q 12 369 2=1230:=by decide +kernel
theorem charge1:fee q 12 337 2=1230:=by decide +kernel
theorem charge2:fee q 12 319 2=1230:=by decide +kernel
theorem charge3:fee q 12 357 4=1226:=by decide +kernel
end TargetSums.FreeGrid.Grid.ReservePrice
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.ReservePrice
open PackedPairs SiteCharges
theorem charge4:fee q 12 365 6=1224:=by decide +kernel
theorem charge5:fee q 12 361 8=1218:=by decide +kernel
theorem charge6:fee q 12 357 10=1214:=by decide +kernel
theorem charge7:fee q 12 353 14=1206:=by decide +kernel
end TargetSums.FreeGrid.Grid.ReservePrice
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.ReservePrice
open PackedPairs SiteCharges
theorem charge8:fee q 12 327 14=1206:=by decide +kernel
theorem charge9:fee q 12 339 22=1190:=by decide +kernel
theorem charge10:fee q 12 339 32=1170:=by decide +kernel
theorem charge11:fee q 12 329 26=1182:=by decide +kernel
end TargetSums.FreeGrid.Grid.ReservePrice
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.ReservePrice
open PackedPairs SiteCharges
theorem charge12:fee q 12 325 46=1142:=by decide +kernel
theorem charge13:fee q 12 325 44=1146:=by decide +kernel
theorem charge14:fee q 12 327 44=1146:=by decide +kernel
theorem charge15:fee q 12 285 86=1014:=by decide +kernel
end TargetSums.FreeGrid.Grid.ReservePrice
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.ReservePrice
open PackedPairs SiteCharges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
private theorem cost:SeparatedPrices.limit 372 q=2152:=by decide +kernel
private theorem add_eq {a b c d:Nat} (left:a=b) (right:c=d):a+c=b+d:=by rw [left,right]
theorem budget:2*fee q 12 369 2+fees q 2 firstRoute+SeparatedPrices.limit 372 q=22356:=by
  exact add_eq (add_eq (congrArg (2*·) charge0) (add_eq charge1 (add_eq charge2 (add_eq charge3 (add_eq charge4 (add_eq charge5 (add_eq charge6 (add_eq charge7 (add_eq charge8 (add_eq charge9 (add_eq charge10 (add_eq charge11 (add_eq charge12 (add_eq charge13 (add_eq charge14 (add_eq charge15 (rfl : (0:Nat)=0))))))))))))))))) cost
end TargetSums.FreeGrid.Grid.ReservePrice
namespace TargetSums.FreeGrid.Grid.CheapOddSingleton
open TargetSums.DenseRail.EqualPairs
def sites : List Nat := (List.range 94).map (fun i => 185+2*i)
theorem in_sites {x:Nat} (lo:185≤x) (hi:x≤371) (odd:x%2=1) : x∈sites := by
  exact List.mem_map.mpr ⟨(x-185)/2,List.mem_range.mpr (by omega),by omega⟩
private theorem pick (s:Nat) (lo:516≤s) (hi:s≤586) (even:s%2=0)
    (ban:List Nat) (k:Nat) (room:ban.length+k≤37):
    ∃ xs:List Nat, xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=k*s ∧ xs.length=2*k := by
  let a:=max 185 (s-371)
  let left:=fun i:Nat=>a+2*i
  let right:=fun i:Nat=>s-left i
  let es:List Edge:=(List.range 37).map (fun i=>(left i,right i))
  have bounds (i) (h:i∈List.range 37) :
      185≤left i ∧ left i≤371 ∧ (left i)%2=1 ∧ 185≤right i ∧ right i≤371 ∧ (right i)%2=1 := by
    have n:=List.mem_range.mp h
    dsimp only [left,right,a]
    omega
  have cross (i) (hi:i∈List.range 37) (j) (hj:j∈List.range 37):left i<right j:=by
    have u:=List.mem_range.mp hi;have v:=List.mem_range.mp hj
    dsimp only [left,right,a];omega
  have nd:(verts es).Nodup:=disjoint_edges left right List.nodup_range
    (fun i _ j _ eq=>by dsimp [left] at eq;omega)
    (fun i hi j hj eq=>by have x:=bounds i hi;have y:=bounds j hj;dsimp [right,left] at eq x y;omega) cross
  have good:verts es⊆sites:=by
    intro x hx
    obtain ⟨e,he,h⟩:=vert_mem.mp hx
    obtain ⟨i,hin,rfl⟩:=List.mem_map.mp he
    obtain ⟨l,u,p,v,w,q⟩:=bounds i hin
    rcases h with e|e
    · exact e ▸ in_sites l u p
    · exact e ▸ in_sites v w q
  have amount (e) (he:e∈es):e.1+e.2=s:=by
    obtain ⟨i,h,rfl⟩:=List.mem_map.mp he
    have v:=bounds i h
    change left i + (s-left i)=s
    omega
  exact collect es nd good amount ban k (by simpa [es] using room)
private theorem even_sum (n:Nat) (lo:5676≤n) (hi:n≤6442) (even:n%2=0)
    (ban:List Nat) (holes:ban.length≤16):
    ∃ xs:List Nat,xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=n:=by
  let s:=2*(n/22)
  let a:=(n/2)%11
  have ag:a≤10:=by dsimp [a];omega
  have sl:516≤s:=by dsimp [s];omega
  have su:s+2≤586:=by dsimp [s];omega
  have se:s%2=0:=by dsimp [s];omega
  obtain ⟨xs,xu,xsIn,xf,xsum,xlen⟩:=pick (s+2) (by omega) su (by omega) ban a (by omega)
  obtain ⟨ys,yu,ysIn,yf,ysum,_⟩:=pick s sl (by omega) se (xs++ban) (11-a) (by rw [List.length_append];omega)
  have clean:(ys++xs).Nodup:=List.nodup_append.mpr ⟨yu,xu,by
    intro x hx y hy eq;exact yf x hx (List.mem_append_left _ (eq ▸ hy))⟩
  have ident:(11-a)*s+a*s=11*s:=by rw [←Nat.add_mul];congr 1;omega
  refine ⟨ys++xs,clean,fun _ h=>(List.mem_append.mp h).elim (ysIn ·) (xsIn ·),?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact fun m=>yf x h (List.mem_append_right _ m)
    · exact xf x h
  · rw [List.sum_append,ysum,xsum,Nat.mul_add]
    have eq:11*s+2*a=n:=by dsimp [s,a];omega
    omega
theorem dense (ys:List Nat) (nd:ys.Nodup) (inset:ys⊆sites) (many:79≤ys.length)
    (n:Nat) (lo:5900≤n) (hi:n≤6442):
    ∃ xs:List Nat,xs.Nodup ∧ xs⊆ys ∧ xs.sum=n:=by
  let pred:=fun x:Nat=>decide (x∈ys)
  let miss:=sites.filter (fun x=>!pred x)
  let live:=sites.filter pred
  have count:miss.length+live.length=94:=by
    have e:live.length+miss.length=94:=by simpa [live,miss,sites] using (List.filter_append_perm pred sites).length_eq
    omega
  have inc:ys⊆live:=fun x hx=>List.mem_filter.mpr ⟨inset hx,decide_eq_true hx⟩
  have cn:=nd.length_le_of_subset inc
  have recover {x:Nat} (hs:x∈sites) (hm:x∉miss):x∈ys:=by
    apply Classical.byContradiction;intro h
    exact hm (List.mem_filter.mpr ⟨hs,by simp [pred,h]⟩)
  by_cases ev:n%2=0
  · obtain ⟨xs,ux,inS,apart,sm⟩:=even_sum n (by omega) hi ev miss (by omega)
    exact ⟨xs,ux,fun x hx=>recover (inS hx) (apart x hx),sm⟩
  have cheap:∃z∈ys,z≤215:=by
    apply Classical.byContradiction;intro no
    let d:=sites.filter (fun v=>decide (215<v))
    have sz:d.length=78:=by decide +kernel
    have sub:ys⊆d:=by
      intro v hv
      exact List.mem_filter.mpr ⟨inset hv,decide_eq_true (by have c:¬v≤215:=fun h=>no ⟨v,hv,h⟩;omega)⟩
    have cost:=nd.length_le_of_subset sub
    omega
  obtain ⟨z,hz,lowZ⟩:=cheap
  obtain ⟨i,ir,eq⟩:=List.mem_map.mp (inset hz)
  have il:=List.mem_range.mp ir
  change 185+2*i=z at eq
  obtain ⟨xs,ux,inS,apart,sm⟩:=even_sum (n-z) (by omega) (by omega) (by omega) (z::miss) (by simp;omega)
  have nz:z∉xs:=fun h=>apart z h List.mem_cons_self
  exact ⟨z::xs,List.nodup_cons.mpr ⟨nz,ux⟩,fun x hx=>(List.mem_cons.mp hx).elim (fun e=>e ▸ hz)
    (fun h=>recover (inS h) (fun m=>apart x h (List.mem_cons_of_mem _ m))),by simp only [List.sum_cons];omega⟩
end TargetSums.FreeGrid.Grid.CheapOddSingleton
set_option maxRecDepth 90000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.SingletonCases
open PackedPairs ShortEdges SiteCharges PrefixStart BudgetedStarts
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
abbrev r:=ShiftConsecutive120.route
abbrev p1:=ShiftConsecutive120.q1
abbrev p2:=ShiftConsecutive120.q2
def credit (t:Nat) (q:Profile):=IntervalCharge.total (IntervalCharge.prefixCap 372 t) q
theorem use_row {n low up b1 b2:Nat} (lo:5922≤n) (hi:n≤6442) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (before:¬Edges 1 (IntervalCharge.below low all)) (after:Edges 1 (IntervalCharge.below up all))
    (rules:SingletonStarts.Route (pay (up-2) (credit low)) r p1 p2 b1 b2 5922 6442):
    Made (fun x=>x∈all) [] n:=by
  obtain ⟨x,y,du,sub⟩:=after
  have inside (v) (hv:v∈[x,x+1,y,y+1]):v∈all ∧ v<up:=by simpa [IntervalCharge.below] using sub hv
  have a:=inside (x+1) (by simp);have b:=inside (y+1) (by simp)
  have good (v) (hv:v∈all):12≤v ∧ v<372 ∧ permitted W v:=⟨(geo v hv).1,(geo v hv).2,Or.inl rfl⟩
  have st:=starts all nd many good x y du (fun v h=>(inside v h).1) (up-2) (by omega) (by omega) (credit low)
    (IntervalCharge.bound _ (IntervalCharge.prefix_count nd (fun v hv=>(geo v hv).2) before))
  exact SingletonStarts.from_route lo hi _ rules st
end TargetSums.FreeGrid.Grid.SingletonCases
set_option maxRecDepth 90000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.SingletonCases
open PackedPairs SiteCharges PrefixStart
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private theorem row0_one:(pay (289-2) (credit 12)) p1+fees p1 1 r≤32116:=by decide +kernel
private theorem row0_two:(pay (289-2) (credit 12)) p2+fees p2 1 r≤21586:=by decide +kernel
private theorem row0_terminal:SingletonEndpoint.Stop 372 12 147 88 5575 32116 21586 p1 p2 5922 6442:=by decide +kernel
theorem row0:SingletonStarts.Route (pay (289-2) (credit 12)) r p1 p2 32116 21586 5922 6442:=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,row0_one,row0_two,row0_terminal⟩
end TargetSums.FreeGrid.Grid.SingletonCases
set_option maxRecDepth 90000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.SingletonCases
open PackedPairs SiteCharges PrefixStart
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private theorem row1_one:(pay (312-2) (credit 289)) p1+fees p1 1 r≤30352:=by decide +kernel
private theorem row1_two:(pay (312-2) (credit 289)) p2+fees p2 1 r≤21770:=by decide +kernel
private theorem row1_terminal:SingletonEndpoint.Stop 372 12 147 88 5575 30352 21770 p1 p2 5922 6442:=by decide +kernel
theorem row1:SingletonStarts.Route (pay (312-2) (credit 289)) r p1 p2 30352 21770 5922 6442:=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,row1_one,row1_two,row1_terminal⟩
end TargetSums.FreeGrid.Grid.SingletonCases
set_option maxRecDepth 90000
set_option maxHeartbeats 95000000
namespace TargetSums.FreeGrid.Grid.SingletonCases
open PackedPairs SiteCharges PrefixStart
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private theorem row2_one:(pay (372-2) (credit 312)) p1+fees p1 1 r≤29214:=by decide +kernel
private theorem row2_two:(pay (372-2) (credit 312)) p2+fees p2 1 r≤22094:=by decide +kernel
private theorem row2_terminal:SingletonEndpoint.Stop 372 12 147 88 5575 29214 22094 p1 p2 5922 6442:=by decide +kernel
theorem row2:SingletonStarts.Route (pay (372-2) (credit 312)) r p1 p2 29214 22094 5922 6442:=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,row2_one,row2_two,row2_terminal⟩
end TargetSums.FreeGrid.Grid.SingletonCases
namespace TargetSums.FreeGrid.Grid.SingletonCases
open PackedPairs ShortEdges
theorem broad {n:Nat} (lo:5922≤n) (hi:n≤6442) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (edges:Edges 1 all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  have left0:¬Edges 1 (IntervalCharge.below 12 all):=by
    rintro ⟨x,y,du,sub⟩
    have m:x∈all ∧ x<12:=by simpa [IntervalCharge.below] using sub (show x∈[x,x+1,y,y+1] by simp)
    have lower:=(geo x m.1).1;omega
  have last:Edges 1 (IntervalCharge.below 372 all):=by
    obtain ⟨x,y,du,sub⟩:=edges
    exact ⟨x,y,du,fun v hv=>List.mem_filter.mpr ⟨sub hv,decide_eq_true (geo v (sub hv)).2⟩⟩
  have md:Made (fun v=>v∈all) [] n:=by
    by_cases left1:Edges 1 (IntervalCharge.below 289 all)
    · exact use_row lo hi all nd many geo left0 left1 row0
    by_cases left2:Edges 1 (IntervalCharge.below 312 all)
    · exact use_row lo hi all nd many geo left1 left2 row1
    exact use_row lo hi all nd many geo left2 last row2
  obtain ⟨xs,un,mem,sm⟩:=md
  exact ⟨xs,un,fun _ h=>(mem _ h).1,sm⟩
end TargetSums.FreeGrid.Grid.SingletonCases
namespace TargetSums.FreeGrid.Grid.Rich118Third
open PackedPairs ShiftSmallThird
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def route:List (Nat×Nat):=[(1,331),(1,312),(2,353),(1,292),(3,354),(4,353),(5,349),(2,291),(8,359),(10,355),(10,357),(15,359),(14,355),(14,357),(28,359),(27,358),(27,360)]
theorem broad {n:Nat} (lo:5919≤n) (hi:n≤6442) (all:List Nat) (nd:all.Nodup)
    (many:120≤all.length) (geo:∀v∈all,12≤v ∧ v<372) (no:¬ShortEdges.Edges 1 all) (no2:¬ShortEdges.Edges 2 all)
    (u v x y:Nat) (hu:u%3≠0) (hv:v%3≠0)
    (un:[u,v,x,x+3,y,y+3].Nodup) (inside:[u,v,x,x+3,y,y+3]⊆all)
    (budget:x+y+u+v≤512):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let rs:=route
  have rules:cutTrip 3 rs 2 2=true:=by decide +kernel
  have lenR:rs.length=17:=rfl
  have wide:172≤endWidth rs 2:=by decide +kernel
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
  have slots:H-2*Seeds≤pool.length+2:=by change 116≤pool.length+2;omega
  obtain ⟨ys,top,fy,len,_,pg,ready,trace,highs,hd,hsub,hnum,fee⟩:=
    OmittedCover.marked_run (by decide:0<3) 313 rs 2 2 rules fr
      (fun w hp=>(bounds w (psub hp)).2.2) slots gg
  have hn:OmittedCover.marked 313 rs=14:=by decide +kernel
  have gCost:OmittedCover.gapTotal 313 3 rs=504:=by decide +kernel
  have oCost:OmittedCover.otherCost 313 3 rs 2 2≤916:=by decide +kernel
  have inh:highs⊆all:=fun _ h=>psub (hsub h)
  have noHigh:¬ShortEdges.Edges 1 highs:=by
    rintro ⟨i,j,ij,ijIn⟩;exact no ⟨i,j,ij,fun _ h=>inh (ijIn h)⟩
  have noHigh2:¬ShortEdges.Edges 2 highs:=by
    rintro ⟨i,j,ij,ijIn⟩;exact no2 ⟨i,j,ij,fun _ h=>inh (ijIn h)⟩
  let qp:=SeparatedPrices.ramp 335 36
  have frameHigh (v) (hv:v∈highs):v<372:=(geo v (inh hv)).2
  have ch:=IntervalCharge.bound (fun t=>(372-t+2)/3+2) (IntervalCharge.third hd 372 frameHigh noHigh noHigh2) qp
  have cf:IntervalCharge.total (fun t=>(372-t+2)/3+2) qp=306:=by decide +kernel
  have clip:=SeparatedPrices.clip (M:=372) 335 qp (by decide +kernel) highs frameHigh
  rw [hn] at hnum
  rw [gCost] at fee
  rw [cf] at ch
  rw [hnum] at clip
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
  have size:98≤([x,y]++(saved++ys)).length:=by
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  have mass:=distinct_weight (w:=12) joint low
  have tri:=triangle_mono size
  change 4753≤triangle ([x,y]++(saved++ys)).length at tri
  have wgt:=Nat.mul_le_mul_right 12 size
  simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at mass
  obtain ⟨xs,un,valid,sm⟩:=whole n (by omega) (by omega)
  exact ⟨xs,un,fun _ hw=>(valid _ hw).1,sm⟩
end TargetSums.FreeGrid.Grid.Rich118Third
namespace TargetSums.FreeGrid.Grid.Rich118Residues
open PackedPairs ShortEdges
def early (xs:List Nat):=xs.filter (fun v=>decide (v<198 ∧ v%3≠0))
private theorem early_spec {xs:List Nat} {v:Nat} (h:v∈early xs):v∈xs ∧ v<198 ∧ v%3≠0:=by simpa [early] using h
theorem multiple_edges {xs:List Nat} (nd:xs.Nodup) (many:118≤xs.length) (bounds:∀v∈xs,12≤v ∧ v<372)
    (blocks:BlockUnique xs) (k:Nat) (small:k≤25) (room:(early xs).length+4≤k):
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
    (few:(multiples xs).length≤69):
    ∃u v x y:Nat,u%3≠0 ∧ v%3≠0 ∧ [u,v,x,x+3,y,y+3].Nodup ∧
      [u,v,x,x+3,y,y+3]⊆xs ∧ x+y+u+v≤512:=by
  have finish (u v x y:Nat) (um:u∈xs) (vm:v∈xs) (ur:u%3≠0) (vr:v%3≠0)
      (seed:[x,x+3,y,y+3].Nodup) (sub:[x,x+3,y,y+3]⊆xs) (uv:u≠v)
      (ua:u∉[x,x+3,y,y+3]) (va:v∉[x,x+3,y,y+3]) (price:x+y+u+v≤512):
      ∃u v x y:Nat,u%3≠0 ∧ v%3≠0 ∧ [u,v,x,x+3,y,y+3].Nodup ∧ [u,v,x,x+3,y,y+3]⊆xs ∧ x+y+u+v≤512:=by
    refine ⟨u,v,x,y,ur,vr,List.nodup_cons.mpr ⟨by simpa using And.intro uv ua,List.nodup_cons.mpr ⟨va,seed⟩⟩,?_,price⟩
    intro w hw;rcases List.mem_cons.mp hw with e|e
    · exact e ▸ um
    · exact (List.mem_cons.mp e).elim (fun h=>h ▸ vm) (fun h=>sub h)
  have different (u v:Nat) (a:u∈xs) (b:v∈xs) (uv:u≠v):u/3≠v/3:=fun h=>uv (blocks u a v b h)
  have disjoint (x y:Nat) (du:[x,x+3,y,y+3].Nodup):x≠y ∧ x+3≠y ∧ y+3≠x:=by
    have a:=(List.nodup_cons.mp du).1
    have b:=(List.nodup_cons.mp (List.nodup_cons.mp du).2).1
    exact ⟨fun e=>a (by simp [e]),fun e=>b (by simp [e]),fun e=>a (by simp [←e])⟩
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
    exact finish u v x y a.1 b.1 a.2.2 b.2.2 du (fun w h=>(g w h).1) uv iu.2 iv.2 (by omega)
  have mk (k:Nat) (small:k≤25) (room:(early xs).length+4≤k):∃x y:Nat,[x,x+3,y,y+3].Nodup ∧
      ∀w∈[x,x+3,y,y+3],w∈xs ∧ w<12+6*k ∧ w%3=0:=by
    obtain ⟨x,y,du,inside⟩:=multiple_edges nd many bounds blocks k small room
    refine ⟨x,y,du,?_⟩
    intro w hw;have g:=inside hw;simpa [multiples,and_assoc,and_left_comm,and_comm] using g
  by_cases pair:2≤(early xs).length
  · obtain ⟨x,y,du,g⟩:=mk 9 (by decide) (by omega)
    obtain ⟨u,v,um,vm,uv⟩:=ShiftOddSlide.first_two en pair
    have a:=early_spec um;have b:=early_spec vm
    have xx:=g (x+3) (by simp);have yy:=g (y+3) (by simp)
    have sep:=disjoint x y du;have uvb:=different u v a.1 b.1 uv
    exact finish u v x y a.1 b.1 a.2.2 b.2.2 du (fun w h=>(g w h).1) uv
      (fun h=>a.2.2 (g _ h).2.2) (fun h=>b.2.2 (g _ h).2.2) (by omega)
  let lo:=xs.filter (fun v=>decide (v<231))
  let hi:=xs.filter (fun v=>!decide (v<231))
  have sizes:lo.length+hi.length=xs.length:=partition ..
  have high (v) (h:v∈hi):v∈xs ∧ 231≤v:=by simpa [hi] using h
  have highSize:hi.length≤47:=count_blocks (List.filter_sublist.nodup nd) (·/3) 77 47
    (fun v h=>by have m:=high v h;have g:=bounds v m.1;omega)
    (fun x hx y hy=>blocks x (high x hx).1 y (high y hy).1)
  let us:=nonmultiples lo
  have split:(multiples lo).length+us.length=lo.length:=partition ..
  have incl:multiples lo⊆multiples xs:=by
    intro v hv
    have m:v∈lo ∧ v%3=0:=by simpa [multiples] using hv
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp m.1).1,decide_eq_true m.2⟩
  have lowCount:=(List.filter_sublist.nodup (List.filter_sublist.nodup nd)).length_le_of_subset incl
  change (multiples lo).length≤(multiples xs).length at lowCount
  have valid (v) (hv:v∈us):v∈xs ∧ v<231 ∧ v%3≠0:=by
    have m:v∈lo ∧ v%3≠0:=by simpa [us,nonmultiples] using hv
    have d:v∈xs ∧ v<231:=by simpa [lo] using m.1
    exact ⟨d.1,d.2,m.2⟩
  obtain ⟨u,v,um,vm,uv⟩:=ShiftOddSlide.first_two (xs:=us) (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) (by omega)
  have a:=valid u um;have b:=valid v vm
  by_cases has:∃w,w∈early xs
  · obtain ⟨w,hw⟩:=has
    obtain ⟨x,y,du,g⟩:=mk 5 (by decide) (by omega)
    have f:=early_spec hw
    have xx:=g (x+3) (by simp);have yy:=g (y+3) (by simp)
    by_cases eq:w=u
    · exact finish u v x y a.1 b.1 a.2.2 b.2.2 du (fun j h=>(g j h).1) uv (fun h=>a.2.2 (g _ h).2.2) (fun h=>b.2.2 (g _ h).2.2) (by omega)
    · exact finish w u x y f.1 a.1 f.2.2 a.2.2 du (fun j h=>(g j h).1) eq (fun h=>f.2.2 (g _ h).2.2) (fun h=>a.2.2 (g _ h).2.2) (by omega)
  have zero:early xs=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun w hw=>has ⟨w,hw⟩)
  obtain ⟨x,y,du,g⟩:=mk 4 (by decide) (by simp [zero])
  have xx:=g (x+3) (by simp);have yy:=g (y+3) (by simp)
  have sep:=disjoint x y du;have uvb:=different u v a.1 b.1 uv
  have xm:=(g x (by simp)).2.2;have ym:=(g y (by simp)).2.2
  exact finish u v x y a.1 b.1 a.2.2 b.2.2 du (fun j h=>(g j h).1) uv
    (fun h=>a.2.2 (g _ h).2.2) (fun h=>b.2.2 (g _ h).2.2) (by omega)
end TargetSums.FreeGrid.Grid.Rich118Residues
namespace TargetSums.FreeGrid.Grid.WideReserveParity
open PackedPairs
private theorem forget {ok:Nat→Prop} {s:Nat} {xs ys:List Nat}
    (sub:ys⊆xs) (m:Made ok xs s):Made ok ys s:=by
  obtain ⟨l,nd,good,total⟩:=m
  exact ⟨l,nd,fun x hx=>⟨(good x hx).1,fun h=>(good x hx).2 (sub h)⟩,total⟩
private theorem one {ok:Nat→Prop} {s x:Nat} {xs:List Nat}
    (inxs:x∈xs) (gx:ok x) (m:Made ok xs s):Made ok [] (s+x):=by
  have m':Made ok ([x]++[]) s:=forget (by simpa using inxs) m
  have result:=add_selected m' (by simp) (List.Sublist.refl [x]) (by simpa using gx)
  simpa using result
private theorem grow {ok:Nat→Prop} {a b:Nat} (xs:List Nat) (nd:xs.Nodup) (wide:180≤a)
    (small:∀v∈xs,ok v ∧ v%2=0 ∧ v≤360) (pg:Prog ok xs b 2 a):
    ∃w,2*w=2*a+xs.sum ∧ Prog ok [] b 2 w:=by
  induction xs generalizing a with
  | nil=>exact ⟨a,by simp,pg⟩
  | cons x xs ih=>
    have f:=small x List.mem_cons_self
    have to:Prog ok xs b 2 (a+x/2):=by
      intro j hj
      have vm:∀v∈[x],ok v:=by simpa using f.1
      by_cases near:j≤a
      · exact (by simpa using add_selected (pg j near) (p:=[x]) nd (List.nil_sublist _) vm)
      · have h:=add_selected (pg (j-x/2) (by omega)) (p:=[x]) nd (List.Sublist.refl _) vm
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
        exact (show b+2*(j-x/2)+x=b+2*j by omega) ▸ h
    obtain ⟨w,eq,done⟩:=ih (a:=a+x/2) (List.nodup_cons.mp nd).2 (by omega) (fun v hv=>small v (List.mem_cons_of_mem _ hv)) to
    exact ⟨w,by simp only [List.sum_cons];omega,done⟩
theorem finish {ok:Nat→Prop} {ys:List Nat} {a base x z n:Nat}
    (size:85≤ys.length) (nd:ys.Nodup) (good:∀v∈ys,ok v ∧ 12≤v ∧ v<372)
    (reserve:ok z) (odd:z%2=1) (zmax:z<372) (last:x≤287)
    (width:182≤a) (checked:base≤5589) (smallReserve:z≤333) (floor:5922≤n) (ceiling:n≤6442) (near:n≤base+x+z)
    (prev:Prog ok (z::ys) base 2 a):Made ok [] n:=by
  have rz:base+z≤n:=by omega
  have early:base≤n:=by omega
  by_cases was:base+420≤n
  · exact WiderParity.finish size nd good reserve odd zmax last width was near prev
  by_cases e:(n-base)%2=1
  · let k:=(n-base-z)/2
    have made:=one List.mem_cons_self reserve (prev k (by dsimp [k];omega))
    exact (show base+2*k+z=n by dsimp [k];omega) ▸ made
  have even:(n-base)%2=0:=by omega
  by_cases inside:n≤base+2*a
  · have done:=prev ((n-base)/2) (by omega)
    obtain ⟨xs,xu,good,total⟩:=done
    exact ⟨xs,xu,fun v hv=>⟨(good v hv).1,by simp⟩,by omega⟩
  let totalEven:=ys.filter (fun v=>decide (v%2=0))
  let ev:=totalEven.filter (fun v=>decide (v≤366))
  let lastTwo:=totalEven.filter (fun v=>!decide (v≤366))
  let od:=ys.filter (fun v=>!decide (v%2=0))
  have counts:totalEven.length+od.length=ys.length:=by
    simpa [totalEven,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) ys).length_eq
  have cut:ev.length+lastTwo.length=totalEven.length:=by
    simpa [ev,lastTwo] using (List.filter_append_perm (fun v:Nat=>decide (v≤366)) totalEven).length_eq
  have lastIncl:lastTwo⊆[368,370]:=by
    intro v hv
    have m:v∈totalEven ∧ 366<v:=by simpa [lastTwo] using hv
    have f:v∈ys ∧ v%2=0:=by simpa [totalEven] using m.1
    have g:=good v f.1
    simp;omega
  have lastCount:=(List.filter_sublist.nodup (List.filter_sublist.nodup nd)).length_le_of_subset lastIncl
  change lastTwo.length≤2 at lastCount
  have ge (v) (hv:v∈ev):ok v ∧ v%2=0 ∧ 12≤v ∧ v<372:=by
    have m:=List.mem_filter.mp hv
    have f:v∈ys ∧ v%2=0:=by simpa [totalEven] using m.1
    have b:=good v f.1
    exact ⟨b.1,f.2,b.2⟩
  have sube:ev.Sublist ys:=List.filter_sublist.trans List.filter_sublist
  have go (v) (hv:v∈od):ok v ∧ 12≤v ∧ v<372 ∧ v%2=1:=by
    have f:v∈ys ∧ v%2≠0:=by simpa [od] using hv
    have b:=good v f.1;exact ⟨b.1,b.2.1,b.2.2,by omega⟩
  have odPool:od⊆z::ys:=fun _ h=>List.mem_cons_of_mem _ (List.mem_filter.mp h).1
  have extendPick (k:Nat) (how:k≤ev.length) (small:∀v∈ev,v≤360) (tar:n≤base+2*a+2*(6*k+triangle k)):Made ok [] n:=by
    let pick:=ev.take k
    have incl:pick.Sublist ys:=(List.take_sublist k ev).trans sube
    have pl:pick.length=k:=by simp [pick,List.length_take,Nat.min_eq_left how]
    have pn:=incl.nodup nd
    have vs (v) (hv:v∈pick):ok v ∧ v%2=0 ∧ 12≤v ∧ v<372:=ge v ((List.take_sublist k ev).subset hv)
    have pp:Prog ok pick base 2 a:=fun i hi=>forget (fun v hv=>List.mem_cons_of_mem _ (incl.subset hv)) (prev i hi)
    obtain ⟨w,eq,done⟩:=grow pick pn (by omega) (fun v hv=>⟨(vs v hv).1,(vs v hv).2.1,small v ((List.take_sublist k ev).subset hv)⟩) pp
    let vals:=pick.map (·/2)
    have vn:vals.Nodup:=List.pairwise_map.mpr (pn.imp_of_mem (by
      intro x y hx hy ne same;have fx:=vs x hx;have fy:=vs y hy;exact ne (by omega)))
    have wt:=distinct_weight (w:=6) vn (fun v hv=>by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;have b:=vs x hx;omega)
    have vv:vals.length=k:=by simpa [vals] using pl
    rw [vv] at wt
    have twice (xs:List Nat) (evens:∀v∈xs,v%2=0):2*(xs.map (·/2)).sum=xs.sum:=by
      induction xs with
      | nil=>rfl
      | cons x xs ih=>
        have e:=evens x (by simp);have h:=ih (fun y hy=>evens y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons,List.sum_cons,Nat.mul_add];omega
    have sm:2*vals.sum=pick.sum:=twice pick (fun v hv=>(vs v hv).2.1)
    exact (show base+2*((n-base)/2)=n by omega) ▸ done ((n-base)/2) (by omega)
  have single (v) (hv:v∈ev) (fits:n≤base+v+2*a):Made ok [] n:=by
    have s:=ge v hv
    have capV:v≤366:=of_decide_eq_true (List.mem_filter.mp hv).2
    have ready:base+v≤n:=by omega
    let i:=(n-base-v)/2
    have val:=one (List.mem_cons_of_mem z (sube.subset hv)) s.1 (prev i (by dsimp [i];omega))
    exact (show base+2*i+v=n by dsimp [i];omega) ▸ val
  by_cases large:∃v∈ev,56≤v
  · obtain ⟨v,hv,high⟩:=large;exact single v hv (by omega)
  by_cases four:4≤ev.length
  · exact extendPick 4 four (fun w hw=>by have s:¬56≤w:=fun o=>large ⟨w,hw,o⟩;omega)
      (by change n≤base+2*a+60;omega)
  have os:80≤od.length:=by omega
  by_cases cheap:2≤(od.filter (fun v=>decide (v≤183))).length
  · exact CheapOddAnchors.pairs (od:=od) (cut:=183) (List.filter_sublist.nodup nd) (by omega) go odPool cheap width (by omega) even (by omega) prev
  let high:=od.filter (fun v=>!decide (v≤183))
  have sizes:(od.filter (fun v=>decide (v≤183))).length+high.length=od.length:=by
    simpa [high] using (List.filter_append_perm (fun v:Nat=>decide (v≤183)) od).length_eq
  have sub:high⊆od:=List.filter_sublist.subset
  have dom:high⊆CheapOddSingleton.sites:=by
    intro v hv
    have m:v∈od ∧ 183<v:=by simpa [high] using hv
    have g:=go v m.1
    exact CheapOddSingleton.in_sites (by omega) (by omega) g.2.2.2
  obtain ⟨xs,ux,part,total⟩:=CheapOddSingleton.dense high (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) dom (by omega) n (by omega) ceiling
  exact ⟨xs,ux,fun v hv=>⟨(go v (sub (part hv))).1,by simp⟩,total⟩
end TargetSums.FreeGrid.Grid.WideReserveParity
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
namespace TargetSums.FreeGrid.Grid.WideReserveTwo
open PackedPairs SiteCharges ReservePrice
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
private theorem trace_join {origin middle tail : List Nat} {i j s t u : Nat}
    (one:Trace origin middle i s t) (two:Trace middle tail j t u):Trace origin tail (i+j) s u:=by
  obtain ⟨a,al,asum,an,ain⟩:=one
  obtain ⟨b,bl,bsum,bn,bin⟩:=two
  refine ⟨a++b,by simp [al,bl],by simp only [List.sum_append];omega,?_,?_⟩
  · rw [List.append_assoc]
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp an).1,bn,
      fun x hx y hy=>(List.nodup_append.mp an).2.2 _ hx _ (bin hy)⟩
  · rw [List.append_assoc]
    intro x hx
    rcases List.mem_append.mp hx with a0|b0
    · exact ain (List.mem_append_left _ a0)
    · exact ain (List.mem_append_right _ (bin b0))
theorem represented (n:Nat) (lo:5922≤n) (hi:n≤6442) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372)
    (no:¬ShortEdges.Edges 1 all) (z x y:Nat) (lowReserve:z≤333) (odd:z%2=1) (un:[z,x,x+2,y,y+2].Nodup) (inside:[z,x,x+2,y,y+2]⊆all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let ok:=fun v=>v∈all
  let free:=fun v=>ok v ∧ v≠z
  obtain ⟨pool,perm,prog,_,_⟩:=OddStarter.program (ok:=ok) all nd (fun _ h=>h) z x y un inside
  have zp:=inside (by simp : z∈[z,x,x+2,y,y+2])
  have zmax: z<372:=(bounds z zp).2
  have xc:=(bounds (x+2) (inside (by simp))).2
  have yc:=(bounds (y+2) (inside (by simp))).2
  have ne:x≠y:=by intro eq;subst y;simp at un
  have price:x+y≤737:=by omega
  have pu:pool⊆all:=fun v hv=>perm.symm.subset (List.mem_append_right _ hv)
  have full:=perm.nodup_iff.mp nd
  have pn:pool.Nodup:=(List.nodup_append.mp full).2.1
  have fr:Frame free 1 pool:=by
    refine ⟨pn,?_,?_⟩
    · intro v hv
      refine ⟨pu hv,?_⟩
      intro eq;exact (List.nodup_append.mp full).2.2 z (by simp) v hv eq.symm
    · intro v hv;change 12≤v ∧ v<372;exact bounds v (pu hv)
  have counts:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at counts
  have slots:H-2*Seeds≤pool.length+1:=by change 116≤pool.length+1;omega
  have okPrefix:stepTrip 2 firstRoute 2 1=true:=by decide +kernel
  obtain ⟨mid,old,fmid,midLen,oldLo,_,account,pgMid,traceMid⟩:=
    SiteCharges.every_path (by decide:0<2) firstRoute 2 1 okPrefix fr (fun _ _=>Or.inl rfl) slots prog
  have sizePrefix:firstRoute.length=15:=by decide
  rw [sizePrefix] at midLen oldLo traceMid
  have widthPrefix:endWidth firstRoute 2=182:=by decide +kernel
  rw [widthPrefix] at pgMid
  have edgeX:=SiteCharges.bound_pair q (lo:=12) (cap:=369) (gap:=2)
    (bounds x (inside (by simp))).1 (show x≤369 by omega) (Nat.le_refl (x+2))
  have edgeY:=SiteCharges.bound_pair q (lo:=12) (cap:=369) (gap:=2)
    (bounds y (inside (by simp))).1 (show y≤369 by omega) (Nat.le_refl (y+2))
  have seed:4*(x+y)+value q z≤2*SiteCharges.fee q 12 369 2+mass q [z,x,x+2,y,y+2]:=by
    simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  have limited:=SeparatedPrices.bound nd no 372 (fun v hv=>(bounds v hv).2) q
  have divided:=SiteCharges.perm_mass q perm
  change mass q all=mass q ([z,x,x+2,y,y+2]++pool) at divided
  have addMass:mass q ([z,x,x+2,y,y+2]++pool)=mass q [z,x,x+2,y,y+2]+mass q pool:=by
    change (([z,x,x+2,y,y+2]++pool).map (value q)).sum=([z,x,x+2,y,y+2].map (value q)).sum+(pool.map (value q)).sum
    rw [List.map_append,List.sum_append]
  have acct:=account q
  have fullCost:=budget
  have upperOld:old≤5589:=by omega
  let lastRoute:List (Nat×Nat):=[(42,360)]
  have lastOk:cutTrip 2 lastRoute 182 31=true:=by decide +kernel
  obtain ⟨ys,top,fy,lastLen,bot,pg,ready,traceLast,earlyLast,highs,hnd,hsub,hnum,fees⟩:=
    LookbackPath.run (by decide:0<2) 400 lastRoute 182 31 lastOk fmid (fun _ _=>Or.inl rfl) (by omega) pgMid
  have lastSize:lastRoute.length=1:=rfl
  rw [lastSize] at lastLen traceLast bot
  have trace:=trace_join traceMid traceLast
  obtain ⟨base,t,shift,early,last,pre⟩:=earlyLast (by decide)
  have lastPrice:LookbackPath.lastPrice 2 lastRoute 182 31=287:=by decide +kernel
  have prevPrice:LookbackPath.prefixPrice 2 lastRoute 182 31=0:=rfl
  have prevWidth:LookbackPath.prefixWidth lastRoute 182=182:=rfl
  have finalWidth:endWidth lastRoute 182=224:=rfl
  rw [lastPrice] at last
  rw [prevPrice] at early
  rw [prevWidth] at pre
  rw [finalWidth] at pg ready
  have stockSize:83≤ys.length:=by omega
  have info (v) (mem:v∈ys):ok v ∧ 12≤v ∧ v<372:=⟨(fy.good v mem).1,bounds v (fy.good v mem).1⟩
  have protect {ls:List Nat} {b len:Nat} (q:Prog free ls b 2 len):Prog ok (z::ls) b 2 len:=by
    intro i hi
    obtain ⟨l,nu,valid,sum⟩:=q i hi
    refine ⟨l,nu,fun v hv=>⟨(valid v hv).1.1,?_⟩,sum⟩
    intro hz;exact (List.mem_cons.mp hz).elim (valid v hv).1.2 (valid v hv).2
  have made:Made ok [] n:=by
    by_cases near:n≤old+287+z
    · have stockMid:85≤mid.length:=by omega
      have infoMid (v) (hv:v∈mid):ok v ∧ 12≤v ∧ v<372:=⟨(fmid.good v hv).1,bounds v (fmid.good v hv).1⟩
      exact WideReserveParity.finish (x:=287) (a:=182) stockMid fmid.nodup infoMid zp odd zmax (by decide) (by decide)
        upperOld lowReserve lo hi near (protect pgMid)
    obtain ⟨rr,width,rsub,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=372) (by decide:0<2) fy.nodup
      (fun v hv=>⟨fy.good v hv,by have h:=info v hv;omega⟩) ready pg
    have noc:z∉rr:=fun m=>(fy.good z (rsub m)).2 rfl
    have clean:([z]++rr).Nodup:=List.nodup_cons.mpr ⟨noc,rnd⟩
    have covers:Harvest.Covers 2 z [z]:=by
      have unit:UnitResidue 2 1:=Nine.unit_kind 1 (by decide)
      have t:=Harvest.covers_same (d:=2) (r:=1) (res:=[z]) unit rfl (by simpa using odd)
      simpa using t
    have inter:=Harvest.continuous_one_less (by decide:1<2) clean covers (by simpa using zp:∀v∈[z],ok v) (protect saturated)
    have whole:=absorb (cap:=372) (by omega:top+z-1+372≤top+2*width) rnd
      (fun v hv=>⟨(info v (rsub hv)).1,by have h:=info v (rsub hv);omega⟩) inter
    obtain ⟨saved,sl,sm,unique,src⟩:=trace
    change saved.length=16 at sl
    let both:=saved++ys
    have lb:=distinct_weight (w:=12) unique (fun v hv=>(bounds v (pu (src hv))).1)
    have lenBoth:(saved++ys).length≥99:=by simp only [List.length_append];omega
    have tri:=triangle_mono lenBoth
    change 4851≤triangle (saved++ys).length at tri
    rw [List.sum_append] at lb
    apply whole n (by omega)
    omega
  obtain ⟨sel,unique,part,sm⟩:=made
  exact ⟨sel,unique,fun v hv=>(part v hv).1,sm⟩
end TargetSums.FreeGrid.Grid.WideReserveTwo
namespace TargetSums.FreeGrid.Grid.WideReserveTwo
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
theorem color_case (n:Nat) (lo:5922≤n) (hi:n≤6442) (c:Nat→Fin 3) (k:Fin 3)
    (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (sites:∀v∈all,12≤v ∧ v<372 ∧ c v=k)
    (no:¬ShortEdges.Edges 1 all) (x y:Nat) (un:[x,x+2,y,y+2].Nodup) (inside:[x,x+2,y,y+2]⊆all):Represented n c:=by
  classical
  obtain ⟨rest,split⟩:=extract un inside
  have full:=split.nodup_iff.mp nd
  have sub:rest⊆all:=fun v hv=>split.symm.subset (List.mem_append_right _ hv)
  by_cases odd:∃z∈rest,z%2=1 ∧ z≤333
  · obtain ⟨z,hz,zp,small⟩:=odd
    have clean:(z::[x,x+2,y,y+2]).Nodup:=List.nodup_cons.mpr
      ⟨fun h=>(List.nodup_append.mp full).2.2 z h z hz rfl,un⟩
    obtain ⟨sel,unique,part,sm⟩:=represented n (by omega) hi all nd many
      (fun v hv=>⟨(sites v hv).1,(sites v hv).2.1⟩) no z x y small zp clean
      (fun v h=>(List.mem_cons.mp h).elim (fun e=>e ▸ sub hz) (fun h=>inside h))
    apply made_represents (k:=k)
    refine ⟨sel,unique,?_,sm⟩
    intro v hv;have a:=sites v (part hv)
    exact ⟨⟨by omega,by omega,a.2.2⟩,by simp⟩
  have count:=split.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  obtain ⟨ev,part,unique,en,par⟩:=ShiftColor.spareEven97 (List.nodup_append.mp full).2.1 (by omega) (fun v hv=>(sites v (sub hv)).2.1) odd
  exact ShiftColor.evenStockWide (by omega) hi unique en (fun v hv=>sites v (sub (part hv))) par
end TargetSums.FreeGrid.Grid.WideReserveTwo
namespace TargetSums.FreeGrid.Grid.SingletonColors
open TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
private theorem main_stock {n:Nat} (lo:5922≤n) (hi:n≤6442) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (nd:all.Nodup) (many:120≤all.length) (sites:Sites all c k):
    Represented n c ∨ (nonmultiples all).length≤2:=by
  have geo (v) (hv:v∈all):12≤v ∧ v<372:=⟨(sites v hv).1,(sites v hv).2.1⟩
  by_cases yes:Edges 1 all
  · exact Or.inl (lift (by omega) sites (SingletonCases.broad lo hi all nd many geo yes))
  by_cases two:Edges 2 all
  · obtain ⟨x,y,un,sub⟩:=two
    exact Or.inl (WideReserveTwo.color_case n (by omega) (by omega) c k all nd many sites yes x y un sub)
  obtain ⟨a,asub,al,one⟩:=erase 1 (by decide) all nd yes
  have no2:¬Edges 2 a:=by
    rintro ⟨x,y,un,mem⟩
    exact two ⟨x,y,un,fun _ h=>asub.subset (mem h)⟩
  obtain ⟨b,bs,bl,short⟩:=erase 2 (by decide) a (asub.nodup nd) no2
  have sub:b⊆all:=(bs.trans asub).subset
  have bd: b.Nodup:=(bs.trans asub).nodup nd
  by_cases few:(multiples b).length≤69
  · have oneB (v) (hv:v∈b):v+1∉b:=fun h=>one v (bs.subset hv) (bs.subset h)
    have blocks:=blocks_of_short oneB (Or.inl short)
    obtain ⟨u,v,x,y,hu,hv,clean,small,price⟩:=Rich118Residues.better bd (by omega) (fun v h=>geo v (sub h))
      blocks oneB (fun v h _=>short v h) few
    exact Or.inl (lift (by omega) sites (Rich118Third.broad (by omega) (by omega) all nd many geo yes two u v x y hu hv clean (fun _ h=>sub (small h)) price))
  · by_cases rich:3≤(nonmultiples all).length
    · exact Or.inl (bank (by omega) hi nd sites sub bd (by omega) rich)
    · exact Or.inr (by omega)
end TargetSums.FreeGrid.Grid.SingletonColors
namespace TargetSums
end TargetSums
theorem TargetSums.prime_range_5922_6441_large_class : TargetSums.prime_range_5922_6441_large_class.Statement := by
  intro n lower upper c k xs distinct enough sites
  exact TargetSums.FreeGrid.Grid.SingletonColors.main_stock lower (by omega) xs distinct enough sites

#print axioms TargetSums.prime_range_5922_6441_large_class
