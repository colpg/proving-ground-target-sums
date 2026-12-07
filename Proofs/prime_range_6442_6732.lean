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
def pickK (M a m:Nat):Nat :=
  ((List.range 12).find? (fun k=>decide (0<k ∧ 2*k≤m ∧ M≤a+k*(m-k)))).getD (m+1)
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
theorem stock_mass [Setting] [Policy] (p:Profile) {xs:List Nat} (nd:xs.Nodup) {M:Nat} (small:∀x∈xs,x<M):mass p xs≤mass p (List.range M):=by
  have inc:xs⊆List.range M:=fun x hx=>List.mem_range.mpr (small x hx)
  obtain ⟨rest,perm⟩:=extract nd inc
  have total:mass p (List.range M)=mass p xs+mass p rest:=by simpa [mass,List.sum_append] using perm_mass p perm
  omega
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
set_option maxHeartbeats 8500000
namespace TargetSums.FreeGrid.CardinalityEndpoint
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile value mass window ranked)
open RankedEndpoint (upperSum ranked_sum)
def paid (limit b1 b2:Nat) (q1 q2:Profile) (v m k:Nat):Nat:=
  min limit (min ((b1-window q1 v (m-k+1))/4) ((b2-window q2 v (m-k+1))/4))
def Stop (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  let k:=CardinalityJoin.pick M z m
  M≤z+m+1 ∨ M≤2*z+m+2 ∧ 0<k ∧ 2*k≤m ∧ M≤z+m+1+k*(m-1-k) ∧
    hi≤z+(m-k)*(z+2)+ramp k (m-k) ∧ ∀v:Fin M,z+k+1≤v.val→v.val+(m-k)<M→
    paid limit b1 b2 q1 q2 v.val m k+upperSum v.val k≤lo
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
        change paid limit b1 b2 q1 q2 v m j+upperSum v j≤lo at payment
        have massBound (q:Profile):window q v (m-j+1)≤mass q (x::xs):=by
          have h:=ranked q (x::xs) ord (j-1) inside
          have same:(x::xs).length-(j-1)=m-j+1:=by change m-(j-1)=m-j+1;omega
          rw [same] at h
          exact h
        have held:top≤paid limit b1 b2 q1 q2 v m j:=by
          have h1:=massBound q1
          have h2:=massBound q2
          exact Nat.le_min.mpr ⟨cheap,Nat.le_min.mpr ⟨by omega,by omega⟩⟩
        have firstSum:=(ranked_sum inc pos (show j≤m by omega))
        change (block f 0 j).sum≤upperSum v j at firstSum
        obtain ⟨l',nul,sites,left,right'⟩:=CardinalityJoin.dense_rank_window inc bb geometry room touch (n-top) (by omega) (by omega)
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
end TargetSums.FreeGrid.CardinalityEndpoint
set_option maxHeartbeats 8500000
namespace TargetSums.FreeGrid.ProfileEndpoint
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile value mass window ranked)
open RankedEndpoint (upperSum ranked_sum)
def paid (limit b1 b2:Nat) (q1 q2:Profile) (v m k:Nat):Nat:=
  min limit (min ((b1-window q1 v (m-k+1))/4) ((b2-window q2 v (m-k+1))/4))
def Stop (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  let k:=pickK M z m
  M≤z+m+1 ∨ M≤2*z+m+2 ∧ 0<k ∧ 2*k≤m ∧ M≤z+k*(m-k) ∧
    hi≤z+(m-k)*(z+2)+ramp k (m-k) ∧ ∀v:Fin M,z+k+1≤v.val→v.val+(m-k)<M→
    paid limit b1 b2 q1 q2 v.val m k+upperSum v.val k≤lo
instance (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Decidable (Stop M w a l limit b1 b2 q1 q2 lo hi):=by
  unfold Stop;infer_instance
end TargetSums.FreeGrid.ProfileEndpoint
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.D1Numbers6529
open PackedPairs Nine
section
def r119:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1,323),(1,303),(2,349),(3,360),(4,358),(5,350),(7,356),(10,360),(9,313),(9,306),(18,345),(18,329),(30,360),(29,359)]
      | 2=>[(1,326),(1,305),(1,294),(2,335),(3,350),(4,353),(5,348),(7,359),(9,341),(11,353),(15,357),(15,359),(22,359),(21,357),(21,359),(45,357),(45,359)]
      | _=>[(1,329),(1,308),(2,354),(2,322),(3,324),(4,354),(5,349),(6,340),(9,360),(9,336),(15,347),(15,349),(15,351),(30,354),(30,356),(30,358)]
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
namespace TargetSums.FreeGrid.Grid.ProfileNumbers
open PackedPairs SiteCharges
def budget [Setting] (q:Profile) (r:List (Nat×Nat)):Nat:=
  Seeds*fee q W (M-2) 1+fees q 1 r+mass q (List.range M)
def Route [Setting] [Policy] (r:List (Nat×Nat)) (q1 q2:Profile) (b1 b2 lo hi:Nat):Prop:=
  stepTrip 1 r Seeds 0=true ∧ hi≤guaranteed (Seeds+r.length+fiveRemaining 1 r.length)+endWidth r Seeds ∧
  topCost r.length (tripCost 1 r)≤lo ∧ budget q1 r≤b1 ∧ budget q2 r≤b2 ∧
  ProfileEndpoint.Stop M W (endWidth r Seeds) (fiveRemaining 1 r.length) (topCost r.length (tripCost 1 r)) b1 b2 q1 q2 lo hi
end TargetSums.FreeGrid.Grid.ProfileNumbers
set_option maxHeartbeats 6000000
namespace TargetSums.FreeGrid.Grid.CardinalityNumbers
open PackedPairs SiteCharges
abbrev budget [Setting] (q:Profile) (r:List (Nat×Nat)):Nat:=ProfileNumbers.budget q r
def Route [Setting] [Policy] (r:List (Nat×Nat)) (q1 q2:Profile) (b1 b2 lo hi:Nat):Prop:=
  stepTrip 1 r Seeds 0=true ∧ hi≤guaranteed (Seeds+r.length+fiveRemaining 1 r.length)+endWidth r Seeds ∧
  topCost r.length (tripCost 1 r)≤lo ∧ budget q1 r≤b1 ∧ budget q2 r≤b2 ∧
  CardinalityEndpoint.Stop M W (endWidth r Seeds) (fiveRemaining 1 r.length) (topCost r.length (tripCost 1 r)) b1 b2 q1 q2 lo hi
end TargetSums.FreeGrid.Grid.CardinalityNumbers
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.ProfileGapOne
open PackedPairs Nine
open SiteCharges (Profile)
def Starts [Setting] [Policy] (ok:Nat→Prop):Prop:=
  ∃(pool init seed:List Nat) (base:Nat),Frame ok 1 pool ∧ H-2*Seeds≤pool.length ∧
  Prog ok pool base 1 Seeds ∧ init.length=Seeds ∧ init.sum=base ∧ (init++pool).Nodup ∧
  (∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x) ∧ (seed++pool).Nodup ∧ (∀x∈seed++pool,x<M) ∧
  ∀q:Profile,4*base≤Seeds*SiteCharges.fee q W (M-2) 1+SiteCharges.mass q seed
end TargetSums.FreeGrid.Grid.ProfileGapOne
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace TargetSums.FreeGrid.Grid.CardinalityStarts
open PackedPairs Nine
open SiteCharges (Profile)
private theorem cover_mass [Setting] [Policy] {xs:List Nat} (nd:xs.Nodup)
    (bnd:∀x∈xs,W≤x ∧ permitted W x):guaranteed xs.length≤xs.sum:=by
  cases ww:broad
  · have weights:=Nine.allowed_mass nd (fun x hx=>⟨(bnd x hx).1,((bnd x hx).2).resolve_left (by rw [ww];decide)⟩)
    simpa [guaranteed,ww] using weights
  · simpa [guaranteed,ww] using distinct_weight (w:=W) nd (fun x hx=>(bnd x hx).1)
theorem from_route [cfg:Setting] [pol:Policy] {ok:Nat→Prop} {lo hi n:Nat} (lower:lo≤n) (upper:n≤hi)
    (sched:List (Nat×Nat)) {q1 q2:Profile} {b1 b2:Nat} (route:CardinalityNumbers.Route sched q1 q2 b1 b2 lo hi) (start:ProfileGapOne.Starts ok):Made ok [] n:=by
  obtain ⟨pool,init,seedBank,base,frame,slots,pg,ilen,isum,idup,ibounds,both,small,chargedSeed⟩:=start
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
  have rate (q:Profile):4*top+SiteCharges.mass q stock≤CardinalityNumbers.budget q sched:=by
    unfold CardinalityNumbers.budget ProfileNumbers.budget
    have e:=account q
    have seed:=chargedSeed q
    have total:=SiteCharges.stock_mass q both small
    have eq:SiteCharges.mass q (seedBank++pool)=SiteCharges.mass q seedBank+SiteCharges.mass q pool:=by simp [SiteCharges.mass,List.sum_append]
    have paid:=SiteCharges.mass_sub q take
    omega
  exact CardinalityEndpoint.finish stop up (Nat.le_trans up cheap) lower upper stock length (take.nodup fy.nodup) (Nat.le_trans (rate q1) cost1) (Nat.le_trans (rate q2) cost2) valid (by omega) prog
end TargetSums.FreeGrid.Grid.CardinalityStarts
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.ProfileNumbers.Checked119
open PackedPairs SiteCharges
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨119,false⟩
abbrev route:=D1Numbers6529.r119 1
def q1:Profile:=[(365, 2), (366, 2), (367, 2), (368, 2), (369, 2), (370, 2), (371, 2), (372, 2), (373, 2), (374, 2), (375, 2), (376, 2), (377, 2), (378, 2), (379, 2), (380, 2), (381, 2), (382, 2), (383, 2)]
private theorem f1_0: fee q1 24 382 1=1454:=by decide +kernel
private theorem f1_1: fee q1 24 345 1=1380:=by decide +kernel
private theorem f1_2: fee q1 24 325 1=1300:=by decide +kernel
private theorem f1_3: fee q1 24 370 2=1452:=by decide +kernel
private theorem f1_4: fee q1 24 380 3=1450:=by decide +kernel
private theorem f1_5: fee q1 24 377 4=1448:=by decide +kernel
private theorem f1_6: fee q1 24 368 5=1446:=by decide +kernel
private theorem f1_7: fee q1 24 372 7=1442:=by decide +kernel
private theorem f1_8: fee q1 24 373 10=1436:=by decide +kernel
private theorem f1_9: fee q1 24 327 9=1308:=by decide +kernel
private theorem f1_10: fee q1 24 320 9=1280:=by decide +kernel
private theorem f1_11: fee q1 24 350 18=1392:=by decide +kernel
private theorem f1_12: fee q1 24 334 18=1336:=by decide +kernel
private theorem f1_13: fee q1 24 353 30=1374:=by decide +kernel
private theorem f1_14: fee q1 24 353 29=1376:=by decide +kernel
private theorem m1:mass q1 (List.range 384)=380:=by decide +kernel
theorem budget1: budget q1 route=22708:=by
  change 2*fee q1 24 382 1+(fee q1 24 345 1+(fee q1 24 325 1+(fee q1 24 370 2+(fee q1 24 380 3+(fee q1 24 377 4+(fee q1 24 368 5+(fee q1 24 372 7+(fee q1 24 373 10+(fee q1 24 327 9+(fee q1 24 320 9+(fee q1 24 350 18+(fee q1 24 334 18+(fee q1 24 353 30+(fee q1 24 353 29+0))))))))))))))+mass q1 (List.range 384)=_
  rw [f1_0,f1_1,f1_2,f1_3,f1_4,f1_5,f1_6,f1_7,f1_8,f1_9,f1_10,f1_11,f1_12,f1_13,f1_14,m1]
def q2:Profile:=[(272, 4), (273, 112), (366, 2), (367, 2), (368, 2), (369, 2), (370, 2), (371, 2), (372, 2), (373, 2), (374, 2), (375, 2), (376, 2), (377, 2), (378, 2), (379, 2), (380, 2), (381, 2), (382, 2), (383, 2)]
private theorem f2_0: fee q2 24 382 1=1226:=by decide +kernel
private theorem f2_1: fee q2 24 345 1=1148:=by decide +kernel
private theorem f2_2: fee q2 24 325 1=1080:=by decide +kernel
private theorem f2_3: fee q2 24 370 2=1224:=by decide +kernel
private theorem f2_4: fee q2 24 380 3=1222:=by decide +kernel
private theorem f2_5: fee q2 24 377 4=1220:=by decide +kernel
private theorem f2_6: fee q2 24 368 5=1218:=by decide +kernel
private theorem f2_7: fee q2 24 372 7=1214:=by decide +kernel
private theorem f2_8: fee q2 24 373 10=1208:=by decide +kernel
private theorem f2_9: fee q2 24 327 9=1076:=by decide +kernel
private theorem f2_10: fee q2 24 320 9=1048:=by decide +kernel
private theorem f2_11: fee q2 24 350 18=1162:=by decide +kernel
private theorem f2_12: fee q2 24 334 18=1104:=by decide +kernel
private theorem f2_13: fee q2 24 353 30=1144:=by decide +kernel
private theorem f2_14: fee q2 24 353 29=1146:=by decide +kernel
private theorem m2:mass q2 (List.range 384)=13222:=by decide +kernel
theorem budget2: budget q2 route=31888:=by
  change 2*fee q2 24 382 1+(fee q2 24 345 1+(fee q2 24 325 1+(fee q2 24 370 2+(fee q2 24 380 3+(fee q2 24 377 4+(fee q2 24 368 5+(fee q2 24 372 7+(fee q2 24 373 10+(fee q2 24 327 9+(fee q2 24 320 9+(fee q2 24 350 18+(fee q2 24 334 18+(fee q2 24 353 30+(fee q2 24 353 29+0))))))))))))))+mass q2 (List.range 384)=_
  rw [f2_0,f2_1,f2_2,f2_3,f2_4,f2_5,f2_6,f2_7,f2_8,f2_9,f2_10,f2_11,f2_12,f2_13,f2_14,m2]
theorem prices:ProfileEndpoint.Stop 384 24 148 87 5712 22708 31888 q1 q2 6481 6529:=by decide +kernel
theorem checked:Route route q1 q2 22708 31888 6481 6529:=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,Nat.le_of_eq budget1,Nat.le_of_eq budget2,prices⟩
end TargetSums.FreeGrid.Grid.ProfileNumbers.Checked119
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.ProfileNumbers.Checked120
open PackedPairs SiteCharges
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
abbrev route:=D1Numbers6529.r120 1
def q1:Profile:=[(270, 4), (271, 122), (364, 2), (365, 2), (366, 2), (367, 2), (368, 2), (369, 2), (370, 2), (371, 2), (372, 2), (373, 2), (374, 2), (375, 2), (376, 2), (377, 2), (378, 4), (380, 2), (381, 2), (382, 4)]
private theorem f1_0: fee q1 24 382 1=1198:=by decide +kernel
private theorem f1_1: fee q1 24 349 1=1144:=by decide +kernel
private theorem f1_2: fee q1 24 331 1=1072:=by decide +kernel
private theorem f1_3: fee q1 24 370 2=1196:=by decide +kernel
private theorem f1_4: fee q1 24 379 3=1194:=by decide +kernel
private theorem f1_5: fee q1 24 376 4=1192:=by decide +kernel
private theorem f1_6: fee q1 24 314 2=1068:=by decide +kernel
private theorem f1_7: fee q1 24 376 6=1188:=by decide +kernel
private theorem f1_8: fee q1 24 370 8=1184:=by decide +kernel
private theorem f1_9: fee q1 24 372 11=1178:=by decide +kernel
private theorem f1_10: fee q1 24 364 13=1174:=by decide +kernel
private theorem f1_11: fee q1 24 340 13=1108:=by decide +kernel
private theorem f1_12: fee q1 24 359 23=1144:=by decide +kernel
private theorem f1_13: fee q1 24 352 30=1116:=by decide +kernel
private theorem f1_14: fee q1 24 350 28=1116:=by decide +kernel
private theorem m1:mass q1 (List.range 384)=14666:=by decide +kernel
theorem budget1: budget q1 route=33136:=by
  change 2*fee q1 24 382 1+(fee q1 24 349 1+(fee q1 24 331 1+(fee q1 24 370 2+(fee q1 24 379 3+(fee q1 24 376 4+(fee q1 24 314 2+(fee q1 24 376 6+(fee q1 24 370 8+(fee q1 24 372 11+(fee q1 24 364 13+(fee q1 24 340 13+(fee q1 24 359 23+(fee q1 24 352 30+(fee q1 24 350 28+0))))))))))))))+mass q1 (List.range 384)=_
  rw [f1_0,f1_1,f1_2,f1_3,f1_4,f1_5,f1_6,f1_7,f1_8,f1_9,f1_10,f1_11,f1_12,f1_13,f1_14,m1]
def q2:Profile:=[(364, 2), (365, 2), (366, 2), (367, 2), (368, 2), (369, 2), (370, 2), (371, 2), (372, 2), (373, 2), (374, 2), (375, 2), (376, 2), (377, 2), (378, 2), (379, 2), (380, 2), (381, 2), (382, 4)]
private theorem f2_0: fee q2 24 382 1=1450:=by decide +kernel
private theorem f2_1: fee q2 24 349 1=1396:=by decide +kernel
private theorem f2_2: fee q2 24 331 1=1324:=by decide +kernel
private theorem f2_3: fee q2 24 370 2=1448:=by decide +kernel
private theorem f2_4: fee q2 24 379 3=1446:=by decide +kernel
private theorem f2_5: fee q2 24 376 4=1444:=by decide +kernel
private theorem f2_6: fee q2 24 314 2=1256:=by decide +kernel
private theorem f2_7: fee q2 24 376 6=1440:=by decide +kernel
private theorem f2_8: fee q2 24 370 8=1436:=by decide +kernel
private theorem f2_9: fee q2 24 372 11=1430:=by decide +kernel
private theorem f2_10: fee q2 24 364 13=1426:=by decide +kernel
private theorem f2_11: fee q2 24 340 13=1360:=by decide +kernel
private theorem f2_12: fee q2 24 359 23=1396:=by decide +kernel
private theorem f2_13: fee q2 24 352 30=1368:=by decide +kernel
private theorem f2_14: fee q2 24 350 28=1370:=by decide +kernel
private theorem m2:mass q2 (List.range 384)=422:=by decide +kernel
theorem budget2: budget q2 route=22862:=by
  change 2*fee q2 24 382 1+(fee q2 24 349 1+(fee q2 24 331 1+(fee q2 24 370 2+(fee q2 24 379 3+(fee q2 24 376 4+(fee q2 24 314 2+(fee q2 24 376 6+(fee q2 24 370 8+(fee q2 24 372 11+(fee q2 24 364 13+(fee q2 24 340 13+(fee q2 24 359 23+(fee q2 24 352 30+(fee q2 24 350 28+0))))))))))))))+mass q2 (List.range 384)=_
  rw [f2_0,f2_1,f2_2,f2_3,f2_4,f2_5,f2_6,f2_7,f2_8,f2_9,f2_10,f2_11,f2_12,f2_13,f2_14,m2]
theorem prices:ProfileEndpoint.Stop 384 24 147 88 5767 33136 22862 q1 q2 6516 6529:=by decide +kernel
theorem checked:Route route q1 q2 33136 22862 6516 6529:=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,Nat.le_of_eq budget1,Nat.le_of_eq budget2,prices⟩
end TargetSums.FreeGrid.Grid.ProfileNumbers.Checked120
set_option maxHeartbeats 8500000
namespace TargetSums.FreeGrid.Grid.ParityLookback
open PackedPairs
private theorem extend_first {ok:Nat→Prop} {x a b:Nat} {xs:List Nat}
    (nd:(x::xs).Nodup) (good:ok x) (par:x%2=0) (cheap:x/2≤a+1)
    (prog:Prog ok (x::xs) b 2 a):Prog ok xs b 2 (a+x/2):=by
  have un:([x]++xs).Nodup:=nd
  have allowed:∀v∈[x],ok v:=by simpa using good
  intro i hi
  by_cases low:i≤a
  · have h:=add_selected (prog i low) un (List.nil_sublist [x]) allowed
    simpa using h
  · have h:=add_selected (prog (i-x/2) (by omega)) un (List.Sublist.refl [x]) allowed
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
    exact (show b+2*(i-x/2)+x=b+2*i by omega) ▸ h
private theorem extend_rest {ok:Nat→Prop} {b:Nat} (xs:List Nat) (un:xs.Nodup)
    (bounds:∀x∈xs,ok x ∧ x%2=0 ∧ x<384) (a:Nat) (high:191≤a)
    (pr:Prog ok xs b 2 a):∃s,2*s=2*a+xs.sum ∧ Prog ok [] b 2 s:=by
  induction xs generalizing a with
  | nil=>exact ⟨a,by simp,pr⟩
  | cons x xs ih=>
    have h:=bounds x List.mem_cons_self
    obtain ⟨s,eq,ready⟩:=ih (List.nodup_cons.mp un).2 (fun x hx=>bounds x (List.mem_cons_of_mem _ hx)) (a+x/2) (by omega) (extend_first un h.1 h.2.1 (by omega) pr)
    exact ⟨s,by simp only [List.sum_cons];omega,ready⟩
theorem twelve {ok:Nat→Prop} {a b:Nat} {xs:List Nat} (un:xs.Nodup) (size:12=xs.length)
    (bounds:∀x∈xs,ok x ∧ x%2=0 ∧ 24≤x ∧ x<384) (enough:180≤a)
    (pr:Prog ok xs b 2 a):∃s,2*a+354≤2*s ∧ Prog ok [] b 2 s:=by
  letI : Setting := ⟨20,2,2,0,by decide,by decide⟩
  have existsSmall:∃x∈xs,x≤360:=by
    apply Classical.byContradiction;intro no
    let high:=(List.range 384).filter (fun x=>decide (x%2=0 ∧ 360<x))
    have card:high.length=11:=by decide +kernel
    have incl:xs⊆high:=by
      intro x hx
      have z:=bounds x hx
      have large:360<x:=by apply Nat.lt_of_not_ge;intro le;exact no ⟨x,hx,le⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr z.2.2.2,decide_eq_true ⟨z.2.1,large⟩⟩
    have lim:=un.length_le_of_subset incl
    omega
  obtain ⟨x,hx,small⟩:=existsSmall
  have singleton:[x]⊆xs:=by simpa using hx
  obtain ⟨rest,perm⟩:=extract (by simp : [x].Nodup) singleton
  have full:(x::rest).Perm xs:=perm.symm
  have nd:=full.nodup_iff.mpr un
  have loc:=bounds x hx
  have first:Prog ok (x::rest) b 2 a:=fun i hi=>made_perm perm (pr i hi)
  have after:=extend_first nd loc.1 loc.2.1 (by omega) first
  obtain ⟨s,width,done⟩:=extend_rest rest (List.nodup_cons.mp nd).2
    (fun y hy=>by
      have v:=bounds y (full.subset (List.mem_cons_of_mem _ hy))
      exact ⟨v.1,v.2.1,v.2.2.2⟩) (a+x/2) (by omega) after
  have total:=full.sum_nat
  have wt:=distinct_weight (w:=24) un (fun y hy=>(bounds y hy).2.2.1)
  rw [←size] at wt
  change 354≤xs.sum at wt
  simp only [List.sum_cons] at total
  exact ⟨s,by omega,done⟩
end TargetSums.FreeGrid.Grid.ParityLookback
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
namespace TargetSums.FreeGrid.Grid.AnyConsecutive
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
theorem starts [pol:Policy] (all:List Nat) (nd:all.Nodup) (many:H≤all.length)
    (bounds:∀v∈all,24≤v ∧ v<384 ∧ permitted W v) (x y:Nat)
    (un:[x,x+1,y,y+1].Nodup) (inside:[x,x+1,y,y+1]⊆all):
    ProfileGapOne.Starts (fun v=>v∈all):=by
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
    change 24≤v ∧ v<384
    exact ⟨(bounds v (sub hv)).1,(bounds v (sub hv)).2.1⟩
  have count:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  have produce (xs:List Nat) (h:xs.Sublist seed):Made (fun v=>v∈all) pool xs.sum:=by
    refine ⟨xs,h.nodup un,?_,rfl⟩
    intro v hv
    exact ⟨inside (h.subset hv),fun hp=>(List.nodup_append.mp full).2.2 _ (h.subset hv) _ hp rfl⟩
  have small:∀v∈seed++pool,v<384:=fun v hv=>(bounds v (perm.symm.subset hv)).2.1
  have gg:Prog (fun v=>v∈all) pool (x+y) 1 2:=by
    intro i hi
    have cases:i=0∨i=1∨i=2:=by omega
    rcases cases with rfl|rfl|rfl
    · simpa using produce _ first
    · have e:[x+1,y].sum=x+y+1*1:=by simp;omega
      rw [←e];exact produce _ second
    · have e:[x+1,y+1].sum=x+y+1*2:=by simp;omega
      rw [←e];exact produce _ third
  refine ⟨pool,[x,y],seed,x+y,fg,?_,gg,rfl,by simp,(first.append_right _).nodup full,?_,full,small,?_⟩
  · change H-2*2≤pool.length;omega
  · intro v hv
    exact bounds v (perm.symm.subset ((first.append_right _).subset hv))
  · intro q
    have xp:=bounds x (inside (by simp))
    have xq:=bounds (x+1) (inside (by simp))
    have yp:=bounds y (inside (by simp))
    have yq:=bounds (y+1) (inside (by simp))
    have xa:=SiteCharges.bound_pair q (lo:=24) (cap:=382) (gap:=1) xp.1 (by omega) (Nat.le_refl (x+1))
    have ya:=SiteCharges.bound_pair q (lo:=24) (cap:=382) (gap:=1) yp.1 (by omega) (Nat.le_refl (y+1))
    change 4*(x+y)≤2*SiteCharges.fee q 24 382 1+SiteCharges.mass q [x,x+1,y,y+1]
    simp only [SiteCharges.mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
end TargetSums.FreeGrid.Grid.AnyConsecutive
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
theorem small_three {xs:List Nat} (nd:xs.Nodup) (many:117≤xs.length)
    (bounds:∀v∈xs,24≤v ∧ v<384) (blocks:BlockUnique xs)
    (one:∀v∈xs,v+1∉xs) (two:∀v∈xs,v+2<84→v+2∉xs):
    Edges 3 (xs.filter (fun v=>decide (v<84))):=by
  classical
  let low:=xs.filter (fun v=>decide (v<84))
  let high:=xs.filter (fun v=>!decide (v<84))
  have total:low.length+high.length=xs.length:=by
    simpa [low,high] using (List.filter_append_perm (fun v:Nat=>decide (v<84)) xs).length_eq
  have big (v) (hv:v∈high):v∈xs ∧ 84≤v:=by simpa [high] using hv
  have highSize:high.length≤100:=count_blocks (List.filter_sublist.nodup nd) (·/3) 28 100
    (fun v hv=>by have a:=big v hv;have b:=bounds v a.1;omega)
    (fun x hx y hy=>blocks x (big x hx).1 y (big y hy).1)
  apply Classical.byContradiction;intro no
  obtain ⟨core,sub,room,three⟩:=erase 3 (by decide) low (List.filter_sublist.nodup nd) no
  have get (v) (hv:v∈core):v∈xs ∧ v<84:=by simpa [low] using sub.subset hv
  have inject (x) (hx:x∈core) (y) (hy:y∈core) (same:x/4=y/4):x=y:=by
    apply Classical.byContradiction;intro ne
    have drop (v w:Nat) (hv:v∈core) (hw:w∈core) (h:v<w ∧ w<v+4):False:=by
      have v0:=get v hv;have w0:=get w hw
      rcases (show w=v+1 ∨ w=v+2 ∨ w=v+3 by omega) with e|e|e
      · subst w;exact one v v0.1 w0.1
      · subst w;exact two v v0.1 w0.2 w0.1
      · subst w;exact three v hv hw
    exact (equal_or_close ne same (by decide:0<4)).elim (drop x y hx hy) (drop y x hy hx)
  have size:core.length≤15:=count_blocks (sub.nodup (List.filter_sublist.nodup nd)) (·/4) 6 15
    (fun v hv=>by have a:=get v hv;have b:=bounds v a.1;omega) inject
  omega
end TargetSums.FreeGrid.Grid.ShortEdges
set_option maxHeartbeats 11000000
set_option maxRecDepth 25000
namespace TargetSums.FreeGrid.Grid.ThirdPrice6563
open PackedPairs Nine
def route:List (Nat×Nat):=[(1,329),(1,308),(2,354),(2,322),(3,324),(4,354),(5,349),(6,340),(9,360),(9,336),(15,347),(15,349),(15,351),(30,354),(30,356),(30,358)]
end TargetSums.FreeGrid.Grid.ThirdPrice6563
namespace TargetSums.FreeGrid.Grid.SmallThird
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
def broadRoute:List (Nat×Nat):=[(1,331),(1,312),(2,353),(1,292),(3,354),(4,353),(4,331),(6,351),(8,359),(10,355),(10,357),(15,359),(14,355),(14,357),(28,359),(27,358),(27,360)]
theorem cover (u v:Nat) (hu:u%3≠0) (hv:v%3≠0):Harvest.Covers 3 (u+v) [u,v]:=by
  by_cases same:u%3=v%3
  · have f:u%3=1 ∨ u%3=2:=by omega
    rcases f with h|h
    · have unit:UnitResidue 3 1:=Nine.unit_kind 2 (by decide)
      simpa using Harvest.covers_same (res:=[u,v]) unit rfl (by simp [h,←same])
    · have unit:UnitResidue 3 2:=Nine.unit_kind 3 (by decide)
      simpa using Harvest.covers_same (res:=[u,v]) unit rfl (by simp [h,←same])
  · exact Harvest.covers_mixed (by omega) (by omega) hu hv same
theorem from_route [pol:Policy] {n:Nat} (hi:n≤6800) (all:List Nat) (nd:all.Nodup)
    (many:H≤all.length) (stock:119≤H) (bounds:∀v∈all,24≤v ∧ v<384 ∧ permitted W v)
    (u v x y:Nat) (hu:u%3≠0) (hv:v%3≠0)
    (un:[u,v,x,x+3,y,y+3].Nodup) (inside:[u,v,x,x+3,y,y+3]⊆all)
    (rs:List (Nat×Nat)) (rules:cutTrip 3 rs 2 2=true)
    (cost:x+y+u+v+OmittedCover.otherCost 400 3 rs 2 2≤n+1)
    (nomark:OmittedCover.marked 400 rs=0) (lenR:rs.length≤17):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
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
    · intro w hp;change 24≤w ∧ w<384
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
  have slots:H-2*Seeds≤pool.length+2:=by change H-4≤pool.length+2;omega
  obtain ⟨ys,top,fy,len,_,pg,ready,trace,hh,_,_,hnum,fees⟩:=
    OmittedCover.marked_run (by decide:0<3) 400 rs 2 2 rules fr
      (fun w hp=>(bounds w (psub hp)).2.2) slots gg
  obtain ⟨saved,slen,ssum,sdup,sub⟩:=trace
  have no:hh=[]:=List.length_eq_zero_iff.mp (hnum.trans nomark)
  simp only [no,List.sum_nil,Nat.add_zero] at fees
  have bounded (w) (hw:w∈ys):free w ∧ 3*3≤w ∧ w<384:=by
    have z:=bounds w (fy.good w hw).1;exact ⟨fy.good w hw,by omega,z.2.1⟩
  obtain ⟨rr,width,part,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=384) (by decide:0<3) fy.nodup bounded ready pg
  have together:(res++rr).Nodup:=List.nodup_append.mpr ⟨left.1,rnd,fun a ha b hb e=>(fy.good b (part hb)).2 (e ▸ ha)⟩
  have protect:Prog ok (res++rr) top 3 width:=by
    intro i hi
    obtain ⟨xs,un,g,total⟩:=saturated i hi
    exact ⟨xs,un,fun w hw=>⟨(g w hw).1.1,fun hz=>(List.mem_append.mp hz).elim (g w hw).1.2 (g w hw).2⟩,total⟩
  have inter:=Harvest.continuous_one_less (by decide:1<3) together (cover u v hu hv)
    (fun w hw=>inside (List.mem_append_left seed hw)) protect
  have uc:=(bounds u (inside (by simp))).2.1
  have vc:=(bounds v (inside (by simp))).2.1
  have whole:=absorb (show top+(u+v)-1+384≤top+3*width by omega) rnd
    (fun w hw=>⟨(fy.good w (part hw)).1,by have z:=bounded w (part hw);omega⟩) inter
  have size:96≤(saved++ys).length:=by simp only [List.length_append];omega
  have mass:=distinct_weight (w:=24) sdup (fun w hw=>(bounds w (psub (sub hw))).1)
  have tri:=triangle_mono size
  change 4560≤triangle (saved++ys).length at tri
  rw [List.sum_append] at mass
  have weight:=Nat.mul_le_mul_right 24 size
  obtain ⟨xs,un,valid,sm⟩:=whole n (by omega) (by omega)
  exact ⟨xs,un,fun _ hw=>(valid _ hw).1,sm⟩
theorem broad {n:Nat} (lo:6440≤n) (hi:n≤6800) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,24≤v ∧ v<384) (u v x y:Nat) (a:u%3≠0) (b:v%3≠0)
    (un:[u,v,x,x+3,y,y+3].Nodup) (part:[u,v,x,x+3,y,y+3]⊆all) (budget:x+y+u+v≤674):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  letI : Policy:=⟨120,true⟩
  have cash:OmittedCover.otherCost 400 3 broadRoute 2 2≤5762:=by decide +kernel
  exact from_route hi all nd many (by decide) (fun w hw=>⟨(geo w hw).1,(geo w hw).2,Or.inl rfl⟩) u v x y a b un part broadRoute (by decide +kernel) (by omega) (by decide) (by decide)
theorem narrow {n:Nat} (lo:6010≤n) (hi:n≤6800) (all:List Nat) (nd:all.Nodup) (many:119≤all.length)
    (geo:∀v∈all,24≤v ∧ v<384 ∧ v%9≠6) (u v x y:Nat) (a:u%3≠0) (b:v%3≠0)
    (un:[u,v,x,x+3,y,y+3].Nodup) (part:[u,v,x,x+3,y,y+3]⊆all) (budget:x+y+u+v≤674):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  letI : Policy:=⟨119,false⟩
  have cash:OmittedCover.otherCost 400 3 ThirdPrice6563.route 2 2≤5328:=by decide +kernel
  have eligible (w) (hw:w∈all):permitted W w:=by right;change 0<(w-24)%9;have e:=geo w hw;omega
  exact from_route hi all nd many (by decide) (fun w hw=>⟨(geo w hw).1,(geo w hw).2.1,eligible w hw⟩) u v x y a b un part ThirdPrice6563.route (by decide +kernel) (by omega) (by decide) (by decide)
end TargetSums.FreeGrid.Grid.SmallThird
namespace TargetSums.FreeGrid.Grid.ShortEdges
open PackedPairs
theorem partition (xs:List Nat) (p:Nat→Bool):
    (xs.filter p).length+(xs.filter (fun x=>!p x)).length=xs.length:=by
  simpa using (List.filter_append_perm p xs).length_eq
def nonmultiples (xs:List Nat):=xs.filter (fun v=>decide (v%3≠0))
def multiples (xs:List Nat):=xs.filter (fun v=>decide (v%3=0))
theorem cheap {xs:List Nat} (nd:xs.Nodup) (many:117≤xs.length) (bounds:∀v∈xs,24≤v ∧ v<384)
    (blocks:BlockUnique xs) (few:(multiples xs).length≤66) (seed:List Nat) (slen:seed.length=4):
    ∃u v:Nat,u∈xs ∧ v∈xs ∧ u%3≠0 ∧ v%3≠0 ∧ u<258 ∧ v<258 ∧ u≠v ∧ u∉seed ∧ v∉seed:=by
  let lo:=xs.filter (fun v=>decide (v<258))
  let hi:=xs.filter (fun v=>!decide (v<258))
  have split:lo.length+hi.length=xs.length:=partition ..
  have big (v) (hv:v∈hi):v∈xs ∧ 258≤v:=by simpa [hi] using hv
  have hsize:hi.length≤42:=count_blocks (List.filter_sublist.nodup nd) (·/3) 86 42
    (fun v hv=>by have a:=big v hv;have b:=bounds v a.1;omega)
    (fun x hx y hy=>blocks x (big x hx).1 y (big y hy).1)
  have low (v) (hv:v∈lo):v∈xs ∧ v<258:=by simpa [lo] using hv
  let z:=lo.filter (fun v=>decide (v%3=0))
  let us:=lo.filter (fun v=>!decide (v%3=0))
  have split2:z.length+us.length=lo.length:=partition ..
  have zu:z.Nodup:=List.filter_sublist.nodup (List.filter_sublist.nodup nd)
  have sub:z⊆multiples xs:=by
    intro v hv
    have h:=List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨(low _ h.1).1,h.2⟩
  have bound:=zu.length_le_of_subset sub
  let used:=us.filter (fun v=>decide (v∈seed))
  let rest:=us.filter (fun v=>!decide (v∈seed))
  have split3:used.length+rest.length=us.length:=partition ..
  have unique:us.Nodup:=List.filter_sublist.nodup (List.filter_sublist.nodup nd)
  have pay:used.length≤seed.length:=(List.filter_sublist.nodup unique).length_le_of_subset
    (fun _ hv=>of_decide_eq_true (List.mem_filter.mp hv).2)
  have rn:rest.Nodup:=List.filter_sublist.nodup unique
  have valid (v) (hv:v∈rest):v∈xs ∧ v%3≠0 ∧ v<258 ∧ v∉seed:=by
    have r:v∈us ∧ v∉seed:=by simpa [rest] using hv
    have t:v∈lo ∧ v%3≠0:=by simpa [us] using r.1
    have e:=low v t.1
    exact ⟨e.1,t.2,e.2,r.2⟩
  have enough:2≤rest.length:=by omega
  match rest with
  | u::v::tail=>
    have f:=valid u (by simp)
    have g:=valid v (by simp)
    have ne:u≠v:=fun eq=>(List.nodup_cons.mp rn).1 (by simp [eq])
    exact ⟨u,v,f.1,g.1,f.2.1,g.2.1,f.2.2.1,g.2.2.1,ne,f.2.2.2,g.2.2.2⟩
  | []|[_]=>simp at enough
def Starts (all:List Nat):Prop:=
  ∃u v x y:Nat,u%3≠0 ∧ v%3≠0 ∧ [u,v,x,x+3,y,y+3].Nodup ∧
    [u,v,x,x+3,y,y+3]⊆all ∧ x+y+u+v≤674
theorem small_starts {xs:List Nat} (nd:xs.Nodup) (many:117≤xs.length) (bounds:∀v∈xs,24≤v ∧ v<384)
    (blocks:BlockUnique xs) (one:∀v∈xs,v+1∉xs) (two:∀v∈xs,v+2<84→v+2∉xs)
    (few:(multiples xs).length≤66): Starts xs:=by
  obtain ⟨x,y,du,sites⟩:=small_three nd many bounds blocks one two
  let seed:List Nat:=[x,x+3,y,y+3]
  have subset:seed⊆xs:=fun _ hv=>(List.mem_filter.mp (sites hv)).1
  have cx:x+3<84:=of_decide_eq_true (List.mem_filter.mp (sites (by simp))).2
  have cy:y+3<84:=of_decide_eq_true (List.mem_filter.mp (sites (by simp))).2
  obtain ⟨u,v,ux,vx,uz,vz,uc,vc,diff,un,vn⟩:=cheap nd many bounds blocks few seed rfl
  have clean:(u::v::seed).Nodup:=List.nodup_cons.mpr ⟨by simpa using And.intro diff un,List.nodup_cons.mpr ⟨vn,du⟩⟩
  refine ⟨u,v,x,y,uz,vz,clean,?_,by omega⟩
  intro w hw
  rcases List.mem_cons.mp hw with e|e
  · exact e ▸ ux
  · exact (List.mem_cons.mp e).elim (fun h=>h ▸ vx) (fun h=>subset h)
theorem restricted {xs:List Nat} (nd:xs.Nodup) (g:Nat) (pos:0<g) (cap:Nat)
    (no:¬Edges g (xs.filter (fun v=>decide (v<cap)))):
    ∃out:List Nat,out.Nodup ∧ out⊆xs ∧ xs.length≤out.length+1 ∧ ∀v∈out,v+g<cap→v+g∉out:=by
  let low:=xs.filter (fun v=>decide (v<cap))
  let high:=xs.filter (fun v=>!decide (v<cap))
  obtain ⟨l,sub,size,clear⟩:=erase g pos low (List.filter_sublist.nodup nd) no
  have both:(low++high).Perm xs:=List.filter_append_perm _ xs
  have total:=partition xs (fun v=>decide (v<cap))
  have ss:(l++high).Sublist (low++high):=sub.append_right _
  refine ⟨l++high,ss.nodup (both.symm.nodup_iff.mp nd),fun _ hv=>both.subset (ss.subset hv),?_,?_⟩
  · change low.length+high.length=xs.length at total;rw [List.length_append];omega
  · intro v hv small hw
    have mem (i) (hi:i<cap) (h:i∈l++high):i∈l:=by
      rcases List.mem_append.mp h with e|e
      · exact e
      · have up:cap≤i:=by simpa [high] using (List.mem_filter.mp e).2
        omega
    exact clear v (mem v (by omega) hv) (mem (v+g) small hw)
end TargetSums.FreeGrid.Grid.ShortEdges
set_option maxHeartbeats 8000000
namespace TargetSums.FreeGrid.Grid.SparseParityEnd
open PackedPairs
private theorem forget {ok:Nat→Prop} {s:Nat} {xs ys:List Nat}
    (sub:ys⊆xs) (m:Made ok xs s):Made ok ys s:=by
  obtain ⟨l,nd,good,total⟩:=m
  exact ⟨l,nd,fun x hx=>⟨(good x hx).1,fun h=>(good x hx).2 (sub h)⟩,total⟩
private theorem one_more {ok:Nat→Prop} {s x:Nat} {xs:List Nat}
    (inxs:x∈xs) (gx:ok x) (m:Made ok xs s):Made ok [] (s+x):=by
  have m':Made ok ([x]++[]) s:=forget (by simpa using inxs) m
  have result:=add_selected m' (by simp) (List.Sublist.refl [x]) (by simpa using gx)
  simpa using result
theorem finish {ok:Nat→Prop} {ys:List Nat} {a base x z n:Nat}
    (size:80≤ys.length) (nd:ys.Nodup) (good:∀v∈ys,ok v ∧ 24≤v ∧ v<384)
    (allowed:∀v∈ys,v%9≠6) (fresh:z∉ys) (reserve:ok z) (odd:z%2=1) (zmax:z<384) (last:x≤300)
    (width:180≤a) (early:base+z+229≤n)
    (near:n≤base+x+z) (prev:Prog ok (z::ys) base 2 a):
    Made ok [] n:=by
  by_cases e:(n-base)%2=1
  · let q:=(n-base-z)/2
    have small:q≤a:=by dsimp [q];omega
    have sum:=one_more List.mem_cons_self reserve (prev q small)
    exact (show base+2*q+z=n by dsimp [q];omega) ▸ sum
  let ev:=ys.filter (fun v=>decide (v%2=0))
  by_cases plenty:12≤ev.length
  · let pick:=ev.take 12
    have incl:pick.Sublist ys:=(List.take_sublist 12 ev).trans List.filter_sublist
    have len:12=pick.length:=by simp [pick,Nat.min_eq_left plenty]
    have pp:Prog ok pick base 2 a:=fun i hi=>forget (fun v hv=>List.mem_cons_of_mem _ (incl.subset hv)) (prev i hi)
    obtain ⟨s,reach,ready⟩:=ParityLookback.twelve (incl.nodup nd) len (a:=a) (b:=base) (fun v hv=>by
      have mem:=List.mem_filter.mp ((List.take_sublist 12 ev).subset hv)
      have val:=good v mem.1
      exact ⟨val.1,of_decide_eq_true mem.2,val.2⟩) width pp
    have pr:=ready ((n-base)/2) (by omega)
    exact (show base+2*((n-base)/2)=n by omega) ▸ pr
  · let od:=ys.filter (fun v=>!decide (v%2=0))
    have counts:ev.length+od.length=ys.length:=by
      simpa [ev,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) ys).length_eq
    have little:∃v∈od,v≤229:=by
      apply Classical.byContradiction;intro no
      let high:=(List.range 384).filter (fun v=>decide (v%2=1 ∧ 229<v ∧ v%9≠6))
      have card:high.length=68:=by decide +kernel
      have incl:od⊆high:=by
        intro v hv
        have m:=List.mem_filter.mp hv
        have h:=good v m.1
        have par:v%2≠0:=by simpa using m.2
        have low:229<v:=by apply Nat.lt_of_not_ge;intro le;exact no ⟨v,hv,le⟩
        exact List.mem_filter.mpr ⟨List.mem_range.mpr h.2.2,decide_eq_true ⟨by omega,low,allowed v m.1⟩⟩
      have count:od.length≤high.length:=(List.filter_sublist.nodup nd).length_le_of_subset incl
      omega
    obtain ⟨v,hv,small⟩:=little
    have mem:=List.mem_filter.mp hv
    have par:v%2≠0:=by simpa using mem.2
    have neq:z≠v:=fun eq=>fresh (eq ▸ mem.1)
    let q:=(n-base-z-v)/2
    have enough:q≤a:=by dsimp [q];omega
    have m:Made ok ([z,v]++[]) (base+2*q):=forget (by simp [mem.1]) (prev q enough)
    have both:=add_selected m (by simpa using neq) (List.Sublist.refl [z,v]) (by simpa using And.intro reserve (good v mem.1).1)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at both
    exact (show base+2*q+(z+v)=n by dsimp [q];omega) ▸ both
end TargetSums.FreeGrid.Grid.SparseParityEnd
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.EarlySparseTwo
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨119,false⟩
def route:List (Nat×Nat):=[(1,326),(1,305),(1,294),(2,335),(3,350),(4,353),(5,348),(7,359),(9,341),(11,353),(15,357),(15,359),(22,359),(21,357),(21,359),(45,357),(45,359)]
private theorem rules:cutTrip 2 route 2 1=true:=by decide +kernel
private theorem before:LookbackPath.prefixPrice 2 route 2 1=5444:=by decide +kernel
private theorem finalCap:LookbackPath.lastPrice 2 route 2 1=292:=by decide +kernel
private theorem previous:LookbackPath.prefixWidth route 2=185:=by decide +kernel
private theorem finalWidth:endWidth route 2=230:=by decide +kernel
private theorem number:route.length=17:=by decide +kernel
theorem represented (n:Nat) (lo:6225≤n) (hi:n≤7444) (all:List Nat)
    (nd:all.Nodup) (many:119≤all.length) (bounds:∀v∈all,24≤v ∧ v<384)
    (allowed:∀v∈all,v%9≠6) (z x y:Nat) (budget:z+x+y≤550) (odd:z%2=1) (un:[z,x,x+2,y,y+2].Nodup) (inside:[z,x,x+2,y,y+2]⊆all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let ok:=fun v=>v∈all
  let free:=fun v=>ok v ∧ v≠z
  obtain ⟨pool,perm,prog,_,_⟩:=OddStarter.program (ok:=ok) all nd (fun _ h=>h) z x y un inside
  have zp:=inside (by simp : z∈[z,x,x+2,y,y+2])
  have zmax: z<384:=(bounds z zp).2
  have xc:=(bounds (x+2) (inside (by simp))).2
  have yc:=(bounds (y+2) (inside (by simp))).2
  have ne:x≠y:=by intro eq;subst y;simp at un
  have price:x+y≤761:=by omega
  have pu:pool⊆all:=fun v hv=>perm.symm.subset (List.mem_append_right _ hv)
  have full:=perm.nodup_iff.mp nd
  have pn:pool.Nodup:=(List.nodup_append.mp full).2.1
  have fr:Frame free 1 pool:=by
    refine ⟨pn,?_,?_⟩
    · intro v hv
      refine ⟨pu hv,?_⟩
      intro eq;exact (List.nodup_append.mp full).2.2 z (by simp) v hv eq.symm
    · intro v hv;change 24≤v ∧ v<384;exact bounds v (pu hv)
  have counts:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at counts
  have slots:H-2*Seeds≤pool.length+1:=by change 115≤pool.length+1;omega
  have permittedPool (v) (hv:v∈pool):permitted W v:=by
    right;change 0<(v-24)%9
    have e:=allowed v (pu hv)
    have low:=(bounds v (pu hv)).1
    omega
  obtain ⟨ys,top,fy,len,bot,pg,ready,trace,earlier,highs,hnd,hsub,hnum,fees⟩:=
    LookbackPath.run (by decide:0<2) 345 route 2 1 rules fr permittedPool slots prog
  obtain ⟨base,t,shift,early,last,pre⟩:=earlier (by decide)
  rw [before] at early
  rw [finalCap] at last
  rw [previous] at pre
  rw [finalWidth] at pg ready
  rw [number] at len
  have stockSize:80≤ys.length:=by omega
  have info (v) (mem:v∈ys):ok v ∧ 24≤v ∧ v<384:=⟨(fy.good v mem).1,bounds v (fy.good v mem).1⟩
  have protect {ls:List Nat} {b len:Nat} (q:Prog free ls b 2 len):Prog ok (z::ls) b 2 len:=by
    intro i hi
    obtain ⟨l,nu,valid,sum⟩:=q i hi
    refine ⟨l,nu,fun v hv=>⟨(valid v hv).1.1,?_⟩,sum⟩
    intro hz;exact (List.mem_cons.mp hz).elim (valid v hv).1.2 (valid v hv).2
  have made:Made ok [] n:=by
    by_cases near:n≤top+z
    · have smallStock (v) (hv:v∈ys):v%9≠6:=allowed v (fy.good v hv).1
      have apart:z∉ys:=fun hz=>(fy.good z hz).2 rfl
      exact SparseParityEnd.finish (x:=t) (base:=base) (n:=n) stockSize fy.nodup info smallStock apart zp odd zmax (by omega) (by decide:180≤185)
        (by omega) (by omega) (protect pre)
    obtain ⟨rr,width,rsub,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=384) (by decide:0<2) fy.nodup
      (fun v hv=>⟨fy.good v hv,by have h:=info v hv;omega⟩) ready pg
    have noc:z∉rr:=fun m=>(fy.good z (rsub m)).2 rfl
    have clean:([z]++rr).Nodup:=List.nodup_cons.mpr ⟨noc,rnd⟩
    have covers:Harvest.Covers 2 z [z]:=by
      have unit:UnitResidue 2 1:=Nine.unit_kind 1 (by decide)
      have t:=Harvest.covers_same (d:=2) (r:=1) (res:=[z]) unit rfl (by simpa using odd)
      simpa using t
    have inter:=Harvest.continuous_one_less (by decide:1<2) clean covers (by simpa using zp:∀v∈[z],ok v) (protect saturated)
    have whole:=absorb (cap:=384) (by omega:top+z-1+384≤top+2*width) rnd
      (fun v hv=>⟨(info v (rsub hv)).1,by have h:=info v (rsub hv);omega⟩) inter
    obtain ⟨saved,sl,sm,unique,src⟩:=trace
    rw [number] at sl
    let both:=saved++ys
    have lb:=distinct_weight (w:=24) unique (fun v hv=>(bounds v (pu (src hv))).1)
    have lenBoth:(saved++ys).length≥97:=by simp only [List.length_append];omega
    have tri:=triangle_mono lenBoth
    change 4656≤triangle (saved++ys).length at tri
    rw [List.sum_append] at lb
    apply whole n (by omega)
    omega
  obtain ⟨sel,unique,part,sm⟩:=made
  exact ⟨sel,unique,fun v hv=>(part v hv).1,sm⟩
end TargetSums.FreeGrid.Grid.EarlySparseTwo
set_option maxHeartbeats 6000000
namespace TargetSums.FreeGrid.GridEven
open PackedPairs Grid
private theorem bank67_triple_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem third_bank67 {n:Nat} (nlo:3790≤n) (nhi:n≤6747) (c:Nat→Fin 3) (k:Fin 3)
    (all res:List Nat) (many:67≤all.length) (nd:all.Nodup)
    (good:∀x∈all,24≤x ∧ x<384 ∧ x%3=0 ∧ c x=k)
    (unit : UnitResidue 3 r) (rlen:res.length=2) (cleanR:res.Nodup) (budget:res.sum≤763)
    (reserve:∀x∈res,c x=k ∧ 0<x ∧ x<n ∧ x%3=r%3) : Represented n c := by
  letI buck : Setting := ⟨14,2,1,0,by decide,by decide⟩
  letI pol : Policy := ⟨67,true⟩
  let route:List (Nat×Nat):=[(1,120),(2,124),(3,112),(6,126),(9,122),(14,126),(21,114),(26,126),(50,126)]
  have check:cutTrip 1 route 0 0=true:=by decide +kernel
  have lower:3*tripCost 1 route+763≤3790:=by decide +kernel
  have upper:6747≤3*((H-route.length)*8+triangle (H-route.length)+EM):=by decide +kernel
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
  have count:H≤vals.length:=by change 67≤(all.map (·/3)).length; simpa using many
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
  have lim:6747≤3*(L*8+triangle L+EM):=upper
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
  · rw [List.sum_append,bank67_triple_sum,sumxs];omega
end TargetSums.FreeGrid.GridEven
namespace TargetSums.FreeGrid.Grid.EarlyColor
open PackedPairs ShortEdges
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
def Sites (all:List Nat) (c:Nat→Fin 3) (k:Fin 3):Prop:=∀v∈all,24≤v ∧ v<384 ∧ c v=k
theorem lift {all:List Nat} {c:Nat→Fin 3} {k:Fin 3} {n:Nat} (lo:384≤n)
    (sites:Sites all c k) (made:∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n):Represented n c:=by
  obtain ⟨xs,un,sub,sm⟩:=made
  apply made_represents (k:=k)
  refine ⟨xs,un,?_,sm⟩
  intro v hv
  have h:=sites v (sub hv)
  exact ⟨⟨by omega,by omega,h.2.2⟩,by simp⟩
private def er:List (Nat×Nat):=[(1,172),(2,176),(3,159),(5,162),(8,158),(13,161),(17,149),(40,180),(27,156),(76,180)]
theorem evenStock {n:Nat} (lo:6442≤n) (hi:n≤7444) {c:Nat→Fin 3} {k:Fin 3}
    {xs:List Nat} (nd:xs.Nodup) (many:95≤xs.length) (sites:Sites xs c k) (even:∀v∈xs,v%2=0):Represented n c:=by
  letI : Policy:=⟨95,true⟩
  have stock:Stocked n c k xs:=by
    refine ⟨many,nd,?_⟩
    intro v hv;have s:=sites v hv
    exact ⟨⟨by omega,by omega,s.2.2⟩,s.1,s.2.1,Or.inl rfl⟩
  have checked:GridEven.cutTrip 1 er 0 0=true:=by decide +kernel
  have low:4*GridEven.tripCost 1 er≤6442:=by decide +kernel
  have high:7444≤2*((H-er.length)*GridEven.EW+triangle (H-er.length)+GridEven.EM):=by decide +kernel
  by_cases parity:n%2=0
  · exact GridEven.even_band lo hi er checked low high stock even (o:=0) (Or.inl ⟨rfl,parity⟩)
  · have p:n%2=1:=by omega
    apply Classical.byContradiction;intro no
    obtain ⟨m,ne⟩:=(show ∀k:Fin 3,∃m:Fin 3,m≠k by decide) k
    obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.FreeGrid.localized_odd_sums.2 n (by omega) p c no m
    obtain ⟨v,hv,col⟩:=both k ne.symm
    have h:=loc v hv
    exact no (GridEven.even_band lo hi er checked low high stock even (Or.inr ⟨p,h.1,h.2.2.1,col⟩))
theorem narrowTwo {n:Nat} (lo:6442≤n) (hi:n≤7444) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (nd:all.Nodup) (many:119≤all.length) (sites:Sites all c k) (units:∀v∈all,v%3≠0)
    {xs:List Nat} (part:xs⊆all) (starts:Edges 2 (xs.filter (fun v=>decide (v<84)))):Represented n c:=by
  obtain ⟨x,y,un,inside⟩:=starts
  have ix:[x,x+2,y,y+2]⊆all:=fun _ hv=>part (List.mem_filter.mp (inside hv)).1
  have xcap:x<84:=of_decide_eq_true (List.mem_filter.mp (inside (by simp))).2
  have ycap:y<84:=of_decide_eq_true (List.mem_filter.mp (inside (by simp))).2
  obtain ⟨rest,perm⟩:=extract un ix
  have full:=List.nodup_append.mp (perm.nodup_iff.mp nd)
  have sub:rest⊆all:=fun _ hz=>perm.symm.subset (List.mem_append_right _ hz)
  by_cases odd:∃z∈rest,z%2=1
  · obtain ⟨z,hz,zp⟩:=odd
    have zc:=(sites z (sub hz)).2.1
    have clean:(z::[x,x+2,y,y+2]).Nodup:=List.nodup_cons.mpr ⟨fun h=>full.2.2 _ h _ hz rfl,un⟩
    exact lift (by omega) sites (EarlySparseTwo.represented n (by omega) hi all nd many
      (fun w hw=>⟨(sites w hw).1,(sites w hw).2.1⟩) (fun w hw=>by have h:=units w hw;omega)
      z x y (by omega) zp clean (fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ sub hz) (fun h=>ix h)))
  · have count:=perm.length_eq
    simp only [List.length_append,List.length_cons,List.length_nil] at count
    exact evenStock lo hi full.2.1 (by omega) (fun w hw=>sites w (sub hw)) (fun w hw=>by
      have nx:w%2≠1:=fun e=>odd ⟨w,hw,e⟩;omega)
theorem bank {n:Nat} (lo:3790≤n) (hi:n≤6747) {c:Nat→Fin 3} {k:Fin 3}
    {all xs:List Nat} (nd:all.Nodup) (sites:Sites all c k) (inc:xs⊆all) (du:xs.Nodup)
    (many:67≤(multiples xs).length) (rich:3≤(nonmultiples all).length):Represented n c:=by
  let us:=nonmultiples all
  have un:us.Nodup:=List.filter_sublist.nodup nd
  have good (w) (hw:w∈us):w∈all ∧ w%3≠0:=by simpa [us,nonmultiples] using hw
  have use (u v:Nat) (hu:u∈us) (hv:v∈us) (diff:u≠v) (same:u%3=v%3):Represented n c:=by
    have a:=good u hu;have b:=good v hv
    have su:=sites u a.1;have sv:=sites v b.1
    have selected:=fun (r:Nat) (ra:u%3=r%3) (unit:UnitResidue 3 r)=>GridEven.third_bank67 lo hi c k (multiples xs) [u,v] many
      (List.filter_sublist.nodup du) (fun w hw=>by
        have e:w∈xs ∧ w%3=0:=by simpa [multiples] using hw
        have s:=sites w (inc e.1);exact ⟨s.1,s.2.1,e.2,s.2.2⟩) unit rfl (by simp [diff])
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
end TargetSums.FreeGrid.Grid.EarlyColor
namespace TargetSums.FreeGrid.Grid.OddPairSlide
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
theorem anchors (od:List Nat) (nd:od.Nodup) (many:72≤od.length) (loc:∀w∈od,24≤w ∧ w<384 ∧ w%2=1)
    (cut:Nat) (cap:((List.range 384).filter (fun w=>decide (w%2=1 ∧ cut<w))).length+2≤od.length):
    ∃u v p q:Nat,u∈od ∧ v∈od ∧ p∈od ∧ q∈od ∧ u≠v ∧ u≠q ∧ p≠q ∧ u+v≤2*cut-2 ∧ 322≤p+q:=by
  let low:=od.filter (fun w=>decide (w≤cut))
  let high:=od.filter (fun w=>!decide (w≤cut))
  have count:low.length+high.length=od.length:=by
    simpa [low,high] using (List.filter_append_perm (fun w:Nat=>decide (w≤cut)) od).length_eq
  have subset:high⊆(List.range 384).filter (fun w=>decide (w%2=1 ∧ cut<w)):=by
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
  let up:=rest.filter (fun w=>decide (161≤w))
  let dn:=rest.filter (fun w=>!decide (161≤w))
  have split:up.length+dn.length=rest.length:=by
    simpa [up,dn] using (List.filter_append_perm (fun w:Nat=>decide (161≤w)) rest).length_eq
  let domain:=(List.range' 24 137).filter (fun w=>decide (w%2=1))
  have small:domain.length=68:=by decide +kernel
  have inc:dn⊆domain:=by
    intro w hw
    have e:w∈rest ∧ w<161:=by simpa [dn] using hw
    have g:=loc w (sub e.1)
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨w-24,by omega,by omega⟩,decide_eq_true g.2.2⟩
  have lim:=(List.filter_sublist.nodup ns.2.1).length_le_of_subset inc
  change dn.length≤domain.length at lim
  obtain ⟨p,q,pm,qm,pq⟩:=first_two (xs:=up) (List.filter_sublist.nodup ns.2.1) (by omega)
  have hp:p∈rest ∧ 161≤p:=by simpa [up] using pm
  have hq:q∈rest ∧ 161≤q:=by simpa [up] using qm
  have au:=loc u a.1;have bv:=loc v b.1
  exact ⟨u,v,p,q,a.1,b.1,sub hp.1,sub hq.1,ne,ns.2.2 _ (by simp) _ hq.1,pq,by omega,by omega⟩
theorem pairs {ok:Nat→Prop} {od pool:List Nat} {a base n cut:Nat}
    (nd:od.Nodup) (many:72≤od.length) (loc:∀w∈od,ok w ∧ 24≤w ∧ w<384 ∧ w%2=1)
    (part:od⊆pool) (cap:((List.range 384).filter (fun w=>decide (w%2=1 ∧ cut<w))).length+2≤od.length)
    (width:180≤a) (low:base+(2*cut-2)≤n) (even:(n-base)%2=0) (high:n≤base+2*a+322)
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
end TargetSums.FreeGrid.Grid.OddPairSlide
namespace TargetSums.FreeGrid.Grid.EarlierTwo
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
    (size:83≤ys.length) (nd:ys.Nodup) (good:∀v∈ys,ok v ∧ 24≤v ∧ v<384)
    (reserve:ok z) (odd:z%2=1) (zmax:z<384) (last:x≤300)
    (width:180≤a) (early:base+456≤n) (near:n≤base+x+z)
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
  have ge (v) (hv:v∈ev):ok v ∧ v%2=0 ∧ 24≤v ∧ v<384:=by
    have f:=List.mem_filter.mp hv;have b:=good v f.1
    exact ⟨b.1,of_decide_eq_true f.2,b.2⟩
  have sube:ev⊆ys:=List.filter_sublist.subset
  have go (v) (hv:v∈od):ok v ∧ 24≤v ∧ v<384 ∧ v%2=1:=by
    have f:v∈ys ∧ v%2≠0:=by simpa [od] using hv
    have b:=good v f.1;exact ⟨b.1,b.2.1,b.2.2,by omega⟩
  have odPool:od⊆z::ys:=fun _ h=>List.mem_cons_of_mem _ (List.mem_filter.mp h).1
  by_cases plenty:12≤ev.length
  · let pick:=ev.take 12
    have incl:pick.Sublist ys:=(List.take_sublist 12 ev).trans List.filter_sublist
    have pl:12=pick.length:=by simp [pick,Nat.min_eq_left plenty]
    have pp:Prog ok pick base 2 a:=fun i hi=>forget (fun v hv=>List.mem_cons_of_mem _ (incl.subset hv)) (prev i hi)
    obtain ⟨s,reach,ready⟩:=ParityLookback.twelve (incl.nodup nd) pl (fun v hv=>ge v ((List.take_sublist 12 ev).subset hv)) width pp
    exact (show base+2*((n-base)/2)=n by omega) ▸ ready ((n-base)/2) (by omega)
  have anchorHi: n≤base+2*a+322:=by omega
  by_cases few:ev.length≤4
  · have tab:((List.range 384).filter (fun w=>decide (w%2=1 ∧ 229<w))).length=77:=by decide +kernel
    exact OddPairSlide.pairs (od:=od) (cut:=229) (List.filter_sublist.nodup nd) (by omega) go odPool (by omega) width
      (by omega) even anchorHi prev
  by_cases high:base+484≤n
  · have tab:((List.range 384).filter (fun w=>decide (w%2=1 ∧ 243<w))).length=70:=by decide +kernel
    exact OddPairSlide.pairs (od:=od) (cut:=243) (List.filter_sublist.nodup nd) (by omega) go odPool (by omega) width
      (by omega) even anchorHi prev
  by_cases single:∃v∈ev,124≤v
  · obtain ⟨v,hv,large⟩:=single
    have s:=ge v hv
    let j:=(n-base-v)/2
    have made:=one (List.mem_cons_of_mem z (sube hv)) s.1 (prev j (by dsimp [j];omega))
    exact (show base+2*j+v=n by dsimp [j];omega) ▸ made
  let pick:=ev.take 5
  have incl:pick.Sublist ys:=(List.take_sublist 5 ev).trans List.filter_sublist
  have pl:pick.length=5:=by simp [pick,List.length_take];omega
  have pp:Prog ok pick base 2 a:=fun i hi=>forget (fun v hv=>List.mem_cons_of_mem _ (incl.subset hv)) (prev i hi)
  obtain ⟨w,eq,done⟩:=grow pick (incl.nodup nd) width (fun v hv=>by
    have m: v∈ev:=(List.take_sublist 5 ev).subset hv
    have s:=ge v m
    have small:¬124≤v:=fun h=>single ⟨v,m,h⟩
    exact ⟨s.1,s.2.1,by omega⟩) pp
  have wt:=distinct_weight (w:=24) (incl.nodup nd) (fun v hv=>(good v (incl.subset hv)).2.1)
  rw [pl] at wt
  change 130≤pick.sum at wt
  exact (show base+2*((n-base)/2)=n by omega) ▸ done ((n-base)/2) (by omega)
end TargetSums.FreeGrid.Grid.EarlierTwo
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.EarlyDenseTwo
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def route:List (Nat×Nat):=[(1,328),(1,310),(2,350),(3,360),(4,358),(5,356),(7,356),(7,330),(11,350),(16,360),(13,344),(23,360),(22,358),(22,360),(43,360),(42,360)]
private theorem rules:cutTrip 2 route 2 1=true:=by decide +kernel
private theorem before:LookbackPath.prefixPrice 2 route 2 1=5225:=by decide +kernel
private theorem finalCap:LookbackPath.lastPrice 2 route 2 1=299:=by decide +kernel
private theorem previous:LookbackPath.prefixWidth route 2=182:=by decide +kernel
private theorem finalWidth:endWidth route 2=224:=by decide +kernel
private theorem number:route.length=16:=by decide +kernel
theorem represented (n:Nat) (lo:6442≤n) (hi:n≤7675) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,24≤v ∧ v<384)
    (z x y:Nat) (odd:z%2=1) (un:[z,x,x+2,y,y+2].Nodup) (inside:[z,x,x+2,y,y+2]⊆all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let ok:=fun v=>v∈all
  let free:=fun v=>ok v ∧ v≠z
  obtain ⟨pool,perm,prog,_,_⟩:=OddStarter.program (ok:=ok) all nd (fun _ h=>h) z x y un inside
  have zp:=inside (by simp : z∈[z,x,x+2,y,y+2])
  have zmax: z<384:=(bounds z zp).2
  have xc:=(bounds (x+2) (inside (by simp))).2
  have yc:=(bounds (y+2) (inside (by simp))).2
  have ne:x≠y:=by intro eq;subst y;simp at un
  have price:x+y≤761:=by omega
  have pu:pool⊆all:=fun v hv=>perm.symm.subset (List.mem_append_right _ hv)
  have full:=perm.nodup_iff.mp nd
  have pn:pool.Nodup:=(List.nodup_append.mp full).2.1
  have fr:Frame free 1 pool:=by
    refine ⟨pn,?_,?_⟩
    · intro v hv
      refine ⟨pu hv,?_⟩
      intro eq;exact (List.nodup_append.mp full).2.2 z (by simp) v hv eq.symm
    · intro v hv;change 24≤v ∧ v<384;exact bounds v (pu hv)
  have counts:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at counts
  have slots:H-2*Seeds≤pool.length+1:=by change 116≤pool.length+1;omega
  obtain ⟨ys,top,fy,len,bot,pg,ready,trace,earlier,highs,hnd,hsub,hnum,fees⟩:=
    LookbackPath.run (by decide:0<2) 345 route 2 1 rules fr (fun _ _=>Or.inl rfl) slots prog
  obtain ⟨base,t,shift,early,last,pre⟩:=earlier (by decide)
  rw [before] at early
  rw [finalCap] at last
  rw [previous] at pre
  rw [finalWidth] at pg ready
  rw [number] at len
  have stockSize:83≤ys.length:=by omega
  have info (v) (mem:v∈ys):ok v ∧ 24≤v ∧ v<384:=⟨(fy.good v mem).1,bounds v (fy.good v mem).1⟩
  have protect {ls:List Nat} {b len:Nat} (q:Prog free ls b 2 len):Prog ok (z::ls) b 2 len:=by
    intro i hi
    obtain ⟨l,nu,valid,sum⟩:=q i hi
    refine ⟨l,nu,fun v hv=>⟨(valid v hv).1.1,?_⟩,sum⟩
    intro hz;exact (List.mem_cons.mp hz).elim (valid v hv).1.2 (valid v hv).2
  have made:Made ok [] n:=by
    by_cases near:n≤top+z
    · exact EarlierTwo.finish (x:=t) (a:=182) stockSize fy.nodup info zp odd zmax (by omega) (by decide)
        (by omega) (by omega) (protect pre)
    obtain ⟨rr,width,rsub,rnd,reach,saturated,balance⟩:=ModTerminal.finish (v:=384) (by decide:0<2) fy.nodup
      (fun v hv=>⟨fy.good v hv,by have h:=info v hv;omega⟩) ready pg
    have noc:z∉rr:=fun m=>(fy.good z (rsub m)).2 rfl
    have clean:([z]++rr).Nodup:=List.nodup_cons.mpr ⟨noc,rnd⟩
    have covers:Harvest.Covers 2 z [z]:=by
      have unit:UnitResidue 2 1:=Nine.unit_kind 1 (by decide)
      have t:=Harvest.covers_same (d:=2) (r:=1) (res:=[z]) unit rfl (by simpa using odd)
      simpa using t
    have inter:=Harvest.continuous_one_less (by decide:1<2) clean covers (by simpa using zp:∀v∈[z],ok v) (protect saturated)
    have whole:=absorb (cap:=384) (by omega:top+z-1+384≤top+2*width) rnd
      (fun v hv=>⟨(info v (rsub hv)).1,by have h:=info v (rsub hv);omega⟩) inter
    obtain ⟨saved,sl,sm,unique,src⟩:=trace
    rw [number] at sl
    let both:=saved++ys
    have lb:=distinct_weight (w:=24) unique (fun v hv=>(bounds v (pu (src hv))).1)
    have lenBoth:(saved++ys).length≥99:=by simp only [List.length_append];omega
    have tri:=triangle_mono lenBoth
    change 4851≤triangle (saved++ys).length at tri
    rw [List.sum_append] at lb
    apply whole n (by omega)
    omega
  obtain ⟨sel,unique,part,sm⟩:=made
  exact ⟨sel,unique,fun v hv=>(part v hv).1,sm⟩
end TargetSums.FreeGrid.Grid.EarlyDenseTwo
namespace TargetSums.FreeGrid.Grid.EarlyDenseTwo
open PackedPairs
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨95,true⟩
private def er:List (Nat×Nat):=[(1,172),(2,176),(3,159),(5,162),(8,158),(13,161),(17,149),(40,180),(27,156),(76,180)]
theorem color_case (n:Nat) (lo:6442≤n) (hi:n≤7675) (c:Nat→Fin 3) (k:Fin 3)
    (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (sites:∀v∈all,24≤v ∧ v<384 ∧ c v=k)
    (x y:Nat) (un:[x,x+2,y,y+2].Nodup) (inside:[x,x+2,y,y+2]⊆all):Represented n c:=by
  classical
  obtain ⟨rest,split⟩:=extract un inside
  have full:=split.nodup_iff.mp nd
  have sub:rest⊆all:=fun v hv=>split.symm.subset (List.mem_append_right _ hv)
  by_cases odd:∃z∈rest,z%2=1
  · obtain ⟨z,hz,zp⟩:=odd
    have clean:(z::[x,x+2,y,y+2]).Nodup:=List.nodup_cons.mpr
      ⟨fun h=>(List.nodup_append.mp full).2.2 z h z hz rfl,un⟩
    obtain ⟨sel,unique,part,sm⟩:=represented n lo hi all nd many
      (fun v hv=>⟨(sites v hv).1,(sites v hv).2.1⟩) z x y zp clean
      (fun v h=>(List.mem_cons.mp h).elim (fun e=>e ▸ sub hz) (fun h=>inside h))
    apply made_represents (k:=k)
    refine ⟨sel,unique,?_,sm⟩
    intro v hv;have a:=sites v (part hv)
    exact ⟨⟨by omega,by omega,a.2.2⟩,by simp⟩
  have ev (v) (hv:v∈rest):v%2=0:=by
    have h:v%2≠1:=fun g=>odd ⟨v,hv,g⟩
    omega
  have count:=split.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  have stock:Stocked n c k rest:=by
    refine ⟨(by change 95≤rest.length;omega),(List.nodup_append.mp full).2.1,?_⟩
    intro v hv;have s:=sites v (sub hv)
    exact ⟨⟨by omega,by omega,s.2.2⟩,s.1,s.2.1,Or.inl rfl⟩
  have checked:GridEven.cutTrip 1 er 0 0=true:=by decide +kernel
  have low:4*GridEven.tripCost 1 er≤6442:=by decide +kernel
  have high:7675≤2*((H-er.length)*GridEven.EW+triangle (H-er.length)+GridEven.EM):=by decide +kernel
  by_cases parity:n%2=0
  · exact GridEven.even_band lo hi er checked low high stock ev (o:=0) (Or.inl ⟨rfl,parity⟩)
  · have p:n%2=1:=by omega
    apply Classical.byContradiction;intro no
    obtain ⟨m,ne⟩:=(show ∀k:Fin 3,∃m:Fin 3,m≠k by decide) k
    obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.FreeGrid.localized_odd_sums.2 n (by omega) p c no m
    obtain ⟨v,hv,col⟩:=both k ne.symm
    have h:=loc v hv
    exact no (GridEven.even_band lo hi er checked low high stock ev (Or.inr ⟨p,h.1,h.2.2.1,col⟩))
end TargetSums.FreeGrid.Grid.EarlyDenseTwo
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.LongCardinality.H119
open PackedPairs ProfileNumbers.Checked119
theorem prices:CardinalityEndpoint.Stop 384 24 148 87 5712 22708 31888 q1 q2 6212 6747:=by decide +kernel
end TargetSums.FreeGrid.Grid.LongCardinality.H119
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.LongCardinality.H119
open PackedPairs ProfileNumbers.Checked119
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨119,false⟩
theorem checked:CardinalityNumbers.Route route q1 q2 22708 31888 6212 6747:=
  ⟨ProfileNumbers.Checked119.checked.1,by decide +kernel,by decide +kernel,ProfileNumbers.Checked119.checked.2.2.2.1,ProfileNumbers.Checked119.checked.2.2.2.2.1,prices⟩
theorem represented {ok:Nat→Prop} {n:Nat} (low:6212≤n) (high:n≤6747)
    (start:ProfileGapOne.Starts ok):Made ok [] n:=
  CardinalityStarts.from_route low high route checked start
end TargetSums.FreeGrid.Grid.LongCardinality.H119
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.LongCardinality.H120
open PackedPairs ProfileNumbers.Checked120
theorem prices:CardinalityEndpoint.Stop 384 24 147 88 5767 33136 22862 q1 q2 6248 6747:=by decide +kernel
end TargetSums.FreeGrid.Grid.LongCardinality.H120
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
namespace TargetSums.FreeGrid.Grid.LongCardinality.H120
open PackedPairs ProfileNumbers.Checked120
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
theorem checked:CardinalityNumbers.Route route q1 q2 33136 22862 6248 6747:=
  ⟨ProfileNumbers.Checked120.checked.1,by decide +kernel,by decide +kernel,ProfileNumbers.Checked120.checked.2.2.2.1,ProfileNumbers.Checked120.checked.2.2.2.2.1,prices⟩
theorem represented {ok:Nat→Prop} {n:Nat} (low:6248≤n) (high:n≤6747)
    (start:ProfileGapOne.Starts ok):Made ok [] n:=
  CardinalityStarts.from_route low high route checked start
end TargetSums.FreeGrid.Grid.LongCardinality.H120
namespace TargetSums.FreeGrid.Grid.WideEdges
open PackedPairs AnyConsecutive
local instance : Setting := ⟨20,2,2,0,by decide,by decide⟩
theorem broad {n:Nat} (low:6248≤n) (high:n≤6747) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (bounds:∀v∈all,24≤v ∧ v<384) (x y:Nat) (un:[x,x+1,y,y+1].Nodup) (inside:[x,x+1,y,y+1]⊆all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  letI : Policy:=⟨120,true⟩
  have st:=starts all nd many (fun v hv=>⟨(bounds v hv).1,(bounds v hv).2,Or.inl rfl⟩) x y un inside
  obtain ⟨xs,distinct,val,eq⟩:=LongCardinality.H120.represented low high st
  exact ⟨xs,distinct,fun _ hv=>(val _ hv).1,eq⟩
theorem narrow {n:Nat} (low:6212≤n) (high:n≤6747) (all:List Nat) (nd:all.Nodup) (many:119≤all.length)
    (bounds:∀v∈all,24≤v ∧ v<384 ∧ v%9≠6) (x y:Nat) (un:[x,x+1,y,y+1].Nodup) (inside:[x,x+1,y,y+1]⊆all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  letI : Policy:=⟨119,false⟩
  have perm (v) (hv:v∈all):permitted W v:=by
    right;change 0<(v-24)%9
    have h:=bounds v hv;omega
  have st:=starts all nd many (fun v hv=>⟨(bounds v hv).1,(bounds v hv).2.1,perm v hv⟩) x y un inside
  obtain ⟨xs,distinct,val,eq⟩:=LongCardinality.H119.represented low high st
  exact ⟨xs,distinct,fun _ hv=>(val _ hv).1,eq⟩
end TargetSums.FreeGrid.Grid.WideEdges
namespace TargetSums.FreeGrid.Grid.EarlyColor
open PackedPairs ShortEdges
private theorem unit_stock {n:Nat} (lo:6442≤n) (hi:n≤6747) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (nd:all.Nodup) (many:119≤all.length) (sites:Sites all c k) (units:∀v∈all,v%3≠0):Represented n c:=by
  have geo (v) (hv:v∈all):24≤v ∧ v<384 ∧ v%9≠6:=by
    have a:=sites v hv;have b:=units v hv;exact ⟨a.1,a.2.1,by omega⟩
  by_cases yes:Edges 1 all
  · obtain ⟨x,y,un,sub⟩:=yes
    exact lift (by omega) sites (WideEdges.narrow (by omega) hi all nd many geo x y un sub)
  obtain ⟨a,asub,an,one⟩:=erase 1 (by decide) all nd yes
  have du:=asub.nodup nd
  by_cases two:Edges 2 (a.filter (fun v=>decide (v<84)))
  · exact narrowTwo (by omega) (by omega) all nd many sites units asub.subset two
  obtain ⟨b,bd,bs,bl,short⟩:=restricted du 2 (by decide) 84 two
  have sub:b⊆all:=fun _ h=>asub.subset (bs h)
  have oneB (v) (hv:v∈b):v+1∉b:=fun h=>one v (bs hv) (bs h)
  have blocks:=blocks_of_short oneB (Or.inr (fun v hv=>units v (sub hv)))
  have empty:multiples b=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have m:v∈b ∧ v%3=0:=by simpa [multiples] using hv
    exact units v (sub m.1) m.2
  obtain ⟨u,v,x,y,hu,hv,clean,small,price⟩:=small_starts bd (by omega)
    (fun v h=>⟨(sites v (sub h)).1,(sites v (sub h)).2.1⟩) blocks oneB short (by simp [empty])
  exact lift (by omega) sites (SmallThird.narrow (by omega) (by omega) all nd many geo u v x y hu hv clean (fun _ h=>sub (small h)) price)
private theorem main_stock {n:Nat} (lo:6442≤n) (hi:n≤6747) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (nd:all.Nodup) (many:120≤all.length) (sites:Sites all c k):
    Represented n c ∨ (nonmultiples all).length≤2:=by
  have geo (v) (hv:v∈all):24≤v ∧ v<384:=⟨(sites v hv).1,(sites v hv).2.1⟩
  by_cases yes:Edges 1 all
  · obtain ⟨x,y,un,sub⟩:=yes
    exact Or.inl (lift (by omega) sites (WideEdges.broad (by omega) hi all nd many geo x y un sub))
  by_cases two:Edges 2 all
  · obtain ⟨x,y,un,sub⟩:=two
    exact Or.inl (EarlyDenseTwo.color_case n lo (by omega) c k all nd many sites x y un sub)
  obtain ⟨a,asub,al,one⟩:=erase 1 (by decide) all nd yes
  have no2:¬Edges 2 a:=by
    rintro ⟨x,y,un,mem⟩
    exact two ⟨x,y,un,fun _ h=>asub.subset (mem h)⟩
  obtain ⟨b,bs,bl,short⟩:=erase 2 (by decide) a (asub.nodup nd) no2
  have sub:b⊆all:=(bs.trans asub).subset
  have bd: b.Nodup:=(bs.trans asub).nodup nd
  by_cases few:(multiples b).length≤66
  · have oneB (v) (hv:v∈b):v+1∉b:=fun h=>one v (bs.subset hv) (bs.subset h)
    have blocks:=blocks_of_short oneB (Or.inl short)
    obtain ⟨u,v,x,y,hu,hv,clean,small,price⟩:=small_starts bd (by omega) (fun v h=>geo v (sub h))
      blocks oneB (fun v h _=>short v h) few
    exact Or.inl (lift (by omega) sites (SmallThird.broad (by omega) (by omega) all nd many geo u v x y hu hv clean (fun _ h=>sub (small h)) price))
  · by_cases rich:3≤(nonmultiples all).length
    · exact Or.inl (bank (by omega) hi nd sites sub bd (by omega) rich)
    · exact Or.inr (by omega)
def tint (c:Nat→Fin 3) (k:Fin 3) (xs:List Nat):=xs.filter (fun v=>c v==k)
private theorem counts (c:Nat→Fin 3) (xs:List Nat):
    (tint c 0 xs).length+(tint c 1 xs).length+(tint c 2 xs).length=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have exhaustive:∀k:Fin 3,k=0∨k=1∨k=2:=by decide
    rcases exhaustive (c x) with e|e|e <;> simp [tint,List.filter,e] at * <;> omega
theorem complete {n:Nat} (lo:6442≤n) (hi:n≤6747) (c:Nat→Fin 3):Represented n c:=by
  let xs:=List.range' 24 360
  have frame:xs.Nodup:=by decide +kernel
  have geo (v) (hv:v∈xs):24≤v ∧ v<384:=by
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
  rcases main_stock lo hi (all k) (List.filter_sublist.nodup frame) bulk sites with hit|rare
  · exact hit
  let us:=nonmultiples xs
  let unitc:=fun k:Fin 3=>tint c k us
  have card:us.length=240:=by decide +kernel
  have allU:(unitc 0).length+(unitc 1).length+(unitc 2).length=240:=(counts c us).trans card
  have same (j:Fin 3):unitc j=nonmultiples (all j):=by
    dsimp [unitc,us,all,nonmultiples,tint]
    simp only [List.filter_filter];congr 1;funext x;apply Bool.and_comm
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
  exact unit_stock lo hi (unitc j) (List.filter_sublist.nodup (List.filter_sublist.nodup frame)) enough
    (fun v hv=>⟨(geo v (mem v hv).1).1,(geo v (mem v hv).1).2,(mem v hv).2.2⟩)
    (fun v hv=>(mem v hv).2.1)
end TargetSums.FreeGrid.Grid.EarlyColor
namespace TargetSums
theorem interval_6442_6747 (n:Nat) (lo:6442≤n) (hi:n≤6747) (c:Nat→Fin 3):Represented n c:=
  FreeGrid.Grid.EarlyColor.complete lo hi c
end TargetSums
theorem TargetSums.prime_range_6442_6732 : TargetSums.prime_range_6442_6732.Statement := by
  intro n lower upper _
  rintro ⟨c,avoid⟩
  exact avoid (TargetSums.interval_6442_6747 n lower (by omega) c)

#print axioms TargetSums.prime_range_6442_6732
