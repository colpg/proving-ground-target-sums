import TargetSums.Statements.prime_range_4402_4738_by_colour_geometry
set_option maxHeartbeats 120000000
set_option maxRecDepth 90000
set_option linter.unusedSectionVars false
namespace TargetSums.OddPairMatching
abbrev Edge := Nat × Nat
def verts : List Edge → List Nat
  | []=>[]
  | (x,y)::es=>x::y::verts es
theorem choose_sub (es:List Edge) (pick:Edge→Nat) (part:∀e,pick e=e.1∨pick e=e.2) :
    (es.map pick).Sublist (verts es) := by
  induction es with
  | nil=>exact .slnil
  | cons e es ih=>
    simp only [List.map_cons,verts]
    rcases part e with a|a
    · rw [a];exact (ih.cons e.2).cons_cons e.1
    · rw [a];exact (ih.cons_cons e.2).cons e.1
end TargetSums.OddPairMatching
namespace TargetSums.FreeGrid.Grid.AdaptiveOddPairs
open TargetSums.OddPairMatching
end TargetSums.FreeGrid.Grid.AdaptiveOddPairs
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
end TargetSums.FreeGrid.PackedPairs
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
namespace TargetSums.FreeGrid.PackedPairs
variable [cfg : Setting]
end TargetSums.FreeGrid.PackedPairs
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
namespace TargetSums.FreeGrid.PackedPairs
variable [cfg : Setting]
end TargetSums.FreeGrid.PackedPairs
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
namespace TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.PackedPairs
namespace TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.PackedPairs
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
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
def gap : Nat→Nat | 0=>1 | 1=>2 | 2=>3 | 3=>3 | _=>2
def residue : Nat→Nat | 0=>0 | 1=>1 | 2=>1 | 3=>2 | _=>0
theorem unit_kind (j:Nat) (hj:j<4):UnitResidue (gap j) (residue j):=by
  have cases:j=0∨j=1∨j=2∨j=3:=by omega
  rcases cases with rfl|rfl|rfl|rfl <;> unfold UnitResidue <;> decide +kernel
end TargetSums.FreeGrid.Nine
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
def valid (w x:Nat) : Prop := 0<(x-w)%9
end TargetSums.FreeGrid.Nine
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Nine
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
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs Nine
variable [cfg:Setting]
variable [Policy]
def Stocked (n:Nat) (c:Nat→Fin 3) (k:Fin 3) (all:List Nat) : Prop :=
  H≤all.length ∧ all.Nodup ∧ ∀x∈all,(0<x ∧ x<n ∧ c x=k) ∧ W≤x ∧ x<M ∧ permitted W x
end TargetSums.FreeGrid.Grid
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
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Grid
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
namespace TargetSums.FreeGrid.Grid
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Grid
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
namespace TargetSums.FreeGrid.Sliding
open PackedPairs
end TargetSums.FreeGrid.Sliding
namespace TargetSums.FreeGrid.Grid
open PackedPairs
variable [cfg:Setting] [pol:Policy]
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
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs
end TargetSums.FreeGrid.Grid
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
namespace TargetSums.FreeGrid.Grid.SiteCharges
open PackedPairs
variable [cfg:Setting] [pol:Policy]
theorem mass_sub (q:Profile) {xs ys:List Nat} (h:xs.Sublist ys):mass q xs≤mass q ys:=by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons _ _ ih=>simp only [mass,List.map_cons,List.sum_cons] at ih ⊢;omega
  | cons_cons _ _ ih=>simp only [mass,List.map_cons,List.sum_cons] at ih ⊢;omega
end TargetSums.FreeGrid.Grid.SiteCharges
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
namespace TargetSums.FreeGrid.Grid.SeparatedPrices
open ShortEdges SiteCharges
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
theorem units {xs:List Nat} (nd:xs.Nodup) (small:∀v∈xs,v<372) (one:¬Edges 1 xs) (un:∀v∈xs,v%3≠0) (t:Nat):
    (xs.filter (fun x=>decide (t≤x))).length≤(124-t/3)+1:=by
  let ys:=xs.filter (fun x=>decide (t≤x))
  have inc:ys⊆xs:=List.filter_sublist.subset
  have ny:¬Edges 1 ys:=by rintro ⟨i,j,du,sub⟩;exact one ⟨i,j,du,fun _ h=>inc (sub h)⟩
  obtain ⟨a,sa,la,none⟩:=erase 1 (by decide) ys (List.filter_sublist.nodup nd) ny
  have uniq:=blocks_of_short none (Or.inr (fun v hv=>un v (inc (sa.subset hv))))
  have cnt:=count_blocks (sa.nodup (List.filter_sublist.nodup nd)) (·/3) (t/3) (124-t/3)
    (fun v hv=>by
      have m:=sa.subset hv
      have g:=small v (inc m)
      have l:t≤v:=of_decide_eq_true (List.mem_filter.mp m).2
      omega) uniq
  change ys.length≤_;omega
end TargetSums.FreeGrid.Grid.IntervalCharge
namespace TargetSums.FreeGrid.Grid.ExactTailCount
open PackedPairs ShortEdges SiteCharges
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
namespace TargetSums.FreeGrid.Grid.SpacedRoute
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def thirdOutside (u:Nat) := min (360-u) ((360-u+1)/3+2)
def Outside (cap:Nat→Nat) (pool:List Nat) :=
  ∀ (ss:List Nat),ss.Nodup→ss⊆pool→∀u,(ss.filter (fun v=>decide (12+u≤v))).length≤cap u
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
namespace TargetSums.FreeGrid.Grid.SpacedRoute
open PackedPairs
def prefixOutside (low u:Nat):=IntervalCharge.prefixCap 372 low (12+u)
theorem prefix_bound {all pool:List Nat} (sub:pool⊆all) (geo:∀v∈all,v<372) (low:Nat)
    (no:¬ShortEdges.Edges 1 (IntervalCharge.below low all)):Outside (prefixOutside low) pool:=by
  intro ss nd inc t
  have sa:ss⊆all:=fun v h=>sub (inc h)
  apply IntervalCharge.prefix_count nd (fun v hv=>geo v (sa hv))
  rintro ⟨x,y,du,inside⟩
  apply no
  refine ⟨x,y,du,?_⟩
  intro v hv
  have m:v∈ss ∧ v<low:=by simpa [IntervalCharge.below] using inside hv
  exact List.mem_filter.mpr ⟨sa m.1,decide_eq_true m.2⟩
end TargetSums.FreeGrid.Grid.SpacedRoute
namespace TargetSums.FreeGrid.Grid.ClusterPacking
open ShortEdges
def Geometry (f:Nat→Nat) (ys:List Nat):Prop:=
  ∀ (ss:List Nat),ss.Nodup→ss⊆ys→∀z t:Nat,(∀v∈ss,z≤v ∧ v<z+t)→ss.length≤f t
theorem ordinary (ys:List Nat):Geometry (fun t=>t) ys:=by
  intro ss nd _ z t bound
  exact count_blocks nd id z t bound (fun _ _ _ _ e=>e)
theorem separated {ys:List Nat} (no:∀v∈ys,v+1∉ys):Geometry (fun t=>(t+1)/2) ys:=by
  intro ss nd sub z t bound
  apply count_blocks nd (fun v=>(v-z)/2) 0 ((t+1)/2)
  · intro v hv;have h:=bound v hv;omega
  · intro x hx y hy eq
    have ax:=bound x hx;have ay:=bound y hy
    by_cases e:x=y
    · exact e
    rcases (show x+1=y ∨ y+1=x by omega) with l|r
    · exact False.elim (no x (sub hx) (l ▸ sub hy))
    · exact False.elim (no y (sub hy) (r ▸ sub hx))
theorem units {ys:List Nat} (unit:∀v∈ys,v%3≠0):Geometry (fun t=>min t ((2*t+2)/3+1)) ys:=by
  intro ss nd sub z t bound
  apply Nat.le_min.mpr
  refine ⟨ordinary ys ss nd sub z t bound,?_⟩
  apply count_blocks nd (fun v=>v-v/3) (z-z/3) ((2*t+2)/3+1)
  · intro v hv;have h:=bound v hv;omega
  · intro x hx y hy e;have a:=unit x (sub hx);have b:=unit y (sub hy);omega
private theorem least (v:Nat) (xs:List Nat):∃s∈v::xs,∀x∈v::xs,s≤x:=by
  induction xs generalizing v with
  | nil=>exact ⟨v,by simp,by simp⟩
  | cons w xs ih=>
    obtain ⟨s,hs,lb⟩:=ih w
    by_cases small:v≤s
    · exact ⟨v,by simp,fun x hx=>(List.mem_cons.mp hx).elim (fun e=>by omega) (fun h=>Nat.le_trans small (lb x h))⟩
    · exact ⟨s,List.mem_cons_of_mem v hs,fun x hx=>(List.mem_cons.mp hx).elim (fun e=>by omega) (lb x)⟩
def Narrow (a b:Nat) (xs:List Nat):Prop:=∀x∈xs,∀y∈xs,b≤y-x→y-x≤a+1→False
private theorem oneBox {all xs:List Nat} {f:Nat→Nat} {z w a b:Nat} (geometry:Geometry f all)
    (nd:xs.Nodup) (sub:xs⊆all) (bounds:∀v∈xs,z≤v ∧ v<z+w)
    (wide:w≤a+2) (no:Narrow a b xs):xs.length≤f (min b w):=by
  cases xs with
  | nil=>exact Nat.zero_le _
  | cons v xs=>
    obtain ⟨s,hs,base⟩:=least v xs
    apply geometry (v::xs) nd sub s (min b w)
    intro x hx
    have l:=base x hx;have e:=bounds x hx;have eb:=bounds s hs
    by_cases low:x<s+b
    · exact ⟨l,by omega⟩
    · exact False.elim (no s hs x hx (by omega) (by omega))
def cost (f:Nat→Nat) (a b w:Nat):Nat:=w/(a+2)*f b+f (min b (w%(a+2)))
private theorem bins {all:List Nat} {f:Nat→Nat} {a b rem:Nat} (geom:Geometry f all)
    (fit:b≤a+1) (rfit:rem≤a+2) (q z:Nat) (xs:List Nat) (nd:xs.Nodup) (sub:xs⊆all)
    (bounds:∀v∈xs,z≤v ∧ v<z+q*(a+2)+rem) (no:Narrow a b xs):
    xs.length≤q*f b+f (min b rem):=by
  induction q generalizing z xs with
  | zero=>
    simpa using oneBox geom nd sub (z:=z) (w:=rem) (fun v h=>by simpa using bounds v h) rfit no
  | succ q ih=>
    let lo:=xs.filter (fun v=>decide (v<z+(a+2)))
    let hi:=xs.filter (fun v=>!decide (v<z+(a+2)))
    have parts:lo.length+hi.length=xs.length:=by
      simpa [lo,hi] using (List.filter_append_perm (fun v:Nat=>decide (v<z+(a+2))) xs).length_eq
    have lsub:lo⊆xs:=List.filter_sublist.subset
    have hsub:hi⊆xs:=List.filter_sublist.subset
    have lbound (v) (hv:v∈lo): z≤v ∧ v<z+(a+2):=⟨(bounds v (lsub hv)).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩
    have hbound (v) (hv:v∈hi):z+(a+2)≤v ∧ v<z+(a+2)+q*(a+2)+rem:=by
      have e:v∈xs ∧ ¬v<z+(a+2):=by simpa [hi] using hv
      have h:=bounds v e.1
      rw [Nat.succ_mul] at h
      omega
    have left:=oneBox geom (List.filter_sublist.nodup nd:lo.Nodup) (fun _ h=>sub (lsub h)) lbound (Nat.le_refl _)
      (fun x hx y hy=>no x (lsub hx) y (lsub hy))
    rw [Nat.min_eq_left (by omega:b≤a+2)] at left
    have right:=ih (z+(a+2)) hi (List.filter_sublist.nodup nd) (fun _ h=>sub (hsub h)) hbound (fun x hx y hy=>no x (hsub hx) y (hsub hy))
    change lo.length≤f b at left
    rw [←parts,Nat.succ_mul]
    omega
theorem count {all xs:List Nat} {a b:Nat} {f:Nat→Nat} (geom:Geometry f all) (fit:b≤a+1)
    (nd:xs.Nodup) (sub:xs⊆all) (z w:Nat) (bounds:∀v∈xs,z≤v ∧ v<z+w) (no:Narrow a b xs):
    xs.length≤cost f a b w:=by
  have eq:=Nat.mod_add_div w (a+2)
  have perm:w/(a+2)*(a+2)=(a+2)*(w/(a+2)):=Nat.mul_comm ..
  exact bins geom fit (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (w/(a+2)) z xs nd sub (fun v hv=>by have h:=bounds v hv;omega) no
end TargetSums.FreeGrid.Grid.ClusterPacking
namespace TargetSums.FreeGrid.Grid.ClusterPairs
open PackedPairs ShortEdges ClusterPacking
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def full (units:Bool) (t:Nat):Nat:=if units then min t ((2*t+2)/3+1) else t
def thin (units:Bool) (t:Nat):Nat:=if units then min ((t+1)/2) ((t+4)/3) else (t+1)/2
def outside (units:Bool) (low u:Nat):Nat:=min (SpacedRoute.prefixOutside low u) (full units (360-u))
def cap (units:Bool) (low a b u:Nat):Nat:=
  let k:=min u (low-12)
  min (min (capacity u b (reachWidth a b 1)) (CyclicCapacity.bound u 1 a b))
    (1+cost (thin units) a b k+cost (full units) a b (u-k)) + outside units low u
theorem full_geo {ss:List Nat} {units:Bool} (kind:units=true→∀v∈ss,v%3≠0):Geometry (full units) ss:=by
  cases units with
  | false=>exact ordinary _
  | true=>exact ClusterPacking.units (kind rfl)
theorem thin_geo {ss:List Nat} {units:Bool} (kind:units=true→∀v∈ss,v%3≠0) (apart:∀v∈ss,v+1∉ss):Geometry (thin units) ss:=by
  cases units with
  | false=>exact separated apart
  | true=>
    intro ys nd sub z w bound
    apply Nat.le_min.mpr
    refine ⟨separated apart ys nd sub z w bound,?_⟩
    have uniq:=blocks_of_short apart (Or.inr (kind rfl))
    exact count_blocks nd (fun x=>x/3) (z/3) ((w+4)/3)
      (fun v hv=>by have h:=bound v hv;omega) (fun x hx y hy=>uniq x (sub hx) y (sub hy))
theorem tailBound {all xs:List Nat} {units:Bool} (inc:xs⊆all) (bound:∀v∈all,v<372)
    (kind:units=true→∀v∈all,v%3≠0) (low:Nat) (no:¬Edges 1 (IntervalCharge.below low all)):
    SpacedRoute.Outside (outside units low) xs:=by
  intro ss nd sub u
  have maj:=SpacedRoute.prefix_bound inc bound low no ss nd sub u
  apply Nat.le_min.mpr
  refine ⟨maj,?_⟩
  let high:=ss.filter (fun v=>decide (12+u≤v))
  have sa:high⊆all:=fun _ h=>inc (sub (List.mem_filter.mp h).1)
  exact full_geo kind high (List.filter_sublist.nodup nd) sa (12+u) (360-u) (fun v hv=>by
    have l:=of_decide_eq_true (List.mem_filter.mp hv).2
    have g:=bound v (sa hv)
    omega)
theorem pick {all xs:List Nat} {ok:Nat→Prop} {units:Bool} {low a b u:Nat}
    (fr:Frame ok 1 xs) (inc:xs⊆all) (geo:∀v∈all,12≤v ∧ v<372)
    (kind:units=true→∀v∈all,v%3≠0) (l0:12≤low) (no:¬Edges 1 (IntervalCharge.below low all))
    (bp:0<b) (fit:b≤a+1) (many:cap units low a b u<xs.length):
    ∃ x y g rest,xs.Perm (x::y::rest) ∧ y=x+1*g ∧ b≤g ∧ g≤a+1 ∧ x+1*b<W+u:=by
  have out:=tailBound inc (fun v h=>(geo v h).2) kind low no
  by_cases generic:min (capacity u b (reachWidth a b 1)) (CyclicCapacity.bound u 1 a b)+outside units low u<xs.length
  · exact SpacedRoute.pick (d:=1) (a:=a) (u:=u) fr out (by decide) bp fit (by simpa only [Nat.one_mul] using generic)
  let k:=min u (low-12)
  have k1:k≤u:=Nat.min_le_left ..
  have k2:k≤low-12:=Nat.min_le_right ..
  have strict:1+cost (thin units) a b k+cost (full units) a b (u-k)+outside units low u<xs.length:=by
    change min _ (1+cost (thin units) a b k+cost (full units) a b (u-k))+_<xs.length at many
    omega
  let left:=xs.filter (fun v=>!decide (12+u≤v))
  let high:=xs.filter (fun v=>decide (12+u≤v))
  let front:=left.filter (fun v=>decide (v<12+k))
  let back:=left.filter (fun v=>!decide (v<12+k))
  have split:high.length+left.length=xs.length:=by simpa [high,left] using (List.filter_append_perm (fun v:Nat=>decide (12+u≤v)) xs).length_eq
  have parts:front.length+back.length=left.length:=by simpa [front,back] using (List.filter_append_perm (fun v:Nat=>decide (v<12+k)) left).length_eq
  have hcap:high.length≤outside units low u:=out xs fr.nodup (fun _ h=>h) u
  have leftSub:left⊆xs:=List.filter_sublist.subset
  have frontSub:front⊆left:=List.filter_sublist.subset
  have backSub:back⊆left:=List.filter_sublist.subset
  have bounds (v) (hv:v∈left):12≤v ∧ v<12+u:=by
    have m:v∈xs ∧ ¬12+u≤v:=by simpa [left] using hv
    have e:=geo v (inc m.1);omega
  let hit:=∃x∈left,∃y∈left,b≤y-x ∧ y-x≤a+1
  by_cases yes:hit
  · obtain ⟨x,hx,y,hy,e,g⟩:=yes
    have bx:=bounds x hx;have byy:=bounds y hy
    have rm:y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr (leftSub hy)
    exact ⟨x,y,y-x,_,(List.perm_cons_erase (leftSub hx)).trans ((List.perm_cons_erase rm).cons x),
      by omega,e,g,by change x+1*b<12+u;omega⟩
  have none:Narrow a b left:=fun x hx y hy le ub=>yes ⟨x,hx,y,hy,le,ub⟩
  have lf:¬Edges 1 front:=by
    rintro ⟨x,y,du,sub⟩
    apply no; refine ⟨x,y,du,?_⟩
    intro v hv
    have f:=sub hv
    have t:=of_decide_eq_true (List.mem_filter.mp (show v∈front from f)).2
    exact List.mem_filter.mpr ⟨inc (leftSub (frontSub f)),decide_eq_true (by omega)⟩
  have lnd:left.Nodup:=List.filter_sublist.nodup fr.nodup
  obtain ⟨core,sub,room,apart⟩:=erase 1 (by decide) front (List.filter_sublist.nodup lnd) lf
  have cs:core⊆left:=fun _ h=>frontSub (sub.subset h)
  have kt:units=true→∀v∈core,v%3≠0:=fun eq v hv=>kind eq v (inc (leftSub (cs hv)))
  have first:=ClusterPacking.count (thin_geo kt apart) fit (sub.nodup (List.filter_sublist.nodup lnd))
    (fun _ h=>h) 12 k (fun v hv=>⟨(bounds v (cs hv)).1,of_decide_eq_true (List.mem_filter.mp (show v∈front from sub.subset hv)).2⟩)
    (fun x hx y hy=>none x (cs hx) y (cs hy))
  have bs:back⊆all:=fun _ h=>inc (leftSub (backSub h))
  have second:=ClusterPacking.count (full_geo kind) fit (List.filter_sublist.nodup lnd:back.Nodup) bs
    (12+k) (u-k) (fun v hv=>by
      have e:v∈left ∧ ¬v<12+k:=by simpa [back] using hv
      have g:=bounds v e.1;omega) (fun x hx y hy=>none x (backSub hx) y (backSub hy))
  change core.length≤_ at first
  change back.length≤_ at second
  exact False.elim (by omega)
end TargetSums.FreeGrid.Grid.ClusterPairs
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
namespace TargetSums.FreeGrid.DenseGap
open PackedPairs Sliding Grid
theorem tail_bounds {f:Nat→Nat} {m M a n:Nat} (inc:∀ i j,i<j→j<m→f i<f j)
    (bounds:∀i,i<m→a+2≤f i ∧ f i<M) (gapBound:M≤2*a+m+2) (mn:2≤m)
    (firstPaid:f 1≤n) (firstPair:n<f 0+f 1) (fail:¬Covered f m a n):
    a+m<f 1 ∧ ∀i,1≤i→i<m→f 1≤f i ∧ f i≤min (M-1) (2*f 1-a-3):=by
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
  have lastSmall:f (m-1)+a<n:=by
    apply Classical.byContradiction;intro contrary;apply fail
    apply fixed_cardinality inc gaps 1 (by omega) n
    · simpa [block] using (show f 0≤n by omega)
    · simp only [block,List.sum_cons,List.sum_nil,Nat.add_zero];omega
  have last:=apart inc 1 (m-2) (by omega)
  rw [show 1+(m-2)=m-1 by omega] at last
  refine ⟨by omega,?_⟩
  intro i low high
  have leLast:f i≤f (m-1):=by
    by_cases e:i=m-1
    · rw [e];exact Nat.le_refl _
    · exact Nat.le_of_lt (inc i (m-1) (by omega) (by omega))
  have leFirst:f 1≤f i:=by
    by_cases e:i=1
    · rw [e];exact Nat.le_refl _
    · exact Nat.le_of_lt (inc 1 i (by omega) high)
  have upper:=(bounds i high).2
  exact ⟨leFirst,Nat.le_min.mpr ⟨by omega,by omega⟩⟩
end TargetSums.FreeGrid.DenseGap
namespace TargetSums.FreeGrid.OrderedEndpoint
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile value mass window ranked)
open RankedEndpoint (upperSum ranked_sum)
def paid (limit b1 b2:Nat) (q1 q2:Profile) (v m k:Nat):Nat:=
  min limit (min ((b1-window q1 v (m-k+1))/4) ((b2-window q2 v (m-k+1))/4))
def initial (j v:Nat):Nat:=if j=2 then v else RankedEndpoint.upperSum v j
def Ready (units:Bool) (M w a l lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  CardinalityJoin.pick M z m=2→∀v:Fin M,z+m<v.val→v.val+(m-2)<M→
    let U:=min (M-1) (2*v.val-z-3)
    m-1≤Grid.ClusterPairs.full units (U+1-v.val)→False
instance (units:Bool) (M w a l lo hi:Nat):Decidable (Ready units M w a l lo hi):=by unfold Ready;infer_instance
def Stop (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  let k:=CardinalityJoin.pick M z m
  M≤z+m+1 ∨ M≤2*z+m+2 ∧ 0<k ∧ 2*k≤m ∧ M≤z+m+1+k*(m-1-k) ∧
    hi≤z+(m-k)*(z+2)+ramp k (m-k) ∧ ∀v:Fin M,z+k+1≤v.val→v.val+(m-k)<M→
    paid limit b1 b2 q1 q2 v.val m k+initial k v.val≤lo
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
theorem finish {units:Bool} {ok:Nat→Prop} {M w a l limit b1 b2 lo hi top n:Nat} {q1 q2:Profile}
    (checks:Stop M w a l limit b1 b2 q1 q2 lo hi) (table:Ready units M w a l lo hi) (cheap:top≤limit) (loTop:top≤lo)
    (lower:lo≤n) (high:n≤hi) (ys:List Nat) (size:ys.length=l) (nd:ys.Nodup)
    (c1:4*top+mass q1 ys≤b1) (c2:4*top+mass q2 ys≤b2)
    (bounds:∀x∈ys,ok x ∧ w≤x ∧ x<M) (kind:units=true→∀v,ok v→v%3≠0) (cap:n≤top+a+ys.sum) (p:Prog ok ys top 1 a):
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
        change paid limit b1 b2 q1 q2 v m j+initial j v≤lo at payment
        have massBound (q:Profile):window q v (m-j+1)≤mass q (x::xs):=by
          have h:=ranked q (x::xs) ord (j-1) inside
          have same:(x::xs).length-(j-1)=m-j+1:=by change m-(j-1)=m-j+1;omega
          rw [same] at h
          exact h
        have held:top≤paid limit b1 b2 q1 q2 v m j:=by
          have h1:=massBound q1
          have h2:=massBound q2
          exact Nat.le_min.mpr ⟨cheap,Nat.le_min.mpr ⟨by omega,by omega⟩⟩
        by_cases covering:Covered f m z (n-top)
        · obtain ⟨l',nul,sites,left,right'⟩:=covering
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
        have due:initial j v≤n-top:=by omega
        by_cases pair:j=2
        · have two:2≤m:=by omega
          have vEq:v=f 1:=by simp [v,pair]
          have lead:f 1≤n-top:=by
            rw [pair] at due
            change v≤n-top at due
            exact vEq ▸ due
          have notPair:n-top<f 0+f 1:=by
            apply Classical.byContradiction;intro sufficient;apply covering
            have geom2:M≤z+m+1+2*(m-1-2):=by simpa [pair] using touch
            have cap2:hi≤z+(m-2)*(z+2)+ramp 2 (m-2):=by simpa [pair] using capacity
            apply CardinalityJoin.dense_rank_window inc bb geometry (k:=2) (by omega) geom2 (n-top)
            · have rr:(block f 0 2).sum=f 0+f 1:=by simp [block]
              omega
            · omega
          obtain ⟨offset,small⟩:=DenseGap.tail_bounds inc bb geometry two lead notPair covering
          let U:=min (M-1) (2*v-z-3)
          have rules:=table ⟨used,by omega⟩
          change CardinalityJoin.pick M z (l-used)=2→_ at rules
          rw [rem] at rules
          have stockBounds (b:Nat) (hb:b∈xs):v≤b ∧ b≤U:=by
            obtain ⟨i,less,eq⟩:=List.getElem_of_mem hb
            have length:i+1<m:=by dsimp [m];omega
            have which:f (i+1)=b:=by
              rw [get (i+1) length]
              simpa using eq
            have e:=small (i+1) (by omega) length
            rw [which,←vEq] at e
            exact e
          have goodKind:units=true→∀b∈xs,b%3≠0:=fun eq b hb=>kind eq b (good b (List.mem_cons_of_mem _ hb)).1
          have room:=Grid.ClusterPairs.full_geo goodKind xs (List.nodup_cons.mp un).2 (fun _ h=>h) v (U+1-v)
            (fun b hb=>by have e:=stockBounds b hb;omega)
          exact False.elim (rules pair ⟨v,vM⟩ (by change z+m<v;omega) (by change v+(m-2)<M;omega) (by dsimp [m];omega))
        · apply False.elim;apply covering
          apply SingletonJoin.window inc bb geometry pos room touch (n-top) _ (by omega)
          simp only [SingletonJoin.start,pair,false_and,if_false]
          change RankedEndpoint.upperSum v j≤n-top
          simpa [initial,pair] using due
  apply go sorted 0 a (by simpa [size] using perm.length_eq) (by simp) strict clean (fun v hv=>bounds v (perm.subset hv))
  · have eq:mass q1 sorted=mass q1 ys:=(perm.map (value q1)).sum_nat
    rw [eq];exact c1
  · have eq:mass q2 sorted=mass q2 ys:=(perm.map (value q2)).sum_nat
    rw [eq];exact c2
  · simpa only [perm.sum_nat] using cap
  · intro i hh;exact made_perm perm.symm (p i hh)
end TargetSums.FreeGrid.OrderedEndpoint
namespace TargetSums.FreeGrid.EndpointSegments
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile window)
open OrderedEndpoint (paid initial Stop)
theorem windowMono (q:Profile) {x y:Nat} (h:x≤y) (n:Nat) : window q x n≤window q y n := by
  induction q with
  | nil=>exact Nat.le_refl _
  | cons z q ih=>
    obtain ⟨t,w⟩:=z
    exact Nat.add_le_add (Nat.mul_le_mul_left w (show min n (x+n-t)≤min n (y+n-t) by omega)) ih
theorem paidAnti (limit b1 b2:Nat) (q1 q2:Profile) {x y:Nat} (h:x≤y) (m k:Nat):
    paid limit b1 b2 q1 q2 y m k≤paid limit b1 b2 q1 q2 x m k:=by
  have one:=windowMono q1 h (m-k+1)
  have two:=windowMono q2 h (m-k+1)
  unfold OrderedEndpoint.paid;omega
private theorem blockMono (f g:Nat→Nat) (s len:Nat) (h:∀i,f i≤g i):
    (block f s len).sum≤(block g s len).sum:=by
  induction len generalizing s with
  | zero=>simp [block]
  | succ len ih=>exact Nat.add_le_add (h s) (ih (s+1))
theorem initialMono (k:Nat) {x y:Nat} (h:x≤y):initial k x≤initial k y:=by
  by_cases two:k=2
  · simpa only [OrderedEndpoint.initial,if_pos two] using h
  · simp only [OrderedEndpoint.initial,if_neg two,RankedEndpoint.upperSum]
    exact blockMono _ _ 0 k (by intro i;omega)
def stays (limit b1 b2:Nat) (q1 q2:Profile) (m k lo endV:Nat) : Nat→List Nat→Bool
  | a,[]=>decide (endV≤a)
  | a,b::bs=>decide (a≤b ∧ paid limit b1 b2 q1 q2 a m k+initial k b≤lo) &&
      stays limit b1 b2 q1 q2 m k lo endV (b+1) bs
theorem within {limit b1 b2 m k lo endV a:Nat} {q1 q2:Profile} {bs:List Nat}
    (valid:stays limit b1 b2 q1 q2 m k lo endV a bs=true) {v:Nat} (lower:a≤v) (upper:v<endV):
    paid limit b1 b2 q1 q2 v m k+initial k v≤lo:=by
  induction bs generalizing a with
  | nil=>have e:endV≤a:=of_decide_eq_true valid;omega
  | cons b bs ih=>
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp valid
    have bounds:=of_decide_eq_true l
    by_cases before:v≤b
    · exact Nat.le_trans (Nat.add_le_add (paidAnti _ _ _ _ _ lower _ _) (initialMono _ before)) bounds.2
    · exact ih r (by omega)
def Valid (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat) (rows:List (List Nat)):Prop:=
  ∀u:Fin (l+1),
    let z:=a+u.val*w
    let m:=l-u.val
    let k:=CardinalityJoin.pick M z m
    M≤z+m+1 ∨ M≤2*z+m+2 ∧ 0<k ∧ 2*k≤m ∧ M≤z+m+1+k*(m-1-k) ∧
      hi≤z+(m-k)*(z+2)+ramp k (m-k) ∧
      stays limit b1 b2 q1 q2 m k lo (M-(m-k)) (z+k+1) (rows[u.val]?.getD [])=true
instance (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat) (rows:List (List Nat)):
    Decidable (Valid M w a l limit b1 b2 q1 q2 lo hi rows):=by unfold Valid;infer_instance
theorem checked {M w a l limit b1 b2 lo hi:Nat} {q1 q2:Profile} (rows:List (List Nat))
    (ok:Valid M w a l limit b1 b2 q1 q2 lo hi rows):Stop M w a l limit b1 b2 q1 q2 lo hi:=by
  intro u
  rcases ok u with easy|⟨h1,h2,h3,h4,h5,done⟩
  · exact Or.inl easy
  · exact Or.inr ⟨h1,h2,h3,h4,h5,fun v low high=>within done low (by omega)⟩
end TargetSums.FreeGrid.EndpointSegments
namespace TargetSums.FreeGrid.Grid.MatchingStock
open ShortEdges
def pairs:List Nat→List Nat
  | []=>[]
  | x::xs=>x::(x+1)::pairs xs
def Has (k:Nat) (pool:List Nat):Prop:=∃ss:List Nat,ss.length=k ∧ (pairs ss).Nodup ∧ pairs ss⊆pool
theorem mem_pairs {xs:List Nat} {v:Nat}:v∈pairs xs ↔ ∃x∈xs,v=x ∨ v=x+1:=by
  induction xs with
  | nil=>simp [pairs]
  | cons x xs ih=>
    simp only [pairs,List.mem_cons,ih]
    constructor
    · rintro (h|h|⟨z,hz,eq⟩)
      · exact ⟨x,Or.inl rfl,Or.inl h⟩
      · exact ⟨x,Or.inl rfl,Or.inr h⟩
      · exact ⟨z,Or.inr hz,eq⟩
    · rintro ⟨z,(rfl|hz),eq⟩
      · exact eq.elim Or.inl (fun h=>Or.inr (Or.inl h))
      · exact Or.inr (Or.inr ⟨z,hz,eq⟩)
theorem mono {k:Nat} {xs ys:List Nat} (sub:xs⊆ys) (h:Has k xs):Has k ys:=by
  obtain ⟨s,l,d,i⟩:=h
  exact ⟨s,l,d,fun _ h=>sub (i h)⟩
theorem two {all:List Nat} (ed:Edges 1 all):Has 2 all:=by
  obtain ⟨x,y,du,sub⟩:=ed
  exact ⟨[x,y],rfl,du,sub⟩
def Sparse (k:Nat) (xs:List Nat):Prop:=
  ∃core:List Nat,core.Sublist xs ∧ xs.length≤core.length+k ∧ ∀v∈core,v+1∉core
theorem sparse (k:Nat) (xs:List Nat) (nd:xs.Nodup) (no:¬Has (k+1) xs):Sparse k xs:=by
  induction k generalizing xs with
  | zero=>
    refine ⟨xs,.refl _,by omega,?_⟩
    intro v hv tw
    apply no
    exact ⟨[v],rfl,by simp [pairs],by simpa [pairs] using And.intro hv tw⟩
  | succ k ih=>
    classical
    let edges:=xs.filter (fun v=>decide (v+1∈xs))
    by_cases empty:edges=[]
    · refine ⟨xs,.refl _,by omega,?_⟩
      intro v hv h
      have e:v∈edges:=List.mem_filter.mpr ⟨hv,decide_eq_true h⟩
      simp [empty] at e
    let t:=edges.min empty
    have ht:=List.mem_filter.mp (List.min_mem empty:t∈edges)
    have hu:t+1∈xs:=of_decide_eq_true ht.2
    let rest:=xs.erase (t+1)
    have rs:rest.Sublist xs:=List.erase_sublist ..
    have missing:t+1∉rest:=nd.not_mem_erase
    have rem:¬Has (k+1) rest:=by
      rintro ⟨s,sl,ds,inc⟩
      have fresh:t∉pairs s:=by
        intro h
        obtain ⟨v,hv,e⟩:=mem_pairs.mp h
        have f:v∈rest:=inc (mem_pairs.mpr ⟨v,hv,Or.inl rfl⟩)
        have g:v+1∈rest:=inc (mem_pairs.mpr ⟨v,hv,Or.inr rfl⟩)
        rcases e with eq|eq
        · exact missing (eq ▸ g)
        · have vmem:v∈edges:=List.mem_filter.mpr ⟨rs.subset f,decide_eq_true (rs.subset g)⟩
          have floor:t≤v:=List.min_le_of_mem vmem
          omega
      apply no
      refine ⟨t::s,by simp [sl],List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h=>missing (inc h),ds⟩⟩,?_⟩
      · simpa using fresh
      · intro v hv
        change v∈t::(t+1)::pairs s at hv
        exact (List.mem_cons.mp hv).elim (fun e=>e ▸ ht.1) (fun h=>(List.mem_cons.mp h).elim (fun e=>e ▸ hu) (fun q=>rs.subset (inc q)))
    obtain ⟨core,cs,cl,ap⟩:=ih rest (rs.nodup nd) rem
    have len:rest.length=xs.length-1:=List.length_erase_of_mem hu
    exact ⟨core,cs.trans rs,by omega,ap⟩
def Prefix (low k:Nat) (all:List Nat):Prop:=
  ∀xs:List Nat,xs.Nodup→xs⊆IntervalCharge.below low all→Sparse k xs
theorem of_few {low k:Nat} {all:List Nat} (no:¬Has (k+1) (IntervalCharge.below low all)):Prefix low k all:=
  fun xs nd sub=>sparse k xs nd (fun h=>no (mono sub h))
end TargetSums.FreeGrid.Grid.MatchingStock
namespace TargetSums.FreeGrid.Grid.MatchingPrefix
open ShortEdges MatchingStock
open IntervalCharge (below)
private theorem segment {xs:List Nat} (nd:xs.Nodup) (t M:Nat) (h:∀x∈xs,t≤x ∧ x<M):xs.length≤M-t:=
  count_blocks nd id t (M-t) (fun x hx=>by have e:=h x hx;change t≤x ∧ x<t+(M-t);omega)
    (fun _ _ _ _ eq=>eq)
def prefixCap (M T t penalty:Nat):=min (M-t) ((T-t+1)/2+penalty+(M-T))
theorem prefix_count {xs:List Nat} (nd:xs.Nodup) {M T penalty:Nat} (small:∀x∈xs,x<M) (none:Prefix T penalty xs) (t:Nat):
    (xs.filter (fun x=>decide (t≤x))).length≤prefixCap M T t penalty:=by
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
  obtain ⟨core,cs,cl,apart⟩:=none a (List.filter_sublist.nodup td) inc
  have cb (v) (hv:v∈core):t≤v ∧ v<t+(T-t):=by
    have m:=aa v (cs.subset hv);have f:=base v m.1;omega
  have floor:=ClusterPacking.separated apart core (cs.nodup (List.filter_sublist.nodup td)) (fun _ h=>h) t (T-t) cb
  change core.length≤(T-t+1)/2 at floor
  have rhs:=segment (List.filter_sublist.nodup td:b.Nodup) T M (fun v hv=>⟨(bb v hv).2,small v (base v (bb v hv).1).1⟩)
  change b.length≤M-T at rhs
  change tail.length≤prefixCap M T t penalty
  exact Nat.le_min.mpr ⟨box,by omega⟩
end TargetSums.FreeGrid.Grid.MatchingPrefix
namespace TargetSums.FreeGrid.Grid.ShapeCounts
open PackedPairs ShortEdges ClusterPacking MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
theorem split (ss:List Nat) (z:Nat):
    (IntervalCharge.below z ss).length+(ss.filter (fun v=>!decide (v<z))).length=ss.length:=by
  simpa [IntervalCharge.below] using (List.filter_append_perm (fun v:Nat=>decide (v<z)) ss).length_eq
theorem rangePart {xs ys:List Nat} (inc:xs⊆ys) (T:Nat):
    IntervalCharge.below T xs⊆IntervalCharge.below T ys:=by
  intro v h
  exact List.mem_filter.mpr ⟨inc (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
def band (a b w:Nat):=min (capacity w b (reachWidth a b 1)) (CyclicCapacity.bound w 1 a b)
theorem wheel {ss:List Nat} {z w a b:Nat} (nd:ss.Nodup) (ge:12≤z) (width:w≤360)
    (pos:0<b) (fit:b≤a+1) (bounds:∀v∈ss,z≤v ∧ v<z+w) (no:Narrow a b ss):
    ss.length≤band a b w:=by
  apply Classical.byContradiction;intro excess
  let ys:=ss.map (fun v=>12+(v-z))
  have yn:ys.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq;have m:=bounds x hx;have n:=bounds y hy;exact ne (by omega)))
  have bound (y) (hy:y∈ys):12≤y ∧ y<12+w:=by
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hy
    have h:=bounds v hv;omega
  have fr:Frame (fun _=>True) 1 ys:=⟨yn,by simp,fun v hv=>by
    have h:=bound v hv;change 12*1≤v ∧ v<372*1;omega⟩
  have large:band a b w<ys.length:=by simpa [ys] using Nat.lt_of_not_ge excess
  obtain ⟨x,y,g,rest,pm,eq,lb,ub,_⟩:=wheel_pair (a:=a) (d:=1) (b:=b) (span:=w) fr (fun _ _=>Or.inl rfl)
    (by decide) pos fit (fun v hv=>by have e:=bound v hv;change v-12<w;omega) (by simpa [band] using large)
  obtain ⟨v,hv,ex⟩:=List.mem_map.mp (show x∈ys from pm.symm.subset (by simp))
  obtain ⟨u,hu,ey⟩:=List.mem_map.mp (show y∈ys from pm.symm.subset (by simp))
  have vb:=bounds v hv;have uv:=bounds u hu
  exact no v hv u hu (by omega) (by omega)
def localCount (low loss z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min w ((k+1)/2+loss+(w-k))
theorem ordinaryCount {all ss:List Nat} {low loss z hi:Nat} (nd:ss.Nodup) (inc:ss⊆all)
    (pr:Prefix low loss all) (bounds:∀v∈ss,z≤v ∧ v<hi):ss.length≤localCount low loss z hi:=by
  let k:=min low hi-z
  let aa:=IntervalCharge.below low ss
  let bb:=ss.filter (fun v=>!decide (v<low))
  have tot:aa.length+bb.length=ss.length:=split ss low
  have ai:aa⊆ss:=List.filter_sublist.subset
  have bi:bb⊆ss:=List.filter_sublist.subset
  obtain ⟨core,cs,cl,ap⟩:=pr aa (List.filter_sublist.nodup nd) (rangePart inc low)
  have coreB (v) (hv:v∈core):z≤v ∧ v<z+k:=by
    have f:=cs.subset hv
    have b:=bounds v (ai f)
    have l:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from f)).2
    dsimp [k];omega
  have c:=separated ap core (cs.nodup (List.filter_sublist.nodup nd)) (fun _ h=>h) z k coreB
  have d:=ordinary ss bb (List.filter_sublist.nodup nd) bi (z+k) (hi-z-k) (by
    intro v hv
    have a:v∈ss ∧ ¬v<low:=by simpa [bb] using hv
    have b:=bounds v a.1;dsimp [k];omega)
  have full:=ordinary ss ss nd (fun _ h=>h) z (hi-z) (fun v hv=>by have b:=bounds v hv;omega)
  change core.length≤(k+1)/2 at c
  change bb.length≤hi-z-k at d
  exact Nat.le_min.mpr ⟨full,by omega⟩
end TargetSums.FreeGrid.Grid.ShapeCounts
namespace TargetSums.FreeGrid.Grid.ShapePlan
open PackedPairs ShortEdges MatchingStock ShapeCounts ClusterPacking
def Shape (T E F:Nat) (xs:List Nat):Prop:=
  (IntervalCharge.below T xs).length≤F ∧ (xs.filter (fun v=>!decide (v<T))).length≤120-E
end TargetSums.FreeGrid.Grid.ShapePlan
namespace TargetSums.FreeGrid.Grid.MatchingStarts
open PackedPairs MatchingStock SiteCharges
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def Starts [Policy] (k:Nat) (ok:Nat→Prop) (pay:Profile→Nat):Prop:=
  ∃(pool init:List Nat) (base:Nat),Frame ok 1 pool ∧ H-2*k≤pool.length ∧
  Prog ok pool base 1 k ∧ init.length=k ∧ init.sum=base ∧ (init++pool).Nodup ∧
  (∀x∈init++pool,W≤x ∧ x<M ∧ permitted W x) ∧ ∀q,4*base+mass q pool≤pay q
def pay (k cap:Nat) (credit:Profile→Nat) (q:Profile):=k*fee q 12 cap 1+credit q
theorem entries (s:List Nat):s.Sublist (pairs s):=by
  induction s with
  | nil=>exact .refl _
  | cons x xs ih=>exact .cons_cons x (.cons (x+1) ih)
theorem size (s:List Nat):(pairs s).length=2*s.length:=by
  induction s with
  | nil=>rfl
  | cons x xs ih=>simp [pairs,Nat.mul_succ,ih]
theorem menu (s:List Nat) (j:Nat) (small:j≤s.length):
    ∃t:List Nat,t.Sublist (pairs s) ∧ t.sum=s.sum+j:=by
  induction s generalizing j with
  | nil=>exact ⟨[],.refl _,by simp at *;omega⟩
  | cons x xs ih=>
    cases j with
    | zero=>exact ⟨x::xs,entries _,by omega⟩
    | succ j=>
      obtain ⟨t,sub,eq⟩:=ih j (by simpa using small)
      exact ⟨(x+1)::t,.cons x (.cons_cons (x+1) sub),by simp only [List.sum_cons];omega⟩
theorem billed (q:Profile) (s:List Nat) (cap:Nat) (bounds:∀v∈s,12≤v ∧ v≤cap):
    4*s.sum≤s.length*fee q 12 cap 1+mass q (pairs s):=by
  induction s with
  | nil=>simp
  | cons x xs ih=>
    have old:=ih (fun v hv=>bounds v (List.mem_cons_of_mem _ hv))
    have cash:=bound_pair q (lo:=12) (cap:=cap) (gap:=1) (bounds x (by simp)).1 (bounds x (by simp)).2 (Nat.le_refl (x+1))
    have mm:mass q (pairs (x::xs))=value q x+value q (x+1)+mass q (pairs xs):=by
      simp [pairs,mass,Nat.add_assoc]
    rw [mm,List.length_cons,List.sum_cons,show (xs.length+1)*fee q 12 cap 1=xs.length*fee q 12 cap 1+fee q 12 cap 1 from Nat.succ_mul ..]
    omega
theorem starts [Policy] {k up:Nat} (all:List Nat) (nd:all.Nodup) (many:H≤all.length)
    (bounds:∀v∈all,12≤v ∧ v<372 ∧ permitted W v) (after:Has k (IntervalCharge.below up all))
    (credit:Profile→Nat) (stock:∀q,mass q all≤credit q):
    Starts k (fun v=>v∈all) (pay k (up-2) credit):=by
  obtain ⟨s,len,un,inc⟩:=after
  have sites (v) (hv:v∈pairs s):v∈all ∧ v<up:=by simpa [IntervalCharge.below] using inc hv
  obtain ⟨pool,perm⟩:=extract un (fun _ h=>(sites _ h).1)
  have full:=perm.nodup_iff.mp nd
  have sub:pool⊆all:=fun v hv=>perm.symm.subset (List.mem_append_right _ hv)
  have fr:Frame (fun v=>v∈all) 1 pool:=⟨(List.nodup_append.mp full).2.1,fun _ h=>sub h,
    fun v hv=>⟨(bounds v (sub hv)).1,(bounds v (sub hv)).2.1⟩⟩
  have first:=entries s
  have ct:=perm.length_eq
  rw [List.length_append,size,len] at ct
  refine ⟨pool,s,s.sum,fr,by omega,?_,len,rfl,(first.append_right _).nodup full,?_,?_⟩
  · intro j lim
    obtain ⟨t,ss,sm⟩:=menu s j (by omega)
    refine ⟨t,ss.nodup un,fun v hv=>⟨(sites v (ss.subset hv)).1,fun h=>(List.nodup_append.mp full).2.2 _ (ss.subset hv) _ h rfl⟩,?_⟩
    simpa using sm
  · intro v hv
    exact bounds v (perm.symm.subset ((first.append_right _).subset hv))
  · intro q
    have cash:=billed q s (up-2) (by
      intro v hv
      have a:=sites v (first.subset hv)
      have b:=sites (v+1) (mem_pairs.mpr ⟨v,hv,Or.inr rfl⟩)
      exact ⟨(bounds v a.1).1,by omega⟩)
    have eq:=perm_mass q perm
    have add:mass q (pairs s++pool)=mass q (pairs s)+mass q pool:=by simp [mass,List.sum_append]
    have bound:=stock q
    rw [len] at cash
    unfold pay
    omega
end TargetSums.FreeGrid.Grid.MatchingStarts
namespace TargetSums.FreeGrid.Grid.ShapeWallet
open PackedPairs ShortEdges MatchingStock ShapeCounts ShapePlan
def cap (low loss T E F t:Nat):Nat:=
  min (MatchingPrefix.prefixCap 372 low t loss)
    (min F (localCount low loss (max 12 t) T)+min (120-E) (localCount low loss (max T t) 372))
theorem count {xs:List Nat} {low loss T E F:Nat} (nd:xs.Nodup) (geo:∀v∈xs,12≤v ∧ v<372)
    (sh:Shape T E F xs) (pr:Prefix low loss xs) (t:Nat):
    (xs.filter (fun v=>decide (t≤v))).length≤cap low loss T E F t:=by
  let tail:=xs.filter (fun v=>decide (t≤v))
  let aa:=IntervalCharge.below T tail
  let bb:=tail.filter (fun v=>!decide (v<T))
  have tot:aa.length+bb.length=tail.length:=split tail T
  have ti:tail⊆xs:=List.filter_sublist.subset
  have ai:aa⊆tail:=List.filter_sublist.subset
  have bi:bb⊆tail:=List.filter_sublist.subset
  have tn:tail.Nodup:=List.filter_sublist.nodup nd
  have an:aa.Nodup:=List.filter_sublist.nodup tn
  have bn:bb.Nodup:=List.filter_sublist.nodup tn
  have ab:aa⊆IntervalCharge.below T xs:=rangePart ti T
  have bb':bb⊆xs.filter (fun v=>!decide (v<T)):=fun v h=>List.mem_filter.mpr ⟨ti (bi h),(List.mem_filter.mp h).2⟩
  have ac:=Nat.le_trans (an.length_le_of_subset ab) sh.1
  have bc:=Nat.le_trans (bn.length_le_of_subset bb') sh.2
  have tlo (v) (hv:v∈tail):t≤v:=of_decide_eq_true (List.mem_filter.mp hv).2
  have a:=ordinaryCount (z:=max 12 t) (hi:=T) an (fun _ h=>ti (ai h)) pr (by
    intro v hv
    exact ⟨Nat.max_le.mpr ⟨(geo v (ti (ai hv))).1,tlo v (ai hv)⟩,of_decide_eq_true (List.mem_filter.mp hv).2⟩)
  have b:=ordinaryCount (z:=max T t) (hi:=372) bn (fun _ h=>ti (bi h)) pr (by
    intro v hv
    have m:v∈tail ∧ ¬v<T:=by simpa [bb] using hv
    exact ⟨Nat.max_le.mpr ⟨by omega,tlo v (bi hv)⟩,(geo v (ti (bi hv))).2⟩)
  apply Nat.le_min.mpr
  exact ⟨MatchingPrefix.prefix_count nd (fun v hv=>(geo v hv).2) pr t,by change tail.length≤_;omega⟩
end TargetSums.FreeGrid.Grid.ShapeWallet
namespace TargetSums.FreeGrid.Grid.ShapeDispatch
open PackedPairs
theorem first {P:Nat→Prop} (mono:∀x y,x≤y→P x→P y) (no:¬P 12) (last:P 372):
    ∃t,12<t ∧ t≤372 ∧ (∀i,i<t→¬P i) ∧ (∀i,t≤i→P i):=by
  classical
  let ls:=(List.range 373).filter (fun i=>decide (P i))
  have top:372∈ls:=List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),decide_eq_true last⟩
  have occupied:ls≠[]:=List.ne_nil_of_mem top
  let t:=ls.min occupied
  have mem:t∈ls:=List.min_mem occupied
  have here:P t:=of_decide_eq_true (List.mem_filter.mp mem).2
  have cap:t≤372:=by have h:=List.mem_range.mp (List.mem_filter.mp mem).1;omega
  have zero:12<t:=by apply Classical.byContradiction;intro low;exact no (mono t 12 (by omega) here)
  refine ⟨t,zero,cap,?_,fun i h=>mono t i h here⟩
  intro i lt yes
  have m:i∈ls:=List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true yes⟩
  have small:t≤i:=List.min_le_of_mem m
  omega
theorem below {xs:List Nat} {a b:Nat} (h:a≤b):IntervalCharge.below a xs⊆IntervalCharge.below b xs:=by
  intro x hx
  have m:x∈xs ∧ x<a:=by simpa [IntervalCharge.below] using hx
  exact List.mem_filter.mpr ⟨m.1,decide_eq_true (by omega)⟩
end TargetSums.FreeGrid.Grid.ShapeDispatch
namespace TargetSums.FreeGrid.Grid.BlendedPath
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
theorem exact_stock {xs:List Nat} {k up stock:Nat} (nd:xs.Nodup) (many:stock≤xs.length)
    (small:2*k≤stock) (found:MatchingStock.Has k (IntervalCharge.below up xs)):
    ∃all:List Nat,all.Nodup ∧ all⊆xs ∧ all.length=stock ∧ MatchingStock.Has k (IntervalCharge.below up all):=by
  obtain ⟨s,len,sn,sub⟩:=found
  have inc:MatchingStock.pairs s⊆xs:=fun v hv=>(List.mem_filter.mp (sub hv)).1
  obtain ⟨pool,pm⟩:=extract sn inc
  let want:=MatchingStock.pairs s++pool.take (stock-2*k)
  have ct:=pm.length_eq
  rw [List.length_append,MatchingStarts.size,len] at ct
  have take:(pool.take (stock-2*k)).Sublist pool:=List.take_sublist ..
  have part:want.Sublist (MatchingStock.pairs s++pool):=take.append_left _
  have within (v) (hv:v∈MatchingStock.pairs s):v∈want:=List.mem_append_left _ hv
  refine ⟨want,part.nodup (pm.nodup_iff.mp nd),fun v h=>pm.symm.subset (part.subset h),?_,s,len,sn,?_⟩
  · simp only [want,List.length_append,MatchingStarts.size,len,List.length_take];omega
  · intro v hv
    exact List.mem_filter.mpr ⟨within v hv,(List.mem_filter.mp (sub hv)).2⟩
end TargetSums.FreeGrid.Grid.BlendedPath
namespace TargetSums.FreeGrid.Grid.SinglePlan
open PackedPairs ShapeCounts ShapePlan MatchingStock ShortEdges
def cut (x z r:Nat):=max z (min x r)
end TargetSums.FreeGrid.Grid.SinglePlan
namespace TargetSums.FreeGrid.Grid.SingleRoute
open PackedPairs
def valid (cap:Nat→Nat→Nat→Nat):List (Nat×Nat)→Nat→Nat→Bool
  | [],_,_=>true
  | (b,u)::tail,a,count=>decide (0<b ∧ b≤a+1 ∧ u≤360 ∧ cap a b u<count) &&
      valid cap tail (a+b) (count-2)
end TargetSums.FreeGrid.Grid.SingleRoute
namespace TargetSums.FreeGrid.Grid.GiftsRoute
open PackedPairs
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def Free (xs:List Nat) (d a b:Nat):Prop:=∃(gift rest:List Nat) (g:Nat),
  xs.Perm (gift++rest) ∧ gift.length≤2 ∧ gift.sum=d*g ∧ b≤g ∧ g≤a+1
theorem one {xs:List Nat} {x d a b g:Nat} (hx:x∈xs) (eq:x=d*g) (lo:b≤g) (hi:g≤a+1):Free xs d a b:=
  ⟨[x],xs.erase x,g,List.perm_cons_erase hx,by simp,by simpa using eq,lo,hi⟩
theorem two {xs:List Nat} {x y d a b g:Nat} (hx:x∈xs) (hy:y∈xs) (ne:x≠y)
    (eq:x+y=d*g) (lo:b≤g) (hi:g≤a+1):Free xs d a b:=by
  have hit:y∈xs.erase x:=(List.mem_erase_of_ne ne.symm).mpr hy
  exact ⟨[x,y],(xs.erase x).erase y,g,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hit).cons x),
    by simp,by simpa using eq,lo,hi⟩
theorem extend {ok:Nat→Prop} {gift ys:List Nat} {base d a b g:Nat}
    (nd:(gift++ys).Nodup) (good:∀v∈gift,ok v) (amt:gift.sum=d*g) (lb:b≤g) (ub:g≤a+1)
    (pg:Prog ok (gift++ys) base d a):Prog ok ys base d (a+b):=by
  intro j le
  by_cases hj:j≤a
  · simpa using add_selected (pg j hj) nd (List.nil_sublist gift) good
  · have gj:g≤j:=by omega
    have chosen:=add_selected (pg (j-g) (by omega)) nd (List.Sublist.refl gift) good
    have eq:d*(j-g)+d*g=d*j:=by rw [←Nat.mul_add,Nat.sub_add_cancel gj]
    exact (show base+d*(j-g)+gift.sum=base+d*j by omega) ▸ chosen
theorem run {ok:Nat→Prop} {all:List Nat} (d:Nat) (cap:Nat→Nat→Nat→Nat)
    (pick:∀{xs:List Nat} {a b u:Nat},Frame ok 1 xs→xs⊆all→0<b→b≤a+1→u≤360→cap a b u<xs.length→
      Free xs d a b ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+d*g ∧ b≤g ∧ g≤a+1 ∧ x+d*b<W+u)
    (route:List (Nat×Nat)) (a count:Nat) {base:Nat} {xs:List Nat}
    (check:SingleRoute.valid cap route a count=true) (frame:Frame ok 1 xs) (inside:xs⊆all) (room:count≤xs.length)
    (pg:Prog ok xs base d a):
    ∃ys top,Frame ok 1 ys ∧ ys⊆xs ∧ xs.length≤ys.length+2*route.length ∧ base≤top ∧
      top≤base+tripCost d route ∧ (∀q,4*top+SiteCharges.mass q ys≤4*base+SiteCharges.fees q d route+SiteCharges.mass q xs) ∧
      Prog ok ys top d (endWidth route a):=by
  induction route generalizing a count base xs with
  | nil=>exact ⟨xs,base,frame,fun _ h=>h,by simp,by omega,by simp [tripCost],by intro q;simp [SiteCharges.fees],pg⟩
  | cons step route ih=>
    obtain ⟨b,u⟩:=step
    obtain ⟨test,more⟩:=Bool.and_eq_true_iff.mp check
    obtain ⟨bp,fit,span,large⟩:=of_decide_eq_true test
    rcases pick frame inside bp fit span (Nat.lt_of_lt_of_le large room) with ⟨gift,rest,g,pm,sized,eq,lb,ub⟩|⟨x,y,g,rest,pm,eq,lb,ub,price⟩
    · have sub:rest⊆xs:=fun v h=>pm.symm.subset (List.mem_append_right _ h)
      have chosen:gift⊆xs:=fun v h=>pm.symm.subset (List.mem_append_left _ h)
      have len:=pm.length_eq
      rw [List.length_append] at len
      have unique:=pm.nodup_iff.mp frame.nodup
      have fr:=frame.restrict sub (List.nodup_append.mp unique).2.1
      have pr:=extend (b:=b) unique (fun v h=>frame.good v (chosen h)) eq lb ub (fun i h=>made_perm pm (pg i h))
      obtain ⟨ys,top,ff,ss,sz,lo,hi,bill,reach⟩:=ih (a+b) (count-2) more fr (fun _ h=>inside (sub h)) (by omega) pr
      simp only [List.length_cons,tripCost,SiteCharges.fees]
      refine ⟨ys,top,ff,fun _ h=>sub (ss h),by omega,lo,by omega,?_,reach⟩
      intro q
      have cash:=bill q
      have m:=SiteCharges.perm_mass q pm
      simp only [SiteCharges.mass,List.map_append,List.sum_append] at m
      change SiteCharges.mass q xs=SiteCharges.mass q gift+SiteCharges.mass q rest at m
      omega
    · have len:=pm.length_eq
      simp only [List.length_cons] at len
      have sx:=pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::rest))
      have sy:=pm.symm.subset (show y∈x::y::rest by simp)
      have sub:rest⊆xs:=fun z hz=>pm.symm.subset (by simp [hz])
      have fr:=frame.restrict sub (List.nodup_cons.mp (List.nodup_cons.mp (pm.nodup_iff.mp frame.nodup)).2).2
      have pr:=grow_pair pm frame.nodup (frame.good x sx) (frame.good y sy) eq ub pg
      obtain ⟨ys,top,ff,ss,sz,lo,hi,bill,reach⟩:=ih (a+b) (count-2) more fr (fun _ h=>inside (sub h))
          (by omega) (base:=base+x) (fun i h=>pr i (by omega))
      have lower:=frame.bound x sx
      simp only [Nat.mul_one] at lower
      simp only [List.length_cons,tripCost,SiteCharges.fees]
      refine ⟨ys,top,ff,fun _ h=>sub (ss h),by omega,by omega,by omega,?_,reach⟩
      intro q
      have cash:=bill q
      have m:=SiteCharges.perm_mass q pm
      change SiteCharges.mass q xs=SiteCharges.value q x+(SiteCharges.value q y+SiteCharges.mass q rest) at m
      have order:x+d*b≤y:=by have h:=Nat.mul_le_mul_left d lb;omega
      have charge:=SiteCharges.bound_pair q (gap:=d*b) lower.1 (show x≤W+u-d*b-1 by omega) order
      omega
end TargetSums.FreeGrid.Grid.GiftsRoute
namespace TargetSums.FreeGrid.Grid.OddSegment
open PackedPairs ShortEdges ClusterPacking ShapeCounts
theorem pieces {xs:List Nat} {z c r A B:Nat} (nd:xs.Nodup) (bounds:∀v∈xs,z≤v ∧ v<r)
    (left:∀ss:List Nat,ss.Nodup→ss⊆xs→(∀v∈ss,z≤v ∧ v<c)→ss.length≤A)
    (right:∀ss:List Nat,ss.Nodup→ss⊆xs→(∀v∈ss,c≤v ∧ v<r)→ss.length≤B):
    xs.length≤A+B:=by
  let aa:=IntervalCharge.below c xs
  let bb:=xs.filter (fun v=>!decide (v<c))
  have eq:aa.length+bb.length=xs.length:=split xs c
  have ai:aa⊆xs:=List.filter_sublist.subset
  have bi:bb⊆xs:=List.filter_sublist.subset
  have one:aa.length≤A:=left aa (List.filter_sublist.nodup nd) ai
    (fun v hv=>⟨(bounds v (ai hv)).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩)
  have two:bb.length≤B:=right bb (List.filter_sublist.nodup nd) bi (fun v hv=>by
    have e:v∈xs ∧ ¬v<c:=by simpa [bb] using hv
    exact ⟨by omega,(bounds v e.1).2⟩)
  omega
end TargetSums.FreeGrid.Grid.OddSegment
namespace TargetSums.FreeGrid.Grid.FoldedBlocks
open ClusterPacking ShortEdges PackedPairs
def card (units thin : Bool) (w : Nat) : Nat :=
  min (if thin then (w+1)/2 else w)
      (if units then (if thin then w/3+1 else (2*w+2)/3) else w)
theorem geo {units thin : Bool} {ss : List Nat} (nd : ss.Nodup)
    (unit : units=true → ∀x∈ss,x%3≠0) (apart : thin=true → ∀x∈ss,x+1∉ss)
    (z w : Nat) (bounds : ∀x∈ss,z≤x ∧ x<z+w) : ss.length≤card units thin w := by
  have full:=ordinary ss ss nd (fun _ h=>h) z w bounds
  apply Nat.le_min.mpr
  constructor
  · cases thin with
    | false=>exact full
    | true=>exact separated (apart rfl) ss nd (fun _ h=>h) z w bounds
  · cases units with
    | false=>exact full
    | true=>
      have un:=unit rfl
      cases thin with
      | false=>
        apply count_blocks nd (fun x=>x-(x+2)/3) (z-(z+2)/3) ((2*w+2)/3)
        · intro x hx;have h:=bounds x hx;have q:=un x hx;omega
        · intro x hx y hy eq;have a:=un x hx;have b:=un y hy;omega
      | true=>
        have unique:=blocks_of_short (apart rfl) (Or.inr un)
        apply count_blocks nd (fun x=>x/3) (z/3) (w/3+1)
        · intro x hx;have h:=bounds x hx;have q:=un x hx;omega
        · exact unique
private theorem least (v:Nat) (xs:List Nat) : ∃x∈v::xs,∀y∈v::xs,x≤y := by
  induction xs generalizing v with
  | nil => exact ⟨v,by simp,by simp⟩
  | cons w ws ih =>
    obtain ⟨x,hx,lb⟩:=ih w
    by_cases e:v≤x
    · exact ⟨v,by simp,fun y h=>(List.mem_cons.mp h).elim (fun q=>by omega) (fun q=>Nat.le_trans e (lb y q))⟩
    · exact ⟨x,List.mem_cons_of_mem _ hx,fun y h=>(List.mem_cons.mp h).elim (fun q=>by omega) (fun q=>lb y q)⟩
def shift (units:Bool) (a:Nat) : Nat := if units then 3*(a/3) else a
private theorem box {units thin : Bool} {ss : List Nat} {a b z w:Nat} (nd:ss.Nodup)
    (unit : units=true → ∀x∈ss,x%3≠0) (apart : thin=true → ∀x∈ss,x+1∉ss)
    (wide : w≤shift units a+b) (gap: 2*b≤a+3) (positive:0<b)
    (bounds : ∀x∈ss,z≤x ∧ x<z+w) (no:Narrow a b ss) : ss.length≤card units thin b := by
  cases ss with
  | nil=>exact Nat.zero_le _
  | cons v vs=>
    obtain ⟨m,hm,small⟩:=least v vs
    let d:=shift units a
    have da:d≤a:=by cases units <;> simp [d,shift] <;> omega
    have zmin: z≤m:=(bounds m hm).1
    let fold:=fun x:Nat=>if x<m+b then x else x-d
    have large (y) (hy:y∈v::vs) (late:m+b≤y) : m+a+2≤y:=by
      apply Classical.byContradiction; intro h
      exact no m hm y hy (by omega) (by omega)
    have cross (x) (hx:x∈v::vs) (low:x<m+b) (y) (hy:y∈v::vs) (up:m+b≤y) : x+2≤y-d:=by
      have gr:=large y hy up
      apply Classical.byContradiction; intro h
      exact no x hx y hy (by omega) (by omega)
    have fn (x) (hx:x∈v::vs) : m≤fold x ∧ fold x<m+b:=by
      have l:=small x hx;have t:=bounds x hx
      by_cases e:x<m+b
      · simpa [fold,e]
      · have g:=large x hx (by omega)
        change w≤d+b at wide
        simp only [fold,if_neg e];omega
    have distinct (x) (hx:x∈v::vs) (y) (hy:y∈v::vs) (eq:fold x=fold y) : x=y:=by
      by_cases ex:x<m+b <;> by_cases ey:y<m+b <;> simp only [fold,ex,ey,if_true,if_false] at eq
      · exact eq
      · have f:=cross x hx ex y hy (by omega);omega
      · have f:=cross y hy ey x hx (by omega);omega
      · have f:=large x hx (by omega);have h:=large y hy (by omega);omega
    let out:=(v::vs).map fold
    have un:out.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
      intro x y hx hy ne eq
      exact ne (distinct x hx y hy eq)))
    have no3 (on:units=true) (x) (mem:x∈out) : x%3≠0:=by
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp mem
      have h:=unit on y hy
      have dd:d=3*(a/3):=by simp [d,shift,on]
      by_cases ey:y<m+b
      · simpa [fold,ey] using h
      · have ge:=large y hy (by omega)
        simp only [fold,if_neg ey,dd];omega
    have dis (on:thin=true) (x) (mem:x∈out) (succ:x+1∈out) : False:=by
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp mem
      obtain ⟨y,hy,eq⟩:=List.mem_map.mp succ
      by_cases eu:u<m+b <;> by_cases ey:y<m+b <;> simp only [fold,eu,ey,if_true,if_false] at eq
      · exact apart on u hu (eq ▸ hy)
      · have g:=cross u hu eu y hy (by omega);omega
      · have g:=cross y hy ey u hu (by omega);omega
      · have g:=large u hu (by omega);have h:=large y hy (by omega)
        exact apart on u hu ((show y=u+1 by omega) ▸ hy)
    have bound:=geo un no3 dis m b (fun x hx=>by obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact fn y hy)
    simpa only [out,List.length_map] using bound
def bound (units thin:Bool) (a b w:Nat):Nat:=
  let p:=shift units a+b
  w/p*card units thin b+min (card units thin b) (card units thin (w%p))
theorem count {units thin:Bool} {a b z w:Nat} {ss:List Nat} (nd:ss.Nodup)
    (unit:units=true→∀x∈ss,x%3≠0) (apart:thin=true→∀x∈ss,x+1∉ss)
    (fit:2*b≤a+3) (pos:0<b) (bounds:∀x∈ss,z≤x ∧ x<z+w) (no:Narrow a b ss):
    ss.length≤bound units thin a b w:=by
  let p:=shift units a+b
  have pp:0<p:=by dsimp [p];omega
  have bins (q r:Nat) (hr:r≤p) (xs:List Nat) (du:xs.Nodup) (inc:xs⊆ss) (s:Nat)
      (bd:∀v∈xs,s≤v ∧ v<s+q*p+r) :
      xs.length≤q*card units thin b+min (card units thin b) (card units thin r):=by
    induction q generalizing s xs with
    | zero=>
      simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at bd ⊢
      exact Nat.le_min.mpr ⟨box du (fun e x h=>unit e x (inc h)) (fun e x h h2=>apart e x (inc h) (inc h2))
        hr fit pos bd (fun x hx y hy=>no x (inc hx) y (inc hy)),geo du (fun e x h=>unit e x (inc h))
        (fun e x h h2=>apart e x (inc h) (inc h2)) s r bd⟩
    | succ q ih=>
      rw [Nat.succ_mul]
      have eq:q*card units thin b+card units thin b+min (card units thin b) (card units thin r)=
          card units thin b+(q*card units thin b+min (card units thin b) (card units thin r)):=by omega
      rw [eq]
      apply OddSegment.pieces (c:=s+p) du bd
      · intro xs un sub loc
        have ib:xs⊆ss:=fun _ h=>inc (sub h)
        exact box un (fun e x h=>unit e x (ib h)) (fun e x h h2=>apart e x (ib h) (ib h2))
          (Nat.le_refl p) fit pos loc (fun x hx y hy=>no x (ib hx) y (ib hy))
      · intro xs un sub loc
        exact ih xs un (fun _ h=>inc (sub h)) (s+p) (fun v h=>by have e:=loc v h;rw [Nat.succ_mul] at e;omega)
  have eq:=Nat.mod_add_div w p
  have add:w/p*p=p*(w/p):=Nat.mul_comm ..
  exact bins (w/p) (w%p) (Nat.le_of_lt (Nat.mod_lt _ pp)) ss nd (fun _ h=>h) z (fun v h=>by have f:=bounds v h;omega)
end TargetSums.FreeGrid.Grid.FoldedBlocks
namespace TargetSums.FreeGrid.Grid.FoldedCounts
open PackedPairs ShortEdges ClusterPacking MatchingStock ShapeCounts
open FoldedBlocks (card)
def charge (units thin:Bool) (a b w:Nat):Nat:=
  let old:=cost (card units thin) a b w
  if 2*b≤a+3 then min old (FoldedBlocks.bound units thin a b w) else old
theorem chargeBound {units thin:Bool} {ss:List Nat} {a b z w:Nat}
    (nd:ss.Nodup) (kind:units=true→∀v∈ss,v%3≠0) (apart:thin=true→∀v∈ss,v+1∉ss)
    (pos:0<b) (fit:b≤a+1) (bounds:∀v∈ss,z≤v ∧ v<z+w) (no:Narrow a b ss):
    ss.length≤charge units thin a b w:=by
  have geom:Geometry (card units thin) ss:=by
    intro ys un sub j k loc
    exact FoldedBlocks.geo un (fun e x h=>kind e x (sub h)) (fun e x h h2=>apart e x (sub h) (sub h2)) j k loc
  have normal:=ClusterPacking.count geom fit nd (fun _ h=>h) z w bounds no
  by_cases good:2*b≤a+3
  · simpa only [charge,if_pos good] using Nat.le_min.mpr ⟨normal,FoldedBlocks.count nd kind apart good pos bounds no⟩
  · simpa [charge,good] using normal
def localCount (units:Bool) (low loss z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min (card units false w) (loss+card units true k+card units false (w-k))
def pairCount (units:Bool) (low loss a b z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min (band a b w) (loss+charge units true a b k+charge units false a b (w-k))
theorem ordinaryCount {all ss:List Nat} {units:Bool} {low loss z hi:Nat} (nd:ss.Nodup) (inc:ss⊆all)
    (pr:Prefix low loss all) (kind:units=true→∀v∈all,v%3≠0) (bounds:∀v∈ss,z≤v ∧ v<hi):ss.length≤localCount units low loss z hi:=by
  let k:=min low hi-z
  let aa:=IntervalCharge.below low ss
  let bb:=ss.filter (fun v=>!decide (v<low))
  have tot:aa.length+bb.length=ss.length:=split ss low
  have ai:aa⊆ss:=List.filter_sublist.subset
  have bi:bb⊆ss:=List.filter_sublist.subset
  obtain ⟨core,cs,cl,ap⟩:=pr aa (List.filter_sublist.nodup nd) (rangePart inc low)
  have coreB (v) (hv:v∈core):z≤v ∧ v<z+k:=by
    have f:=cs.subset hv
    have b:=bounds v (ai f)
    have l:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from f)).2
    dsimp [k];omega
  have c:=FoldedBlocks.geo (units:=units) (thin:=true) (cs.nodup (List.filter_sublist.nodup nd)) (fun e x h=>kind e x (inc (ai (cs.subset h)))) (fun _=>ap) z k coreB
  have d:=FoldedBlocks.geo (units:=units) (thin:=false) (List.filter_sublist.nodup nd:bb.Nodup) (fun e x h=>kind e x (inc (bi h))) (by intro h;cases h) (z+k) (hi-z-k) (by
    intro v hv
    have a:v∈ss ∧ ¬v<low:=by simpa [bb] using hv
    have b:=bounds v a.1;dsimp [k];omega)
  have full:=FoldedBlocks.geo (units:=units) (thin:=false) nd (fun e x h=>kind e x (inc h)) (by intro h;cases h) z (hi-z) (fun v hv=>by have b:=bounds v hv;omega)
  change bb.length≤card units false (hi-z-k) at d
  change ss.length≤min _ (loss+card units true k+card units false (hi-z-k))
  exact Nat.le_min.mpr ⟨full,by omega⟩
theorem pairsCount {all ss:List Nat} {units:Bool} {low loss z hi a b:Nat} (nd:ss.Nodup) (inc:ss⊆all)
    (pr:Prefix low loss all) (kind:units=true→∀v∈all,v%3≠0) (g0:12≤z) (g1:hi≤372) (pos:0<b) (fit:b≤a+1)
    (bounds:∀v∈ss,z≤v ∧ v<hi) (no:Narrow a b ss):ss.length≤pairCount units low loss a b z hi:=by
  let k:=min low hi-z
  let aa:=IntervalCharge.below low ss
  let bb:=ss.filter (fun v=>!decide (v<low))
  have tot:aa.length+bb.length=ss.length:=split ss low
  have ai:aa⊆ss:=List.filter_sublist.subset
  have bi:bb⊆ss:=List.filter_sublist.subset
  obtain ⟨core,cs,cl,ap⟩:=pr aa (List.filter_sublist.nodup nd) (rangePart inc low)
  have ci:core⊆ss:=fun _ h=>ai (cs.subset h)
  have cb (v) (hv:v∈core):z≤v ∧ v<z+k:=by
    have f:=cs.subset hv;have e:=bounds v (ci hv)
    have l:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from f)).2
    dsimp [k];omega
  have c:=chargeBound (units:=units) (thin:=true) (cs.nodup (List.filter_sublist.nodup nd)) (fun e x h=>kind e x (inc (ci h))) (fun _=>ap) pos fit cb
    (fun x hx y hy=>no x (ci hx) y (ci hy))
  have d:=chargeBound (units:=units) (thin:=false) (z:=z+k) (w:=hi-z-k) (List.filter_sublist.nodup nd:bb.Nodup) (fun e x h=>kind e x (inc (bi h))) (by intro h;cases h) pos fit (by
    intro v hv
    have a:v∈ss ∧ ¬v<low:=by simpa [bb] using hv
    have b:=bounds v a.1;dsimp [k];omega)
    (fun x hx y hy=>no x (bi hx) y (bi hy))
  have p:=wheel nd (z:=z) (w:=hi-z) g0 (by omega) pos fit (fun v hv=>by have e:=bounds v hv;omega) no
  change bb.length≤charge units false a b (hi-z-k) at d
  change ss.length≤min (band a b (hi-z)) (loss+charge units true a b k+charge units false a b (hi-z-k))
  exact Nat.le_min.mpr ⟨p,by omega⟩
end TargetSums.FreeGrid.Grid.FoldedCounts
namespace TargetSums.FreeGrid.Grid.FoldedArea
open PackedPairs ShortEdges MatchingStock ShapeCounts ClusterPacking
def endAt (t z r:Nat):=max z (min r t)
def region (units:Bool) (low loss a b z r t limit:Nat):Nat:=
  let cut:=endAt t z r
  min limit (FoldedCounts.pairCount units low loss a b z cut+FoldedCounts.localCount units low loss cut r)
theorem one {all xs:List Nat} {units:Bool} {low loss a b z r t limit:Nat}
    (nd:xs.Nodup) (inc:xs⊆all) (pr:Prefix low loss all) (kind:units=true→∀v∈all,v%3≠0) (l0:12≤z) (zr:z≤r) (endR:r≤372)
    (pos:0<b) (fit:b≤a+1) (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤limit)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→b≤y-x→y-x≤a+1→False):
    xs.length≤region units low loss a b z r t limit:=by
  let cut:=endAt t z r
  let aa:=IntervalCharge.below cut xs
  let bb:=xs.filter (fun v=>!decide (v<cut))
  have tot:aa.length+bb.length=xs.length:=split xs cut
  have asi:aa⊆xs:=List.filter_sublist.subset
  have bsi:bb⊆xs:=List.filter_sublist.subset
  have l:cut≤372:=by dsimp [cut,endAt];omega
  have enough:12≤cut:=by dsimp [cut,endAt];omega
  have aB (v) (hv:v∈aa):z≤v ∧ v<cut:=⟨(geo v (asi hv)).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩
  have aT (v) (hv:v∈aa):v<t:=by have e:=aB v hv;dsimp [cut,endAt] at e;omega
  have left:=FoldedCounts.pairsCount (ss:=aa) (List.filter_sublist.nodup nd) (fun _ h=>inc (asi h)) pr kind l0 l pos fit aB
    (fun x hx y hy=>no x (asi hx) (aT x hx) y (asi hy) (aT y hy))
  have right:=FoldedCounts.ordinaryCount (ss:=bb) (List.filter_sublist.nodup nd) (fun _ h=>inc (bsi h)) pr kind (z:=cut) (hi:=r) (by
    intro v hv
    have e:v∈xs ∧ ¬v<cut:=by simpa [bb] using hv
    exact ⟨by omega,(geo v e.1).2⟩)
  change aa.length≤FoldedCounts.pairCount units low loss a b z cut at left
  change bb.length≤FoldedCounts.localCount units low loss cut r at right
  change xs.length≤min limit (FoldedCounts.pairCount units low loss a b z cut+FoldedCounts.localCount units low loss cut r)
  exact Nat.le_min.mpr ⟨size,by omega⟩
end TargetSums.FreeGrid.Grid.FoldedArea
namespace TargetSums.FreeGrid.Grid.FoldedHole
open PackedPairs ShapeCounts ShapePlan MatchingStock ShortEdges
def cut (x z r:Nat):=max z (min x r)
def region (units:Bool) (low a b z r t lim:Nat):Nat:=
  min (FoldedArea.region units low 1 a b z r t lim)
      (FoldedArea.region units low 1 a b z (cut b z r) t lim+
       FoldedArea.region units low 1 a b (cut (a+2) z r) r t lim)
theorem one {all xs:List Nat} {units:Bool} {low a b z r t lim:Nat}
    (nd:xs.Nodup) (inc:xs⊆all) (pr:Prefix low 1 all) (kind:units=true→∀v∈all,v%3≠0) (l0:12≤z) (zr:z≤r) (r1:r≤372)
    (pos:0<b) (fit:b≤a+1) (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤lim)
    (hole:∀v∈xs,b≤v→v≤a+1→False)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→b≤y-x→y-x≤a+1→False):
    xs.length≤region units low a b z r t lim:=by
  have full:=FoldedArea.one nd inc pr kind l0 zr r1 pos fit geo size no
  let aa:=IntervalCharge.below b xs
  let bb:=xs.filter (fun v=>!decide (v<b))
  have tot:aa.length+bb.length=xs.length:=split xs b
  have asi:aa⊆xs:=List.filter_sublist.subset
  have bsi:bb⊆xs:=List.filter_sublist.subset
  have al:z≤cut b z r:=Nat.le_max_left ..
  have ar:cut b z r≤r:=by dsimp [cut];omega
  have bl:z≤cut (a+2) z r:=Nat.le_max_left ..
  have br:cut (a+2) z r≤r:=by dsimp [cut];omega
  have left:=FoldedArea.one (List.filter_sublist.nodup nd) (fun v h=>inc (asi h)) pr kind l0 al
      (Nat.le_trans ar r1) pos fit (fun v hv=>show z≤v ∧ v<cut b z r from by
        have e:=geo v (asi hv);have s:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from hv)).2
        dsimp [cut];omega) (show aa.length≤lim by omega) (fun x hx xt y hy yt=>no x (asi hx) xt y (asi hy) yt)
  have right:=FoldedArea.one (List.filter_sublist.nodup nd) (fun v h=>inc (bsi h)) pr kind (Nat.le_trans l0 bl) br r1
      pos fit (fun v hv=>show cut (a+2) z r≤v ∧ v<r from by
        have e:=geo v (bsi hv);have s:v∈xs ∧ ¬v<b:=by simpa [bb] using hv
        have d:a+2≤v:=Nat.lt_of_not_ge (hole v (bsi hv) (by omega))
        exact ⟨Nat.max_le.mpr ⟨e.1,Nat.le_trans (Nat.min_le_left ..) d⟩,e.2⟩) (show bb.length≤lim by omega) (fun x hx xt y hy yt=>no x (bsi hx) xt y (bsi hy) yt)
  change aa.length≤FoldedArea.region units low 1 a b z (cut b z r) t lim at left
  change bb.length≤FoldedArea.region units low 1 a b (cut (a+2) z r) r t lim at right
  exact Nat.le_min.mpr ⟨full,by omega⟩
end TargetSums.FreeGrid.Grid.FoldedHole
namespace TargetSums.FreeGrid.Grid.FoldedPlan
open PackedPairs ShortEdges ShapeCounts ShapePlan MatchingStock
open SinglePlan (cut)
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def region (units:Bool) (low a b z r t lim:Nat):Nat:=
  let l:=cut ((b+1)/2) z r
  let h:=cut ((a+1)/2+1) z r
  min (FoldedHole.region units low a b z r t lim)
    (FoldedHole.region units low a b z l t lim + (min 1 (h-l) + FoldedHole.region units low a b h r t lim))
def bound (units:Bool) (low T E F a b u:Nat):Nat:=
  min (ClusterPairs.cap units low a b u)
    (min (region units low a b 12 372 (12+u) 360)
         (region units low a b 12 T (12+u) F+region units low a b T 372 (12+u) (120-E)))
theorem one {all xs:List Nat} {units:Bool} {low a b z r t lim:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (pr:Prefix low 1 all) (kind:units=true→∀v∈all,v%3≠0)
    (z0:12≤z) (zr:z≤r) (r1:r≤372) (pos:0<b) (fit:b≤a+1)
    (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤lim)
    (skip:∀v∈xs,b≤v→v≤a+1→False)
    (unique:∀x∈xs,∀y∈xs,(b+1)/2≤x→x≤(a+1)/2→(b+1)/2≤y→y≤(a+1)/2→x=y)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→b≤y-x→y-x≤a+1→False):
    xs.length≤region units low a b z r t lim:=by
  let l:=cut ((b+1)/2) z r
  let h:=cut ((a+1)/2+1) z r
  have zl:z≤l:=Nat.le_max_left ..
  have lh:l≤h:=by dsimp [l,h,SinglePlan.cut];omega
  have hr:h≤r:=by dsimp [h,SinglePlan.cut];omega
  have subCap (ls:List Nat) (un:ls.Nodup) (sub:ls⊆xs):ls.length≤lim:=Nat.le_trans (un.length_le_of_subset sub) size
  have old {ss:List Nat} {j k:Nat} (un:ss.Nodup) (sub:ss⊆xs) (j0:12≤j) (jk:j≤k) (kr:k≤372)
      (loc:∀v∈ss,j≤v ∧ v<k):ss.length≤FoldedHole.region units low a b j k t lim:=
    FoldedHole.one un (fun v hv=>inc (sub hv)) pr kind j0 jk kr pos fit loc (subCap ss un sub)
      (fun v hv=>skip v (sub hv)) (fun x hx xt y hy yt=>no x (sub hx) xt y (sub hy) yt)
  apply Nat.le_min.mpr
  refine ⟨old nd (fun _ e=>e) z0 zr r1 geo,?_⟩
  apply OddSegment.pieces (c:=l) nd geo
  · intro ss un sub loc;exact old un sub z0 zl (by omega) loc
  · intro ss un sub loc
    apply OddSegment.pieces (c:=h) un loc
    · intro ss2 nu ib loc2
      have toXs:ss2⊆xs:=fun v hv=>sub (ib hv)
      have lims (v) (hv:v∈ss2):(b+1)/2≤v ∧ v≤(a+1)/2:=by
        have e:=loc2 v hv;have f:=geo v (toXs hv);dsimp [l,h,SinglePlan.cut] at e;omega
      have small:=count_blocks nu (fun _=>0) 0 1 (by intros;omega) (fun x hx y hy _=>
        unique x (toXs hx) y (toXs hy) (lims x hx).1 (lims x hx).2 (lims y hy).1 (lims y hy).2)
      have span:=ClusterPacking.ordinary ss2 ss2 nu (fun _ e=>e) l (h-l)
        (fun v hv=>by have e:=loc2 v hv;omega)
      exact Nat.le_min.mpr ⟨small,span⟩
    · intro right d mem bd;exact old d (fun _ hv=>sub (mem hv)) (by omega) hr r1 bd
theorem pick {all xs:List Nat} {ok:Nat→Prop} {units:Bool} {low T E F a b u:Nat}
    (fr:Frame ok 1 xs) (inc:xs⊆all) (geo:∀v∈all,12≤v ∧ v<372) (kind:units=true→∀v∈all,v%3≠0)
    (l0:12≤low) (s0:12≤T) (s1:T≤372) (sh:ShapePlan.Shape T E F all)
    (none:¬Has 2 (IntervalCharge.below low all)) (pos:0<b) (fit:b≤a+1)
    (many:bound units low T E F a b u<xs.length):
    GiftsRoute.Free xs 1 a b ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+1*g ∧ b≤g ∧ g≤a+1 ∧ x+1*b<W+u:=by
  by_cases free:GiftsRoute.Free xs 1 a b
  · exact Or.inl free
  right
  by_cases short:ClusterPairs.cap units low a b u<xs.length
  · exact ClusterPairs.pick fr inc geo kind l0 (fun h=>none (MatchingStock.two h)) pos fit short
  let hit:=∃x∈xs,x<12+u ∧ ∃y∈xs,y<12+u ∧ b≤y-x ∧ y-x≤a+1
  by_cases yes:hit
  · obtain ⟨x,hx,xt,y,hy,yt,lb,ub⟩:=yes
    have rm:y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr hy
    exact ⟨x,y,y-x,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase rm).cons x),by omega,lb,ub,by change x+1*b<12+u;omega⟩
  have hole (v) (hv:v∈xs) (lo:b≤v) (hi:v≤a+1):False:=free (GiftsRoute.one hv (g:=v) (by omega) lo hi)
  have unique (x) (hx:x∈xs) (y) (hy:y∈xs) (l:(b+1)/2≤x) (u:x≤(a+1)/2) (l2:(b+1)/2≤y) (u2:y≤(a+1)/2):x=y:=by
    apply Classical.byContradiction;intro ne
    exact free (GiftsRoute.two hx hy ne (g:=x+y) (by omega) (by omega) (by omega))
  have no (x) (hx:x∈xs) (xt:x<12+u) (y) (hy:y∈xs) (yt:y<12+u) (lb:b≤y-x) (ub:y-x≤a+1):False:=
    yes ⟨x,hx,xt,y,hy,yt,lb,ub⟩
  have limited:xs.length≤360:=ClusterPacking.ordinary xs xs fr.nodup (fun _ h=>h) 12 360 (fun v hv=>geo v (inc hv))
  have full:=one fr.nodup inc (MatchingStock.of_few none) kind (Nat.le_refl 12) (by decide) (Nat.le_refl 372)
      pos fit (fun v hv=>geo v (inc hv)) limited hole unique no
  let aa:=IntervalCharge.below T xs
  let bb:=xs.filter (fun v=>!decide (v<T))
  have tot:aa.length+bb.length=xs.length:=split xs T
  have asi:aa⊆xs:=List.filter_sublist.subset
  have bsi:bb⊆xs:=List.filter_sublist.subset
  have an:aa.Nodup:=List.filter_sublist.nodup fr.nodup
  have bn:bb.Nodup:=List.filter_sublist.nodup fr.nodup
  have ac:=Nat.le_trans (an.length_le_of_subset (rangePart inc T)) sh.1
  have bsub:bb⊆all.filter (fun v=>!decide (v<T)):=fun _ hv=>List.mem_filter.mpr ⟨inc (bsi hv),(List.mem_filter.mp hv).2⟩
  have bc:=Nat.le_trans (bn.length_le_of_subset bsub) sh.2
  have left:=one an (fun v h=>inc (asi h)) (MatchingStock.of_few none) kind (Nat.le_refl 12) s0 s1 pos fit
    (fun v hv=>⟨(geo v (inc (asi hv))).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩) ac
    (fun v hv=>hole v (asi hv)) (fun x hx y hy=>unique x (asi hx) y (asi hy)) (fun x hx xt y hy yt=>no x (asi hx) xt y (asi hy) yt)
  have right:=one bn (fun v h=>inc (bsi h)) (MatchingStock.of_few none) kind s0 s1 (Nat.le_refl 372) pos fit
    (fun v hv=>by
      have e:v∈xs ∧ ¬v<T:=by simpa [bb] using hv
      exact ⟨by omega,(geo v (inc (bsi hv))).2⟩) bc
    (fun v hv=>hole v (bsi hv)) (fun x hx y hy=>unique x (bsi hx) y (bsi hy)) (fun x hx xt y hy yt=>no x (bsi hx) xt y (bsi hy) yt)
  exact False.elim (by unfold bound at many;omega)
end TargetSums.FreeGrid.Grid.FoldedPlan
namespace TargetSums.FreeGrid.Grid.BlendedBank
open PackedPairs Nine
open SiteCharges (Profile)
def credit (low T E F:Nat) (q:Profile):=IntervalCharge.total (fun t=>min (ShapeWallet.cap low 1 T E F t) (ClusterPairs.full true (372-t))) q
end TargetSums.FreeGrid.Grid.BlendedBank
namespace TargetSums.FreeGrid.Grid.FoldedBank
open PackedPairs Nine
open SiteCharges (Profile)
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def remaining [Policy] (steps:Nat):=H-4-2*steps
def Route [Policy] (units:Bool) (low T E F:Nat) (pay:Profile→Nat) (r:List (Nat×Nat))
    (q0 q1 q2:Profile) (limit b1 b2 lo hi:Nat):Prop:=
  SingleRoute.valid (FoldedPlan.bound units low T E F) r 2 (H-4)=true ∧
  hi≤2*W+(remaining r.length)*W+triangle (remaining r.length)+endWidth r 2 ∧
  limit≤lo ∧ pay q0+SiteCharges.fees q0 1 r≤4*limit+3 ∧
  pay q1+SiteCharges.fees q1 1 r≤b1 ∧ pay q2+SiteCharges.fees q2 1 r≤b2 ∧
  OrderedEndpoint.Stop M W (endWidth r 2) (remaining r.length) limit b1 b2 q1 q2 lo hi
theorem by_route [Policy] {units:Bool} {all:List Nat} {low T E F:Nat}
    (geo:∀v∈all,12≤v ∧ v<372) (kind:units=true→∀v∈all,v%3≠0)
    (spl:12≤T) (sph:T≤372) (shape:ShapePlan.Shape T E F all) (l0:12≤low)
    (no:¬MatchingStock.Has 2 (IntervalCharge.below low all))
    {lo hi n:Nat} (lower:lo≤n) (upper:n≤hi) (sched:List (Nat×Nat)) {q0 q1 q2:Profile} {limit b1 b2:Nat}
    {pay:Profile→Nat} (route:Route units low T E F pay sched q0 q1 q2 limit b1 b2 lo hi)
    (table:OrderedEndpoint.Ready units M W (endWidth sched 2) (remaining sched.length) lo hi)
    (start:MatchingStarts.Starts 2 (fun x=>x∈all) pay):Made (fun x=>x∈all) [] n:=by
  obtain ⟨pool,init,base,frame,slots,pg,ilen,isum,idup,ibounds,charged⟩:=start
  obtain ⟨yes,high,cheap,cost0,cost1,cost2,stop⟩:=route
  let l:=remaining sched.length
  let a:=endWidth sched 2
  have choice {xs:List Nat} {a b u:Nat} (fr:Frame (fun x=>x∈all) 1 xs) (inside:xs⊆all) (pos:0<b)
      (fit:b≤a+1) (cap:u≤360) (enough:FoldedPlan.bound units low T E F a b u<xs.length):
      GiftsRoute.Free xs 1 a b ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+1*g ∧ b≤g ∧ g≤a+1 ∧ x+1*b<W+u:=by
    exact FoldedPlan.pick fr inside geo kind l0 spl sph shape no pos fit enough
  obtain ⟨ys,top,fy,sub,sz,le,_,account,progress⟩:=
    GiftsRoute.run 1 (FoldedPlan.bound units low T E F) (@choice) sched 2 (H-4) yes frame
      (fun v h=>frame.good v h) slots pg
  have count:l≤ys.length:=by dsimp [l,remaining];omega
  let stock:=ys.take l
  have take:stock.Sublist ys:=List.take_sublist ..
  have length:stock.length=l:=by simp [stock,List.length_take,Nat.min_eq_left count]
  have prog:Prog (fun x=>x∈all) stock top 1 a:=by
    intro i hi
    obtain ⟨xs,un,m,tot⟩:=progress i hi
    exact ⟨xs,un,fun x hx=>⟨(m x hx).1,fun h=>(m x hx).2 (take.subset h)⟩,tot⟩
  have valid (x:Nat) (hx:x∈stock):x∈all ∧ W≤x ∧ x<M:=by
    have h:=fy.bound x (take.subset hx)
    exact ⟨fy.good x (take.subset hx),by simpa using h⟩
  have gross:=distinct_weight (w:=W) (take.nodup fy.nodup) (fun v hv=>(valid v hv).2.1)
  have seedMass:=sum_ge (v:=W) (xs:=init) (fun x hx=>(ibounds x (List.mem_append_left _ hx)).1)
  rw [length] at gross
  rw [ilen,isum] at seedMass
  have rate (q:Profile):4*top+SiteCharges.mass q stock≤pay q+SiteCharges.fees q 1 sched:=by
    have left:=account q
    have init:=charged q
    have paid:=SiteCharges.mass_sub q take
    omega
  have estimate:=rate q0
  have up:top≤limit:=by omega
  change hi≤2*W+l*W+triangle l+a at high
  exact OrderedEndpoint.finish stop table up (Nat.le_trans up cheap) lower upper stock length (take.nodup fy.nodup)
    (Nat.le_trans (rate q1) cost1) (Nat.le_trans (rate q2) cost2) valid kind (by change n≤top+a+stock.sum;omega) prog
theorem use_row [Policy] {units:Bool} {n low T E F up lo hi b1 b2 lim:Nat} {q0 q1 q2:Profile}
    (left:lo≤n) (right:n≤hi) (all:List Nat) (nd:all.Nodup) (many:H≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (per:∀v∈all,permitted W v) (l0:12≤low)
    (spl:12≤T) (sph:T≤372) (shape:ShapePlan.Shape T E F all)
    (before:¬MatchingStock.Has 2 (IntervalCharge.below low all))
    (kind:units=true→∀v∈all,v%3≠0) (after:MatchingStock.Has 2 (IntervalCharge.below up all))
    (credit:Profile→Nat) (wallet:∀q,SiteCharges.mass q all≤credit q)
    (route:List (Nat×Nat)) (rules:Route units low T E F (MatchingStarts.pay 2 (up-2) credit) route q0 q1 q2 lim b1 b2 lo hi)
    (table:OrderedEndpoint.Ready units M W (endWidth route 2) (remaining route.length) lo hi):Made (fun x=>x∈all) [] n:=by
  have bounds (v) (hv:v∈all):12≤v ∧ v<372 ∧ permitted W v:=⟨(geo v hv).1,(geo v hv).2,per v hv⟩
  exact by_route geo kind spl sph shape l0 before left right route rules table (MatchingStarts.starts all nd many bounds after credit wallet)
end TargetSums.FreeGrid.Grid.FoldedBank
namespace TargetSums.FreeGrid.Grid.SinglePrice
open PackedPairs
open SiteCharges (Profile)
theorem unit {all:List Nat} {low T E F:Nat} (nd:all.Nodup) (geo:∀v∈all,12≤v ∧ v<372)
    (shape:ShapePlan.Shape T E F all) (before:¬MatchingStock.Has 2 (IntervalCharge.below low all))
    (kind:∀v∈all,v%3≠0) (q:Profile):SiteCharges.mass q all≤BlendedBank.credit low T E F q:=by
      apply IntervalCharge.bound _ _ q
      intro t
      apply Nat.le_min.mpr
      refine ⟨ShapeWallet.count nd geo shape (MatchingStock.of_few before) t,?_⟩
      let ss:=all.filter (fun v=>decide (t≤v))
      have inc:ss⊆all:=List.filter_sublist.subset
      apply ClusterPairs.full_geo (fun _=>kind) ss (List.filter_sublist.nodup nd) inc t (372-t)
      intro v hv
      have ft:=of_decide_eq_true (List.mem_filter.mp hv).2
      have rr:=geo v (inc hv);omega
end TargetSums.FreeGrid.Grid.SinglePrice
namespace TargetSums.FreeGrid.Grid.PriceSegments
open PackedPairs SiteCharges
def check (q:Profile) (gap price cap:Nat):Nat→List Nat→Bool
  | lo,[]=>decide (cap<lo)
  | lo,u::us=>decide (lo≤u ∧ 4*u≤price+value q lo+value q (lo+gap)) && check q gap price cap (u+1) us
theorem bounded {q:Profile} {gap price cap lo:Nat} {stops:List Nat} (yes:check q gap price cap lo stops=true)
    (x:Nat) (low:lo≤x) (high:x≤cap):4*x≤price+value q x+value q (x+gap):=by
  induction stops generalizing lo with
  | nil=>
    have e:cap<lo:=of_decide_eq_true yes
    omega
  | cons u us ih=>
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp yes
    obtain ⟨l,charge⟩:=of_decide_eq_true a
    by_cases within:x≤u
    · have l1:=mono q low
      have l2:=mono q (Nat.add_le_add_right low gap)
      omega
    · exact ih b (by omega)
theorem fee_bound (q:Profile) (lo cap gap price:Nat) (stops:List Nat)
    (yes:check q gap price cap lo stops=true):fee q lo cap gap≤price:=by
  have run (xs:List Nat) (h:∀v∈xs,lo≤v ∧ v≤cap):highest q gap xs≤price:=by
    induction xs with
    | nil=>exact Nat.zero_le _
    | cons x xs ih=>
      have e:=h x List.mem_cons_self
      have a:=bounded yes x e.1 e.2
      exact Nat.max_le.mpr ⟨by omega,ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))⟩
  apply run
  intro v hv
  obtain ⟨i,lt,eq⟩:=List.mem_range'.mp hv
  omega
theorem step [Setting] (q:Profile) (d b u:Nat) (tail:List (Nat×Nat)) (one rest:Nat)
    (first:fee q W (W+u-d*b-1) (d*b)≤one) (next:fees q d tail≤rest):
    fees q d ((b,u)::tail)≤one+rest:=Nat.add_le_add first next
theorem total [Setting] (q:Profile) (k cap cash one wallet later:Nat) (credit:Profile→Nat) (r:List (Nat×Nat))
    (first:fee q 12 cap 1≤one) (funds:credit q=wallet) (more:fees q 1 r≤later)
    (sum:k*one+wallet+later≤cash):k*fee q 12 cap 1+credit q+fees q 1 r≤cash:=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k first) (Nat.le_of_eq funds)) more) sum
end TargetSums.FreeGrid.Grid.PriceSegments

namespace TargetSums.FreeGrid.Grid.PriceSegments
open PackedPairs SiteCharges

def routeCheck [Setting] (q : Profile) (d : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Nat → Bool
  | [], [], _ => true
  | (b, u) :: steps, (price, stops) :: witnesses, budget =>
      check q (d * b) price (W + u - d * b - 1) W stops &&
      decide (price ≤ budget) && routeCheck q d steps witnesses (budget - price)
  | _, _, _ => false

theorem route_bound [Setting] (q : Profile) (d : Nat) (steps : List (Nat × Nat))
    (witnesses : List (Nat × List Nat)) (budget : Nat)
    (yes : routeCheck q d steps witnesses budget = true) : fees q d steps ≤ budget := by
  induction steps generalizing witnesses budget with
  | nil => exact Nat.zero_le _
  | cons step steps ih =>
    obtain ⟨b, u⟩ := step
    cases witnesses with
    | nil => simp [routeCheck] at yes
    | cons segment witnesses =>
      obtain ⟨price, stops⟩ := segment
      simp only [routeCheck, Bool.and_eq_true, decide_eq_true_eq] at yes
      obtain ⟨⟨checked, fits⟩, remaining⟩ := yes
      have first := fee_bound q W (W + u - d * b - 1) (d * b) price stops checked
      have later := ih witnesses (budget - price) remaining
      change fee q W (W + u - d * b - 1) (d * b) + fees q d steps ≤ budget
      omega

end TargetSums.FreeGrid.Grid.PriceSegments

namespace TargetSums.FreeGrid.Grid.PriceSegments
open PackedPairs SiteCharges

/-- At a left endpoint the profile is a lower bound for every later site's charge.
    Extend to the last site this lower bound pays for. -/
def paidStops (q : Profile) (gap price cap : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, lo =>
    if cap < lo then [] else
      let stop := min cap ((price + value q lo + value q (lo + gap)) / 4)
      if stop < lo then [] else stop :: paidStops q gap price cap fuel (stop + 1)

def paidRoute [Setting] (q : Profile) :
    List (Nat × Nat) → List Nat → List (Nat × List Nat)
  | (b, u) :: steps, price :: prices =>
    let cap := W + u - b - 1
    (price, paidStops q b price cap (u + 1) W) :: paidRoute q steps prices
  | _, _ => []

def paid [Setting] (q : Profile) (k cap cash one : Nat) (credit : Profile → Nat)
    (r : List (Nat × Nat)) (prices : List Nat) : Bool :=
  check q 1 one cap 12 (paidStops q 1 one cap (cap + 1) 12) &&
  routeCheck q 1 r (paidRoute q r prices) prices.sum &&
  decide (k * one + credit q + prices.sum ≤ cash)

theorem paid_bound [Setting] (q : Profile) (k cap cash one : Nat) (credit : Profile → Nat)
    (r : List (Nat × Nat)) (prices : List Nat) (yes : paid q k cap cash one credit r prices = true) :
    k * fee q 12 cap 1 + credit q + fees q 1 r ≤ cash := by
  obtain ⟨h, budget⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp h
  exact total q k cap cash one (credit q) prices.sum credit r
    (fee_bound q 12 cap 1 one _ first) rfl (route_bound q 1 r _ prices.sum later) (of_decide_eq_true budget)

end TargetSums.FreeGrid.Grid.PriceSegments

namespace TargetSums.FreeGrid.Grid.DifferenceBank
open PackedPairs TargetSums.OddPairMatching
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
structure Step where
  gap : Nat
  ceiling : Nat
  edges : List Edge
def affordable (bank:List Nat) (step:Step) (width left:Nat):Prop:=
  0<step.gap ∧ step.gap≤width+1 ∧ (verts step.edges).Nodup ∧
  (∀e∈step.edges,e.1∈bank ∧ e.2∈bank ∧ e.2=e.1+step.gap ∧ e.1≤step.ceiling) ∧
  bank.length<left+step.edges.length
instance (bank:List Nat) (step:Step) (width left:Nat):Decidable (affordable bank step width left):=by unfold affordable;infer_instance
def checked (bank:List Nat):List Step→Nat→Nat→Bool
  | [],_,_=>true
  | h::t,a,l=>decide (affordable bank h a l) && checked bank t (a+h.gap) (l-2)
def cost:List Step→Nat | []=>0 | h::t=>h.ceiling+cost t
def total:List Step→Nat | []=>0 | h::t=>h.gap+total t
private theorem find_edge {bank pool:List Nat} (nd:pool.Nodup) (sub:pool⊆bank) {s:Step} {a l:Nat}
    (yes:affordable bank s a l) (many:l≤pool.length):
    ∃e∈s.edges,e.1∈pool ∧ e.2∈pool:=by
  classical
  obtain ⟨_,_,edges,good,room⟩:=yes
  obtain ⟨miss,perm⟩:=extract nd sub
  have cnt:=perm.length_eq
  rw [List.length_append] at cnt
  apply Classical.byContradiction;intro none
  let pick:=fun e:Edge=>if e.1∈pool then e.2 else e.1
  have choice:=choose_sub s.edges pick (by intro e;dsimp [pick];split <;> simp)
  have absent:(s.edges.map pick)⊆miss:=by
    intro v hv
    obtain ⟨e,he,eq⟩:=List.mem_map.mp hv
    have both:=good e he
    have within:pick e∈bank:=by
      dsimp [pick];split
      · exact both.2.1
      · exact both.1
    have no:pick e∉pool:=by
      dsimp [pick];split
      · intro h;exact none ⟨e,he,by assumption,h⟩
      · assumption
    exact eq ▸ (List.mem_append.mp (perm.subset within)).resolve_left no
  have bound: (s.edges.map pick).length≤miss.length:=(choice.nodup edges).length_le_of_subset absent
  rw [List.length_map] at bound;omega
theorem run {bank:List Nat} (jobs:List Step) {pool:List Nat} {ok:Nat→Prop} {base a l:Nat}
    (yes:checked bank jobs a l=true) (nd:pool.Nodup) (sub:pool⊆bank) (many:l≤pool.length)
    (good:∀v∈pool,ok v) (program:Prog ok pool base 1 a):
    ∃tail top,tail.Nodup ∧ tail⊆pool ∧ top≤base+cost jobs ∧
    base+a+pool.sum≤top+(a+total jobs)+tail.sum+cost jobs ∧ Prog ok tail top 1 (a+total jobs):=by
  induction jobs generalizing pool base a l with
  | nil=>exact ⟨pool,base,nd,fun _ h=>h,by simp [cost],by simp [cost,total],by simpa [total] using program⟩
  | cons s jobs ih=>
    obtain ⟨first,more⟩:=Bool.and_eq_true_iff.mp yes
    have spec:=of_decide_eq_true first
    obtain ⟨⟨x,y⟩,site,hx,hy⟩:=find_edge nd sub spec many
    obtain ⟨_,_,eq,small⟩:=spec.2.2.2.1 _ site
    change y=x+s.gap at eq
    change x≤s.ceiling at small
    have pos:=spec.1
    have two:[x,y].Nodup:=by simp;omega
    obtain ⟨pool',perm⟩:=extract two (show [x,y]⊆pool by intro v hv;simpa using (show v=x ∨ v=y by simpa using hv).elim (fun e=>e ▸ hx) (fun e=>e ▸ hy))
    have next:Prog ok pool' (base+x) 1 (a+s.gap):=
      grow_pair perm nd (good x hx) (good y hy) (by simpa using eq) spec.2.1 program
    have number:=perm.length_eq
    have mass:=perm.sum_nat
    simp only [List.length_append,List.length_cons,List.length_nil,List.sum_append,List.sum_cons,List.sum_nil] at number mass
    have inc:pool'⊆pool:=fun v hv=>perm.symm.subset (List.mem_append_right _ hv)
    have du:pool'.Nodup:=(List.nodup_append.mp (perm.nodup_iff.mp nd)).2.1
    obtain ⟨tail,top,dt,into,fee,lower,pg⟩:=ih more du (fun v hv=>sub (inc hv)) (by omega) (fun v hv=>good v (inc hv)) next
    refine ⟨tail,top,dt,fun v hv=>inc (into hv),by simp only [cost];omega,by simp only [total,cost];omega,?_⟩
    simpa only [total,Nat.add_assoc] using pg
end TargetSums.FreeGrid.Grid.DifferenceBank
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
namespace TargetSums.FreeGrid.Grid.TinyUnitStarts
open PackedPairs ShortEdges ShiftColor
private theorem capacity {core:List Nat} (nd:core.Nodup) (info:∀v∈core,12≤v ∧ v<57 ∧ v%3≠0)
    (one:∀v∈core,v+1∉core) (two:∀v∈core,v+2∉core) (three:∀v∈core,v+3∉core):core.length≤10:=by
  let box:=fun v:Nat=>2*((v-13)/9)+((v-13)%9)/4
  have last (v) (h:v∈core):(v-13)%9≤7:=by have e:=info v h;omega
  apply count_blocks nd box 0 10
  · intro v hv;have e:=info v hv;have t:=last v hv;dsimp [box];omega
  · intro x hx y hy eq
    have a:=info x hx;have b:=info y hy;have c:=last x hx;have d:=last y hy
    dsimp [box] at eq
    have g1:=one x hx;have g2:=two x hx;have g3:=three x hx
    have h1:=one y hy;have h2:=two y hy;have h3:=three y hy
    have diff:x=y ∨ x+1=y ∨ x+2=y ∨ x+3=y ∨ y+1=x ∨ y+2=x ∨ y+3=x:=by omega
    rcases diff with e|e|e|e|e|e|e
    · exact e
    · exact False.elim (g1 (e ▸ hy))
    · exact False.elim (g2 (e ▸ hy))
    · exact False.elim (g3 (e ▸ hy))
    · exact False.elim (h1 (e ▸ hx))
    · exact False.elim (h2 (e ▸ hx))
    · exact False.elim (h3 (e ▸ hx))
theorem seeds {all:List Nat} (nd:all.Nodup) (many:119≤all.length) (geo:∀v∈all,12≤v ∧ v<372)
    (un:∀v∈all,v%3≠0) (no:¬Edges 1 all):
    ∃pool:List Nat,pool.Nodup ∧ pool⊆all ∧ 13≤pool.length ∧ (∀v∈pool,v<57) ∧ (Edges 2 pool ∨ Edges 3 pool):=by
  obtain ⟨a,asub,al,one⟩:=erase 1 (by decide) all nd no
  let low:=a.filter (fun v=>decide (v<57))
  let high:=a.filter (fun v=>!decide (v<57))
  have sizes:low.length+high.length=a.length:=by simpa [low,high] using (List.filter_append_perm (fun v:Nat=>decide (v<57)) a).length_eq
  have block:=blocks_of_short one (Or.inr (fun v h=>un v (asub.subset h)))
  have hh (v) (hv:v∈high):v∈a ∧ 57≤v:=by simpa [high] using hv
  have cap:high.length≤105:=count_blocks (List.filter_sublist.nodup (asub.nodup nd)) (·/3) 19 105
    (fun v hv=>by have m:=hh v hv;have b:=geo v (asub.subset m.1);omega)
    (fun x hx y hy=>block x (hh x hx).1 y (hh y hy).1)
  have ld:low.Nodup:=List.filter_sublist.nodup (asub.nodup nd)
  have into:low⊆a:=List.filter_sublist.subset
  have small (v) (hv:v∈low):v<57:=of_decide_eq_true (List.mem_filter.mp hv).2
  refine ⟨low,ld,fun _ h=>asub.subset (into h),by omega,small,?_⟩
  by_cases easy:Edges 2 low
  · exact Or.inl easy
  right
  apply Classical.byContradiction;intro no3
  obtain ⟨b,bs,bl,two⟩:=erase 2 (by decide) low ld easy
  have nb:¬Edges 3 b:=by rintro ⟨x,y,du,s⟩;exact no3 ⟨x,y,du,fun _ h=>bs.subset (s h)⟩
  obtain ⟨c,cs,cl,three⟩:=erase 3 (by decide) b (bs.nodup ld) nb
  have sub:c⊆low:=(cs.trans bs).subset
  have m:=capacity ((cs.trans bs).nodup ld) (fun v h=>
    ⟨(geo v (asub.subset (into (sub h)))).1,small v (sub h),un v (asub.subset (into (sub h)))⟩)
    (fun v h g=>one v (into (sub h)) (into (sub g))) (fun v h g=>two v (cs.subset h) (cs.subset g)) three
  omega
end TargetSums.FreeGrid.Grid.TinyUnitStarts
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
private def strongEvenRoute:List (Nat×Nat):=[(1,124),(2,128),(3,117),(7,138),(10,120),(23,141),(47,168),(93,169)]
theorem evenStock119 {n:Nat} (lo:3836≤n) (hi:n≤6442) {c:Nat→Fin 3} {k:Fin 3}
    {xs:List Nat} (nd:xs.Nodup) (many:119≤xs.length) (sites:Sites xs c k) (even:∀v∈xs,v%2=0):Represented n c:=by
  letI : Policy:=⟨119,true⟩
  have stock:Stocked n c k xs:=by
    refine ⟨many,nd,?_⟩
    intro v hv;have s:=sites v hv
    exact ⟨⟨by omega,by omega,s.2.2⟩,s.1,s.2.1,Or.inl rfl⟩
  have checked:GridEven.cutTrip 1 strongEvenRoute 0 0=true:=by decide +kernel
  have low:4*GridEven.tripCost 1 strongEvenRoute≤3836:=by decide +kernel
  have high:6442≤2*((H-strongEvenRoute.length)*GridEven.EW+triangle (H-strongEvenRoute.length)+GridEven.EM):=by decide +kernel
  by_cases parity:n%2=0
  · exact GridEven.even_band lo hi strongEvenRoute checked low high stock even (o:=0) (Or.inl ⟨rfl,parity⟩)
  · have p:n%2=1:=by omega
    apply Classical.byContradiction;intro no
    obtain ⟨m,ne⟩:=(show ∀k:Fin 3,∃m:Fin 3,m≠k by decide) k
    obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.FreeGrid.localized_odd_sums.2 n (by omega) p c no m
    obtain ⟨v,hv,col⟩:=both k ne.symm
    have h:=loc v hv
    exact no (GridEven.even_band lo hi strongEvenRoute checked low high stock even (Or.inr ⟨p,h.1,h.2.2.1,col⟩))
end TargetSums.FreeGrid.Grid.ShiftColor
namespace TargetSums.FreeGrid.Grid.FoldedBank
open PackedPairs SiteCharges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩

theorem priced [Policy] {units : Bool} {low T E F cap : Nat} {credit : Profile → Nat}
    {r : List (Nat × Nat)} {q0 q1 q2 : Profile} {limit b1 b2 lo hi : Nat}
    (p0 p1 p2 : Nat) (fees0 fees1 fees2 : List Nat)
    (valid : SingleRoute.valid (FoldedPlan.bound units low T E F) r 2 (H-4) = true)
    (size : hi≤2*W+(remaining r.length)*W+triangle (remaining r.length)+endWidth r 2) (cheap : limit≤lo)
    (first : PriceSegments.paid q0 2 cap (4*limit+3) p0 credit r fees0 = true)
    (second : PriceSegments.paid q1 2 cap b1 p1 credit r fees1 = true)
    (third : PriceSegments.paid q2 2 cap b2 p2 credit r fees2 = true)
    (stop : OrderedEndpoint.Stop M W (endWidth r 2) (remaining r.length) limit b1 b2 q1 q2 lo hi) :
    Route units low T E F (MatchingStarts.pay 2 cap credit) r q0 q1 q2 limit b1 b2 lo hi :=
  ⟨valid,size,cheap,PriceSegments.paid_bound _ _ _ _ _ _ _ _ first,
   PriceSegments.paid_bound _ _ _ _ _ _ _ _ second,PriceSegments.paid_bound _ _ _ _ _ _ _ _ third,
   stop⟩

end TargetSums.FreeGrid.Grid.FoldedBank

namespace TargetSums.FreeGrid.Grid.FoldedUnit
open PackedPairs MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨119,true⟩
abbrev UnitRow (low up E F : Nat) := ∀ {n : Nat}, 4402≤n → n≤4738 → ∀ all : List Nat,
  all.Nodup → 119≤all.length → (∀v∈all,12≤v ∧ v<372) → (∀v∈all,v%3≠0) →
  ShapePlan.Shape 192 E F all → ¬Has 2 (IntervalCharge.below low all) →
  Has 2 (IntervalCharge.below up all) → Made (fun v=>v∈all) [] n
end TargetSums.FreeGrid.Grid.FoldedUnit
namespace TargetSums.FreeGrid.Grid.FoldedUnit
open PackedPairs ShortEdges SiteCharges MatchingStock
theorem table0:OrderedEndpoint.Ready true 372 12 141 99 4402 4738:=by decide +kernel
theorem table1:OrderedEndpoint.Ready true 372 12 162 93 4402 4738:=by decide +kernel
theorem table2:OrderedEndpoint.Ready true 372 12 136 99 4402 4738:=by decide +kernel
theorem table3:OrderedEndpoint.Ready true 372 12 137 99 4402 4738:=by decide +kernel
theorem table4:OrderedEndpoint.Ready true 372 12 136 99 4402 4738:=by decide +kernel
theorem table5:OrderedEndpoint.Ready true 372 12 137 97 4402 4738:=by decide +kernel
theorem table6:OrderedEndpoint.Ready true 372 12 137 97 4402 4738:=by decide +kernel
theorem table7:OrderedEndpoint.Ready true 372 12 168 91 4402 4738:=by decide +kernel
theorem table8:OrderedEndpoint.Ready true 372 12 165 95 4402 4738:=by decide +kernel
theorem table9:OrderedEndpoint.Ready true 372 12 164 95 4402 4738:=by decide +kernel
theorem table10:OrderedEndpoint.Ready true 372 12 169 97 4402 4738:=by decide +kernel
theorem table11:OrderedEndpoint.Ready true 372 12 172 99 4402 4738:=by decide +kernel
theorem table12:OrderedEndpoint.Ready true 372 12 168 91 4402 4738:=by decide +kernel
theorem table13:OrderedEndpoint.Ready true 372 12 165 95 4402 4738:=by decide +kernel
theorem table14:OrderedEndpoint.Ready true 372 12 171 95 4402 4738:=by decide +kernel
theorem table15:OrderedEndpoint.Ready true 372 12 168 89 4402 4738:=by decide +kernel
theorem table16:OrderedEndpoint.Ready true 372 12 175 93 4402 4738:=by decide +kernel
theorem table17:OrderedEndpoint.Ready true 372 12 167 97 4402 4738:=by decide +kernel
theorem table18:OrderedEndpoint.Ready true 372 12 166 97 4402 4738:=by decide +kernel
theorem table19:OrderedEndpoint.Ready true 372 12 170 91 4402 4738:=by decide +kernel
theorem table20:OrderedEndpoint.Ready true 372 12 160 93 4402 4738:=by decide +kernel
theorem table21:OrderedEndpoint.Ready true 372 12 164 91 4402 4738:=by decide +kernel
theorem table22:OrderedEndpoint.Ready true 372 12 160 93 4402 4738:=by decide +kernel
end TargetSums.FreeGrid.Grid.FoldedUnit
namespace TargetSums.FreeGrid.Grid.FoldedUnit
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨119,true⟩
namespace LocalFoldedUnitRow0
private def r:List (Nat×Nat):=[(3,282),(6,299),(7,243),(9,234),(15,249),(21,243),(30,255),(48,276)]
private def q0:Profile:=[]
private def q1:Profile:=[(224,8),(228,64),(238,110),(352,1),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,3),(366,3),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 0 11 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 12 192 0 11)) r q0 q1 q2 2770 26046 11080 4402 4738:=
  FoldedBank.priced 1480 1044 1480 [1160,1216,988,944,980,932,944,956] [884,876,872,864,840,816,780,718] [1160,1216,988,944,980,932,944,956]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[274],[275],[276],[277],[277],[278],[279],[280],[281],[282],[283],[284]] (by decide +kernel))
theorem row0 : UnitRow 12 372 0 11 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 0 11) (SinglePrice.unit nd geo sh before kind) r route_ok table0
end LocalFoldedUnitRow0
export LocalFoldedUnitRow0 (row0)
namespace LocalFoldedUnitRow1
private def r:List (Nat×Nat):=[(1,303),(2,335),(2,162),(5,353),(7,177),(11,179),(14,180),(22,282),(34,309),(51,300),(11,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 170 192 48 119 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 170 192 48 119)) r q0 q1 q2 3281 33115 13124 4402 4738:=
  FoldedBank.priced 1480 806 1480 [1252,1376,684,1436,724,716,708,1084,1144,1040,0] [680,780,676,798,664,648,636,604,577,491,0] [1252,1376,684,1436,724,716,708,1084,1144,1040,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[268,280],[281],[282],[282],[283],[284],[285],[286],[287],[288],[289]] (by decide +kernel))
theorem row1 : UnitRow 170 372 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 170 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table1
end LocalFoldedUnitRow1
export LocalFoldedUnitRow1 (row1)
namespace LocalFoldedUnitRow2
private def r:List (Nat×Nat):=[(2,290),(3,276),(6,320),(8,279),(12,273),(18,276),(39,359),(46,293)]
private def q0:Profile:=[]
private def q1:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 18 23 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 12 192 18 23)) r q0 q1 q2 3060 34101 12240 4402 4738:=
  FoldedBank.priced 1480 844 1480 [1196,1136,1300,1128,1088,1076,1324,1032] [760,756,784,744,728,704,748,592] [1196,1136,1300,1128,1088,1076,1324,1032]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[274],[275],[276],[277],[277],[278],[279],[280],[281],[282],[283],[284],[285]] (by decide +kernel))
theorem row2 : UnitRow 12 372 18 23 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 18 23) (SinglePrice.unit nd geo sh before kind) r route_ok table2
end LocalFoldedUnitRow2
export LocalFoldedUnitRow2 (row2)
namespace LocalFoldedUnitRow3
private def r:List (Nat×Nat):=[(3,318),(4,278),(6,252),(9,252),(12,252),(19,270),(27,261),(55,318)]
private def q0:Profile:=[]
private def q1:Profile:=[(211,8),(215,170),(281,10),(352,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[(224,8),(228,64),(238,110),(352,1),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,3),(366,3),(368,2),(369,2),(370,4)]
private theorem route_ok:FoldedBank.Route true 12 192 12 17 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 12 192 12 17)) r q0 q1 q2 2894 28306 26160 4402 4738:=
  FoldedBank.priced 1480 1030 1044 [1304,1140,1028,1016,1004,1048,980,1096] [928,832,824,812,800,772,740,730] [940,884,876,864,852,824,792,732]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[274],[275],[276],[277],[277],[278],[279],[280],[281],[282],[283],[284],[285]] (by decide +kernel))
theorem row3 : UnitRow 12 372 12 17 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 12 17) (SinglePrice.unit nd geo sh before kind) r route_ok table3
end LocalFoldedUnitRow3
export LocalFoldedUnitRow3 (row3)
namespace LocalFoldedUnitRow4
private def r:List (Nat×Nat):=[(2,314),(4,350),(7,354),(9,288),(12,282),(18,285),(36,359),(46,302)]
private def q0:Profile:=[]
private def q1:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 24 29 (MatchingStarts.pay 2 (330-2) (BlendedBank.credit 12 192 24 29)) r q0 q1 q2 3144 32741 12576 4402 4738:=
  FoldedBank.priced 1312 796 1312 [1292,1428,1432,1160,1124,1112,1336,1068] [776,838,832,740,728,704,758,592] [1292,1428,1432,1160,1124,1112,1336,1068]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[196,274],[196,275],[196,276],[196,277],[196,277],[278],[279],[280],[281],[282],[283],[284],[285]] (by decide +kernel))
theorem row4 : UnitRow 12 330 24 29 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 24 29) (SinglePrice.unit nd geo sh before kind) r route_ok table4
end LocalFoldedUnitRow4
export LocalFoldedUnitRow4 (row4)
namespace LocalFoldedUnitRow5
private def r:List (Nat×Nat):=[(1,279),(3,312),(4,308),(6,300),(9,300),(14,318),(21,315),(31,314),(46,314)]
private def q0:Profile:=[]
private def q1:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 30 35 (MatchingStarts.pay 2 (215-2) (BlendedBank.credit 12 192 30 35)) r q0 q1 q2 3150 31765 12600 4402 4738:=
  FoldedBank.priced 852 760 852 [1156,1280,1260,1220,1208,1260,1220,1176,1116] [760,764,756,752,740,744,704,660,600] [1156,1280,1260,1220,1208,1260,1220,1176,1116]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[190,276],[190,277],[190,278],[190,279],[280],[280],[281],[282],[283],[284],[285],[286],[287]] (by decide +kernel))
theorem row5 : UnitRow 12 215 30 35 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 30 35) (SinglePrice.unit nd geo sh before kind) r route_ok table5
end LocalFoldedUnitRow5
export LocalFoldedUnitRow5 (row5)
namespace LocalFoldedUnitRow6
private def r:List (Nat×Nat):=[(1,294),(3,330),(4,326),(6,315),(9,318),(14,327),(21,315),(31,314),(46,323)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 36 41 (MatchingStarts.pay 2 (170-2) (BlendedBank.credit 12 192 36 41)) r q0 q1 q2 3162 35608 12648 4402 4738:=
  FoldedBank.priced 672 672 672 [1216,1352,1332,1280,1280,1296,1220,1176,1152] [680,756,736,684,684,700,653,609,585] [1216,1352,1332,1280,1280,1296,1220,1176,1152]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[178,276],[178,277],[178,278],[279],[280],[280],[281],[282],[283],[284],[285],[286],[287]] (by decide +kernel))
theorem row6 : UnitRow 12 170 36 41 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 36 41) (SinglePrice.unit nd geo sh before kind) r route_ok table6
end LocalFoldedUnitRow6
export LocalFoldedUnitRow6 (row6)
namespace LocalFoldedUnitRow7
private def r:List (Nat×Nat):=[(1,303),(3,348),(4,314),(5,176),(8,176),(11,173),(17,174),(24,177),(24,161),(51,306),(6,1),(12,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 190 192 42 47 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 190 192 42 47)) r q0 q1 q2 3010 33108 12040 4402 4738:=
  FoldedBank.priced 1480 806 1480 [1252,1424,1284,728,716,692,672,656,592,1064,0,0] [680,802,688,672,660,648,624,596,588,503,0,0] [1252,1424,1284,728,716,692,672,656,592,1064,0,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[282],[283],[284],[284],[285],[286],[287],[288],[289],[290],[291]] (by decide +kernel))
theorem row7 : UnitRow 190 372 42 47 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 190 192 42 47) (SinglePrice.unit nd geo sh before kind) r route_ok table7
end LocalFoldedUnitRow7
export LocalFoldedUnitRow7 (row7)
namespace LocalFoldedUnitRow8
private def r:List (Nat×Nat):=[(1,303),(3,348),(3,296),(6,330),(9,329),(13,327),(20,335),(30,308),(24,177),(54,326)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 42 47 (MatchingStarts.pay 2 (155-2) (BlendedBank.credit 12 192 42 47)) r q0 q1 q2 3332 34579 13328 4402 4738:=
  FoldedBank.priced 612 612 612 [1252,1424,1216,1340,1324,1300,1304,1156,656,1132] [680,802,676,744,728,704,708,589,596,565] [1252,1424,1216,1340,1324,1300,1304,1156,656,1132]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[238,278],[279],[279],[280],[281],[282],[283],[284],[285],[286],[287]] (by decide +kernel))
theorem row8 : UnitRow 12 155 42 47 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 42 47) (SinglePrice.unit nd geo sh before kind) r route_ok table8
end LocalFoldedUnitRow8
export LocalFoldedUnitRow8 (row8)
namespace LocalFoldedUnitRow9
private def r:List (Nat×Nat):=[(2,359),(3,333),(5,320),(5,179),(8,270),(14,275),(14,179),(28,276),(28,180),(55,314)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 215 192 36 41 (MatchingStarts.pay 2 (340-2) (BlendedBank.credit 215 192 36 41)) r q0 q1 q2 3309 34466 13236 4402 4738:=
  FoldedBank.priced 1352 756 1352 [1472,1364,1304,740,1092,1088,704,1036,652,1080] [804,768,708,672,660,636,636,580,580,513] [1472,1364,1304,740,1092,1088,704,1036,652,1080]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[199,278],[279],[279],[280],[281],[282],[283],[284],[285],[286],[287]] (by decide +kernel))
theorem row9 : UnitRow 215 340 36 41 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 215 192 36 41) (SinglePrice.unit nd geo sh before kind) r route_ok table9
end LocalFoldedUnitRow9
export LocalFoldedUnitRow9 (row9)
namespace LocalFoldedUnitRow10
private def r:List (Nat×Nat):=[(2,311),(3,315),(6,351),(8,258),(11,231),(17,246),(26,246),(38,258),(56,252)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 275 192 30 35 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 275 192 30 35)) r q0 q1 q2 3140 35324 12560 4402 4738:=
  FoldedBank.priced 1480 806 1480 [1280,1292,1424,1044,924,960,924,924,828] [684,696,796,660,648,624,588,540,468] [1280,1292,1424,1044,924,960,924,924,828]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[276],[276],[277],[278],[279],[280],[281],[282],[283],[284]] (by decide +kernel))
theorem row10 : UnitRow 275 372 30 35 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 275 192 30 35) (SinglePrice.unit nd geo sh before kind) r route_ok table10
end LocalFoldedUnitRow10
export LocalFoldedUnitRow10 (row10)
namespace LocalFoldedUnitRow11
private def r:List (Nat×Nat):=[(2,275),(4,329),(7,332),(11,297),(18,314),(23,228),(47,332),(58,249)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 275 192 24 29 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 275 192 24 29)) r q0 q1 q2 3014 36335 12056 4402 4738:=
  FoldedBank.priced 1480 806 1480 [1136,1344,1344,1188,1228,864,1184,808] [676,748,748,648,658,600,617,460] [1136,1344,1344,1188,1228,864,1184,808]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[274],[274],[275],[276],[277],[278],[279],[280],[281],[282]] (by decide +kernel))
theorem row11 : UnitRow 275 372 24 29 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 275 192 24 29) (SinglePrice.unit nd geo sh before kind) r route_ok table11
end LocalFoldedUnitRow11
export LocalFoldedUnitRow11 (row11)
namespace LocalFoldedUnitRow12
private def r:List (Nat×Nat):=[(1,303),(2,360),(2,180),(4,339),(7,347),(8,180),(11,179),(12,179),(21,180),(36,314),(54,350),(8,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 125 192 48 119 (MatchingStarts.pay 2 (170-2) (BlendedBank.credit 125 192 48 119)) r q0 q1 q2 3210 33822 12840 4402 4738:=
  FoldedBank.priced 672 672 672 [1252,1476,756,1384,1404,732,716,712,680,1156,1228,0] [680,804,676,788,794,660,648,644,608,589,638,0] [1252,1476,756,1384,1404,732,716,712,680,1156,1228,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[282],[283],[284],[284],[285],[286],[287],[288],[289],[290],[291]] (by decide +kernel))
theorem row12 : UnitRow 125 170 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 125 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table12
end LocalFoldedUnitRow12
export LocalFoldedUnitRow12 (row12)
namespace LocalFoldedUnitRow13
private def r:List (Nat×Nat):=[(1,303),(3,348),(4,323),(6,317),(9,302),(10,177),(12,180),(25,318),(37,317),(56,303)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 155 192 42 47 (MatchingStarts.pay 2 (190-2) (BlendedBank.credit 155 192 42 47)) r q0 q1 q2 3211 34501 12844 4402 4738:=
  FoldedBank.priced 752 680 752 [1252,1424,1320,1288,1216,712,716,1216,1164,1032] [680,802,724,692,663,652,644,649,597,475] [1252,1424,1320,1288,1216,712,716,1216,1164,1032]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[258,278],[279],[279],[280],[281],[282],[283],[284],[285],[286],[287]] (by decide +kernel))
theorem row13 : UnitRow 155 190 42 47 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 155 192 42 47) (SinglePrice.unit nd geo sh before kind) r route_ok table13
end LocalFoldedUnitRow13
export LocalFoldedUnitRow13 (row13)
namespace LocalFoldedUnitRow14
private def r:List (Nat×Nat):=[(2,359),(3,330),(2,176),(6,315),(9,299),(12,284),(17,290),(28,299),(32,270),(58,306)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 170 192 36 41 (MatchingStarts.pay 2 (215-2) (BlendedBank.credit 170 192 36 41)) r q0 q1 q2 3295 36000 13180 4402 4738:=
  FoldedBank.priced 852 680 852 [1472,1352,740,1280,1204,1132,1136,1128,996,1036] [804,756,676,684,656,644,624,580,564,475] [1472,1352,740,1280,1204,1132,1136,1128,996,1036]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[278],[279],[279],[280],[281],[282],[283],[284],[285],[286]] (by decide +kernel))
theorem row14 : UnitRow 170 215 36 41 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 170 192 36 41) (SinglePrice.unit nd geo sh before kind) r route_ok table14
end LocalFoldedUnitRow14
export LocalFoldedUnitRow14 (row14)
namespace LocalFoldedUnitRow15
private def r:List (Nat×Nat):=[(1,303),(1,173),(2,342),(3,305),(6,333),(9,326),(9,180),(18,330),(15,179),(16,180),(27,180),(54,344),(5,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 60 192 48 119 (MatchingStarts.pay 2 (95-2) (BlendedBank.credit 60 192 48 119)) r q0 q1 q2 3332 33830 13328 4402 4738:=
  FoldedBank.priced 372 372 372 [1252,732,1404,1252,1352,1312,728,1292,700,700,656,1204,0] [680,680,804,676,756,716,656,696,632,628,584,629,0] [1252,732,1404,1252,1352,1312,728,1292,700,700,656,1204,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[224,284],[285],[286],[286],[287],[288],[289],[290],[291],[292],[293]] (by decide +kernel))
theorem row15 : UnitRow 60 95 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 60 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table15
end LocalFoldedUnitRow15
export LocalFoldedUnitRow15 (row15)
namespace LocalFoldedUnitRow16
private def r:List (Nat×Nat):=[(2,296),(3,333),(5,227),(7,206),(11,197),(16,194),(23,197),(32,197),(50,209),(12,1),(12,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 310 192 36 41 (MatchingStarts.pay 2 (372-2) (BlendedBank.credit 310 192 36 41)) r q0 q1 q2 2746 33724 10984 4402 4738:=
  FoldedBank.priced 1480 806 1480 [1220,1364,932,840,788,756,740,704,680,0,0] [679,768,672,664,648,628,600,564,492,0,0] [1220,1364,932,840,788,756,740,704,680,0,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[280],[281],[281],[282],[283],[284],[285],[286],[287],[288]] (by decide +kernel))
theorem row16 : UnitRow 310 372 36 41 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 310 192 36 41) (SinglePrice.unit nd geo sh before kind) r route_ok table16
end LocalFoldedUnitRow16
export LocalFoldedUnitRow16 (row16)
namespace LocalFoldedUnitRow17
private def r:List (Nat×Nat):=[(2,335),(3,315),(5,320),(7,279),(12,348),(17,279),(25,275),(38,290),(56,312)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 215 192 30 35 (MatchingStarts.pay 2 (245-2) (BlendedBank.credit 215 192 30 35)) r q0 q1 q2 3173 35249 12692 4402 4738:=
  FoldedBank.priced 972 680 972 [1376,1292,1304,1132,1388,1092,1044,1052,1068] [780,696,708,664,776,624,592,540,501] [1376,1292,1304,1132,1388,1092,1044,1052,1068]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[276],[277],[277],[278],[279],[280],[281],[282],[283],[284]] (by decide +kernel))
theorem row17 : UnitRow 215 245 30 35 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 215 192 30 35) (SinglePrice.unit nd geo sh before kind) r route_ok table17
end LocalFoldedUnitRow17
export LocalFoldedUnitRow17 (row17)
namespace LocalFoldedUnitRow18
private def r:List (Nat×Nat):=[(2,335),(3,315),(5,297),(7,279),(11,275),(16,269),(24,275),(36,294),(60,341)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 245 192 30 35 (MatchingStarts.pay 2 (340-2) (BlendedBank.credit 245 192 30 35)) r q0 q1 q2 3291 35351 13164 4402 4738:=
  FoldedBank.priced 1352 756 1352 [1376,1292,1212,1132,1100,1056,1048,1076,1168] [780,696,672,664,648,628,596,548,599] [1376,1292,1212,1132,1100,1056,1048,1076,1168]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[247,276],[277],[277],[278],[279],[280],[281],[282],[283],[284]] (by decide +kernel))
theorem row18 : UnitRow 245 340 30 35 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 245 192 30 35) (SinglePrice.unit nd geo sh before kind) r route_ok table18
end LocalFoldedUnitRow18
export LocalFoldedUnitRow18 (row18)
namespace LocalFoldedUnitRow19
private def r:List (Nat×Nat):=[(1,303),(1,173),(2,326),(4,341),(6,324),(6,180),(8,180),(16,314),(24,302),(36,309),(54,345),(10,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 115 192 48 119 (MatchingStarts.pay 2 (125-2) (BlendedBank.credit 115 192 48 119)) r q0 q1 q2 3306 33344 13224 4402 4738:=
  FoldedBank.priced 492 492 492 [1252,732,1340,1392,1316,740,732,1236,1156,1136,1208,0] [680,680,744,794,720,668,660,662,603,569,631,0] [1252,732,1340,1392,1316,740,732,1236,1156,1136,1208,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[282],[283],[284],[284],[285],[286],[287],[288],[289],[290]] (by decide +kernel))
theorem row19 : UnitRow 115 125 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 115 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table19
end LocalFoldedUnitRow19
export LocalFoldedUnitRow19 (row19)
namespace LocalFoldedUnitRow20
private def r:List (Nat×Nat):=[(1,303),(1,173),(2,342),(3,302),(6,341),(9,332),(13,330),(20,339),(24,288),(28,179),(51,341)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 12 192 48 119 (MatchingStarts.pay 2 (45-2) (BlendedBank.credit 12 192 48 119)) r q0 q1 q2 3319 32910 13276 4402 4738:=
  FoldedBank.priced 172 172 172 [1252,732,1404,1240,1384,1336,1312,1320,1100,648,1204] [680,680,804,676,786,740,716,724,596,580,635] [1252,732,1404,1240,1384,1336,1312,1320,1100,648,1204]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[185,280],[281],[282],[282],[283],[284],[285],[286],[287],[288],[289]] (by decide +kernel))
theorem row20 : UnitRow 12 45 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 12 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table20
end LocalFoldedUnitRow20
export LocalFoldedUnitRow20 (row20)
namespace LocalFoldedUnitRow21
private def r:List (Nat×Nat):=[(1,303),(1,173),(2,333),(4,348),(6,332),(9,317),(10,180),(19,326),(28,317),(24,177),(54,341),(4,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 95 192 48 119 (MatchingStarts.pay 2 (115-2) (BlendedBank.credit 95 192 48 119)) r q0 q1 q2 3336 33399 13344 4402 4738:=
  FoldedBank.priced 452 452 452 [1252,732,1368,1420,1348,1276,724,1272,1200,656,1192,0] [680,680,772,800,752,680,652,678,633,596,623,0] [1252,732,1368,1420,1348,1276,724,1272,1200,656,1192,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[197,282],[283],[284],[284],[285],[286],[287],[288],[289],[290],[291]] (by decide +kernel))
theorem row21 : UnitRow 95 115 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 95 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table21
end LocalFoldedUnitRow21
export LocalFoldedUnitRow21 (row21)
namespace LocalFoldedUnitRow22
private def r:List (Nat×Nat):=[(1,303),(1,173),(2,342),(3,302),(6,341),(9,332),(13,324),(20,344),(24,288),(28,179),(51,333)]
private def q0:Profile:=[]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:FoldedBank.Route true 45 192 48 119 (MatchingStarts.pay 2 (60-2) (BlendedBank.credit 45 192 48 119)) r q0 q1 q2 4402 32988 13360 4402 4738:=
  FoldedBank.priced 232 232 232 [1252,732,1404,1240,1384,1336,1288,1340,1100,648,1172] [680,680,804,676,786,740,692,736,596,580,605] [1252,732,1404,1240,1384,1336,1288,1340,1100,648,1172]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl (EndpointSegments.checked [[165,280],[281],[282],[282],[283],[284],[285],[286],[287],[288],[289]] (by decide +kernel))
theorem row22 : UnitRow 45 60 48 119 := by
  intro n lo hi all nd many geo kind sh before after
  exact FoldedBank.use_row (units:=true) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (fun _=>kind) after (BlendedBank.credit 45 192 48 119) (SinglePrice.unit nd geo sh before kind) r route_ok table22
end LocalFoldedUnitRow22
export LocalFoldedUnitRow22 (row22)
end TargetSums.FreeGrid.Grid.FoldedUnit
namespace TargetSums.FreeGrid.Grid.FoldedUnit
open PackedPairs ShortEdges SiteCharges MatchingStock
theorem complete {n:Nat} (lo:4402≤n) (hi:n≤4738) (xs:List Nat) (un:xs.Nodup) (size:119≤xs.length)
    (bg:∀v∈xs,12≤v ∧ v<372) (units:true=true→∀v∈xs,v%3≠0) (edges:Edges 1 xs):∃s:List Nat,s.Nodup ∧ s⊆xs ∧ s.sum=n:=by
  have lastXs:Has 2 (IntervalCharge.below 372 xs):=MatchingStock.mono (fun v hv=>List.mem_filter.mpr ⟨hv,decide_eq_true (bg v hv).2⟩) (MatchingStock.two edges)
  obtain ⟨all,nd,inc,len,last⟩:=BlendedPath.exact_stock (stock:=119) un size (by decide) lastXs
  have many:119≤all.length:=by omega
  have geo (v) (hv:v∈all):12≤v ∧ v<372:=bg v (inc hv)
  have base:¬Has 2 (IntervalCharge.below 12 all):=by
    rintro ⟨s,sz,du,sub⟩
    cases s with
    | nil=>simp at sz
    | cons x xs=>
      have e:x∈all ∧ x<12:=by simpa [IntervalCharge.below] using sub (show x∈pairs (x::xs) by simp [pairs])
      have b:=geo x e.1
      omega
  let count:=(IntervalCharge.below 192 all).length
  have total:=ShapeCounts.split all 192
  change count+_=all.length at total
  have sh (E F:Nat) (a:E≤count) (b:count≤F):ShapePlan.Shape 192 E F all:=⟨b,by omega⟩
  have uphill (a b:Nat) (h:a≤b):Has 2 (IntervalCharge.below a all)→Has 2 (IntervalCharge.below b all):=MatchingStock.mono (ShapeDispatch.below h)
  obtain ⟨t,left,right,before,after⟩:=ShapeDispatch.first uphill base last
  have md:Made (fun v=>v∈all) [] n:=by
    by_cases band0:count<12
    · exact row0 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band1:count<18
    · exact row3 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band2:count<24
    · exact row2 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band3:count<30
    · by_cases stage3_0:t≤330
      · exact row4 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row11 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band4:count<36
    · by_cases stage4_0:t≤215
      · exact row5 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage4_1:t≤245
      · exact row17 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage4_2:t≤340
      · exact row18 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row10 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band5:count<42
    · by_cases stage5_0:t≤170
      · exact row6 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage5_1:t≤215
      · exact row14 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage5_2:t≤340
      · exact row9 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row16 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band6:count<48
    · by_cases stage6_0:t≤155
      · exact row8 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage6_1:t≤190
      · exact row13 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row7 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage7_0:t≤45
    · exact row20 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage7_1:t≤60
    · exact row22 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage7_2:t≤95
    · exact row15 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage7_3:t≤115
    · exact row21 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage7_4:t≤125
    · exact row19 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage7_5:t≤170
    · exact row12 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    exact row1 lo hi all nd many geo (fun v h=>units rfl v (inc h)) (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
  obtain ⟨sel,snd,mem,sm⟩:=md
  exact ⟨sel,snd,fun v h=>inc (mem v h).1,sm⟩
end TargetSums.FreeGrid.Grid.FoldedUnit
namespace TargetSums.FreeGrid.Grid.EvenOffset
open PackedPairs
private theorem prefix_mass (xs:List Nat) (k:Nat) (large:k≤xs.sum) (bound:∀v∈xs,v≤371):
    ∃ys:List Nat,ys.Sublist xs ∧ k≤ys.sum ∧ ys.sum≤k+371:=by
  induction xs generalizing k with
  | nil=>exact ⟨[],List.Sublist.refl _,large,by simp⟩
  | cons x xs ih=>
    have top:=bound x List.mem_cons_self
    by_cases small:k≤x
    · exact ⟨[x],List.Sublist.cons_cons x (List.nil_sublist xs),by simpa using small,by simp;omega⟩
    · have len: k-x≤xs.sum:=by simp only [List.sum_cons] at large;omega
      obtain ⟨ys,sy,lo,hi⟩:=ih (k-x) len (fun v hv=>bound v (List.mem_cons_of_mem _ hv))
      exact ⟨x::ys,List.Sublist.cons_cons x sy,by simp only [List.sum_cons];omega,by simp only [List.sum_cons];omega⟩
private theorem total_even (xs:List Nat) (par:∀v∈xs,v%2=0):xs.sum%2=0:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have e:=par x List.mem_cons_self
    have t:=ih (fun v hv=>par v (List.mem_cons_of_mem _ hv))
    simp only [List.sum_cons];omega
theorem choose (xs:List Nat) (k:Nat) (large:k+371≤xs.sum) (bound:∀v∈xs,v≤371):
    ∃ys:List Nat,ys.Sublist xs ∧ k≤ys.sum ∧ ys.sum≤k+742 ∧ ys.sum%2=0:=by
  obtain ⟨l,sub,low,hi⟩:=prefix_mass xs (k+371) large bound
  by_cases even:l.sum%2=0
  · exact ⟨l,sub,by omega,by omega,even⟩
  have one:∃v∈l,v%2=1:=by
    apply Classical.byContradiction;intro no
    exact even (total_even l (fun v hv=>by have e:v%2≠1:=fun p=>no ⟨v,hv,p⟩;omega))
  obtain ⟨v,hv,par⟩:=one
  have account: l.sum=v+(l.erase v).sum:=by simpa only [List.sum_cons] using (List.perm_cons_erase hv).sum_nat
  have cap:=bound v (sub.subset hv)
  exact ⟨l.erase v,(List.erase_sublist ..).trans sub,by omega,by omega,by omega⟩
end TargetSums.FreeGrid.Grid.EvenOffset
namespace TargetSums.FreeGrid.Grid.SmallIntervals
open PackedPairs
theorem tight {ok : Nat → Prop} {xs : List Nat} {lo hi cap : Nat} (width : lo+cap≤hi+1)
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
end TargetSums.FreeGrid.Grid.SmallIntervals
namespace TargetSums.FreeGrid.Grid.ShortEvenBank
open PackedPairs DifferenceBank
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def domain:=(List.range' 6 56).filter (fun v=>decide (v%3≠0))
private def schedule : List Step := [⟨1,25,[(7,8),(10,11),(13,14),(16,17),(19,20),(22,23),(25,26)]⟩,⟨2,32,[(8,10),(11,13),(14,16),(17,19),(20,22),(23,25),(26,28),(29,31),(32,34)]⟩,⟨4,37,[(7,11),(10,14),(13,17),(16,20),(19,23),(22,26),(25,29),(28,32),(31,35),(34,38),(37,41)]⟩,⟨8,44,[(8,16),(11,19),(14,22),(17,25),(20,28),(23,31),(26,34),(29,37),(32,40),(35,43),(38,46),(41,49),(44,52)]⟩,⟨15,43,[(7,22),(8,23),(10,25),(11,26),(13,28),(14,29),(16,31),(17,32),(19,34),(20,35),(37,52),(38,53),(40,55),(41,56),(43,58)]⟩,⟨30,31,[(7,37),(8,38),(10,40),(11,41),(13,43),(14,44),(16,46),(17,47),(19,49),(20,50),(22,52),(23,53),(25,55),(26,56),(28,58),(29,59),(31,61)]⟩]
private theorem rules:checked domain schedule 0 31=true:=by decide +kernel
private theorem width:total schedule=60:=by decide +kernel
private theorem price:cost schedule=212:=by decide +kernel
private theorem sum_cap (xs:List Nat) (cap:Nat) (good:∀v∈xs,v≤cap):xs.sum≤cap*xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have a:=good x List.mem_cons_self
    have b:=ih (fun v h=>good v (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.length_cons,Nat.mul_succ];omega
theorem normalized {pool:List Nat} (du:pool.Nodup) (many:31≤pool.length) (sub:pool⊆domain) {q:Nat}
    (lo:212≤q) (hi:q≤671):∃xs:List Nat,xs.Nodup ∧ xs⊆pool ∧ xs.sum=q:=by
  have geo (v) (hv:v∈domain):6≤v ∧ v≤61:=by
    obtain ⟨i,lt,eq⟩:=List.mem_range'.mp (List.mem_filter.mp hv).1;omega
  obtain ⟨miss,perm⟩:=extract du sub
  have count:=perm.length_eq
  have value:=perm.sum_nat
  have sz:domain.length=37:=by decide +kernel
  have wt:domain.sum=1249:=by decide +kernel
  rw [sz,List.length_append] at count
  rw [wt,List.sum_append] at value
  have discarded:=sum_cap miss 61 (fun v h=>(geo v (perm.symm.subset (List.mem_append_right _ h))).2)
  have start:Prog (fun v=>v∈pool) pool 0 1 0:=by
    intro i h
    have e:i=0:=by omega
    simpa [e] using zeroMade (fun v=>v∈pool) pool
  obtain ⟨tail,top,dt,into,fee,reach,bank⟩:=run schedule rules du sub many (fun _ h=>h) start
  rw [price] at fee reach
  rw [width] at bank reach
  have fill:=SmallIntervals.tight (cap:=61) (by omega : top+61≤top+(0+60)+1) dt
    (fun v hv=>⟨into hv,(geo v (sub (into hv))).2⟩) (fun n (l:top≤n) (r:n≤top+(0+60))=>by
      have b:=bank (n-top) (by omega)
      simpa only [Nat.one_mul,Nat.add_sub_of_le l] using b)
  obtain ⟨xs,nd,mem,total⟩:=fill q (by omega) (by omega)
  exact ⟨xs,nd,fun v h=>(mem v h).1,total⟩
end TargetSums.FreeGrid.Grid.ShortEvenBank
namespace TargetSums.FreeGrid.Grid.SpacedUnitTwo
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
def route:List (Nat×Nat):=[(1,104),(1,80),(2,266),(2,140),(3,212),(4,224),(5,242),(6,212),(7,200),(10,260),(11,218),(15,272),(22,359),(19,218),(28,278),(40,356),(40,359)]
theorem represented (n:Nat) (lo:4100≤n) (hi:n≤6442) (all:List Nat)
    (nd:all.Nodup) (many:119≤all.length) (bounds:∀v∈all,12≤v ∧ v<372)
    (no:¬ShortEdges.Edges 1 all) (units:∀v∈all,v%3≠0) (allowed:∀v∈all,v%9≠3) (z x y:Nat) (budget:z+x+y+3754≤n) (odd:z%2=1) (un:[z,x,x+2,y,y+2].Nodup) (inside:[z,x,x+2,y,y+2]⊆all):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let ok:=fun v=>v∈all
  let free:=fun v=>ok v ∧ v≠z
  obtain ⟨pool,perm,prog,initial,_⟩:=OddStarter.program (ok:=ok) all nd (fun _ h=>h) z x y un inside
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
  have occ:SpacedRoute.Outside SpacedRoute.thirdOutside pool:=by
    intro ss dn inc u
    have sa:ss⊆all:=fun v hv=>pu (inc hv)
    have rn:¬ShortEdges.Edges 1 ss:=by rintro ⟨i,j,du,src⟩;exact no ⟨i,j,du,fun _ h=>sa (src h)⟩
    have h:=IntervalCharge.units dn (fun v hv=>(bounds v (sa hv)).2) rn (fun v hv=>units v (sa hv)) (12+u)
    have g:=ExactTailCount.length_bound dn 372 (12+u) (fun v hv=>(bounds v (sa hv)).2)
    unfold SpacedRoute.thirdOutside;omega
  have rules:SpacedRoute.valid SpacedRoute.thirdOutside 2 route 2 114=true:=by decide +kernel
  obtain ⟨ys,top,fy,len,bot,upper,pg,trace⟩:=
    SpacedRoute.run (by decide:0<2) _ route 2 114 rules fr occ (by omega) prog
  have price:tripCost 2 route=3755:=by decide +kernel
  rw [price] at upper
  have number:route.length=17:=rfl
  have w:endWidth route 2=218:=by decide +kernel
  rw [w] at pg
  rw [number] at len trace bot
  have ready:ModTerminal.ready 372 2 218 ys.length:=ModTerminal.more (by omega : 80≤ys.length) (by decide)
  have fees:top+z≤n+1:=by omega
  have info (v) (mem:v∈ys):ok v ∧ 12≤v ∧ v<372:=⟨(fy.good v mem).1,bounds v (fy.good v mem).1⟩
  have protect {ls:List Nat} {b len:Nat} (q:Prog free ls b 2 len):Prog ok (z::ls) b 2 len:=by
    intro i hi
    obtain ⟨l,nu,valid,sum⟩:=q i hi
    refine ⟨l,nu,fun v hv=>⟨(valid v hv).1.1,?_⟩,sum⟩
    intro hz;exact (List.mem_cons.mp hz).elim (valid v hv).1.2 (valid v hv).2
  have made:Made ok [] n:=by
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
    have joint:([x,y]++(saved++ys)).Nodup:=List.nodup_append.mpr ⟨(List.nodup_append.mp initial).1,unique,
      fun i hi j hj=>(List.nodup_append.mp initial).2.2 _ hi _ (src hj)⟩
    have low (i) (h:i∈[x,y]++(saved++ys)):12≤i:=by
      rcases List.mem_append.mp h with v|v
      · rcases (show i=x ∨ i=y by simpa using v) with rfl|rfl <;> exact (bounds _ (inside (by simp))).1
      · exact (bounds _ (pu (src v))).1
    have size:99≤([x,y]++(saved++ys)).length:=by
      simp only [List.length_append,List.length_cons,List.length_nil];omega
    have wt:=distinct_weight (w:=12) joint low
    have tr:=triangle_mono size
    change 4851≤triangle ([x,y]++(saved++ys)).length at tr
    have grow:=Nat.mul_le_mul_right 12 size
    simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at wt
    apply whole n (by omega)
    omega
  obtain ⟨sel,unique,part,sm⟩:=made
  exact ⟨sel,unique,fun v hv=>(part v hv).1,sm⟩
end TargetSums.FreeGrid.Grid.SpacedUnitTwo
namespace TargetSums.FreeGrid.Grid.UnitThird
open PackedPairs ShiftSmallThird
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def route:List (Nat×Nat):=[(1,119),(1,89),(2,293),(2,155),(3,215),(4,239),(5,245),(6,233),(7,203),(10,263),(14,341),(12,203),(18,263),(26,341),(28,360),(27,359)]
theorem represented {n:Nat} (lo:3823≤n) (hi:n≤6300) (all:List Nat) (nd:all.Nodup)
    (many:119≤all.length) (geo:∀v∈all,12≤v ∧ v<372) (no:¬ShortEdges.Edges 1 all) (units:∀v∈all,v%3≠0)
    (u v x y:Nat) (hu:u%3≠0) (hv:v%3≠0)
    (un:[u,v,x,x+3,y,y+3].Nodup) (inside:[u,v,x,x+3,y,y+3]⊆all)
    (budget:x+y+u+v≤224):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  let rs:=route
  have rules:SpacedRoute.valid SpacedRoute.thirdOutside 3 rs 2 113=true:=by decide +kernel
  have lenR:rs.length=16:=rfl
  have wide:endWidth rs 2=168:=by decide +kernel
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
  have occ:SpacedRoute.Outside SpacedRoute.thirdOutside pool:=by
    intro ss dn inc u
    have sa:ss⊆all:=fun v hv=>(psub (inc hv))
    have rn:¬ShortEdges.Edges 1 ss:=by rintro ⟨i,j,du,src⟩;exact no ⟨i,j,du,fun _ h=>sa (src h)⟩
    have h:=IntervalCharge.units dn (fun v hv=>(geo v (sa hv)).2) rn (fun v hv=>units v (sa hv)) (12+u)
    have g:=ExactTailCount.length_bound dn 372 (12+u) (fun v hv=>(geo v (sa hv)).2)
    unfold SpacedRoute.thirdOutside;omega
  obtain ⟨ys,top,fy,len,bot,upper,pg,trace⟩:=
    SpacedRoute.run (by decide:0<3) _ rs 2 113 rules fr occ (by omega) gg
  have price:tripCost 3 rs=3599:=by decide +kernel
  rw [price] at upper
  rw [lenR] at len trace bot
  rw [wide] at pg
  have ready:ModTerminal.ready 372 3 168 ys.length:=
    ModTerminal.more (by omega : 81≤ys.length) (by decide)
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
  have size:99≤([x,y]++(saved++ys)).length:=by
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  have mass:=distinct_weight (w:=12) joint low
  have tri:=triangle_mono size
  change 4851≤triangle ([x,y]++(saved++ys)).length at tri
  have wgt:=Nat.mul_le_mul_right 12 size
  simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at mass
  obtain ⟨xs,un,valid,sm⟩:=whole n (by omega) (by omega)
  exact ⟨xs,un,fun _ hw=>(valid _ hw).1,sm⟩
end TargetSums.FreeGrid.Grid.UnitThird
namespace TargetSums.FreeGrid.Grid.TinyUnitStarts
open PackedPairs ShortEdges ShiftColor
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
private theorem low_weight (xs:List Nat) (floor:∀v∈xs,124≤v):124*xs.length≤xs.sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have a:=floor x List.mem_cons_self;have b:=ih (fun v hv=>floor v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ];omega
theorem folded_unit_case {n:Nat} (lo:4402≤n) (hi:n≤4738) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (nd:all.Nodup) (many:119≤all.length) (sites:Sites all c k) (units:∀v∈all,v%3≠0):Represented n c:=by
  have geo (v) (hv:v∈all):12≤v ∧ v<372:=⟨(sites v hv).1,(sites v hv).2.1⟩
  have narrow (v) (hv:v∈all):12≤v ∧ v<372 ∧ v%9≠3:=by have e:=geo v hv;have m:=units v hv;exact ⟨e.1,e.2,by omega⟩
  by_cases easy:Edges 1 all
  · exact lift (by omega) sites (FoldedUnit.complete (by omega) hi all nd many geo (fun _=>units) easy)
  obtain ⟨pool,pd,inside,rich,lim,ed⟩:=seeds nd many geo units easy
  rcases ed with two|three
  · obtain ⟨x,y,du,inc⟩:=two
    have src:[x,x+2,y,y+2]⊆all:=fun _ h=>inside (inc h)
    have a:=lim (x+2) (inc (by simp));have b:=lim (y+2) (inc (by simp))
    have u:=units x (src (by simp));have w:=units (x+2) (src (by simp))
    have v:=units y (src (by simp));have s:=units (y+2) (src (by simp))
    have xy:x≠y:=by intro e;subst y;simp at du
    obtain ⟨rest,perm⟩:=extract du src
    have full:=List.nodup_append.mp (perm.nodup_iff.mp nd)
    have sub:rest⊆all:=fun _ h=>perm.symm.subset (List.mem_append_right _ h)
    by_cases odd:∃z∈rest,z%2=1 ∧ z≤123
    · obtain ⟨z,h,p,l⟩:=odd
      exact lift (by omega) sites (SpacedUnitTwo.represented n (by omega) (by omega) all nd many geo easy units
        (fun q h=>(narrow q h).2.2) z x y (by omega) p (List.nodup_cons.mpr ⟨fun t=>full.2.2 _ t _ h rfl,du⟩)
        (fun q hq=>(List.mem_cons.mp hq).elim (fun e=>e ▸ sub h) (fun t=>src t)))
    have rn:¬Edges 1 rest:=by rintro ⟨i,j,u,m⟩;exact easy ⟨i,j,u,fun _ h=>sub (m h)⟩
    let above:=rest.filter (fun v=>decide (124≤v))
    let early:=rest.filter (fun v=>!decide (124≤v))
    have span:above.length+early.length=rest.length:=partition ..
    have cap:=IntervalCharge.units full.2.1 (fun v hv=>(geo v (sub hv)).2) rn (fun v hv=>units v (sub hv)) 124
    change above.length≤84 at cap
    have ct:=perm.length_eq
    simp only [List.length_append,List.length_cons,List.length_nil] at ct
    have info (v) (hv:v∈early):v∈rest ∧ 12≤v ∧ v≤123 ∧ v%2=0 ∧ v%3≠0:=by
      have h:v∈rest ∧ ¬124≤v:=by simpa [early] using hv
      have b:=geo v (sub h.1);have m:=units v (sub h.1)
      have ne:v%2≠1:=fun p=>odd ⟨v,h.1,p,by omega⟩
      exact ⟨h.1,b.1,by omega,by omega,m⟩
    let pool:=early.map (·/2)
    have pd:pool.Nodup:=List.pairwise_map.mpr ((List.filter_sublist.nodup full.2.1:early.Nodup).imp_of_mem (by
      intro x y hx hy ne eq;have a:=info x hx;have b:=info y hy;exact ne (by omega)))
    have incP:pool⊆ShortEvenBank.domain:=by
      intro v hv;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv
      have b:=info w hw
      exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨w/2-6,by omega,by omega⟩,decide_eq_true (by omega)⟩
    have pn:31≤pool.length:=by simp only [pool,List.length_map];omega
    have scale (q:Nat) (lq:212≤q) (hq:q≤671):∃ys:List Nat,ys.Nodup ∧ ys⊆early ∧ (∀v∈ys,v%2=0) ∧ ys.sum=2*q:=by
      obtain ⟨xs,du,src,sm⟩:=ShortEvenBank.normalized pd pn incP lq hq
      have ns:(xs.map (2*·)).Nodup:=List.pairwise_map.mpr (du.imp (by intro a b ne eq;exact ne (by omega)))
      have total (lst:List Nat):(lst.map (2*·)).sum=2*lst.sum:=by
        induction lst with
        | nil=>simp
        | cons a tail ih=>simp [ih,Nat.mul_add]
      refine ⟨xs.map (2*·),ns,?_,?_,(total xs).trans (by rw [sm])⟩
      · intro v hv;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
        obtain ⟨w,hw,eq⟩:=List.mem_map.mp (src hj);have b:=info w hw
        have e:2*j=w:=by omega
        exact e ▸ hw
      · intro v hv;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv;omega
    have aboveInfo (v) (hv:v∈above):v∈all ∧ 124≤v ∧ v≤371:=by
      have h:v∈rest ∧ 124≤v:=by simpa [above] using hv
      have g:=geo v (sub h.1)
      exact ⟨sub h.1,h.2,by omega⟩
    have earlyCap:=count_blocks (List.filter_sublist.nodup full.2.1:early.Nodup) (fun v=>v/2) 6 56
      (fun v hv=>by have g:=info v hv;omega)
      (by intro x hx y hy eq;have a:=info x hx;have b:=info y hy;omega)
    change early.length≤56 at earlyCap
    have highCard:59≤above.length:=by omega
    have highND:above.Nodup:=List.filter_sublist.nodup full.2.1
    have enrich (target:Nat) (kept:List Nat) (band:3500≤target ∧ target≤5903) (par:target%2=0)
        (keep:kept.Sublist above) (room:40≤kept.length):
        ∃sel:List Nat,sel.Nodup ∧ (∀v∈sel,v∈early ∨ v∈kept) ∧ sel.sum=target:=by
      have hg (v) (hv:v∈kept):124≤v ∧ v≤371:=(aboveInfo v (keep.subset hv)).2
      have weight:=low_weight kept (fun v hv=>(hg v hv).1)
      let threshold:=target-1342
      obtain ⟨hs,hsSub,sl,sh,hp⟩:=EvenOffset.choose kept threshold (by dsimp [threshold];omega) (fun v hv=>(hg v hv).2)
      let q:=(target-hs.sum)/2
      have eq:2*q+hs.sum=target:=by dsimp [q,threshold] at *;omega
      obtain ⟨xs,xnd,xsub,_,xsSum⟩:=scale q (by dsimp [q,threshold] at *;omega) (by dsimp [q,threshold] at *;omega)
      have separated:∀v∈xs,∀w∈hs,v≠w:=by
        intro v hv w hw
        have low:=info v (xsub hv);have up:=hg w (hsSub.subset hw);omega
      exact ⟨xs++hs,List.nodup_append.mpr ⟨xnd,(hsSub.trans keep).nodup highND,separated⟩,
        fun v hv=>(List.mem_append.mp hv).elim (fun h=>Or.inl (xsub h)) (fun h=>Or.inr (hsSub.subset h)),
        by rw [List.sum_append,xsSum,eq]⟩
    by_cases par:n%2=0
    · obtain ⟨l,du,mem,sm⟩:=enrich n above ⟨by omega,by omega⟩ par (List.Sublist.refl _) (by omega)
      exact lift (by omega) sites ⟨l,du,fun v hv=>(mem v hv).elim (fun h=>sub (info v h).1) (fun h=>(aboveInfo v h).1),sm⟩
    by_cases op:∃z∈all,z%2=1
    · obtain ⟨z,hz,odd⟩:=op
      have cap:=geo z hz
      let kept:=above.erase z
      have order:kept.Sublist above:=List.erase_sublist ..
      have card:40≤kept.length:=by
        by_cases inside:z∈above
        · dsimp [kept];rw [List.length_erase_of_mem inside];omega
        · rw [show kept=above from List.erase_of_not_mem inside];omega
      obtain ⟨l,du,mem,sm⟩:=enrich (n-z) kept ⟨by omega,by omega⟩ (by omega) order card
      have absent:z∉l:=by
        intro h
        rcases mem z h with left|right
        · have g:=info z left;omega
        · exact highND.not_mem_erase right
      have inc:l⊆all:=fun v hv=>(mem v hv).elim (fun h=>sub (info v h).1) (fun h=>(aboveInfo v (order.subset h)).1)
      exact lift (by omega) sites ⟨z::l,List.nodup_cons.mpr ⟨absent,du⟩,
        fun v hv=>(List.mem_cons.mp hv).elim (fun e=>e ▸ hz) (fun h=>inc h),by simp only [List.sum_cons];omega⟩
    exact evenStock119 (by omega) (by omega) nd (by omega) sites (fun v hv=>by
      have ne:v%2≠1:=fun q=>op ⟨v,hv,q⟩
      omega)
  · obtain ⟨x,y,du,inc⟩:=three
    obtain ⟨rest,perm⟩:=extract du inc
    have full:=List.nodup_append.mp (perm.nodup_iff.mp pd)
    have count:=perm.length_eq
    simp only [List.length_append,List.length_cons,List.length_nil] at count
    have sub:rest⊆pool:=fun _ h=>perm.symm.subset (List.mem_append_right _ h)
    obtain ⟨u,v,hu,hv,uv⟩:=ShiftOddSlide.first_two full.2.1 (by omega)
    have clean:[u,v,x,x+3,y,y+3].Nodup:=List.nodup_cons.mpr ⟨by
      simpa using And.intro uv (show u∉[x,x+3,y,y+3] from fun h=>full.2.2 _ h _ hu rfl),
      List.nodup_cons.mpr ⟨fun h=>full.2.2 _ h _ hv rfl,du⟩⟩
    have mem:[u,v,x,x+3,y,y+3]⊆all:=by
      intro q h
      exact (List.mem_cons.mp h).elim (fun e=>e ▸ inside (sub hu)) (fun h=>(List.mem_cons.mp h).elim (fun e=>e ▸ inside (sub hv)) (fun t=>inside (inc t)))
    have ax:=lim x (inc (by simp));have byy:=lim y (inc (by simp))
    have au:=lim u (sub hu);have bv:=lim v (sub hv)
    exact lift (by omega) sites (UnitThird.represented (by omega) (by omega) all nd many geo easy units u v x y
      (units u (inside (sub hu))) (units v (inside (sub hv))) clean mem (by omega))
end TargetSums.FreeGrid.Grid.TinyUnitStarts
open TargetSums.FreeGrid.Grid
theorem TargetSums.prime_range_4402_4738_nonmultiples : TargetSums.prime_range_4402_4738_nonmultiples.Statement := by
  intro n lo hi c k all nd many sites units
  exact TinyUnitStarts.folded_unit_case lo hi all nd many sites units
#print axioms TargetSums.prime_range_4402_4738_nonmultiples
