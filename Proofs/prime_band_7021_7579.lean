import TargetSums.Statements
set_option maxRecDepth 20000
namespace TargetSums.Band7021.DensePairs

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

theorem continuous {ok : Nat → Prop} {chosen rest : List Nat} {base d r cap : Nat}
    (unit : UnitResidue d r) (nd : (chosen++rest).Nodup)
    (nchosen : chosen.length=d-1) (same : ∀ x∈chosen,x%d=r%d)
    (small : ∀ x∈chosen,x≤cap) (good : ∀ x∈chosen,ok x)
    (prog : Prog ok (chosen++rest) base d cap) :
    ∀ n, base+(d-1)*cap≤n → n≤base+d*cap → Made ok rest n := by
  intro n lo hi
  have dp : 0<d := unit.1
  obtain ⟨j,jd,res⟩:=choose_residue unit (n-base)
  have sub:=List.take_sublist j chosen
  have size : (chosen.take j).length=j := by simp [List.length_take,nchosen];omega
  have bound := sum_le (xs:=chosen.take j) (fun x hx=>small x (sub.subset hx))
  rw [size] at bound
  have mul:=Nat.mul_le_mul_right cap (show j≤d-1 by omega)
  let s:=(chosen.take j).sum
  have rmod : s%d=(n-base)%d := by
    rw [show s=(chosen.take j).sum from rfl,sum_congr_residue (r:=r) (fun x hx=>same x (sub.subset hx)),size,res]
  have sn : s≤n-base := by dsimp [s];omega
  have dz : (n-base-s)%d=0 := Nat.sub_mod_eq_zero_of_mod_eq rmod.symm
  have eq:=Nat.mod_add_div (n-base-s) d
  rw [dz,Nat.zero_add] at eq
  let i:=(n-base-s)/d
  have eq' : d*i=n-base-s := eq
  have ic : i≤cap := by
    apply Nat.le_of_mul_le_mul_left (c:=d)
    · omega
    · exact dp
  have result:=add_selected (prog i ic) nd sub good
  change Made ok rest (base+d*i+s) at result
  exact (show base+d*i+s=n by omega) ▸ result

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

end TargetSums.Band7021.DensePairs
namespace TargetSums.Band7021.DensePairs
abbrev K : Nat := 57
abbrev W : Nat := 408
abbrev V : Nat := 18*K
abbrev M : Nat := W+V
abbrev Seeds : Nat := 5
abbrev Steps : Nat := 55
abbrev U0 : Nat := 2
end TargetSums.Band7021.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.Band7021.DensePairs

structure Frame (ok : Nat → Prop) (u : Nat) (xs : List Nat) : Prop where
  nodup : xs.Nodup
  good : ∀ x∈xs, ok x
  bound : ∀ x∈xs, W*u≤x ∧ x<M*u

theorem Frame.restrict {ok : Nat → Prop} {u : Nat} {xs ys : List Nat}
    (f : Frame ok u xs) (sub : ys⊆xs) (nd : ys.Nodup) : Frame ok u ys :=
  ⟨nd,fun x hx=>f.good x (sub hx),fun x hx=>f.bound x (sub hx)⟩

private theorem collide {xs : List Nat} (nd : xs.Nodup) (key : Nat → Nat) {k : Nat}
    (many : k < xs.length) (bounded : ∀ x∈xs,key x<k) :
    ∃ x∈xs, ∃ y∈xs, x<y ∧ key x=key y := by
  classical
  apply Classical.byContradiction
  intro none
  have nd' : (xs.map key).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    by_cases lt : x<y
    · exact none ⟨x,hx,y,hy,lt,eq⟩
    · exact none ⟨y,hy,x,hx,by omega,eq.symm⟩))
  have count:=nd'.length_le_of_subset (l₂:=List.range k) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    exact List.mem_range.mpr (bounded x hx))
  simp at count
  omega

private theorem keys {w s X Y : Nat} (ws : 0<s)
    (h : X%s+s*(X/w)=Y%s+s*(Y/w)) : X%s=Y%s ∧ X/w=Y/w := by
  have l:=congrArg (· % s) h
  have r:=congrArg (· / s) h
  have mx:=Nat.mod_lt X ws
  have my:=Nat.mod_lt Y ws
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt mx, Nat.mod_eq_of_lt my,
    Nat.add_mul_div_left _ _ ws,Nat.div_eq_of_lt mx,Nat.div_eq_of_lt my] using And.intro l r

theorem pair_available {ok : Nat → Prop} {u d a b q : Nat} {xs : List Nat}
    (f : Frame ok u xs) (hu : 0<u) (hd : 0<d) (ha : 0<a) (hb : 0<b)
    (cover : V≤q*(d*a)) (many : (q*(d*b))*u<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b*u≤gap ∧ gap≤a*u := by
  let w := (d*a)*u
  let s := (d*b)*u
  let val := fun x : Nat => x-W*u
  let key := fun x => val x%s+s*(val x/w)
  have sw : 0<s := Nat.mul_pos (Nat.mul_pos hd hb) hu
  have ww : 0<w := Nat.mul_pos (Nat.mul_pos hd ha) hu
  have km : q*s<xs.length := by
    change q*((d*b)*u)<xs.length
    rwa [←Nat.mul_assoc]
  have bound (x) (hx:x∈xs) : key x<q*s := by
    have vb := f.bound x hx
    have valBound : val x < V*u := by dsimp [val]; simp only [M,Nat.add_mul] at vb;omega
    have m:=Nat.mul_le_mul_right u cover
    have lim : val x/w<q := (Nat.div_lt_iff_lt_mul ww).2 (by dsimp [w];rw [←Nat.mul_assoc];omega)
    have mm:=Nat.mul_le_mul_left s (show val x/w+1≤q by omega)
    have re:=Nat.mod_lt (val x) sw
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s q] at mm
    dsimp only [key];omega
  obtain ⟨x,hx,y,hy,lt,eq⟩:=collide f.nodup key km bound
  have pair:=keys (w:=w) (s:=s) sw eq
  have fx := (f.bound x hx).1
  have fy := (f.bound y hy).1
  have inc : val x<val y := by dsimp [val];omega
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq pair.1.symm)
  have tp : 0<t := by
    by_cases z:t=0
    · simp [z] at ht;omega
    · omega
  let gap := (b*u)*t
  have dg : d*gap=val y-val x := by rw [ht]; simp only [s,gap,Nat.mul_assoc]
  have diff : y=x+d*gap := by rw [dg];dsimp [val];omega
  have floor : b*u≤gap := by
    have h := Nat.mul_le_mul_left (b*u) (show 1≤t by omega)
    simpa [gap] using h
  have vx := Nat.mod_add_div (val x) w
  have vy := Nat.mod_add_div (val y) w
  rw [pair.2] at vx
  have yr := Nat.mod_lt (val y) ww
  have upper : gap≤a*u := by
    apply Nat.le_of_mul_le_mul_left (c:=d)
    · have e : d*(a*u)=w := by simp [w,Nat.mul_assoc]
      rw [e,dg];omega
    · exact hd
  have hy' : y∈xs.erase x := (List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,gap,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x),diff,floor,upper⟩

theorem lift_capacity {a b c u v : Nat} (small : a*v+c≤b*v) (vpos : 0<v) (large : v≤u) :
    a*u+c≤b*u := by
  have ab : a≤b := Nat.le_of_mul_le_mul_right (by omega : a*v≤b*v) vpos
  obtain ⟨t,eq⟩:=Nat.exists_eq_add_of_le large
  rw [eq,Nat.mul_add,Nat.mul_add]
  have extra := Nat.mul_le_mul_right t ab
  omega

def plan (d : Nat) : Nat → Nat → Nat → Bool
  | 0, a, _ => decide (M ≤ a)
  | k+1, a, spent =>
    let q := (V+d*a-1)/(d*a)
    let b := ((4*K-2*Seeds)*U0-spent-1)/(d*q*U0)
    decide (0<a ∧ 0<b ∧ V≤q*(d*a) ∧ (q*(d*b))*U0+(spent+1)≤(4*K-2*Seeds)*U0)
      && plan d k (a+b) (spent+2)

theorem schedule {d : Nat} (lo : 0<d) (hi : d≤4) : plan d Steps Seeds 6=true := by
  have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

theorem grow {ok : Nat → Prop} {u d : Nat} (hu : U0≤u) (hd : 0<d)
    (fuel a spent : Nat) {base : Nat} {xs : List Nat} (valid : plan d fuel a spent=true)
    (frame : Frame ok u xs) (room : (4*K-2*Seeds)*u≤xs.length+spent)
    (p : Prog ok xs base d (a*u)) :
    ∃ ys top, Frame ok u ys ∧ ys.length+2*fuel=xs.length ∧
      base+fuel*(W*u)≤top ∧ top≤base+fuel*(M*u) ∧ Prog ok ys top d (M*u) := by
  induction fuel generalizing a base xs spent with
  | zero =>
    have v:M≤a := of_decide_eq_true valid
    have limit:=Nat.mul_le_mul_right u v
    exact ⟨xs,base,frame,by simp,by simp,by simp,fun i hi=>p i (by omega)⟩
  | succ k ih =>
    let q:=(V+d*a-1)/(d*a)
    let b:=((4*K-2*Seeds)*U0-spent-1)/(d*q*U0)
    change (decide (0<a ∧ 0<b ∧ V≤q*(d*a) ∧ (q*(d*b))*U0+(spent+1)≤(4*K-2*Seeds)*U0) && plan d k (a+b) (spent+2))=true at valid
    obtain ⟨h,more⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨ha,hb,cover,few⟩:=of_decide_eq_true h
    obtain ⟨x,y,gap,tail,perm,diff,lo,hi⟩:=pair_available frame (Nat.lt_of_lt_of_le (by decide : 0<U0) hu) hd ha hb cover
      (by have h:=lift_capacity few (by decide) hu;omega)
    have size:=perm.length_eq
    simp only [List.length_cons] at size
    have hx:=perm.symm.subset (List.mem_cons_self (a:=x) (l:=y::tail))
    have hy:=perm.symm.subset (show y∈x::y::tail by simp)
    have ft:=frame.restrict (ys:=tail) (fun z hz=>perm.symm.subset (by simp [hz]))
      (List.nodup_cons.mp (List.nodup_cons.mp (perm.nodup_iff.mp frame.nodup)).2).2
    have pg:=grow_pair perm frame.nodup (frame.good x hx) (frame.good y hy) diff (by omega) p
    have scale : (a+b)*u=a*u+b*u := Nat.add_mul _ _ _
    obtain ⟨ys,top,f,len,minimum,cost,target⟩:=ih (a+b) (spent+2) more ft (by omega)
      (base:=base+x) (fun i h=>pg i (by omega))
    have sizeX: x<M*u := (frame.bound x hx).2
    have minX:W*u≤x := (frame.bound x hx).1
    refine ⟨ys,top,f,by omega,?_,?_,target⟩ <;> rw [Nat.succ_mul] <;> omega

end TargetSums.Band7021.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.Band7021.DensePairs

private theorem partition_count {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter (fun x=> !(f x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x l ih => cases h:f x <;> simp [List.filter,h] at * <;> omega

theorem fiber (label : Nat → Nat) (k h : Nat) {xs : List Nat}
    (bd : ∀ x∈xs,label x<k) (count : k*(h-1)<xs.length) :
    ∃ j<k, ∃ bs : List Nat, bs.Sublist xs ∧ h≤bs.length ∧ ∀ b∈bs,label b=j := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at count
    | cons a l => have bad:=bd a (by simp);omega
  | succ k ih =>
    let isLast:=fun x=>decide (label x=k)
    let yes:=xs.filter isLast
    let no:=xs.filter (fun x=> !(isLast x))
    have len : yes.length+no.length=xs.length:=partition_count isLast xs
    by_cases enough:h≤yes.length
    · exact ⟨k,by omega,yes,List.filter_sublist,enough,fun b hb=>of_decide_eq_true (List.mem_filter.mp hb).2⟩
    · have small (b) (hb:b∈no) : label b<k := by
        have z:=List.mem_filter.mp hb
        have v:=bd b z.1
        have ne : label b≠k := by simpa [isLast] using z.2
        omega
      rw [Nat.succ_mul] at count
      obtain ⟨j,jk,bs,sub,size,all⟩:=ih small (by omega)
      exact ⟨j,by omega,bs,sub.trans List.filter_sublist,size,all⟩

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

theorem geometry (u b s : Nat) (hs:s<6) :
    let j := kind b s
    0<lower s ∧ lower s<upper s ∧ upper s≤5 ∧ j<5 ∧
    vertex u b (upper s)=vertex u b (lower s)+gap j ∧
    vertex u b (lower s)%gap j=residue j ∧ vertex u b (upper s)%gap j=residue j := by
  have cases : s=0∨s=1∨s=2∨s=3∨s=4∨s=5 := by omega
  have parity : b%2=0∨b%2=1 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases parity with h|h <;>
    simp [kind,lower,upper,gap,residue,vertex,W,h] <;> omega

theorem unit_kind (j : Nat) (hj:j<5) : UnitResidue (gap j) (residue j) := by
  have cases : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> unfold UnitResidue <;> decide +kernel

def entries (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :=
  bs.flatMap fun b => [vertex u b (lower (sel b)),vertex u b (upper (sel b))]

theorem paircolor (c : Nat→Fin 3) (u b : Nat) :
    ∃ s : Fin 6, c (vertex u b (lower s))=c (vertex u b (upper s)) := by
  have hit : ∀ (a b d e : Fin 3), a=b∨a=d∨a=e∨b=d∨b=e∨d=e := by decide
  rcases hit (c (vertex u b 1)) (c (vertex u b 2)) (c (vertex u b 3)) (c (vertex u b 5)) with v|v|v|v|v|v
  · exact ⟨0,v⟩
  · exact ⟨1,v⟩
  · exact ⟨2,v⟩
  · exact ⟨3,v⟩
  · exact ⟨4,v⟩
  · exact ⟨5,v⟩

theorem entry_mem {u x : Nat} {sel : Nat → Fin 6} {bs : List Nat} (h : x∈entries u sel bs) :
    ∃ b∈bs, x=vertex u b (lower (sel b)) ∨ x=vertex u b (upper (sel b)) := by
  simpa [entries] using List.mem_flatMap.mp h

theorem entries_length (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :
    (entries u sel bs).length=2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (vertex u b (lower (sel b))::vertex u b (upper (sel b))::entries u sel bs).length=2*(bs.length+1)
    simp [ih];omega

theorem entries_unique {u : Nat} {sel : Nat→Fin 6} {bs : List Nat} (nd:bs.Nodup) :
    (entries u sel bs).Nodup := by
  induction bs with
  | nil => simp [entries]
  | cons b bs ih =>
    have hb: b∉bs := (List.nodup_cons.mp nd).1
    obtain ⟨l0,lh,h5,_⟩:=geometry u b (sel b) (sel b).isLt
    have fresh (off : Nat) (low:0<off) (hi:off≤5) : vertex u b off ∉ entries u sel bs := by
      intro member
      obtain ⟨a,ha,eq|eq⟩:=entry_mem member
      all_goals
        obtain ⟨a0,ah,a5,_⟩ := geometry u a (sel a) (sel a).isLt
        apply hb
        have same : a=b := by unfold vertex at eq;omega
        simpa [same] using ha
    change (vertex u b (lower (sel b))::vertex u b (upper (sel b))::entries u sel bs).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fresh _ (by omega) h5,ih (List.nodup_cons.mp nd).2⟩⟩
    simp only [List.mem_cons,not_or]
    exact ⟨by unfold vertex;omega,fresh _ l0 (by omega)⟩

theorem seed {ok : Nat → Prop} {u d : Nat} {sel : Nat→Fin 6} (bs tail : List Nat)
    (frame : Frame ok u (entries u sel bs++tail))
    (equal : ∀ b∈bs, vertex u b (upper (sel b))=vertex u b (lower (sel b))+d) :
    ∀ base len : Nat, Prog ok (entries u sel bs++tail) base d len →
      ∃ top, base+bs.length*(W*u)≤top ∧ top≤base+bs.length*(M*u) ∧
        Prog ok tail top d (len+bs.length) := by
  induction bs with
  | nil => intro base len prog; exact ⟨base,by simp,by simp,by simpa [entries] using prog⟩
  | cons b bs ih =>
    intro base len prog
    let x := vertex u b (lower (sel b))
    let y := vertex u b (upper (sel b))
    let rest := entries u sel bs++tail
    change Frame ok u (x::y::rest) at frame
    change Prog ok (x::y::rest) base d len at prog
    have hx:x∈x::y::rest:=by simp
    have hy:y∈x::y::rest:=by simp
    have df : y=x+d*1 := by simpa [x,y] using equal b (by simp)
    have pp:=grow_pair (List.Perm.refl _) frame.nodup (frame.good x hx) (frame.good y hy) df (by omega) prog
    have smaller := frame.restrict (ys:=rest) (fun z hz=>by simp [hz])
      (List.nodup_cons.mp (List.nodup_cons.mp frame.nodup).2).2
    obtain ⟨top,lo,hi,done⟩:=ih smaller (fun b hb=>equal b (by simp [hb])) (base+x) (len+1) pp
    have bounds:=frame.bound x hx
    refine ⟨top,?_,?_,?_⟩
    · change base+(bs.length+1)*(W*u)≤top
      rw [Nat.add_mul,Nat.one_mul];omega
    · change top≤base+(bs.length+1)*(M*u)
      rw [Nat.add_mul,Nat.one_mul];omega
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done

end TargetSums.Band7021.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.Band7021.DensePairs

def four (u b : Nat) := [vertex u b 1,vertex u b 2,vertex u b 3,vertex u b 5]
def stock (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (ids : List Nat) :=
  (ids.flatMap (four u)).filter fun x=>c x==k

private theorem four_bounds {u b x : Nat} (h:x∈four u b) :
    ∃ off, 1≤off ∧ off≤5 ∧ x=vertex u b off := by
  simp [four] at h
  rcases h with h|h|h|h <;> subst x
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨2,by decide,by decide,rfl⟩
  · exact ⟨3,by decide,by decide,rfl⟩
  · exact ⟨5,by decide,by decide,rfl⟩

theorem four_unique (u : Nat) {ids : List Nat} (nd : ids.Nodup) : (ids.flatMap (four u)).Nodup := by
  induction ids with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih (List.nodup_cons.mp nd).2,?_⟩
    · simp [four,vertex]
    · intro x hx y hy eq
      obtain ⟨o,lo,hi,xv⟩:=four_bounds hx
      obtain ⟨b',hb',hy'⟩:=List.mem_flatMap.mp hy
      obtain ⟨o',lo',hi',yv⟩:=four_bounds hy'
      have same : b=b' := by simp only [vertex] at xv yv;omega
      exact (List.nodup_cons.mp nd).1 (same ▸ hb')

private theorem four_count (u : Nat) (ids : List Nat) : (ids.flatMap (four u)).length=4*ids.length := by
  induction ids with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons,four,ih];omega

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

private theorem local_count (u b : Nat) (c : Nat→Fin 3) (k : Fin 3) :
    (stock u c k [b]).length≤1+(hit u c k 0 b).toNat+(hit u c k 1 b).toNat+
      (hit u c k 2 b).toNat+(hit u c k 3 b).toNat+(hit u c k 4 b).toNat := by
  have parity:b%2=0 ∨ b%2=1 := by omega
  rcases parity with hp|hp <;>
    cases a:(c (vertex u b 1)==k) <;> cases t:(c (vertex u b 2)==k) <;>
    cases g:(c (vertex u b 3)==k) <;> cases e:(c (vertex u b 5)==k) <;>
    simp [stock,four,hit,tagOK,hp,a,t,g,e,List.filter]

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

theorem good_pair {u b j : Nat} {c : Nat→Fin 3} {k : Fin 3} (jl:j<5) (h:hit u c k j b=true) :
    ∃ s : Fin 6, kind b s=j ∧ c (vertex u b (lower s))=k ∧ c (vertex u b (upper s))=k := by
  have options:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases options with rfl|rfl|rfl|rfl|rfl <;> simp [hit,tagOK] at h
  · rcases h with h|h
    · exact ⟨0,rfl,h⟩
    · exact ⟨3,rfl,h⟩
  · rcases h with h|h
    · exact ⟨1,rfl,h⟩
    · exact ⟨5,rfl,h⟩
  · exact ⟨4,rfl,h⟩
  · exact ⟨2,by simp [kind,h.1.1],h.1.2,h.2⟩
  · exact ⟨2,by simp [kind,h.1.1],h.1.2,h.2⟩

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

theorem abundant {u : Nat} (hu:U0≤u) (c:Nat→Fin 3) :
    ∃ (k:Fin 3) (j:Nat) (sel:Nat→Fin 6) (ids all : List Nat),
      j<5 ∧ ids.Nodup ∧ Seeds*u+3≤ids.length ∧ 4*K*u≤all.length ∧ all.Nodup ∧
      (∀ x∈all, c x=k ∧ W*u≤x ∧ x<M*u) ∧
      (∀ b∈ids,kind b (sel b)=j) ∧ entries u sel ids⊆all := by
  classical
  let blocks:=List.range (3*(K*u))
  let raw:=blocks.flatMap (four u)
  have len:raw.length=12*(K*u):=by rw [show raw=blocks.flatMap (four u) from rfl,four_count];simp [blocks];omega
  have count:3*(4*K*u-1)<raw.length:=by rw [len];simp only [K,U0] at *;omega
  obtain ⟨k',lim,list,sub,size,mono⟩:=fiber (fun x=>(c x).val) 3 (4*K*u) (xs:=raw) (fun x _=>(c x).isLt) count
  let k:Fin 3:=⟨k',lim⟩
  let all:=stock u c k blocks
  have rawND:raw.Nodup:=four_unique u List.nodup_range
  have whole:4*K*u≤all.length:=by
    apply Nat.le_trans size (List.Nodup.length_le_of_subset (sub.nodup rawND) _)
    intro x hx
    have col:c x=k:=Fin.ext (mono x hx)
    exact List.mem_filter.mpr ⟨sub.subset hx,by simpa [col]⟩
  have an : all.Nodup := List.filter_sublist.nodup rawND
  let hits:=fun j=>blocks.filter (hit u c k j)
  have many:=stock_count u c k blocks
  have bl:blocks.length=3*(K*u):=by simp [blocks]
  change all.length≤blocks.length+(hits 0).length+(hits 1).length+(hits 2).length+(hits 3).length+(hits 4).length at many
  have found : ∃ j, j<5 ∧ Seeds*u+3≤(hits j).length := by
    by_cases a:Seeds*u+3≤(hits 0).length
    · exact ⟨0,by decide,a⟩
    by_cases b:Seeds*u+3≤(hits 1).length
    · exact ⟨1,by decide,b⟩
    by_cases d:Seeds*u+3≤(hits 2).length
    · exact ⟨2,by decide,d⟩
    by_cases e:Seeds*u+3≤(hits 3).length
    · exact ⟨3,by decide,e⟩
    exact ⟨4,by decide,by simp only [Seeds,K,U0] at *;omega⟩
  obtain ⟨j,jl,nj⟩:=found
  let sel:=fun b => if h:hit u c k j b=true then (good_pair jl h).choose else (0 : Fin 6)
  have info (b) (hb:b∈hits j) : kind b (sel b)=j ∧ c (vertex u b (lower (sel b)))=k ∧ c (vertex u b (upper (sel b)))=k := by
    have h:hit u c k j b=true:=(List.mem_filter.mp hb).2
    simpa only [sel,dif_pos h] using (good_pair jl h).choose_spec
  refine ⟨k,j,sel,hits j,all,jl,List.filter_sublist.nodup List.nodup_range,nj,whole,an,?_,fun b hb=>(info b hb).1,?_⟩
  · intro x hx
    obtain ⟨rawMem,hcol⟩:=List.mem_filter.mp hx
    obtain ⟨b,hb,inside⟩:=List.mem_flatMap.mp rawMem
    obtain ⟨o,low,high,eq⟩:=four_bounds inside
    have limB:b<3*(K*u):=List.mem_range.mp hb
    exact ⟨beq_iff_eq.mp hcol,by simp only [eq,vertex];omega,by simp only [eq,vertex,M,V,K,W] at *;omega⟩
  · intro x hx
    obtain ⟨b,hb,which⟩:=entry_mem hx
    have inBlock: b∈blocks := (List.mem_filter.mp hb).1
    have actual:=info b hb
    have elig : ∀ s : Fin 6, vertex u b (lower s)∈four u b ∧ vertex u b (upper s)∈four u b := by
      intro s
      have lim:=s.isLt
      have cas:s.val=0∨s.val=1∨s.val=2∨s.val=3∨s.val=4∨s.val=5:=by omega
      rcases cas with h|h|h|h|h|h <;> simp [four,lower,upper,h]
    rcases which with e|e
    · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,inBlock,e ▸ (elig (sel b)).1⟩,by simp [e,actual.2.1]⟩
    · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,inBlock,e ▸ (elig (sel b)).2⟩,by simp [e,actual.2.2]⟩

end TargetSums.Band7021.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.Band7021.DensePairs

theorem prepare {n u : Nat} (hu : U0≤u) (big : M*u<n) (c : Nat→Fin 3) :
    ∃ (k : Fin 3) (d r base : Nat) (reserve pool : List Nat),
      let ok := fun x => 0<x ∧ x<n ∧ c x=k
      let free := fun x => ok x ∧ x∉reserve
      UnitResidue d r ∧ reserve.length=d-1 ∧ reserve.Nodup ∧
      (∀ x∈reserve, ok x ∧ x≤M*u ∧ x%d=r%d) ∧ Frame free u pool ∧
      4*K*u≤pool.length+2*(Seeds*u)+2*(d-1) ∧
      (Seeds*u)*(W*u)≤base ∧ base≤(Seeds*u)*(M*u) ∧ Prog free pool base d (Seeds*u) := by
  classical
  obtain ⟨k,j,sel,group,all,jl,groupND,groupLen,whole,allND,allGood,groupLabel,inside⟩ := abundant hu c
  let d := gap j
  let r := residue j
  have unit : UnitResidue d r := unit_kind j jl
  have dlim := unit.2.1
  let part := group.take (Seeds*u+(d-1))
  have partLen : part.length=Seeds*u+(d-1) := by
    have h:Seeds*u+(d-1)≤group.length := by omega
    simp [part,List.length_take,Nat.min_eq_left h]
  let reserveIds := part.take (d-1)
  let seedIds := part.drop (d-1)
  have spl : reserveIds++seedIds=part := List.take_append_drop _ _
  have rlen : reserveIds.length=d-1 := by
    have h:d-1≤part.length:=by omega
    simp [reserveIds,List.length_take,Nat.min_eq_left h]
  have slen : seedIds.length=Seeds*u := by simp [seedIds,List.length_drop,partLen]
  let first := entries u sel reserveIds
  have sorted : (first++entries u sel seedIds)=entries u sel part := by rw [←spl];simp [entries,first]
  have nd : (first++entries u sel seedIds).Nodup :=
    sorted.symm ▸ entries_unique ((List.take_sublist _ _).nodup groupND)
  have incl : first++entries u sel seedIds⊆all := by
    rw [sorted]
    intro x hx
    obtain ⟨b,hb,which⟩:=entry_mem hx
    apply inside
    apply List.mem_flatMap.mpr
    refine ⟨b,(List.take_sublist _ _).subset hb,?_⟩
    simpa [List.mem_cons,List.mem_singleton] using which
  obtain ⟨rem,order⟩:=extract nd incl
  let active := entries u sel seedIds++rem
  have remlen:=order.length_eq
  simp only [List.length_append,entries_length,rlen,slen] at remlen
  have allOrder : all.Perm (first++active) := by simpa only [active,List.append_assoc] using order
  have uniq : (first++active).Nodup:=allOrder.nodup_iff.mp allND
  let reserve := first.take (d-1)
  have firstLen : first.length=2*(d-1) := by rw [show first=entries u sel reserveIds from rfl,entries_length,rlen]
  have reslen : reserve.length=d-1 := by
    have h:d-1≤first.length:=by omega
    simp [reserve,List.length_take,Nat.min_eq_left h]
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  let free := fun x => ok x ∧ x∉reserve
  have common (x) (mem:x∈first++active) : ok x ∧ W*u≤x ∧ x<M*u := by
    obtain ⟨color,lb,ub⟩:=allGood x (allOrder.symm.subset mem)
    refine ⟨⟨?_,by omega,color⟩,lb,ub⟩
    have up:0<u:=Nat.lt_of_lt_of_le (by decide : 0<U0) hu
    have wp:=Nat.mul_pos (by decide : 0<W) up
    omega
  have geom (b) (hb:b∈part) :
      vertex u b (upper (sel b))=vertex u b (lower (sel b))+d ∧
      vertex u b (lower (sel b))%d=r ∧ vertex u b (upper (sel b))%d=r := by
    have eq : kind b (sel b)=j := groupLabel b ((List.take_sublist _ _).subset hb)
    have g := (geometry u b (sel b) (sel b).isLt).2.2.2.2
    simpa only [eq,d,r] using g
  have resOK (x) (hx:x∈reserve) : ok x ∧ x≤M*u ∧ x%d=r%d := by
    have inFirst : x∈first := (List.take_sublist _ _).subset hx
    have h:=common x (List.mem_append_left active inFirst)
    obtain ⟨b,hb,case'⟩:=entry_mem inFirst
    have g:=geom b ((List.take_sublist _ _).subset hb)
    have eq:x%d=r := by rcases case' with l|l <;> simp only [l] <;> first | exact g.2.1 | exact g.2.2
    exact ⟨h.1,by omega,by rw [←eq,Nat.mod_mod]⟩
  have frame : Frame free u active := by
    refine ⟨(List.nodup_append.mp uniq).2.1,?_,?_⟩
    · intro x hx
      refine ⟨(common x (List.mem_append_right _ hx)).1,?_⟩
      intro hr
      exact (List.nodup_append.mp uniq).2.2 x ((List.take_sublist _ _).subset hr) x hx rfl
    · intro x hx
      exact (common x (List.mem_append_right _ hx)).2
  have start : Prog free active 0 d 0 := by
    intro i hi
    have e:i=0:=by omega
    simpa [e] using zeroMade free active
  obtain ⟨base,lo,hi,prog⟩ := seed seedIds rem frame
    (fun b hb=>(geom b ((List.drop_sublist _ _).subset hb)).1) 0 0 start
  have irr := (List.take_sublist (d-1) first).nodup (List.nodup_append.mp uniq).1
  refine ⟨k,d,r,base,reserve,rem,unit,reslen,irr,resOK,
    frame.restrict (fun x hx=> List.mem_append_right _ hx) (List.nodup_append.mp frame.nodup).2.1,?_,?_,?_,?_⟩
  · rw [firstLen] at remlen;omega
  · simpa only [Nat.zero_add,slen] using lo
  · simpa only [Nat.zero_add,slen] using hi
  · simpa only [Nat.zero_add,slen] using prog

end TargetSums.Band7021.DensePairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.Band7021.DensePairs

def bottom (u : Nat) := (Seeds*u+(Steps+3))*(M*u)

private theorem overlap {u z : Nat} (hu : U0≤u)
    (sz : (4*K-Seeds)*u≤z+(Steps+6)) : bottom (u+1) ≤ z*(W*u) := by
  let t:=u-U0
  have eq:u=t+U0 := by dsimp [t];omega
  rw [eq]
  have count : 223*t+385≤z := by
    change 223*u≤z+61 at sz
    have ux : u=t+2 := eq
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (W*(t+U0)) count)
  have quad:=Nat.mul_le_mul_left t (Nat.mul_le_mul_left t (show 7170≤90984 by decide))
  simp [bottom,K,Seeds,Steps,U0,W,M,V,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] <;> omega

private theorem bottom_strict (u : Nat) : bottom u < bottom (u+1) := by
  simp [bottom,K,Seeds,Steps,W,M,V,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] <;> omega

private theorem choose_scale (n : Nat) (big:bottom U0≤n) :
    ∃ u, U0≤u ∧ bottom u≤n ∧ n<bottom (u+1) := by
  induction n with
  | zero =>
    have positive : 0<bottom U0 := by decide
    omega
  | succ n ih =>
    by_cases b:bottom U0≤n
    · obtain ⟨u,h,lo,hi⟩:=ih b
      by_cases beyond:bottom (u+1)≤n+1
      · exact ⟨u+1,by omega,beyond,by have v:=bottom_strict (u+1);omega⟩
      · exact ⟨u,h,by omega,by omega⟩
    · exact ⟨U0,by omega,by omega,by have v:=bottom_strict U0;omega⟩

theorem scale_forces {n u : Nat} (hu:U0≤u) (lo:bottom u≤n) (next:n<bottom (u+1)) :
    ¬Avoidable n 3 := by
  rintro ⟨c,no⟩
  have up:0<u:=by change 2≤u at hu;omega
  let cap:=M*u
  have positive:0<cap:=Nat.mul_pos (by decide : 0<M) up
  have big:M*u<n:=by
    have h:=Nat.mul_lt_mul_of_pos_right (show 1<Seeds*u+(Steps+3) by simp [Steps]) positive
    change (Seeds*u+(Steps+3))*cap≤n at lo
    simpa only [Nat.one_mul] using Nat.lt_of_lt_of_le h lo
  obtain ⟨k,d,r,base,res,pool,unit,nres,nd,resgood,frame,psize,baseLo,baseHi,pg⟩:=prepare hu big c
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  let free := fun x => ok x ∧ x∉res
  have dpos := unit.1
  have dmax := unit.2.1
  have slots : (4*K-2*Seeds)*u≤pool.length+6 := by
    simp only [K,Seeds,Steps] at *;omega
  obtain ⟨ys,top,fy,sz,minB,money,progress⟩:=grow hu dpos Steps Seeds 6 (schedule dpos dmax) frame slots pg
  have clean : (res++ys).Nodup := List.nodup_append.mpr ⟨nd,fy.nodup,by
    intro x hx y hy eq
    subst y
    exact (fy.good x hy).2 hx⟩
  have actual : Prog ok (res++ys) top d cap := by
    intro i hi
    obtain ⟨l,un,all,total⟩ := progress i hi
    refine ⟨l,un,?_,total⟩
    intro x hx
    obtain ⟨⟨ox,rx⟩,yx⟩:=all x hx
    exact ⟨ox,fun h => (List.mem_append.mp h).elim rx yx⟩
  have inter:=continuous unit clean nres (fun x hx=>(resgood x hx).2.2)
    (fun x hx=>(resgood x hx).2.1) (fun x hx=>(resgood x hx).1) actual
  have wid:(top+(d-1)*cap)+cap≤top+d*cap:=by
    have e:(d-1)*cap+cap=d*cap:=by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
    omega
  have entire:=absorb wid fy.nodup (fun x hx=>And.intro (fy.good x hx).1 (Nat.le_of_lt (fy.bound x hx).2)) inter
  have charge:=Nat.mul_le_mul_right cap (show d-1≤3 by omega)
  have lowBound:top+(d-1)*cap≤n:=by
    change (Seeds*u+(Steps+3))*cap≤n at lo
    rw [Nat.add_mul,Nat.add_mul] at lo
    change base≤(Seeds*u)*cap at baseHi
    change top≤base+Steps*cap at money
    omega
  have count : (4*K-Seeds)*u≤(ys.length+(Seeds*u+Steps))+(Steps+6) := by
    simp only [K,Seeds,Steps] at *;omega
  have ceiling:=overlap hu count
  rw [Nat.add_mul] at ceiling
  have credit : (Seeds*u+Steps)*(W*u)≤top := by rw [Nat.add_mul];omega
  have weight:=sum_ge (xs:=ys) (fun x hx=>(fy.bound x hx).1)
  apply no
  apply made_represents
  exact entire n lowBound (by omega)

theorem all_large (n : Nat) (hn : 195024≤n) : ¬TargetSums.Avoidable n 3 := by
  have eq : bottom U0=195024 := by decide
  obtain ⟨u,hu,lo,hi⟩ := choose_scale n (eq.symm ▸ hn)
  exact scale_forces hu lo hi

end TargetSums.Band7021.DensePairs
set_option maxRecDepth 20000
namespace TargetSums.Band7021.PackedPairs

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

theorem continuous {ok : Nat → Prop} {chosen rest : List Nat} {base d r cap : Nat}
    (unit : UnitResidue d r) (nd : (chosen++rest).Nodup)
    (nchosen : chosen.length=d-1) (same : ∀ x∈chosen,x%d=r%d)
    (small : ∀ x∈chosen,x≤cap) (good : ∀ x∈chosen,ok x)
    (prog : Prog ok (chosen++rest) base d cap) :
    ∀ n, base+(d-1)*cap≤n → n≤base+d*cap → Made ok rest n := by
  intro n lo hi
  have dp : 0<d := unit.1
  obtain ⟨j,jd,res⟩:=choose_residue unit (n-base)
  have sub:=List.take_sublist j chosen
  have size : (chosen.take j).length=j := by simp [List.length_take,nchosen];omega
  have bound := sum_le (xs:=chosen.take j) (fun x hx=>small x (sub.subset hx))
  rw [size] at bound
  have mul:=Nat.mul_le_mul_right cap (show j≤d-1 by omega)
  let s:=(chosen.take j).sum
  have rmod : s%d=(n-base)%d := by
    rw [show s=(chosen.take j).sum from rfl,sum_congr_residue (r:=r) (fun x hx=>same x (sub.subset hx)),size,res]
  have sn : s≤n-base := by dsimp [s];omega
  have dz : (n-base-s)%d=0 := Nat.sub_mod_eq_zero_of_mod_eq rmod.symm
  have eq:=Nat.mod_add_div (n-base-s) d
  rw [dz,Nat.zero_add] at eq
  let i:=(n-base-s)/d
  have eq' : d*i=n-base-s := eq
  have ic : i≤cap := by
    apply Nat.le_of_mul_le_mul_left (c:=d)
    · omega
    · exact dp
  have result:=add_selected (prog i ic) nd sub good
  change Made ok rest (base+d*i+s) at result
  exact (show base+d*i+s=n by omega) ▸ result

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

end TargetSums.Band7021.PackedPairs
namespace TargetSums.Band7021.PackedPairs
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
end TargetSums.Band7021.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.Band7021.PackedPairs
variable [cfg : Setting]

structure Frame (ok : Nat → Prop) (u : Nat) (xs : List Nat) : Prop where
  nodup : xs.Nodup
  good : ∀ x∈xs, ok x
  bound : ∀ x∈xs, W*u≤x ∧ x<M*u

theorem Frame.restrict {ok : Nat → Prop} {u : Nat} {xs ys : List Nat}
    (f : Frame ok u xs) (sub : ys⊆xs) (nd : ys.Nodup) : Frame ok u ys :=
  ⟨nd,fun x hx=>f.good x (sub hx),fun x hx=>f.bound x (sub hx)⟩

private theorem collide {xs : List Nat} (nd : xs.Nodup) (key : Nat → Nat) {k : Nat}
    (many : k < xs.length) (bounded : ∀ x∈xs,key x<k) :
    ∃ x∈xs, ∃ y∈xs, x<y ∧ key x=key y := by
  classical
  apply Classical.byContradiction
  intro none
  have nd' : (xs.map key).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    by_cases lt : x<y
    · exact none ⟨x,hx,y,hy,lt,eq⟩
    · exact none ⟨y,hy,x,hx,by omega,eq.symm⟩))
  have count:=nd'.length_le_of_subset (l₂:=List.range k) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
    exact List.mem_range.mpr (bounded x hx))
  simp at count
  omega

private theorem keys {w s X Y : Nat} (ws : 0<s)
    (h : X%s+s*(X/w)=Y%s+s*(Y/w)) : X%s=Y%s ∧ X/w=Y/w := by
  have l:=congrArg (· % s) h
  have r:=congrArg (· / s) h
  have mx:=Nat.mod_lt X ws
  have my:=Nat.mod_lt Y ws
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt mx, Nat.mod_eq_of_lt my,
    Nat.add_mul_div_left _ _ ws,Nat.div_eq_of_lt mx,Nat.div_eq_of_lt my] using And.intro l r

theorem pair_available {ok : Nat → Prop} {u d a b q : Nat} {xs : List Nat}
    (f : Frame ok u xs) (hu : 0<u) (hd : 0<d) (ha : 0<a) (hb : 0<b)
    (cover : V≤q*(d*a)) (many : (q*(d*b))*u<xs.length) :
    ∃ x y gap tail, xs.Perm (x::y::tail) ∧ y=x+d*gap ∧ b*u≤gap ∧ gap≤a*u := by
  let w := (d*a)*u
  let s := (d*b)*u
  let val := fun x : Nat => x-W*u
  let key := fun x => val x%s+s*(val x/w)
  have sw : 0<s := Nat.mul_pos (Nat.mul_pos hd hb) hu
  have ww : 0<w := Nat.mul_pos (Nat.mul_pos hd ha) hu
  have km : q*s<xs.length := by
    change q*((d*b)*u)<xs.length
    rwa [←Nat.mul_assoc]
  have bound (x) (hx:x∈xs) : key x<q*s := by
    have vb := f.bound x hx
    have valBound : val x < V*u := by dsimp [val]; simp only [M,Nat.add_mul] at vb;omega
    have m:=Nat.mul_le_mul_right u cover
    have lim : val x/w<q := (Nat.div_lt_iff_lt_mul ww).2 (by dsimp [w];rw [←Nat.mul_assoc];omega)
    have mm:=Nat.mul_le_mul_left s (show val x/w+1≤q by omega)
    have re:=Nat.mod_lt (val x) sw
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s q] at mm
    dsimp only [key];omega
  obtain ⟨x,hx,y,hy,lt,eq⟩:=collide f.nodup key km bound
  have pair:=keys (w:=w) (s:=s) sw eq
  have fx := (f.bound x hx).1
  have fy := (f.bound y hy).1
  have inc : val x<val y := by dsimp [val];omega
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq pair.1.symm)
  have tp : 0<t := by
    by_cases z:t=0
    · simp [z] at ht;omega
    · omega
  let gap := (b*u)*t
  have dg : d*gap=val y-val x := by rw [ht]; simp only [s,gap,Nat.mul_assoc]
  have diff : y=x+d*gap := by rw [dg];dsimp [val];omega
  have floor : b*u≤gap := by
    have h := Nat.mul_le_mul_left (b*u) (show 1≤t by omega)
    simpa [gap] using h
  have vx := Nat.mod_add_div (val x) w
  have vy := Nat.mod_add_div (val y) w
  rw [pair.2] at vx
  have yr := Nat.mod_lt (val y) ww
  have upper : gap≤a*u := by
    apply Nat.le_of_mul_le_mul_left (c:=d)
    · have e : d*(a*u)=w := by simp [w,Nat.mul_assoc]
      rw [e,dg];omega
    · exact hd
  have hy' : y∈xs.erase x := (List.mem_erase_of_ne (by omega)).mpr hy
  exact ⟨x,y,gap,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x),diff,floor,upper⟩

theorem lift_capacity {a b c u v : Nat} (small : a*v+c≤b*v) (vpos : 0<v) (large : v≤u) :
    a*u+c≤b*u := by
  have ab : a≤b := Nat.le_of_mul_le_mul_right (by omega : a*v≤b*v) vpos
  obtain ⟨t,eq⟩:=Nat.exists_eq_add_of_le large
  rw [eq,Nat.mul_add,Nat.mul_add]
  have extra := Nat.mul_le_mul_right t ab
  omega

def plan (d : Nat) : Nat → Nat → Nat → Bool
  | 0, a, _ => decide (M ≤ a)
  | k+1, a, spent =>
    let q := (V+d*a-1)/(d*a)
    let b := ((4*K-2*Seeds)*U0-spent-1)/(d*q*U0)
    decide (0<a ∧ 0<b ∧ V≤q*(d*a) ∧ (q*(d*b))*U0+(spent+1)≤(4*K-2*Seeds)*U0)
      && plan d k (a+b) (spent+2)

theorem grow {ok : Nat → Prop} {u d : Nat} (hu : U0≤u) (hd : 0<d)
    (fuel a spent : Nat) {base : Nat} {xs : List Nat} (valid : plan d fuel a spent=true)
    (frame : Frame ok u xs) (room : (4*K-2*Seeds)*u≤xs.length+spent)
    (p : Prog ok xs base d (a*u)) :
    ∃ ys top, Frame ok u ys ∧ ys.length+2*fuel=xs.length ∧
      base+fuel*(W*u)≤top ∧ top≤base+fuel*(M*u) ∧ Prog ok ys top d (M*u) ∧ Trace xs ys fuel base top := by
  induction fuel generalizing a base xs spent with
  | zero =>
    have v:M≤a := of_decide_eq_true valid
    have limit:=Nat.mul_le_mul_right u v
    exact ⟨xs,base,frame,by simp,by simp,by simp,(fun i hi=>p i (by omega)),trace_start frame.nodup base⟩
  | succ k ih =>
    let q:=(V+d*a-1)/(d*a)
    let b:=((4*K-2*Seeds)*U0-spent-1)/(d*q*U0)
    change (decide (0<a ∧ 0<b ∧ V≤q*(d*a) ∧ (q*(d*b))*U0+(spent+1)≤(4*K-2*Seeds)*U0) && plan d k (a+b) (spent+2))=true at valid
    obtain ⟨h,more⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨ha,hb,cover,few⟩:=of_decide_eq_true h
    obtain ⟨x,y,gap,tail,perm,diff,lo,hi⟩:=pair_available frame (Nat.lt_of_lt_of_le (by decide : 0<U0) hu) hd ha hb cover
      (by have h:=lift_capacity few (by decide) hu;omega)
    have size:=perm.length_eq
    simp only [List.length_cons] at size
    have hx:=perm.symm.subset (List.mem_cons_self (a:=x) (l:=y::tail))
    have hy:=perm.symm.subset (show y∈x::y::tail by simp)
    have ft:=frame.restrict (ys:=tail) (fun z hz=>perm.symm.subset (by simp [hz]))
      (List.nodup_cons.mp (List.nodup_cons.mp (perm.nodup_iff.mp frame.nodup)).2).2
    have pg:=grow_pair perm frame.nodup (frame.good x hx) (frame.good y hy) diff (by omega) p
    have scale : (a+b)*u=a*u+b*u := Nat.add_mul _ _ _
    obtain ⟨ys,top,f,len,minimum,cost,target,track⟩:=ih (a+b) (spent+2) more ft (by omega)
      (base:=base+x) (fun i h=>pg i (by omega))
    have sizeX: x<M*u := (frame.bound x hx).2
    have minX:W*u≤x := (frame.bound x hx).1
    refine ⟨ys,top,f,by omega,?_,?_,target,trace_step perm frame.nodup track⟩ <;> rw [Nat.succ_mul] <;> omega

end TargetSums.Band7021.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.Band7021.PackedPairs
variable [cfg : Setting]

private theorem partition_count {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter (fun x=> !(f x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x l ih => cases h:f x <;> simp [List.filter,h] at * <;> omega

theorem fiber (label : Nat → Nat) (k h : Nat) {xs : List Nat}
    (bd : ∀ x∈xs,label x<k) (count : k*(h-1)<xs.length) :
    ∃ j<k, ∃ bs : List Nat, bs.Sublist xs ∧ h≤bs.length ∧ ∀ b∈bs,label b=j := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at count
    | cons a l => have bad:=bd a (by simp);omega
  | succ k ih =>
    let isLast:=fun x=>decide (label x=k)
    let yes:=xs.filter isLast
    let no:=xs.filter (fun x=> !(isLast x))
    have len : yes.length+no.length=xs.length:=partition_count isLast xs
    by_cases enough:h≤yes.length
    · exact ⟨k,by omega,yes,List.filter_sublist,enough,fun b hb=>of_decide_eq_true (List.mem_filter.mp hb).2⟩
    · have small (b) (hb:b∈no) : label b<k := by
        have z:=List.mem_filter.mp hb
        have v:=bd b z.1
        have ne : label b≠k := by simpa [isLast] using z.2
        omega
      rw [Nat.succ_mul] at count
      obtain ⟨j,jk,bs,sub,size,all⟩:=ih small (by omega)
      exact ⟨j,by omega,bs,sub.trans List.filter_sublist,size,all⟩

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

theorem geometry (u b s : Nat) (hs:s<6) :
    let j := kind b s
    0<lower s ∧ lower s<upper s ∧ upper s≤5 ∧ j<5 ∧
    vertex u b (upper s)=vertex u b (lower s)+gap j ∧
    vertex u b (lower s)%gap j=residue j ∧ vertex u b (upper s)%gap j=residue j := by
  have cases : s=0∨s=1∨s=2∨s=3∨s=4∨s=5 := by omega
  have parity : b%2=0∨b%2=1 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases parity with h|h <;>
    simp [kind,lower,upper,gap,residue,vertex,W,Nat.mul_assoc,h] <;> omega

theorem unit_kind (j : Nat) (hj:j<5) : UnitResidue (gap j) (residue j) := by
  have cases : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> unfold UnitResidue <;> decide +kernel

def entries (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :=
  bs.flatMap fun b => [vertex u b (lower (sel b)),vertex u b (upper (sel b))]

theorem paircolor (c : Nat→Fin 3) (u b : Nat) :
    ∃ s : Fin 6, c (vertex u b (lower s))=c (vertex u b (upper s)) := by
  have hit : ∀ (a b d e : Fin 3), a=b∨a=d∨a=e∨b=d∨b=e∨d=e := by decide
  rcases hit (c (vertex u b 1)) (c (vertex u b 2)) (c (vertex u b 3)) (c (vertex u b 5)) with v|v|v|v|v|v
  · exact ⟨0,v⟩
  · exact ⟨1,v⟩
  · exact ⟨2,v⟩
  · exact ⟨3,v⟩
  · exact ⟨4,v⟩
  · exact ⟨5,v⟩

theorem entry_mem {u x : Nat} {sel : Nat → Fin 6} {bs : List Nat} (h : x∈entries u sel bs) :
    ∃ b∈bs, x=vertex u b (lower (sel b)) ∨ x=vertex u b (upper (sel b)) := by
  simpa [entries] using List.mem_flatMap.mp h

theorem entries_length (u : Nat) (sel : Nat → Fin 6) (bs : List Nat) :
    (entries u sel bs).length=2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (vertex u b (lower (sel b))::vertex u b (upper (sel b))::entries u sel bs).length=2*(bs.length+1)
    simp [ih];omega

theorem entries_unique {u : Nat} {sel : Nat→Fin 6} {bs : List Nat} (nd:bs.Nodup) :
    (entries u sel bs).Nodup := by
  induction bs with
  | nil => simp [entries]
  | cons b bs ih =>
    have hb: b∉bs := (List.nodup_cons.mp nd).1
    obtain ⟨l0,lh,h5,_⟩:=geometry u b (sel b) (sel b).isLt
    have fresh (off : Nat) (low:0<off) (hi:off≤5) : vertex u b off ∉ entries u sel bs := by
      intro member
      obtain ⟨a,ha,eq|eq⟩:=entry_mem member
      all_goals
        obtain ⟨a0,ah,a5,_⟩ := geometry u a (sel a) (sel a).isLt
        apply hb
        have same : a=b := by unfold vertex at eq;omega
        simpa [same] using ha
    change (vertex u b (lower (sel b))::vertex u b (upper (sel b))::entries u sel bs).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fresh _ (by omega) h5,ih (List.nodup_cons.mp nd).2⟩⟩
    simp only [List.mem_cons,not_or]
    exact ⟨by unfold vertex;omega,fresh _ l0 (by omega)⟩

theorem seed {ok : Nat → Prop} {u d : Nat} {sel : Nat→Fin 6} (bs tail : List Nat)
    (frame : Frame ok u (entries u sel bs++tail))
    (equal : ∀ b∈bs, vertex u b (upper (sel b))=vertex u b (lower (sel b))+d) :
    ∀ base len : Nat, Prog ok (entries u sel bs++tail) base d len →
      ∃ top, base+bs.length*(W*u)≤top ∧ top≤base+bs.length*(M*u) ∧
        Prog ok tail top d (len+bs.length) ∧ Trace (entries u sel bs++tail) tail bs.length base top := by
  induction bs with
  | nil => intro base len prog; exact ⟨base,by simp,by simp,by simpa [entries] using prog,by simpa [entries] using trace_start frame.nodup base⟩
  | cons b bs ih =>
    intro base len prog
    let x := vertex u b (lower (sel b))
    let y := vertex u b (upper (sel b))
    let rest := entries u sel bs++tail
    change Frame ok u (x::y::rest) at frame
    change Prog ok (x::y::rest) base d len at prog
    have hx:x∈x::y::rest:=by simp
    have hy:y∈x::y::rest:=by simp
    have df : y=x+d*1 := by simpa [x,y] using equal b (by simp)
    have pp:=grow_pair (List.Perm.refl _) frame.nodup (frame.good x hx) (frame.good y hy) df (by omega) prog
    have smaller := frame.restrict (ys:=rest) (fun z hz=>by simp [hz])
      (List.nodup_cons.mp (List.nodup_cons.mp frame.nodup).2).2
    obtain ⟨top,lo,hi,done,track⟩:=ih smaller (fun b hb=>equal b (by simp [hb])) (base+x) (len+1) pp
    have bounds:=frame.bound x hx
    refine ⟨top,?_,?_,?_,trace_step (List.Perm.refl _) frame.nodup track⟩
    · change base+(bs.length+1)*(W*u)≤top
      rw [Nat.add_mul,Nat.one_mul];omega
    · change top≤base+(bs.length+1)*(M*u)
      rw [Nat.add_mul,Nat.one_mul];omega
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done

end TargetSums.Band7021.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.Band7021.PackedPairs
variable [cfg : Setting]

def four (u b : Nat) := [vertex u b 1,vertex u b 2,vertex u b 3,vertex u b 5]
def stock (u : Nat) (c : Nat→Fin 3) (k : Fin 3) (ids : List Nat) :=
  (ids.flatMap (four u)).filter fun x=>c x==k

private theorem four_bounds {u b x : Nat} (h:x∈four u b) :
    ∃ off, 1≤off ∧ off≤5 ∧ x=vertex u b off := by
  simp [four] at h
  rcases h with h|h|h|h <;> subst x
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨2,by decide,by decide,rfl⟩
  · exact ⟨3,by decide,by decide,rfl⟩
  · exact ⟨5,by decide,by decide,rfl⟩

theorem four_unique (u : Nat) {ids : List Nat} (nd : ids.Nodup) : (ids.flatMap (four u)).Nodup := by
  induction ids with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih (List.nodup_cons.mp nd).2,?_⟩
    · simp [four,vertex]
    · intro x hx y hy eq
      obtain ⟨o,lo,hi,xv⟩:=four_bounds hx
      obtain ⟨b',hb',hy'⟩:=List.mem_flatMap.mp hy
      obtain ⟨o',lo',hi',yv⟩:=four_bounds hy'
      have same : b=b' := by simp only [vertex] at xv yv;omega
      exact (List.nodup_cons.mp nd).1 (same ▸ hb')

private theorem four_count (u : Nat) (ids : List Nat) : (ids.flatMap (four u)).length=4*ids.length := by
  induction ids with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons,four,ih];omega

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

private theorem local_count (u b : Nat) (c : Nat→Fin 3) (k : Fin 3) :
    (stock u c k [b]).length≤1+(hit u c k 0 b).toNat+(hit u c k 1 b).toNat+
      (hit u c k 2 b).toNat+(hit u c k 3 b).toNat+(hit u c k 4 b).toNat := by
  have parity:b%2=0 ∨ b%2=1 := by omega
  rcases parity with hp|hp <;>
    cases a:(c (vertex u b 1)==k) <;> cases t:(c (vertex u b 2)==k) <;>
    cases g:(c (vertex u b 3)==k) <;> cases e:(c (vertex u b 5)==k) <;>
    simp [stock,four,hit,tagOK,hp,a,t,g,e,List.filter]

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

theorem good_pair {u b j : Nat} {c : Nat→Fin 3} {k : Fin 3} (jl:j<5) (h:hit u c k j b=true) :
    ∃ s : Fin 6, kind b s=j ∧ c (vertex u b (lower s))=k ∧ c (vertex u b (upper s))=k := by
  have options:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases options with rfl|rfl|rfl|rfl|rfl <;> simp [hit,tagOK] at h
  · rcases h with h|h
    · exact ⟨0,rfl,h⟩
    · exact ⟨3,rfl,h⟩
  · rcases h with h|h
    · exact ⟨1,rfl,h⟩
    · exact ⟨5,rfl,h⟩
  · exact ⟨4,rfl,h⟩
  · exact ⟨2,by simp [kind,h.1.1],h.1.2,h.2⟩
  · exact ⟨2,by simp [kind,h.1.1],h.1.2,h.2⟩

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

theorem abundant (stockBound : 5*(Seeds+2)<K) {u : Nat} (hu:U0≤u) (c:Nat→Fin 3) :
    ∃ (k:Fin 3) (j:Nat) (sel:Nat→Fin 6) (ids all : List Nat),
      j<5 ∧ ids.Nodup ∧ Seeds*u+3≤ids.length ∧ 4*K*u≤all.length ∧ all.Nodup ∧
      (∀ x∈all, c x=k ∧ W*u≤x ∧ x<M*u ∧ Allowed (W*u) x) ∧
      (∀ b∈ids,kind b (sel b)=j) ∧ entries u sel ids⊆all := by
  classical
  let blocks:=List.range (3*(K*u))
  let raw:=blocks.flatMap (four u)
  have len:raw.length=12*(K*u):=by rw [show raw=blocks.flatMap (four u) from rfl,four_count];simp [blocks];omega
  have count:3*(4*K*u-1)<raw.length:=by
    rw [len,Nat.mul_assoc 4 K u]
    have pos : 0<u := Nat.lt_of_lt_of_le (by decide : 0<U0) hu
    have kp : 0<K*u:=Nat.mul_pos cfg.kpos pos
    omega
  obtain ⟨k',lim,list,sub,size,mono⟩:=fiber (fun x=>(c x).val) 3 (4*K*u) (xs:=raw) (fun x _=>(c x).isLt) count
  let k:Fin 3:=⟨k',lim⟩
  let all:=stock u c k blocks
  have rawND:raw.Nodup:=four_unique u List.nodup_range
  have whole:4*K*u≤all.length:=by
    apply Nat.le_trans size (List.Nodup.length_le_of_subset (sub.nodup rawND) _)
    intro x hx
    have col:c x=k:=Fin.ext (mono x hx)
    exact List.mem_filter.mpr ⟨sub.subset hx,by simp [col]⟩
  have an : all.Nodup := List.filter_sublist.nodup rawND
  let hits:=fun j=>blocks.filter (hit u c k j)
  have many:=stock_count u c k blocks
  have bl:blocks.length=3*(K*u):=by simp [blocks]
  change all.length≤blocks.length+(hits 0).length+(hits 1).length+(hits 2).length+(hits 3).length+(hits 4).length at many
  have found : ∃ j, j<5 ∧ Seeds*u+3≤(hits j).length := by
    by_cases a:Seeds*u+3≤(hits 0).length
    · exact ⟨0,by decide,a⟩
    by_cases b:Seeds*u+3≤(hits 1).length
    · exact ⟨1,by decide,b⟩
    by_cases d:Seeds*u+3≤(hits 2).length
    · exact ⟨2,by decide,d⟩
    by_cases e:Seeds*u+3≤(hits 3).length
    · exact ⟨3,by decide,e⟩
    have seg : 5*Seeds+11≤K := by omega
    have gu := Nat.mul_le_mul_right u seg
    have pos : 0<u := by change 1≤u at hu;omega
    simp only [Nat.add_mul,Nat.mul_assoc] at gu whole
    exact ⟨4,by decide,by omega⟩
  obtain ⟨j,jl,nj⟩:=found
  let sel:=fun b => if h:hit u c k j b=true then (good_pair jl h).choose else (0 : Fin 6)
  have info (b) (hb:b∈hits j) : kind b (sel b)=j ∧ c (vertex u b (lower (sel b)))=k ∧ c (vertex u b (upper (sel b)))=k := by
    have h:hit u c k j b=true:=(List.mem_filter.mp hb).2
    simpa only [sel,dite_eq_left h] using (good_pair jl h).choose_spec
  refine ⟨k,j,sel,hits j,all,jl,List.filter_sublist.nodup List.nodup_range,nj,whole,an,?_,fun b hb=>(info b hb).1,?_⟩
  · intro x hx
    obtain ⟨rawMem,hcol⟩:=List.mem_filter.mp hx
    obtain ⟨b,hb,inside⟩:=List.mem_flatMap.mp rawMem
    obtain ⟨o,low,high,eq⟩:=four_bounds inside
    have limB:b<3*(K*u):=List.mem_range.mp hb
    refine ⟨beq_iff_eq.mp hcol,by simp only [eq,vertex];omega,
      by simp only [eq,vertex,M,V,Nat.add_mul,Nat.mul_assoc] at *;omega,?_⟩
    simp [four] at inside
    rcases inside with e|e|e|e <;> rw [e] <;> dsimp [Allowed,vertex] <;> omega
  · intro x hx
    obtain ⟨b,hb,which⟩:=entry_mem hx
    have inBlock: b∈blocks := (List.mem_filter.mp hb).1
    have actual:=info b hb
    have elig : ∀ s : Fin 6, vertex u b (lower s)∈four u b ∧ vertex u b (upper s)∈four u b := by
      intro s
      have lim:=s.isLt
      have cas:s.val=0∨s.val=1∨s.val=2∨s.val=3∨s.val=4∨s.val=5:=by omega
      rcases cas with h|h|h|h|h|h <;> simp [four,lower,upper,h]
    rcases which with e|e
    · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,inBlock,e ▸ (elig (sel b)).1⟩,by simp [e,actual.2.1]⟩
    · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,inBlock,e ▸ (elig (sel b)).2⟩,by simp [e,actual.2.2]⟩

end TargetSums.Band7021.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace TargetSums.Band7021.PackedPairs
variable [cfg : Setting]

theorem prepare (stockBound : 5*(Seeds+2)<K) {n u : Nat} (hu : U0≤u) (big : M*u<n) (c : Nat→Fin 3) :
    ∃ (k : Fin 3) (d r base : Nat) (reserve pool : List Nat),
      let ok := fun x => 0<x ∧ x<n ∧ c x=k
      let free := fun x => ok x ∧ x∉reserve
      UnitResidue d r ∧ reserve.length=d-1 ∧ reserve.Nodup ∧
      (∀ x∈reserve, ok x ∧ x≤M*u ∧ x%d=r%d) ∧ Frame free u pool ∧
      4*K*u≤pool.length+2*(Seeds*u)+2*(d-1) ∧
      (Seeds*u)*(W*u)≤base ∧ base≤(Seeds*u)*(M*u) ∧ Prog free pool base d (Seeds*u) ∧
      ∃ init : List Nat, init.length=Seeds*u ∧ init.sum=base ∧ (init++pool).Nodup ∧
        ∀ x∈init++pool, W*u≤x ∧ x<M*u ∧ Allowed (W*u) x := by
  classical
  obtain ⟨k,j,sel,group,all,jl,groupND,groupLen,whole,allND,allGood,groupLabel,inside⟩ := abundant stockBound hu c
  let d := gap j
  let r := residue j
  have unit : UnitResidue d r := unit_kind j jl
  have dlim := unit.2.1
  let part := group.take (Seeds*u+(d-1))
  have partLen : part.length=Seeds*u+(d-1) := by
    have h:Seeds*u+(d-1)≤group.length := by omega
    simp [part,List.length_take,Nat.min_eq_left h]
  let reserveIds := part.take (d-1)
  let seedIds := part.drop (d-1)
  have spl : reserveIds++seedIds=part := List.take_append_drop _ _
  have rlen : reserveIds.length=d-1 := by
    have h:d-1≤part.length:=by omega
    simp [reserveIds,List.length_take,Nat.min_eq_left h]
  have slen : seedIds.length=Seeds*u := by simp [seedIds,List.length_drop,partLen]
  let first := entries u sel reserveIds
  have sorted : (first++entries u sel seedIds)=entries u sel part := by rw [←spl];simp [entries,first]
  have nd : (first++entries u sel seedIds).Nodup :=
    sorted.symm ▸ entries_unique ((List.take_sublist _ _).nodup groupND)
  have incl : first++entries u sel seedIds⊆all := by
    rw [sorted]
    intro x hx
    obtain ⟨b,hb,which⟩:=entry_mem hx
    apply inside
    apply List.mem_flatMap.mpr
    refine ⟨b,(List.take_sublist _ _).subset hb,?_⟩
    simpa [List.mem_cons,List.mem_singleton] using which
  obtain ⟨rem,order⟩:=extract nd incl
  let active := entries u sel seedIds++rem
  have remlen:=order.length_eq
  simp only [List.length_append,entries_length,slen] at remlen
  have allOrder : all.Perm (first++active) := by simpa only [active,List.append_assoc] using order
  have uniq : (first++active).Nodup:=allOrder.nodup_iff.mp allND
  let reserve := first.take (d-1)
  have firstLen : first.length=2*(d-1) := by rw [show first=entries u sel reserveIds from rfl,entries_length,rlen]
  have reslen : reserve.length=d-1 := by
    have h:d-1≤first.length:=by omega
    simp [reserve,List.length_take,Nat.min_eq_left h]
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  let free := fun x => ok x ∧ x∉reserve
  have common (x) (mem:x∈first++active) : ok x ∧ W*u≤x ∧ x<M*u := by
    obtain ⟨color,lb,ub,_⟩:=allGood x (allOrder.symm.subset mem)
    refine ⟨⟨?_,by omega,color⟩,lb,ub⟩
    have up:0<u:=Nat.lt_of_lt_of_le (by decide : 0<U0) hu
    have wp : 0<W*u :=Nat.mul_pos (Nat.mul_pos (by decide : 0<12) cfg.wpos : 0<W) up
    omega
  have geom (b) (hb:b∈part) :
      vertex u b (upper (sel b))=vertex u b (lower (sel b))+d ∧
      vertex u b (lower (sel b))%d=r ∧ vertex u b (upper (sel b))%d=r := by
    have eq : kind b (sel b)=j := groupLabel b ((List.take_sublist _ _).subset hb)
    have g := (geometry u b (sel b) (sel b).isLt).2.2.2.2
    simpa only [eq,d,r] using g
  have resOK (x) (hx:x∈reserve) : ok x ∧ x≤M*u ∧ x%d=r%d := by
    have inFirst : x∈first := (List.take_sublist _ _).subset hx
    have h:=common x (List.mem_append_left active inFirst)
    obtain ⟨b,hb,case'⟩:=entry_mem inFirst
    have g:=geom b ((List.take_sublist _ _).subset hb)
    have eq:x%d=r := by rcases case' with l|l <;> simp only [l] <;> first | exact g.2.1 | exact g.2.2
    exact ⟨h.1,by omega,by rw [←eq,Nat.mod_mod]⟩
  have frame : Frame free u active := by
    refine ⟨(List.nodup_append.mp uniq).2.1,?_,?_⟩
    · intro x hx
      refine ⟨(common x (List.mem_append_right _ hx)).1,?_⟩
      intro hr
      exact (List.nodup_append.mp uniq).2.2 x ((List.take_sublist _ _).subset hr) x hx rfl
    · intro x hx
      exact (common x (List.mem_append_right _ hx)).2
  have start : Prog free active 0 d 0 := by
    intro i hi
    have e:i=0:=by omega
    simpa [e] using zeroMade free active
  obtain ⟨base,lo,hi,prog,trace⟩ := seed seedIds rem frame
    (fun b hb=>(geom b ((List.drop_sublist _ _).subset hb)).1) 0 0 start
  have irr := (List.take_sublist (d-1) first).nodup (List.nodup_append.mp uniq).1
  refine ⟨k,d,r,base,reserve,rem,unit,reslen,irr,resOK,
    frame.restrict (fun x hx=> List.mem_append_right _ hx) (List.nodup_append.mp frame.nodup).2.1,?_,?_,?_,?_,?_⟩
  · rw [firstLen] at remlen;omega
  · simpa only [Nat.zero_add,slen] using lo
  · simpa only [Nat.zero_add,slen] using hi
  · simpa only [Nat.zero_add,slen] using prog
  · obtain ⟨zs,len,sum,un,sub⟩:=trace
    refine ⟨zs,len.trans slen,by simpa using sum,un,?_⟩
    intro x hx
    exact (allGood x (allOrder.symm.subset (List.mem_append_right first (sub hx)))).2

end TargetSums.Band7021.PackedPairs
set_option maxRecDepth 15000
namespace TargetSums.Band7021.PackedPairs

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
end TargetSums.Band7021.PackedPairs
set_option maxHeartbeats 2500000
namespace TargetSums.Band7021.PackedPairs

def rank (w x : Nat) :=
  let a:=x-w
  4*(a/6)+(if a%6≤3 then a%6-1 else 3)

private theorem rank_strict {w x y : Nat} (lx:w≤x) (ly:w≤y)
    (ax:Allowed w x) (ay:Allowed w y) (lt:x<y) : rank w x<rank w y := by
  dsimp [rank,Allowed] at *
  split <;> split <;> omega

private theorem indexed_lower {w x : Nat} (lo:w≤x) (ax:Allowed w x) :
    w+1+rank w x+2*((rank w x)/4)+((rank w x)%4)/3≤x := by
  dsimp [rank,Allowed] at *
  split <;> omega

def packed (w start : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => w+1+start+2*(start/4)+(start%4)/3+packed w (start+1) n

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
    (good:∀x∈xs,w≤x ∧ Allowed w x ∧ i≤rank w x) :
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
    (allowed:∀x∈xs,w≤x ∧ Allowed w x) : packed w 0 xs.length≤xs.sum := by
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
end TargetSums.Band7021.PackedPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.Band7021.PackedPairs

def remaining [Setting] (d t : Nat) := 4*K-2*Seeds-2*(d-1)-2*t

theorem fixed_band [cfg:Setting] (stockBound : 5*(Seeds+2)<K) (lo hi : Nat) (fuel : Nat→Nat) (room:M<lo)
    (checked: ∀ i : Fin 5, 0<i.val →
      let d:=i.val
      let t:=fuel d
      let l:=remaining d t
      plan d t Seeds (2*(d-1))=true ∧ (Seeds+t+(d-1))*M≤lo+(Seeds+t)+triangle (Seeds+t) ∧
        hi≤packed W 0 (Seeds+t+l)+d*M)
    {n : Nat} (lower:lo≤n) (upper:n≤hi) : ¬ Avoidable n 3 := by
  rintro ⟨c,no⟩
  have big:M*1<n:=by omega
  obtain ⟨k,d,r,base,res,pool,unit,nres,nd,resgood,frame,psize,baseLo,baseHi,pg,init,ilen,isum,idup,ibounds⟩:=
    prepare (u:=1) stockBound (by decide) big c
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  have dpos:=unit.1
  have dmax:=unit.2.1
  obtain ⟨valid,low,high⟩:=checked ⟨d,by omega⟩ dpos
  have slots : (4*K-2*Seeds)*1≤pool.length+2*(d-1) := by
    simp only [Nat.mul_one] at psize ⊢;omega
  obtain ⟨ys,top,fy,sz,minB,money,progress,saved,slen,ssum,sdup,sub⟩:=
    grow (u:=1) (by decide) dpos (fuel d) Seeds (2*(d-1)) valid frame slots pg
  simp only [Nat.mul_one] at baseLo baseHi minB money progress resgood psize
  have clean : (res++ys).Nodup := List.nodup_append.mpr ⟨nd,fy.nodup,by
    intro x hx y hy eq
    subst y
    exact (fy.good x hy).2 hx⟩
  have actual : Prog ok (res++ys) top d M := by
    intro i ix
    obtain ⟨l,un,all,total⟩:=progress i ix
    refine ⟨l,un,?_,total⟩
    intro x hx
    obtain ⟨⟨ox,rx⟩,yx⟩:=all x hx
    exact ⟨ox,fun h=>(List.mem_append.mp h).elim rx yx⟩
  have inter:=continuous unit clean nres (fun x hx=>(resgood x hx).2.2)
    (fun x hx=>(resgood x hx).2.1) (fun x hx=>(resgood x hx).1) actual
  have wid:(top+(d-1)*M)+M≤top+d*M:=by
    have e:(d-1)*M+M=d*M:=by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
    omega
  have entire:=absorb wid fy.nodup (fun x hx=>And.intro (fy.good x hx).1
    (show x≤M by have v:=(fy.bound x hx).2;simp only [Nat.mul_one] at v;omega)) inter
  let t:=fuel d
  let l:=remaining d t
  change (Seeds+t+(d-1))*M≤lo+(Seeds+t)+triangle (Seeds+t) at low
  change hi≤packed W 0 (Seeds+t+l)+d*M at high
  have count:l≤ys.length:=by dsimp [l,remaining,t];omega
  simp only [Nat.mul_one] at ilen ibounds
  let pick:=init++saved
  have size:pick.length=Seeds+t:=by simp [pick,ilen,slen,t]
  have weights:pick.sum=top:=by simp [pick,isum];omega
  have joint:(pick++ys).Nodup:=by
    change ((init++saved)++ys).Nodup
    rw [List.append_assoc]
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp idup).1,sdup,
      fun x hx y hy=> (List.nodup_append.mp idup).2.2 x hx y (sub hy)⟩
  have bounds (x:Nat) (hx:x∈pick++ys): W≤x ∧ x<M ∧ Allowed W x := by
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
  have upperSum:=allowed_mass joint (fun x hx=>⟨(bounds x hx).1,(bounds x hx).2.2⟩)
  have len:Seeds+t+l≤(pick++ys).length:=by rw [List.length_append,size];omega
  have capped:=Nat.le_trans (packed_mono len) upperSum
  rw [List.sum_append,weights] at capped
  rw [Nat.add_mul] at low
  apply no
  apply made_represents
  exact entire n (by omega) (by omega)


theorem band_95279 (n : Nat) (a:95279≤n) (b:n≤96261) : ¬Avoidable n 3 := by
  letI : Setting := ⟨79,8,14,50,by decide,by decide⟩
  let fuel : Nat→Nat := fun d=>match d with
    | 1 => 37
    | 2 => 40
    | 3 => 44
    | _ => 50
  exact fixed_band (by decide) 95279 96261 fuel (by decide) (by decide +kernel) a b

theorem band_96011 (n : Nat) (a:96011≤n) (b:n≤99333) : ¬Avoidable n 3 := by
  letI : Setting := ⟨79,10,15,48,by decide,by decide⟩
  let fuel : Nat→Nat := fun d=>match d with
    | 1 => 35
    | 2 => 38
    | 3 => 43
    | _ => 48
  exact fixed_band (by decide) 96011 99333 fuel (by decide) (by decide +kernel) a b

theorem band_97109 (n : Nat) (a:97109≤n) (b:n≤101648) : ¬Avoidable n 3 := by
  letI : Setting := ⟨80,7,15,51,by decide,by decide⟩
  let fuel : Nat→Nat := fun d=>match d with
    | 1 => 38
    | 2 => 40
    | 3 => 45
    | _ => 51
  exact fixed_band (by decide) 97109 101648 fuel (by decide) (by decide +kernel) a b

theorem band_99786 (n : Nat) (a:99786≤n) (b:n≤107956) : ¬Avoidable n 3 := by
  letI : Setting := ⟨79,10,18,49,by decide,by decide⟩
  let fuel : Nat→Nat := fun d=>match d with
    | 1 => 35
    | 2 => 38
    | 3 => 43
    | _ => 49
  exact fixed_band (by decide) 99786 107956 fuel (by decide) (by decide +kernel) a b

theorem band_107226 (n : Nat) (a:107226≤n) (b:n≤126382) : ¬Avoidable n 3 := by
  letI : Setting := ⟨85,10,19,49,by decide,by decide⟩
  let fuel : Nat→Nat := fun d=>match d with
    | 1 => 35
    | 2 => 38
    | 3 => 43
    | _ => 49
  exact fixed_band (by decide) 107226 126382 fuel (by decide) (by decide +kernel) a b

theorem band_126147 (n : Nat) (a:126147≤n) (b:n≤196108) : ¬Avoidable n 3 := by
  letI : Setting := ⟨103,9,23,48,by decide,by decide⟩
  let fuel : Nat→Nat := fun d=>match d with
    | 1 => 36
    | 2 => 39
    | 3 => 43
    | _ => 48
  exact fixed_band (by decide) 126147 196108 fuel (by decide) (by decide +kernel) a b

theorem lower_bands (n : Nat) (a:95279≤n) (b:n≤195024) : ¬ Avoidable n 3 := by
  by_cases first:n≤96261
  · exact band_95279 n a first
  by_cases h:n≤99333
  · exact band_96011 n (by omega) h
  by_cases j:n≤101648
  · exact band_97109 n (by omega) j
  by_cases k:n≤107956
  · exact band_99786 n (by omega) k
  by_cases l:n≤126382
  · exact band_107226 n (by omega) l
  exact band_126147 n (by omega) (by omega)
end TargetSums.Band7021.PackedPairs

theorem TargetSums.Band7021.packed_window (n : Nat) (large : 95279 ≤ n) : ¬ TargetSums.Avoidable n 3 := by
  by_cases h : 195024≤n
  · exact TargetSums.Band7021.DensePairs.all_large n h
  · exact TargetSums.Band7021.PackedPairs.lower_bands n large (by omega)
set_option maxRecDepth 12000
namespace TargetSums.Band7021.LocalOdds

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

end TargetSums.Band7021.LocalOdds
namespace TargetSums.Band7021.LocalOdds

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

end TargetSums.Band7021.LocalOdds
theorem TargetSums.Band7021.localized_odd_sums :
  (∀ p : Nat, 365≤p → p%2=1 → ∀ f : Nat→Bool, ∃ (k:Bool) (xs:List Nat),
    xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
    (∀ i∈xs, p≤5*(2*i+1)+28 ∧ 2*(2*i+1)<p ∧ f i=k) ∧
    (xs.map (fun i=>2*i+1)).sum=p) ∧
  (∀ p : Nat, 365≤p → p%2=1 → ∀ c : Nat→Fin 3, ¬TargetSums.Represented p c →
    ∀ k:Fin 3, ∃ xs : List Nat, xs.Pairwise (·<·) ∧ (xs.length=3 ∨ xs.length=5) ∧
    (∀ x∈xs, x%2=1 ∧ p≤5*x+28 ∧ 2*x<p ∧ c x≠k) ∧ xs.sum=p ∧
    (∀ j:Fin 3, j≠k → ∃ x∈xs, c x=j)) := by
  refine ⟨?_,TargetSums.Band7021.LocalOdds.mixed⟩
  intro p lo odd f
  have eq:2*(p/2)+1=p:=by omega
  exact eq ▸ TargetSums.Band7021.LocalOdds.large_odd (p/2) (by omega) f
set_option maxHeartbeats 3500000
namespace TargetSums.Band7021.CyclicCapacity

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
end TargetSums.Band7021.CyclicCapacity

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace TargetSums.Band7021.Harvest
open TargetSums.Band7021.PackedPairs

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

end TargetSums.Band7021.Harvest

namespace TargetSums.Band7021.Harvest
open TargetSums.Band7021.PackedPairs
theorem continuous_to {ok : Nat → Prop} {chosen rest : List Nat} {base d r cap len : Nat}
    (unit : UnitResidue d r) (nd : (chosen++rest).Nodup)
    (nchosen : chosen.length=d-1) (same : ∀ x∈chosen,x%d=r%d)
    (small : ∀ x∈chosen,x≤cap) (good : ∀ x∈chosen,ok x)
    (prog : Prog ok (chosen++rest) base d len) :
    ∀ n, base+(d-1)*cap≤n → n≤base+d*len → Made ok rest n := by
  intro n lo hi
  have dp : 0<d := unit.1
  obtain ⟨j,jd,res⟩:=choose_residue unit (n-base)
  have sub:=List.take_sublist j chosen
  have size : (chosen.take j).length=j := by simp [List.length_take,nchosen];omega
  have bound := sum_le (xs:=chosen.take j) (fun x hx=>small x (sub.subset hx))
  rw [size] at bound
  have mul:=Nat.mul_le_mul_right cap (show j≤d-1 by omega)
  let s:=(chosen.take j).sum
  have rmod : s%d=(n-base)%d := by
    rw [show s=(chosen.take j).sum from rfl,sum_congr_residue (r:=r) (fun x hx=>same x (sub.subset hx)),size,res]
  have sn : s≤n-base := by dsimp [s];omega
  have dz : (n-base-s)%d=0 := Nat.sub_mod_eq_zero_of_mod_eq rmod.symm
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

end TargetSums.Band7021.Harvest

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option maxRecDepth 15000
namespace TargetSums.Band7021.Nine
open TargetSums.Band7021.PackedPairs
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

theorem seed {ok : Nat → Prop} {u d : Nat} {sel : Nat→Fin 6} (bs tail : List Nat)
    (frame : Frame ok u (entries u sel bs++tail))
    (equal : ∀ b∈bs, site u b (upper (sel b))=site u b (lower (sel b))+d) :
    ∀ base len : Nat, Prog ok (entries u sel bs++tail) base d len →
      ∃ top, base+bs.length*(W*u)≤top ∧ top≤base+bs.length*(M*u) ∧
        Prog ok tail top d (len+bs.length) ∧ Trace (entries u sel bs++tail) tail bs.length base top := by
  induction bs with
  | nil => intro base len prog; exact ⟨base,by simp,by simp,by simpa [entries] using prog,by simpa [entries] using trace_start frame.nodup base⟩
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
    obtain ⟨top,lo,hi,done,track⟩:=ih smaller (fun b hb=>equal b (by simp [hb])) (base+x) (len+1) pp
    have bounds:=frame.bound x hx
    refine ⟨top,?_,?_,?_,trace_step (List.Perm.refl _) frame.nodup track⟩
    · change base+(bs.length+1)*(W*u)≤top
      rw [Nat.add_mul,Nat.one_mul];omega
    · change top≤base+(bs.length+1)*(M*u)
      rw [Nat.add_mul,Nat.one_mul];omega
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done

end TargetSums.Band7021.Nine

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option maxRecDepth 15000
namespace TargetSums.Band7021.Nine
open TargetSums.Band7021.PackedPairs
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

private theorem five_count (u : Nat) (ids : List Nat) : (ids.flatMap (five u)).length=4*ids.length := by
  induction ids with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons,five,ih];omega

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
end TargetSums.Band7021.Nine

set_option maxHeartbeats 2500000
namespace TargetSums.Band7021.Nine
open TargetSums.Band7021.PackedPairs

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

end TargetSums.Band7021.Nine

set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.Band7021.Grid
open TargetSums.Band7021.PackedPairs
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

private theorem three_counts (xs:List Nat) (c:Nat→Fin 3):
    (xs.filter (fun x=>c x==0)).length+(xs.filter (fun x=>c x==1)).length+
      (xs.filter (fun x=>c x==2)).length=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have exhaustive:∀ k:Fin 3,k=0∨k=1∨k=2:=by decide
    rcases exhaustive (c x) with e|e|e <;> simp [List.filter,e] <;> omega

private theorem five_len (bs:List Nat) : (bs.flatMap (Nine.five 1)).length=4*bs.length := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [Nine.five,List.flatMap_cons,ih];omega

private theorem small_counts (c:Nat→Fin 3):
    (smallStock c 0).length+(smallStock c 1).length+(smallStock c 2).length=16*K:=by
  have n:=three_counts (blocks.flatMap (Nine.five 1)) c
  have f:=five_len (cfg:=cfg) blocks
  simp only [blocks,List.length_range] at f
  dsimp only [smallStock,Nine.stock]
  rw [n];dsimp only [blocks];rw [f];omega

private theorem big_counts (c:Nat→Fin 3):
    (bigStock c 0).length+(bigStock c 1).length+(bigStock c 2).length=18*K:=by
  have n:=three_counts interval c
  dsimp only [bigStock]
  rw [n];simp [interval,V]

theorem selection {g:Nat} (ge:threshold≤g) (fit:2*(g-1)+(threshold-1)<16*K)
    (c:Nat→Fin 3) :
    (∃k,g≤(smallStock c k).length ∧ threshold≤(smallStock c k).length) ∨
    (∃k,6*K≤(bigStock c k).length ∧ threshold≤(smallStock c k).length) := by
  classical
  by_cases h:∃k,g≤(smallStock c k).length
  · obtain ⟨k,m⟩:=h;exact Or.inl ⟨k,m,Nat.le_trans ge m⟩
  · right
    have small (k:Fin 3):(smallStock c k).length<g:=
      Nat.lt_of_not_ge (fun more=>h ⟨k,more⟩)
    have count:=small_counts c
    have s0:=small 0
    have s1:=small 1
    have s2:=small 2
    have all (k:Fin 3):threshold≤(smallStock c k).length:=by
      have opts:∀j:Fin 3,j=0∨j=1∨j=2:=by decide
      rcases opts k with rfl|rfl|rfl <;> omega
    have b:=big_counts c
    by_cases z:6*K≤(bigStock c 0).length
    · exact ⟨0,z,all 0⟩
    by_cases y:6*K≤(bigStock c 1).length
    · exact ⟨1,y,all 1⟩
    exact ⟨2,by omega,all 2⟩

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
end TargetSums.Band7021.Grid

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
namespace TargetSums.Band7021.Grid
open TargetSums.Band7021.PackedPairs Nine
variable [cfg:Setting]

def reserveBlocks (j:Nat) := if j=4 then 0 else Nine.gap j/2

theorem seed_groups (c:Nat→Fin 3) (k:Fin 3) (need:threshold≤(smallStock c k).length) :
    ∃ (j:Nat) (sel:Nat→Fin 6) (ids:List Nat),j<5 ∧ ids.Nodup ∧ Seeds+reserveBlocks j≤ids.length ∧
      (∀b∈ids,Nine.kind b (sel b)=j) ∧ Nine.entries 1 sel ids⊆smallStock c k := by
  classical
  let hits:=fun j=>blocks.filter (Nine.hit 1 c k j)
  have many:=Nine.stock_count 1 c k blocks
  have bl:blocks.length=4*K:=by simp [blocks]
  change (smallStock c k).length≤blocks.length+(hits 0).length+(hits 1).length+(hits 2).length+(hits 3).length+(hits 4).length at many
  have found : ∃ j, j<5 ∧ Seeds+reserveBlocks j≤(hits j).length := by
    by_cases h0:Seeds+0≤(hits 0).length
    · exact ⟨0,by decide,h0⟩
    by_cases h1:Seeds+1≤(hits 1).length
    · exact ⟨1,by decide,h1⟩
    by_cases h2:Seeds+1≤(hits 2).length
    · exact ⟨2,by decide,h2⟩
    by_cases h3:Seeds+1≤(hits 3).length
    · exact ⟨3,by decide,h3⟩
    dsimp [threshold] at need
    refine ⟨4,by decide,?_⟩
    change Seeds+0≤(hits 4).length
    omega
  obtain ⟨j,jl,nj⟩:=found
  let sel:=fun b => if h:Nine.hit 1 c k j b=true then (Nine.good_pair jl h).choose else (0 : Fin 6)
  have info (b) (hb:b∈hits j) : Nine.kind b (sel b)=j ∧ c (Nine.site 1 b (Nine.lower (sel b)))=k ∧ c (Nine.site 1 b (Nine.upper (sel b)))=k := by
    have h:Nine.hit 1 c k j b=true:=(List.mem_filter.mp hb).2
    simpa only [sel,dite_eq_left h] using (Nine.good_pair jl h).choose_spec
  refine ⟨j,sel,hits j,jl,List.filter_sublist.nodup List.nodup_range,nj,fun b hb=>(info b hb).1,?_⟩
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

theorem seed_ready {n d r:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (rmod:∀x∈res,x%d=r%d) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d) :
    Ready n c := by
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
  obtain ⟨base,_,_,p,init,len,sum,un,sub⟩:=Nine.seed bs tail fr geometry 0 0 start
  have alen:=total.length_eq
  simp only [sites,List.length_append,Nine.entries_length,count,rlen] at alen
  have countAll:=stock.1
  refine ⟨k,d,r,base,res,tail,unit,smallD,rlen,(List.nodup_append.mp nd).1,?_,
    fr.restrict (fun x hx=>List.mem_append_right _ hx) (List.nodup_append.mp fr.nodup).2.1,
    by omega,by simpa [count] using p,init,len.trans count,by simpa using sum,un,?_⟩
  · intro x hx
    have z:=members x (List.mem_append_left _ hx)
    exact ⟨z.1,by omega,rmod x hx⟩
  · intro x hx
    exact (members x (List.mem_append_right res (sub hx))).2

theorem choose_stock {n:Nat} (big:M<n) (c:Nat→Fin 3) (k:Fin 3) (all:List Nat)
    (need:threshold≤(smallStock c k).length) (whole:H≤all.length) (allnd:all.Nodup)
    (within:smallStock c k⊆all)
    (allgood:∀x∈all, c x=k ∧ W≤x ∧ x<M ∧ permitted W x) :
    Ready n c ∨ ∃ k all,Stocked n c k all ∧ ∀x∈all,x%2=0 := by
  classical
  obtain ⟨j,sel,group,jl,gnd,glen,label,sub⟩:=seed_groups c k need
  have inside:Nine.entries 1 sel group⊆all:=fun x hx=>within (sub hx)
  have wp:0<W:=Nat.mul_pos (by decide :0<12) cfg.wpos
  have stock:Stocked n c k all:=⟨whole,allnd,by
    intro x hx;have e:=allgood x hx;exact ⟨⟨by omega,by omega,e.1⟩,e.2⟩⟩
  let d:=Nine.gap j
  let r:=Nine.residue j
  have geom (b) (inG:b∈group) :
    Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d ∧
    Nine.site 1 b (Nine.lower (sel b))%d=r ∧ Nine.site 1 b (Nine.upper (sel b))%d=r:=by
    have t:=(Nine.geometry 1 b (sel b) (sel b).isLt).2.2.2.2
    simpa only [label b inG,d,r] using t
  by_cases usual:j<4
  · left
    have unit:=Nine.unit_kind j usual
    have lim:d≤4:=unit.2.1
    have usable:reserveBlocks j=d/2:=by simp only [reserveBlocks,ite_eq_right (show j≠4 by omega),d]
    let part:=group.take (Seeds+d/2)
    have plen:part.length=Seeds+d/2:=by
      have gl:Seeds+d/2≤group.length:=by simpa only [usable] using glen
      simp [part,List.length_take,Nat.min_eq_left gl]
    let front:=part.take (d/2)
    let bs:=part.drop (d/2)
    have fl:front.length=d/2:=by simp [front,List.length_take,plen]
    have len:bs.length=Seeds:=by simp [bs,List.length_drop,plen]
    let raw:=Nine.entries 1 sel front
    let res:=raw.take (d-1)
    have rl:res.length=d-1:=by simp [res,raw,Nine.entries_length,fl];omega
    have ab:raw++Nine.entries 1 sel bs=Nine.entries 1 sel part:=by
      calc
        _ = Nine.entries 1 sel (front++bs) := by simp [raw,Nine.entries]
        _ = _ := congrArg (Nine.entries 1 sel) (List.take_append_drop _ _)
    have full:(raw++Nine.entries 1 sel bs).Nodup:=ab ▸ Nine.entries_unique ((List.take_sublist _ _).nodup gnd)
    have short: (res++Nine.entries 1 sel bs).Sublist (raw++Nine.entries 1 sel bs) :=
      (List.take_sublist (d-1) raw).append (List.Sublist.refl _)
    have emb:Nine.entries 1 sel part⊆Nine.entries 1 sel group:=by
      intro x hx
      obtain ⟨b,hb,mem⟩:=List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨b,(List.take_sublist _ _).subset hb,mem⟩
    apply seed_ready stock unit (Nine.small_gap j) rl _ len
      (fun x hx=>inside (emb (ab ▸ short.subset hx))) (short.nodup full)
      (fun b hb=>(geom b ((List.take_sublist _ _).subset ((List.drop_sublist _ _).subset hb))).1)
    intro x hx
    obtain ⟨b,hb,eq⟩:=Nine.entry_mem ((List.take_sublist (d-1) raw).subset hx)
    have g:=geom b ((List.take_sublist _ _).subset ((List.take_sublist _ _).subset hb))
    have rv:x%d=r:=by rcases eq with eq|eq <;> rw [eq] <;> first | exact g.2.1 | exact g.2.2
    change x%d=r%d
    rw [←rv,Nat.mod_mod]
  · have je:j=4:=by omega
    have de:d=2:=by simp [d,je,Nine.gap]
    have re:r=0:=by simp [r,je,Nine.residue]
    by_cases odd:∃ o∈all,o%2=1
    · left
      obtain ⟨o,om,par⟩:=odd
      let bs:=group.take Seeds
      have len:bs.length=Seeds:=by
        have en:Seeds≤group.length:=by omega
        simp [bs,List.length_take,Nat.min_eq_left en]
      have sub:Nine.entries 1 sel bs⊆Nine.entries 1 sel group:=by
        intro x hx
        obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨b,(List.take_sublist _ _).subset hb,h⟩
      have unique:(Nine.entries 1 sel bs).Nodup:=Nine.entries_unique ((List.take_sublist _ _).nodup gnd)
      have safe:o∉Nine.entries 1 sel bs:=by
        intro h
        obtain ⟨b,hb,e⟩:=Nine.entry_mem h
        have g:=geom b ((List.take_sublist _ _).subset hb)
        rw [de,re] at g
        rcases e with e|e <;> rw [e] at par <;> omega
      have good:UnitResidue 2 1:=Nine.unit_kind 1 (by decide)
      have oddres:∀z∈[o],z%2=1%2:=by
        intro z hz
        have eq:z=o:=by simpa using hz
        simpa only [eq] using par
      refine seed_ready (res:=[o]) (bs:=bs) (sel:=sel) stock good (by decide) rfl oddres len ?_ ?_ ?_
      · intro x hx
        simp only [List.singleton_append,List.mem_cons] at hx
        rcases hx with e|h
        · simpa [e] using om
        · exact inside (sub h)
      · simpa using List.nodup_cons.mpr ⟨safe,unique⟩
      · intro b hb
        simpa only [de] using (geom b ((List.take_sublist _ _).subset hb)).1
    · exact Or.inr ⟨k,all,stock,by
        intro x hx;by_cases z:x%2=1
        · exact (odd ⟨x,hx,z⟩).elim
        · omega⟩
end TargetSums.Band7021.Grid

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace TargetSums.Band7021.ModTerminal
open TargetSums.Band7021.PackedPairs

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
end TargetSums.Band7021.ModTerminal

set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.Band7021.Grid
open TargetSums.Band7021.PackedPairs Grid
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

theorem run_cut {ok:Nat→Prop} {d:Nat} (hd:0<d) (schedule:List (Nat×Nat))
    (a spent:Nat) {base:Nat} {xs:List Nat} (checked:cutTrip d schedule a spent=true)
    (frame:Frame ok 1 xs) (eligible:∀ x∈xs,permitted W x)
    (room:H-2*Seeds≤xs.length+spent) (p:Prog ok xs base d a) :
    ∃ ys top, Frame ok 1 ys ∧ ys.length+2*schedule.length=xs.length ∧
      base+schedule.length*W≤top ∧ top≤base+tripCost d schedule ∧
      Prog ok ys top d (endWidth schedule a) ∧ ModTerminal.ready M d (endWidth schedule a) ys.length ∧ Trace xs ys schedule.length base top := by
  induction schedule generalizing a base xs spent with
  | nil =>
    have h:ModTerminal.ready M d a (H-2*Seeds-spent):=of_decide_eq_true checked
    exact ⟨xs,base,frame,by simp,by simp,by simp [tripCost],p,(ModTerminal.more (show H-2*Seeds-spent≤xs.length by omega) h),trace_start frame.nodup base⟩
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
    obtain ⟨ys,top,ff,len,lo,hi,prog,finished,trace⟩:=ih (a+b) (spent+2) more fr
      (fun z hz=>eligible z (sub hz)) (by omega) (base:=base+x) (fun i h=>pr i (by omega))
    have bound:=frame.bound x sx
    simp only [Nat.mul_one] at bound
    simp only [List.length_cons,tripCost]
    refine ⟨ys,top,ff,by omega,?_,?_,prog,finished,trace_step pm frame.nodup trace⟩
    · rw [Nat.succ_mul];omega
    · omega
end TargetSums.Band7021.Grid

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace TargetSums.Band7021.Grid
open TargetSums.Band7021.PackedPairs

def guaranteed [Setting] [Policy] (l:Nat) := if broad then l*W+triangle l else Nine.packed W 0 l

def fiveRemaining [Setting] [Policy] (d t : Nat) := H-2*Seeds-(d-1)-2*t

theorem ready_band [cfg:Setting] [pol:Policy] (lo hi : Nat) (route : Nat→List (Nat×Nat)) (room:M<lo) (origin:9≤W)
    (checked: ∀ i : Fin 4, 0<i.val →
      let d:=i.val
      let t:=(route d).length
      let l:=fiveRemaining d t
      cutTrip d (route d) Seeds ((d-1))=true ∧ ((Seeds+t+(d-1))*M≤lo+(Seeds+t)+triangle (Seeds+t) ∨ Seeds*M+tripCost d (route d)+(d-1)*M≤lo+Seeds+triangle Seeds) ∧
        hi≤guaranteed (Seeds+t+l)+d*(endWidth (route d) Seeds))
    {n : Nat} (lower:lo≤n) (upper:n≤hi) {c:Nat→Fin 3} (ready:Ready n c) : Represented n c := by
  obtain ⟨k,d,r,base,res,pool,unit,smallD,nres,nd,resgood,frame,psize,pg,init,ilen,isum,idup,ibounds⟩:=ready
  let ok := fun x => 0<x ∧ x<n ∧ c x=k
  have dpos:=unit.1
  have dmax:=unit.2.1
  obtain ⟨routeOK,low,high⟩:=checked ⟨d,by omega⟩ dpos
  have slots : (H-2*Seeds)*1≤pool.length+(d-1) := by
    simp only [Nat.mul_one] at psize ⊢;omega
  have ePool (x:Nat) (hx:x∈pool) : permitted W x:=(ibounds x (List.mem_append_right init hx)).2.2
  simp only [Nat.mul_one] at slots
  obtain ⟨ys,top,fy,sz,minB,money,progress,ended,saved,slen,ssum,sdup,sub⟩:=
    run_cut dpos (route d) Seeds ((d-1)) routeOK frame ePool slots pg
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
  have inter:=Harvest.continuous_to unit clean nres (fun x hx=>(resgood x hx).2.2)
    (fun x hx=>(resgood x hx).2.1) (fun x hx=>(resgood x hx).1) actual
  have wid:(top+(d-1)*M)+M≤top+d*z:=by
    have e:(d-1)*M+M=d*M:=by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
    have h:=Nat.mul_le_mul_left d reach
    omega
  have entire:=absorb wid rnd (fun x hx=>And.intro (fy.good x (rsub hx)).1
    (show x≤M by have v:=(fy.bound x (rsub hx)).2;simp only [Nat.mul_one] at v;omega)) inter
  let t:=(route d).length
  let l:=fiveRemaining d t
  change ((Seeds+t+(d-1))*M≤lo+(Seeds+t)+triangle (Seeds+t) ∨ Seeds*M+tripCost d (route d)+(d-1)*M≤lo+Seeds+triangle Seeds) at low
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
  have suff:top+(d-1)*M≤lo:=by
    rcases low with low|low
    · rw [Nat.add_mul] at low;omega
    · omega
  apply made_represents
  exact entire n (by omega) (by omega)




end TargetSums.Band7021.Grid

set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace TargetSums.Band7021.GridEven
open TargetSums.Band7021.PackedPairs Grid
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
end TargetSums.Band7021.GridEven

set_option maxHeartbeats 4000000
namespace TargetSums.Band7021.GridEven
open TargetSums.Band7021.PackedPairs Grid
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
end TargetSums.Band7021.GridEven

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace TargetSums.Band7021.Grid
open TargetSums.Band7021.PackedPairs

private theorem otherColor : ∀ k:Fin 3, ∃ m:Fin 3, m≠k := by decide

theorem combine_band [cfg:Setting] [pol:Policy] {lo hi n:Nat} (base:365≤lo) (room:M<lo) (origin:9≤W)
    (route:Nat→List (Nat×Nat)) (er:List (Nat×Nat))
    (regular: ∀ i:Fin 4, 0<i.val →
      let d:=i.val
      let t:=(route d).length
      let l:=fiveRemaining d t
      cutTrip d (route d) Seeds ((d-1))=true ∧
      ((Seeds+t+(d-1))*M≤lo+(Seeds+t)+triangle (Seeds+t) ∨
      Seeds*M+tripCost d (route d)+(d-1)*M≤lo+Seeds+triangle Seeds) ∧
      hi≤guaranteed (Seeds+t+l)+d*(endWidth (route d) Seeds))
    (norm:GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
      hi≤2*((H-er.length)*GridEven.EW+triangle (H-er.length)+GridEven.EM))
    (a:lo≤n) (b:n≤hi) (c:Nat→Fin 3) (no:¬Represented n c) (which:Fin 3) (pool:List Nat)
    (need:threshold≤(smallStock c which).length) (total:H≤pool.length) (nd:pool.Nodup)
    (inc:smallStock c which⊆pool) (good:∀x∈pool,c x=which ∧ W≤x ∧ x<M ∧ permitted W x) : False := by
  rcases choose_stock (by omega:M<n) c which pool need total nd inc good with ready|⟨k,all,stock,even⟩
  · exact no (ready_band lo hi route room origin regular a b ready)
  · by_cases parity:n%2=0
    · exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even (o:=0) (Or.inl ⟨rfl,parity⟩))
    · have odd:n%2=1:=by omega
      obtain ⟨m,ne⟩:=otherColor k
      obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.Band7021.localized_odd_sums.2 n (by omega) odd c no m
      obtain ⟨y,hy,col⟩:=both k ne.symm
      have site:=loc y hy
      exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even
        (Or.inr ⟨odd,site.1,site.2.2.1,col⟩))



theorem whole_7542 (n:Nat) (a:7542≤n) (b:n≤8025):¬Avoidable n 3:=by
  letI : Setting := ⟨22,2,1,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  rcases selection (g:=127) (by decide) (by decide) c with ⟨k,heavy,seed⟩|⟨k,heavy,seed⟩
  · letI : Policy := ⟨127,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 360), (1, 338), (2, 390), (2, 356), (3, 376), (4, 378), (6, 394), (7, 377), (9, 376), (13, 396), (17, 396), (20, 396), (27, 394), (36, 396), (36, 372), (45, 383), (45, 385), (45, 387)]
      | 2=>[(1, 364), (1, 339), (2, 391), (2, 357), (3, 377), (4, 380), (6, 395), (7, 386), (9, 380), (12, 389), (16, 391), (18, 393), (27, 395), (23, 393), (23, 395), (45, 395), (45, 386)]
      | _=>[(1, 366), (1, 341), (2, 394), (2, 363), (3, 360), (4, 381), (6, 396), (7, 395), (9, 387), (12, 390), (16, 392), (18, 394), (18, 396), (33, 390), (33, 392), (33, 394)]
    let er:List (Nat×Nat):=[(1, 130), (2, 135), (4, 142), (7, 134), (12, 133), (27, 149), (54, 178), (108, 180)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (smallStock c k) seed heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI : Policy := ⟨132,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 359), (1, 339), (2, 383), (3, 395), (4, 389), (5, 379), (7, 386), (10, 393), (13, 389), (18, 395), (21, 394), (26, 395), (34, 395), (50, 395), (49, 395), (48, 395), (47, 395)]
      | 2=>[(1, 360), (1, 340), (2, 386), (3, 396), (4, 390), (5, 380), (7, 394), (9, 392), (11, 396), (13, 392), (17, 392), (26, 396), (25, 394), (25, 396), (49, 396), (48, 396)]
      | _=>[(1, 364), (1, 342), (2, 389), (2, 361), (3, 378), (4, 377), (6, 391), (7, 390), (9, 395), (11, 388), (17, 393), (17, 395), (16, 391), (33, 396), (32, 395), (31, 394)]
    let er:List (Nat×Nat):=[(1, 134), (2, 139), (4, 143), (7, 143), (11, 130), (26, 155), (51, 181), (103, 184)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (bigStock c k) seed heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩

theorem whole_8017 (n:Nat) (a:8017≤n) (b:n≤9343):¬Avoidable n 3:=by
  letI : Setting := ⟨22,2,2,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  rcases selection (g:=127) (by decide) (by decide) c with ⟨k,heavy,seed⟩|⟨k,heavy,seed⟩
  · letI : Policy := ⟨127,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 360), (1, 340), (2, 392), (2, 356), (3, 376), (4, 380), (6, 396), (7, 388), (10, 392), (13, 396), (17, 396), (20, 396), (27, 396), (36, 396), (47, 396), (46, 396), (45, 388), (45, 388)]
      | 2=>[(1, 364), (1, 340), (2, 392), (2, 360), (3, 380), (4, 380), (6, 396), (7, 388), (9, 380), (12, 392), (16, 392), (18, 396), (27, 396), (23, 396), (23, 396), (45, 396), (45, 388), (45, 392)]
      | _=>[(1, 368), (1, 344), (2, 396), (2, 364), (3, 360), (4, 384), (6, 396), (7, 396), (9, 388), (12, 392), (16, 392), (18, 396), (18, 396), (33, 392), (33, 392), (33, 396)]
    let er:List (Nat×Nat):=[(1, 130), (2, 138), (4, 142), (8, 154), (16, 158), (32, 178), (63, 198), (112, 198)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (smallStock c k) seed heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI : Policy := ⟨132,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 360), (1, 340), (2, 384), (3, 396), (4, 392), (5, 380), (7, 388), (10, 396), (13, 392), (18, 396), (21, 396), (26, 396), (34, 396), (50, 396), (49, 396), (48, 396), (47, 396)]
      | 2=>[(1, 360), (1, 340), (2, 388), (3, 396), (4, 392), (5, 380), (7, 396), (9, 392), (11, 396), (13, 392), (17, 392), (26, 396), (25, 396), (25, 396), (49, 396), (48, 396)]
      | _=>[(1, 364), (1, 344), (2, 392), (2, 364), (3, 380), (4, 380), (6, 392), (7, 392), (9, 396), (11, 388), (17, 396), (17, 396), (16, 392), (33, 396), (32, 396), (31, 396)]
    let er:List (Nat×Nat):=[(1, 134), (2, 142), (4, 146), (8, 154), (16, 158), (32, 174), (59, 198), (117, 198)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (bigStock c k) seed heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩

theorem whole_8684 (n:Nat) (a:8684≤n) (b:n≤11829):¬Avoidable n 3:=by
  letI : Setting := ⟨22,2,4,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  rcases selection (g:=127) (by decide) (by decide) c with ⟨k,heavy,seed⟩|⟨k,heavy,seed⟩
  · letI : Policy := ⟨127,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 360), (1, 340), (2, 392), (2, 356), (3, 376), (4, 380), (6, 396), (7, 388), (10, 392), (13, 396), (17, 396), (20, 396), (27, 396), (36, 396), (47, 396), (46, 396), (45, 388), (45, 388), (86, 396)]
      | 2=>[(1, 364), (1, 340), (2, 392), (2, 360), (3, 380), (4, 380), (6, 396), (7, 388), (9, 380), (12, 392), (16, 392), (18, 396), (27, 396), (23, 396), (23, 396), (45, 396), (45, 388), (45, 392)]
      | _=>[(1, 368), (1, 344), (2, 396), (2, 364), (3, 360), (4, 384), (6, 396), (7, 396), (9, 388), (12, 392), (16, 392), (18, 396), (18, 396), (33, 392), (33, 392), (33, 396), (33, 396)]
    let er:List (Nat×Nat):=[(1, 130), (2, 138), (4, 142), (8, 154), (16, 158), (32, 178), (63, 198), (112, 198)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (smallStock c k) seed heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI : Policy := ⟨132,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 360), (1, 340), (2, 384), (3, 396), (4, 392), (5, 380), (7, 388), (10, 396), (13, 392), (18, 396), (21, 396), (26, 396), (34, 396), (50, 396), (49, 396), (48, 396), (47, 396), (93, 396)]
      | 2=>[(1, 360), (1, 340), (2, 388), (3, 396), (4, 392), (5, 380), (7, 396), (9, 392), (11, 396), (13, 392), (17, 392), (26, 396), (25, 396), (25, 396), (49, 396), (48, 396), (47, 396)]
      | _=>[(1, 364), (1, 344), (2, 392), (2, 364), (3, 380), (4, 380), (6, 392), (7, 392), (9, 396), (11, 388), (17, 396), (17, 396), (16, 392), (33, 396), (32, 396), (31, 396), (31, 396)]
    let er:List (Nat×Nat):=[(1, 134), (2, 142), (4, 146), (8, 154), (16, 158), (32, 174), (59, 198), (117, 198)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (bigStock c k) seed heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩

theorem whole_11125 (n:Nat) (a:11125≤n) (b:n≤21597):¬Avoidable n 3:=by
  letI : Setting := ⟨29,2,5,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  rcases selection (g:=169) (by decide) (by decide) c with ⟨k,heavy,seed⟩|⟨k,heavy,seed⟩
  · letI : Policy := ⟨169,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 474), (1, 442), (2, 510), (3, 522), (4, 514), (5, 502), (7, 510), (10, 522), (13, 518), (18, 522), (24, 522), (28, 522), (36, 510), (46, 522), (68, 522), (72, 518), (72, 518), (130, 522)]
      | 2=>[(1, 474), (1, 446), (2, 510), (2, 466), (3, 490), (4, 494), (6, 518), (8, 518), (10, 518), (14, 518), (18, 506), (23, 522), (23, 470), (36, 514), (36, 518), (63, 502), (72, 522), (72, 522)]
      | _=>[(1, 478), (1, 446), (2, 514), (2, 470), (3, 466), (4, 502), (6, 518), (8, 518), (9, 494), (12, 506), (15, 498), (23, 522), (24, 514), (24, 514), (45, 510), (48, 518), (48, 522)]
    let er:List (Nat×Nat):=[(1, 169), (2, 173), (4, 177), (8, 189), (16, 189), (32, 193), (64, 233), (128, 233), (153, 245)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (smallStock c k) seed heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI : Policy := ⟨174,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 474), (1, 446), (2, 502), (3, 518), (4, 510), (6, 522), (8, 518), (11, 522), (15, 522), (21, 518), (29, 518), (36, 522), (48, 522), (47, 522), (70, 522), (69, 522), (68, 522), (135, 522)]
      | 2=>[(1, 474), (1, 446), (2, 502), (3, 518), (4, 514), (6, 522), (7, 506), (11, 522), (15, 522), (18, 518), (24, 518), (36, 522), (36, 522), (35, 522), (70, 522), (69, 522)]
      | _=>[(1, 478), (1, 450), (2, 506), (2, 470), (3, 490), (4, 498), (6, 514), (8, 514), (10, 522), (12, 518), (16, 522), (24, 522), (23, 518), (23, 522), (46, 522), (45, 522), (45, 522)]
    let er:List (Nat×Nat):=[(1, 177), (2, 181), (4, 185), (8, 193), (16, 193), (32, 229), (64, 229), (128, 233), (157, 261)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (bigStock c k) seed heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩

theorem whole_21242 (n:Nat) (a:21242≤n) (b:n≤97537):¬Avoidable n 3:=by
  letI : Setting := ⟨49,2,18,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  rcases selection (g:=289) (by decide) (by decide) c with ⟨k,heavy,seed⟩|⟨k,heavy,seed⟩
  · letI : Policy := ⟨289,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 786), (1, 730), (2, 838), (3, 862), (4, 846), (6, 874), (9, 866), (12, 878), (17, 870), (27, 882), (33, 882), (43, 878), (65, 882), (86, 882), (99, 794), (135, 870), (135, 870), (250, 882)]
      | 2=>[(1, 790), (1, 734), (2, 842), (3, 870), (4, 854), (6, 874), (8, 866), (12, 878), (16, 870), (22, 882), (32, 878), (43, 882), (45, 862), (64, 882), (63, 850), (126, 882), (135, 870), (135, 874)]
      | _=>[(1, 790), (1, 734), (2, 842), (3, 862), (4, 858), (6, 866), (9, 878), (11, 878), (14, 870), (22, 882), (29, 882), (43, 882), (48, 882), (48, 882), (84, 882), (93, 878), (93, 882)]
    let er:List (Nat×Nat):=[(1, 269), (2, 277), (4, 281), (8, 289), (16, 309), (32, 309), (64, 349), (128, 421), (256, 425), (270, 409)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (smallStock c k) seed heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI : Policy := ⟨294,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 794), (1, 746), (2, 838), (3, 858), (4, 846), (6, 870), (8, 854), (12, 874), (17, 882), (24, 878), (33, 878), (44, 882), (66, 882), (87, 882), (130, 882), (129, 882), (128, 882), (255, 882)]
      | 2=>[(1, 794), (1, 746), (2, 838), (3, 858), (4, 850), (6, 870), (8, 862), (12, 874), (17, 882), (22, 878), (33, 878), (44, 882), (66, 882), (65, 882), (65, 882), (129, 882), (128, 882)]
      | _=>[(1, 798), (1, 750), (2, 842), (3, 862), (4, 858), (6, 878), (8, 874), (11, 874), (15, 882), (22, 878), (29, 878), (44, 882), (43, 878), (43, 882), (86, 882), (85, 882), (85, 882)]
    let er:List (Nat×Nat):=[(1, 297), (2, 301), (4, 305), (8, 317), (16, 317), (32, 321), (64, 353), (128, 421), (256, 421), (275, 441)]
    apply combine_band (by decide) (by decide) (by decide) route er (by decide +kernel) (by decide +kernel) a b c no k (bigStock c k) seed heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩

theorem last_bands (n:Nat) (lo:7542≤n) (hi:n≤95279):¬Avoidable n 3:=by
  by_cases h:n≤8025
  · exact whole_7542 n (by omega) h
  by_cases h:n≤9343
  · exact whole_8017 n (by omega) h
  by_cases h:n≤11829
  · exact whole_8684 n (by omega) h
  by_cases h:n≤21597
  · exact whole_11125 n (by omega) h
  exact whole_21242 n (by omega) (by omega)
end TargetSums.Band7021.Grid
theorem TargetSums.Band7021.refined_window (n:Nat) (large:7542≤n) : ¬ TargetSums.Avoidable n 3 := by
  by_cases h:95279≤n
  · exact TargetSums.Band7021.packed_window n h
  · exact TargetSums.Band7021.Grid.last_bands n large (by omega)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace TargetSums.Band7021.Sliding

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

end TargetSums.Band7021.Sliding

set_option maxHeartbeats 2000000
namespace TargetSums.Band7021.Sliding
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

end TargetSums.Band7021.Sliding

set_option maxHeartbeats 3500000
namespace TargetSums.Band7021.Sliding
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
end TargetSums.Band7021.Sliding

set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace TargetSums.Band7021.Grid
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
end TargetSums.Band7021.Grid
namespace TargetSums.Band7021.Grid
open PackedPairs

def topCost [Setting] (t cost:Nat):Nat:=min ((Seeds+t)*M-((Seeds+t)+triangle (Seeds+t)))
    (Seeds*M-(Seeds+triangle Seeds)+cost)

end TargetSums.Band7021.Grid

namespace TargetSums.Band7021.Grid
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
end TargetSums.Band7021.Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.Band7021.Nine
open TargetSums.Band7021.PackedPairs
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
end TargetSums.Band7021.Nine

namespace TargetSums.Band7021.Grid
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

theorem reserve_even_count {all entries : List Nat}
    (nd:all.Nodup) (many:116≤all.length) (sites:entries.length=4)
    (bound:∀x∈all,x<384)
    (missing:¬∃o∈all,o%2=1 ∧ o≤341 ∧ o∉entries) :
    ∃ evens : List Nat, evens⊆all ∧ evens.Nodup ∧ 91≤evens.length ∧ ∀x∈evens,x%2=0 := by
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
end TargetSums.Band7021.Grid

namespace TargetSums.Band7021.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
def EvenNinetyOne (n : Nat) (c : Nat→Fin 3) : Prop :=
  ∃ (k : Fin 3) (xs:List Nat), 91≤xs.length ∧ xs.Nodup ∧
    (∀x∈xs,(0<x ∧ x<n ∧ c x=k) ∧ W≤x ∧ x<M ∧ permitted W x) ∧
    ∀x∈xs,x%2=0

end TargetSums.Band7021.Grid

namespace TargetSums.Band7021.Grid
open PackedPairs Nine
def fallbackOK [cfg:Setting] [p:Policy] (lo hi:Nat) (er:List (Nat×Nat)) : Prop :=
  letI alt : Policy := ⟨91,p.full⟩
  GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
    hi≤2*((91-er.length)*GridEven.EW+triangle (91-er.length)+GridEven.EM)
instance [Setting] [Policy] (lo hi:Nat) (er:List (Nat×Nat)) : Decidable (fallbackOK lo hi er) := by
  unfold fallbackOK; infer_instance

end TargetSums.Band7021.Grid

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace TargetSums.Band7021.Grid
open PackedPairs Nine
variable [cfg : Setting]
private theorem abundant_three_counts (xs:List Nat) (c:Nat→Fin 3):
    (xs.filter (fun x=>c x==0)).length+(xs.filter (fun x=>c x==1)).length+
      (xs.filter (fun x=>c x==2)).length=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have exhaustive:∀ k:Fin 3,k=0∨k=1∨k=2:=by decide
    rcases exhaustive (c x) with e|e|e <;> simp [List.filter,e] <;> omega

private theorem abundant_five_len (bs:List Nat) : (bs.flatMap (Nine.five 1)).length=4*bs.length := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [Nine.five,List.flatMap_cons,ih];omega

private theorem abundant_small_counts (c:Nat→Fin 3):
    (smallStock c 0).length+(smallStock c 1).length+(smallStock c 2).length=16*K:=by
  have n:=abundant_three_counts (blocks.flatMap (Nine.five 1)) c
  have f:=abundant_five_len (cfg:=cfg) blocks
  simp only [blocks,List.length_range] at f
  dsimp only [smallStock,Nine.stock]
  rw [n];dsimp only [blocks];rw [f];omega

private theorem abundant_big_counts (c:Nat→Fin 3):
    (bigStock c 0).length+(bigStock c 1).length+(bigStock c 2).length=18*K:=by
  have n:=abundant_three_counts interval c
  dsimp only [bigStock]
  rw [n];simp [interval,V]

theorem abundant_selection {g threshold:Nat} (ge:threshold≤g) (fit:2*(g-1)+(threshold-1)<16*K)
    (c:Nat→Fin 3) :
    (∃k,g≤(smallStock c k).length ∧ threshold≤(smallStock c k).length) ∨
    (∃k,6*K≤(bigStock c k).length ∧ threshold≤(smallStock c k).length) := by
  classical
  by_cases h:∃k,g≤(smallStock c k).length
  · obtain ⟨k,m⟩:=h;exact Or.inl ⟨k,m,Nat.le_trans ge m⟩
  · right
    have small (k:Fin 3):(smallStock c k).length<g:=
      Nat.lt_of_not_ge (fun more=>h ⟨k,more⟩)
    have count:=abundant_small_counts c
    have s0:=small 0
    have s1:=small 1
    have s2:=small 2
    have all (k:Fin 3):threshold≤(smallStock c k).length:=by
      have opts:∀j:Fin 3,j=0∨j=1∨j=2:=by decide
      rcases opts k with rfl|rfl|rfl <;> omega
    have b:=abundant_big_counts c
    by_cases z:6*K≤(bigStock c 0).length
    · exact ⟨0,z,all 0⟩
    by_cases y:6*K≤(bigStock c 1).length
    · exact ⟨1,y,all 1⟩
    exact ⟨2,by omega,all 2⟩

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

end TargetSums.Band7021.Grid

namespace TargetSums.Band7021.Grid
open PackedPairs Nine
variable [cfg:Setting]
theorem four_block_spacing {a b j : Nat} {s t : Fin 6} (ab:a+4≤b)
    (ca:Nine.kind a s=j) (cb:Nine.kind b t=j) (g:Nine.gap j=2) :
    Nine.site 1 a (Nine.lower s)+18 ≤ Nine.site 1 b (Nine.lower t) := by
  have la:=Nine.geometry 1 a s s.isLt
  have lb:=Nine.geometry 1 b t t.isLt
  simp only [ca,cb,g] at la lb
  simp only [Nine.site,Nat.mul_one] at la lb ⊢
  omega

end TargetSums.Band7021.Grid

namespace TargetSums.Band7021.Grid
open PackedPairs Nine
def CheapTwo (all ban:List Nat) (q:Nat) : Prop :=
  ∃ a∈all, ∃ b∈all, a≠b ∧ a∉ban ∧ b∉ban ∧ a≤q ∧ b≤q ∧ a%3=b%3 ∧ 0<a%3

end TargetSums.Band7021.Grid

set_option maxHeartbeats 6000000
namespace TargetSums.Band7021.GridEven
open PackedPairs Grid

private theorem triple_sum (xs:List Nat) : (xs.map (3*·)).sum=3*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]

theorem third_band {n:Nat} (nlo:3343≤n) (nhi:n≤7542) (c:Nat→Fin 3) (k:Fin 3)
    (all res:List Nat) (many:72≤all.length) (nd:all.Nodup)
    (good:∀x∈all,24≤x ∧ x<384 ∧ x%3=0 ∧ c x=k)
    (unit : UnitResidue 3 r) (rlen:res.length=2) (cleanR:res.Nodup) (budget:res.sum≤763)
    (reserve:∀x∈res,c x=k ∧ 0<x ∧ x<n ∧ x%3=r%3) : Represented n c := by
  letI buck : Setting := ⟨14,2,1,0,by decide,by decide⟩
  letI pol : Policy := ⟨72,true⟩
  let route:List (Nat×Nat):=[(1,110),(2,115),(4,119),(8,125),(11,107),(20,125),(29,125),(57,126)]
  have check:cutTrip 1 route 0 0=true:=by decide +kernel
  have lower:3*tripCost 1 route+763≤3343:=by decide +kernel
  have upper:7542≤3*((H-route.length)*EW+triangle (H-route.length)+EM):=by decide +kernel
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
  have count:H≤vals.length:=by change 72≤(all.map (·/3)).length; simpa using many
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
  have lim:7542≤3*(L*EW+triangle L+EM):=upper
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
  · rw [List.sum_append,triple_sum,sumxs];omega
end TargetSums.Band7021.GridEven

set_option maxHeartbeats 4000000
namespace TargetSums.Band7021.Grid

def Mixed (all ban:List Nat) : Prop :=
  ∃ a∈all,∃ b∈all,a∉ban ∧ b∉ban ∧ a%3≠0 ∧ b%3≠0 ∧ a%3≠b%3

theorem one_residue_count_at {all ban:List Nat} {q limit:Nat}
    (highCount:∀r:Nat,r=1∨r=2→((List.range 384).filter (fun x=>decide (q<x ∧ x%3=r))).length≤limit) (nd:all.Nodup) (many:72+4+1+limit≤all.length)
    (four:ban.length=4) (bounds:∀x∈all,x<384) (one:¬Mixed all ban) (none:¬CheapTwo all ban q) :
    ∃ pool:List Nat,pool⊆all ∧ pool.Nodup ∧ 72≤pool.length ∧ ∀x∈pool,x%3=0 := by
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

theorem even_count_333 {all ban:List Nat} (nd:all.Nodup) (many:116≤all.length)
    (bounds:∀x∈all,x<384) (even:∀x∈ban,x%2=0) (none:¬∃o∈all,o%2=1 ∧ o≤333 ∧ o∉ban) :
    ∃ pool:List Nat,pool⊆all ∧ pool.Nodup ∧ 91≤pool.length ∧ ∀x∈pool,x%2=0 := by
  let odd:=fun x:Nat=>decide (x%2=1)
  let bad:=all.filter odd
  let pool:=all.filter (fun x=> !odd x)
  let high:=(List.range 25).map (fun i:Nat=>335+2*i)
  have sub:bad⊆high:=by
    intro x hx
    have ax:x∈all∧x%2=1:=by simpa [bad,odd] using hx
    have nx:x∉ban:=fun mem=>by have h:=even x mem;omega
    have lower:333<x:=by exact Nat.lt_of_not_ge (fun z=>none ⟨x,ax.1,ax.2,z,nx⟩)
    have bound:=bounds x ax.1
    exact List.mem_map.mpr ⟨(x-335)/2,List.mem_range.mpr (by omega),by omega⟩
  have cost:bad.length≤high.length:=(List.filter_sublist.nodup nd).length_le_of_subset sub
  have len:high.length=25:=by simp [high]
  have count:(bad++pool).length=all.length:=(List.filter_append_perm odd all).length_eq
  rw [List.length_append] at count
  refine ⟨pool,List.filter_sublist.subset,List.filter_sublist.nodup nd,by omega,?_⟩
  intro x hx
  have z:¬x%2=1:=by simpa [pool,odd] using (List.mem_filter.mp hx).2
  omega

end TargetSums.Band7021.Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.Band7021.Harvest
open TargetSums.Band7021.PackedPairs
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

theorem continuous_flexible {ok:Nat→Prop} {chosen rest:List Nat} {base d allowance len:Nat}
    (dp:0<d) (nd:(chosen++rest).Nodup) (cover:Covers d allowance chosen)
    (good:∀x∈chosen,ok x) (prog:Prog ok (chosen++rest) base d len) :
    ∀ n,base+allowance≤n → n≤base+d*len → Made ok rest n:=by
  intro n lo hi
  obtain ⟨zs,sub,rmod,bound⟩:=cover (n-base)
  let s:=zs.sum
  have sn:s≤n-base:=by dsimp [s];omega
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
end TargetSums.Band7021.Harvest
namespace TargetSums.Band7021.Grid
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

theorem flex_seed_ready {n d r cap allowance:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (coverage:Harvest.Covers d allowance res) (perCap:allowance≤(d-1)*cap) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (boundCap:cap<M) (cheap:∀x∈res,x≤cap)
    (cost:1<d → (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+allowance≤flexPrice d) :
    FlexReady n c := by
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
  refine ⟨k,d,r,base,cap,allowance,res,tail,boundCap,unit,smallD,rlen,(List.nodup_append.mp nd).1,?_,coverage,perCap,
    fr.restrict (fun x hx=>List.mem_append_right _ hx) (List.nodup_append.mp fr.nodup).2.1,
    by omega,by simpa [count] using p,?_,init,len.trans count,by simpa using sum,un,?_⟩
  · intro x hx
    have z:=members x (List.mem_append_left _ hx)
    exact ⟨z.1,cheap x hx⟩
  · intro large
    rw [actual,Nat.zero_add]
    exact cost large
  · intro x hx
    exact (members x (List.mem_append_right res (sub hx))).2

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

private theorem flex_mass [Setting] [Policy] {xs:List Nat} (nd:xs.Nodup)
    (bnd:∀x∈xs,W≤x ∧ permitted W x):guaranteed xs.length≤xs.sum:=by
  cases ww:broad
  · have weights:=Nine.allowed_mass nd (fun x hx=>⟨(bnd x hx).1,((bnd x hx).2).resolve_left (by rw [ww];decide)⟩)
    simpa [guaranteed,ww] using weights
  · simpa [guaranteed,ww] using distinct_weight (w:=W) nd (fun x hx=>(bnd x hx).1)

theorem flex_ready_sliding [cfg:Setting] [pol:Policy] (lo hi:Nat) (route:Nat→List (Nat×Nat)) (twoSeeds:Seeds=2) (room:M<lo) (origin:9≤W)
    (checked:∀i:Fin 4,0<i.val→flexRoute lo hi i.val (route i.val))
    {n:Nat} (lower:lo≤n) (upper:n≤hi) {c:Nat→Fin 3} (ready:FlexReady n c): Represented n c:=by
  obtain ⟨k,d,r,base,cap,allowance,res,pool,capBound,unit,smallD,nres,nd,resgood,coverage,reserved,frame,psize,pg,sharp,init,ilen,isum,idup,ibounds⟩:=ready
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
    have mass:=flex_mass (sl.nodup joint) (fun x hx=>⟨(bounds x (sl.subset hx)).1,(bounds x (sl.subset hx)).2.2⟩)
    rw [List.length_append,List.sum_append,weights,size,length] at mass
    have prog:Prog ok stock top 1 a:=by
      intro i hi
      obtain ⟨xs,un,v,tot⟩:=progress i hi
      exact ⟨xs,un,fun x hx=>⟨(v x hx).1.1,fun h=>(v x hx).2 (take.subset h)⟩,tot⟩
    exact made_represents (Sliding.finish stop (by omega) upper stock length (take.nodup fy.nodup)
       (fun x hx=>by have h:=fy.bound x (take.subset hx);exact ⟨(fy.good x (take.subset hx)).1,by simpa using h⟩)
       (by omega) prog)
  · simp only [flexRoute,ite_eq_right one] at rules
    obtain ⟨routeOK,low,high⟩:=rules
    have slots : (H-2*Seeds)*1≤pool.length+(d-1) := by
      simp only [Nat.mul_one] at psize ⊢;omega
    have ePool (x:Nat) (hx:x∈pool) : permitted W x:=(ibounds x (List.mem_append_right init hx)).2.2
    simp only [Nat.mul_one] at slots
    obtain ⟨ys,top,fy,sz,minB,money,progress,ended,saved,slen,ssum,sdup,sub⟩:=
      run_cut dpos (route d) Seeds ((d-1)) routeOK frame ePool slots pg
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
    have inter:=Harvest.continuous_flexible unit.1 clean coverage
      (fun x hx=>(resgood x hx).1) actual
    have wid:(top+allowance)+M≤top+d*z:=by
      have capSmall:=Nat.mul_le_mul_left (d-1) (show cap≤M by omega)
      have e:(d-1)*M+M=d*M:=by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
      have h:=Nat.mul_le_mul_left d reach
      omega
    have entire:=absorb wid rnd (fun x hx=>And.intro (fy.good x (rsub hx)).1
      (show x≤M by have v:=(fy.bound x (rsub hx)).2;simp only [Nat.mul_one] at v;omega)) inter
    let t:=(route d).length
    let l:=fiveRemaining d t
    change flexPrice d+tripCost d (route d)≤lo at low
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
    have suff:top+allowance≤lo:=by omega
    apply made_represents
    exact entire n (by omega) (by omega)

end TargetSums.Band7021.Grid

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace TargetSums.Band7021.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
theorem flex_same {n d r cap:Nat} {c:Nat→Fin 3} {k:Fin 3} {all bs res:List Nat} {sel:Nat→Fin 6}
    (stock:Stocked n c k all) (unit:UnitResidue d r) (smallD:d≤3) (rlen:res.length=d-1)
    (rmod:∀x∈res,x%d=r%d) (count:bs.length=Seeds)
    (colors:(res++Nine.entries 1 sel bs)⊆all) (clean:(res++Nine.entries 1 sel bs).Nodup)
    (geometry:∀b∈bs,Nine.site 1 b (Nine.upper (sel b))=Nine.site 1 b (Nine.lower (sel b))+d)
    (boundCap:cap<M) (cheap:∀x∈res,x≤cap)
    (cost:1<d → (bs.map (fun b=>Nine.site 1 b (Nine.lower (sel b)))).sum+res.sum≤flexPrice d) :
    FlexReady n c := by
  have bound:=sum_le (xs:=res) cheap
  rw [rlen] at bound
  exact flex_seed_ready (allowance:=res.sum) stock unit smallD rlen (Harvest.covers_same unit rlen rmod)
    bound count colors clean geometry boundCap cheap cost

def flexDemand [p:Policy] (j:Nat) := if j=0 then 2 else if j=2 ∨ j=3 then 2 else if p.full then 2 else 18

theorem flex_choose {n:Nat} (big:M<n) (nlo:3343≤n) (nhi:n≤7542) (wlo:24≤W) (two:Seeds=2) (ceiling:M=384) (height:116≤H) (broadMass:pol.full=true→120≤H)
    (c:Nat→Fin 3) (k:Fin 3) (all:List Nat)
    (need:4*K+(flexDemand 0-1)+(flexDemand 1-1)+(flexDemand 2-1)+(flexDemand 3-1)+(flexDemand 4-1)<(smallStock c k).length) (whole:H≤all.length) (nd:all.Nodup)
    (within:smallStock c k⊆all)
    (good:∀x∈all,c x=k ∧ W≤x ∧ x<M ∧ permitted W x) :
    FlexReady n c ∨ (EvenNinetyOne n c ∨ Represented n c) := by
  classical
  obtain ⟨j,sel,group,jl,sorted,glen,label,sub⟩ := abundant_groups flexDemand c k need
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
  have required:2≤flexDemand j:=by unfold flexDemand;split <;> first | decide | split <;> first | decide | split <;> decide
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
    apply flex_same (d:=1) (r:=0) (cap:=0) (bs:=bs) (sel:=sel) (res:=[]) stock
      (Nine.unit_kind 0 (by decide)) (by decide) rfl (by simp) ltSeeds (by simpa using cert) (by simpa using unique)
      (fun i h=>by simpa only [one] using (geom i (bsIn h)).1) (by omega) (by simp)
    omega

  · have points:∀i∈bs,high i=low i+2:=fun i h=>by simpa only [twoGap] using (geom i (bsIn h)).1
    have price:=seed_price (d:=2) len (by decide) unique
      (fun x h=>(good x (cert h)).2.2.1) points
      ⟨r,fun i h=>by simpa only [twoGap] using (geom i (bsIn h)).2.1⟩
    let budget:=fun o=>low a0+(low a1+0)+o≤flexPrice 2
    by_cases cheap:∃o∈all,o%2=1 ∧ o∉Nine.entries 1 sel bs ∧ budget o
    · left
      obtain ⟨o,om,par,apart,paid⟩:=cheap
      have both:([o]++Nine.entries 1 sel bs)⊆all:=by
        intro x hx
        simp only [List.singleton_append,List.mem_cons] at hx
        exact hx.elim (fun e=>e ▸ om) (fun h=>cert h)
      apply flex_same (d:=2) (r:=1) (cap:=o) (bs:=bs) (sel:=sel) (res:=[o]) stock
        (Nine.unit_kind 1 (by decide)) (by decide) rfl (by simpa using par) ltSeeds both
        (by simpa using List.nodup_cons.mpr ⟨apart,unique⟩) points (good o om).2.2.1 (by simp)
      intro _;exact paid
    · have four:(Nine.entries 1 sel bs).length=4:=by rw [Nine.entries_length,len]
      have finish {ev:List Nat} (incl:ev⊆all) (und:ev.Nodup) (cnt:91≤ev.length) (even:∀x∈ev,x%2=0) :
          FlexReady n c ∨ EvenNinetyOne n c ∨ Represented n c:=
        Or.inr (Or.inl ⟨k,ev,cnt,und,fun x h=>stock.2.2 x (incl h),even⟩)
      cases full:pol.full with
      | true=>
        have absent:¬∃o∈all,o%2=1 ∧ o≤341 ∧ o∉Nine.entries 1 sel bs:=by
          rintro ⟨o,om,par,oc,fresh⟩
          apply cheap ⟨o,om,par,fresh,?_⟩
          change low a0+(low a1+0)+o≤flexPrice 2
          change low a0+(low a1+0)+4*2+2≤2*M at price
          simp [flexPrice,full];omega
        obtain ⟨ev,sub,un,ct,par⟩:=reserve_even_count nd (by omega) four
          (fun x h=>by have t:=(good x h).2.2.1;omega) absent
        exact finish sub un ct par
      | false=>
        have which:j=1∨j=4:=by
          have opts:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
          rcases opts with e|e|e|e|e <;> simp_all [d,Nine.gap]
        have size:18≤group.length:=by
          have h:flexDemand j=18:=by rcases which with e|e <;> simp [flexDemand,e,full]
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
          exact False.elim (cheap ⟨low z,mem,by omega,fresh,by simp [budget,flexPrice,full];omega⟩)
        · have rr:r=0:=by simp [r,even,Nine.residue]
          have ev:∀x∈Nine.entries 1 sel bs,x%2=0:=by
            intro x hx
            obtain ⟨b,hb,e⟩:=Nine.entry_mem hx
            have p:=eg b (bsIn hb)
            rcases e with e|e <;> change _ at e <;> first | change x=low b at e | change x=high b at e
            all_goals omega
          have absent:¬∃o∈all,o%2=1 ∧ o≤333 ∧ o∉Nine.entries 1 sel bs:=by
            rintro ⟨o,om,par,oc,fresh⟩
            exact cheap ⟨o,om,par,fresh,by simp [budget,flexPrice,full];omega⟩
          obtain ⟨vals,sub,un,ct,par⟩:=even_count_333 nd (by omega)
            (fun x h=>by have t:=(good x h).2.2.1;omega) ev absent
          exact finish sub un ct par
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
      apply flex_seed_ready (d:=3) (r:=1) (cap:=383) (allowance:=383) (bs:=bs) (sel:=sel) (res:=[u,v]) stock
        (Nine.unit_kind 2 (by decide)) (by decide) rfl (Harvest.covers_mixed ub vb nu nv diff)
        (by decide) ltSeeds (ingredients u v gu gv) uniq points (by omega) ?_ ?_
      · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
      · intro _;change low a0+(low a1+0)+383≤flexPrice 3;cases h:pol.full <;> simp [flexPrice,h] <;> omega
    · let cap:Nat:=if pol.full then 254 else 266
      by_cases cheap:CheapTwo all (Nine.entries 1 sel bs) cap
      · left
        obtain ⟨u,gu,v,gv,ne,ua,va,ub,vb,e,pos⟩:=cheap
        have unitReserve:UnitResidue 3 (u%3):=by
          have h:u%3=1∨u%3=2:=by omega
          rcases h with h|h
          · rw [h];exact Nine.unit_kind 2 (by decide)
          · rw [h];exact Nine.unit_kind 3 (by decide)
        have uniq:([u,v]++Nine.entries 1 sel bs).Nodup:=by simp [ne,ua,va,unique]
        apply flex_same (d:=3) (r:=u%3) (cap:=cap) (bs:=bs) (sel:=sel) (res:=[u,v]) stock
          unitReserve (by decide) rfl ?_ ltSeeds (ingredients u v gu gv) uniq points (by dsimp [cap];split <;> omega) ?_ ?_
        · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
        · intro x hx;rcases (show x=u∨x=v by simpa using hx) with rfl|rfl <;> omega
        · intro _;change low a0+(low a1+0)+(u+(v+0))≤flexPrice 3
          cases e:pol.full <;> simp [flexPrice,cap,e] at ub vb ⊢ <;> omega
      · right;right
        have four:(Nine.entries 1 sel bs).length=4:=by rw [Nine.entries_length,len]
        let lim:Nat:=if pol.full then 43 else 39
        have highCount (t:Nat) (ht:t=1∨t=2):((List.range 384).filter (fun x=>decide (cap<x ∧ x%3=t))).length≤lim:=by
          cases e:pol.full <;> rcases ht with rfl|rfl <;> simp only [cap,lim,e,Bool.false_eq_true,ite_false,ite_true] <;> decide +kernel
        have stockSize:72+4+1+lim≤all.length:=by
          cases e:pol.full <;> simp [lim,e]
          · omega
          · have h:=broadMass e;omega
        obtain ⟨pool,subpool,un,pop,mult⟩:=one_residue_count_at highCount nd stockSize four
          (fun x h=>by have h':=(good x h).2.2.1;omega) mixed cheap
        have hA : low a0∈all ∧ high a0∈all:=⟨inside (List.mem_flatMap.mpr ⟨a0,h0,by simp [low]⟩),inside (List.mem_flatMap.mpr ⟨a0,h0,by simp [high]⟩)⟩
        apply GridEven.third_band nlo nhi c k pool [low a0,high a0] pop un ?_ rr rfl ?_ ?_ ?_
        · intro x hx
          have v:=good x (subpool hx)
          exact ⟨by omega,by omega,mult x hx,v.1⟩
        · simp [show low a0≠high a0 by omega]
        · change low a0+(high a0+0)≤763;omega
        · intro x hx
          rcases (show x=low a0∨x=high a0 by simpa using hx) with rfl|rfl
          · have v:=good _ hA.1;exact ⟨v.1,by omega,by omega,by omega⟩
          · have v:=good _ hA.2;exact ⟨v.1,by omega,by omega,by omega⟩
end TargetSums.Band7021.Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace TargetSums.Band7021.Grid
open PackedPairs Nine
theorem flex_combine [cfg:Setting] [pol:Policy] {lo hi n:Nat}
    (ceiling:M=384) (many:116≤H) (broadMass:pol.full=true→120≤H) (wlo:24≤W) (lo3:3343≤lo) (hi3:hi≤7542) (two:Seeds=2) (base:365≤lo) (room:M<lo) (origin:9≤W)
    (route:Nat→List (Nat×Nat)) (er:List (Nat×Nat))
    (regular:∀i:Fin 4,0<i.val→flexRoute lo hi i.val (route i.val))
    (norm:fallbackOK lo hi er)
    (a:lo≤n) (b:n≤hi) (c:Nat→Fin 3) (no:¬Represented n c) (which:Fin 3) (pool:List Nat)
    (need:4*K+(flexDemand 0-1)+(flexDemand 1-1)+(flexDemand 2-1)+(flexDemand 3-1)+(flexDemand 4-1)<(smallStock c which).length) (total:H≤pool.length) (nd:pool.Nodup)
    (inc:smallStock c which⊆pool) (good:∀x∈pool,c x=which ∧ W≤x ∧ x<M ∧ permitted W x) : False := by
  rcases flex_choose (by omega:M<n) (by omega) (by omega) wlo two ceiling many broadMass c which pool need total nd inc good with ready|(⟨k,all,cnt,un,sites,even⟩|done)
  · exact no (flex_ready_sliding lo hi route two room origin regular a b ready)
  · letI alt : Policy := ⟨91,pol.full⟩
    have stock:Stocked n c k all:=⟨cnt,un,sites⟩
    change GridEven.cutTrip 1 er 0 0=true ∧ 4*GridEven.tripCost 1 er≤lo ∧
      hi≤2*((91-er.length)*GridEven.EW+triangle (91-er.length)+GridEven.EM) at norm
    by_cases parity:n%2=0
    · exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even (o:=0) (Or.inl ⟨rfl,parity⟩))
    · have odd:n%2=1:=by omega
      obtain ⟨m,ne⟩:=(show ∀ k:Fin 3, ∃ m:Fin 3, m≠k by decide) k
      obtain ⟨xs,_,_,loc,_,both⟩:=TargetSums.Band7021.localized_odd_sums.2 n (by omega) odd c no m
      obtain ⟨y,hy,col⟩:=both k ne.symm
      have site:=loc y hy
      exact no (GridEven.even_band a b er norm.1 norm.2.1 norm.2.2 stock even
        (Or.inr ⟨odd,site.1,site.2.2.1,col⟩))
  · exact no done
theorem whole_7021 (n:Nat) (a:7021≤n) (b:n≤7542):¬Avoidable n 3:=by
  letI cfg0 : Setting := ⟨20,2,2,0,by decide,by decide⟩
  rintro ⟨c,no⟩
  rcases abundant_selection (g:=118) (threshold:=86) (by decide) (by decide) c with ⟨k,heavy,seed⟩|⟨k,heavy,seed⟩
  · letI policy0 : Policy := ⟨118,false⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 324), (1, 304), (2, 350), (2, 321), (3, 340), (4, 344), (4, 319), (7, 351), (9, 341), (9, 326), (9, 310), (18, 348), (22, 359), (29, 360), (27, 346)]
      | 2=>[(1, 327), (1, 306), (1, 295), (2, 336), (3, 351), (4, 354), (5, 349), (7, 360), (9, 342), (9, 327), (14, 351), (15, 360), (22, 360), (21, 358), (18, 338), (45, 358), (45, 360), (36, 345)]
      | _=>[(1, 330), (1, 309), (2, 355), (2, 323), (3, 335), (3, 310), (3, 303), (6, 341), (6, 326), (9, 347), (9, 339), (15, 350), (15, 353), (15, 355), (30, 357), (30, 359), (27, 353)]
    let er:List (Nat×Nat):=[(1, 180), (1, 131), (2, 153), (4, 171), (9, 178), (18, 180), (18, 147), (31, 165), (36, 169), (72, 180)]
    have regular:∀i:Fin 4,0<i.val→flexRoute 7021 7542 i.val (route i.val):=by
      rintro ⟨i,hi⟩ hp
      change 0<i at hp
      have e:i=1 ∨ i=2 ∨ i=3:=by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [route,cfg0,policy0] <;> decide +kernel
    apply flex_combine (cfg:=cfg0) (pol:=policy0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) route er regular (by decide +kernel) a b c no k (smallStock c k) (by change 117<(smallStock c k).length; omega) heavy (small_unique c k) (fun _ h=>h)
    intro x hx
    obtain ⟨col,lo,hi,allowed⟩:=small_info hx
    exact ⟨col,lo,hi,Or.inr allowed⟩
  · letI policy0 : Policy := ⟨120,true⟩
    let route:Nat→List (Nat×Nat):=fun d=>match d with
      | 1=>[(1, 327), (1, 309), (2, 349), (3, 359), (4, 357), (5, 350), (7, 355), (7, 329), (11, 349), (9, 317), (14, 335), (23, 359), (30, 359), (28, 355)]
      | 2=>[(1, 328), (1, 310), (2, 350), (3, 360), (4, 358), (5, 356), (7, 356), (7, 330), (11, 350), (16, 360), (13, 344), (23, 360), (22, 358), (22, 360), (43, 360), (42, 360)]
      | _=>[(1, 331), (1, 312), (2, 353), (2, 331), (2, 315), (4, 353), (4, 331), (6, 351), (8, 359), (10, 355), (10, 357), (15, 359), (14, 355), (14, 357), (28, 359), (27, 358), (27, 360)]
    let er:List (Nat×Nat):=[(1, 180), (1, 138), (2, 158), (4, 176), (6, 164), (6, 142), (14, 172), (18, 158), (37, 180), (33, 174), (70, 180)]
    have regular:∀i:Fin 4,0<i.val→flexRoute 7021 7542 i.val (route i.val):=by
      rintro ⟨i,hi⟩ hp
      change 0<i at hp
      have e:i=1 ∨ i=2 ∨ i=3:=by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [route,cfg0,policy0] <;> decide +kernel
    apply flex_combine (cfg:=cfg0) (pol:=policy0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) route er regular (by decide +kernel) a b c no k (bigStock c k) (by change 85<(smallStock c k).length; omega) heavy (big_unique c k) included
    intro x hx
    obtain ⟨col,lo,hi⟩:=big_info hx
    exact ⟨col,lo,hi,Or.inl rfl⟩

end TargetSums.Band7021.Grid
theorem TargetSums.Band7021.flex_grid_tail (n : Nat) (lower : 7021 ≤ n) : ¬TargetSums.Avoidable n 3 := by
  by_cases old:7542≤n
  · exact TargetSums.Band7021.refined_window n old
  · exact TargetSums.Band7021.Grid.whole_7021 n lower (by omega)
theorem TargetSums.prime_band_7021_7579 : TargetSums.prime_band_7021_7579.Statement :=
  fun n lower _ _ => TargetSums.Band7021.flex_grid_tail n lower
