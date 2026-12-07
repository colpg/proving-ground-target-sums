import TargetSums.Statements.prime_range_4739_6732_by_colour_geometry
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 90000
set_option linter.unusedSectionVars false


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
theorem sum_ge {xs : List Nat} {v : Nat} (h : ∀ x∈xs,v≤x) : xs.length*v≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have h1:=h x (by simp)
    have h2:=ih fun y hy=>h y (by simp [hy])
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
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
end TargetSums.FreeGrid.Harvest
namespace TargetSums.FreeGrid.Harvest
open TargetSums.FreeGrid.PackedPairs
end TargetSums.FreeGrid.Harvest
namespace TargetSums.FreeGrid.Nine
open TargetSums.FreeGrid.PackedPairs
variable [cfg:Setting]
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
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.ModTerminal
open TargetSums.FreeGrid.PackedPairs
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
end TargetSums.FreeGrid.GridEven
namespace TargetSums.FreeGrid.GridEven
open TargetSums.FreeGrid.PackedPairs Grid
variable [cfg:Setting] [pol:Policy]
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
namespace TargetSums.FreeGrid.Grid.DenseWindowPairs
open TargetSums.OddPairMatching
open PackedPairs
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def lefts (pool:List Nat) (s:Nat):=pool.filter (fun v=>decide (v<s-v ∧ s-v∈pool))
def slots (pool:List Nat) (s:Nat):=(lefts pool s).length
private theorem pick (pool:List Nat) (du:pool.Nodup) (s:Nat) (ban:List Nat) (k:Nat)
    (room:ban.length+k≤slots pool s):
    ∃xs:List Nat,xs.Nodup ∧ xs⊆pool ∧ (∀x∈xs,x∉ban) ∧ xs.sum=k*s ∧ xs.length=2*k:=by
  let ids:=lefts pool s
  let es:List Edge:=ids.map (fun i=>(i,s-i))
  have info {v:Nat} (hv:v∈ids):v∈pool ∧ v<s-v ∧ s-v∈pool:=by simpa [ids,lefts] using hv
  have nd:(verts es).Nodup:=disjoint_edges (fun v=>v) (fun v=>s-v)
    (List.filter_sublist.nodup du : ids.Nodup)
    (fun i _ j _ e=>e) (fun i hi j hj e=>by have h:=info hi;have q:=info hj;omega)
    (fun i hi j hj=>by have h:=info hi;have q:=info hj;omega)
  have sub:verts es⊆pool:=by
    intro v hv
    obtain ⟨e,he,eq⟩:=vert_mem.mp hv
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
    exact eq.elim (fun a=>a ▸ (info hi).1) (fun a=>a ▸ (info hi).2.2)
  have sum (e:Edge) (he:e∈es):e.1+e.2=s:=by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
    have h:=info hi;change i+(s-i)=s;omega
  exact collect es nd sub sum ban k (by simpa [es,ids,slots] using room)
structure Plan where
  u : Nat
  a : Nat
  v : Nat
  b : Nat
def valid (pool:List Nat) (n h:Nat) (p:Plan):Prop:=
  h+p.a≤slots pool p.u ∧ h+2*p.a+p.b≤slots pool p.v ∧ p.a*p.u+p.b*p.v=n
private theorem make (pool:List Nat) (du:pool.Nodup) (n h:Nat) (p:Plan)
    (chk:valid pool n h p) (ban:List Nat) (sz:ban.length≤h):
    ∃xs:List Nat,xs.Nodup ∧ xs⊆pool ∧ (∀x∈xs,x∉ban) ∧ xs.sum=n:=by
  obtain ⟨u,v,t⟩:=chk
  obtain ⟨xs,nd,ins,apart,sm,len⟩:=pick pool du p.u ban p.a (by omega)
  obtain ⟨ys,ny,iy,ay,sy,_⟩:=pick pool du p.v (xs++ban) p.b (by rw [List.length_append];omega)
  refine ⟨xs++ys,List.nodup_append.mpr ⟨nd,ny,?_⟩,fun _ h=>(List.mem_append.mp h).elim (ins ·) (iy ·),?_,?_⟩
  · intro x hx y hy eq;exact ay y hy (List.mem_append_left _ (eq ▸ hx))
  · intro x hx;exact (List.mem_append.mp hx).elim (apart x) (fun hy hb=>ay x hy (List.mem_append_right _ hb))
  · rw [List.sum_append,sm,sy,t]
private theorem center_slots (L U g s:Nat) (left:2*L+2*g≤s) (right:s+2*g≤2*U):
    g≤slots (List.range' L (U+1-L)) s:=by
  let ids:=(List.range g).map (fun i=>(s-1)/2-i)
  have nd:ids.Nodup:=List.pairwise_map.mpr ((List.nodup_range (n:=g)).imp_of_mem (by
    intro i j hi hj ne eq
    have ii:=List.mem_range.mp hi;have jj:=List.mem_range.mp hj
    omega))
  have inside (v:Nat) (a:L≤v) (b:v≤U):v∈List.range' L (U+1-L):=
    List.mem_range'.mpr ⟨v-L,by omega,by omega⟩
  have incl:ids⊆lefts (List.range' L (U+1-L)) s:=by
    intro v hv
    obtain ⟨i,lim,rfl⟩:=List.mem_map.mp hv
    have ii:=List.mem_range.mp lim
    apply List.mem_filter.mpr
    refine ⟨inside _ (by omega) (by omega),decide_eq_true ⟨by omega,inside _ (by omega) (by omega)⟩⟩
  have result:=nd.length_le_of_subset incl
  simpa [ids,slots] using result
def works (L U holes lo hi k:Nat):Prop:=
  let g:=holes+k+k/2
  0<k ∧ k*(2*L+2*g)≤lo ∧ hi<k*(2*U-2*g)
instance (L U holes lo hi k:Nat):Decidable (works L U holes lo hi k):=by unfold works;infer_instance
def ready (L U holes lo hi:Nat):Prop:=∃k:Fin 16, works L U holes lo hi k.val
instance (L U holes lo hi:Nat):Decidable (ready L U holes lo hi):=by unfold ready;infer_instance
theorem direct {L U holes lo hi n:Nat} (plan:ready L U holes lo hi) (lower:lo≤n) (upper:n≤hi)
    (pool:List Nat) (nd:pool.Nodup) (bounds:∀v∈pool,L≤v ∧ v≤U) (dense:U+1-L≤pool.length+holes):
    ∃xs:List Nat,xs.Nodup ∧ xs⊆pool ∧ xs.sum=n:=by
  obtain ⟨⟨k,hk⟩,yes⟩:=plan
  let g:=holes+k+k/2
  obtain ⟨pos,l,u⟩:=yes
  change k*(2*L+2*g)≤lo at l
  change hi<k*(2*U-2*g) at u
  let s:=n/k
  let r:=n%k
  have pk:0<k:=pos
  have q:2*L+2*g≤s:=(Nat.le_div_iff_mul_le pk).mpr (by rw [Nat.mul_comm];exact Nat.le_trans l lower)
  have w:s<2*U-2*g:=(Nat.div_lt_iff_lt_mul pk).mpr (by rw [Nat.mul_comm];exact Nat.lt_of_le_of_lt upper u)
  have size:r<k:=Nat.mod_lt _ pos
  have total:k*s+r=n:=Nat.div_add_mod ..
  have cost:(k-r)*s+r*(s+1)=n:=by
    rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_mul]
    rw [Nat.sub_add_cancel (by omega : r≤k)]
    exact total
  let bank:=List.range' L (U+1-L)
  have bu:bank.Nodup:=List.nodup_range'
  have included:pool⊆bank:=by
    intro v hv;have e:=bounds v hv
    exact List.mem_range'.mpr ⟨v-L,by omega,by omega⟩
  obtain ⟨ban,perm⟩:=extract nd included
  have ct:=perm.length_eq
  change (List.range' L (U+1-L)).length=(pool++ban).length at ct
  rw [List.length_range',List.length_append] at ct
  have omitted:ban.length≤holes:=by omega
  have one:g≤slots bank s:=center_slots _ _ _ _ q (by omega)
  have two:g≤slots bank (s+1):=center_slots _ _ _ _ (by omega) (by omega)
  have choose (p:Plan) (valid:valid bank n holes p):∃xs:List Nat,xs.Nodup ∧ xs⊆pool ∧ xs.sum=n:=by
    obtain ⟨xs,du,inc,apart,sm⟩:=make bank bu n holes p valid ban omitted
    exact ⟨xs,du,fun v hv=>(List.mem_append.mp (perm.subset (inc hv))).resolve_right (apart v hv),sm⟩
  dsimp [g] at one two
  by_cases small:r≤k-r
  · apply choose ⟨s+1,r,s,k-r⟩
    exact ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
  · apply choose ⟨s,k-r,s+1,r⟩
    exact ⟨by dsimp;omega,by dsimp;omega,cost⟩
end TargetSums.FreeGrid.Grid.DenseWindowPairs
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
end TargetSums.FreeGrid.Grid.IntervalCharge
namespace TargetSums.FreeGrid.Grid.SpacedRoute
open PackedPairs
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
local instance : Policy := ⟨120,true⟩
def Outside (cap:Nat→Nat) (pool:List Nat) :=
  ∀ (ss:List Nat),ss.Nodup→ss⊆pool→∀u,(ss.filter (fun v=>decide (12+u≤v))).length≤cap u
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
def pairCount (low loss a b z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min (band a b w) (loss+cost (fun t=>(t+1)/2) a b k+cost (fun t=>t) a b (w-k))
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
theorem pairsCount {all ss:List Nat} {low loss z hi a b:Nat} (nd:ss.Nodup) (inc:ss⊆all)
    (pr:Prefix low loss all) (g0:12≤z) (g1:hi≤372) (pos:0<b) (fit:b≤a+1)
    (bounds:∀v∈ss,z≤v ∧ v<hi) (no:Narrow a b ss):ss.length≤pairCount low loss a b z hi:=by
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
  have c:=count (separated ap) fit (cs.nodup (List.filter_sublist.nodup nd)) (fun _ h=>h) z k cb
    (fun x hx y hy=>no x (ci hx) y (ci hy))
  have d:=count (ordinary ss) fit (List.filter_sublist.nodup nd) bi (z+k) (hi-z-k) (by
    intro v hv
    have a:v∈ss ∧ ¬v<low:=by simpa [bb] using hv
    have b:=bounds v a.1;dsimp [k];omega)
    (fun x hx y hy=>no x (bi hx) y (bi hy))
  have p:=wheel nd (z:=z) (w:=hi-z) g0 (by omega) pos fit (fun v hv=>by have e:=bounds v hv;omega) no
  change core.length≤_ at c
  change bb.length≤_ at d
  change ss.length≤min (band a b (hi-z)) (loss+cost (fun t=>(t+1)/2) a b k+cost (fun t=>t) a b (hi-z-k))
  change core.length≤cost (fun t=>(t+1)/2) a b k at c
  change bb.length≤cost (fun t=>t) a b (hi-z-k) at d
  exact Nat.le_min.mpr ⟨p,by omega⟩
end TargetSums.FreeGrid.Grid.ShapeCounts
namespace TargetSums.FreeGrid.Grid.ShapePlan
open PackedPairs ShortEdges MatchingStock ShapeCounts ClusterPacking
def endAt (t z r:Nat):=max z (min r t)
def region (low loss a b z r t limit:Nat):Nat:=
  let cut:=endAt t z r
  min limit (pairCount low loss a b z cut+localCount low loss cut r)
def Shape (T E F:Nat) (xs:List Nat):Prop:=
  (IntervalCharge.below T xs).length≤F ∧ (xs.filter (fun v=>!decide (v<T))).length≤120-E
theorem one {all xs:List Nat} {low loss a b z r t limit:Nat}
    (nd:xs.Nodup) (inc:xs⊆all) (pr:Prefix low loss all) (l0:12≤z) (zr:z≤r) (endR:r≤372)
    (pos:0<b) (fit:b≤a+1) (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤limit)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→b≤y-x→y-x≤a+1→False):
    xs.length≤region low loss a b z r t limit:=by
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
  have left:=pairsCount (ss:=aa) (List.filter_sublist.nodup nd) (fun _ h=>inc (asi h)) pr l0 l pos fit aB
    (fun x hx y hy=>no x (asi hx) (aT x hx) y (asi hy) (aT y hy))
  have right:=ordinaryCount (ss:=bb) (List.filter_sublist.nodup nd) (fun _ h=>inc (bsi h)) pr (z:=cut) (hi:=r) (by
    intro v hv
    have e:v∈xs ∧ ¬v<cut:=by simpa [bb] using hv
    exact ⟨by omega,(geo v e.1).2⟩)
  change aa.length≤pairCount low loss a b z cut at left
  change bb.length≤localCount low loss cut r at right
  change xs.length≤min limit (pairCount low loss a b z cut+localCount low loss cut r)
  exact Nat.le_min.mpr ⟨size,by omega⟩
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
def credit (low loss T E F:Nat) (q:SiteCharges.Profile):=IntervalCharge.total (cap low loss T E F) q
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
theorem wallet {xs:List Nat} {low loss T E F:Nat} (nd:xs.Nodup) (geo:∀v∈xs,12≤v ∧ v<372)
    (sh:Shape T E F xs) (pr:Prefix low loss xs) (q:SiteCharges.Profile):
    SiteCharges.mass q xs≤credit low loss T E F q:=
  IntervalCharge.bound _ (count nd geo sh pr) q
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
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def cut (x z r:Nat):=max z (min x r)
def region (low a b z r t lim:Nat):Nat:=
  min (ShapePlan.region low 1 a b z r t lim)
      (ShapePlan.region low 1 a b z (cut b z r) t lim+
       ShapePlan.region low 1 a b (cut (a+2) z r) r t lim)
def bound (units:Bool) (low T E F a b u:Nat):Nat:=
  min (ClusterPairs.cap units low a b u)
      (min (region low a b 12 372 (12+u) 360)
           (region low a b 12 T (12+u) F + region low a b T 372 (12+u) (120-E)))
theorem one {all xs:List Nat} {low a b z r t lim:Nat}
    (nd:xs.Nodup) (inc:xs⊆all) (pr:Prefix low 1 all) (l0:12≤z) (zr:z≤r) (r1:r≤372)
    (pos:0<b) (fit:b≤a+1) (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤lim)
    (hole:∀v∈xs,b≤v→v≤a+1→False)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→b≤y-x→y-x≤a+1→False):
    xs.length≤region low a b z r t lim:=by
  have full:=ShapePlan.one nd inc pr l0 zr r1 pos fit geo size no
  let aa:=IntervalCharge.below b xs
  let bb:=xs.filter (fun v=>!decide (v<b))
  have tot:aa.length+bb.length=xs.length:=split xs b
  have asi:aa⊆xs:=List.filter_sublist.subset
  have bsi:bb⊆xs:=List.filter_sublist.subset
  have al:z≤cut b z r:=Nat.le_max_left ..
  have ar:cut b z r≤r:=by dsimp [cut];omega
  have bl:z≤cut (a+2) z r:=Nat.le_max_left ..
  have br:cut (a+2) z r≤r:=by dsimp [cut];omega
  have left:=ShapePlan.one (List.filter_sublist.nodup nd) (fun v h=>inc (asi h)) pr l0 al
      (Nat.le_trans ar r1) pos fit (fun v hv=>show z≤v ∧ v<cut b z r from by
        have e:=geo v (asi hv);have s:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from hv)).2
        dsimp [cut];omega) (show aa.length≤lim by omega) (fun x hx xt y hy yt=>no x (asi hx) xt y (asi hy) yt)
  have right:=ShapePlan.one (List.filter_sublist.nodup nd) (fun v h=>inc (bsi h)) pr (Nat.le_trans l0 bl) br r1
      pos fit (fun v hv=>show cut (a+2) z r≤v ∧ v<r from by
        have e:=geo v (bsi hv);have s:v∈xs ∧ ¬v<b:=by simpa [bb] using hv
        have d:a+2≤v:=Nat.lt_of_not_ge (hole v (bsi hv) (by omega))
        exact ⟨Nat.max_le.mpr ⟨e.1,Nat.le_trans (Nat.min_le_left ..) d⟩,e.2⟩) (show bb.length≤lim by omega) (fun x hx xt y hy yt=>no x (bsi hx) xt y (bsi hy) yt)
  change aa.length≤ShapePlan.region low 1 a b z (cut b z r) t lim at left
  change bb.length≤ShapePlan.region low 1 a b (cut (a+2) z r) r t lim at right
  exact Nat.le_min.mpr ⟨full,by omega⟩
theorem pick {all xs:List Nat} {ok:Nat→Prop} {units:Bool} {low T E F a b u:Nat}
    (fr:Frame ok 1 xs) (inc:xs⊆all) (geo:∀v∈all,12≤v ∧ v<372) (kind:units=true→∀v∈all,v%3≠0)
    (l0:12≤low) (s0:12≤T) (s1:T≤372) (sh:ShapePlan.Shape T E F all)
    (none:¬Has 2 (IntervalCharge.below low all)) (pos:0<b) (fit:b≤a+1)
    (many:bound units low T E F a b u<xs.length):
    (∃v∈xs,b≤v ∧ v≤a+1) ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+1*g ∧ b≤g ∧ g≤a+1 ∧ x+1*b<W+u:=by
  by_cases single:∃v∈xs,b≤v ∧ v≤a+1
  · exact Or.inl single
  right
  by_cases short:ClusterPairs.cap units low a b u<xs.length
  · exact ClusterPairs.pick fr inc geo kind l0 (fun h=>none (MatchingStock.two h)) pos fit short
  let hit:=∃x∈xs,x<12+u ∧ ∃y∈xs,y<12+u ∧ b≤y-x ∧ y-x≤a+1
  by_cases yes:hit
  · obtain ⟨x,hx,xt,y,hy,yt,lb,ub⟩:=yes
    have rm:y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr hy
    exact ⟨x,y,y-x,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase rm).cons x),by omega,lb,ub,by change x+1*b<12+u;omega⟩
  have hole (v) (hv:v∈xs) (lo:b≤v) (hi:v≤a+1):False:=single ⟨v,hv,lo,hi⟩
  have no (x) (hx:x∈xs) (xt:x<12+u) (y) (hy:y∈xs) (yt:y<12+u) (lb:b≤y-x) (ub:y-x≤a+1):False:=
    yes ⟨x,hx,xt,y,hy,yt,lb,ub⟩
  have limited:xs.length≤360:=ClusterPacking.ordinary xs xs fr.nodup (fun _ h=>h) 12 360 (fun v hv=>geo v (inc hv))
  have full:=one fr.nodup inc (MatchingStock.of_few none) (Nat.le_refl 12) (by decide) (Nat.le_refl 372)
      pos fit (fun v hv=>geo v (inc hv)) limited hole no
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
  have left:=one an (fun v h=>inc (asi h)) (MatchingStock.of_few none) (Nat.le_refl 12) s0 s1 pos fit
    (fun v hv=>⟨(geo v (inc (asi hv))).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩) ac
    (fun v hv=>hole v (asi hv)) (fun x hx xt y hy yt=>no x (asi hx) xt y (asi hy) yt)
  have right:=one bn (fun v h=>inc (bsi h)) (MatchingStock.of_few none) s0 s1 (Nat.le_refl 372) pos fit
    (fun v hv=>by
      have e:v∈xs ∧ ¬v<T:=by simpa [bb] using hv
      exact ⟨by omega,(geo v (inc (bsi hv))).2⟩) bc
    (fun v hv=>hole v (bsi hv)) (fun x hx xt y hy yt=>no x (bsi hx) xt y (bsi hy) yt)
  exact False.elim (by unfold bound at many;omega)
end TargetSums.FreeGrid.Grid.SinglePlan
namespace TargetSums.FreeGrid.Grid.SingleRoute
open PackedPairs
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def valid (cap:Nat→Nat→Nat→Nat):List (Nat×Nat)→Nat→Nat→Bool
  | [],_,_=>true
  | (b,u)::tail,a,count=>decide (0<b ∧ b≤a+1 ∧ u≤360 ∧ cap a b u<count) &&
      valid cap tail (a+b) (count-2)
theorem add_single {ok:Nat→Prop} {ys:List Nat} {y base d a b g:Nat}
    (nd:(y::ys).Nodup) (good:ok y) (value:y=d*g) (enough:b≤g) (close:g≤a+1)
    (prev:Prog ok (y::ys) base d a):Prog ok ys base d (a+b):=by
  intro j le
  have legal:∀v∈[y],ok v:=by simpa using good
  by_cases h:j≤a
  · simpa using add_selected (prev j h) (p:=[y]) nd (List.nil_sublist _) legal
  · have gj:g≤j:=by omega
    have room:j-g≤a:=by omega
    have used:=add_selected (prev (j-g) room) (p:=[y]) nd (List.Sublist.refl [y]) legal
    have eq:d*(j-g)+d*g=d*j:=by rw [←Nat.mul_add,Nat.sub_add_cancel gj]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at used
    exact (show base+d*(j-g)+y=base+d*j by omega) ▸ used
theorem accounted {ok:Nat→Prop} {all:List Nat} (d:Nat) (cap:Nat→Nat→Nat→Nat)
    (pick:∀{xs:List Nat} {a b u:Nat},Frame ok 1 xs→xs⊆all→0<b→b≤a+1→u≤360→cap a b u<xs.length→
      (∃y∈xs,∃g,y=d*g ∧ b≤g ∧ g≤a+1) ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+d*g ∧ b≤g ∧ g≤a+1 ∧ x+d*b<W+u)
    (route:List (Nat×Nat)) (a count:Nat) {base:Nat} {xs:List Nat}
    (check:valid cap route a count=true) (frame:Frame ok 1 xs) (inside:xs⊆all) (room:count≤xs.length)
    (pg:Prog ok xs base d a):
    ∃ys top,Frame ok 1 ys ∧ ys⊆xs ∧ xs.length≤ys.length+2*route.length ∧ base≤top ∧
      top≤base+tripCost d route ∧ (∀q,4*top+SiteCharges.mass q ys≤4*base+SiteCharges.fees q d route+SiteCharges.mass q xs) ∧
      Prog ok ys top d (endWidth route a) ∧ ∃ paid : List Nat,
        base+paid.sum=top ∧ (paid++ys).Nodup ∧ paid++ys⊆xs ∧ xs.length=ys.length+route.length+paid.length:=by
  induction route generalizing a count base xs with
  | nil=>exact ⟨xs,base,frame,fun _ h=>h,by simp,by omega,by simp [tripCost],by intro q;simp [SiteCharges.fees],pg,[],by simp,by simpa using frame.nodup,by simp,by simp⟩
  | cons step route ih=>
    obtain ⟨b,u⟩:=step
    obtain ⟨test,more⟩:=Bool.and_eq_true_iff.mp check
    obtain ⟨bp,fit,span,large⟩:=of_decide_eq_true test
    rcases pick frame inside bp fit span (Nat.lt_of_lt_of_le large room) with ⟨y,hy,g,eq,lb,ub⟩|⟨x,y,g,rest,pm,eq,lb,ub,price⟩
    · let rest:=xs.erase y
      have sub:rest⊆xs:=fun _ h=>List.mem_of_mem_erase h
      have pm:xs.Perm (y::rest):=List.perm_cons_erase hy
      have len:=pm.length_eq
      have unique:=pm.nodup_iff.mp frame.nodup
      have fr:=frame.restrict sub (List.nodup_cons.mp unique).2
      have pr:=add_single (b:=b) unique (frame.good y hy) eq lb ub (fun i h=>made_perm pm (pg i h))
      simp only [List.length_cons] at len
      obtain ⟨ys,top,ff,ss,sz,lo,hi,bill,reach,paid,weight,clean,source,accounting⟩:=ih (a+b) (count-2) more fr (fun _ h=>inside (sub h)) (by omega) pr
      simp only [List.length_cons,tripCost,SiteCharges.fees]
      have total:xs.length=ys.length+(route.length+1)+paid.length:=by omega
      refine ⟨ys,top,ff,fun _ h=>sub (ss h),by omega,lo,by omega,?_,reach,
        paid,weight,clean,fun _ h=>sub (source h),total⟩
      intro q
      have cash:=bill q
      have m:=SiteCharges.perm_mass q pm
      change SiteCharges.mass q xs=SiteCharges.value q y+SiteCharges.mass q rest at m
      omega
    · have len:=pm.length_eq
      simp only [List.length_cons] at len
      have sx:=pm.symm.subset (List.mem_cons_self (a:=x) (l:=y::rest))
      have sy:=pm.symm.subset (show y∈x::y::rest by simp)
      have sub:rest⊆xs:=fun z hz=>pm.symm.subset (by simp [hz])
      have fr:=frame.restrict sub (List.nodup_cons.mp (List.nodup_cons.mp (pm.nodup_iff.mp frame.nodup)).2).2
      have pr:=grow_pair pm frame.nodup (frame.good x sx) (frame.good y sy) eq ub pg
      obtain ⟨ys,top,ff,ss,sz,lo,hi,bill,reach,paid,weight,clean,source,accounting⟩:=ih (a+b) (count-2) more fr (fun _ h=>inside (sub h))
          (by omega) (base:=base+x) (fun i h=>pr i (by omega))
      have lower:=frame.bound x sx
      simp only [Nat.mul_one] at lower
      simp only [List.length_cons,tripCost,SiteCharges.fees]
      have clean0:=List.nodup_cons.mp (pm.nodup_iff.mp frame.nodup)
      have fresh : x∉paid++ys := fun h => clean0.1 (List.mem_cons_of_mem y (source h))
      have trace : (x::paid)++ys⊆xs := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | mem
        · exact sx
        · exact sub (source mem)
      refine ⟨ys,top,ff,fun _ h=>sub (ss h),by omega,by omega,by omega,?_,reach,x::paid,
        by simp only [List.sum_cons]; omega,List.nodup_cons.mpr ⟨fresh,clean⟩,trace,
        by simp only [List.length_cons]; omega⟩
      intro q
      have cash:=bill q
      have m:=SiteCharges.perm_mass q pm
      change SiteCharges.mass q xs=SiteCharges.value q x+(SiteCharges.value q y+SiteCharges.mass q rest) at m
      have order:x+d*b≤y:=by have h:=Nat.mul_le_mul_left d lb;omega
      have charge:=SiteCharges.bound_pair q (gap:=d*b) lower.1 (show x≤W+u-d*b-1 by omega) order
      omega
end TargetSums.FreeGrid.Grid.SingleRoute
namespace TargetSums.FreeGrid.BankEndpoint
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile value mass window ranked)
open RankedEndpoint (upperSum ranked_sum)
def paid (limit b1 b2:Nat) (q1 q2:Profile) (v m k:Nat):Nat:=
  min limit (min ((b1-window q1 v (m-k+1))/4) ((b2-window q2 v (m-k+1))/4))
def initial (j v:Nat):Nat:=if j=2 then v else RankedEndpoint.upperSum v j
def Ready (M w a l lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  CardinalityJoin.pick M z m=2→∀v:Fin M,z+m<v.val→v.val+(m-2)<M→
    let U:=min (M-1) (2*v.val-z-3)
    Grid.DenseWindowPairs.ready v.val U (U+1-v.val-(m-1)) lo hi
instance (M w a l lo hi:Nat):Decidable (Ready M w a l lo hi):=by unfold Ready;infer_instance
def Stop (M w a l limit b1 b2:Nat) (q1 q2:Profile) (lo hi:Nat):Prop:=∀u:Fin (l+1),
  let z:=a+u.val*w
  let m:=l-u.val
  let k:=CardinalityJoin.pick M z m
  M≤z+m+1 ∨ M≤2*z+m+2 ∧ 0<k ∧ 2*k≤m ∧ M≤z+m+1+k*(m-1-k) ∧
    hi≤z+(m-k)*(z+2)+ramp k (m-k) ∧ ∀v:Fin M,z+k+1≤v.val→v.val+(m-k)<M→
    paid limit b1 b2 q1 q2 v.val m k+initial k v.val≤lo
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
    (checks:Stop M w a l limit b1 b2 q1 q2 lo hi) (table:Ready M w a l lo hi) (cheap:top≤limit) (loTop:top≤lo)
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
          have ready:Grid.DenseWindowPairs.ready v U (U+1-v-(m-1)) lo hi:=
            rules pair ⟨v,vM⟩ (by change z+m<v;omega) (by change v+(m-2)<M;omega)
          have stockBounds (b:Nat) (hb:b∈xs):v≤b ∧ b≤U:=by
            obtain ⟨i,less,eq⟩:=List.getElem_of_mem hb
            have length:i+1<m:=by dsimp [m];omega
            have which:f (i+1)=b:=by
              rw [get (i+1) length]
              simpa using eq
            have e:=small (i+1) (by omega) length
            rw [which,←vEq] at e
            exact e
          obtain ⟨sel,ds,mem,sm⟩:=Grid.DenseWindowPairs.direct ready lower high xs (List.nodup_cons.mp un).2 stockBounds (by dsimp [m];omega)
          exact ⟨sel,ds,fun b hb=>⟨(good b (List.mem_cons_of_mem _ (mem hb))).1,by simp⟩,sm⟩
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
end TargetSums.FreeGrid.BankEndpoint

namespace TargetSums.FreeGrid.BankEndpoint.ReadyIntervals
open Grid.DenseWindowPairs

def cap (M z v : Nat) := min (M-1) (2*v-z-3)
def holes (M z m v : Nat) := cap M z v + 1 - v - (m-1)
def lowPrice (M z m v k : Nat) := 2*v + 2*(holes M z m v + k + k/2)
def highPrice (M z m v k : Nat) := 2*cap M z v - 2*(holes M z m v + k + k/2)

private theorem monotone {a b : Nat} (ab : a ≤ b) (M z m k : Nat) :
    lowPrice M z m a k ≤ lowPrice M z m b k ∧ highPrice M z m a k ≤ highPrice M z m b k := by
  have hc : cap M z a ≤ cap M z b := by unfold cap; omega
  unfold lowPrice highPrice holes
  omega

def covers (M z m lo hi stop : Nat) : Nat → List (Nat × Nat) → Bool
  | first, [] => decide (stop ≤ first)
  | first, (last,k)::rest =>
      decide (first ≤ last ∧ 0 < k ∧ k < 16 ∧ k*lowPrice M z m last k ≤ lo ∧
        hi < k*highPrice M z m first k) && covers M z m lo hi stop (last+1) rest

private theorem ready_of_covers {M z m lo hi first stop v : Nat} {plan : List (Nat × Nat)}
    (yes : covers M z m lo hi stop first plan = true) (low : first ≤ v) (high : v < stop) :
    ready v (cap M z v) (holes M z m v) lo hi := by
  induction plan generalizing first with
  | nil => simp [covers] at yes; omega
  | cons pair rest ih =>
    obtain ⟨last,k⟩ := pair
    obtain ⟨ok,next⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨_,positive,fits,left,right⟩ := of_decide_eq_true ok
    by_cases inside : v ≤ last
    · refine ⟨⟨k,fits⟩,positive,?_,?_⟩
      · exact Nat.le_trans (Nat.mul_le_mul_left k (monotone inside M z m k).1) left
      · exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_left k (monotone low M z m k).2)
    · exact ih next (by omega)

theorem from_plans (M w a l lo hi : Nat) (plans : List (List (Nat × Nat)))
    (yes : (List.range (l+1)).all (fun u =>
      let z := a+u*w
      let m := l-u
      covers M z m lo hi (M-(m-2)) (z+m+1) (plans[u]?.getD [])) = true) :
    Ready M w a l lo hi := by
  intro u
  dsimp only
  intro _ v first last
  have proof := List.all_eq_true.mp yes u.val (List.mem_range.mpr u.isLt)
  apply ready_of_covers proof
  · omega
  · omega

end TargetSums.FreeGrid.BankEndpoint.ReadyIntervals


namespace TargetSums.FreeGrid.BankEndpoint.StopIntervals
open PackedPairs Sliding Grid
open Grid.SiteCharges (Profile window)

private theorem window_mono (q : Profile) {a b : Nat} (ab : a ≤ b) (n : Nat) :
    window q a n ≤ window q b n := by
  induction q with
  | nil => exact Nat.zero_le _
  | cons term rest ih =>
    obtain ⟨t, w⟩ := term
    change w * min n (a+n-t) + window rest a n ≤ w * min n (b+n-t) + window rest b n
    exact Nat.add_le_add (Nat.mul_le_mul_left w (by omega)) ih

private theorem paid_anti (limit b1 b2 : Nat) (q1 q2 : Profile) {a b : Nat} (ab : a ≤ b) (m k : Nat) :
    paid limit b1 b2 q1 q2 b m k ≤ paid limit b1 b2 q1 q2 a m k := by
  have wa := window_mono q1 ab (m-k+1)
  have wb := window_mono q2 ab (m-k+1)
  unfold paid
  omega

private theorem block_mono (f g : Nat → Nat) (pointwise : ∀ i, f i ≤ g i) (s k : Nat) :
    (block f s k).sum ≤ (block g s k).sum := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.add_le_add (pointwise s) (ih (s+1))

private theorem start_mono (k : Nat) {a b : Nat} (ab : a ≤ b) :
    initial k a ≤ initial k b := by
  unfold initial
  split
  · exact ab
  · apply block_mono
    intro i
    omega

-- If the price at the first site is fixed, invert the sum of the last k sites.
private def finalSite (k stop balance : Nat) : Nat :=
  min (stop-1) (if k=2 then balance else (balance+k*(k-1)/2)/k)

def covers (cost start : Nat → Nat) (bound stop k : Nat) : Nat → Nat → Bool
  | 0, first => decide (stop ≤ first)
  | fuel+1, first =>
      if stop ≤ first then true else
        let price := cost first
        let last := finalSite k stop (bound-price)
        decide (first ≤ last ∧ price+start last ≤ bound) &&
          covers cost start bound stop k fuel (last+1)

private theorem covers_sound {cost start : Nat → Nat} (down : ∀ {a b}, a ≤ b → cost b ≤ cost a)
    (up : ∀ {a b}, a ≤ b → start a ≤ start b) {bound stop k fuel first v : Nat}
    (yes : covers cost start bound stop k fuel first = true) (lo : first ≤ v) (hi : v < stop) :
    cost v + start v ≤ bound := by
  induction fuel generalizing first with
  | zero =>
    have exhausted := of_decide_eq_true yes
    omega
  | succ fuel ih =>
    have active : ¬stop ≤ first := by omega
    simp only [covers,if_neg active,Bool.and_eq_true] at yes
    obtain ⟨step,more⟩ := yes
    obtain ⟨_,budget⟩ := of_decide_eq_true step
    by_cases inside : v ≤ finalSite k stop (bound-cost first)
    · exact Nat.le_trans (Nat.add_le_add (down lo) (up inside)) budget
    · exact ih more (by omega)

def checkRow (M w a l limit b1 b2 : Nat) (q1 q2 : Profile) (lo hi u : Nat) : Bool :=
  let z := a+u*w
  let m := l-u
  if M ≤ z+m+1 then true else
    let k := CardinalityJoin.pick M z m
    decide (M ≤ 2*z+m+2 ∧ 0 < k ∧ 2*k ≤ m ∧ M ≤ z+m+1+k*(m-1-k) ∧
      hi ≤ z+(m-k)*(z+2)+ramp k (m-k)) &&
      covers (fun v => paid limit b1 b2 q1 q2 v m k) (fun v => initial k v)
        lo (M-(m-k)) k M (z+k+1)

theorem from_prices (M w a l limit b1 b2 : Nat) (q1 q2 : Profile) (lo hi : Nat)
    (yes : (List.range (l+1)).all (fun u => checkRow M w a l limit b1 b2 q1 q2 lo hi u) = true) :
    Stop M w a l limit b1 b2 q1 q2 lo hi := by
  intro u
  have row := List.all_eq_true.mp yes u.val (List.mem_range.mpr u.isLt)
  let z := a+u.val*w
  let m := l-u.val
  let k := CardinalityJoin.pick M z m
  by_cases short : M ≤ z+m+1
  · exact Or.inl short
  right
  change M ≤ 2*z+m+2 ∧ 0 < k ∧ 2*k ≤ m ∧ M ≤ z+m+1+k*(m-1-k) ∧
    hi ≤ z+(m-k)*(z+2)+ramp k (m-k) ∧ _
  have active : ¬M ≤ a+u.val*w+(l-u.val)+1 := short
  simp only [checkRow, if_neg active] at row
  obtain ⟨facts, passed⟩ := Bool.and_eq_true_iff.mp row
  obtain ⟨bound, pos, half, touch, last⟩ := of_decide_eq_true facts
  refine ⟨bound,pos,half,touch,last,?_⟩
  intro v first tail
  change v.val+(m-k) < M at tail
  have inside : v.val < M-(m-k) := by omega
  exact covers_sound (fun h => paid_anti limit b1 b2 q1 q2 h m k)
    (fun h => start_mono k h) passed first inside

end TargetSums.FreeGrid.BankEndpoint.StopIntervals


namespace TargetSums.FreeGrid.BankEndpoint.TargetWindows
open Grid SiteCharges
abbrev Plan := List (List (Nat × Nat))

private def valid (M w a l lo hi : Nat) (plan : Plan) := (List.range (l+1)).all (fun u =>
  let z := a+u*w
  let m := l-u
  ReadyIntervals.covers M z m lo hi (M-(m-2)) (z+m+1) (plan[u]?.getD []))

def certificate (M w a l high : Nat) : Nat → List (Nat × Plan) → Bool
  | first, [] => decide (high < first)
  | first, (last,plan)::tail =>
    decide (first ≤ last) && valid M w a l first last plan &&
      certificate M w a l high (last+1) tail

theorem pointwise {M w a l first high : Nat} {spans : List (Nat × Plan)}
    (verified : certificate M w a l high first spans = true) (n : Nat)
    (lo : first ≤ n) (hi : n ≤ high) : Ready M w a l n n := by
  induction spans generalizing first with
  | nil =>
    have h := of_decide_eq_true verified
    omega
  | cons pair tail ih =>
    obtain ⟨last,plan⟩ := pair
    simp only [certificate,Bool.and_eq_true] at verified
    by_cases inside : n ≤ last
    · have table := ReadyIntervals.from_plans M w a l first last plan verified.1.2
      intro u
      dsimp only
      intro eq v small stop
      obtain ⟨k,positive,left,right⟩ := table u eq v small stop
      exact ⟨k,positive,Nat.le_trans left lo,Nat.lt_of_le_of_lt inside right⟩
    · exact ih verified.2 (by omega)

theorem stop_at {M w a l lim b1 b2 first last n : Nat} {q1 q2 : Profile}
    (s : Stop M w a l lim b1 b2 q1 q2 first last) (lo : first ≤ n) (hi : n ≤ last) :
    Stop M w a l lim b1 b2 q1 q2 n n := by
  intro u
  rcases s u with done | ⟨g,p,h,t,capacity,wallet⟩
  · exact Or.inl done
  · exact Or.inr ⟨g,p,h,t,Nat.le_trans hi capacity,fun v l r => Nat.le_trans (wallet v l r) lo⟩

end TargetSums.FreeGrid.BankEndpoint.TargetWindows


namespace TargetSums.FreeGrid.Grid.WideStock
open PackedPairs

private theorem cheap_sum (xs : List Nat) (cheap : ∀ x ∈ xs, x < 28) :
    xs.sum ≤ 27 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := cheap x List.mem_cons_self
    have tail := ih (fun y h => cheap y (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem select {xs paid : List Nat} {l spare : Nat} (nd : (paid++xs).Nodup)
    (low : ∀ v ∈ paid++xs, 12 ≤ v) (room : l+spare ≤ xs.length)
    (many : 87 ≤ l) (total : 103 ≤ paid.length+l+spare) (few : spare ≤ 14) :
    ∃ stock rest : List Nat, xs.Perm (stock++rest) ∧ stock.length=l ∧ 6111 ≤ paid.sum+stock.sum := by
  let high := xs.filter (fun x => decide (28 ≤ x))
  let small := xs.filter (fun x => !decide (28 ≤ x))
  let ys := high++small
  have order : ys.Perm xs := List.filter_append_perm _ xs
  let stock := ys.take l
  let rest := ys.drop l
  have eq : stock++rest=ys := List.take_append_drop .. 
  have perm : xs.Perm (stock++rest) := eq ▸ order.symm
  have stockLen : stock.length=l := by
    change (ys.take l).length=l
    rw [List.length_take,Nat.min_eq_left (by have := order.length_eq; omega)]
  refine ⟨stock,rest,perm,stockLen,?_⟩
  have allPerm : (paid++xs).Perm ((paid++stock)++rest) := by
    simpa only [List.append_assoc] using perm.append_left paid
  have allClean := allPerm.nodup_iff.mp nd
  by_cases enough : l ≤ high.length
  · have clean : stock.Nodup := (List.nodup_append.mp (List.nodup_append.mp allClean).1).2.1
    have floor (v) (hv : v∈stock) : 28 ≤ v := by
      change v∈(high++small).take l at hv
      rw [List.take_append_of_le_length enough] at hv
      exact of_decide_eq_true (List.mem_filter.mp (List.take_sublist _ _ |>.subset hv)).2
    have bound := distinct_weight clean floor
    have tri := triangle_mono (show 87 ≤ stock.length by omega)
    change 3741 ≤ triangle stock.length at tri
    omega
  · let holes := rest.take spare
    have available : spare ≤ rest.length := by
      have := perm.length_eq
      rw [List.length_append] at this
      omega
    have num : holes.length=spare := by simp [holes,List.length_take,Nat.min_eq_left available]
    have part : (paid++stock++holes).Sublist (paid++stock++rest) :=
      (List.take_sublist _ _).append_left _
    have bound := distinct_weight (part.nodup allClean)
      (fun x hx => low x (allPerm.symm.subset (part.subset hx)))
    have tri := triangle_mono (show 103 ≤ (paid++stock++holes).length by
      simp only [List.length_append]; omega)
    change 5253 ≤ triangle (paid++stock++holes).length at tri
    have cheap := cheap_sum holes (by
      intro v hv
      have h : v∈rest := (List.take_sublist _ _).subset hv
      change v∈(high++small).drop l at h
      rw [List.drop_append, List.drop_eq_nil_iff.mpr (by omega : high.length ≤ l), List.nil_append] at h
      have inside : v∈small := (List.drop_sublist _ _).subset h
      have rent := (List.mem_filter.mp inside).2
      simpa using rent)
    simp only [List.length_append,List.sum_append] at bound tri
    omega

end TargetSums.FreeGrid.Grid.WideStock

namespace TargetSums.FreeGrid.Grid.SingleBank
open PackedPairs Nine
open SiteCharges (Profile)
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def remaining [Policy] (steps:Nat):=H-4-2*steps
def Route [Policy] (units:Bool) (low T E F:Nat) (pay:Profile→Nat) (r:List (Nat×Nat))
    (q0 q1 q2:Profile) (limit b1 b2 lo hi:Nat):Prop:=
  SingleRoute.valid (SinglePlan.bound units low T E F) r 2 (H-4)=true ∧
  (119≤H ∧ r.length≤14 ∧ 87≤remaining r.length ∧ hi≤6111) ∧
  limit≤lo ∧ pay q0+SiteCharges.fees q0 1 r≤4*limit+3 ∧
  pay q1+SiteCharges.fees q1 1 r≤b1 ∧ pay q2+SiteCharges.fees q2 1 r≤b2 ∧
  BankEndpoint.Stop M W (endWidth r 2) (remaining r.length) limit b1 b2 q1 q2 lo hi
theorem by_route [Policy] {units:Bool} {all:List Nat} {low T E F:Nat}
    (geo:∀v∈all,12≤v ∧ v<372) (kind:units=true→∀v∈all,v%3≠0)
    (spl:12≤T) (sph:T≤372) (shape:ShapePlan.Shape T E F all) (l0:12≤low)
    (no:¬MatchingStock.Has 2 (IntervalCharge.below low all))
    {lo hi n:Nat} (lower:lo≤n) (upper:n≤hi) (sched:List (Nat×Nat)) {q0 q1 q2:Profile} {limit b1 b2:Nat}
    {pay:Profile→Nat} (route:Route units low T E F pay sched q0 q1 q2 limit b1 b2 lo hi)
    (table:∀ target : Nat, lo≤target → target≤hi → BankEndpoint.Ready M W (endWidth sched 2) (remaining sched.length) target target)
    (start:MatchingStarts.Starts 2 (fun x=>x∈all) pay):Made (fun x=>x∈all) [] n:=by
  obtain ⟨pool,init,base,frame,slots,pg,ilen,isum,idup,ibounds,charged⟩:=start
  obtain ⟨yes,high,cheap,cost0,cost1,cost2,stop⟩:=route
  let l:=remaining sched.length
  let a:=endWidth sched 2
  have choice {xs:List Nat} {a b u:Nat} (fr:Frame (fun x=>x∈all) 1 xs) (inside:xs⊆all) (pos:0<b)
      (fit:b≤a+1) (cap:u≤360) (enough:SinglePlan.bound units low T E F a b u<xs.length):
      (∃y∈xs,∃g,y=1*g ∧ b≤g ∧ g≤a+1) ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+1*g ∧ b≤g ∧ g≤a+1 ∧ x+1*b<W+u:=by
    rcases SinglePlan.pick fr inside geo kind l0 spl sph shape no pos fit enough with ⟨y,hy,bg,ga⟩|pair
    · exact Or.inl ⟨y,hy,y,by omega,bg,ga⟩
    · exact Or.inr pair
  obtain ⟨ys,top,fy,sub,sz,le,_,account,progress,paid,paidWeight,paidClean,paidSub,paidCount⟩:=
    SingleRoute.accounted 1 (SinglePlan.bound units low T E F) (@choice) sched 2 (H-4) yes frame
      (fun v h=>frame.good v h) slots pg
  change H-4≤pool.length at slots
  obtain ⟨people,steps,minStock,topLimit⟩ := high
  have numPaid : paid.length≤sched.length := by omega
  let spare := sched.length-paid.length
  have room0 : l+spare≤ys.length := by dsimp [l,remaining,spare]; omega
  have enough : 103≤(init++paid).length+l+spare := by
    simp only [List.length_append,ilen]
    dsimp [l,remaining,spare]
    omega
  have clean : ((init++paid)++ys).Nodup := by
    rw [List.append_assoc]
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp idup).1,paidClean,
      fun x hx y hy same => (List.nodup_append.mp idup).2.2 x hx y (paidSub hy) same⟩
  have lowerAll (x) (hx:x∈(init++paid)++ys) : 12≤x := by
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with first | later
    · exact (ibounds x (List.mem_append_left _ first)).1
    · exact (ibounds x (List.mem_append_right _ (paidSub later))).1
  obtain ⟨stock,rest,ordered,length,massive⟩ := WideStock.select clean lowerAll room0 minStock enough
    (show spare≤14 by dsimp [spare]; omega)
  have stockSub : stock⊆ys := fun _ h=>ordered.symm.subset (List.mem_append_left _ h)
  have stockClean := (List.nodup_append.mp (ordered.nodup_iff.mp fy.nodup)).1
  have prog:Prog (fun x=>x∈all) stock top 1 a:=by
    intro i hi
    obtain ⟨xs,un,m,tot⟩:=progress i hi
    exact ⟨xs,un,fun x hx=>⟨(m x hx).1,fun h=>(m x hx).2 (stockSub h)⟩,tot⟩
  have valid (x:Nat) (hx:x∈stock):x∈all ∧ W≤x ∧ x<M:=by
    have h:=fy.bound x (stockSub hx)
    exact ⟨fy.good x (stockSub hx),by simpa using h⟩
  have rate (q:Profile):4*top+SiteCharges.mass q stock≤pay q+SiteCharges.fees q 1 sched:=by
    have left:=account q
    have init:=charged q
    have subcost := SiteCharges.mass_sub q (List.sublist_append_left stock rest)
    have reordered := SiteCharges.perm_mass q ordered
    omega
  have estimate:=rate q0
  have up:top≤limit:=by omega
  have concrete := BankEndpoint.TargetWindows.stop_at stop lower upper
  rw [List.sum_append,isum] at massive
  exact BankEndpoint.finish concrete (table n lower upper) up (Nat.le_trans (Nat.le_trans up cheap) lower)
    (Nat.le_refl n) (Nat.le_refl n) stock length stockClean
    (Nat.le_trans (rate q1) cost1) (Nat.le_trans (rate q2) cost2) valid (by change n≤top+a+stock.sum;omega) prog
theorem use_row [Policy] {units:Bool} {n low T E F up lo hi b1 b2 lim:Nat} {q0 q1 q2:Profile}
    (left:lo≤n) (right:n≤hi) (all:List Nat) (nd:all.Nodup) (many:H≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (per:∀v∈all,permitted W v) (l0:12≤low)
    (spl:12≤T) (sph:T≤372) (shape:ShapePlan.Shape T E F all)
    (before:¬MatchingStock.Has 2 (IntervalCharge.below low all))
    (kind:units=true→∀v∈all,v%3≠0) (after:MatchingStock.Has 2 (IntervalCharge.below up all))
    (credit:Profile→Nat) (wallet:∀q,SiteCharges.mass q all≤credit q)
    (route:List (Nat×Nat)) (rules:Route units low T E F (MatchingStarts.pay 2 (up-2) credit) route q0 q1 q2 lim b1 b2 lo hi)
    (table:∀ target : Nat, lo≤target → target≤hi → BankEndpoint.Ready M W (endWidth route 2) (remaining route.length) target target):Made (fun x=>x∈all) [] n:=by
  have bounds (v) (hv:v∈all):12≤v ∧ v<372 ∧ permitted W v:=⟨(geo v hv).1,(geo v hv).2,per v hv⟩
  exact by_route geo kind spl sph shape l0 before left right route rules table (MatchingStarts.starts all nd many bounds after credit wallet)
end TargetSums.FreeGrid.Grid.SingleBank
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

namespace TargetSums.FreeGrid.Grid.SingleBank
open PackedPairs SiteCharges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩

theorem priced [Policy] {units : Bool} {low T E F cap : Nat} {credit : Profile → Nat}
    {r : List (Nat × Nat)} {q0 q1 q2 : Profile} {limit b1 b2 lo hi : Nat}
    (p0 p1 p2 : Nat) (fees0 fees1 fees2 : List Nat)
    (valid : SingleRoute.valid (SinglePlan.bound units low T E F) r 2 (H-4) = true)
    (size : 119≤H ∧ r.length≤14 ∧ 87≤remaining r.length ∧ hi≤6111) (cheap : limit≤lo)
    (first : PriceSegments.paid q0 2 cap (4*limit+3) p0 credit r fees0 = true)
    (second : PriceSegments.paid q1 2 cap b1 p1 credit r fees1 = true)
    (third : PriceSegments.paid q2 2 cap b2 p2 credit r fees2 = true)
    (stop : (List.range (remaining r.length+1)).all (fun u =>
      BankEndpoint.StopIntervals.checkRow M W (endWidth r 2) (remaining r.length)
        limit b1 b2 q1 q2 lo hi u) = true) :
    Route units low T E F (MatchingStarts.pay 2 cap credit) r q0 q1 q2 limit b1 b2 lo hi :=
  ⟨valid,size,cheap,PriceSegments.paid_bound _ _ _ _ _ _ _ _ first,
   PriceSegments.paid_bound _ _ _ _ _ _ _ _ second,PriceSegments.paid_bound _ _ _ _ _ _ _ _ third,
   BankEndpoint.StopIntervals.from_prices _ _ _ _ _ _ _ _ _ _ _ stop⟩

end TargetSums.FreeGrid.Grid.SingleBank

namespace TargetSums.FreeGrid.Grid.SingleBroad
open PackedPairs ShortEdges SiteCharges MatchingStock
theorem table0 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 179 92 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=179) (l:=92) (first:=4739) (high:=5903) (spans:=[(5599,[[(281,8)]]),(5903,[[(281,9)]])]) (Eq.refl true) n lo hi
theorem table1 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 177 98 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=177) (l:=98) (first:=4739) (high:=5903) (spans:=[(5903,[])]) (Eq.refl true) n lo hi
theorem table2 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 177 98 n n := table1 n lo hi
theorem table3 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 177 98 n n := table1 n lo hi
theorem table4 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 178 100 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=178) (l:=100) (first:=4739) (high:=5903) (spans:=[(5903,[])]) (Eq.refl true) n lo hi
theorem table5 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 180 96 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=180) (l:=96) (first:=4739) (high:=5903) (spans:=[(5743,[[(277,8)]]),(5903,[[(277,9)]])]) (Eq.refl true) n lo hi
theorem table6 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 178 100 n n := table4 n lo hi
theorem table7 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 180 88 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=180) (l:=88) (first:=4739) (high:=5903) (spans:=[(4941,[[(276,8),(285,7)],[(286,7)]]),(5487,[[(285,8)],[(286,8)]]),(5903,[[(285,9)],[(286,9)]])]) (Eq.refl true) n lo hi
theorem table8 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 139 92 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=139) (l:=92) (first:=4739) (high:=5903) (spans:=[(4997,[[(241,9),(281,8)],[(282,8)],[(283,8)],[(284,8)],[(280,8),(285,7)]]),(5231,[[(248,9),(281,8)],[(253,9),(282,8)],[(283,8)],[(284,8)],[(285,8)]]),(5327,[[(254,9),(281,8)],[(260,9),(282,8)],[(265,9),(283,8)],[(284,8)],[(285,8)]]),(5599,[[(241,10),(281,9)],[(282,9)],[(283,9)],[(274,9),(284,8)],[(285,8)]]),(5867,[[(248,10),(281,9)],[(254,10),(282,9)],[(283,9)],[(284,9)],[(285,9)]]),(5903,[[(255,10),(281,9)],[(260,10),(282,9)],[(283,9)],[(284,9)],[(285,9)]])]) (Eq.refl true) n lo hi
theorem table9 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 180 90 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=180) (l:=90) (first:=4739) (high:=5903) (spans:=[(5551,[[(283,8)],[(284,8)]]),(5903,[[(283,9)],[(284,9)]])]) (Eq.refl true) n lo hi
theorem table10 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 178 88 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=178) (l:=88) (first:=4739) (high:=5903) (spans:=[(4927,[[(275,8),(285,7)],[(286,7)]]),(5455,[[(285,8)],[(286,8)]]),(5903,[[(285,9)],[(286,9)]])]) (Eq.refl true) n lo hi
theorem table11 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 170 92 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=170) (l:=92) (first:=4739) (high:=5903) (spans:=[(5455,[[(281,8)],[(282,8)]]),(5903,[[(281,9)],[(282,9)]])]) (Eq.refl true) n lo hi
theorem table12 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 178 88 n n := table10 n lo hi
theorem table13 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 175 94 n n :=
  BankEndpoint.TargetWindows.pointwise (M:=372) (w:=12) (a:=175) (l:=94) (first:=4739) (high:=5903) (spans:=[(5599,[[(279,8)]]),(5903,[[(279,9)]])]) (Eq.refl true) n lo hi
theorem table14 (n : Nat) (lo : 4739≤n) (hi : n≤5903) : BankEndpoint.Ready 372 12 177 98 n n := table1 n lo hi
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow0
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,151),(2,173),(2,157),(4,179),(5,171),(8,179),(11,180),(16,179),(21,180),(27,359),(35,358),(45,180)]
private def q0:Profile:=[]
private def q1:Profile:=[]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 72 83 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 72 83)) r q0 q1 q2 3141 12564 12564 4739 5903:=
  SingleBank.priced 1480 1480 1480 [644,728,664,744,708,728,720,696,680,1372,1336,584] [644,728,664,744,708,728,720,696,680,1372,1336,584] [644,728,664,744,708,728,720,696,680,1372,1336,584]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row0 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 72 83 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 72 83) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table0
end LocalSingleBroadRow0
export LocalSingleBroadRow0 (row0)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow1
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(2,129),(4,143),(7,144),(13,149),(26,163),(46,179),(12,1),(22,1),(43,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(258,4),(259,122),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 108 119 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 108 119)) r q0 q1 q2 1615 7664 6460 4739 5903:=
  SingleBank.priced 1480 1150 1480 [552,600,592,588,592,576,0,0,0] [552,600,592,588,592,576,0,0,0] [552,600,592,588,592,576,0,0,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row1 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 108 119 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 108 119) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table1
end LocalSingleBroadRow1
export LocalSingleBroadRow1 (row1)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow2
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(3,179),(5,171),(8,165),(14,165),(26,175),(18,123),(45,179),(19,1),(37,1)]
private def q0:Profile:=[]
private def q1:Profile:=[(241,4),(243,51),(245,28),(259,35),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,2),(367,2),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 96 107 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 96 107)) r q0 q1 q2 1855 9956 7420 4739 5903:=
  SingleBank.priced 1480 1178 1480 [748,708,672,648,640,464,580,0,0] [748,708,672,648,640,464,580,0,0] [748,708,672,648,640,464,580,0,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row2 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 96 107 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 96 107) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table2
end LocalSingleBroadRow2
export LocalSingleBroadRow2 (row2)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow3
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(2,169),(3,166),(5,175),(8,179),(12,169),(20,179),(26,179),(38,179),(61,178)]
private def q0:Profile:=[]
private def q1:Profile:=[(224,8),(228,64),(238,110),(352,1),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,3),(366,3),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 84 95 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 84 95)) r q0 q1 q2 2237 14995 8948 4739 5903:=
  SingleBank.priced 1480 1044 1480 [712,696,724,728,672,680,656,608,512] [712,696,724,728,672,680,656,608,512] [712,696,724,728,672,680,656,608,512]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row3 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 84 95 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 84 95) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table3
end LocalSingleBroadRow3
export LocalSingleBroadRow3 (row3)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow4
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(3,334),(4,310),(7,316),(11,317),(16,312),(44,354),(79,347),(12,271)]
private def q0:Profile:=[]
private def q1:Profile:=[(256,4),(258,4),(260,4),(262,4),(264,4),(266,4),(268,4),(270,4),(272,4),(274,4),(276,4),(278,4),(280,4),(282,4),(283,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(366,2),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 0 11 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 0 11)) r q0 q1 q2 3213 17806 12852 4739 5903:=
  SingleBank.priced 1480 1302 1480 [1368,1268,1280,1268,1228,1284,1116,1080] [1252,1152,1164,1152,1112,1146,1004,996] [1368,1268,1280,1268,1228,1284,1116,1080]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row4 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 0 11 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 0 11) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table4
end LocalSingleBroadRow4
export LocalSingleBroadRow4 (row4)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow5
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(2,348),(3,345),(4,336),(6,340),(10,348),(12,338),(22,358),(33,360),(24,321),(62,360)]
private def q0:Profile:=[]
private def q1:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 24 35 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 24 35)) r q0 q1 q2 4126 35473 16504 4739 5903:=
  SingleBank.priced 1480 844 1480 [1428,1412,1372,1380,1396,1348,1388,1352,1232,1236] [842,838,809,813,816,796,788,764,716,659] [1428,1412,1372,1380,1396,1348,1388,1352,1232,1236]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row5 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 24 35 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 24 35) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table5
end LocalSingleBroadRow5
export LocalSingleBroadRow5 (row5)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow6
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(3,358),(6,360),(7,328),(13,339),(17,327),(41,360),(12,281),(77,359)]
private def q0:Profile:=[(358,2),(359,2),(360,2),(362,2),(363,2),(364,4),(365,4),(366,2),(369,2),(370,4)]
private def q1:Profile:=[(194,4),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,2),(367,2),(368,2),(369,2),(370,4)]
private def q2:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private theorem route_ok:SingleBank.Route false 12 192 12 23 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 12 23)) r q0 q1 q2 3356 13792 36777 4739 5903:=
  SingleBank.priced 1430 1410 844 [1424,1420,1328,1348,1284,1294,1120,1146] [1406,1400,1320,1340,1276,1280,1112,1132] [840,834,799,796,757,743,728,596]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row6 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 12 23 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 12 23) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table6
end LocalSingleBroadRow6
export LocalSingleBroadRow6 (row6)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow7
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,167),(1,159),(2,349),(3,359),(4,357),(5,345),(6,179),(8,179),(9,177),(15,356),(20,353),(26,359),(34,359),(44,359)]
private def q0:Profile:=[]
private def q1:Profile:=[(211,8),(215,170),(281,10),(352,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 60 71 (MatchingStarts.pay 2 (330-2) (ShapeWallet.credit 12 1 192 60 71)) r q0 q1 q2 4689 25958 18756 4739 5903:=
  SingleBank.priced 1312 936 1312 [708,676,1432,1468,1456,1404,736,728,716,1408,1376,1376,1344,1304] [708,676,1028,1026,1024,1020,736,728,716,1000,976,962,930,890] [708,676,1432,1468,1456,1404,736,728,716,1408,1376,1376,1344,1304]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row7 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 60 71 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 330 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 60 71) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table7
end LocalSingleBroadRow7
export LocalSingleBroadRow7 (row7)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow8
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,327),(2,352),(2,333),(4,358),(6,360),(8,358),(11,359),(14,357),(18,357),(25,360),(11,180),(35,360)]
private def q0:Profile:=[(358,2),(359,2),(360,2),(362,2),(363,2),(364,4),(365,4),(366,2),(369,2),(370,4)]
private def q1:Profile:=[(194,4),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,2),(367,2),(368,2),(369,2),(370,4)]
private def q2:Profile:=[(211,8),(215,170),(281,10),(352,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private theorem route_ok:SingleBank.Route false 12 192 36 47 (MatchingStarts.pay 2 (255-2) (ShapeWallet.credit 12 1 192 36 47)) r q0 q1 q2 4552 18432 29528 4739 5903:=
  SingleBank.priced 1012 1004 836 [1348,1428,1368,1422,1420,1416,1408,1396,1380,1358,720,1318] [1340,1408,1360,1404,1400,1396,1390,1382,1366,1344,720,1304] [972,1028,992,1024,1020,1016,1010,1004,992,970,720,930]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row8 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 36 47 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 255 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 36 47) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table8
end LocalSingleBroadRow8
export LocalSingleBroadRow8 (row8)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow9
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,327),(2,178),(2,166),(4,357),(4,176),(6,334),(9,356),(12,350),(17,358),(12,168),(26,351),(38,357),(45,359)]
private def q0:Profile:=[(358,2),(359,2),(360,2),(362,2),(363,2),(364,4),(365,4),(366,2),(369,2),(370,4)]
private def q1:Profile:=[(211,8),(215,170),(281,10),(352,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 180 192 48 59 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 180 1 192 48 59)) r q0 q1 q2 4533 27564 18168 4739 5903:=
  SingleBank.priced 1430 1030 1480 [1348,748,700,1422,732,1356,1410,1390,1386,668,1336,1300,1274] [972,748,700,1024,732,980,1014,1002,996,668,948,912,886] [1348,748,700,1456,732,1356,1432,1396,1408,668,1344,1320,1300]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row9 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 48 59 all)
    (before:¬Has 2 (IntervalCharge.below 180 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 180 1 192 48 59) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table9
end LocalSingleBroadRow9
export LocalSingleBroadRow9 (row9)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow10
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,327),(1,174),(2,345),(2,179),(2,173),(4,351),(6,359),(8,355),(11,360),(13,342),(19,360),(26,353),(38,359),(43,357)]
private def q0:Profile:=[]
private def q1:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 95 192 48 59 (MatchingStarts.pay 2 (180-2) (ShapeWallet.credit 95 1 192 48 59)) r q0 q1 q2 4728 32238 18912 4739 5903:=
  SingleBank.priced 712 712 712 [1348,736,1416,752,728,1432,1456,1432,1440,1360,1408,1352,1328,1300] [812,736,842,752,728,838,834,830,824,803,804,778,752,729] [1348,736,1416,752,728,1432,1456,1432,1440,1360,1408,1352,1328,1300]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row10 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 48 59 all)
    (before:¬Has 2 (IntervalCharge.below 95 all)) (after:Has 2 (IntervalCharge.below 180 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 95 1 192 48 59) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table10
end LocalSingleBroadRow10
export LocalSingleBroadRow10 (row10)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow11
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,327),(2,336),(2,180),(4,348),(6,356),(6,320),(12,360),(12,324),(20,357),(28,357),(31,338),(44,351)]
private def q0:Profile:=[(358,2),(359,2),(360,2),(362,2),(363,2),(364,4),(365,4),(366,2),(369,2),(370,4)]
private def q1:Profile:=[(172,8),(176,244),(234,16),(244,1),(306,3),(308,4),(310,4),(312,4),(314,4),(316,4),(318,6),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 205 192 36 47 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 205 1 192 36 47)) r q0 q1 q2 4656 37458 18632 4739 5903:=
  SingleBank.priced 1430 806 1480 [1348,1380,756,1416,1418,1300,1406,1292,1372,1340,1272,1264] [752,784,676,800,796,704,784,696,762,730,678,658] [1348,1380,756,1420,1444,1300,1436,1292,1392,1360,1272,1272]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row11 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 36 47 all)
    (before:¬Has 2 (IntervalCharge.below 205 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 205 1 192 36 47) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table11
end LocalSingleBroadRow11
export LocalSingleBroadRow11 (row11)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow12
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(1,327),(1,174),(2,349),(3,359),(4,357),(4,327),(7,355),(10,359),(12,345),(18,359),(11,179),(26,359),(34,359),(43,357)]
private def q0:Profile:=[(358,2),(359,2),(360,2),(362,2),(363,2),(364,4),(365,4),(366,2),(369,2),(370,4)]
private def q1:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 48 59 (MatchingStarts.pay 2 (95-2) (ShapeWallet.credit 12 1 192 48 59)) r q0 q1 q2 4720 31626 18916 4739 5903:=
  SingleBank.priced 372 372 372 [1348,736,1424,1424,1422,1336,1414,1410,1376,1382,716,1350,1318,1280] [812,736,842,840,838,806,832,826,807,805,716,779,762,729] [1348,736,1432,1468,1456,1336,1436,1440,1376,1408,716,1376,1344,1300]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row12 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 48 59 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 95 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 48 59) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table12
end LocalSingleBroadRow12
export LocalSingleBroadRow12 (row12)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow13
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(2,148),(2,118),(4,166),(6,176),(8,162),(12,166),(18,178),(22,168),(28,179),(40,179),(31,1)]
private def q0:Profile:=[]
private def q1:Profile:=[]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 205 192 60 71 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 205 1 192 60 71)) r q0 q1 q2 2348 9392 9392 4739 5903:=
  SingleBank.priced 1480 1480 1480 [628,508,692,724,660,660,684,628,648,600,0] [628,508,692,724,660,660,684,628,648,600,0] [628,508,692,724,660,660,684,628,648,600,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row13 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 60 71 all)
    (before:¬Has 2 (IntervalCharge.below 205 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 205 1 192 60 71) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table13
end LocalSingleBroadRow13
export LocalSingleBroadRow13 (row13)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
namespace LocalSingleBroadRow14
open PackedPairs ShortEdges SiteCharges MatchingStock
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
private def r:List (Nat×Nat):=[(3,131),(6,139),(12,141),(19,128),(43,159),(12,1),(12,1),(19,1),(49,1)]
private def q0:Profile:=[(192,4),(194,4),(196,4),(198,224),(254,11),(268,11),(333,1),(334,2),(335,2),(336,2),(337,2),(338,2),(339,2),(340,1),(341,4),(343,2),(344,2),(345,2),(346,3),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,4),(367,2),(368,2),(369,2),(370,3),(371,1)]
private def q1:Profile:=[(258,4),(259,122),(352,2),(353,2),(354,2),(355,2),(356,2),(357,2),(358,2),(359,2),(360,2),(361,2),(362,2),(363,2),(364,2),(365,2),(366,4),(368,2),(369,2),(370,4)]
private def q2:Profile:=[]
private theorem route_ok:SingleBank.Route false 12 192 120 120 (MatchingStarts.pay 2 (372-2) (ShapeWallet.credit 12 1 192 120 120)) r q0 q1 q2 1092 4980 5640 4739 5903:=
  SingleBank.priced 844 1150 1480 [556,576,560,480,508,0,0,0,0] [556,576,560,480,508,0,0,0,0] [556,576,560,480,508,0,0,0,0]
    (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
theorem row14 {n:Nat} (lo:4739≤n) (hi:n≤5903) (all:List Nat) (nd:all.Nodup) (many:120≤all.length)
    (geo:∀v∈all,12≤v ∧ v<372) (sh:ShapePlan.Shape 192 120 120 all)
    (before:¬Has 2 (IntervalCharge.below 12 all)) (after:Has 2 (IntervalCharge.below 372 all)):
    Made (fun v=>v∈all) [] n:=
  SingleBank.use_row (units:=false) lo hi all nd many geo (fun _ _=>Or.inl rfl) (by decide) (by decide) (by decide) sh before (by intro h;cases h) after (ShapeWallet.credit 12 1 192 120 120) (ShapeWallet.wallet nd geo sh (MatchingStock.of_few before)) r route_ok table14
end LocalSingleBroadRow14
export LocalSingleBroadRow14 (row14)
end TargetSums.FreeGrid.Grid.SingleBroad
namespace TargetSums.FreeGrid.Grid.SingleBroad
open PackedPairs ShortEdges SiteCharges MatchingStock
theorem complete {n:Nat} (lo:4739≤n) (hi:n≤5903) (xs:List Nat) (un:xs.Nodup) (size:120≤xs.length)
    (bg:∀v∈xs,12≤v ∧ v<372) (edges:Edges 1 xs):∃s:List Nat,s.Nodup ∧ s⊆xs ∧ s.sum=n:=by
  have lastXs:Has 2 (IntervalCharge.below 372 xs):=MatchingStock.mono (fun v hv=>List.mem_filter.mpr ⟨hv,decide_eq_true (bg v hv).2⟩) (MatchingStock.two edges)
  obtain ⟨all,nd,inc,len,last⟩:=BlendedPath.exact_stock (stock:=120) un size (by decide) lastXs
  have many:120≤all.length:=by omega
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
    · exact row4 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band1:count<24
    · exact row6 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band2:count<36
    · exact row5 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band3:count<48
    · by_cases stage3_0:t≤255
      · exact row8 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row11 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band4:count<60
    · by_cases stage4_0:t≤95
      · exact row12 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage4_1:t≤180
      · exact row10 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row9 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band5:count<72
    · by_cases stage5_0:t≤330
      · exact row7 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row13 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band6:count<84
    · exact row0 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band7:count<96
    · exact row3 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band8:count<108
    · exact row2 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band9:count<120
    · exact row1 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    exact row14 lo hi all nd many geo (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
  obtain ⟨sel,snd,mem,sm⟩:=md
  exact ⟨sel,snd,fun v h=>inc (mem v h).1,sm⟩
end TargetSums.FreeGrid.Grid.SingleBroad
open TargetSums.FreeGrid.Grid
theorem TargetSums.prime_range_4739_5903_adjacent : TargetSums.prime_range_4739_5903_adjacent.Statement := by
  intro n lo hi c k all nd many sites yes
  have geo (v) (hv : v ∈ all) : 12 ≤ v ∧ v < 372 := ⟨(sites v hv).1,(sites v hv).2.1⟩
  exact ShiftColor.lift (by omega) sites (SingleBroad.complete lo hi all nd many geo yes)
#print axioms TargetSums.prime_range_4739_5903_adjacent
