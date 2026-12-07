import TargetSums.Statements.prime_range_4402_4738_by_colour_geometry
namespace TargetSums.OffsetCovers
def starts (first width bits : Nat) : List Nat :=
  ((List.range width).filter (fun i => bits.testBit i)).map (first + ·)

def groups (shapes : List (List Nat × List Nat)) : List (List Nat) :=
  shapes.flatMap fun (offsets, seeds) =>
    seeds.map fun first => first :: offsets.map (first + ·)
end TargetSums.OffsetCovers
open TargetSums.OffsetCovers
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
def sites : List Nat := (List.range 94).map (fun i => 185+2*i)
theorem in_sites {x:Nat} (lo:185≤x) (hi:x≤371) (odd:x%2=1) : x∈sites := by
  exact List.mem_map.mpr ⟨(x-185)/2,List.mem_range.mpr (by omega),by omega⟩
private theorem pick (s slots:Nat) (lo:368+4*slots≤s) (hi:s+4*slots≤744) (even:s%2=0)
    (ban:List Nat) (k:Nat) (room:ban.length+k≤slots):
    ∃ xs:List Nat, xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=k*s ∧ xs.length=2*k := by
  let a:=max 185 (s-371)
  let left:=fun i:Nat=>a+2*i
  let right:=fun i:Nat=>s-left i
  let es:List Edge:=(List.range slots).map (fun i=>(left i,right i))
  have bounds (i) (h:i∈List.range slots) :
      185≤left i ∧ left i≤371 ∧ (left i)%2=1 ∧ 185≤right i ∧ right i≤371 ∧ (right i)%2=1 := by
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
    obtain ⟨l,u,p,v,w,q⟩:=bounds i hin
    rcases h with e|e
    · exact e ▸ in_sites l u p
    · exact e ▸ in_sites v w q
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
private def slots (s:Nat) := min ((s-368)/4) ((744-s)/4)
private def valid (n h:Nat) (p:Choice) : Prop :=
  368≤p.u ∧ p.u≤744 ∧ p.u%2=0 ∧ 368≤p.v ∧ p.v≤744 ∧ p.v%2=0 ∧
  h+p.a≤slots p.u ∧ h+2*p.a+p.b≤slots p.v ∧ p.a*p.u+p.b*p.v=n
private instance (n h:Nat) (p:Choice) : Decidable (valid n h p) := by
  unfold valid
  infer_instance
private def choice (n code:Nat) : Choice :=
  let m:=code/2
  let s:=2*(n/(2*m))
  let k:=(n/2)%m
  if code%2=0 then ⟨s+2,k,s,m-k⟩ else ⟨s,m-k,s+2,k⟩
private def spare (n:Nat) : Nat :=
  if 5412≤n ∧ n≤5708 then 29 else if n≤6256 then 26 else 25
private theorem realize (n h:Nat) (p:Choice) (checked:valid n h p)
    (ban:List Nat) (size:ban.length≤h) :
    ∃ xs:List Nat,xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=n:=by
  obtain ⟨ul,uu,ue,vl,vu,ve,hu,hv,total⟩:=checked
  have bound (s:Nat) (lo:368≤s) (hi:s≤744):
      368+4*slots s≤s ∧ s+4*slots s≤744:=by dsimp [slots];omega
  have U:=bound p.u ul uu
  have V:=bound p.v vl vu
  obtain ⟨xs,xu,xi,xa,xsSum,xl⟩:=pick p.u (slots p.u) U.1 U.2 ue ban p.a (by omega)
  obtain ⟨ys,yu,yi,ya,ysSum,_⟩:=pick p.v (slots p.v) V.1 V.2 ve (xs++ban) p.b
    (by rw [List.length_append];omega)
  refine ⟨xs++ys,List.nodup_append.mpr ⟨xu,yu,?_⟩,fun _ h=>(List.mem_append.mp h).elim (xi ·) (yi ·),?_,?_⟩
  · intro x hx y hy eq
    exact ya y hy (List.mem_append_left _ (eq ▸ hx))
  · intro x hx
    rcases List.mem_append.mp hx with f|f
    · exact xa x f
    · exact fun m=>ya x f (List.mem_append_right _ m)
  · rw [List.sum_append,xsSum,ysSum,total]

-- All positions in a block of consecutive two-pair sums are attained.
private theorem quotient_blocks {m a b z : Nat} (positive : 0<m) (wide : m≤a+1)
    (limit : z≤a+m*b) : ∃ i≤a, ∃ j≤b, z=i+m*j := by
  by_cases tail : m*b ≤ z
  · exact ⟨z-m*b,by omega,b,Nat.le_refl _,by omega⟩
  · have small := Nat.mod_lt z positive
    have eq := Nat.mod_add_div z m
    have room : z/m ≤ b := by
      apply Classical.byContradiction
      intro no
      have beyond : b ≤ z/m := by omega
      have := Nat.mul_le_mul_left m beyond
      omega
    exact ⟨z%m,by omega,z/m,room,eq.symm⟩

private theorem price_window (h b u w v z t : Nat)
    (positive : 0<b) (uw : u≤w) (vz : v≤z) (span : b≤w-u+1)
    (uLo : 368+4*(h+1) ≤ 2*u) (uHi : 2*w+4*(h+1) ≤ 744)
    (vLo : 368+4*(h+2+b) ≤ 2*v) (vHi : 2*z+4*(h+2+b) ≤ 744)
    (low : 2*(u+b*v) ≤ t) (high : t ≤ 2*(w+b*z)) (even : t%2=0) :
    ∃ p : Choice, valid t h p := by
  let d := t/2-(u+b*v)
  have join : b*v+b*(z-v)=b*z := by
    rw [←Nat.mul_add,show v+(z-v)=z by omega]
  have limit : d ≤ (w-u)+b*(z-v) := by dsimp only [d]; omega
  obtain ⟨i,ib,j,jb,e⟩ := quotient_blocks positive span limit
  have total : 2*(u+i)+b*(2*(v+j))=t := by
    rw [Nat.mul_left_comm b 2, Nat.mul_add b v j]
    dsimp only [d] at e
    omega
  refine ⟨⟨2*(u+i),1,2*(v+j),b⟩, ?_⟩
  dsimp only [valid,slots]
  omega

private theorem even_sum (n:Nat) (lo:2496≤n) (hi:n≤6442) (even:n%2=0)
    (ban:List Nat) (holes:ban.length≤spare n) :
    ∃ xs:List Nat,xs.Nodup ∧ xs⊆sites ∧ (∀x∈xs,x∉ban) ∧ xs.sum=n:=by
  by_cases upto3100 : n ≤ 3100
  · obtain ⟨p,ok⟩ := price_window 26 4 238 318 248 308 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 26 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  by_cases upto3696 : n ≤ 3696
  · obtain ⟨p,ok⟩ := price_window 26 5 238 318 250 306 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 26 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  by_cases upto4284 : n ≤ 4284
  · obtain ⟨p,ok⟩ := price_window 26 6 238 318 252 304 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 26 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  by_cases upto4864 : n ≤ 4864
  · obtain ⟨p,ok⟩ := price_window 26 7 238 318 254 302 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 26 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  by_cases upto5410 : n ≤ 5410
  · obtain ⟨p,ok⟩ := price_window 26 8 238 318 256 300 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 26 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  by_cases upto5708 : n ≤ 5708
  · obtain ⟨p,ok⟩ := price_window 29 9 244 312 264 292 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 29 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  by_cases upto6256 : n ≤ 6256
  · obtain ⟨p,ok⟩ := price_window 26 10 238 318 260 296 n
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
    apply realize n 26 p ok ban
    unfold spare at holes
    split at holes <;> (try split at holes) <;> omega
  obtain ⟨p,ok⟩ := price_window 25 11 236 320 260 296 n
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) even
  apply realize n 25 p ok ban
  unfold spare at holes
  split at holes <;> (try split at holes) <;> omega

theorem dense (ys:List Nat) (nd:ys.Nodup) (inset:ys⊆sites) (many:69≤ys.length)
    (n:Nat) (lo:2731≤n) (hi:n≤6442):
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
  · obtain ⟨xs,ux,inS,apart,sm⟩:=even_sum n (by omega) hi ev miss (by dsimp [spare];split <;> (try split) <;> omega)
    exact ⟨xs,ux,fun x hx=>recover (inS hx) (apart x hx),sm⟩
  have cheap:∃z∈ys,z≤235:=by
    apply Classical.byContradiction;intro no
    let d:=sites.filter (fun v=>decide (235<v))
    have sz:d.length=68:=by decide +kernel
    have sub:ys⊆d:=by
      intro v hv
      exact List.mem_filter.mpr ⟨inset hv,decide_eq_true (by have c:¬v≤235:=fun h=>no ⟨v,hv,h⟩;omega)⟩
    have cost:=nd.length_le_of_subset sub
    omega
  obtain ⟨z,hz,lowZ⟩:=cheap
  obtain ⟨i,ir,eq⟩:=List.mem_map.mp (inset hz)
  have il:=List.mem_range.mp ir
  change 185+2*i=z at eq
  obtain ⟨xs,ux,inS,apart,sm⟩:=even_sum (n-z) (by omega) (by omega) (by omega) (z::miss) (by simp only [List.length_cons]; dsimp [spare];split <;> (try split) <;> omega)
  have nz:z∉xs:=fun h=>apart z h List.mem_cons_self
  exact ⟨z::xs,List.nodup_cons.mpr ⟨nz,ux⟩,fun x hx=>(List.mem_cons.mp hx).elim (fun e=>e ▸ hz)
    (fun h=>recover (inS h) (fun m=>apart x h (List.mem_cons_of_mem _ m))),by simp only [List.sum_cons];omega⟩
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
abbrev Seeds [c:Setting] := c.seed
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
open PackedPairs
end TargetSums.FreeGrid.Sliding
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
end TargetSums.FreeGrid.Harvest
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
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
namespace TargetSums.FreeGrid.Grid.Cover
open PackedPairs
private def g0 : List (List Nat) := groups [([2,4,6],(starts 1 299 0x6030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603)), ([2,4],[307,308]), ([],(starts 313 47 0x7fbfdfeff7fb))]
private theorem cert_g0 : good 360 2 2 1 313 113 false g0 := by decide +kernel
private def g1 : List (List Nat) := groups [([2,4,6],[1]), ([2,4,6,8],(starts 2 289 0x1201002010020100201201002010020100201201002010020100201201002010020100201)), ([2,4,8],[12,21,84,93,156,165,228,237]), ([2,6,8],[32,41,104,113,176,185,248,257]), ([4,6,8],[52,61,124,133,196,205,268,277]), ([2,4],[299]), ([2],[300]), ([],(starts 304 56 0xff7fbfdfeff7fb))]
private theorem cert_g1 : good 360 2 3 1 304 111 false g1 := by decide +kernel
private def g2 : List (List Nat) := groups [([4,10],[1,3]), ([4,8,12],(starts 2 309 0x140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05020148005)), ([4,8],[15,33]), ([4],[317,319]), ([],(starts 325 35 0x7fbfdfeff))]
private theorem cert_g2 : good 360 2 5 2 324 107 false g2 := by decide +kernel
private def g3 : List (List Nat) := groups [([22,46,68,90],[1,3,10,12,19,21,118,120,127,129,226,228]), ([22,44,66,90],[2,4,11,13,20,22,119,121,128,130,227,229]), ([24,46,68,90],[5,7,14,16,113,115,122,124,131,133,230,232]), ([22,44,68,90],[6,8,15,17,114,116,123,125,132,134,231,233]), ([22,46,68],[235,237,244,246]), ([22,44,66],[236,238,245,247]), ([24,46,68],[239,241]), ([22,44,68],[240,242]), ([],(starts 325 35 0x7fbfdfeff))]
private theorem cert_g3 : good 360 2 44 11 324 93 false g3 := by decide +kernel
private def g4 : List (List Nat) := groups [([28,56,84,112],[1,2,3,4,11,13,120,121,127,129,130,139]), ([28,56,84],[5,122,131,238,244,246,247,248,253,255,256,257]), ([28,56,86],[6,15,132,141,258]), ([28,58,86],[7,20,124,133,250,259]), ([30,58,86],[8,10,12,17,19,21,134,136,138,143,145,154,163,260]), ([30,60,88],[14,16,23,140,142]), ([28,58,88],[22,24]), ([30,66,94],[25,151]), ([30,58,92],[26]), ([36,72,100],[28,37]), ([28,62,90],[146]), ([32,62,90],[147]), ([34,70,98],[156,165]), ([30,58],[262,269,271,280]), ([32,62],[264,273]), ([28,56],[265,267]), ([30,66],[268,277]), ([34],[282,291]), ([30],[289]), ([],(starts 347 13 0x1fef))]
private theorem cert_g4 : good 360 2 55 14 347 91 false g4 := by decide +kernel
private def g5 : List (List Nat) := groups [([46,90,136],(starts 1 214 0x2a954aa550000000000000000000000000000000000552a954aa55)), ([44,90,134],(starts 2 214 0x2a954aa550000000000000000000000000000000000552a954aa55)), ([46,90],[217,219,221,223]), ([44,90],[218,220,222,224]), ([],(starts 352 8 0xff))]
private theorem cert_g5 : good 360 2 69 22 351 89 false g5 := by decide +kernel
private def g6 : List (List Nat) := groups [([42,84,126,168],[1,2,4]), ([44,86,128,170],[3,5]), ([42,86,128,170],[6,8,15,17,24,26,33,35]), ([44,86,130,172],[7,16,25,34]), ([42,86,128,172],[10,19,28,37]), ([42,84,128,170],[11,13,20,22,29,31,38,40]), ([44,86,128,172],[12,14,21,23,30,32,39]), ([46,88,136,178],[41]), ([42,90,132,176],[42]), ([42,84,126],[212,214,220,221]), ([42,86,128],[213,215,217]), ([42,86],(starts 222 37 0x10a8542a15)), ([42,84],(starts 223 25 0x140a051)), ([44,86],(starts 228 23 0x542a15)), ([42,88],[260]), ([42],[267]), ([],(starts 349 11 0x7fb))]
private theorem cert_g6 : good 360 2 91 21 349 87 false g6 := by decide +kernel
private def g7 : List (List Nat) := groups [([42,84,126,168,210],[1,2,4]), ([44,86,128,170,212],[3,5]), ([42,86,128,170,212],[6,8]), ([44,86,130,172,214],[7,16,25,34]), ([42,86,128,172,214],[10,19,28,37]), ([42,84,128,170,212],[11,20,29,38]), ([44,86,128,172,214],[12,14,21,23,30,32]), ([42,84,128,170,214],[13,22,31,40]), ([42,86,128,170,214],[15,17,24,26,33,35]), ([44,86,128,174,216],[39]), ([46,88,136,178,222],[41]), ([42,90,132,180,222],[42]), ([42,84],(starts 253 14 0x3059)), ([42,86],[258,260,262]), ([42],(starts 267 39 0x502ad56ab7)), ([44],(starts 273 19 0x42a15)), ([46],[293]), ([],(starts 312 48 0xff0000000001))]
private theorem cert_g7 : good 360 2 112 21 351 85 false g7 := by decide +kernel
private def g8 : List (List Nat) := groups [([38,76,114,154,192,230,268],[1,10,19,28,37]), ([38,76,114,152,190,228,266],[2,11,20,29,38]), ([38,76,116,154,192,230,268],[3,12,21,30]), ([38,76,114,152,190,228,268],[4,13,22,31]), ([38,78,116,154,192,230,268],[5,14,23,32]), ([38,76,114,152,190,230,268],[6,15,24,33]), ([40,78,116,154,192,230,268],[7,16,25,34]), ([38,76,114,152,192,230,268],[8,17,26,35]), ([],(starts 307 53 0x1feff7fbfdfeff))]
private theorem cert_g8 : good 360 2 133 19 306 83 false g8 := by decide +kernel
private def g9 : List (List Nat) := groups [([78,156,234,312],[1,2,4]), ([80,158,236,314],[3,5]), ([78,158,236,314],[6,8,15,17,24,26,33,35]), ([80,158,238,316],[7,16,25,34]), ([78,158,236,316],[10,19,28]), ([78,156,236,314],[11,13,20,22,29,31]), ([80,158,236,316],[12,14,21,23,30,32]), ([78,158,236],(starts 37 37 0x150a8542a1)), ([78,156,236],(starts 38 39 0x5028140a05)), ([80,158,236],(starts 39 37 0x1028140a05)), ([80,158,238],[43,52,61,70]), ([82,160,244],[77]), ([78,162,240],[78]), ([],(starts 352 8 0xff))]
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
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid.Cover
open PackedPairs
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid.Cover
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
variable [cfg:Setting] [pol:Policy]
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid
open PackedPairs Nine
end TargetSums.FreeGrid.Grid
namespace TargetSums.FreeGrid.Grid.OmittedCover
open PackedPairs
private def bins0 : List (List Nat) := groups [([],(starts 312 48 0xff7fbfdfeff7)), ([4,6],[304]), ([2,4,6],(starts 1 305 0x100810180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603)), ([2,4],[290,299])]
private theorem valid0 : Cover.good 360 2 2 1 312 114 false bins0:=by decide +kernel
private def bins1 : List (List Nat) := groups [([],(starts 303 57 0x1feff7fbfdfeff7)), ([2,4,6,8],(starts 6 289 0x1002010020120100201002010020120100201002010020120100201002010020120100201)), ([2,6,8],[5,68,77,140,149,212,221,284,293]), ([2,4,8],[48,57,120,129,192,201,264,273]), ([4,6,8],[16,25,88,97,160,169,232,241]), ([2],[1,2])]
private theorem valid1 : Cover.good 360 2 3 1 303 112 false bins1:=by decide +kernel
private def bins2 : List (List Nat):=groups [([],(starts 344 16 0xff7f)), ([22,44,66],[2,4,74,76,83,85,92,94,164,166,173,175,182,184,254,256,263,265,272,274]), ([22,44,68],[78,80,87,89,168,170,177,179,258,260,267,269]), ([22,46,68],[1,3,75,82,84,91,93,165,172,174,181,183,255,262,264,271,273]), ([24,46,68],[5,77,79,86,88,95,167,169,176,178,185,257,259,266,268,275]), ([22,44],(starts 6 17 0x14aa5)), ([22,46],[10,12,19,21]), ([24,46],[7,14,16])]
private theorem valid2 : Cover.good 360 2 35 11 344 96 false bins2:=by decide +kernel
private def bins3 : List (List Nat):=groups [([],(starts 353 7 0x7f)), ([32,64,94],[1,3,102,109,111,118,120,127,129,228,235,237,244,246,253,255]), ([32,64,96],[104,106,113,115,122,124,230,232,239,241,248,250]), ([30,62,94],[2,4,101,103,110,112,119,121,128,130,227,229,236,238,245,247,254,256]), ([32,62,94],[6,105,107,114,116,123,125,132,231,233,240,242,249,251,258]), ([32,62],[8,15,17,24,26]), ([32,64],(starts 5 26 0x2954aa5)), ([30,62],[11,13,20,22,29,31])]
private theorem valid3 : Cover.good 360 2 61 15 353 92 false bins3:=by decide +kernel
private def bins4 : List (List Nat):=groups [([],(starts 350 10 0x3fd)), ([44,90,134],(starts 2 214 0x2a954aa552a90000000000000000000000000000000002a954aa55)), ([46,90,136],(starts 1 212 0xa954aa552a80000000000000000000000000000000000a954aa55)), ([46,90],[34,37,39,41,43]), ([44,90],[38,40,42,44])]
private theorem valid4 : Cover.good 360 2 76 22 350 90 false bins4:=by decide +kernel
private def bins5 : List (List Nat):=groups [([],(starts 348 12 0xff7)), ([42,86,128,170],(starts 134 44 0x8140a050281)), ([42,86,128,172],[136,145,154,163,172]), ([44,86,128,172],(starts 138 37 0x1028140a05)), ([44,86,130,172],[142,151,160,169]), ([42,84,128,170],(starts 137 39 0x5028140a05)), ([42,84,128],[2,4]), ([42,86],(starts 6 37 0x10a8542a15)), ([44,86],(starts 7 35 0x50a8542a1)), ([42,84],[11,13,20,22,29,31,38,40]), ([42,86,128],[1]), ([44,86,128],[3,5])]
private theorem valid5 : Cover.good 360 2 98 21 348 88 false bins5:=by decide +kernel
private def bins6 : List (List Nat):=groups [([],(starts 350 10 0x3fd)), ([42,84,128,170,214],[94,103,112,121,130]), ([42,86,128,170,214],(starts 96 39 0x5028140a05)), ([42,86,128,172,214],[100,109,118,127]), ([44,86,128,172,214],(starts 95 37 0x140a050281)), ([44,86,130,172,214],[97,106,115,124,133]), ([42,84,128,170,212],[101,110,119,128,137]), ([42,84],[2,4]), ([42,86],[1,6]), ([42],(starts 8 35 0x56ab55aad)), ([44],(starts 12 30 0x28542a15)), ([44,86],[3,5,7])]
private theorem valid6 : Cover.good 360 2 119 21 350 86 false bins6:=by decide +kernel
private def bins7 : List (List Nat):=groups [([],(starts 323 37 0x1feff7fbfd)), ([4,8,12],(starts 2 309 0x140005008140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05)), ([4,10],[309]), ([6,10],[295,311]), ([4,8],[283,299]), ([4],[1,3])]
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
end TargetSums.FreeGrid.Grid.OmittedCover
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
end TargetSums.FreeGrid.Grid.SiteCharges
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
end TargetSums.FreeGrid.Grid.ShortEdges
namespace TargetSums.FreeGrid.Grid.ShortEdges
open PackedPairs
theorem partition (xs:List Nat) (p:Nat→Bool):
    (xs.filter p).length+(xs.filter (fun x=>!p x)).length=xs.length:=by
  simpa using (List.filter_append_perm p xs).length_eq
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
def below (T:Nat) (xs:List Nat):=xs.filter (fun v=>decide (v<T))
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
namespace TargetSums.FreeGrid.Grid.ShapeCounts
open PackedPairs ShortEdges ClusterPacking
theorem split (ss:List Nat) (z:Nat):
    (IntervalCharge.below z ss).length+(ss.filter (fun v=>!decide (v<z))).length=ss.length:=by
  simpa [IntervalCharge.below] using (List.filter_append_perm (fun v:Nat=>decide (v<z)) ss).length_eq
theorem rangePart {xs ys:List Nat} (inc:xs⊆ys) (T:Nat):
    IntervalCharge.below T xs⊆IntervalCharge.below T ys:=by
  intro v h
  exact List.mem_filter.mpr ⟨inc (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
end TargetSums.FreeGrid.Grid.ShapeCounts
namespace TargetSums.FreeGrid.Grid.ShapeDispatch
open PackedPairs
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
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
theorem keep {xs seed:List Nat} {size:Nat} (nd:xs.Nodup) (large:size≤xs.length)
    (sd:seed.Nodup) (sub:seed⊆xs) (small:seed.length≤size):
    ∃all:List Nat,all.Nodup ∧ all⊆xs ∧ all.length=size ∧ seed⊆all:=by
  obtain ⟨pool,pm⟩:=extract sd sub
  let all:=seed++pool.take (size-seed.length)
  have ct:=pm.length_eq
  rw [List.length_append] at ct
  have part:all.Sublist (seed++pool):=(List.take_sublist ..).append_left _
  refine ⟨all,part.nodup (pm.nodup_iff.mp nd),fun v h=>pm.symm.subset (part.subset h),?_,fun v h=>List.mem_append_left _ h⟩
  simp only [all,List.length_append,List.length_take];omega
end TargetSums.FreeGrid.Grid.ShapeDispatch
namespace TargetSums.FreeGrid.Grid.ParityPacking
open ClusterPacking
def NoBand (a b:Nat) (xs:List Nat):Prop:=
  ∀x∈xs,∀y∈xs,∀g,b≤g→g≤a+1→y≠x+2*g
def weight (tight:Bool) (t:Nat):Nat:=if tight then (t+1)/2 else t
theorem classBound {xs:List Nat} {a b z w p:Nat} (tight:Bool)
    (nd:xs.Nodup) (par:∀v∈xs,v%2=p) (bounds:∀v∈xs,z≤v ∧ v<z+w)
    (pos:0<b) (fit:b≤a+1) (no:NoBand a b xs) (apart:tight=true→∀v∈xs,v+2∉xs):
    xs.length≤cost (weight tight) a b ((w+1)/2):=by
  let norm:=xs.map (fun v=>v/2)
  have ndn:norm.Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq;have ex:=par x hx;have ey:=par y hy;exact ne (by omega)))
  have geom:Geometry (weight tight) norm:=by
    cases tight with
    | false=>exact ordinary norm
    | true=>
      apply separated
      intro x hx hy
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
      obtain ⟨u,hu,h⟩:=List.mem_map.mp hy
      have ev:=par v hv;have eu:=par u hu
      exact apart rfl v hv ((show u=v+2 by omega) ▸ hu)
  have one:=count (xs:=norm) geom fit ndn (fun _ h=>h) ((z+1-p)/2) ((w+1)/2)
  have bound (t) (ht:t∈norm): (z+1-p)/2≤t ∧ t<(z+1-p)/2+(w+1)/2:=by
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ht
    have mm:=par v hv;have vv:=bounds v hv;omega
  have narrow:Narrow a b norm:=by
    intro x hx y hy lb ub
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hy
    have pv:=par v hv;have pu:=par u hu
    exact no v hv u hu (u/2-v/2) lb ub (by omega)
  simpa [norm] using one bound narrow
theorem bound {xs:List Nat} {a b z w:Nat} (tight:Bool)
    (nd:xs.Nodup) (bounds:∀v∈xs,z≤v ∧ v<z+w) (pos:0<b) (fit:b≤a+1)
    (no:NoBand a b xs) (apart:tight=true→∀v∈xs,v+2∉xs):
    xs.length≤2*cost (weight tight) a b ((w+1)/2):=by
  let ev:=xs.filter (fun v=>decide (v%2=0))
  let od:=xs.filter (fun v=>!decide (v%2=0))
  have tot:ev.length+od.length=xs.length:=by
    simpa [ev,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) xs).length_eq
  have each (ys:List Nat) (sub:ys.Sublist xs) (p:Nat) (par:∀v∈ys,v%2=p):
      ys.length≤cost (weight tight) a b ((w+1)/2):=
    classBound tight (sub.nodup nd) par (fun v hv=>bounds v (sub.subset hv)) pos fit
      (fun x hx y hy=>no x (sub.subset hx) y (sub.subset hy))
      (fun eq v hv h=>apart eq v (sub.subset hv) (sub.subset h))
  have e:=each ev List.filter_sublist 0 (fun _ h=>of_decide_eq_true (List.mem_filter.mp h).2)
  have o:=each od List.filter_sublist 1 (by
    intro v hv
    have prop:v∈xs ∧ v%2≠0:=by simpa [od] using hv
    omega)
  omega
end TargetSums.FreeGrid.Grid.ParityPacking
namespace TargetSums.FreeGrid.Grid.ParityShapeCounts
open PackedPairs ShortEdges ClusterPacking ParityPacking
open ShapeCounts (split rangePart)
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
local instance : Policy:=⟨120,true⟩
theorem edgesSub {d:Nat} {s y:List Nat} (sub:s⊆y) (no:¬Edges d y):¬Edges d s:=by
  rintro ⟨x,z,du,inc⟩
  exact no ⟨x,z,du,fun _ h=>sub (inc h)⟩
def band (a b w:Nat):=min (capacity w (2*b) (reachWidth a b 2)) (CyclicCapacity.bound w 2 a b)
theorem wheel {ss:List Nat} {z w a b:Nat} (nd:ss.Nodup) (ge:12≤z) (width:w≤360)
    (pos:0<b) (fit:b≤a+1) (bounds:∀v∈ss,z≤v ∧ v<z+w) (no:NoBand a b ss):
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
  obtain ⟨x,y,g,rest,pm,eq,lb,ub,_⟩:=wheel_pair (a:=a) (d:=2) (b:=b) (span:=w) fr (fun _ _=>Or.inl rfl)
    (by decide) pos fit (fun v hv=>by have e:=bound v hv;change v-12<w;omega) (by simpa [band] using large)
  obtain ⟨v,hv,ex⟩:=List.mem_map.mp (show x∈ys from pm.symm.subset (by simp))
  obtain ⟨u,hu,ey⟩:=List.mem_map.mp (show y∈ys from pm.symm.subset (by simp))
  have vb:=bounds v hv;have uv:=bounds u hu
  exact no v hv u hu g lb ub (by omega)
def ordinaryCap (low z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min w (min ((w+1)/2+1) ((k+2)/3+(w-k+1)/2+2))
theorem ordinaryCap_count {all xs:List Nat} {low z hi:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (one:¬Edges 1 all) (two:¬Edges 2 (IntervalCharge.below low all)) (bounds:∀v∈xs,z≤v ∧ v<hi):
    xs.length≤ordinaryCap low z hi:=by
  let w:=hi-z
  let k:=min low hi-z
  have plain:=ordinary xs xs nd (fun _ h=>h) z w (fun v hv=>by have h:=bounds v hv;dsimp [w];omega)
  obtain ⟨core,sub,room,apart⟩:=erase 1 (by decide) xs nd (edgesSub inc one)
  have cn:=sub.nodup nd
  have inside:core⊆xs:=sub.subset
  have cb (v) (hv:v∈core):z≤v ∧ v<z+w:=by have m:=bounds v (inside hv);dsimp [w];omega
  have outer:=separated apart core cn (fun _ h=>h) z w cb
  let aa:=IntervalCharge.below low core
  let bb:=core.filter (fun v=>!decide (v<low))
  have tot:aa.length+bb.length=core.length:=split core low
  have ai:aa⊆core:=List.filter_sublist.subset
  have bi:bb⊆core:=List.filter_sublist.subset
  have ai2:aa⊆IntervalCharge.below low all:=rangePart (fun _ h=>inc (inside h)) low
  obtain ⟨inner,ss,ll,avoid⟩:=erase 2 (by decide) aa (List.filter_sublist.nodup cn) (edgesSub ai2 two)
  have ii:inner⊆core:=fun _ h=>ai (ss.subset h)
  have ib (v) (hv:v∈inner):z≤v ∧ v<z+k:=by
    have l:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from ss.subset hv)).2
    have d:=bounds v (inside (ii hv));dsimp [k];omega
  have sparse:=count_blocks (ss.nodup (List.filter_sublist.nodup cn)) (fun v=>(v-z)/3) 0 ((k+2)/3)
    (fun v hv=>by have h:=ib v hv;omega) (by
      intro x hx y hy eq
      have a:=ib x hx;have b:=ib y hy
      by_cases same:x=y
      · exact same
      rcases (show x+1=y ∨ x+2=y ∨ y+1=x ∨ y+2=x by omega) with r|r|r|r
      · exact False.elim (apart x (ii hx) (r ▸ ii hy))
      · exact False.elim (avoid x hx (r ▸ hy))
      · exact False.elim (apart y (ii hy) (r ▸ ii hx))
      · exact False.elim (avoid y hy (r ▸ hx)))
  have after:=separated apart bb (List.filter_sublist.nodup cn) bi (z+k) (w-k) (by
    intro v hv
    have e:v∈core ∧ ¬v<low:=by simpa [bb] using hv
    have d:=bounds v (inside e.1);dsimp [w,k];omega)
  change xs.length≤w at plain
  change core.length≤(w+1)/2 at outer
  change bb.length≤(w-k+1)/2 at after
  change xs.length≤min w (min ((w+1)/2+1) ((k+2)/3+(w-k+1)/2+2))
  omega
def pairCap (low a b z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min (ordinaryCap low z hi) (min (band a b w)
    (1+2*cost (weight true) a b ((k+1)/2)+2*cost (weight false) a b ((w-k+1)/2)))
theorem pairCap_count {all xs:List Nat} {low a b z hi:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (one:¬Edges 1 all) (two:¬Edges 2 (IntervalCharge.below low all))
    (z0:12≤z) (high:hi≤372) (pos:0<b) (fit:b≤a+1) (bounds:∀v∈xs,z≤v ∧ v<hi)
    (no:NoBand a b xs):xs.length≤pairCap low a b z hi:=by
  let k:=min low hi-z
  let aa:=IntervalCharge.below low xs
  let bb:=xs.filter (fun v=>!decide (v<low))
  have tot:aa.length+bb.length=xs.length:=split xs low
  have ai:aa⊆xs:=List.filter_sublist.subset
  have bi:bb⊆xs:=List.filter_sublist.subset
  obtain ⟨core,ss,ll,apart⟩:=erase 2 (by decide) aa (List.filter_sublist.nodup nd) (edgesSub (rangePart inc low) two)
  have ii:core⊆xs:=fun _ h=>ai (ss.subset h)
  have start:=ParityPacking.bound (xs:=core) true (ss.nodup (List.filter_sublist.nodup nd))
    (z:=z) (w:=k) (fun v hv=>by
        have f:=ss.subset hv;have e:=bounds v (ii hv)
        have l:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from f)).2
        dsimp [k];omega) pos fit (fun x hx y hy=>no x (ii hx) y (ii hy)) (fun _=>apart)
  have endB:=ParityPacking.bound (xs:=bb) false (List.filter_sublist.nodup nd)
    (z:=z+k) (w:=hi-z-k) (fun v hv=>by
        have e:v∈xs ∧ ¬v<low:=by simpa [bb] using hv
        have g:=bounds v e.1;dsimp [k];omega) pos fit (fun x hx y hy=>no x (bi hx) y (bi hy)) (by intro h;cases h)
  have cyc:=wheel nd (z:=z) (w:=hi-z) z0 (by omega) pos fit (fun v hv=>by have h:=bounds v hv;omega) no
  have ord:=ordinaryCap_count nd inc one two bounds
  change xs.length≤min (ordinaryCap low z hi) (min (band a b (hi-z)) (1+2*cost (weight true) a b ((k+1)/2)+2*cost (weight false) a b ((hi-z-k+1)/2)))
  exact Nat.le_min.mpr ⟨ord,Nat.le_min.mpr ⟨cyc,by omega⟩⟩
end TargetSums.FreeGrid.Grid.ParityShapeCounts
namespace TargetSums.FreeGrid.Grid.ParityShapePlan
open PackedPairs ShortEdges ParityShapeCounts
open ShapeCounts (split rangePart)
def endAt (t z r:Nat):=max z (min r t)
def region (low a b z r t limit:Nat):Nat:=
  let cut:=endAt t z r
  min limit (pairCap low a b z cut+ordinaryCap low cut r)
def Shape (T E F:Nat) (xs:List Nat):Prop:=
  (IntervalCharge.below T xs).length≤F ∧ (xs.filter (fun v=>!decide (v<T))).length≤119-E
theorem one {all xs:List Nat} {low a b z r t limit:Nat}
    (nd:xs.Nodup) (inc:xs⊆all) (single:¬Edges 1 all) (double:¬Edges 2 (IntervalCharge.below low all)) (l0:12≤z) (zr:z≤r) (endR:r≤372)
    (pos:0<b) (fit:b≤a+1) (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤limit)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→∀g,b≤g→g≤a+1→y≠x+2*g):
    xs.length≤region low a b z r t limit:=by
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
  have left:=pairCap_count (xs:=aa) (List.filter_sublist.nodup nd) (fun _ h=>inc (asi h)) single double l0 l pos fit aB
    (fun x hx y hy=>no x (asi hx) (aT x hx) y (asi hy) (aT y hy))
  have right:=ordinaryCap_count (xs:=bb) (List.filter_sublist.nodup nd) (fun _ h=>inc (bsi h)) single double (z:=cut) (hi:=r) (by
    intro v hv
    have e:v∈xs ∧ ¬v<cut:=by simpa [bb] using hv
    exact ⟨by omega,(geo v e.1).2⟩)
  change aa.length≤pairCap low a b z cut at left
  change bb.length≤ordinaryCap low cut r at right
  change xs.length≤min limit (pairCap low a b z cut+ordinaryCap low cut r)
  exact Nat.le_min.mpr ⟨size,by omega⟩
end TargetSums.FreeGrid.Grid.ParityShapePlan
namespace TargetSums.FreeGrid.Grid.SinglePlan
open PackedPairs ShapeCounts ShortEdges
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
open PackedPairs ShortEdges ParityPacking ClusterPacking ShapeCounts ParityShapeCounts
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
theorem ordinaryOdd {xs:List Nat} {z r:Nat} (nd:xs.Nodup)
    (odd:∀v∈xs,v%2=1) (bounds:∀v∈xs,z≤v ∧ v<r):xs.length≤(r-z+1)/2:=by
  exact count_blocks nd (fun v=>(v-z)/2) 0 ((r-z+1)/2) (by
    intro x hx;have e:=bounds x hx;omega) (by
    intro x hx y hy eq
    have m:=bounds x hx;have n:=bounds y hy;have a:=odd x hx;have b:=odd y hy
    omega)
def headCap (low a b z hi:Nat):Nat:=
  let w:=hi-z
  let k:=min low hi-z
  min ((w+1)/2) (1+cost (weight true) a b ((k+1)/2)+cost (weight false) a b ((w-k+1)/2))
theorem head {all xs:List Nat} {low a b z hi:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (odd:∀v∈xs,v%2=1) (two:¬Edges 2 (IntervalCharge.below low all)) (pos:0<b) (fit:b≤a+1)
    (bounds:∀v∈xs,z≤v ∧ v<hi) (no:NoBand a b xs):xs.length≤headCap low a b z hi:=by
  let k:=min low hi-z
  let aa:=IntervalCharge.below low xs
  let bb:=xs.filter (fun v=>!decide (v<low))
  have tot:aa.length+bb.length=xs.length:=split xs low
  have ai:aa⊆xs:=List.filter_sublist.subset
  have bi:bb⊆xs:=List.filter_sublist.subset
  obtain ⟨core,ss,ll,apart⟩:=erase 2 (by decide) aa (List.filter_sublist.nodup nd) (edgesSub (rangePart inc low) two)
  have ii:core⊆xs:=fun _ h=>ai (ss.subset h)
  have start:=ParityPacking.classBound (xs:=core) true (ss.nodup (List.filter_sublist.nodup nd))
    (fun v hv=>odd v (ii hv)) (z:=z) (w:=k) (fun v hv=>by
      have f:=ss.subset hv;have e:=bounds v (ii hv)
      have l:=of_decide_eq_true (List.mem_filter.mp (show v∈aa from f)).2
      dsimp [k];omega) pos fit (fun x hx y hy=>no x (ii hx) y (ii hy)) (fun _=>apart)
  have endB:=ParityPacking.classBound (xs:=bb) false (List.filter_sublist.nodup nd) (fun v hv=>odd v (bi hv))
    (z:=z+k) (w:=hi-z-k) (fun v hv=>by
      have e:v∈xs ∧ ¬v<low:=by simpa [bb] using hv
      have g:=bounds v e.1;dsimp [k];omega) pos fit (fun x hx y hy=>no x (bi hx) y (bi hy)) (by intro h;cases h)
  have plain:=ordinaryOdd nd odd bounds
  change xs.length≤min ((hi-z+1)/2) (1+cost (weight true) a b ((k+1)/2)+cost (weight false) a b ((hi-z-k+1)/2))
  exact Nat.le_min.mpr ⟨plain,by omega⟩
def area (low a b z r t:Nat):Nat:=
  let c:=SinglePlan.cut t z r
  headCap low a b z c+(r-c+1)/2
theorem count {all xs:List Nat} {low a b z r t:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (odd:∀v∈xs,v%2=1) (two:¬Edges 2 (IntervalCharge.below low all))
    (pos:0<b) (fit:b≤a+1) (bounds:∀v∈xs,z≤v ∧ v<r)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→∀g,b≤g→g≤a+1→y≠x+2*g):xs.length≤area low a b z r t:=by
  let c:=SinglePlan.cut t z r
  apply pieces (c:=c) nd bounds
  · intro ss un sub geo
    apply head un (fun _ h=>inc (sub h)) (fun _ h=>odd _ (sub h)) two pos fit geo
    have lt (v) (hv:v∈ss):v<t:=by have e:=geo v hv;dsimp [c,SinglePlan.cut] at e;omega
    exact fun x hx y hy=>no x (sub hx) (lt x hx) y (sub hy) (lt y hy)
  · intro ss un sub geo
    exact ordinaryOdd un (fun _ h=>odd _ (sub h)) geo
end TargetSums.FreeGrid.Grid.OddSegment
namespace TargetSums.FreeGrid.GridEven
open TargetSums.FreeGrid.PackedPairs Grid
variable [cfg:Setting] [pol:Policy]
private theorem placed_twice_sum (xs:List Nat) : (xs.map (2*·)).sum=2*xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
theorem placed_even_band {hi n o:Nat} (nhi:n≤hi)
    (route:List (Nat×Nat)) (check:cutTrip 1 route 1 2=true)
    (upper:let l:=H-(route.length+1)
           hi≤2*(l*EW+triangle l+EM))
    {c:Nat→Fin 3} {k:Fin 3} {all:List Nat} (stock:Grid.Stocked n c k all)
    (even:∀x∈all,x%2=0) (v:Nat) (low:2*v∈all) (next:2*(v+1)∈all) (lower:2*(v+tripCost 1 route)+o≤n) (reserve:(o=0 ∧ n%2=0) ∨ (n%2=1 ∧ o%2=1 ∧ 2*o<n ∧ c o=k)) :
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
  have hv:v∈vals:=List.mem_map.mpr ⟨2*v,low,by omega⟩
  have hn:v+1∈vals:=List.mem_map.mpr ⟨2*(v+1),next,by omega⟩
  have vn:[v,v+1].Nodup:=by simp
  have vs:[v,v+1]⊆vals:=by
    intro x hx;rcases (show x=v ∨ x=v+1 by simpa using hx) with e|e <;> subst x <;> assumption
  obtain ⟨pool,pm⟩:=extract vn vs
  have dis:=List.nodup_append.mp (pm.nodup_iff.mp un)
  have part:pool⊆vals:=fun x hx=>pm.symm.subset (List.mem_append_right _ hx)
  have newFrame:=fr.restrict part dis.2.1
  have chosen {x:Nat} (hx:x∈[v,v+1]):Made ok pool x:=by
    refine ⟨[x],by simp,?_,by simp⟩
    intro y hy;have eq:y=x:=by simpa using hy
    subst y
    exact ⟨(small x (vs hx)).1,fun z=>dis.2.2 x hx x z rfl⟩
  have start:Prog ok pool v 1 1:=by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i
    · simpa using chosen (x:=v) (by simp)
    · simpa using chosen (x:=v+1) (by simp)
  have card:=pm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at card
  obtain ⟨ys,top,fy,sz,_,cost,prog,saved,len,sum,clean,sub⟩:=run_cut (d:=1) (by decide) route 1 2 check newFrame
    (fun x hx=>(small x (part hx)).2.2.2) (by omega) start
  have interval : ∀ z,top≤z → z≤top+EM → Made ok ys z:=by
    intro z a b
    have h:=prog (z-top) (by omega)
    simp only [Nat.one_mul] at h
    exact (show top+(z-top)=z by omega) ▸ h
  have total:=absorb (show top+EM≤top+EM from Nat.le_refl _) fy.nodup
    (fun x hx=>⟨fy.good x hx,by have z:=fy.bound x hx;simp only [Nat.mul_one] at z;omega⟩) interval
  let L:=H-(route.length+1)
  have full:(v::(saved++ys)).Nodup:=List.nodup_cons.mpr ⟨fun h=>dis.2.2 v (by simp) v (sub h) rfl,clean⟩
  have size:L≤(v::(saved++ys)).length:=by dsimp [L];rw [List.length_append,len];omega
  have mass:=distinct_weight (w:=EW) full (fun x hx=>by
    rcases List.mem_cons.mp hx with e|h
    · exact e ▸ (small v hv).2.1
    · exact (small x (part (sub h))).2.1)
  have wgt:=Nat.mul_le_mul_right EW size
  have tri:=triangle_mono size
  simp only [List.sum_cons,List.sum_append] at mass
  have vcap: v<EM:=(small v hv).2.2.1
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
    · rw [placed_twice_sum,sumxs];omega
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
    · rw [List.sum_cons,placed_twice_sum,sumxs];omega
end TargetSums.FreeGrid.GridEven
namespace TargetSums.FreeGrid.Grid.RemainingPairLimit
open ShortEdges
theorem low_edges {pool:List Nat} (nd:pool.Nodup) (many:105≤pool.length) (geo:∀v∈pool,12≤v ∧ v<372)
    (ev:∀v∈pool,v<228→v%2=0) (no:¬Edges 1 pool):Edges 2 (pool.filter (fun v=>decide (v<372))):=by
  apply Classical.byContradiction;intro none
  obtain ⟨a,asub,al,one⟩:=erase 1 (by decide) pool nd no
  have no2:¬Edges 2 (a.filter (fun v=>decide (v<372))):=by
    rintro ⟨i,j,u,p⟩;apply none;refine ⟨i,j,u,?_⟩
    intro v h;have f:=List.mem_filter.mp (p h);exact List.mem_filter.mpr ⟨asub.subset f.1,f.2⟩
  obtain ⟨core,cd,sub,cl,two⟩:=restricted (asub.nodup nd) 2 (by decide) 372 no2
  let box:=fun v:Nat=>if v<228 then (v-12)/4 else if v<372 then 54+(v-228)/3 else 102+(v-372)/2
  have into:core⊆pool:=fun v h=>asub.subset (sub h)
  have bound:core.length≤102:=count_blocks cd box 0 102 (fun v hv=>by
    have e:=geo v (into hv);by_cases a:v<228 <;> by_cases b:v<372 <;> simp [box,a,b] <;> omega) (by
      intro x hx y hy eq
      have px:=geo x (into hx);have py:=geo y (into hy);have ex:=ev x (into hx);have ey:=ev y (into hy)
      have diff:x=y ∨ x+1=y ∨ y+1=x ∨ (x+2=y ∧ y<372) ∨ (y+2=x ∧ x<372):=by
        by_cases l:x<228 <;> by_cases r:y<228 <;> by_cases m:x<372 <;> by_cases t:y<372 <;> simp [box,l,r,m,t] at eq <;> omega
      rcases diff with e|e|e|⟨e,h⟩|⟨e,h⟩
      · exact e
      · exact False.elim (one x (sub hx) (sub (e ▸ hy)))
      · exact False.elim (one y (sub hy) (sub (e ▸ hx)))
      · exact False.elim (two x hx (by omega) (e ▸ hy))
      · exact False.elim (two y hy (by omega) (e ▸ hx)))
  omega
end TargetSums.FreeGrid.Grid.RemainingPairLimit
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
namespace TargetSums.FreeGrid.Grid.WholeOdd275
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
instance (pool:List Nat) (n h:Nat) (p:Plan):Decidable (valid pool n h p):=by unfold valid;infer_instance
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
def sites:=(List.range' 276 96).filter (fun v=>decide (v%2=1))
private theorem unique:sites.Nodup:=by decide +kernel
private theorem size:sites.length=48:=by decide +kernel
private theorem omissions {od:List Nat} (nd:od.Nodup) (inc:od⊆sites) (many:38≤od.length):
    ∃miss:List Nat,miss.length≤10 ∧ ∀v∈sites,v∉miss→v∈od:=by
  obtain ⟨miss,perm⟩:=extract nd inc
  have ct:=perm.length_eq
  rw [List.length_append,size] at ct
  refine ⟨miss,by omega,?_⟩
  intro x hx apart
  exact (List.mem_append.mp (perm.subset hx)).resolve_right apart
theorem plain {n:Nat} (p:Plan) (ok:valid sites n 10 p) (od:List Nat) (nd:od.Nodup) (inc:od⊆sites) (many:38≤od.length):
    ∃xs:List Nat,xs.Nodup ∧ xs⊆od ∧ xs.sum=n:=by
  obtain ⟨miss,sz,live⟩:=omissions nd inc many
  obtain ⟨xs,nu,sub,apart,sm⟩:=make sites unique n 10 p ok miss sz
  exact ⟨xs,nu,fun v hv=>live v (sub hv) (apart v hv),sm⟩
theorem reserved {n:Nat} (good:List (Nat×Plan))
    (ok:∀g∈good,g.1≤n ∧ valid sites (n-g.1) 11 g.2)
    (cap:(sites.filter (fun z=>!((good.map Prod.fst).contains z))).length<38)
    (od:List Nat) (nd:od.Nodup) (inc:od⊆sites) (many:38≤od.length):
    ∃xs:List Nat,xs.Nodup ∧ xs⊆od ∧ xs.sum=n:=by
  have avail:∃g∈good,g.1∈od:=by
    apply Classical.byContradiction;intro none
    have into:od⊆sites.filter (fun z=>!((good.map Prod.fst).contains z)):=by
      intro v hv
      have no:v∉good.map Prod.fst:=by
        intro h;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp h;exact none ⟨g,hg,hv⟩
      exact List.mem_filter.mpr ⟨inc hv,by simpa using no⟩
    have e:=nd.length_le_of_subset into;omega
  obtain ⟨g,hg,hz⟩:=avail
  obtain ⟨miss,sz,live⟩:=omissions nd inc many
  obtain ⟨l,v⟩:=ok g hg
  obtain ⟨xs,nu,sub,apart,sm⟩:=make sites unique (n-g.1) 11 g.2 v (g.1::miss) (by simp;omega)
  refine ⟨g.1::xs,List.nodup_cons.mpr ⟨fun h=>apart _ h List.mem_cons_self,nu⟩,?_,?_⟩
  · intro x hx
    exact (List.mem_cons.mp hx).elim (fun e=>e ▸ hz) (fun h=>live x (sub h) (fun hm=>apart x h (List.mem_cons_of_mem _ hm)))
  · rw [List.sum_cons,sm];omega
end TargetSums.FreeGrid.Grid.WholeOdd275
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
theorem even_rescue136 {rest:List Nat} (nd:rest.Nodup) (many:116≤rest.length) (geo:∀v∈rest,12≤v ∧ v<372)
    (no:¬Edges 1 rest) (odd:¬∃v∈rest,v%2=1 ∧ v≤275):
    (∃a:Nat,a≤136 ∧ 2*a∈rest.filter (fun v=>decide (v%2=0)) ∧ 2*(a+1)∈rest.filter (fun v=>decide (v%2=0))) ∧
    ∃x∈rest,∃y∈rest,x≠y ∧ x%2=0 ∧ y%2=0 ∧ x+y=286:=by
  let hi:=rest.filter (fun v=>decide (276≤v))
  let lo:=rest.filter (fun v=>!decide (276≤v))
  have span:hi.length+lo.length=rest.length:=partition ..
  have cap:=SeparatedPrices.tail_count nd no 372 276 (fun v hv=>(geo v hv).2)
  change hi.length≤49 at cap
  have size:67≤lo.length:=by omega
  have inside (v:Nat) (hv:v∈lo):v∈rest ∧ 12≤v ∧ v≤275 ∧ v%2=0:=by
    have e:v∈rest ∧ ¬276≤v:=by simpa [lo] using hv
    have b:=geo v e.1
    have p:v%2≠1:=fun k=>odd ⟨v,e.1,k,by omega⟩
    exact ⟨e.1,b.1,by omega,by omega⟩
  have du:lo.Nodup:=List.filter_sublist.nodup nd
  constructor
  · apply Classical.byContradiction;intro none
    have separated (x y:Nat) (hx:x∈lo) (hy:y∈lo) (gap:x+2=y):False:=by
      have a:=inside x hx;have b:=inside y hy
      apply none;refine ⟨x/2,by omega,?_,?_⟩
      · rw [show 2*(x/2)=x by omega];exact List.mem_filter.mpr ⟨a.1,decide_eq_true a.2.2.2⟩
      · rw [show 2*(x/2+1)=y by omega];exact List.mem_filter.mpr ⟨b.1,decide_eq_true b.2.2.2⟩
    have bound:=count_blocks du (fun v=>(v-12)/4) 0 66 (fun v hv=>by have e:=inside v hv; omega) (by
      intro x hx y hy eq
      have a:=inside x hx;have b:=inside y hy
      rcases (show x=y ∨ x+2=y ∨ y+2=x by omega) with e|e|e
      · exact e
      · exact False.elim (separated x y hx hy e)
      · exact False.elim (separated y x hy hx e))
    omega
  · apply Classical.byContradiction;intro none
    have bound:=count_blocks du (fun v=>min v (286-v)/2) 6 66 (fun v hv=>by have b:=inside v hv;omega) (by
      intro x hx y hy eq
      have a:=inside x hx;have b:=inside y hy
      by_cases same:x=y
      · exact same
      · exact False.elim (none ⟨x,a.1,y,b.1,same,a.2.2.2,b.2.2.2,by omega⟩))
    omega
end TargetSums.FreeGrid.Grid.ShiftColor
namespace TargetSums.FreeGrid.Grid.FreeJointParity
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
    (width:182≤a) (checked:base≤n) (joined:base+z≤n+1) (floor:2731≤n) (ceiling:n≤6442) (near:n≤base+x+z)
    (prev:Prog ok (z::ys) base 2 a):Made ok [] n:=by
  have early:base≤n:=by omega
  by_cases was:base+420≤n
  · exact WiderParity.finish size nd good reserve odd zmax last width was near prev
  by_cases e:(n-base)%2=1
  · have rz:base+z≤n:=by omega
    let k:=(n-base-z)/2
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
  have dom:high⊆AdaptiveOddPairs.sites:=by
    intro v hv
    have m:v∈od ∧ 183<v:=by simpa [high] using hv
    have g:=go v m.1
    exact AdaptiveOddPairs.in_sites (by omega) (by omega) g.2.2.2
  obtain ⟨xs,ux,part,total⟩:=AdaptiveOddPairs.dense high (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) dom (by omega) n (by omega) ceiling
  exact ⟨xs,ux,fun v hv=>⟨(go v (sub (part hv))).1,by simp⟩,total⟩
end TargetSums.FreeGrid.Grid.FreeJointParity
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
namespace TargetSums.FreeGrid.Grid.ShiftColor
open PackedPairs ShortEdges
local instance : Setting := ⟨20,2,1,0,by decide,by decide⟩
private def moreEvenRoute:List (Nat×Nat):=[(1,150),(2,170),(3,167),(4,162),(7,171),(9,164),(14,168),(22,180),(32,180),(31,180),(60,180)]
theorem placedRich {n:Nat} (lo:4127≤n) (hi:n≤5903) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (an:all.Nodup) (large:119≤all.length) (sAll:Sites all c k)
    {xs:List Nat} (nd:xs.Nodup) (many:83≤xs.length) (sites:Sites xs c k) (even:∀v∈xs,v%2=0) (v:Nat) (small:v≤136) (v0:2*v∈xs) (v1:2*(v+1)∈xs):Represented n c:=by
  letI : Policy:=⟨83,true⟩
  have stock:Stocked n c k xs:=by
    refine ⟨many,nd,?_⟩
    intro v hv;have s:=sites v hv
    exact ⟨⟨by omega,by omega,s.2.2⟩,s.1,s.2.1,Or.inl rfl⟩
  have check:GridEven.cutTrip 1 moreEvenRoute 1 2=true:=by decide +kernel
  have lower:2*(136+GridEven.tripCost 1 moreEvenRoute)+371≤4127:=by decide +kernel
  have upper:5903≤2*((H-(moreEvenRoute.length+1))*GridEven.EW+triangle (H-(moreEvenRoute.length+1))+GridEven.EM):=by decide +kernel
  have per:2*(v+GridEven.tripCost 1 moreEvenRoute)+371≤n:=by omega
  by_cases parity:n%2=0
  · exact GridEven.placed_even_band (o:=0) hi moreEvenRoute check upper stock even v v0 v1 (by omega) (Or.inl ⟨rfl,parity⟩)
  by_cases odd:∃z∈all,z%2=1
  · obtain ⟨z,mem,par⟩:=odd
    have h:=sAll z mem
    exact GridEven.placed_even_band (o:=z) hi moreEvenRoute check upper stock even v v0 v1 (by omega) (Or.inr ⟨by omega,par,by omega,h.2.2⟩)
  exact evenStock119 (by omega) (by omega) an large sAll (fun v hv=>by
    have bad:¬v%2=1:=fun h=>odd ⟨v,hv,h⟩
    omega)
end TargetSums.FreeGrid.Grid.ShiftColor
namespace TargetSums.FreeGrid.Grid.WholeOdd275
namespace PairIntervals

private theorem site_of {x : Nat} (lo : 277 ≤ x) (hi : x ≤ 371) (odd : x % 2 = 1) :
    x ∈ sites := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, decide_eq_true odd⟩

-- The first k admissible left endpoints have distinct partners at the other end.
private theorem enough_slots {s k : Nat} (lo : 552 + 4*k ≤ s)
    (hi : s + 4*k ≤ 744) (even : s%2=0) : k ≤ slots sites s := by
  let start := max 277 (s-371)
  have bounds (i : Nat) (pos : i < k) :
      let x := start + 2*i
      277 ≤ x ∧ x ≤ 371 ∧ x%2=1 ∧ 277 ≤ s-x ∧ s-x ≤ 371 ∧ (s-x)%2=1 ∧ x < s-x := by
    dsimp only
    by_cases side : s-371 ≤ 277
    · have h : start=277 := Nat.max_eq_left side
      rw [h]; omega
    · have h : start=s-371 := Nat.max_eq_right (by omega)
      rw [h]; omega
  have included : List.range' start k 2 ⊆ lefts sites s := by
    intro x hx
    obtain ⟨i,pos,rfl⟩ := List.mem_range'.mp hx
    obtain ⟨a,b,c,d,e,f,g⟩ := bounds i pos
    exact List.mem_filter.mpr ⟨site_of a b c, decide_eq_true ⟨g,site_of d e f⟩⟩
  have unique : (List.range' start k 2).Nodup := List.nodup_range' 2 (by decide)
  simpa only [List.length_range', slots] using unique.length_le_of_subset included

-- Use b pairs of price v and one at the remainder. Each price is even.
private def route (b minU minV maxV t : Nat) : Plan :=
  let v := min maxV (minV + 2*((t - (minU+b*minV))/(2*b)))
  ⟨t-b*v,1,v,b⟩

private theorem reserve_interval (start lo hi : Nat) (plan : Nat → Plan)
    (ok : ∀ t, lo ≤ t → t ≤ hi → t%2=0 → valid sites t 11 (plan t))
    (oddStart : start%2=1)
    (inside : (sites.filter (fun z=>!((List.range' start 11 2).contains z))).length < 38)
    {n : Nat} (low : lo+start+20 ≤ n) (high : n ≤ hi+start) (odd : n%2=1)
    (od : List Nat) (nd : od.Nodup) (inc : od⊆sites) (many : 38≤od.length) :
    ∃ xs : List Nat, xs.Nodup ∧ xs⊆od ∧ xs.sum=n := by
  let opts := (List.range' start 11 2).map (fun z => (z, plan (n-z)))
  apply reserved opts ?_ ?_ od nd inc many
  · intro item mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,num,e⟩ := List.mem_range'.mp hz
    exact ⟨by dsimp; omega, ok _ (by omega) (by omega) (by omega)⟩
  · simpa [opts,List.map_map,Function.comp_def] using inside

private theorem prices10_7 (t : Nat) (low : 4340 ≤ t) (high : t ≤ 4732) (even : t%2=0) :
    valid sites t 10 (route 6 596 624 672 t) := by
  let s := min 672 (624 + 2*((t-4340)/12))
  have arithmetic : 624 ≤ s ∧ s ≤ 672 ∧ s%2=0 ∧ 596 ≤ t-6*s ∧ t-6*s ≤ 700
      ∧ (t-6*s)%2=0 ∧ 6*s ≤ t := by
    dsimp only [s]
    by_cases top : 672 ≤ 624 + 2*((t-4340)/12)
    · rw [Nat.min_eq_left top]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  obtain ⟨sa,sb,sc,ua,ub,uc,total⟩ := arithmetic
  change 10+1 ≤ slots sites (t-6*s) ∧ 10+2*1+6 ≤ slots sites s ∧ 1*(t-6*s)+6*s=t
  exact ⟨enough_slots (by omega) (by omega) uc, enough_slots (by omega) (by omega) sc, by omega⟩

private theorem prices10_8 (t : Nat) (low : 4992 ≤ t) (high : t ≤ 5376) (even : t%2=0) :
    valid sites t 10 (route 7 596 628 668 t) := by
  let s := min 668 (628 + 2*((t-4992)/14))
  have arithmetic : 628 ≤ s ∧ s ≤ 668 ∧ s%2=0 ∧ 596 ≤ t-7*s ∧ t-7*s ≤ 700
      ∧ (t-7*s)%2=0 ∧ 7*s ≤ t := by
    dsimp only [s]
    by_cases top : 668 ≤ 628 + 2*((t-4992)/14)
    · rw [Nat.min_eq_left top]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  obtain ⟨sa,sb,sc,ua,ub,uc,total⟩ := arithmetic
  change 10+1 ≤ slots sites (t-7*s) ∧ 10+2*1+7 ≤ slots sites s ∧ 1*(t-7*s)+7*s=t
  exact ⟨enough_slots (by omega) (by omega) uc, enough_slots (by omega) (by omega) sc, by omega⟩

private theorem prices10_9 (t : Nat) (low : 5652 ≤ t) (high : t ≤ 6012) (even : t%2=0) :
    valid sites t 10 (route 8 596 632 664 t) := by
  let s := min 664 (632 + 2*((t-5652)/16))
  have arithmetic : 632 ≤ s ∧ s ≤ 664 ∧ s%2=0 ∧ 596 ≤ t-8*s ∧ t-8*s ≤ 700
      ∧ (t-8*s)%2=0 ∧ 8*s ≤ t := by
    dsimp only [s]
    by_cases top : 664 ≤ 632 + 2*((t-5652)/16)
    · rw [Nat.min_eq_left top]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  obtain ⟨sa,sb,sc,ua,ub,uc,total⟩ := arithmetic
  change 10+1 ≤ slots sites (t-8*s) ∧ 10+2*1+8 ≤ slots sites s ∧ 1*(t-8*s)+8*s=t
  exact ⟨enough_slots (by omega) (by omega) uc, enough_slots (by omega) (by omega) sc, by omega⟩

private theorem prices11_6 (t : Nat) (low : 3720 ≤ t) (high : t ≤ 4056) (even : t%2=0) :
    valid sites t 11 (route 5 600 624 672 t) := by
  let s := min 672 (624 + 2*((t-3720)/10))
  have arithmetic : 624 ≤ s ∧ s ≤ 672 ∧ s%2=0 ∧ 600 ≤ t-5*s ∧ t-5*s ≤ 696
      ∧ (t-5*s)%2=0 ∧ 5*s ≤ t := by
    dsimp only [s]
    by_cases top : 672 ≤ 624 + 2*((t-3720)/10)
    · rw [Nat.min_eq_left top]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  obtain ⟨sa,sb,sc,ua,ub,uc,total⟩ := arithmetic
  change 11+1 ≤ slots sites (t-5*s) ∧ 11+2*1+5 ≤ slots sites s ∧ 1*(t-5*s)+5*s=t
  exact ⟨enough_slots (by omega) (by omega) uc, enough_slots (by omega) (by omega) sc, by omega⟩

private theorem prices11_7 (t : Nat) (low : 4368 ≤ t) (high : t ≤ 4704) (even : t%2=0) :
    valid sites t 11 (route 6 600 628 668 t) := by
  let s := min 668 (628 + 2*((t-4368)/12))
  have arithmetic : 628 ≤ s ∧ s ≤ 668 ∧ s%2=0 ∧ 600 ≤ t-6*s ∧ t-6*s ≤ 696
      ∧ (t-6*s)%2=0 ∧ 6*s ≤ t := by
    dsimp only [s]
    by_cases top : 668 ≤ 628 + 2*((t-4368)/12)
    · rw [Nat.min_eq_left top]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  obtain ⟨sa,sb,sc,ua,ub,uc,total⟩ := arithmetic
  change 11+1 ≤ slots sites (t-6*s) ∧ 11+2*1+6 ≤ slots sites s ∧ 1*(t-6*s)+6*s=t
  exact ⟨enough_slots (by omega) (by omega) uc, enough_slots (by omega) (by omega) sc, by omega⟩

private theorem prices11_8 (t : Nat) (low : 5024 ≤ t) (high : t ≤ 5344) (even : t%2=0) :
    valid sites t 11 (route 7 600 632 664 t) := by
  let s := min 664 (632 + 2*((t-5024)/14))
  have arithmetic : 632 ≤ s ∧ s ≤ 664 ∧ s%2=0 ∧ 600 ≤ t-7*s ∧ t-7*s ≤ 696
      ∧ (t-7*s)%2=0 ∧ 7*s ≤ t := by
    dsimp only [s]
    by_cases top : 664 ≤ 632 + 2*((t-5024)/14)
    · rw [Nat.min_eq_left top]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  obtain ⟨sa,sb,sc,ua,ub,uc,total⟩ := arithmetic
  change 11+1 ≤ slots sites (t-7*s) ∧ 11+2*1+7 ≤ slots sites s ∧ 1*(t-7*s)+7*s=t
  exact ⟨enough_slots (by omega) (by omega) uc, enough_slots (by omega) (by omega) sc, by omega⟩

theorem covers {n : Nat} (low : 4402 ≤ n) (high : n ≤ 5903) (od : List Nat) (nd : od.Nodup) (inc : od⊆sites) (many : 38≤od.length) :
    ∃ xs : List Nat, xs.Nodup ∧ xs⊆od ∧ (xs.sum=n ∨ xs.sum+286=n) := by
  by_cases even : n%2=0
  · by_cases below4732 : n ≤ 4732
    · obtain ⟨xs,du,sub,sm⟩ := plain _ (prices10_7 n (by omega) (by omega) (by omega)) od nd inc many
      exact ⟨xs,du,sub,Or.inl sm⟩
    by_cases below5018 : n ≤ 5018
    · obtain ⟨xs,du,sub,sm⟩ := plain _ (prices10_7 (n-286) (by omega) (by omega) (by omega)) od nd inc many
      exact ⟨xs,du,sub,Or.inr (by omega)⟩
    by_cases below5376 : n ≤ 5376
    · obtain ⟨xs,du,sub,sm⟩ := plain _ (prices10_8 n (by omega) (by omega) (by omega)) od nd inc many
      exact ⟨xs,du,sub,Or.inl sm⟩
    by_cases below5662 : n ≤ 5662
    · obtain ⟨xs,du,sub,sm⟩ := plain _ (prices10_8 (n-286) (by omega) (by omega) (by omega)) od nd inc many
      exact ⟨xs,du,sub,Or.inr (by omega)⟩
    obtain ⟨xs,du,sub,sm⟩ := plain _ (prices10_9 n (by omega) (by omega) (by omega)) od nd inc many
    exact ⟨xs,du,sub,Or.inl sm⟩
  · have odd : n%2=1 := by omega
    by_cases below4693 : n ≤ 4693
    · obtain ⟨xs,du,sub,sm⟩ := reserve_interval 351 3720 4056 (route 5 600 624 672) prices11_6 (by decide) (by decide +kernel) (n:=(n-286)) (by omega) (by omega) (by omega) od nd inc many
      exact ⟨xs,du,sub,Or.inr (by omega)⟩
    by_cases below4981 : n ≤ 4981
    · obtain ⟨xs,du,sub,sm⟩ := reserve_interval 277 4368 4704 (route 6 600 628 668) prices11_7 (by decide) (by decide +kernel) (n:=n) (by omega) (by omega) (by omega) od nd inc many
      exact ⟨xs,du,sub,Or.inl sm⟩
    by_cases below5267 : n ≤ 5267
    · obtain ⟨xs,du,sub,sm⟩ := reserve_interval 277 4368 4704 (route 6 600 628 668) prices11_7 (by decide) (by decide +kernel) (n:=(n-286)) (by omega) (by omega) (by omega) od nd inc many
      exact ⟨xs,du,sub,Or.inr (by omega)⟩
    by_cases below5341 : n ≤ 5341
    · obtain ⟨xs,du,sub,sm⟩ := reserve_interval 351 4368 4704 (route 6 600 628 668) prices11_7 (by decide) (by decide +kernel) (n:=(n-286)) (by omega) (by omega) (by omega) od nd inc many
      exact ⟨xs,du,sub,Or.inr (by omega)⟩
    by_cases below5621 : n ≤ 5621
    · obtain ⟨xs,du,sub,sm⟩ := reserve_interval 277 5024 5344 (route 7 600 632 664) prices11_8 (by decide) (by decide +kernel) (n:=n) (by omega) (by omega) (by omega) od nd inc many
      exact ⟨xs,du,sub,Or.inl sm⟩
    obtain ⟨xs,du,sub,sm⟩ := reserve_interval 277 5024 5344 (route 7 600 632 664) prices11_8 (by decide) (by decide +kernel) (n:=(n-286)) (by omega) (by omega) (by omega) od nd inc many
    exact ⟨xs,du,sub,Or.inr (by omega)⟩
end PairIntervals
end TargetSums.FreeGrid.Grid.WholeOdd275
namespace TargetSums.FreeGrid.Grid.WholeOdd275
theorem foldedMixed {n:Nat} (lo:4402≤n) (hi:n≤4738) (od:List Nat) (nd:od.Nodup) (inc:od⊆sites) (many:38≤od.length):∃xs:List Nat,xs.Nodup ∧ xs⊆od ∧ (xs.sum=n ∨ xs.sum+286=n):=by
  exact PairIntervals.covers (by omega) (by omega) od nd inc many
end TargetSums.FreeGrid.Grid.WholeOdd275
namespace TargetSums.FreeGrid.Grid.EarlierParity
open PackedPairs ShortEdges
private theorem forget {ok:Nat→Prop} {s:Nat} {xs ys:List Nat}
    (sub:ys⊆xs) (m:Made ok xs s):Made ok ys s:=by
  obtain ⟨l,nd,good,total⟩:=m
  exact ⟨l,nd,fun x hx=>⟨(good x hx).1,fun h=>(good x hx).2 (sub h)⟩,total⟩
private theorem grow {ok:Nat→Prop} {a b:Nat} (xs:List Nat) (nd:xs.Nodup) (wide:139≤a)
    (small:∀v∈xs,ok v ∧ v%2=0 ∧ v≤280) (pg:Prog ok xs b 2 a):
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
private theorem selected {ok:Nat→Prop} {ys:List Nat} {a base z t:Nat} (xs:List Nat)
    (nd:xs.Nodup) (sub:xs⊆z::ys) (good:∀v∈xs,ok v)
    (le:xs.sum≤t) (hi:t≤xs.sum+2*a) (par:xs.sum%2=t%2)
    (prev:Prog ok (z::ys) base 2 a):Made ok [] (base+t):=by
  let j:=(t-xs.sum)/2
  have m:Made ok (xs++[]) (base+2*j):=forget (by simpa using sub) (prev j (by dsimp [j];omega))
  have hit:=add_selected m (by simpa using nd) (List.Sublist.refl xs) good
  exact (show base+2*j+xs.sum=base+t by dsimp [j];omega) ▸ hit
theorem finish {ok:Nat→Prop} {ys:List Nat} {a base z n:Nat}
    (size:87≤ys.length) (nd:ys.Nodup) (fresh:z∉ys) (good:∀v∈ys,ok v ∧ 12≤v ∧ v<372)
    (reserve:ok z) (odd:z%2=1) (zmax:z≤275) (width:139≤a)
    (floor:2731≤n) (ceiling:n≤6442) (spare:base+372≤n) (near:n≤base+285+z)
    (prev:Prog ok (z::ys) base 2 a):Made ok [] n:=by
  classical
  let t:=n-base
  have rel:base+t=n:=by dsimp [t];omega
  have lower:372≤t:=by omega
  have upper:t≤285+z:=by omega
  have members (v) (hv:v∈z::ys):ok v:=(List.mem_cons.mp hv).elim (fun e=>e ▸ reserve) (fun h=>(good v h).1)
  have single (v) (hv:v∈z::ys) (l:v≤t) (u:t≤v+278) (pr:v%2=t%2):Made ok [] n:=by
    have sub:[v]⊆z::ys:=by
      intro q h
      have e:q=v:=List.mem_singleton.mp h
      exact e ▸ hv
    apply rel ▸ selected [v] (by simp) sub (fun q h=>members q (sub h)) _ _ _ prev
    · simpa using l
    · simp;omega
    · simpa using pr
  have pair (v w:Nat) (hv:v∈z::ys) (hw:w∈z::ys) (ne:v≠w) (l:v+w≤t) (u:t≤v+w+278) (pr:(v+w)%2=t%2):Made ok [] n:=by
    have sub:[v,w]⊆z::ys:=by intro i hi; rcases (show i=v ∨ i=w by simpa using hi) with h|h <;> subst i <;> assumption
    apply rel ▸ selected [v,w] (by simp [ne]) sub (fun q h=>members q (sub h)) _ _ _ prev
    · simpa using l
    · simp;omega
    · simpa using pr
  have triple (v w:Nat) (hv:v∈ys) (hw:w∈ys) (ne:v≠w) (l:z+v+w≤t) (u:t≤z+v+w+278) (pr:(z+v+w)%2=t%2):Made ok [] n:=by
    have zv:z≠v:=fun e=>fresh (e ▸ hv)
    have zw:z≠w:=fun e=>fresh (e ▸ hw)
    have sub:[z,v,w]⊆z::ys:=by
      intro i hi
      rcases (show i=z ∨ i=v ∨ i=w by simpa using hi) with h|h|h <;> subst i <;> simp [hv,hw]
    apply rel ▸ selected [z,v,w] (by simp [ne,zv,zw]) sub (fun q h=>members q (sub h)) _ _ _ prev
    · simpa [Nat.add_assoc] using l
    · simp;omega
    · simpa [Nat.add_assoc] using pr
  let ev:=ys.filter (fun v=>decide (v%2=0))
  let od:=ys.filter (fun v=>!decide (v%2=0))
  have cut:ev.length+od.length=ys.length:=by
    simpa [ev,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) ys).length_eq
  have ge (v) (hv:v∈ev):v∈ys ∧ v%2=0:=by simpa [ev] using hv
  have go (v) (hv:v∈od):v∈ys ∧ v%2=1:=by
    have e:v∈ys ∧ v%2≠0:=by simpa [od] using hv
    exact ⟨e.1,by omega⟩
  have mem (v) (hv:v∈ys):v∈z::ys:=List.mem_cons_of_mem _ hv
  apply Classical.byContradiction
  intro no
  by_cases parity:t%2=1
  · have gap:278<t-z:=by
      by_cases h:278<t-z
      · exact h
      · exact False.elim (no (single z List.mem_cons_self (by omega) (by omega) (by omega)))
    have evenMin (v) (hv:v∈ev):t-z<v:=by
      have g:=ge v hv;have b:=good v g.1
      by_cases h:t-z<v
      · exact h
      · exact False.elim (no (pair z v List.mem_cons_self (mem _ g.1) (by omega) (by omega) (by omega) (by omega)))
    have oddMax (v) (hv:v∈od):v+278<t:=by
      have g:=go v hv;have b:=good v g.1
      by_cases h:v+278<t
      · exact h
      · exact False.elim (no (single v (mem _ g.1) (by omega) (by omega) (by omega)))
    have mixed (v e) (hv:v∈od) (he:e∈ev):t<v+e:=by
      have g:=go v hv;have b:=good v g.1
      have s:=ge e he;have low:=evenMin e he
      by_cases h:t<v+e
      · exact h
      · exact False.elim (no (pair v e (mem _ g.1) (mem _ s.1) (by omega) (by omega) (by omega) (by omega)))
    by_cases haveEven:∃e,e∈ev
    · obtain ⟨e,he⟩:=haveEven
      let key:=fun v:Nat=>if v%2=0 then v/2 else (t-v)/2
      have restrict (v) (hv:v∈ys):140≤key v ∧ key v<186:=by
        have info:=good v hv
        by_cases even:v%2=0
        · have low:=evenMin v (List.mem_filter.mpr ⟨hv,decide_eq_true even⟩)
          simp only [key,if_pos even];omega
        · have sel:v∈od:=by simpa [od] using And.intro hv even
          have mx:=oddMax v sel;have top:=mixed v e sel he;have eg:=good e (ge e he).1
          simp only [key,if_neg even];omega
      have unique (x:Nat) (hx:x∈ys) (y:Nat) (hy:y∈ys) (eq:key x=key y):x=y:=by
        have bx:=good x hx;have byy:=good y hy
        by_cases ex:x%2=0 <;> by_cases ey:y%2=0
        · simp [key,ex,ey] at eq;omega
        · have m:=mixed y x (by simpa [od] using And.intro hy ey) (by simpa [ev] using And.intro hx ex)
          simp [key,ex,ey] at eq;omega
        · have m:=mixed x y (by simpa [od] using And.intro hx ex) (by simpa [ev] using And.intro hy ey)
          simp [key,ex,ey] at eq;omega
        · simp [key,ex,ey] at eq;omega
      have cap:=count_blocks nd key 140 46 restrict unique
      omega
    · have none:ev=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun e h=>haveEven ⟨e,h⟩)
      have zero:ev.length=0:=by rw [none];rfl
      let small:=od.filter (fun v=>decide (v≤139))
      let high:=od.filter (fun v=>!decide (v≤139))
      have num:small.length+high.length=od.length:=by
        simpa [small,high] using (List.filter_append_perm (fun v:Nat=>decide (v≤139)) od).length_eq
      have few:small.length≤1:=by
        by_cases h:2≤small.length
        · obtain ⟨x,y,hx,hy,ne⟩:=ShiftOddSlide.first_two (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) h
          have xx:x∈od ∧ x≤139:=⟨(List.mem_filter.mp (show x∈small from hx)).1, of_decide_eq_true (List.mem_filter.mp (show x∈small from hx)).2⟩
          have yy:y∈od ∧ y≤139:=⟨(List.mem_filter.mp (show y∈small from hy)).1, of_decide_eq_true (List.mem_filter.mp (show y∈small from hy)).2⟩
          have gx:=go x xx.1;have gy:=go y yy.1
          have bx:=good x gx.1;have byy:=good y gy.1
          exact False.elim (no (triple x y gx.1 gy.1 ne (by omega) (by omega) (by omega)))
        · omega
      have info (v) (hv:v∈high):140≤v ∧ v≤281 ∧ v%2=1:=by
        have f:v∈od ∧ 139<v:=by simpa [high] using hv
        have mx:=oddMax v f.1;have g:=go v f.1
        exact ⟨by omega,by omega,g.2⟩
      have cap:=count_blocks (List.filter_sublist.nodup (List.filter_sublist.nodup nd):high.Nodup) (fun v=>v/2) 70 71
        (fun v hv=>by have g:=info v hv;omega)
        (by intro x hx y hy eq;have gx:=info x hx;have gy:=info y hy;omega)
      change high.length≤71 at cap
      omega
  · have even:t%2=0:=by omega
    have evenMax (v) (hv:v∈ev):v+278<t:=by
      have g:=ge v hv;have b:=good v g.1
      by_cases h:v+278<t
      · exact h
      · exact False.elim (no (single v (mem _ g.1) (by omega) (by omega) (by omega)))
    by_cases plenty:13≤ev.length
    · let pick:=ev.take 13
      have inc:pick.Sublist ev:=List.take_sublist ..
      have inY:pick.Sublist ys:=inc.trans List.filter_sublist
      have len:pick.length=13:=by simp [pick,List.length_take,Nat.min_eq_left plenty]
      have pn:=inY.nodup nd
      have vs (v) (hv:v∈pick):ok v ∧ v%2=0 ∧ 12≤v ∧ v≤280:=by
        have r:=inc.subset hv;have g:=ge v r;have b:=good v g.1;have m:=evenMax v r
        exact ⟨b.1,g.2,b.2.1,by omega⟩
      have pp:Prog ok pick base 2 a:=fun i hi=>forget (fun v hv=>mem _ (inY.subset hv)) (prev i hi)
      obtain ⟨w,eq,done⟩:=grow pick pn width (fun v hv=>⟨(vs v hv).1,(vs v hv).2.1,(vs v hv).2.2.2⟩) pp
      let vals:=pick.map (·/2)
      have vn:vals.Nodup:=List.pairwise_map.mpr (pn.imp_of_mem (by
        intro x y hx hy ne same;have fx:=vs x hx;have fy:=vs y hy;exact ne (by omega)))
      have wt:=distinct_weight (w:=6) vn (fun v hv=>by
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;have b:=vs x hx;omega)
      have vv:vals.length=13:=by simpa [vals] using len
      rw [vv] at wt
      change 156≤vals.sum at wt
      have twice (xs:List Nat) (evs:∀v∈xs,v%2=0):2*(xs.map (·/2)).sum=xs.sum:=by
        induction xs with
        | nil=>rfl
        | cons x xs ih=>
          have e:=evs x (by simp);have h:=ih (fun y hy=>evs y (List.mem_cons_of_mem _ hy))
          simp only [List.map_cons,List.sum_cons,Nat.mul_add];omega
      have sm:2*vals.sum=pick.sum:=twice pick (fun v hv=>(vs v hv).2.1)
      exact no ((show base+2*(t/2)=n by omega) ▸ done (t/2) (by omega))
    have oddMin (v) (hv:v∈od):t-z<v:=by
      have g:=go v hv;have b:=good v g.1
      by_cases h:t-z<v
      · exact h
      · exact False.elim (no (pair z v List.mem_cons_self (mem _ g.1) (fun e=>fresh (e ▸ g.1)) (by omega) (by omega) (by omega)))
    let low:=od.filter (fun v=>decide (v≤183))
    let high:=od.filter (fun v=>!decide (v≤183))
    have sizes:low.length+high.length=od.length:=by
      simpa [low,high] using (List.filter_append_perm (fun v:Nat=>decide (v≤183)) od).length_eq
    have few:low.length≤1:=by
      by_cases h:2≤low.length
      · obtain ⟨x,y,hx,hy,ne⟩:=ShiftOddSlide.first_two (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) h
        have xx:x∈od ∧ x≤183:=⟨(List.mem_filter.mp (show x∈low from hx)).1, of_decide_eq_true (List.mem_filter.mp (show x∈low from hx)).2⟩
        have yy:y∈od ∧ y≤183:=⟨(List.mem_filter.mp (show y∈low from hy)).1, of_decide_eq_true (List.mem_filter.mp (show y∈low from hy)).2⟩
        have gx:=go x xx.1;have gy:=go y yy.1
        have bx:=oddMin x xx.1;have byy:=oddMin y yy.1
        exact False.elim (no (pair x y (mem _ gx.1) (mem _ gy.1) ne (by omega) (by omega) (by omega)))
      · omega
    have dom:high⊆AdaptiveOddPairs.sites:=by
      intro v hv
      have h:v∈od ∧ 183<v:=by simpa [high] using hv
      have g:=go v h.1;have b:=good v g.1
      exact AdaptiveOddPairs.in_sites (by omega) (by omega) g.2
    obtain ⟨xs,ux,part,total⟩:=AdaptiveOddPairs.dense high (List.filter_sublist.nodup (List.filter_sublist.nodup nd)) dom (by omega) n floor ceiling
    exact no ⟨xs,ux,fun v hv=>⟨(good v (go v (List.mem_filter.mp (part hv)).1).1).1,by simp⟩,total⟩
end TargetSums.FreeGrid.Grid.EarlierParity
namespace TargetSums.FreeGrid.Grid.ParitySinglePlan
open PackedPairs ShortEdges ShapeCounts ParityShapeCounts
open SinglePlan (cut)
def region (low a b z r t lim:Nat):Nat:=
  let l:=cut (2*b) z r
  let h:=cut (2*a+4) z r
  min (ParityShapePlan.region low a b z r t lim)
    (ParityShapePlan.region low a b z l t lim+
      (OddSegment.area low a b l h t+ParityShapePlan.region low a b h r t lim))
theorem one {all xs:List Nat} {low a b z r t lim:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (single:¬Edges 1 all) (double:¬Edges 2 (IntervalCharge.below low all))
    (z0:12≤z) (zr:z≤r) (r1:r≤372) (pos:0<b) (fit:b≤a+1)
    (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤lim)
    (skip:∀v∈xs,∀g,v=2*g→b≤g→g≤a+1→False)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→∀g,b≤g→g≤a+1→y≠x+2*g):
    xs.length≤region low a b z r t lim:=by
  let l:=cut (2*b) z r
  let h:=cut (2*a+4) z r
  have zl:z≤l:=Nat.le_max_left ..
  have lh:l≤h:=by dsimp [l,h,SinglePlan.cut];omega
  have hr:h≤r:=by dsimp [h,SinglePlan.cut];omega
  have incCap (ss:List Nat) (un:ss.Nodup) (sub:ss⊆xs):ss.length≤lim:=Nat.le_trans (un.length_le_of_subset sub) size
  apply Nat.le_min.mpr
  refine ⟨ParityShapePlan.one nd inc single double z0 zr r1 pos fit geo size no,?_⟩
  apply OddSegment.pieces (c:=l) nd geo
  · intro ss un sub bd
    exact ParityShapePlan.one un (fun v hv=>inc (sub hv)) single double z0 zl (by omega) pos fit bd (incCap ss un sub)
      (fun x hx xt y hy yt=>no x (sub hx) xt y (sub hy) yt)
  · intro ss un sub bd
    apply OddSegment.pieces (c:=h) un bd
    · intro os ou osub geoO
      have inset:os⊆xs:=fun v hv=>sub (osub hv)
      apply OddSegment.count ou (fun v hv=>inc (inset hv)) _ double pos fit geoO
        (fun x hx xt y hy yt=>no x (inset hx) xt y (inset hy) yt)
      intro v hv
      have inner:=geoO v hv
      have outer:=geo v (inset hv)
      dsimp [l,h,SinglePlan.cut] at inner
      apply Classical.byContradiction
      intro ne
      have eq:v=2*(v/2):=by omega
      exact skip v (inset hv) (v/2) eq (by omega) (by omega)
    · intro far fu fs fg
      have inset:far⊆xs:=fun v hv=>sub (fs hv)
      exact ParityShapePlan.one fu (fun v hv=>inc (inset hv)) single double (by omega) hr r1 pos fit fg (incCap far fu inset)
        (fun x hx xt y hy yt=>no x (inset hx) xt y (inset hy) yt)
end TargetSums.FreeGrid.Grid.ParitySinglePlan
namespace TargetSums.FreeGrid.Grid.GiftsParityPlan
open PackedPairs ShortEdges ShapeCounts ParityShapeCounts
open SinglePlan (cut)
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
def region (low a b z r t lim:Nat):Nat:=
  let l:=cut b z r
  let h:=cut (a+2) z r
  min (ParitySinglePlan.region low a b z r t lim)
    (ParitySinglePlan.region low a b z l t lim + (min 2 (h-l) + ParitySinglePlan.region low a b h r t lim))
def bound (low T E F a b u:Nat):Nat:=
  min (region low a b 12 372 (12+u) 360)
      (region low a b 12 T (12+u) F+region low a b T 372 (12+u) (119-E))
theorem one {all xs:List Nat} {low a b z r t lim:Nat} (nd:xs.Nodup) (inc:xs⊆all)
    (single:¬Edges 1 all) (double:¬Edges 2 (IntervalCharge.below low all))
    (z0:12≤z) (zr:z≤r) (r1:r≤372) (pos:0<b) (fit:b≤a+1)
    (geo:∀v∈xs,z≤v ∧ v<r) (size:xs.length≤lim)
    (skip:∀v∈xs,∀g,v=2*g→b≤g→g≤a+1→False)
    (unique:∀x∈xs,∀y∈xs,b≤x→x≤a+1→b≤y→y≤a+1→x%2=y%2→x=y)
    (no:∀x∈xs,x<t→∀y∈xs,y<t→∀g,b≤g→g≤a+1→y≠x+2*g):
    xs.length≤region low a b z r t lim:=by
  let l:=cut b z r
  let h:=cut (a+2) z r
  have zl:z≤l:=Nat.le_max_left ..
  have lh:l≤h:=by dsimp [l,h,SinglePlan.cut];omega
  have hr:h≤r:=by dsimp [h,SinglePlan.cut];omega
  have subCap (ls:List Nat) (un:ls.Nodup) (sub:ls⊆xs):ls.length≤lim:=Nat.le_trans (un.length_le_of_subset sub) size
  have old {ss:List Nat} {j k:Nat} (un:ss.Nodup) (sub:ss⊆xs) (j0:12≤j) (jk:j≤k) (kr:k≤372)
      (loc:∀v∈ss,j≤v ∧ v<k):ss.length≤ParitySinglePlan.region low a b j k t lim:=
    ParitySinglePlan.one un (fun v hv=>inc (sub hv)) single double j0 jk kr pos fit loc (subCap ss un sub)
      (fun v hv=>skip v (sub hv)) (fun x hx xt y hy yt=>no x (sub hx) xt y (sub hy) yt)
  apply Nat.le_min.mpr
  refine ⟨old nd (fun _ e=>e) z0 zr r1 geo,?_⟩
  apply OddSegment.pieces (c:=l) nd geo
  · intro ss un sub loc;exact old un sub z0 zl (by omega) loc
  · intro ss un sub loc
    apply OddSegment.pieces (c:=h) un loc
    · intro ss2 nu ib loc2
      have toXs:ss2⊆xs:=fun v hv=>sub (ib hv)
      have lims (v) (hv:v∈ss2):b≤v ∧ v≤a+1:=by
        have e:=loc2 v hv;have f:=geo v (toXs hv);dsimp [l,h,SinglePlan.cut] at e;omega
      have small:=count_blocks nu (fun v=>v%2) 0 2 (by intros;omega) (fun x hx y hy eq=>
        unique x (toXs hx) y (toXs hy) (lims x hx).1 (lims x hx).2 (lims y hy).1 (lims y hy).2 eq)
      have span:=ClusterPacking.ordinary ss2 ss2 nu (fun _ e=>e) l (h-l)
        (fun v hv=>by have e:=loc2 v hv;omega)
      exact Nat.le_min.mpr ⟨small,span⟩
    · intro right d mem bd;exact old d (fun _ hv=>sub (mem hv)) (by omega) hr r1 bd
theorem pick {all xs:List Nat} {ok:Nat→Prop} {low T E F a b u:Nat}
    (fr:Frame ok 1 xs) (inc:xs⊆all) (geo:∀v∈all,12≤v ∧ v<372)
    (s0:12≤T) (s1:T≤372) (sh:ParityShapePlan.Shape T E F all)
    (single:¬Edges 1 all) (double:¬Edges 2 (IntervalCharge.below low all))
    (pos:0<b) (fit:b≤a+1) (many:bound low T E F a b u<xs.length):
    GiftsRoute.Free xs 2 a b ∨
      ∃x y g rest,xs.Perm (x::y::rest) ∧ y=x+2*g ∧ b≤g ∧ g≤a+1 ∧ x+2*b<W+u:=by
  by_cases free:GiftsRoute.Free xs 2 a b
  · exact Or.inl free
  right
  let hit:=∃x∈xs,x<12+u ∧ ∃y∈xs,y<12+u ∧ ∃g,b≤g ∧ g≤a+1 ∧ y=x+2*g
  by_cases present:hit
  · obtain ⟨x,hx,xt,y,hy,yt,g,lb,ub,eq⟩:=present
    have rm:y∈xs.erase x:=(List.mem_erase_of_ne (by omega)).mpr hy
    exact ⟨x,y,g,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase rm).cons x),eq,lb,ub,by change x+2*b<12+u;omega⟩
  have skip (v) (hv:v∈xs) (g) (eq:v=2*g) (lb:b≤g) (ub:g≤a+1):False:=free (GiftsRoute.one hv eq lb ub)
  have unique (x) (hx:x∈xs) (y) (hy:y∈xs) (l:b≤x) (u:x≤a+1) (l2:b≤y) (u2:y≤a+1) (par:x%2=y%2):x=y:=by
    apply Classical.byContradiction;intro ne
    exact free (GiftsRoute.two hx hy ne (g:=(x+y)/2) (by omega) (by omega) (by omega))
  have no (x) (hx:x∈xs) (xt:x<12+u) (y) (hy:y∈xs) (yt:y<12+u) (g) (lb:b≤g) (ub:g≤a+1) (eq:y=x+2*g):False:=
    present ⟨x,hx,xt,y,hy,yt,g,lb,ub,eq⟩
  have limited:xs.length≤360:=ClusterPacking.ordinary xs xs fr.nodup (fun _ h=>h) 12 360 (fun v hv=>geo v (inc hv))
  have full:=one fr.nodup inc single double (Nat.le_refl 12) (by decide) (Nat.le_refl 372) pos fit
    (fun v h=>geo v (inc h)) limited skip unique no
  let aa:=IntervalCharge.below T xs
  let bb:=xs.filter (fun v=>!decide (v<T))
  have sum:aa.length+bb.length=xs.length:=split xs T
  have ai:aa⊆xs:=List.filter_sublist.subset
  have bi:bb⊆xs:=List.filter_sublist.subset
  have an:aa.Nodup:=List.filter_sublist.nodup fr.nodup
  have bn:bb.Nodup:=List.filter_sublist.nodup fr.nodup
  have ac:=Nat.le_trans (an.length_le_of_subset (rangePart inc T)) sh.1
  have bs:bb⊆all.filter (fun v=>!decide (v<T)):=fun _ hv=>List.mem_filter.mpr ⟨inc (bi hv),(List.mem_filter.mp hv).2⟩
  have bc:=Nat.le_trans (bn.length_le_of_subset bs) sh.2
  have left:=one an (fun v h=>inc (ai h)) single double (Nat.le_refl 12) s0 s1 pos fit
    (fun v hv=>⟨(geo v (inc (ai hv))).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩) ac
    (fun v hv=>skip v (ai hv)) (fun x hx y hy=>unique x (ai hx) y (ai hy)) (fun x hx xt y hy yt=>no x (ai hx) xt y (ai hy) yt)
  have right:=one bn (fun v h=>inc (bi h)) single double s0 s1 (Nat.le_refl 372) pos fit
    (fun v hv=>by
      have e:v∈xs ∧ ¬v<T:=by simpa [bb] using hv
      exact ⟨by omega,(geo v (inc (bi hv))).2⟩) bc
    (fun v hv=>skip v (bi hv)) (fun x hx y hy=>unique x (bi hx) y (bi hy)) (fun x hx xt y hy yt=>no x (bi hx) xt y (bi hy) yt)
  exact False.elim (by unfold bound at many;omega)
end TargetSums.FreeGrid.Grid.GiftsParityPlan

namespace TargetSums.FreeGrid.Grid.SeparatedStock
open PackedPairs ShortEdges

private theorem twice_halves (xs : List Nat) :
    2 * (xs.map (fun x => x / 2)).sum ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sub_sum {xs ys : List Nat} (sub : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction sub with
  | slnil => simp
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem weight {xs : List Nat} (nd : xs.Nodup) (low : ∀ x ∈ xs, 12 ≤ x)
    (no : ¬Edges 1 xs) (many : 85 ≤ xs.length) : 7980 ≤ xs.sum := by
  obtain ⟨core, sub, room, apart⟩ := ShortEdges.erase 1 (by decide) xs nd no
  have ndh : (core.map (fun x => x / 2)).Nodup := by
    apply List.pairwise_map.mpr
    apply (sub.nodup nd).imp_of_mem
    intro x y hx hy ne eq
    change x / 2 = y / 2 at eq
    rcases (show x + 1 = y ∨ y + 1 = x by omega) with h | h
    · exact apart x hx (h ▸ hy)
    · exact apart y hy (h ▸ hx)
  have bound := distinct_weight (w := 6) ndh (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := low x (sub.subset hx)
    omega)
  simp only [List.length_map] at bound
  have tri := triangle_mono (show 84 ≤ core.length by omega)
  change 3486 ≤ triangle core.length at tri
  have halves := twice_halves core
  have total := sub_sum sub
  omega

end TargetSums.FreeGrid.Grid.SeparatedStock
namespace TargetSums.FreeGrid.Grid.ShortParity
open PackedPairs SiteCharges ShortEdges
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
theorem byRoute (n low up E F z:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372)
    (no:¬Edges 1 all) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 E F (all.erase z)) (before:¬Edges 2 (IntervalCharge.below low (all.erase z)))
    (after:Edges 2 (IntervalCharge.below up (all.erase z))) (earlyRoute:List (Nat×Nat))
    (okPrefix:SingleRoute.valid (GiftsParityPlan.bound low 216 E F) earlyRoute 2 115=true) (sizePrefix:earlyRoute.length≤14)
    (widthPrefix:endWidth earlyRoute 2=139) (fee:2*(up-3)+tripCost 2 earlyRoute+372≤4393):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  obtain ⟨x,y,ds,subset⟩:=after
  have allSeed (v) (hv:v∈[x,x+2,y,y+2]):v∈all.erase z ∧ v<up:=by
    simpa [IntervalCharge.below] using subset hv
  have un:[z,x,x+2,y,y+2].Nodup:=List.nodup_cons.mpr ⟨fun h=>nd.not_mem_erase (allSeed z h).1,ds⟩
  have inside:[z,x,x+2,y,y+2]⊆all:=by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun e=>e ▸ zp) (fun h=>List.mem_of_mem_erase (allSeed v h).1)
  have xc:=(allSeed (x+2) (by simp)).2
  have yc:=(allSeed (y+2) (by simp)).2
  have price:x+y≤2*(up-3):=by omega
  let ok:=fun v=>v∈all
  let free:=fun v=>ok v ∧ v≠z
  obtain ⟨pool,perm,prog,_,_⟩:=OddStarter.program (ok:=ok) all nd (fun _ h=>h) z x y un inside
  have zmax: z<372:=(bounds z zp).2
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
  have inBank:pool⊆all.erase z:=by
    intro v hv
    exact (List.mem_erase_of_ne (fr.good v hv).2).mpr (pu hv)
  have bankNo:¬Edges 1 (all.erase z):=by
    rintro ⟨x,y,u,t⟩
    exact no ⟨x,y,u,fun _ h=>List.mem_of_mem_erase (t h)⟩
  have choose {ss:List Nat} {a b u:Nat} (fr:Frame free 1 ss) (ins:ss⊆all.erase z) (pos:0<b)
      (fit:b≤a+1) (span:u≤360) (limit:GiftsParityPlan.bound low 216 E F a b u<ss.length):
      GiftsRoute.Free ss 2 a b ∨
      ∃x y g rest,ss.Perm (x::y::rest) ∧ y=x+2*g ∧ b≤g ∧ g≤a+1 ∧ x+2*b<W+u:=
    GiftsParityPlan.pick fr ins (fun v hv=>bounds v (List.mem_of_mem_erase hv)) (by decide) (by decide) sh bankNo before pos fit limit
  obtain ⟨earlyPool,prior,earlyFrame,esub,priorLen,priorLo,priorHi,_,pgPrior⟩:=
    GiftsRoute.run 2 (GiftsParityPlan.bound low 216 E F) (@choose) earlyRoute 2 115 okPrefix fr inBank (by omega) prog
  rw [widthPrefix] at pgPrior
  have upperPrior:prior+372≤n:=by omega
  have protect {ls:List Nat} {b len:Nat} (q:Prog free ls b 2 len):Prog ok (z::ls) b 2 len:=by
    intro i hi
    obtain ⟨l,nu,valid,sum⟩:=q i hi
    refine ⟨l,nu,fun v hv=>⟨(valid v hv).1.1,?_⟩,sum⟩
    intro hz;exact (List.mem_cons.mp hz).elim (valid v hv).1.2 (valid v hv).2
  by_cases close:n≤prior+285+z
  · have made:=EarlierParity.finish (a:=139) (by omega:87≤earlyPool.length) earlyFrame.nodup
        (fun h=>(earlyFrame.good z h).2 rfl) (fun v hv=>⟨(earlyFrame.good v hv).1,bounds v (earlyFrame.good v hv).1⟩)
        zp odd cheap (by decide) (by omega) (by omega) (by omega) close (protect pgPrior)
    obtain ⟨sel,u,inc,sm⟩:=made
    exact ⟨sel,u,fun v hv=>(inc v hv).1,sm⟩
  let middleStep:List (Nat×Nat):=[(43,360)]
  have mvalid:stepTrip 2 middleStep 139 29=true:=by decide +kernel
  obtain ⟨mid,old,fmid,midLen,oldLo,oldHi,_,pgMid,traceB⟩:=
    SiteCharges.every_path (by decide:0<2) middleStep 139 29 mvalid earlyFrame (fun _ _=>Or.inl rfl) (by omega) pgPrior
  have mLen:middleStep.length=1:=rfl
  have costStep:tripCost 2 middleStep=285:=by decide +kernel
  have mWidth:endWidth middleStep 139=182:=rfl
  rw [mLen] at midLen oldLo traceB
  rw [costStep] at oldHi
  rw [mWidth] at pgMid
  have jointCap:old+z≤n+1:=by omega
  have upperOld:old≤n:=by omega
  let lastRoute:List (Nat×Nat):=[(42,360)]
  have lastOk:cutTrip 2 lastRoute 182 31=true:=by decide +kernel
  obtain ⟨ys,top,fy,lastLen,bot,pg,ready,traceLast,earlyLast,highs,hnd,hsub,hnum,fees⟩:=
    LookbackPath.run (by decide:0<2) 400 lastRoute 182 31 lastOk fmid (fun _ _=>Or.inl rfl) (by omega) pgMid
  have lastSize:lastRoute.length=1:=rfl
  rw [lastSize] at lastLen traceLast bot
  have trace:=trace_join traceB traceLast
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
  have made:Made ok [] n:=by
    by_cases near:n≤old+287+z
    · have stockMid:85≤mid.length:=by omega
      have infoMid (v) (hv:v∈mid):ok v ∧ 12≤v ∧ v<372:=⟨(fmid.good v hv).1,bounds v (fmid.good v hv).1⟩
      exact FreeJointParity.finish (x:=287) (a:=182) stockMid fmid.nodup infoMid zp odd zmax (by decide) (by decide)
        upperOld jointCap (by omega) (by omega) near (protect pgMid)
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
    change saved.length=2 at sl
    have inc : saved++ys ⊆ all := fun _ h => pu (esub (src h))
    have apart : ¬Edges 1 (saved++ys) := by
      rintro ⟨a,b,disjoint,sites⟩
      exact no ⟨a,b,disjoint,fun x hx => inc (sites hx)⟩
    have lb := SeparatedStock.weight unique (fun v hv => (bounds v (inc hv)).1) apart
      (by simp only [List.length_append]; omega)
    rw [List.sum_append] at lb
    apply whole n (by omega)
    omega
  obtain ⟨sel,unique,part,sm⟩:=made
  exact ⟨sel,unique,fun v hv=>(part v hv).1,sm⟩
end TargetSums.FreeGrid.Grid.ShortParity
namespace TargetSums.FreeGrid.Grid.ShortParity
open PackedPairs SiteCharges ShortEdges
namespace LocalShortParityRow0
private def route:List (Nat×Nat):=[(2,354),(3,346),(5,360),(6,318),(7,306),(13,358),(15,348),(25,360),(22,270),(39,359)]
theorem row0 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 0 50 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 12 (all.erase z))) (after:Edges 2 (IntervalCharge.below 372 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 12 372 0 50 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow0
export LocalShortParityRow0 (row0)
namespace LocalShortParityRow1
private def route:List (Nat×Nat):=[(1,270),(2,188),(2,140),(4,342),(6,348),(6,188),(8,198),(10,198),(13,203),(14,198),(18,198),(26,300),(27,202)]
theorem row1 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 54 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 215 (all.erase z))) (after:Edges 2 (IntervalCharge.below 372 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 215 372 54 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow1
export LocalShortParityRow1 (row1)
namespace LocalShortParityRow2
private def route:List (Nat×Nat):=[(1,270),(2,324),(3,344),(4,332),(6,352),(8,356),(12,359),(13,324),(17,314),(12,202),(21,274),(38,360)]
theorem row2 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 51 53 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 12 (all.erase z))) (after:Edges 2 (IntervalCharge.below 170 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 12 170 51 53 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow2
export LocalShortParityRow2 (row2)
namespace LocalShortParityRow3
private def route:List (Nat×Nat):=[(1,204),(2,348),(2,180),(2,156),(4,336),(4,196),(6,310),(6,192),(8,203),(14,360),(11,203),(13,203),(27,338),(37,359)]
theorem row3 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 155 (all.erase z))) (after:Edges 2 (IntervalCharge.below 215 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 155 215 57 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow3
export LocalShortParityRow3 (row3)
namespace LocalShortParityRow4
private def route:List (Nat×Nat):=[(1,270),(2,346),(3,360),(4,354),(5,342),(8,360),(10,358),(13,352),(10,204),(22,360),(21,274),(38,360)]
theorem row4 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 54 56 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 12 (all.erase z))) (after:Edges 2 (IntervalCharge.below 105 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 12 105 54 56 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow4
export LocalShortParityRow4 (row4)
namespace LocalShortParityRow5
private def route:List (Nat×Nat):=[(1,270),(2,200),(3,344),(4,300),(4,182),(6,203),(10,328),(10,203),(12,200),(14,203),(16,198),(31,358),(24,202)]
theorem row5 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 51 53 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 215 (all.erase z))) (after:Edges 2 (IntervalCharge.below 372 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 215 372 51 53 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow5
export LocalShortParityRow5 (row5)
namespace LocalShortParityRow6
private def route:List (Nat×Nat):=[(1,192),(1,168),(2,334),(3,360),(4,358),(5,322),(7,340),(10,360),(9,203),(9,203),(10,202),(14,203),(25,352),(37,359)]
theorem row6 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 60 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 45 (all.erase z))) (after:Edges 2 (IntervalCharge.below 95 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 45 95 60 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow6
export LocalShortParityRow6 (row6)
namespace LocalShortParityRow7
private def route:List (Nat×Nat):=[(1,270),(2,346),(3,360),(4,354),(5,338),(8,360),(9,318),(13,340),(12,204),(21,352),(20,268),(39,359)]
theorem row7 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 54 56 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 105 (all.erase z))) (after:Edges 2 (IntervalCharge.below 140 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 105 140 54 56 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow7
export LocalShortParityRow7 (row7)
namespace LocalShortParityRow8
private def route:List (Nat×Nat):=[(1,204),(2,359),(2,203),(2,180),(4,358),(5,322),(7,340),(10,360),(13,344),(12,203),(21,356),(20,272),(38,359)]
theorem row8 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 59 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 105 (all.erase z))) (after:Edges 2 (IntervalCharge.below 140 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 105 140 57 59 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow8
export LocalShortParityRow8 (row8)
namespace LocalShortParityRow9
private def route:List (Nat×Nat):=[(1,192),(1,168),(2,328),(2,190),(3,306),(3,194),(4,204),(7,358),(9,346),(12,332),(11,200),(21,359),(24,352),(37,359)]
theorem row9 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 60 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 95 (all.erase z))) (after:Edges 2 (IntervalCharge.below 125 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 95 125 60 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow9
export LocalShortParityRow9 (row9)
namespace LocalShortParityRow10
private def route:List (Nat×Nat):=[(1,204),(2,359),(2,182),(2,164),(2,160),(3,200),(4,192),(6,300),(9,350),(12,332),(16,330),(15,266),(26,348),(37,359)]
theorem row10 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 140 (all.erase z))) (after:Edges 2 (IntervalCharge.below 155 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 140 155 57 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow10
export LocalShortParityRow10 (row10)
namespace LocalShortParityRow11
private def route:List (Nat×Nat):=[(1,270),(2,324),(3,344),(4,332),(6,352),(8,356),(12,359),(15,352),(18,322),(28,332),(40,360)]
theorem row11 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 0 53 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 155 (all.erase z))) (after:Edges 2 (IntervalCharge.below 215 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 155 215 0 53 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow11
export LocalShortParityRow11 (row11)
namespace LocalShortParityRow12
private def route:List (Nat×Nat):=[(1,270),(2,324),(3,360),(4,352),(4,204),(4,184),(6,202),(6,198),(7,204),(15,359),(19,340),(28,340),(38,359)]
theorem row12 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 54 56 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 170 (all.erase z))) (after:Edges 2 (IntervalCharge.below 215 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 170 215 54 56 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow12
export LocalShortParityRow12 (row12)
namespace LocalShortParityRow13
private def route:List (Nat×Nat):=[(1,204),(2,359),(2,286),(3,326),(4,326),(6,354),(8,354),(10,326),(14,342),(10,203),(14,204),(25,348),(38,359)]
theorem row13 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 59 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 45 (all.erase z))) (after:Edges 2 (IntervalCharge.below 75 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 45 75 57 59 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow13
export LocalShortParityRow13 (row13)
namespace LocalShortParityRow14
private def route:List (Nat×Nat):=[(1,204),(2,359),(2,286),(2,188),(4,358),(5,322),(7,340),(10,360),(13,344),(14,290),(14,204),(25,348),(38,359)]
theorem row14 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 59 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 75 (all.erase z))) (after:Edges 2 (IntervalCharge.below 95 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 75 95 57 59 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow14
export LocalShortParityRow14 (row14)
namespace LocalShortParityRow15
private def route:List (Nat×Nat):=[(1,270),(2,346),(2,194),(2,170),(4,336),(4,202),(7,354),(6,194),(9,284),(15,359),(19,340),(28,340),(38,359)]
theorem row15 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 54 56 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 155 (all.erase z))) (after:Edges 2 (IntervalCharge.below 170 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 155 170 54 56 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow15
export LocalShortParityRow15 (row15)
namespace LocalShortParityRow16
private def route:List (Nat×Nat):=[(1,192),(1,168),(2,334),(3,360),(4,358),(5,334),(7,354),(10,360),(9,203),(16,360),(14,200),(14,203),(15,203),(36,359)]
theorem row16 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 60 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 12 (all.erase z))) (after:Edges 2 (IntervalCharge.below 45 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 12 45 60 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow16
export LocalShortParityRow16 (row16)
namespace LocalShortParityRow17
private def route:List (Nat×Nat):=[(1,192),(1,168),(2,312),(3,360),(4,358),(4,198),(4,178),(6,204),(8,298),(14,360),(12,202),(21,359),(21,280),(36,354)]
theorem row17 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 60 119 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 125 (all.erase z))) (after:Edges 2 (IntervalCharge.below 140 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 125 140 60 119 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow17
export LocalShortParityRow17 (row17)
namespace LocalShortParityRow18
private def route:List (Nat×Nat):=[(1,204),(2,359),(2,286),(2,194),(4,358),(3,194),(4,204),(8,358),(9,314),(13,332),(15,304),(13,203),(25,354),(36,359)]
theorem row18 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 59 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 12 (all.erase z))) (after:Edges 2 (IntervalCharge.below 45 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 12 45 57 59 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow18
export LocalShortParityRow18 (row18)
namespace LocalShortParityRow19
private def route:List (Nat×Nat):=[(1,270),(2,346),(3,360),(4,354),(5,338),(8,360),(9,318),(13,340),(12,204),(14,250),(27,340),(39,359)]
theorem row19 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 54 56 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 140 (all.erase z))) (after:Edges 2 (IntervalCharge.below 155 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 140 155 54 56 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow19
export LocalShortParityRow19 (row19)
namespace LocalShortParityRow20
private def route:List (Nat×Nat):=[(1,204),(2,359),(2,280),(2,184),(4,358),(5,322),(7,340),(9,322),(12,328),(17,340),(14,204),(24,348),(38,359)]
theorem row20 (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372) (no:¬Edges 1 all)
    (z:Nat) (zp:z∈all) (cheap:z≤275) (odd:z%2=1)
    (sh:ParityShapePlan.Shape 216 57 59 (all.erase z)) (before:¬Edges 2 (IntervalCharge.below 95 (all.erase z))) (after:Edges 2 (IntervalCharge.below 105 (all.erase z))):
    ∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=
  byRoute n 95 105 57 59 z lo hi all nd many bounds no zp cheap odd sh before after route (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LocalShortParityRow20
export LocalShortParityRow20 (row20)
end TargetSums.FreeGrid.Grid.ShortParity
namespace TargetSums.FreeGrid.Grid.ShortParity
open PackedPairs SiteCharges ShortEdges
private theorem exact_stock (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (len:all.length=120) (bounds:∀v∈all,12≤v ∧ v<372)
    (no:¬Edges 1 all) (z x y:Nat) (cheap:z≤275) (odd:z%2=1) (un:[z,x,x+2,y,y+2].Nodup)
    (inside:[z,x,x+2,y,y+2]⊆all):∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  have zp:=inside (by simp:z∈[z,x,x+2,y,y+2])
  have last:Edges 2 (IntervalCharge.below 372 (all.erase z)):=by
    refine ⟨x,y,(List.nodup_cons.mp un).2,?_⟩
    intro v hv
    have m:=inside (List.mem_cons_of_mem z hv)
    have ne:v≠z:=fun eq=>(List.nodup_cons.mp un).1 (eq ▸ hv)
    exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne ne).mpr m,decide_eq_true (bounds v m).2⟩
  have left12:¬Edges 2 (IntervalCharge.below 12 (all.erase z)):=by
    rintro ⟨x,y,u,sub⟩
    have m:x∈all.erase z ∧ x<12:=by simpa [IntervalCharge.below] using sub (by simp:x∈[x,x+2,y,y+2])
    have g:=bounds x (List.mem_of_mem_erase m.1)
    omega
  have length:(all.erase z).length=119:=by rw [List.length_erase_of_mem zp,len]
  have many:120≤all.length:=by omega
  let count:=(IntervalCharge.below 216 (all.erase z)).length
  have totals:=ShapeCounts.split (all.erase z) 216
  change count+_=_ at totals
  have sh (E F:Nat) (low:E≤count) (high:count≤F):ParityShapePlan.Shape 216 E F (all.erase z):=⟨high,by omega⟩
  have uphill (a b:Nat) (h:a≤b):Edges 2 (IntervalCharge.below a (all.erase z))→Edges 2 (IntervalCharge.below b (all.erase z)):=by
    rintro ⟨p,q,nd,inc⟩
    exact ⟨p,q,nd,fun v hv=>ShapeDispatch.below h (inc hv)⟩
  obtain ⟨t,left,right,before,after⟩:=ShapeDispatch.first uphill left12 last
  have done:∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
    by_cases band0:count<51
    · exact row0 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band1:count<54
    · by_cases stage1_0:t≤170
      · exact row2 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage1_1:t≤215
      · exact row11 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row5 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band2:count<57
    · by_cases stage2_0:t≤105
      · exact row4 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage2_1:t≤140
      · exact row7 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage2_2:t≤155
      · exact row19 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage2_3:t≤170
      · exact row15 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage2_4:t≤215
      · exact row12 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row1 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases band3:count<60
    · by_cases stage3_0:t≤45
      · exact row18 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage3_1:t≤75
      · exact row13 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage3_2:t≤95
      · exact row14 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage3_3:t≤105
      · exact row20 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage3_4:t≤140
      · exact row8 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage3_5:t≤155
      · exact row10 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      by_cases stage3_6:t≤215
      · exact row3 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
      exact row1 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage4_0:t≤45
    · exact row16 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage4_1:t≤95
    · exact row6 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage4_2:t≤125
    · exact row9 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage4_3:t≤140
    · exact row17 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage4_4:t≤155
    · exact row10 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    by_cases stage4_5:t≤215
    · exact row3 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
    exact row1 n lo hi all nd many bounds no z zp cheap odd (sh _ _ (by omega) (by omega)) (before _ (by omega)) (after _ (by omega))
  exact done
theorem represented (n:Nat) (lo:4393≤n) (hi:n≤4738) (all:List Nat)
    (nd:all.Nodup) (many:120≤all.length) (bounds:∀v∈all,12≤v ∧ v<372)
    (no:¬Edges 1 all) (z x y:Nat) (cheap:z≤275) (odd:z%2=1) (un:[z,x,x+2,y,y+2].Nodup)
    (inside:[z,x,x+2,y,y+2]⊆all):∃sel:List Nat,sel.Nodup ∧ sel⊆all ∧ sel.sum=n:=by
  obtain ⟨stock,snd,sub,len,into⟩:=ShapeDispatch.keep (size:=120) nd many un inside (by simp)
  have none:¬Edges 1 stock:=ParityShapeCounts.edgesSub sub no
  obtain ⟨sel,du,mem,sm⟩:=exact_stock n lo hi stock snd len (fun v hv=>bounds v (sub hv)) none z x y cheap odd un into
  exact ⟨sel,du,fun v hv=>sub (mem hv),sm⟩
end TargetSums.FreeGrid.Grid.ShortParity
namespace TargetSums.FreeGrid.Grid.FoldedWhole
open PackedPairs ShortEdges ShiftColor
local instance : Setting:=⟨20,2,1,0,by decide,by decide⟩
theorem color_case {n:Nat} (lo:4402≤n) (hi:n≤4738) {c:Nat→Fin 3} {k:Fin 3}
    (all:List Nat) (nd:all.Nodup) (many:120≤all.length) (sites:Sites all c k)
    (no:¬Edges 1 all) (x y:Nat) (un:[x,x+2,y,y+2].Nodup) (inside:[x,x+2,y,y+2]⊆all):Represented n c:=by
  classical
  have geo (v) (hv:v∈all):12≤v ∧ v<372:=⟨(sites v hv).1,(sites v hv).2.1⟩
  have route (z a b:Nat) (price:z≤275) (par:z%2=1)
      (du:[z,a,a+2,b,b+2].Nodup) (src:[z,a,a+2,b,b+2]⊆all):Represented n c:=
    lift (by omega) sites (ShortParity.represented n (by omega) (by omega) all nd many geo no z a b price par du src)
  obtain ⟨rest,perm⟩:=extract un inside
  have full:=List.nodup_append.mp (perm.nodup_iff.mp nd)
  have sub:rest⊆all:=fun v hv=>perm.symm.subset (List.mem_append_right _ hv)
  have bounds (v) (hv:v∈rest):12≤v ∧ v<372:=geo v (sub hv)
  have use_start (z) (hz:z∈rest) (par:z%2=1) (price:z≤275):Represented n c:=
    route z x y price par (List.nodup_cons.mpr ⟨fun h=>full.2.2 _ h _ hz rfl,un⟩)
      (fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ sub hz) (fun m=>inside m))
  by_cases cheap:∃z∈rest,z%2=1 ∧ z≤275
  · obtain ⟨z,h,p,w⟩:=cheap;exact use_start z h p w
  have ct:=perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at ct
  have rn:¬Edges 1 rest:=by rintro ⟨a,b,u,p⟩;exact no ⟨a,b,u,fun _ h=>sub (p h)⟩
  by_cases inexpensive:∃z∈all,z%2=1 ∧ z≤275
  · obtain ⟨z,hz,par,low⟩:=inexpensive
    have apart:z∉rest:=fun h=>cheap ⟨z,h,par,low⟩
    have even (v) (hv:v∈rest) (small:v<228):v%2=0:=by
      have ne:v%2≠1:=fun q=>cheap ⟨v,hv,q,by omega⟩
      omega
    obtain ⟨a,b,du,early⟩:=RemainingPairLimit.low_edges full.2.1 (by omega) bounds even rn
    have source:[a,a+2,b,b+2]⊆rest:=fun v hv=>(List.mem_filter.mp (early hv)).1
    exact route z a b low par (List.nodup_cons.mpr ⟨fun h=>apart (source h),du⟩)
      (fun v hv=>(List.mem_cons.mp hv).elim (fun e=>e ▸ hz) (fun h=>sub (source h)))
  let ev:=all.filter (fun v=>decide (v%2=0))
  let od:=all.filter (fun v=>!decide (v%2=0))
  have split:ev.length+od.length=all.length:=by simpa [ev,od] using (List.filter_append_perm (fun v:Nat=>decide (v%2=0)) all).length_eq
  obtain ⟨⟨a,sa,h,t⟩,⟨e,he,f,hf,ef,pe,pf,sm⟩⟩ :=even_rescue136 nd (by omega) geo no
    inexpensive
  by_cases enough:83≤ev.length
  · exact placedRich (xs:=ev) (by omega) (by omega) all nd (by omega) sites (List.filter_sublist.nodup nd) enough
      (fun v hv=>sites v (List.mem_filter.mp hv).1) (fun v hv=>of_decide_eq_true (List.mem_filter.mp hv).2) a (by omega) h t
  have odInfo (v) (hv:v∈od):v∈all ∧ v%2=1:=by
    have e:v∈all ∧ v%2≠0:=by simpa [od] using hv
    exact ⟨e.1,by omega⟩
  have inc:od⊆WholeOdd275.sites:=by
    intro v hv;have info:=odInfo v hv;have g:=geo v info.1
    have left:¬v≤275:=fun p=>inexpensive ⟨v,info.1,info.2,p⟩
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨v-276,by omega,by omega⟩,decide_eq_true info.2⟩
  obtain ⟨xs,du,inside,sum⟩:=WholeOdd275.foldedMixed (n:=n) (by omega) hi od (List.filter_sublist.nodup nd) inc (by omega)
  have seed:xs⊆all:=fun v hv=>(odInfo v (inside hv)).1
  apply lift (by omega) sites
  rcases sum with done|joint
  · exact ⟨xs,du,seed,done⟩
  · have fresh (z:Nat) (p:z%2=0):z∉xs:=by intro h;have b:=(odInfo z (inside h)).2;omega
    exact ⟨e::f::xs,List.nodup_cons.mpr ⟨by simp [ef,fresh e pe],List.nodup_cons.mpr ⟨fresh f pf,du⟩⟩,
      fun v hv=>(List.mem_cons.mp hv).elim (fun z=>z ▸ he) (fun h=>(List.mem_cons.mp h).elim (fun z=>z ▸ hf) (fun t=>seed t)),
      by simp only [List.sum_cons];omega⟩
end TargetSums.FreeGrid.Grid.FoldedWhole
open TargetSums.FreeGrid.Grid
theorem TargetSums.prime_range_4402_4738_step_two : TargetSums.prime_range_4402_4738_step_two.Statement := by
  intro n lo hi c k all nd many sites no two
  obtain ⟨x,y,un,sub⟩ := two
  exact FoldedWhole.color_case lo hi all nd many sites no x y un sub
#print axioms TargetSums.prime_range_4402_4738_step_two
