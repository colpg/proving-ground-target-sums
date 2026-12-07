import TargetSums.Statements.prime_cases_853_857_by_two_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN857Differ.KernelSearch

/-- `k v`, with `v` worked out once before `k` runs. The value is `k v`. -/
def withNat {α : Type} (v : Nat) (k : Nat → α) : α :=
  match v with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem withNat_eq {α : Type} (v : Nat) (k : Nat → α) : withNat v k = k v := by
  cases v <;> rfl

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

theorem supply_start (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (u : Nat) : Supply n f k u (1 <<< n) := by
  intro t ht
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at ht
  have e : n = t := of_decide_eq_true ht
  exact ⟨[], List.nodup_nil, by simp [e], by intro v hv; cases hv⟩

end TargetSums.KardashevN857Differ.KernelSearch


namespace TargetSums.KardashevN857Differ.WitnessTree
open KernelSearch
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure Board where
  a : Nat
  b : Nat
  c : Nat
  u : Nat

def root (n:Nat) : Board := ⟨1 <<< n,1 <<< n,1 <<< n,(1 <<< n)-2⟩

def Fits (n:Nat) (s:Board) : Prop := ∃ (f:Nat→Fin 3), ¬Represented n f ∧
  ∃ i j k : Fin 3, (∀z:Fin 3,z=i ∨ z=j ∨ z=k) ∧
    Supply n f i s.u s.a ∧ Supply n f j s.u s.b ∧ Supply n f k s.u s.c

def valid (n u x:Nat) := decide (0<x ∧ x<n) && u.testBit x

def obstruct (n u x a b c y:Nat) : Bool :=
  a.testBit x || (decide (0<y ∧ y<n ∧ x≠y) && u.testBit y &&
    b.testBit y && c.testBit y && a.testBit (x+y))

theorem clear_of_color {n u x a b c : Nat} {f:Nat→Fin 3} {i j k : Fin 3}
    (no:¬Represented n f) (cover:∀z:Fin 3,z=i ∨ z=j ∨ z=k)
    (sa:Supply n f i u a) (sb:Supply n f j u b) (sc:Supply n f k u c)
    (vx:valid n u x=true) (color:f x=i) (y:Nat) :
    obstruct n u x a b c y=false := by
  obtain ⟨xbound,ux⟩:=Bool.and_eq_true_iff.mp vx
  obtain ⟨xp,xn⟩:=of_decide_eq_true xbound
  cases eq:obstruct n u x a b c y with
  | false=>rfl
  | true=>
    exfalso
    simp only [obstruct,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at eq
    rcases eq with direct|⟨⟨⟨⟨⟨yp,yn,ne⟩,uy⟩,by'⟩,cy⟩,pair⟩
    · exact no (clash sa direct ux xp xn color)
    rcases cover (f y) with e|e|e
    · have next:=extend sa ux xp xn color
      have left:(u ^^^ (1 <<< x)).testBit y=true:=by rw [testBit_clear,uy];simp [ne]
      have bit:(a ||| (a >>> x)).testBit y=true:=by simp [Nat.testBit_or,Nat.testBit_shiftRight,pair]
      exact no (clash next bit left yp yn e)
    · exact no (clash sb by' uy yp yn e)
    · exact no (clash sc cy uy yp yn e)

def child (s:Board) (x j:Nat) : Board :=
  let u:=s.u ^^^ (1 <<< x)
  match j with
  | 0=>⟨s.a ||| (s.a >>> x),s.b,s.c,u⟩
  | 1=>⟨s.a,s.b ||| (s.b >>> x),s.c,u⟩
  | _=>⟨s.a,s.b,s.c ||| (s.c >>> x),u⟩

def blocked (n:Nat) (s:Board) (x j y:Nat) : Bool :=
  match j with
  | 0=>obstruct n s.u x s.a s.b s.c y
  | 1=>s.b==s.a || obstruct n s.u x s.b s.a s.c y
  | _=>s.c==s.a || s.c==s.b || obstruct n s.u x s.c s.a s.b y

theorem branches {n:Nat} {s:Board} {x wa wb wc:Nat} (v:valid n s.u x=true) (fit:Fits n s) :
    (blocked n s x 0 wa=false ∧ Fits n (child s x 0)) ∨
    (blocked n s x 1 wb=false ∧ Fits n (child s x 1)) ∨
    (blocked n s x 2 wc=false ∧ Fits n (child s x 2)) := by
  obtain ⟨a,b,c,u⟩:=s
  obtain ⟨f,no,i,j,k,cover,sa,sb,sc⟩:=fit
  change valid n u x=true at v
  obtain ⟨xbound,ux⟩:=Bool.and_eq_true_iff.mp v
  obtain ⟨xp,xn⟩:=of_decide_eq_true xbound
  change Supply n f i u a at sa
  change Supply n f j u b at sb
  change Supply n f k u c at sc
  have first {A B C:Nat} {I J K:Fin 3} (ma:Supply n f I u A) (mb:Supply n f J u B)
      (mc:Supply n f K u C) (cov:∀z:Fin 3,z=I ∨ z=J ∨ z=K) (col:f x=I) :
      blocked n ⟨A,B,C,u⟩ x 0 wa=false ∧ Fits n (child ⟨A,B,C,u⟩ x 0) :=
    ⟨clear_of_color no cov ma mb mc v col wa,
     f,no,I,J,K,cov,extend ma ux xp xn col,shrink mb ux,shrink mc ux⟩
  have second {A B C:Nat} {I J K:Fin 3} (ma:Supply n f I u A) (mb:Supply n f J u B)
      (mc:Supply n f K u C) (cov:∀z:Fin 3,z=I ∨ z=J ∨ z=K) (col:f x=J) (neq:B≠A) :
      blocked n ⟨A,B,C,u⟩ x 1 wb=false ∧ Fits n (child ⟨A,B,C,u⟩ x 1) := by
    have cv:∀z:Fin 3,z=J ∨ z=I ∨ z=K:=by intro z;rcases cov z with h|h|h <;> simp [h]
    have clear:=clear_of_color no cv mb ma mc v col wb
    exact ⟨by simp [blocked,neq,clear],f,no,I,J,K,cov,shrink ma ux,extend mb ux xp xn col,shrink mc ux⟩
  rcases cover (f x) with e|e|e
  · exact Or.inl (first sa sb sc cover e)
  · by_cases eq:b=a
    · subst b
      exact Or.inl (first sb sa sc (by intro z;rcases cover z with h|h|h <;> simp [h]) e)
    · exact Or.inr (Or.inl (second sa sb sc cover e eq))
  · by_cases ca:c=a
    · subst c
      exact Or.inl (first sc sb sa (by intro z;rcases cover z with h|h|h <;> simp [h]) e)
    by_cases cb:c=b
    · subst c
      exact Or.inr (Or.inl (second sa sc sb (by intro z;rcases cover z with h|h|h <;> simp [h]) e ca))
    have cv:∀z:Fin 3,z=k ∨ z=i ∨ z=j:=by intro z;rcases cover z with h|h|h <;> simp [h]
    have clear:=clear_of_color no cv sc sa sb v e wc
    exact Or.inr (Or.inr ⟨by simp [blocked,ca,cb,clear],f,no,i,j,k,cover,shrink sa ux,shrink sb ux,extend sc ux xp xn e⟩)

theorem split {n:Nat} {s:Board} {x wa wb wc:Nat} (v:valid n s.u x=true)
    (a:blocked n s x 0 wa=true ∨ ¬Fits n (child s x 0))
    (b:blocked n s x 1 wb=true ∨ ¬Fits n (child s x 1))
    (c:blocked n s x 2 wc=true ∨ ¬Fits n (child s x 2)) : ¬Fits n s := by
  intro fit
  rcases branches (wa:=wa) (wb:=wb) (wc:=wc) v fit with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · rcases a with h|h;exact Bool.noConfusion (h.symm.trans e);exact h f
  · rcases b with h|h;exact Bool.noConfusion (h.symm.trans e);exact h f
  · rcases c with h|h;exact Bool.noConfusion (h.symm.trans e);exact h f

theorem forced {n:Nat} (d:¬Fits n (root n)) : ¬Avoidable n 3 := by
  rintro ⟨f,no⟩
  apply d
  exact ⟨f,no,0,1,2,(by decide),supply_start n f 0 _,supply_start n f 1 _,supply_start n f 2 _⟩

end TargetSums.KardashevN857Differ.WitnessTree

namespace TargetSums.KardashevN857Differ.StreamMasks
open KernelSearch WitnessTree

def domain (n:Nat):Nat:=if n=857 then 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe else ((2^(n-1)-1) <<< 1)
theorem domain_eq (n : Nat) : domain n = ((2^(n-1)-1) <<< 1) := by
  unfold domain
  split
  next h => subst n; decide +kernel
  next => rfl
theorem bounds {n x:Nat} (h:(domain n).testBit x=true):0<x ∧ x<n:=by
  simp only [domain_eq,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

def common (domain u a b c:Nat):Bool := (domain &&& u &&& a &&& b &&& c)!=0
theorem conflict {n:Nat} {s:Board} (h:common (domain n) s.u s.a s.b s.c=true):¬Fits n s:=by
  intro fit
  simp only [common,bne_iff_ne] at h
  obtain ⟨x,bit⟩:=Nat.exists_testBit_of_ne_zero h
  simp only [Nat.testBit_and,Bool.and_eq_true] at bit
  obtain ⟨⟨⟨⟨dm,ux⟩,ax⟩,bx⟩,cx⟩:=bit
  obtain ⟨lo,hi⟩:=bounds dm
  obtain ⟨f,no,i,j,k,all,sa,sb,sc⟩:=fit
  rcases all (f x) with a|b|c
  · exact no (clash sa ax ux lo hi a)
  · exact no (clash sb bx ux lo hi b)
  · exact no (clash sc cx ux lo hi c)

end TargetSums.KardashevN857Differ.StreamMasks
namespace TargetSums.KardashevN857Differ.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN857Differ.StreamProof

namespace TargetSums.KardashevN857Differ.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN857Differ.StreamBits

namespace TargetSums.KardashevN857Differ.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN857Differ.PointerBits

namespace TargetSums.KardashevN857Differ.PersistentBoard
open KernelSearch WitnessTree StreamMasks

def alternatives (n:Nat) (s:Board) (x j:Nat):Bool:=
  match j with
  | 0=>blocked n s x 1 0 && blocked n s x 2 0
  | 1=>blocked n s x 0 0 && blocked n s x 2 0
  | _=>blocked n s x 0 0 && blocked n s x 1 0

theorem preserve {n:Nat} {s:Board} {x j:Nat} (jlt:j<3)
    (v:valid n s.u x=true) (ch:alternatives n s x j=true) (fit:Fits n s):Fits n (child s x j):=by
  have fromBoard:=branches (wa:=0) (wb:=0) (wc:=0) v fit
  rcases (show j=0 ∨ j=1 ∨ j=2 from by omega) with h|h|h <;> subst j <;>
    simp only [alternatives,Bool.and_eq_true] at ch <;>
    rcases fromBoard with ⟨hb,f⟩|⟨hb,f⟩|⟨hb,f⟩ <;> simp_all

def colour (s:Board) (x:Nat):Nat:=if !s.a.testBit x then 0 else if !s.b.testBit x then 1 else 2
theorem colour_lt (s:Board) (x:Nat):colour s x<3:=by unfold colour;split <;> first | decide | split <;> decide

def normalized {α:Type} (s:Board) (f:Board→α):α:=
  withNat s.a fun a=>withNat s.b fun b=>withNat s.c fun c=>withNat s.u fun u=>f ⟨a,b,c,u⟩
theorem norm_eq {α:Type} (s:Board) (f:Board→α):normalized s f=f s:=by simp [normalized,withNat_eq]

end TargetSums.KardashevN857Differ.PersistentBoard

namespace TargetSums.KardashevN857Differ.FastBoard
open KernelSearch WitnessTree StreamMasks PersistentBoard

def pairs (s:Board):Nat:=(s.a &&& s.b) ||| ((s.a ||| s.b) &&& s.c)
theorem permission {n:Nat} {s:Board} {x:Nat}
    (h:((domain n &&& s.u) &&& pairs s).testBit x=true):
    valid n s.u x=true ∧ alternatives n s x (colour s x)=true:=by
  simp only [pairs,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨dm,ux⟩,which⟩:=h
  have ⟨xp,xn⟩:=bounds dm
  refine ⟨by simp [valid,xp,xn,ux],?_⟩
  cases a:s.a.testBit x <;> cases b:s.b.testBit x <;> cases c:s.c.testBit x <;>
    simp [colour,alternatives,blocked,obstruct,a,b,c] at *

def quick (choose:Nat→Nat) (n d:Nat):Nat→Board→Option Board
  | 0,s=>if common d s.u s.a s.b s.c then none else some s
  | fuel+1,s=>
    withNat (d &&& s.u) fun u=>
    withNat (s.a &&& s.b) fun ab=>
    if (u &&& ab &&& s.c)!=0 then none else
    withNat (u &&& (ab ||| ((s.a ||| s.b) &&& s.c))) fun f=>
    if f=0 then some s else
    withNat (choose f) fun x=>
    if f.testBit x then normalized (child s x (colour s x)) (quick choose n d fuel) else some s

private theorem iter {choose:Nat→Nat} {n fuel:Nat} {s:Board} (fit:Fits n s):
    ∃t,quick choose n (domain n) fuel s=some t ∧ Fits n t:=by
  have live {b:Board} (fb:Fits n b):common (domain n) b.u b.a b.b b.c=false:=by
    cases eq:common (domain n) b.u b.a b.b b.c
    · rfl
    · exact False.elim (conflict eq fb)
  induction fuel generalizing s with
  | zero=>exact ⟨s,by simp [quick,live fit],fit⟩
  | succ fuel ih=>
    have eq:(((domain n &&& s.u) &&& (s.a &&& s.b) &&& s.c)!=0)=false:=by
      simpa only [common,Nat.and_assoc] using live fit
    simp only [quick,withNat_eq,eq,Bool.false_eq_true,ite_false,norm_eq]
    split
    next _=>exact ⟨s,rfl,fit⟩
    next _=>
      split
      next yes=>
        have ⟨v,allowed⟩:=permission yes
        exact ih (preserve (colour_lt ..) v allowed fit)
      next _=>exact ⟨s,rfl,fit⟩

def run (choose:Nat→Nat) (n:Nat) (s:Board):Option Board:=
  withNat (domain n) fun d=>quick choose n d n s

theorem reaches {choose:Nat→Nat} {n:Nat} {s:Board} (fit:Fits n s):
    ∃t,run choose n s=some t ∧ Fits n t:=by
  simpa only [run,withNat_eq] using (iter (choose:=choose) (fuel:=n) fit)
end TargetSums.KardashevN857Differ.FastBoard

namespace TargetSums.KardashevN857Differ.FastTree
open KernelSearch WitnessTree StreamProof PersistentBoard
def classify (choose:Nat→Nat) (n:Nat) (s:Board) (x j:Nat):Option Board:=
  if blocked n s x j 0 then none else normalized (child s x j) (FastBoard.run choose n)
def withResult {α:Type} (v:Option Board) (f:Option Board→α):α:=
  match v with | none=>f none | some b=>f (some b)
theorem result_eq {α:Type} (v:Option Board) (f:Option Board→α):withResult v f=f v:=by cases v <;> rfl

def cursor (gap:Reader) (pos:Nat) (a b c:Bool):Nat×Nat×Nat:=
  let d:=if !a && (!b || !c) then gap pos else (0,pos)
  let e:=if !b && !c then gap d.2 else (0,d.2)
  (e.2,e.2+d.1,e.2+d.1+e.1)
def lane (test:Nat→Board→Bool) (pos:Nat):Option Board→Bool
  | none=>true
  | some t=>withNat pos fun p=>normalized t (test p)
private theorem laneOk {choose:Nat→Nat} {n pos x j:Nat} {s:Board} {test:Nat→Board→Bool}
    (ih:∀ {p t},test p t=true→¬Fits n t)
    (yes:lane test pos (classify choose n s x j)=true):
    blocked n s x j 0=true ∨ ¬Fits n (child s x j):=by
  by_cases barrier:blocked n s x j 0=true
  · exact Or.inl barrier
  right
  intro fit
  obtain ⟨t,e,ok⟩:=FastBoard.reaches (choose:=choose) fit
  have pass:test pos t=true:=by simpa only [classify,barrier,Bool.false_eq_true,ite_false,norm_eq,e,lane,withNat_eq] using yes
  exact ih pass ok

def check (tip:Nat→Board→Bool) (read gap:Reader) (choose:Nat→Nat) (n:Nat):Nat→Nat→Board→Bool
  | 0,_,_=>false
  | fuel+1,pos,s=>
    if tip pos s then true else
    let token:=read pos
    withNat token.1 fun x=>
    valid n s.u x &&
    withResult (classify choose n s x 0) fun a=>
    withResult (classify choose n s x 1) fun b=>
    withResult (classify choose n s x 2) fun c=>
    let ps:=cursor gap token.2 a.isNone b.isNone c.isNone
    let one:=lane (check tip read gap choose n fuel)
    one ps.1 a && one ps.2.1 b && one ps.2.2 c

theorem sound {tip:Nat→Board→Bool} {read gap:Reader} {choose:Nat→Nat} {n fuel pos:Nat} {s:Board}
    (support:∀ {p t},tip p t=true→¬Fits n t) (yes:check tip read gap choose n fuel pos s=true):¬Fits n s:=by
  induction fuel generalizing pos s with
  | zero=>simp [check] at yes
  | succ fuel ih=>
    simp only [check,withNat_eq] at yes
    split at yes
    next h=>exact support h
    next _=>
      simp only [result_eq,Bool.and_eq_true] at yes
      obtain ⟨v,⟨a,b⟩,c⟩:=yes
      exact WitnessTree.split v (laneOk (fun h=>ih h) a) (laneOk (fun h=>ih h) b) (laneOk (fun h=>ih h) c)

def path (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>root n
  | depth+1,i=>
    if i=0 then root n else
    withNat (table i) fun code=>
    let parent:=path choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD (root n)
end TargetSums.KardashevN857Differ.FastTree

namespace TargetSums.KardashevN857Differ.CertificateBank
open WitnessTree KernelSearch

def same (s t:Board):Bool:=s.u==t.u && s.a==t.a && s.b==t.b && s.c==t.c
theorem equal {s t:Board} (h:same s t=true):s=t:=by
  cases s;cases t
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩:=h
  rfl

def find (offset:Nat→Nat) (missing target:Nat):Nat→Nat→Nat→Nat
  | 0,_,_=>missing
  | fuel+1,left,right=>
    if right≤left then missing else
    let mid:=(left+right)/2
    withNat (offset mid) fun pos=>
    if target=pos then mid else
    if target<pos then find offset missing target fuel left mid
    else find offset missing target fuel (mid+1) right

def known (count:Nat) (lookup:Nat→Nat) (anchor:Nat→Board) (pos:Nat) (s:Board):Bool:=
  decide (lookup pos<count) && same s (anchor (lookup pos))

def All (P:Nat→Prop):Nat→Nat→Prop
  | 0,_=>True
  | n+1,base=>P base ∧ All P n (base+1)

theorem access {P:Nat→Prop} {n base i:Nat} (h:All P n base) (lo:base≤i) (hi:i<base+n):P i:=by
  induction n generalizing base with
  | zero=>omega
  | succ n ih=>
    by_cases eq:i=base
    · exact eq ▸ h.1
    · exact ih h.2 (by omega) (by omega)

theorem supports {n count:Nat} {lookup:Nat→Nat} {anchor:Nat→Board}
    (proofs:∀i,i<count→¬Fits n (anchor i)) {pos s}
    (checkedTip:known count lookup anchor pos s=true):¬Fits n s:=by
  obtain ⟨bound,matchBoard⟩:=Bool.and_eq_true_iff.mp checkedTip
  rw [equal matchBoard]
  exact proofs _ (of_decide_eq_true bound)
end TargetSums.KardashevN857Differ.CertificateBank
namespace TargetSums.KardashevN857Differ.Propagated857
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x6b1ad88daec5a24331afa6b17cbe25578cd0cdb05ca9b40f1850f3036e264995fc44ce53434079b1131738da9c34d047571985944103312a8dc87227d19277a5605fb124fccf5e94eb60359201f6e9b2b204d9cd7454a378029d3e4d46750593dd66531a0ba1763d45b704171332834ab1f8dd2561d9b628ce74730d280e5ea21961ab57f1cf1356d40528d029d7b9154f932d92483656249a3420a41bb451b32dec98b84e08e74485758215396e38a4e01b869eadcfa18cd56f99e6910698250621d745d957d71bd542f06a186d9909a546442dd7c4422e9c511b33d3e0e4c8acb307fafcde8f496bd61e8c66e2fa290573acff48144c402d29ba83a1b5eb0988772562a1aae779809dc746ab14a615c5c1414914b128d1850a8d117c5e246b19503de4d0b2da82c93cdc37aad592964a55a8e2d42181a91ad5bc97915d4db4438b8d36ca8ee2f04c4fba024a1275a5922849763d609aa5548125c43239b9a943ce02b92e24da9f4e2b8158fba84643a0d64e9bf2359fae9a52c10716261c0a513f589175d8a8d18c9196199f6b431c3ab56324303601b74a194f1b77f5917066a20d4723d1147ade685f299843af0bb021c669c47b0f342cb500420f42533394ad16acd73c8098ec0388dfc123e2789794ef6c1e1f3fe327966f62cbf9062a17c164bb3b76b4028749a9452bf8c54680c2692ac9aebca83b6606e959ec1a0279fc887e1cabe563b4a87bbeafc79dfc29813b2785a075d61ab88b1532e99cb95d0c9714094236925c414c0744b8d4d2752150fca986f457a17d4f979b5e476e6c79c9517fcf86724e64c2d63adb70e0c1f4949b33830838216ac1c95a524a69124b24557a328f44cb68b4224820796a92b82b6189bd68e5f61d167d354065b59a10f7c0b91174e4c6cbafa3cbd2302f414cf85002ae91b02572285776766a6975bd2312613d0d77b14f60ae0acdaaa291552d205ad25dd490dd323a04ae7a0e95844f4aa20342ee53cae34d537156a039d39232b92bc57c04fc172a2c8c65b3ce9320d77453b7f1c02088e475a0996bb01da6b08b103d083905973a623870327652c18fe7918a9005e4b5d9282a4bf51926725ca597954679f9f7be2d1bbb1dc24eb59f57884cacb431404d9c3c1c8d1d30fa1a79d3db59b89c5fe66d92635c21f26b304841c54890c90a2d128b11f966df185a2619f3062677bc444c2bdbccbccf4091adc7771a85b848d0ac40ab3528cb3acf51d2c11a0a10a9d0a3c534150e622caec005bc8ace31dd07ec814726401ac1038e3734e02730578e3f4b09fbf098ca2549f6f7bb70859a20cb100c3a330f5e6b56706698c1ecc01c242a2a2b96060614177b92fbcb3c1a9db5b7410a4a2acb4aa06a63c05322affc84c67e91b0140d7309b7892bbef279f2ec5972bc343cb51991e86fa2657611edbc4695b028ac6803bc89c81f9011cb786fa9ed64c32d31e68860ef05aeb03bb1f00de09eb0b1e1825a8ed00a791dd690047600000
private def selectLow (v:Nat):Nat:=
  (indexTable >>> (10*((v ^^^ (v-1)) % 859))) % 1024
private def tokenAt (i:Nat):Nat:=
  let j:=i/64
  ((if j<88 then (if j<44 then (if j<22 then (if j<11 then (if j<5 then (if j<2 then (if j<1 then 0x180e11ab11c1ab0010d50dc13e1a70100090050bf1a51ab0020060100030341941761211a910904b00306d1a900114318407e1211a900214310d01b1540220e700509200d0c201906606d19f09e0e40fe14a18707432a0dd68e151e3ed63132 else 0x10ba00804a07f10703f0010a11200f60cf0350030700060be02709711400800108f00407004305800a0030be00d15f1a91631200c116a17b00304a09e04a09300207111102a0081280c61aa19c0030d90090690c00121191820010a50060ef) else (if j<3 then 0xa11a60930061860091200090011191190010a51a603100a0ef0270e804419405e06b16b0bb02500215400510a00a00502d1a900114300606606b0c90010471870fc07700306603f17816d0b80250020030070be0121701970230230010c204d else (if j<4 then 0xec0ca09f0710610030780060d90c503f02002a0040e10890d30770010070821350da0030700c50770900121860031430070931a917106d0ac0020ef00604a11b00c11a0761980020b402004615f0d41a70c300307800715500a0d20320120b3 else 0x1300606216f0010180ca0b20020be0091690a313a1a317800209b0d30c11a90010d300417100717400f17c00c0ef0ac16312011d1630ef0230c80070021200190010ef00812700d04a01409303919405606902f03a18c19c002008023070002))) else (if j<8 then (if j<6 then 0xd501f0030bc1800010c90d31710ac07b00209e0060be00d12701e1200ef1aa0670090010d400501200a0e801e19404600e00a1a700106c0040700d419d00113d00400b08902305f00200e00c14300107700400700b07b0280b202e0010b2003 else (if j<7 then 0xba1aa0020d500502a0f80ce08308000209f0a419d0011161910010020070c500f0a619411903111c0311070bd10b0c10020c500806900d06202d04a0551a607b16909e0be10b14a0cd06b0010d400205708f06200415c0ca1451380030120d1 else 0x18d0a100206510e0a400205b0a609b08c00506500205e0070e401213f18802b17c12600109f19415d19d0d10c500301300c00809310f0700970ba00106d1040010230071271550020d41230230021aa00706901408c1170d51971780020c504e)) else (if j<9 then 0x8607f06b04c0041a800708801106902206204c1a60d20d40400e40d10c00261770010450b90d10020980f704c00103905f1a90010cc0d408217f00300300914300f0e401a17c0a601e07500300400101a0310010c900706f0f50990020d018b else (if j<10 then 0x1090171350d30770010070ed03a0c219f16500104e07e1431a900106600506d00e0e40df0050de0cc0010071551a81481a818b0030880060e400f06907b03119405f11211d00109e0010310a500312000a0e80820061a807f0601a8003146134 else 0x1040970e10030af00e10f00200b00402e0010e80ba0ba0011270040e109017816d17800201f15517800217c00a05101808c04b19b0a00661a90011a20d50d20020d31a90cc0020070ff0330410010551980440010701a900106600706d00e0e4)))) else (if j<16 then (if j<13 then (if j<12 then 0x200c00513900807b15d1690020930661a90d30010e40050010be00800701c06d11c01904100102809c1090020b511910600100600400111c15d00109f00a11f0c50d20c715d0ab00200100700508500a0f90230860010880031a60a20010d2 else 0x100b00a13500f0d20260750470dc09c15212911d0d500410f0cd0b60170020420c60af12e0800040020b600709b0380ba01c0020900021400eb0030da0be1120a50ac1a517f0ba0040890071a200b12e0170930ff0160011a803b044004013) else (if j<14 then 0x1a01ab06a0f20020d205f01c00207d03a09b18c00307c0101a80200bc1990b51170950020031ac00617200a17100f0b60e114d09104108400313a0cd00100f06806a00113d1a10d00020030040091aa00a0c113606006115c0120030c00e70c7 else (if j<15 then 0x1709f01100114000406310008e00213f01b09b0220d100500207103411e0820030cf00a0ea00e13d01b07c0230a807c0b002e0200270010bc0060b611c02002d11d0010a90b61150d208012f04b0321000150021230060ce00c07c0150e4022 else 0x50d000f0730160740230de0eb04519100203700302b18300315a0a907c1ac05a1ac00102a0051830090a615907c08002710007c02b02a0a600318400805900d08402412a00702710b00106809b11000117108e0f003400212400506700f0b6))) else (if j<19 then (if j<17 then 0x106200703900f07c0ba02303c02a0d100308001304214b00205511114400204d15e01300504d00100210600704c0120aa01b1041590af13704d00210410403a1930030b600a0571a800209007c00f01009600113700405a13c0660340010c4 else (if j<18 then 0x1019e01a11416f11611d00201d19e0010730bf1a507c0c30020090090a90040091a500313a09809100209900b0b80e60310470c10040730191340230de0491500820f40d31330fb19e09a01e0030871aa0281ab0020010290d30c1001043178 else 0x12500713a0020e400801e02c16d1250021080f21170020240960f201a00101c01c19001600101d00501e00c0fa01712c0a80bf14908a0a90bf00301e07b09004e0020b818d00106a07e0d306503a00200311b00714904e00105500502f008089)) else (if j<20 then 0x20890f013e12f0a700204a1110c400108d0040a600c0aa0d708202d0c019e00107307006d00407100203911601611e06a00307300c1340150de02f15002b0c40030320a30030ed00600707507b02d18602b0010750050740090dc13b008001 else (if j<21 then 0xc06c01c0e50d006b06418e1230ce06300413a00706e13a09900105500512a1410090de01414910a0040080011180fb0011190ac07f02d0020070070861a702d0040dc0480210da0f711200300300712c01411508d0f701e1150010ff1820b8 else 0x210010460dc0981a70de0c003e0020ce0070010d70b800108a0010c706305409204c00205c00601800d0640a118608200803e0020bf00714104609b00103e0ce01a04a0ce0031420b500800201713f0020d700400200214100800706300313b))))) else (if j<33 then (if j<27 then (if j<24 then (if j<23 then 0x8006f0040d400100208000607b0020050800ab1010501521570020310e81070e315d00215700602500e0fb01412c0d10d40040020d30030d200207b0380470270d309911e0fa17d00208b0061a900a0cc0d40d30d40a90020510060db01612c else 0x16308000401202203b00101103016d0020e70b112209500107f04c0fc0010800b504e11b0470020c50060cc00c0cd00405f0780010040040d304d0fa04d1860020020950c90ca07e0030d300615300e12d0170db02c1a80360cb01204909307a) else (if j<25 then 0x10c900601400e06114d00416b01e0e80010fb0051a00a105a02d0ce0020d20061460d00d40d400104018300400205e00906909901f00114500413e0220ca0400870c00b510d0e300208009207b09f03d00207508402400216300a13d0ee099 else (if j<26 then 0x2001f00100112107d0010d400406118219400213f0620ef0b700103100510e0150e81990180010191940011071630060610550fb0ca0010ac00703101112003e03e00100c06500c0170020e115d0060d10700031171780020c913f07002e178 else 0xd414c1410020cc1a00ce1380a00d10010010040bc0090c701014b01a13c02419300f0020ce19a00206e0670ce0051ab00919d00c07504c0d208c1471180e726f2081400bb07800102d0470b70a10020c300508e04f06509603c002115006092))) else (if j<30 then (if j<28 then 0x9b0e303700110c09119d0040e00071a40010d909b0300fb0030560090f10140dc02c13616f0570460c709b0020550d40010770080cc0b70ac04805a00a11c00d0df00514b00a13c14305408611816f0cc00305708609401f00207f109001048 else (if j<29 then 0xa600106605b0051430090820fd18617f14300203f18d07b00111c00408200c02602109004b0c108b00103b00106b0671ab00200a00600206700100a0050e00cb05602e0110020e011b16d01c0cb0be00400d0170ae1750010fd00505a00e12c else 0x11430751830010b01430050bd01106101a0861040090bc0ca0010a800508211a09b08a0bd0bd06403700312f00700400b14310403107b00208205b0f800101111607017804a00303100a1430110261901580b603f1410fd0021430cf0350e1)) else (if j<31 then 0xd000200203000513603301114a1280041060350f805712100109518c00218c0cd1a310800404903f0c302203b0930040c50070cf1190040b007503b02200107200412f00701100c1430260150560d51a70030600c30cf00100200400100102a else (if j<32 then 0x19f0070010d30770ee0740030eb00914300a0a00010d303302210900210605200a11011110400100200601100211d08a18f0640fe1000020110071020b50fd00115512c11d05310900112500510219f08f0010d30180010590070150150d2083 else 0x650ef0090020d20070fc00b01513901818e0b809900300702e0d30d40020d500511a00810401e16f0740050dd0860cb0010430570ca1a900105802e0d40010a500312c0060c900d0de01304402a10c04e10d0180070c70300a00010c5005022)))) else (if j<38 then (if j<35 then (if j<34 then 0xf0ea01211f11910f0020140cb0dc10f0011460050250571080e910b0b30010c400510c06d11e0100990da0020eb0051430090fc0140fb0230110020d50220c90750d50230030b50060eb0100c30c61870340c10020590080110040080790a8 else 0x1300420b500519007102f00718e0da0040ca03404214e00610a00a13911910a0db0030210130780260840610990cd1951590ee12f00b00514b00112c0051430050140450010fb00514e10f10111b1a408300202f0d300206f00509e0090fb143) else (if j<36 then 0xcf19c0060fc11e1210010aa0a70070010f511411710401700207a11c0011470090a002e09d0020010920c200108f0f500906301e1390ff0e707008101b0011870050e402202c07a0030a000e1840060b816100109e02b11103b00318e02b006 else (if j<37 then 0x1870010bf00b0840140551920b90dc0010d90b60350870bc0cb0200030d900614300a12e07715e0c502204e0c90220020440060aa00b0eb05b11404806705100d00218c0060091080060bc00c00305e00616601208403216f11202100700118e else 0x17b00417d17415a0210d400202800608b0120630240c604c07313e0c500105d0110300610020840050aa0471a900100212606105b00300105c00a0630220880d000300201f07a0070bf0410810da0bf0d30020aa0a116c00c016001047004003))) else (if j<41 then (if j<39 then 0x1390260630040720040a000800112a00502000c06008e0020841040c706900112a00507a00c06406402a08c0510ea0020380040ea0020fe00a01000d0de0d30280180830b60bc0ce0010d31a40010b500502800a0100d415300117b118118001 else (if j<40 then 0x12102b10c05310d09211a00819d06b0020e607d0110010ce0831940011600820021a500701000d07b00f0020d50010bc0040100070b50020c602e07004000206c0050cf0820a11040350020b700a0030260d30cc0030020aa00517600a01f012 else 0x2300203400900e0de0a70e01a40010df07f00115f01b07e0010d300400e00f0fc1960ed1770020d50010020030030070340c70010d50040e708d0dc01f0560ac00107500410200200700c00200612011907d0010d40040d500711300e106019)) else (if j<42 then 0x311c10b0260c40020230060ea00c0370660dd05500101103302a00601d00903300200d00710900f11e0bd18812c00219a05607b01a07c0020380120d10c400308000a06e0120fb12711809d01d0020f000500a00215f08a0270ba0010d5001 else (if j<43 then 0x380640011771a20c904c00104400506a1aa0bc19003f0020d50a40bc00207803f07600208900e0c80690a701a05e0e80020060320e81a408a0020060060f41130aa0700031140140520350ff10411104000906707f0020230050ea006025001 else 0xf912500500b0080060ce0d304d0bd04d0730010f900500b07c02a02413300601015c0030860091090150f41100f807a11211111200200900511300200303d0f800401b0660cc11e07a0c217616c00200a00603d00b10901d1140bc0b6119001)))))) else (if j<66 then (if j<55 then (if j<49 then (if j<46 then (if j<45 then 0x500206d0050f600901611405c0de0030e512110d0ff00111c0171200c211811e00d0031a700717700a03702e03610411b12211b0020bf00609200a09101d1230370820611a50bd0891750c80a10c109004705e001005004058010135135001 else 0xfd01f00107400500400817100d04602115f09512c0a00a400202700f1040020b01a00810a80030a90b30f701a00200a0ca0bc03301f0020a800603c03c0a108a0a80a10030fd03500818601704611c11f00205300104b00503e1ac15702801c) else (if j<47 then 0x831850100990020fc0b810c0640010a802c0011a411b0ed06309e08b08e00107c00505500908a06e06218d19f19300104700402700715200b17e0210a91200ca00100911b0010f501b00106c13901a00200101d16e0050cf1a90da09702a023 else (if j<48 then 0x2001317101b17f0240a90491900540ba1a909703800c0010900da1a919005f0700021391200310700e811919600106800410e00804602712001c0200021580060820140cf01d03f02515f00a10200500107918103618302206814b0020dc008 else 0xd314600213d00b0d41970070b200914d0010da0050a200a18506a05d0ee0021460050ee0bd06b0ee00203100703f00e0970010d00131391780030af11517e16a0070020bd11c1a51460070050690021200391780020b602a0cf001119007005))) else (if j<52 then (if j<50 then 0xa50cd00302013500401c00a00e0c511218d0010cb17f0011350d313500200300c08602e03800107b06210e0b30b60010620051710080f90ca0c900100209711701313300103100506500c10f01c17416a1120011a90b30c100700309e002012 else (if j<51 then 0xe0ba0ac00207100811d00b06d00e15809e0ac00214700800700611500600200504a0671a500304e1121150150031161530c61870010d40050571040ac0ac00101500511d0710d30900020151160ac16d0080a50270c10461660ac06b0a9094 else 0xcc06a01300109400514d0c913700c0010950c901a00200d00914408d05603700109e12a17800113c00417b1a61191190010150040b70010bc0c41a20510770030b700809e0110b301e0af0440a202806a03b09b00e03b0ac0020710ee092001)) else (if j<53 then 0x11a08913c00401f13000d0a500a11a01400209705100113c00b14716a10001501202300307b0071740860ba17b07908a07e02300201200906a00209000a08d00f09e0300b30c900309c14900200c02d1410440030cc0020050c60010090050a6 else (if j<54 then 0xcb08002000b1830ab0c000312706000106b00c1920130bc0440400b40a01bf0a73dc1876940fc0d302f00106a17005605600106b0d900608d0ba1a200100e00b0cc0010d300402a0200cc0010d30ba16d00209700801501417b11006417019d else 0x50c41750ce00201c0101470170f20320e00dc0ab0021a91560021630e60e11480e50011a80750070e700e1920d50b20c40780010ce0d30011ab0d50060010b60040600ea0271400b210e15200102b0061ab00a0e701b0e002708013c02b020)))) else (if j<60 then (if j<57 then (if j<56 then 0xd50d20e10a10761a703e02a0d508408711c0030bc00817200b1980101470170eb0250e710e1200e90ba10b11c1920030bc1a70800d500301c02b0b902f0c30c40030d500709501514710410e17500106719907910e0011200380ea07904a02e else 0x8b16b1040020f200901c0d408a0c413c0b41ab0d50d10010ce06e00102700916b00f04002814e0311470830e001a0960200010bc1161a70600800030dc09802b0010bc11610b00615217b02f1240120470ca0d513c00313500714e1970d1011) else (if j<58 then 0x403d0121440010d507900108e00713501110f01e14e19119000100103e06a0020241590790020c40eb04403918e0390010e700700514000a14e0181720c206f09504007900210e0c30950671200ea02918f00a00306f0070f217d13d067001 else (if j<59 then 0x381750020670700c20010bf0c00b90020bc0600010ce05d00106700e0c301a16b01602904b11b0af09d0f20010ce02e00116b08e0bb0a80830020010060240130c30d50030c40d20b900108e0b908e0500011030050630060020010080010dd else 0x13100400208b14e0da14e11a00307800b0230cd0710e204907100311f00702f01b08415b07e00108811c12a11303600405511a1280551090880ff00105500509d00a0dd0f905500400200314e0470e71400020d500506e0b40021780be0020bc))) else (if j<63 then (if j<61 then 0x721000c006b0020ab10b00107c00917201204003e14706014008b0e70fb0a014c0300d411700110100508603d04218e07100207800602f11d00500302900104700402f0cb0bc09c1a711c0010030050230090d90130550ef08e13514e17d022 else (if j<62 then 0x3c0071071950d40550cf00104e00507d00e0ae00a16b0640871a00021940a40010ca0040c30080d21191001190e31190720e30030760070eb00b0b51a41a00870d511200101d0391190720200040b500b17900f0150bc0d502b0d20d50020ab else 0x17201d13c01b02c04b0020cc0cd0020010720010ce0020ce19200106000502b0640010d203c0460060fb04500200100607603e1ab03c0eb0eb00102000704001214706b0011720090bc0010d316c1150eb0010190050640ba0af152001080156)) else (if j<64 then 0x11a90040b10131a30d400202f16100605c0e21a80e90010840f800112418e00905502206d10911c02d03a1a900117600613600908f10709204e02e0d20720011000050590060800f205a0ab0bc0030601190b216b1200ce0020600070b5011 else (if j<65 then 0x740d50e30010320be02c0b70d000216a00613e00d06801b11f02d10804b12e0550781550d50bc0ae0d91150d900204000504e0ee1060d31060290181a900204e00500318014a00b0ee0710c101301a15f00310a0070360170920221a9022198 else 0x1ab0d50010590050a30110e40430340320e30750020a418a01c07918308a00210b0051001910bd03503200109900407200808e0130f904f0b719a0d00940e30c00ed0030ef0bd0f10020f300a0ca0fe00c00c03e0020e50340ed13a0e50040ca))))) else (if j<77 then (if j<71 then (if j<68 then (if j<67 then 0xd200e0ee09907512e1520551ab18004e0cb0121670020d20060240c70400ee00300e0131790190ae0340d913d0910b20301230bc0030320100d401a0320c80d50cb13a0030be0061930090ca00e10801313810800900209a00c0d500204a0d2 else 0x309800c1640100bd02615d0d504b0991790010ee0ce1950010400280d400204e00813908b1470d214700e00309919515a00112400413900d07d00e0440e70010d402f0030550e004f0011390920c40021aa0020d31a900107c0080d200f07d) else (if j<69 then 0x8200204807e02909c0df00c0030d302915b0010d300407200c14800f11510d05f02d0020c50621a914800307500a0bd0c209302201500202a0be0c20da00206403f00110004701500202a00c1260540690931260340010c500402a15f00213a else (if j<70 then 0xca0011780020c316d0290060d500104700400c03a0021350010ca00503c00f03501d04817b0bb10801903c0d00010030040c30070ca0520460a200200f11d03400104600402300b06b01918a04716407608e0fb0e30f913900604213f082122 else 0x10c30b500218a0190010390751a000205c18a00607c0010b20c40290b80d50010c418a0010c70010b500501800c17c0c40d20010d50b50d500205900805601e1990d50c30470c50d400206c0050221770580020b401002f01300100d052001))) else (if j<74 then (if j<72 then 0x14c02116a00100400411900804311200a07f19b0cf00318c00700501f04305f17b0010ac18a0a718c09d0010981780010ac00800501109318215d0ac0020b10190ef00205c05511c00109d13a0ef00209f0660010a200b0e801613f04114408b else (if j<73 then 0x15100310f00312800201312804f0520030e901003f0380f605313508f12e0b60fa0010a209018a11c00104600213000505a11708905a0a20040e807a14e1350f200105505b0010e300104404800118900300204600809d0130ea17309d149058 else 0xbc0ce0010230ae12400107900415507603101a01708a0020030ab0080030150dc0010020a10d300400213100500601605200100600409b11a0c406b0ca0b50010d511a00100600703803c0be03800d0750041280070910151931a30c30d3052)) else (if j<75 then 0xa40231350010020a200404900104800413a0070050c503012c00209700209118d19019300305f00c09800800500200600200108500414000713d1520eb0e700300300312804407d18100205900301b0e11430040a300d09201f09d02e184011 else (if j<76 then 0xb400203e00509d00a0f300e16a0ec0a100906806506800118d1a900118a0080030260c300104c0040910130f606e14e04200d0021280e301000d0ca01201000300600605800a08a09400d1281150650020580070910d30a70e0045001052006 else 0xc00e01470750750010470040e700718016711900b0430020b900617901304e02e0ae0690d90d70821680f30161770e307b0ba0020101740060451690010090f30b70050ec1a60ba0a407804900603f00404f0091381690df0bd00605f1ab1ab)))) else (if j<82 then (if j<79 then (if j<78 then 0x7f00308400610306e01806300206002800105e0d109906300309e07301b0e10750710020d10b80101a107000119400602b00e0760110860201240bc16d01a01a0011131181791160030710d00680d407d00202f0221280e40c300405c00c08b else 0x20c004801000107d00406b00b11c09b0ec0f812f0d500107c00710b02602308003514e1121a00040a70610b60381170020231780d50be04d0030ed00610800e0320171550b101a0c81900cf02100209e0cf0cf0010d41aa00510a0a7001130) else (if j<80 then 0x1912982c10f20fa10d02107e0570030f700616601315209f19e0bc1930010c20050b600a10b08507d03a0090d30010bf0040c80d30d500217503a1a705a00309f0120e81770e911b0fa00207d0e100114401307c07400109f0050e81350d2047 else (if j<81 then 0x601120020940060d400111b0a903900a0040c300709601412a0080a509e00115211307600305e0d50b507c0760020bd01f0340d20020d30da0bd0200030d500a1890960470d20010400d20b50020d500900801d0d402813305a0f40d809d170 else 0x7f06b11c00200207f00509b01114b11c03c0b816e00500205c05a06103107d0020900280ac0020ae00a10d01311a02e1691890e400113a0020560891a80010d204f06a00216009615e0010c900402d0200400020fd0120d400307e13a192034))) else (if j<85 then (if j<83 then 0x306700909500f05f0aa0740010290150d20c40010300050960220740a00c900209600605f0130be0250230010b603902e18208e00313a02c02e0c408606e02e00319900802f0140c501004702802e0030dc18211c00104800a04a001017004 else (if j<84 then 0x16c00109e17e04000219001a0850040010101440180340d30d500312a00708d0420ba0ce0d519a0670030cd00813301812c02a0fb0450961920d20a30b00020440381aa08000107b1aa0011ab00809618600f0010bc1160730010301170cb15b else 0x205d00202900202900215b00616a00f18601409401c0fd0e901b0ea00113d0ce1590fd00109500406700c12a03305c0251a20040010950050660cd0d50010950a81900ce0010cd01e00119900802f00e1621a502415009a0930940c30040ce)) else (if j<86 then 0xc719b0640020fe00603201002802c16904c0c50980cc14501302a1a50de15000404102d1ac01401815e00102b00402f15800a0391170bc0ca00800100300405c0cb0030670030ce00d0c303802d0d500109e1920c30a013410712813f1730a8 else (if j<87 then 0x513000209f0d40190020bb0c30c402e0d500202f1990070f416c0ca00113c00119b00115800416200a05f1ab04e0150130010580240260dc0dc00102700403e0210161960320010050041a00081620120a40f900f0d100219602600119b00f else 0x10471aa10b0010d400409d1860010d10c40020cd00602f01209602311510c00219b0e302100100102e00105f00502b06700206000502f00e09601508f0050c60c10020060d31a900200300e0010cf11a01101f18a0be0eb006007014198008))))))) else (if j<132 then (if j<110 then (if j<99 then (if j<93 then (if j<90 then (if j<89 then 0xdc0d30ac0860030d500903006804e0010190bc0010e900b0bc0c30bc0021970061020e610602b00106b18b00600612300202300110c19000112c1a103a06112d0040cb0091250100c602903603a15b0880220ab03e1030030510060740d4018 else 0xec0030f80790010dc00900601518b11b05611513b00202a0200731650030890260230011780040d20521100010da0b104e0010d300403606400100208b00209d00605f01203002003316501800103000608f02d10202a005001001076086001) else (if j<91 then 0x11404e11803d1ab0030d801800c00218519b0030ba00108319e0bf0070d20460300790020130c20490890d200405900b06c0ce1550010050dd01200100500402f0160730331050040d201016217f0011ab0bc0f613100203000606008900c0e2 else (if j<92 then 0xe13c01a1190250e011900503200109301e0de00217300a05a0c00011aa0750060ea03702d0bb12113c00306411c1a00c00500b30020320a700811901117d0ca0340d11960e30ca0051440c70010750d300106b00e0e00340d907c14e0ed135 else 0xe807805c06b0010e31a00800ee06010700103506f1a01a90011000670a00011841240031000070a400e10b0161191771a90010030a01670020e306e0f40910f100207f0f800200100304806e02b0010b50290e80c700106e160001184008024))) else (if j<96 then (if j<94 then 0x20010d00030010b70020620030580050230d300105b00503f00918d00d0f600200412e00102709b0480010b10050d911900e0f512400213c0060200100f90a80d00a40010aa0ab0a70a40020aa0050ad18d03f00206201011202711504010f else (if j<95 then 0x100090cc06e0a100117700404f01212502b10c05d15b0a912810514500a13c11c0e200100a00214510400b13c14500411f00c0f30cf00a00101a0cf0010b311700a02d05308601a0030920080d902311f0890e20030e900603601911802c0d3 else 0x512001203800110703f0d31390010030d30290010120040cc00b13c19c02903300202c12d12500203600900a01e01c0330020060ad00305f00a0bd0051aa05c0360020b30020ff0860010060080cc00e00306802e1860c90131a00010d3004)) else (if j<97 then 0x7e0020c90070410020bf00d0f501013c09100603300100302c0c908c1181380020d90030070360cf07800d02211500100d0040030080ff00d01302300200300503601210202300a06b1930e600109101200115113407a0b0001001038006118 else (if j<98 then 0x7e0d317d0741ab0d814c0e507100211b00710906716600113f17415300200301b0011140a919a0010d500401401100d02000a0441060770ff0050570a10730010e80e80d10010db0c90820021a51a500107d00b0de0c900411e09400101f03d else 0xcf0010021a91110c10010ce00407b0ee10d12101000c00101e00402f0090220171090dd02f01400201b00511e0d50010090350d20690030150bb04b0c40ce00207b0010d20a20010d500500d00d10900500409a02800210d01b00101400911e)))) else (if j<104 then (if j<101 then (if j<100 then 0xe10914110d13c00200107b0d300210609417714e10402111b00310900800a01310204502908808103308100200d1700aa00511600201f07e0d300210900a0290121251840b800b0170e702e0020fb0060440200b507300200100511000b04e else 0xed0c40030450020100d80031411730970420010910051190120d917e0fd05815700b15814400811d10e11400513f00502600813f00213c11d0aa17d0031060b01771740e600201900610c05c04c0081220011180aa00101c02104511b00310c) else (if j<102 then 0x30a60070b00d10aa00100508a1120fa02200300200a0d801611602501217405d01200201d01200108c0f314600200900e0df03f10f06e1180f016b0d30580b709112d1a70010011811a603e0db00119800113c00605f00905c0100850a117c else (if j<103 then 0x811611300205e1890d40020b800714e02304200f0010d40150040cb0030b802000119217809a0ba0010020040d80070bc01605c0f61a90fd0010090bd06e0020aa11b0e00020a700411401a00108a0050010c300805510506e00b00f0ed1a2 else 0x13813a0cb1760cb00103e00407a0080600270bc17806f0d500104000402000504108f00204d00200d0070a201209c06b03917c06b00108a0040a604b00e05001000e0010a60040560090c50130a903a1451900ba11a02009c0020b81740010b3))) else (if j<107 then (if j<105 then 0xc91780200cf0020bc00605c0250010550990630ec0030ae0501a30010cd00402f00e0e91ab0011a10020260d407c0d30600030ac09904900205c00a03604205e02214b06b0010240050b81a30cd00202f00d0e90200e200203c02014b0b6003 else (if j<106 then 0xa50010d318a0a40711440020a000613a0db0050ea08913e00219208306f00217f00b0481a20e605c04117f00209503100102e0e20e60b70ed0d30860020e50050ea00a09d0161230321040400bc0cd0c302e00400e0d40010500d5178002092 else 0x7904c01d00200301f0020d50830010ac00500d01100501f0020b90dd0050d80031ab00a0f507115e01f16e1850021090bb0010d401f0830b80cd0d40030760080f500c0460150af0301a10bb19918200518c0010030041630ce008067024098)) else (if j<108 then 0xdd00106707400114400715700e13f09d09d00107c1941161110ce0310010d300402c00800d08e11611115e02e08e0020ca00208d00600d00c08301d0af0c90150150be0080d300208b00604d0af07100104d02915c13a0030150090d80151ab else (if j<109 then 0xbc0a800f0a50e200305c0cd01c00213e04101400f01b08d00311f13911f1450030bc0e308108813800100c00405500813e0160130220e903919a0d00120010aa1a601a0010550040a21a601a00217817809d12500315e1860d4002002083021 else 0x505500117e0010370a805014b0010530510310390011a300508b00b05400f01b17f0540220010bc00100f05b0d50021ab0050b209400910d00e0a80140df02a1a40d204107a02e17f1ac00213d00508200406704107a10e0a80b1003082009))))) else (if j<121 then (if j<115 then (if j<112 then (if j<111 then 0x9903a11710600201110600102200a0ff00f15401c17302c0bb05208f06f19f0b00e418014a5fa3b313901911a14606f0541860030140071171460e80540bc11d0760bc01b09400508a06f0ed00f0020bc08d11715005400308a00b0830180a8 else 0x20010d210b0370020ad06d00504809600302917300704712100218300a07a03d00507e00806603307704b17d04b00216c0070700990a01760ff0470020700050ad00a0660070030b40aa0a00010ff05c0ee1980010770070d315b00712816c) else (if j<113 then 0x2c1870ee0bb0cc0020d30d302200117d0a00010aa00700700f05c03a0440010221870cc1980ee0cc17600209900507e00a0660100880ff0f80d304405f0030700990991210021a90050660cc0bb00200a13c15400406603300100700b1980d4 else (if j<114 then 0x6b0041920010d006405f0020d306d00114000c00e1a90d307706613a0030020da00613c0330cc07704407e00219800705c0130070471430d102800107607601800203002e0020a00010300050a60d30440020b811704e0661870d3003110007 else 0x7e0020cc1100c203a0010551350f509713c0020660050770b60ba0ba0010700be0060cc01505f01e0eb0601ab06b00100419d06b0010670040d90cc1a918603c0200010040050ca0cb0d200414700b0cf0cc0c80230c10030cf0060dd017140))) else (if j<118 then (if j<116 then 0x17600f0840010a90bd0ba00200e0b816702b0030be0bf0d50400010be0050b70660d50010030200010d20790070390d20cf0010030050770090d316407908505418603100204a09606605f00300e00a18a00f13c02305803a0cc0ff0c206d17d else (if j<117 then 0x16c07702c03302800200101e09614602900719800c01b01006d02f0880581a60fc0dd11b0e50010010050e000200b15b10610600105c00500e0440881870010d311704415b00306d00a0551651280081aa04b00900100400300a00806600c077 else 0xd30010da07003a00106d03a0010330381aa0d40210020181870220cc00306d0c50d300200e00a0921280020140050070160550d30cc1a900a14316300108c01f1840050110091ab00100600e00d00b0110010070770061a900d1a20180700d3)) else (if j<119 then 0xd500407b00e0690140c800108d0bc0020580ea0330021020bc09305807f0790020b500706a02200505819100302c16c00708107506f0d500104719105f00514904703b0010811210ff00204b00a15b0130bb0300eb0601430ff07f0010d3047 else (if j<120 then 0x6600100619819f07300106606d05f0010d30550ff0111800010d30da00707e0140770170cc02a02002a0b70030230ba0af00117f10b04300206900806d17f04619002300206900612418d02000105b0a906f00900500213c0051380030d1001 else 0xf70410020b600503b02702e00102706e00218c0050af0090a201815f01c0820390cf07d15105d14118400100116605e00200400813c05e00500405d0010d30da00a0081a90ac00105f1a90690010071a919805c05504e0040660070e400d06d)))) else (if j<126 then (if j<123 then (if j<122 then 0x900020c115b0290f300110d0030ee00701101509709e00101c1850d20b300102d00512400c14001e00e0310150460c30140010b602715f00618d11001a0d700400206000312700100500507a00906200e05b19e0a102703803a11100216d034 else 0xf13b0990a000105c0040300d400111a0f71180d406005e0030bc00708e01516202208c04f0be06406e00106706906500100107100506a0021a90e41a90021470061401a905f05f1a90020e40b70030900020890050c800d00706b0c408d0ac) else (if j<124 then 0xca00113e00608001a17002b0930df16b0df02100204a02103901a0011001110010510080a600f16d0ea00204400d0b800110d0730380280200020620470d40c30cc00300200603200e11a01916208013e08000205806b0210010a40040850d1 else (if j<125 then 0xb200a09815c0310010ef0af00d02c1751800010e80070620ab0131aa00105105d00502b00811301717019109909400209601201f00209800c0061ac01800409f0d20d20010d40bd0010d50d41aa0ce0010d500503e0d5003002113077072013 else 0x115a00410a0080a700f12401b1950d406a0ae09911c0010440d31760d50120220010031240060070fc00b05c0140920490a00b418e1b70f506e0920060430010490041010301a309700100c0040fa00712618200617c18811a09005700215d))) else (if j<129 then (if j<127 then 0x1b0ff0021210061430090ee00e0dd01315308b0770e40dd00305c0ee00900702a18701a0210010280d40020d20d50470060c401206e00201c0060a708b00c0070100990d40210c80780210f00021030060710d31870010990440d402816d0ba else (if j<128 then 0x909211709604b07504805900305502706e00702900705004900208400608b00b09211008811a0010dd0e70060a711a0410e40091950020920ee0080440270990330cc0660a30030d311017616c0880020aa04e00704408a11b0260c20c205f else 0x400200218b00307c00400200200603400d1680150c80230360770111910010550290bb12117611a0291a903a0020e400504411006d0aa16f0040550120070190630510990c716818600101e06b0010b80360d50d20b50010600d5039002040)) else (if j<130 then 0x5511110a00c0cd03600306a10a11500100402f00c01c0030400091950120a001c04402900704205c0b00910080170020bf0a104c0540010820041ac00210c00901f17a0cf00108700100700202d1810040020c61a70640040020031610d107c else (if j<131 then 0xd30010110960550020aa01b0011510cc0d30bb00101800404400717601400702603d0210d401300103601b0d30020a00ac1821790010d402800c08b00202f00503600c09201b0dd08f0bb00108800404b0d30010ee0d303b006003003195180 else 0x1690760771aa0740011ab0771a807400301e0390021330d71870050b701207a0bc0d40bc0010d500300200201e0d500400200402700100200401e08c11a00203e00d1ac01816f0c70bf07d0d41a800100e07700200202d0090360d50011950cc)))))) else (if j<154 then (if j<143 then (if j<137 then (if j<134 then (if j<133 then 0x117b00909b02f04b00105700412a0350a100200100f0a500613a01311f00106b04200f0020910780bd0010ba0040a100e0d30200e902f0e605e0a40be18a1d61450f904306807506818800303712c06e0020d000517b075001006004025007 else 0x40390080dd00e00702418304404e0560b400108e13d0020010041aa0440080030490091410070470910ce00213700204000505800a17e09a0940e709c0020020e804b00518200109a00509600e04c0080491820a50490a50010a100413e031) else (if j<135 then 0x1600101d00d0010d80070960961580fe0d10010d800609d08705c07e06109300109400500709204413d00309500e0ab02608e0030470090380010010b50010640070400d50b50240520630030ae00709600100609c0ee0990550200ce0010d5 else (if j<136 then 0x2601308a00211f1830c706f05800201300617702606b0260250440020070050580090b01860c716814510c0031770c706b0c70020450050b000e09d0290da01607809600800300f15e00101d0e00ef02500104200514802c07818600204c0c9 else 0xd11e0b617e15e06408900215214b04f00211501500116a0a10ed0020a90120e10020be0010470020010d301806300204011a11d1980010b110200107a00711000a04402917606600a00203a00e0550200bf0020440060a000e09d02714619d))) else (if j<140 then (if j<138 then 0x11140f100800100400400f00810402a02f03000200100100500200100100310c00200100500510f00b1010131230250fd04f1350be12700903201011000208011902411a00102107a00603610709700200700201413d06500201b00700106c else (if j<139 then 0x200d31540030d502000c00900202400503200d10301d12f0390f202e0d21a91860020270d20890020d300402001c0020070f600600b04d0600c402a08b0010d50040d200802211e00912500112100502d00910801412a0bf01b0d30011080da else 0x90020fa00502d1150050f100201200100212e11a12200203200711d00e10301812f05e06a1310010370c40060020ff0b80cc0c50180010ff11719d01004f0d50030870070a000f0f101b11e0b10ae04707a11d00a0020e100501400a124009)) else (if j<141 then 0x18007500210310b00114000810e11a0250010030020020010010040110140d40d206e0010bc0040b500710a00a0fc0161240231350731000d40090080070050350020020ff0c40f60fa0020fe0020fa00300100212c0060ff00d0f100100111b else (if j<142 then 0x8819f0020e40041ac0c800316e00b18300400d12f07100110f05f0020010310041230d30b313c0020070050fd0130350d41900010020610cc0c50020d20d400303800712f0860040040010ed12300c00400213d00518300c09101c0f210b019 else 0x700702702111212e12600800203101a0e600310f12e00912c00211600512319403106903400115803b00116301707e00700200303100113515802d00112300c03501700b0291200080d40010d305402310400317f13f0e10eb00316e02e14e)))) else (if j<148 then (if j<145 then (if j<144 then 0x11600a02306a06317c0100e90b60030e40081aa01d0d912900a00500200617f01800106201c00500b02400211900302701114e13010e1190020d40d208900217108915f13c00b0011350071190ae00105c00500e00d035117009001002004019 else 0x1160080200f60200010100060e602110803f11806716b07d1170010d400610211c0011a602e1a71801ab00300700605500d0230b30d300100b11918017918000204e00600700c05c18c04904d11312e00304e05e0ba00c0a500207d1a5094002) else (if j<146 then 0x10b18106915e04d08c0020530050df00b10f0c70a50d519c0070d501c0020b500706311b0250a503107500206303711411512e0030020060d800f1160280101a31130180020a007e0c300205500d19b0a217a02804811d0d10021690060d800c else (if j<147 then 0x1800cd0b30d20030920060a00090b501e0c30a00d214e04019900209210e0ce00104f0020390cb0060b20150ae00207c00d0d901615505212e10a17805c0f30010ec14c00101601a1020010a60041480a418505300b14114c0030df008039107 else 0x50690051a900106b00506806702e0020c300c0c00210390450f20b60a800114200f0690020ec16009f18700208e09b00509e01d0020830060a000200110b0100b507e14900103807e09101500307d00914f00106309108d00204a0080920d2))) else (if j<151 then (if j<149 then 0xb90ae0c003c0030b50b20010c300c1001261a700707910e0e008000206700507508c0561830320020d80061ab11d1150170790020721830531160180b90040c000d1000be0a71800020110be08d02b00319102e0010c30681a400a040004100 else (if j<150 then 0x315314402b0030730020360090410021610020d50cb0370020310cb00200111706e0e90011a30050b500a0f701206501e0cd0260c804f0fc0a409917d19531c0ee1a70400a007c16e0eb1350b202e0b50471670070050c000d07901b1860ca else 0x1220030cf08d14703004103211c0010bc00400200809700c0fe01b0c602412406408a0b004500200f0611441a90020f30050df0a911b03d00315806b09200103600415f0980e51ac0bf15816f0d507a0730cf18e00505c00d0260210d4182042)) else (if j<152 then 0x7d05509f09d09f15e00200204d0e200200e0070db00201517b00107f04207100208b09f06609f0db0020051790e000810a0cd0920111a914306609c05500304400805c00c0a00130130b30010d400402814d0b60011340120bd0020090e1090 else (if j<153 then 0x3003000100403c0321160030ae0290330dd0030a00351a713e0010310f200617b0011a80051800300f403203203500200300604e00700a0a001803611d07100108401a11800111600402f02208807800600304e00405c00806301418e03f092 else 0x18e02f04410d10600104111708f00204410908f1a900105200501508a00d0f109c0e007200104e1120190020e712a05900218001003d0bb08f0270270010591aa00503601b0010a000c0db19c0020010041530010440060f500b18e01918702c))))) else (if j<165 then (if j<159 then (if j<156 then (if j<155 then 0xdc0020e800816f0e90e80380010410050060020520090eb01a0aa08714b13e14b00200105f11714a00301f0ff14a0020b113e0d014b1140020010070010041a900104b0cc0010a000105b0a90010540041500070dd01403601a16f0cc0d3002 else 0xc10de0760011210741a900200206e00212f0740020030a50070e000e0420ba0010500050781740ce00311809e0040cd17400108600a0c802416603b08b09f09208803311c0091130b411a05f12f0070111981a60b10021430e908a0010e50e5) else (if j<157 then 0x1aa01811f0570e90ba02e07511111700100207f0480d40ac0030c100c16d0110840071940d900100100c04e1810420020c800804e0470a503600507f0111240141a301a14c02117401a11d0010d40040ba00807814c00204a14c00211f049007 else (if j<158 then 0x215f0060cd01208b01a0cf05319c0b41860bb0011920030471670b418600201e0050970141480d30bc0020470850d30c300411d0020d400702100f1010ba0c70010d200104e00201a00600c0550030210d10c30d204100404702d004002009 else 0x18405202701c08b0030dd00700e00b04b1070c91140370c20010b401203e08b00214e00514718706b00101f15800511a01500700803d01f18e0040f500804401f1510710ac0cd17b00104200500a0ac0630010420440420020e700101a145071))) else (if j<162 then (if j<160 then 0x1170d200206c04f0e20020fe02700401c00313e1740280200280020ba00607f0370040c313e03000400900307810b03d0020860220280e200311601211d0fc08412401a1240e900302800810a03808b1101210eb0b10020dd11a00117601f117 else (if j<161 then 0xba0020051a116d10300207f00b08611c1151ac07f1450570061160230280d30d00d00010d209f1870020d40010d50010040040ac0ce1570d50780010d40040680080b31190ca0ce0d200204703b0010860f000a10f02508411c07c02e0010c3 else 0x412e01012501e0f10351280670eb0b114313e14000111902700111b11c0ea0060010470050d40010d31900230020d10061300d30d50010030d500102a00104700504900b0f01591190011140ea00113708c00100200209700506808c1ab174)) else (if j<163 then 0x202f00605800a0990100ff0900020d30010a018b0580070f807e06d0080e00020111410020010010c80d50d40b600c00200600712e00d12f0fa0430460e80c10fa0160f900201b0060060a304e0c30010d50920a5049003006012046131006 else (if j<164 then 0x400c0021361040170940bc00200d08a03e1170010ff00500a00d0f800f00c00c00100e0f100200d00201100a1280260030200d507c16c0021980050ad09600502e00101700508300105b0040e800a05800514900311a098044066044164002 else 0x7f09e00601b1150030f900700b00e1350121280550440020c500507e0080c20250e403c0dd13700613800100113b13313b13700600200700613c00200500100d12e00200d00200e00600e00100c01200513c01013500501013310b0080020fb)))) else (if j<170 then (if j<167 then (if j<166 then 0x113506f07d0060d111d00107d00500e11900f1350e40701a300206f0050d200a0710150e00230630d31761090aa0020990330011a603b05f0701210fc1a600618707e0cc00205c18e0f510601b09e09a0020471a600605f0d50d10d4001136 else 0x10bd00308300a1720190840200bc0580e70fd0e003a0330d30ff0011870040aa03a18d02f07a00305f0760d402003e03c0020f900501c0091350110e40b317b17a0d40b60030280d402f0020c600b18e0020ab04704b06704704000305c0d5) else (if j<168 then 0x7c0010d509403f17f0030c80090ca08700104b00219200510701e11f08e19200202e0fa07e0e305d0010ea02e0030210010d300515d00d02b0151640d50c80570010d402e0ed0e50010b50350f319b13a00310800603802507f0010b70640e5 else (if j<169 then 0xe00f09c0d906900409601304b1170c31aa0c800300203514306e14716e11906e00108300401500a0600ab00500100413f0d40700020960010d10010d006900504401004b02505205505909214a00100102b00107406a01600102900409304e else 0x17c0041970010020050e20021a302100101f0550020ec0011a300204d0010b700401f00b0ff0181841970d40d40010c31a30d50d200203511e0d118a01c0d213c0030470d300b00300314700d00e0ce07911b0010a40420060ea0d2002003006))) else (if j<173 then (if j<171 then 0xce00103c0670600020ab00a13500e04e01114e0660e70c80050010d41100020ca00202e1a30060bc1970d419e0d418d00302e1a300803508e1aa12d0ec0020f10051a308c00c06a11c00408700e0b202708708709a03c10000302700610700a else (if j<172 then 0xd50270a00090ca0750d50040b21190271190c70020b20060670100d212615d0a41830fd1040d20550ce1600030120060c302e0870b200319902e0c00010b90270010d518b0011a71190470c70670040d20100600250d90a011511900b00219c else 0x20051310060d50010040c30130020ec00805b0180a40a20040b003c0590030021470b70010bc00404311104f00c00205b0050a40140ff0371840d00d00010d410b11c19c0030031071920270010c01350060670271040010e419d19c0c7007)) else (if j<174 then 0xca00208716c0780020d91270270020a310c0bc0430a30040950170d203006018e03502e0b90020a000109a0e61330030021600ce0190ce0800020d50070a300f13501714e02d0bc01d08207d00206003b0910ca0010020040590910d00d3002 else (if j<175 then 0xd41ab0d50190030ca0c90d801903c05c0020ca0070c301301617910e0190010d20051750570f10270011aa11208000203c00919212e0a303904702b07009c0ca0a300415904e11200106b0640a30121a000607200a07c16d03316500215105a else 0xd10260ac01e0d20c70190030d819e0c90cd002)))))))) >>> (12*(i%64))) % 4096
private def parents (i:Nat):Nat:=
  let j:=i/32
  ((if j<1 then 0x50fc9b3e66cf95b3e455879828260a01629e58a71561d50fc004c944c85132029408e3ba38ee0a5012ce78b39d29400154618d58635518d5023760c74831d108dd01545013200000 else 0xf4e07d380ed40bb500dcee78656e195773b8a539b13e6cd27b349cc4f9713e4bcf5af3d4a5396c375b0dd2a52aa94a694e40132a65ad996b1f3ca8d35a34d47cf26064681915f3c8) >>> (18*(i%32))) % 262144
private def start (i:Nat):Nat:=
  let j:=i/32
  ((if j<1 then 0x95624318c6e25d8459f5c789dd2b6ea5a4a65697af5b09571500532748b114940a0f2d35b0c842c3c9f922807b01a6057a11443340640009 else 48069116306466517) >>> (14*(i%32))) % 16384
private def key (i:Nat):Nat:=
  let j:=i/32
  ((if j<1 then 0xe76d74cb0badae89e592285e75c6995d34903cd309207144 else 16772922) >>> (6*(i%32))) % 64
private def readAt (p:Nat):Nat×Nat:=(tokenAt p,p+1)
open KernelSearch PersistentBoard
private def initial : Board := child (child (root 857) 214 0) 299 1
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 857 1024 22 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 36 p 7 0 36
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt readAt selectLow 857 22 (start i) (anchor i)=true
private instance (i:Nat):Decidable (C i):=by unfold C;infer_instance
theorem c0:C 0:=by decide +kernel
theorem c1:C 1:=by decide +kernel
theorem c2:C 2:=by decide +kernel
theorem c3:C 3:=by decide +kernel
theorem c4:C 4:=by decide +kernel
theorem c5:C 5:=by decide +kernel
theorem c6:C 6:=by decide +kernel
theorem c7:C 7:=by decide +kernel
theorem c8:C 8:=by decide +kernel
theorem c9:C 9:=by decide +kernel
theorem c10:C 10:=by decide +kernel
theorem c11:C 11:=by decide +kernel
theorem c12:C 12:=by decide +kernel
theorem c13:C 13:=by decide +kernel
theorem c14:C 14:=by decide +kernel
theorem c15:C 15:=by decide +kernel
theorem c16:C 16:=by decide +kernel
theorem c17:C 17:=by decide +kernel
theorem c18:C 18:=by decide +kernel
theorem c19:C 19:=by decide +kernel
theorem c20:C 20:=by decide +kernel
theorem c21:C 21:=by decide +kernel
theorem c22:C 22:=by decide +kernel
theorem c23:C 23:=by decide +kernel
theorem c24:C 24:=by decide +kernel
theorem c25:C 25:=by decide +kernel
theorem c26:C 26:=by decide +kernel
theorem c27:C 27:=by decide +kernel
theorem c28:C 28:=by decide +kernel
theorem c29:C 29:=by decide +kernel
theorem c30:C 30:=by decide +kernel
theorem c31:C 31:=by decide +kernel
theorem c32:C 32:=by decide +kernel
theorem c33:C 33:=by decide +kernel
theorem c34:C 34:=by decide +kernel
theorem c35:C 35:=by decide +kernel
private theorem catalog:CertificateBank.All C 36 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 36 lookup anchor) readAt readAt selectLow 857 22 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 857 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 36 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN857Differ.Propagated857

namespace TargetSums.KardashevN857Differ.TwoSites
open KernelSearch WitnessTree

theorem agree {n a b : Nat} (ap : 0 < a) (an : a < n) (bp : 0 < b) (bn : b < n)
    (ua : (root n).u.testBit a = true) (ub : (child (root n) a 0).u.testBit b = true)
    (reject : ¬Fits n (child (child (root n) a 0) b 0)) :
    ∀ f : Nat → Fin 3, f a = f b → Represented n f := by
  intro f same
  apply Classical.byContradiction
  intro avoid
  have complete : ∀ i : Fin 3, ∃ j k : Fin 3, ∀ z, z=i ∨ z=j ∨ z=k := by decide
  obtain ⟨j,k,cover⟩ := complete (f a)
  have sa := extend (supply_start n f (f a) (root n).u) ua ap an rfl
  have sb := shrink (supply_start n f j (root n).u) ua
  have sc := shrink (supply_start n f k (root n).u) ua
  exact reject ⟨f,avoid,f a,j,k,cover,extend sa ub bp bn same.symm,shrink sb ub,shrink sc ub⟩

theorem differ {n a b : Nat} (ap : 0 < a) (an : a < n) (bp : 0 < b) (bn : b < n)
    (ua : (root n).u.testBit a = true) (ub : (child (root n) a 0).u.testBit b = true)
    (reject : ¬Fits n (child (child (root n) a 0) b 1)) :
    ∀ f : Nat → Fin 3, f a ≠ f b → Represented n f := by
  intro f diff
  apply Classical.byContradiction
  intro avoid
  have complete : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ z, z=i ∨ z=j ∨ z=k := by decide
  obtain ⟨k,cover⟩ := complete (f a) (f b) diff
  have sa := extend (supply_start n f (f a) (root n).u) ua ap an rfl
  have sb := shrink (supply_start n f (f b) (root n).u) ua
  have sc := shrink (supply_start n f k (root n).u) ua
  exact reject ⟨f,avoid,f a,f b,k,cover,shrink sa ub,extend sb ub bp bn rfl,shrink sc ub⟩

end TargetSums.KardashevN857Differ.TwoSites

theorem TargetSums.prime_857_differ_214_299 : TargetSums.prime_857_differ_214_299.Statement :=
  TargetSums.KardashevN857Differ.TwoSites.differ (n:=857) (a:=214) (b:=299)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    TargetSums.KardashevN857Differ.Propagated857.excludes
#print axioms TargetSums.prime_857_differ_214_299
