import TargetSums.Statements.prime_853_differ_213_298_by_site_305
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN853Differ_First.KernelSearch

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

end TargetSums.KardashevN853Differ_First.KernelSearch


namespace TargetSums.KardashevN853Differ_First.WitnessTree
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

end TargetSums.KardashevN853Differ_First.WitnessTree

namespace TargetSums.KardashevN853Differ_First.StreamMasks
open KernelSearch WitnessTree

def domain (n:Nat):Nat:=((2^(n-1)-1) <<< 1)
theorem bounds {n x:Nat} (h:(domain n).testBit x=true):0<x ∧ x<n:=by
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at h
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

end TargetSums.KardashevN853Differ_First.StreamMasks
namespace TargetSums.KardashevN853Differ_First.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN853Differ_First.StreamProof

namespace TargetSums.KardashevN853Differ_First.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN853Differ_First.StreamBits

namespace TargetSums.KardashevN853Differ_First.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN853Differ_First.PointerBits

namespace TargetSums.KardashevN853Differ_First.PersistentBoard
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

end TargetSums.KardashevN853Differ_First.PersistentBoard

namespace TargetSums.KardashevN853Differ_First.FastBoard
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
end TargetSums.KardashevN853Differ_First.FastBoard

namespace TargetSums.KardashevN853Differ_First.FastTree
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
end TargetSums.KardashevN853Differ_First.FastTree

namespace TargetSums.KardashevN853Differ_First.CertificateBank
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
end TargetSums.KardashevN853Differ_First.CertificateBank
namespace TargetSums.KardashevN853Differ_First.Propagated853
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1ad6ba246bf17894cd6c29bc63308995f338346c573a7104c6544cc4dc89d275831233d4e0d41f6c84d5d237a74d4415d6c6a1751441cc8ab3761d8a3474a1ea5857fc4d403417b53ed90da49081bb6cec913a745d5538e201a78fa3559e41a5075d95c6c2f8619051add109c5cce0e2b07f3789687a6e8a73ad20c44a43a7ac8758aae60074c515c5054b344a85f2465424db68930dd5992a8e086916f1156d0b8b2a2f13c249d5225da095525c8e69480ae2a7eb83ec64359bf67da541e619458976118659f6c70000c01b865b76466a51d11b79f210cbb71847cd35083d332b6cd202c037e3e25ef687e329bcbf8a816cef40d24523140c4aaeb0ec6e7b027221ca58e87abddf606781d5abc569957571509255304b34a152a7455f57991ec7544f89382db6e0c253380e2ac568a692d57a3cb608a07a4ab66f65f45b546d50f2e74eb2e3c8c014142e9096859da9748e135dcf682aaa556059750d8eae7a54f480ee5b8d37a8139ae4573f2a2194e935d3b7008e682bb698b14205998b03948fe6285e766a44672565c677ded1c74eb000ca0c4d9071d38693d6e1fe649c29ac84520904491fb7da27ce67112bd2f00971da8122c4cd4b3d44118410a4d0e62b85bb39d020664b04e3383058fc9f26254bdf08881008cde69c18c302428ac6005d2fcf1dbd04a2d2aa614eff3191b0349b4af27bb32b0f1991be577b4690a280225f972efa592d3a22f0ac31f7830b608ed9e5691d8006b223c58cca6b2f578335c90350cdb49b115341e1323634dd5858402aa1cd19e95f93f5ead8921bab227354a003e59d93d940b98fb71c48347e2566dce4c30e486ab47356d4a29e45930925628da41142de2e08d218225ba4ee1adc636f9a49818845df5d541a6da69441f12e846d3d32b32bf8f6f58c4be0573f1440bba86d099c9a19de9ddaaa61704904a853445e2c63dc2c82f37aaca5558b581ab597b5343b4d8ec13ba284a5a123d6a98110cb98f3b91364e056a84e84e88dae8b0163023f45da8f2419ad03a8c9361d24f1fd7048323d1e68666af00869ec32c810424e5169cf98ce2c109e94f073fde562e4117d2e768a1a96fe4689ac9b2a662561a27f7e2f9b4aefc7b0a3b1680022232f2e0c90236b10076357503f86de84fad76e6727fd9c64d8e70c7d9b0c221472526442468c44e2d4825ab806268d877d0199a1f011531afaf42f73e0286c721dd6a56f12743b142bcd8a42d2b4d4b4c04a83846a842cf24d45539c8c2bf0117323b3cc8745fc2091d99407b080f391ce3849dc19e49012d282fd267299567ebe2eec25678872d4070f8d03e79ed69c59b6347c3047190e8b8b25918586061ef4c2f3cf46b7716ed082a28eb3d2e82a9cf11508bc032231dfb47006039cd271e34b2fcca27dbb566cb30e0f6d56687b1c28a961857baf21a96d0a6b2a04f022b217e805731e2bee7c5970db507aa2584bc56cac4efc80047867bc307960d6b3b8039e8785a8021dc0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%859))) % 1024
private def bank0:Array Nat:=#[0xa7d3670d7033a70223ea12fc18d3de89808d2e6740320168b9d805a868b527c9ce9e76039455e8440448940044da44a04e0674e8a0c740d8e4e329f0d25e84743239a2d696591939043369694a9a6544ad266294b36932a89948cacca2902195780b6d695907d730373b05688d25b69da5a44b6dcb08e531a545521729a4cced690ec14d7d979a2cbf515a419a49f1c119a001740752d66a6b0cc4d83d140341eada49bd855b2006d200d24c726c5319dd2368621223991483824a3396d04735603894ed929da7e7c472fce0a94034b6ed1496a5e60534b459f248b06b07d3349465efa486d48a64914b05e76767b065cd71d2a956cf48a872e914e7a7e1ae5b,0xc00199ea6d7352192d84d96c66494eeb6b53e6e654191880e442d39a24877a1bacd8bf1aaf91b88264148cbdda1e8a629b16ce643c5245c262dc062e20ecb29d32185275ab69193b914e5cd21d77684562849553d4d334802030d1245230870dea76d8c5d42b5af384958d40d3ddd6cc94ec5e031a56cd248ba989d1e926a84b9bb3523f5292bea526902a91aca488188a4ae37b352081906c649e68d7e14c825ac11649a044cd15ec9ccbd026906f268140a32d33a70db4301d44d2a7bc1e9a36f8c5a519a583220c9250612d2c82b73b7060a329793765a385d9a60649010094949ee64c9b8d4e326d3680b1bd440201cc365a919b7d244932cfb1392e32ed,0x19e60ac042580cc84dbc80cfb276b0526724df6e30c5008fd8fd24049dd9c6134c5134cc190d868d2517d24590e0c8be42a33a66c5af81d4992adc70b4b4f10871109458536a455ab5275b3f60034df648d987524a4bfb4a4bdd14f44c02d4cdb0818ccb49019a0663396cd6009a6d36b4a4921503b5162a90299ed29c0234546d24d9bd23205028d3b45a8082b5a492ab32b61371bec363a46596c8eba1d0f5459d8290da89b13732d269384aad0e0aac1a8a633e5100cc300815a55681da4ece6690cbd20500ce9e79a5489a48d3989202175ac4a8fdc6d3266810920f4361caada865675a21c07a02190dbe3c271b280d9031a4803a969cdebf6026299538,0xa1458c284962a1f8ee869013b7a73c6e81ada3870cbf1019316209e9ad95621395a529a7ad266e1076bd4a282f633349b45beb634b16135759aad9126e40f6d4fcf4605c9a46412c629f0ca631a9a144a18c092a8cc29264780e8f6dfa14607c11643192614da164b1d5ace24ce14c0932d6ced3d301196905a14032525a5680a5395b50e679e0090401a4998d7a8690d3190502966c28c06674d464d1a7b981c0b45c746e6227486a8534fb4aa85a7f883d81cd84cda6522b56492b24eb488849658ca2784d92e34137e995196a350a180ea2507ce143cd5f922f193924d4d2e70d466865393d26f7148a4a99cc008851c6a269dafaf8cb41b1f8812362edf6,0x75d6470eb8c900c8a7891256ecf58cad8743a6590681220c240c100a5ee711a9bcdc2608d516c6571d243da82a8f14c5e995fd1c02838ab00932e778f75c72109ca6d0e86df170bfc0b22b26539290d4489dbb119e52efa78bcca94f066622bd38a0fa88e66329a32211c6440bf0ad5c8e1fd48d380c331ba9b6199aac0108896942480454e5c98b05a04ff1ce0672b79ec190c86cb667a4ade04d456c98b77dcc6cd48a10cfcfe83483526c639b9239400dbb122482064349a62d1b4aad3ac204921515e51532dbfb572a8f82ca90544bfe41b40374e06965c54349d24ba00ed9ec1322a28d494d2354d00dbf19a49856ce5ccedd7a00bba92c5cb19a478727,0xbeb69eec2a393a68cf278993fc2e141fa7a521fc27bf8bcf9146a952509552b9a26a960afa890a658b85050346f8574df8f979a2809a12b70da492698f4926882a2a6546591cca7b349a6cb5ab289954656e31b4c9bc02fca5a5606d9c61874b942a8311aa07632477d40a489b2d94c8331ad830d226624510923581e928d3b0527eda977ce1968e4db1e800ce469e6b1e3d2803e8cb452fd08196814db3c06c06a6e273192a94e9f652a23da3bef6ea7120f27870e0e9921c1cc555a49300115c0243265671488753c32380a90126428d2439676f53356a3ceda4aa249708663a60ad60a2b6338a2719522309c956c075e34cdb394e8e5b7199c83aa4891008,0x9a88632c98921f4076b2b2b565324855837a6c04c602683acc7a5c043365a188a77a666c5e4228939f6b6ca6de33a7d39ac19956cd090f1da468d4a5d9c7b96ac99fdbc684866592cc2ab03118317733b51342927a0ac5733338009864e494440a6f24130fc081736d48c2be49cc230a149966b40e3a0ab4a8fc47863797c1846248d05b971a0b60a234192ff5ea00c230a4802c961a0c6c2d8c2db49232743a9035b9871ceab2a945d992f58968a2435f25d3f03fad0226204eb81f43c9292a8536240867cf1b1d926e7a6d28874260f9cc921d43f190f0c9c6588c27194e468d5996a2d773041965b00532e9387c048732632f9092b2a33008cbe9b1c2ca1a,0x9e175112ce70ac56a583a9cc0824b404a89682bf86132d00c16a00c8ba0b15245da495773a22fb6311de5743262998b9c2e0020ad90d02928040c0440555830ce6b4169efaf50f3fb2ac0264081327a71575188383d0085f5b6a124d1416d8311100257d12404996f85b398aca0a0a6c1f0ccb81057b4151ca692c2a7e92c0d48191b1e86c53236095c62057628f8a9029133026c49350e4812674ec6a1903322451bca244f32ac068c4cb5473e82524c3c64dfafb1a01e3ec9d3a48a4512e74e50db148f89cb0eaa4a76d4561a6d269936a305a05265f95a2c8c8f3b21a60165924c8006b53a5b16e072066930b7a25ec687536a6521a735b4daadeca0d29a3,0x86a2a0a232d49b0a637a842a60ad15462ac62b7cea32ab4015faf92469b44fd4430410174d332b31e9a34e9446415bf3c961a6013a6009c459c08d33068c7349ccc5c0cb331a96bac9bc0cfed1ab4bb04f6124a8bdba73ebcb059149472f988c2305458c5905b30280580050b03472030082233174ab0219e6440d62d02810204c8e92d364377185c2e012487fc109563524a02a16d0777022884c2c966d50e33c829b6ec12362cd7248b4079a7507774155b34c448106e666922b303149eb189647e133ac691918f0ca49a8738e7f3482c10bc70611880c1a7d29248e089904213cda481a8877ad69a6a2b26841245326e0ef9864884424f76c64200ca95da3,0x4c191a958c65a8dd78d44a89a4af5b80670e30c6906380192923f0c1d1662b438998640825cbb252320c8aaf7a1d56f111f8ce9ab03386366cb64968e92d1e4cd104d8c3a6244bc9d95071940ec81c499967079a600eab0b538fa2bc015c6826589d374805d251a064dc75665bc179a6156d33279c3e79c3c2e4db70f1d83e962a108a4b20166b15a6556d23c3752edec4911e82008415a7d605320360d4a2e62898065557d34f68a7230ab82a3d43a904aa23734598105a5a69251b34d342956c56e26d754e215a55fb6936531f7684a93b432269b40030ce070119ce725041ec524e03c6e2e69032179434d05d9c2ed84409b733f0de064e3b012c72b5a692,0xe9c083949d0014bb389275bb492d336a785926dd6772490c680b004bb05a327601c493f092558b8d83b33cec9a865a2b4b466928ea7f3870191a98c3a6854bae183d1aa512138d1b32fb7229183d9d291acf49bdce323d639a00d59a402035b9bb191a820dc43cb43cc6ec2706a266e86a196934c98c78a2e9931ca49e63378680602393514d0cb8911f0c6018c4c374d0f692894febc019412d2246282673730131315254f8640a0c5222f5d4f356bd91022de60232052fe5a29c880a636b15ba1c4e2296a2cd8c404a2021bd0b5aaf292cdc66d331ad912cc9a07e751190989c3495e00d890199b465d2484b236c2ef181413c9153816d470a01320989b1ea,0xc5fa960044928b8ab7ca32dbe7776d389c37a14dac2a15210959c921419cf55b0c380038361069e28255fc29e7d9116d8c9a9a411c355592111524a07e5eb44fb4a8fd243a248067edd510ad90d301d8201248144917c62b30255ac08659f2833247a89ad9a4657226919b4912d597ca07deae9c6f2e190f18c8f42f48a6f3602df17cbf729c70222341f92b8d4320306a49631e68cdd062b35194c13f9d86ab9392779c010e4354b1069b663918cf4d440c031dad8e492076e35a394ce651aed4b5650549246e250f1aafc0dc214d3002de51c9f9e1489d256eac753784220a83fa42abb49e09bc22ba923f269995ae1d10c1cac066f6de7574c9fd4d332b35,0x34799432304d5740cb29609a40108ce2ad68a49a8aac6446532ba4055628a98fbf8673946bb19a123b196530ca5d718fafa515069277bd8154c9f4c601b9925302ddcc69e0a56266d6aa4adc952f36f1c85ca398c795c0a2ce5685899021c84863c812648c9bb80af60c6d8ad52e7ebf58249ec09ca932e2e8c1da3f198d052d3d4ca209372d32a5e9877794b2881c6d04ac31fab4b999a970ae7325ebe23444ec2db75bf5b3192b039e420b61b9c89ba6e6a6e1a8101611a3319c29609945740c76051b0bd4de89075292630b227e6a3992a0635114acf0c931eb149340759969cdf7b340c28f46453106321e69da41cd3d1e9b4c58dd4ca0199429cca515a,0xab1d039325c9c5244da4b4ec92ad73561c6b4714e5f34c5f55a76ac0ed468c9223159e405679392460c55241924060169596cd446556ab2118e2ac2a595016475c557292a46a36b536302276bf1576490164a44db52195931cd6038a21970e20533331e0215a01110968d3328e219c08b189018e9e9362544a5755889f0ad23a328e792c2439566421065c9e847a660cb32215584948c65649669ea49b03e1d611cc493a4d8ad6613e54033d466940604f51289b576cdc133eb04cb1f0c832cf8aed8264824b37817670bcfc1cab5257901ed23b80eacbb41e0330cc55a24aef10a4b4213bdb8373153110bf325c749583f4ed7324a499d390ee3e532155ad84,0x2007bc0019fcd464a91ae7d20da27e46e66014cac0a659850119152a257490359bb5aad082ad692c903ef2f5c674f280077b4d43b10c093240e88490e73a493cc5f194665c7092779362309cb5c9ad1e22cecec34d248745f4799378eb7546b475651b24925584fd40c30703cbd49314d3d4e64ff5d00c0295694320320403d22a458201a6eaaa361978bf9c2940a51b5e868c897447840b354c4bc010dc9d329514e8c99d6a0157524b50d18196eb6101611900a4900596b0add5a12c9e32755f6ad8a16434228a]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=(bank0)[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x40c76063894fe69d934ec129faa39651caa53f00a7c535229a894d4026e421ce10e684dc00a7a0000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0x1b64f0a355ef9b6f02edb152d1f4a526a905db004f >>> (15*(i%32))) % 32768
private def key (i:Nat):Nat:=
  let j:=i/32
  (20881319622056067 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (child (root 853) 213 0) 298 1) 305 0
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 853 1024 18 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 11 p 5 0 11
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 853 18 (start i) (anchor i)=true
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
private theorem catalog:CertificateBank.All C 11 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 11 lookup anchor) readAt (PointerBits.gap getWord) selectLow 853 18 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 853 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 11 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN853Differ_First.Propagated853

namespace TargetSums.KardashevN853Differ_First.FixedPalette
open KernelSearch WitnessTree

structure Tracks (n : Nat) (f : Nat → Fin 3) (i j k : Fin 3) (s : Board) : Prop where
  first : Supply n f i s.u s.a
  second : Supply n f j s.u s.b
  third : Supply n f k s.u s.c

def shade (rank i j k : Fin 3) : Fin 3 := if rank=0 then i else if rank=1 then j else k

theorem start (n : Nat) (f : Nat → Fin 3) (i j k : Fin 3) : Tracks n f i j k (root n) :=
  ⟨supply_start n f i _,supply_start n f j _,supply_start n f k _⟩

theorem step {n x : Nat} {s : Board} {f : Nat → Fin 3} {i j k : Fin 3}
    (rank : Fin 3) (old : Tracks n f i j k s) (pos : 0 < x) (bound : x < n)
    (available : s.u.testBit x = true) (painted : f x = shade rank i j k) :
    Tracks n f i j k (child s x rank.val) := by
  have three : ∀ t : Fin 3, t=0 ∨ t=1 ∨ t=2 := by decide
  rcases three rank with rfl | rfl | rfl
  · exact ⟨extend old.first available pos bound painted, shrink old.second available, shrink old.third available⟩
  · exact ⟨shrink old.first available, extend old.second available pos bound painted, shrink old.third available⟩
  · exact ⟨shrink old.first available, shrink old.second available, extend old.third available pos bound painted⟩

theorem pair (i j : Fin 3) (h : i ≠ j) : ∃ k : Fin 3, ∀ z, z=i ∨ z=j ∨ z=k := by
  have all : ∀ i j : Fin 3, i≠j → ∃ k : Fin 3, ∀ z, z=i ∨ z=j ∨ z=k := by decide
  exact all i j h

theorem triple (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∀ z, z=i ∨ z=j ∨ z=k := by
  have all : ∀ i j k : Fin 3, i≠j → k≠i → k≠j → ∀ z, z=i ∨ z=j ∨ z=k := by decide
  exact all i j k hij hki hkj

theorem fits {n : Nat} {f : Nat → Fin 3} {i j k : Fin 3} {s : Board}
    (absent : ¬Represented n f) (cover : ∀ z : Fin 3, z=i ∨ z=j ∨ z=k) (t : Tracks n f i j k s) : Fits n s :=
  ⟨f,absent,i,j,k,cover,t.first,t.second,t.third⟩

end TargetSums.KardashevN853Differ_First.FixedPalette

open TargetSums.KardashevN853Differ_First.FixedPalette in
theorem TargetSums.prime_853_differ_213_298_first_305 : TargetSums.prime_853_differ_213_298_first_305.Statement := by
  intro f different atThird
  apply Classical.byContradiction
  intro absent
  obtain ⟨k,cover⟩ := pair (f 213) (f 298) different
  have s0 := start 853 f (f 213) (f 298) k
  have s1 := step (x:=213) 0 s0 (by decide) (by decide) (by decide +kernel) rfl
  have s2 := step (x:=298) 1 s1 (by decide) (by decide) (by decide +kernel) rfl
  have s3 := step (x:=305) 0 s2 (by decide) (by decide) (by decide +kernel) atThird
  exact TargetSums.KardashevN853Differ_First.Propagated853.excludes (fits absent cover s3)
#print axioms TargetSums.prime_853_differ_213_298_first_305
