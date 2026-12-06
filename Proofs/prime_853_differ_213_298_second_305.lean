import TargetSums.Statements.prime_853_differ_213_298_by_site_305
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN853Differ_Second.KernelSearch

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

end TargetSums.KardashevN853Differ_Second.KernelSearch


namespace TargetSums.KardashevN853Differ_Second.WitnessTree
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

end TargetSums.KardashevN853Differ_Second.WitnessTree

namespace TargetSums.KardashevN853Differ_Second.StreamMasks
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

end TargetSums.KardashevN853Differ_Second.StreamMasks
namespace TargetSums.KardashevN853Differ_Second.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN853Differ_Second.StreamProof

namespace TargetSums.KardashevN853Differ_Second.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN853Differ_Second.StreamBits

namespace TargetSums.KardashevN853Differ_Second.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN853Differ_Second.PointerBits

namespace TargetSums.KardashevN853Differ_Second.PersistentBoard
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

end TargetSums.KardashevN853Differ_Second.PersistentBoard

namespace TargetSums.KardashevN853Differ_Second.FastBoard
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
end TargetSums.KardashevN853Differ_Second.FastBoard

namespace TargetSums.KardashevN853Differ_Second.FastTree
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
end TargetSums.KardashevN853Differ_Second.FastTree

namespace TargetSums.KardashevN853Differ_Second.CertificateBank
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
end TargetSums.KardashevN853Differ_Second.CertificateBank
namespace TargetSums.KardashevN853Differ_Second.Propagated853
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1ad6ba246bf17894cd6c29bc63308995f338346c573a7104c6544cc4dc89d275831233d4e0d41f6c84d5d237a74d4415d6c6a1751441cc8ab3761d8a3474a1ea5857fc4d403417b53ed90da49081bb6cec913a745d5538e201a78fa3559e41a5075d95c6c2f8619051add109c5cce0e2b07f3789687a6e8a73ad20c44a43a7ac8758aae60074c515c5054b344a85f2465424db68930dd5992a8e086916f1156d0b8b2a2f13c249d5225da095525c8e69480ae2a7eb83ec64359bf67da541e619458976118659f6c70000c01b865b76466a51d11b79f210cbb71847cd35083d332b6cd202c037e3e25ef687e329bcbf8a816cef40d24523140c4aaeb0ec6e7b027221ca58e87abddf606781d5abc569957571509255304b34a152a7455f57991ec7544f89382db6e0c253380e2ac568a692d57a3cb608a07a4ab66f65f45b546d50f2e74eb2e3c8c014142e9096859da9748e135dcf682aaa556059750d8eae7a54f480ee5b8d37a8139ae4573f2a2194e935d3b7008e682bb698b14205998b03948fe6285e766a44672565c677ded1c74eb000ca0c4d9071d38693d6e1fe649c29ac84520904491fb7da27ce67112bd2f00971da8122c4cd4b3d44118410a4d0e62b85bb39d020664b04e3383058fc9f26254bdf08881008cde69c18c302428ac6005d2fcf1dbd04a2d2aa614eff3191b0349b4af27bb32b0f1991be577b4690a280225f972efa592d3a22f0ac31f7830b608ed9e5691d8006b223c58cca6b2f578335c90350cdb49b115341e1323634dd5858402aa1cd19e95f93f5ead8921bab227354a003e59d93d940b98fb71c48347e2566dce4c30e486ab47356d4a29e45930925628da41142de2e08d218225ba4ee1adc636f9a49818845df5d541a6da69441f12e846d3d32b32bf8f6f58c4be0573f1440bba86d099c9a19de9ddaaa61704904a853445e2c63dc2c82f37aaca5558b581ab597b5343b4d8ec13ba284a5a123d6a98110cb98f3b91364e056a84e84e88dae8b0163023f45da8f2419ad03a8c9361d24f1fd7048323d1e68666af00869ec32c810424e5169cf98ce2c109e94f073fde562e4117d2e768a1a96fe4689ac9b2a662561a27f7e2f9b4aefc7b0a3b1680022232f2e0c90236b10076357503f86de84fad76e6727fd9c64d8e70c7d9b0c221472526442468c44e2d4825ab806268d877d0199a1f011531afaf42f73e0286c721dd6a56f12743b142bcd8a42d2b4d4b4c04a83846a842cf24d45539c8c2bf0117323b3cc8745fc2091d99407b080f391ce3849dc19e49012d282fd267299567ebe2eec25678872d4070f8d03e79ed69c59b6347c3047190e8b8b25918586061ef4c2f3cf46b7716ed082a28eb3d2e82a9cf11508bc032231dfb47006039cd271e34b2fcca27dbb566cb30e0f6d56687b1c28a961857baf21a96d0a6b2a04f022b217e805731e2bee7c5970db507aa2584bc56cac4efc80047867bc307960d6b3b8039e8785a8021dc0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%859))) % 1024
private def bank0:Array Nat:=#[0x945073300823392ff04b1a4a14c4c6e0ace9cd362fabe0912df97ca4a1dcefe21af1bba824f06b9e919d3b217eceb58140cc90cb32c7064fe8654514865a6ab53b649961117e6738136f4abcf2f9a7e3465a7a9600cc8c9a5f31b1a26438addb20652a621a6c4a1dc01b99eec36d2467d2524928c132d401c491c19a62304068946636c93216c324e06d29ad0350d30ee39d6d3d50063a1f40f015d6d513f30a386536cf9cdda5477352044f60319c6130d193e583286e1da9e8db581da0673b9ebd0ca61b565599a97738ea7a39dc31de3124862f50d00a60b65b49d364fa4cfce85b50a19c2e166d0d121816ebfc6244f21c44b5ea09ea1b08d6947d621056,0x925e8726452c34f269eab8a7d264305a65712924d6c65a8a0ea267aa79901152aea32b460e0ad70cd4a266329746d7b432bf33245e8f6dcef7243d83c96c9492d292638cb7a281dd7764a4972592657a2a019c4332d5940af8716e810aa9e9a0ccb0eab89f4f558d2cf670093514455303b11966215b44fe40ad8b69035960039e92480c57f1555fc56e26921988f2ad615192da490096e8cb4c0c016ab0100411aa408c9802451aad2390211b4f3c24fc88b7eb504d4a534cb4da4615195edb04c83286042b3057b48c810f08063855769990a84dd9abf493c6b007228b4a7818cf64dd2d2c9cf7bf1e26f584c1d0e6d4a48b42ba48e6addb27a929407c3886,0x3975b37a65beae6826f3a85669ad5c695468131aad93492c2a435a51594adb701d9cd0d8a64d80f846d4aad5553757fbfc0cf580a655cdf0b7a42acc14d865d4e48b001c03588026d87fbb244b190833b92d479a3a2dd5958a497b122d632cf1927a0f462803e4f486d4486955d0ca1a0654ec92026a2899149013204900e25944e6a212fc67e78ca0ea48044d8262ab14e6c66f058f1f70e119944864249820a664ee81c9093e09b6bda6c8694da8945226daf303df3a9031328636116e659e9eb26e8d48adcec2a012592a13c1e9a8b2f1633aab989ec45a2d080eb056ea527457b6c632ad6e121d1900a6dd9ea4529251c7ea6e033a2d3630c249a21bbfba,0xc0618e78b55c80c8167b6f938e675a83994a82308444944e6db3b4900799b6e57a35287d8e708018d93601676d8d05faf75768118ad2be22934950d7248e60aa146f0419a3a92078080a83ad019baad334dccb453f2399d5438990d83269d46a3d19849977510c3e8e5fc2d35eaf86e66419320bcaa65a03c55553142ac28671e8385972924ffc0872695fb4077f11d770cb23d77aa92ce9ce87a0664862873a8da7233d358fe64065a5125a82389aaa95e6442f44d4aa28e92cd81c19472f55a8c6a221daf1224d40140b48fb5cae128b9a6d16ccaf40608c745584e928cc49a79d309a84c8697f69f9d5582c9720f8932e25994ce86710d32a75880c2ad9ce,0x5b588f1901a0c239ae00a4c08313cc4ee01847552c5240884faa998315b75ae317767b9250f69d0103218b603ab500921e8198c4d9629243d99234629807491169b3605d937191ce34905c4ed59397ef2144b1559e046be33c649220a2e993248d2662c52b5648a85243b97962f034bf56ba5242c8533a624eb2308c71a30c92c62a9d5d3e606dc82c8547654c8c61bd320289661e733322d3b491cc16c74a68ba8a00b19a48782d0557cbf38d24041aedb19188123315264929e008211863056a51d52548dfa22bc94143266c49214c9321063a2c6ab4b145f17cdf488203aede092022324a324d1b0156f00c2413a23082d0496b44b4928340453b26ed6411,0xcda907b939cc0a66a64cba9d92011b000dcd3c3c459960b5c845a659b720e3505800a6d352474b9b46124cb2cf5024b487445fd34c81a3d1ba190332f4649ecf8cf3d28a06c000d4fad99d24ad29524421108201046303d505b2f1248caf59231c6e51013e2328c7a90c8d3deb81299d04492d017182d8ce27232222811d5810c05251a3f6a207566e02c1592a49c71af6860bf5c491d0dc4901856192c55ae70748619492402f60c092d886490489e0dd0d5ab7af6f50060c09196714902c1e18986ce1c83ef49b879b98481ec155d49988eea3c8930e68496300d8f0204eb7230b85500832090b18cb25926adaa51427a7410c0c58e31928e0ac0d8e2c5240,0x32210796aaae78a90f6300c2181e0649548927a27d0db1ac289cc31ec3a242e11e80a160642c0f0c6bd288284e170cb400c67a832ac86643a2ab580f870659ab84927d8920900b5106598133504ad117d720a04b6c1249123a1a8ac1059ad468124d466038425b2c40a58ca4a89a8657d7434f45ae7d8fbb07d0150c5b4dea756400917e8c8c71888c24510182506e86925822cc590c65011328a994cca0a8806a292465e76e68b57d11f7529723728c935619d12a48587444066de633873c64bd1378c85c4611d3d625b4965da8d52f0928364afb97050921a16d369826e88305b123909932c5608490c1a162b857ebd1e5a87f8bd5899b1f2d422edefa7d37,0x92493d009c2d3cdc500c8c014314910c9930b2727ee8ab5bf4c09418187c0ca6c804901b922b8b91c03ab4a09bb679b646871464a6d48647492bdc6d925802430883914c1577b334860302b860467501b661a480526d8ec2376ca58888263e664c3331081b3b498ef61a6d9526df2c2b2fcb8f11ed254b729c8061e80ae8491005c2e2fe19c0866e4d7b610963955e6ab52368c9331a1ecc094402320322920b04c65987a8929d820727ad7da22a19b59c7db826e23882f124d1664449c5b009008c9ecbbb621969a6102402689ec46482b5a6922e6b35a53383dcf1248c320f4023d032d7a10359d08a482048d68cea01a18e240b320f889078c144c18c98f9,0x422249bb4d9ac8a48466b4e6b5917a74e029928098534321455e8cb0d82c02ceda6b0e6480601b20568d525a80a690da8ff3c2213a3ab570e00b292aa1251f14917a00aa644e522352e4e5d4343e265276a249a24900487862bd5a99b9db275b1249952382c9655f292550c919812648070a9212bd2d08d944b42f9943416c6e2889c6432da91c7790c52538cb4809a4b990f9d4f41b1a4d41b1a5b414920400b6c2aad8aa03a4bac8ae73151d73bf6f282829dbba1cc5d69ef5b8a143167b25bd06555260096156a416d3652d33ec61922ee8b538d4716000a482239e9f32033319a246fd16926aa32046526c2f4916171a8a4d8a447dc998f592b1265a8021,0x2fdd6925f42aa62d8f89259a246f150a69156a2d22018107f58a49a6e0f187eb9cb4c586296a1772326920b43b490ed220924d29617d095bd36cd04082b8af645840ceaa8968d7e563b027204a55af10eb94dd65673b2f8295b0dd241f2272066590f510d4690a5392193974c1ea2239f65e02d301c099234e8029496c6c2495c8d8e2c9823369236d1292690389940e49054bf50a255abe74224a5b75260d24492dc04e8138fd7c815049b38e324a28388e67000a4927394f7e72da37947766d3013330a2d242526c544c004c74d8aab49949161264cd4cb56c2b452cce19a0aea051a90c6b452455080400305f9c12860bb7408a1b5d2a4500c1ac5f7dd152,0x126891d656a485254dd4b4b22701b502d034c03469e2a49fc1e2e282b93e3c00d1419a0617a4ab26a3f963409200b3d05adad86d0182d3d1906474c5358192d0581419120089b5b43208420d441d5646a6e18054713cbd0425892041331864410a7808ead60dc9b5986e8a392951bc5461bc52a39afa033530996106886f321999b2f1c0104a191e3d366427b5da84cee3156f02f1603a7c9b00a35040123b3c568bd2488148d8791e808a01e56c024c02205ad5d248cb022801b51639ca9244aa09f5082ab64ea2efcb2df087c74540c970b99b7353db6ca88b864181e4bd20232764c93b964bacce9c580b0f2558d6172e5a6569b4cfcc43ad2542a807e85,0xe6726cd4a91be72b6581020223f1c0844594433081593026d4a2a21941da6de0dd32be216220ba928ca4a6c1fc621ab6a48851f0903a7d862b6434c8c2c497a01788ac5169c3e3b3b2e6dcb64ed70925492d8b3f5b0b63cac93ba044ab2493fdb65d249892e1a0a4d57a83912c986cb4607ccbc439ed431bfe249b2fa33198a218f071808032ab539b7843621a42e148a34db76ae3e736896da94843a32a34a9dcc9cbea3f3855328789ba1d2401012aea156a41ef3ab0e1f0d26e1e811d2e2b5ccb322522aa7afdc65924d330a8d11501b21bae866576321193e015b49a9878d974925606b6a7122e9bf3b26a0c8a2fdd25029ad5c2801946dd526089246de6,0x8758109961ab124cd009244b825541da5deb492450aa0f01cb414a640d216d3c1828008a67fa4b31aad8c0abe2d28548d232258a91ca094802004f67d248f0bed8f4eb62daef20fa354aa4652014ea590c06a3f0c8042f730025138cb876b81ae56b952456e8690aea7a33c70ccde0ea4ea076644da8491571936810dccfcab576524da6691b92449316362208b4e4741d24026a6fce15b183777f0c768c6a2f6a3106e2cb0d36592b86e7e7a93e7c49736194f849082ac48a169f76876c8e6da1011c8e58043e11010529200b321a0d9b9bf15626970280c9b0363dad0d248026a30938bb11d24c0eacdcb698e45861341615280757140211e0929a5a692393,0xa8bbda1449485d10c9592ca44ab828a8ad023a2b04cc65248aad44a9f8ad16fee4250d2e49f01583e9f22311374f88c50d06a4a4af93a625002a9582957363df8bfda772e90e009269b759d2aa492510d2054af56d414b0249042224c9d1a46e6d05125a71882f718459950f4902c04ccaada86c3025132fd7402d9611c243526b492469a490cba666fccbb6105289e93bab019a1085480e4d1292a49a64a3e509aa45125a86840e035f82b8636fd7f0051916f75a4b2ae98893b4c855086428140cd000d44d33d2338614d49206fc4920556fa0a6d403e46a057d7c52553fd120465c40a089231e35075b1251d874d2085b41c8c8ccd09924eaba1d321443,0xa65a9908896a652b5821c62a749260bc4c1a50921056ce9212ea659abda4890c2f1902bf36d3bfa21d347a238ca143ef9e305169b24ea206d165070cc1457f3230a4e66051350cb492158a0b206d57642de107a80a95ab9626354983048d9a9d6cbf41962a6cc666d4420b6294cc48caa390d8c991117ea4b4323465c124c9280acebd0a70afd5688077be09995011d834a171366597d2e96b1d246645a388e576fd604930a8946068ab5e99b2386bf6164dc0df622a661e245c6ced822e90c0a6c2c70c4c2e5633bf0618aac1f70b162fd8292c81b35a01c51c7dbdd24496289234408cc06de58c3ba69fcc14bdb01949964d5b065e8959fd55d88624a3476e,0xc25a903cb16154365ed3cfb3149148b9c31555a9911d9a85975fc914c818145655b394902579ad2e775b1a5d7557a832706923626ccb1c2b92e4d91d1d0c8463bb69996121fa1a4e4921a4c8c4b95ac9077327b360cc9b1b1ed23851b167046e5cbf23a44324ee9efb1fd794e95f4c71631ec5a7d58922059c4e69059aad7464b28bccc6a6e6304d59b4d86eb93aa2920303396173752d31126ac71b1b310cc04462330bf990dd1b823c24aaa08986900b260c851249e810d859cad3a0c4795c427118aeb4d244702190da5641600ccbcee6442d5e085c2a8ae4d9b2e44f5171232bb10b66abf2e5c2b40c92d9332af51e0234c2613a484c7cd45bcb254b8fc5]
private def bank1:Array Nat:=#[0xd2462ae530113b4a56829240d858340b0ab0599931b4e39c728e72c4998916b365baa68cb478d8248f1ca30fbab54292197435a6944dc89b19c2d12142a4248b8697cda914a81db51333a00d33425f296a35a19b1f5366d609a740a120e348cb4dc1b1e099256cf185e3479b26ea8a6a707ce5a574936b084907d00891c0def7a390d1744914047be28bf0ea168951b0119669936208f8e9d8e8921da4b739ca235a3ba292520180950d59a8904a20091292454be1150e3959b6392f55a0349033011b06c93c7252ab40692195501c0ce55864ca06ee73cd1d28e8a279c6655ef4ae32502cb60426d15538785400a480ad1249bc0a9279b509250336e3271de2,0xa31e240049b38a250c122da800a4bae495634322481ca147ca88326586704958715f288ea73d499395f92a5435030dd444fa8e5f97c1d69824837b448b6180f19048db0a42fb912e57b1411101622052221b4d7613ab40692885f35195408f499c30953710c845899688490129b9e88a1918d69617008b2fb2cd253fc65786d0]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x1259992cc2cf59e97cf4bc59eab18b98c5ab3d401f51c378e1ba70dc0b0d109e884f02296114a0586407d00000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0xf8dfd49b2cb5b0a9d7309a591ca94d477a6d187de0053 >>> (15*(i%32))) % 32768
private def key (i:Nat):Nat:=
  let j:=i/32
  (742584260461074595 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (child (root 853) 213 0) 298 1) 305 1
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 853 1024 17 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 12 p 5 0 12
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 853 17 (start i) (anchor i)=true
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
private theorem catalog:CertificateBank.All C 12 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 12 lookup anchor) readAt (PointerBits.gap getWord) selectLow 853 17 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 853 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 12 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN853Differ_Second.Propagated853

namespace TargetSums.KardashevN853Differ_Second.FixedPalette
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

end TargetSums.KardashevN853Differ_Second.FixedPalette

open TargetSums.KardashevN853Differ_Second.FixedPalette in
theorem TargetSums.prime_853_differ_213_298_second_305 : TargetSums.prime_853_differ_213_298_second_305.Statement := by
  intro f different atThird
  apply Classical.byContradiction
  intro absent
  obtain ⟨k,cover⟩ := pair (f 213) (f 298) different
  have s0 := start 853 f (f 213) (f 298) k
  have s1 := step (x:=213) 0 s0 (by decide) (by decide) (by decide +kernel) rfl
  have s2 := step (x:=298) 1 s1 (by decide) (by decide) (by decide +kernel) rfl
  have s3 := step (x:=305) 1 s2 (by decide) (by decide) (by decide +kernel) atThird
  exact TargetSums.KardashevN853Differ_Second.Propagated853.excludes (fits absent cover s3)
#print axioms TargetSums.prime_853_differ_213_298_second_305
