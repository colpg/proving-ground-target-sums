import TargetSums.Statements.prime_853_differ_213_298_by_site_305
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN853Differ_Third.KernelSearch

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

end TargetSums.KardashevN853Differ_Third.KernelSearch


namespace TargetSums.KardashevN853Differ_Third.WitnessTree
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

end TargetSums.KardashevN853Differ_Third.WitnessTree

namespace TargetSums.KardashevN853Differ_Third.StreamMasks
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

end TargetSums.KardashevN853Differ_Third.StreamMasks
namespace TargetSums.KardashevN853Differ_Third.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN853Differ_Third.StreamProof

namespace TargetSums.KardashevN853Differ_Third.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN853Differ_Third.StreamBits

namespace TargetSums.KardashevN853Differ_Third.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN853Differ_Third.PointerBits

namespace TargetSums.KardashevN853Differ_Third.PersistentBoard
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

end TargetSums.KardashevN853Differ_Third.PersistentBoard

namespace TargetSums.KardashevN853Differ_Third.FastBoard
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
end TargetSums.KardashevN853Differ_Third.FastBoard

namespace TargetSums.KardashevN853Differ_Third.FastTree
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
end TargetSums.KardashevN853Differ_Third.FastTree

namespace TargetSums.KardashevN853Differ_Third.CertificateBank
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
end TargetSums.KardashevN853Differ_Third.CertificateBank
namespace TargetSums.KardashevN853Differ_Third.Propagated853
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1ad6ba246bf17894cd6c29bc63308995f338346c573a7104c6544cc4dc89d275831233d4e0d41f6c84d5d237a74d4415d6c6a1751441cc8ab3761d8a3474a1ea5857fc4d403417b53ed90da49081bb6cec913a745d5538e201a78fa3559e41a5075d95c6c2f8619051add109c5cce0e2b07f3789687a6e8a73ad20c44a43a7ac8758aae60074c515c5054b344a85f2465424db68930dd5992a8e086916f1156d0b8b2a2f13c249d5225da095525c8e69480ae2a7eb83ec64359bf67da541e619458976118659f6c70000c01b865b76466a51d11b79f210cbb71847cd35083d332b6cd202c037e3e25ef687e329bcbf8a816cef40d24523140c4aaeb0ec6e7b027221ca58e87abddf606781d5abc569957571509255304b34a152a7455f57991ec7544f89382db6e0c253380e2ac568a692d57a3cb608a07a4ab66f65f45b546d50f2e74eb2e3c8c014142e9096859da9748e135dcf682aaa556059750d8eae7a54f480ee5b8d37a8139ae4573f2a2194e935d3b7008e682bb698b14205998b03948fe6285e766a44672565c677ded1c74eb000ca0c4d9071d38693d6e1fe649c29ac84520904491fb7da27ce67112bd2f00971da8122c4cd4b3d44118410a4d0e62b85bb39d020664b04e3383058fc9f26254bdf08881008cde69c18c302428ac6005d2fcf1dbd04a2d2aa614eff3191b0349b4af27bb32b0f1991be577b4690a280225f972efa592d3a22f0ac31f7830b608ed9e5691d8006b223c58cca6b2f578335c90350cdb49b115341e1323634dd5858402aa1cd19e95f93f5ead8921bab227354a003e59d93d940b98fb71c48347e2566dce4c30e486ab47356d4a29e45930925628da41142de2e08d218225ba4ee1adc636f9a49818845df5d541a6da69441f12e846d3d32b32bf8f6f58c4be0573f1440bba86d099c9a19de9ddaaa61704904a853445e2c63dc2c82f37aaca5558b581ab597b5343b4d8ec13ba284a5a123d6a98110cb98f3b91364e056a84e84e88dae8b0163023f45da8f2419ad03a8c9361d24f1fd7048323d1e68666af00869ec32c810424e5169cf98ce2c109e94f073fde562e4117d2e768a1a96fe4689ac9b2a662561a27f7e2f9b4aefc7b0a3b1680022232f2e0c90236b10076357503f86de84fad76e6727fd9c64d8e70c7d9b0c221472526442468c44e2d4825ab806268d877d0199a1f011531afaf42f73e0286c721dd6a56f12743b142bcd8a42d2b4d4b4c04a83846a842cf24d45539c8c2bf0117323b3cc8745fc2091d99407b080f391ce3849dc19e49012d282fd267299567ebe2eec25678872d4070f8d03e79ed69c59b6347c3047190e8b8b25918586061ef4c2f3cf46b7716ed082a28eb3d2e82a9cf11508bc032231dfb47006039cd271e34b2fcca27dbb566cb30e0f6d56687b1c28a961857baf21a96d0a6b2a04f022b217e805731e2bee7c5970db507aa2584bc56cac4efc80047867bc307960d6b3b8039e8785a8021dc0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%859))) % 1024
private def bank0:Array Nat:=#[0xf18ead843f44cb50920cb16a4281443c3bc99fc690e087539f8100b44a2e7482c44bf3ba38bce0e13052487d80322d3573232144385ec22ab17124ca226b4435a78a142e78ab060c963d38271b97e2048b0ce9bfe2eaf0654e8dd9f6d030655240e9b32c793b2cdd6308efaca524d2c606099cb201e087b26a90311fa2b53489594553835e5a09c6c11d367e06ae047a6524a1026b4655b2e00edcac1971e87644bab35bc52cd12b658a8ce9f1946603afd9c9b5c5637c681b01d66366a732868d414aad8d02465a185292d21e24ab4d9b492594a6e80b266411a54834cd6c0874ea75db54e2daca693719177521caeaf9da71849b1c758e1e88522c9c614cb6,0xc32611440c9db4e480d75136d1969b4b065a8c6db68cb4dec6dece5c3c0e8e65b33936593f7a8dc6501b45a368b4d24ad4fd24d0d33283901cfb4c2e968da3280a036a42cf98d836c102b0ac613995304930402cfc64ce88eaf2cd33e7ef8cb332a03c50052092853114e255445f32472e1a3592919e1c600549b670335552467051448226c5432bdae36ad848b115b69993ae495e71aa2249a5866201aad0a0494d00d500dc9504a2699965e8c900509a51a3e52e9269153514f2b8c03bd6528a88b9152627b99e9bc9a60018c03d3d3fa4a6022d22f8ab4c44e4996371904b0700da9bc4e8209a8ee3e19a22490a512490fc1133882feccb50af5dcab6601,0xd668069e584e1aa40921395d63ad2fc6d516d5d3eba0cd8d4ad664721e6b653134925a9b35a4bab6397340559e01989628ad60a4a9203e004ab8db331866064eb48f3a29866537fc1968089a4428a2028840169b51010cdf28e69e14620607773292bc9592d972b689c48ba4c136745a05ec15b32e2b4cb5451733a78a53a841928507a15452fc200fe0b53a0ad8d092a6383efd446c64d225319b71d8d5836a6043c7ec57cba4a4b3a9b9b95e039deaa34d259f9a72b9962884a64265a4289d800b2c0642ab93649a48ead4e3926ad6e273157c2bb4d24645d8f8b624760866032273604905efe4967c025711f0ccc44ed0d3654dc9b6d34fa8bcd41917e21d,0x8626f98c24925b7674a934c997a350c4d2b6d692db0dc281b5361a5d744a25fae817b15d24133a421fcf5a7d14510cb548692434b25a4c5748484058e76b6572dab28ad84a132c85f381af94a4dbea42c29156d01a8cb57d554946ad749194ceccce8dc0bc5733b4aa4471383dc6d84c02b40d8f26a0ef47a2cf0d45d468b50c1a31812410d0a01b9446a2485105a49a8d0649ab8669491903fa9d466e2f26d0712e3690b32336d8785ed25cd5a2a494fe427888b104c82134d84194e6720236e16804cac4665af81b6834aa0c44c5a96d3662344326834110264cc3aa1e8c9a31dd39a50232030240026596832d4179044645cc0808d4d1b05a0bb62251348c,0xa55321eb924dcec021e2b4f01a31332d049b66b540edaec10fc0c48c0e34090db12be26f24803c94b5f8ed2579340fe4fb407692c91a5a533b51090c7203469e4348aaa72e198926c8320a69a0e66534cb892380da15d8d700404e68d1964549852d401996adc1a4e9068d44afc58634389034aba0d369ad5c8a03772ca0b8c84900c204ca91a6242b85133cf764906c7a2a20b531b2be9efd3814c89e9a9252bc65f5a773f5a4e9368cb4dacc9d19106cb449a69561c329f055a7ba8dbd81dc25cac8fa0b8d580978413721a65491e1070ca74265643a68191aac58d1019fb8ed9230c1363449b05b24525ae80cc18c97cbc1f202020bcc18cc974268c79510,0x9a4a29a92e812ed1328e4b1192315124494d4a38034d9e58c0b331962e4ddec2b6ca5d4178e15109405deff21f328976e4907edc591e148cb405243069c867153032c367c46138bccc84ea31b10855b423740a5654e52297a64d32a26f6b4af902054b931d44493202ba1b500d2a5a016ba87190060110d5640405325792ec02a4c59abad807b2e19a44864e19a49267a91e8bed2b65247aad125141452b299be5a014ca6113265865f124e6a9924989730119c25d11e4b32177c6caa9b95213c6d6e8a71cf3b5a497c3200e1acc899c57a019132f8a068994994928311cc97d189cc8032d24541fa02c1a44d948b40444d6c2d4b4c5b5e30b9e99a7fb0d4092,0xcf6967c9e792f49f4ae8bd83233126b204a7ccc67b9d24c83f8e10da95125f04678bd2895c352797ecc24a4807495e890779415ac102dd74dad2022825d7ed94e0e2711a92e9b9f94241a40018a8dfde5a02d52e224d240b9441782aa24b9926484d1a78aa74a4b21744912474255b522010fd7f70ab40290ab21b6309023813b4da6dd6b1b9d7e0e8896d0d67a963b8986804b83494994048bea32723339009a3111445a41b6131e880404115a104932e409d24492ac5049922ada104c746e3324f6fb6a26956030b4882801450e8493323d030a30f9440971c815593e01df9e0551f86a4c174d048390b9566aad0b2d8692ed466454e45d033289a962b217a,0xec445329a14f19a664561296c7e559bdc301c0409651622880834bfabe3373039308a0c80130b2110cbb4da469dbd653aa322613610aada40b88b63ea1944d942662575116482891d10865949249354a5b359e1044901011425b269277a9e6b49722720725a0420252403403244e1791b63ac9091dfc5ca54766349042d1ad86e2157050c56124b49b347590948659064b5839a83a65c31b6264190511be646d76da870d14694481b87a90a5be361e078c86331593c0b8a66da80129c0c0226202d36600c9d10a64cd5a20445e301db9335f3ba853908c3891925566a47e9356913a53f2912e3524aec4913cbdbf01d5c28663a39ea449204c2490c5e2d5356b,0x8433f8c4fc1ea61f27168a4a868d5243ab1c190383b8a6004ee5d323a6cb89e6cd7d04ad534901c1101a996cdc20632e7b19c3807621c8ab37f32052c1492ec0563a8d984726ccb26e8030bf750444db1e79bd26a7432fe01b492c8328dc40251b2b4489ec6a1499c487a9b61da7a80cf33aa8d5c886746abe4f0ebde914de840440a6574905a4045692d2444a06b4999905c4c048040f176b045c62a2a2ccae4b17831a8d6cd00a080b1e24a92758582b2aa1c3641a48ee32df914b60f2c96d8a4901a55699716c6e26c2e317503b7e048bb2fb4ca6d3f4c85c887ac5455d1c191edd59669faaa060b288c6c6c657cc33128c81e91544af4e6e2985b0b0218d,0x2b2218105563a32924cdb54ccb90c8ba49513f8a3354981218ba148490125234ccd6cf7c650052cbe0c9264953e9266247195e2d4d3d42a32b938058154406327ed335ed3d639c001e340f81e36fe49c0e1049008024940c191947406030040693737026f9075f83004551fe031c990920b8405988ad8320085db88c82004042fc0e92028636c8dcc81830d0c590082b174900c39a443d5c7461c3cbe565058d90d325437b40d0750c168cf9bd3684109a1545fb30993433f32646a922a1f99994a4665a61244527d7e544d94b95caa386332ce3804caba40e33a7d07318f945bd5f5248a44d1912e43d248391f63d325a2154ce51034cbb51157aa281e2285,0x5f828df0d0b9487a0ddf85dacb1a9204f662cd4a24b4ce312732221750b930fa17841481bc6c041481d36fe81591995cbccc3b4fb332914cafa0545969437b95238645e31940b14951390835cc23b4e3262b4d860bad84e9fe650aa571a5581e0a22939a7b3116bfad4694811e88284193db5352162d233a24d119322016bb4d2af01a73fbeb73690880436cb5882492005640b5ce271a606900756c901292022c7a341421d1d952bc17e66d226cf64f445cb4858509ac9601048e0ceafe6692f74436cb08f7f7ab249c69b7409d3139bdb1d0525d0399142f47eca6cca60313b40c9200659307c20f8225c6dcda5d325c50e0b426c7284952ea7320492974ca,0xa90066930ead04a4c0dad0f09370d5fae0ae16f529208e41d803a32ad3601d12cc8f332bb6cd526d35041f3122d992946ed186aad1961b29d289c09a3ab0954d8d5194dca4c87ea411e93a4992d4c7a40338106491a90726bda1ab6c58b146491169449d1fa2e65b40e292281608b8b4586f3529ade4d8f019af44af49231958355adccc490bb3c6a35718e5076e4847107c4d480787c6ef4008e4a44c132326030c83b44c2a6451b21993ec02e7132a8060407124034923656c9925ef286b542a2f4e564086c384394a0da6d83dfa929aebe9227c391935f39ad14f4900e2eacb916c7947a5118c078896850762b69e0243173aa4567110ec490d43a5fce404,0x3097038d4a48b834664664a6925805002b6d18bc45c5a0e41fb2426232a5e936b45bca54617252ecd252116c90e2a48d811148be52923fb46564f01351bad5938c92094b22a4ca1830a169e53395663314a808d59320446e6831544cdb51ba4eafeda07491aba96330a05d1365002c463c6a92630d492c60b9a2bedb4643e4b8d271a89364ce91a8cf36455824b34cd1cb16fd1b0d45a3383eeb7d6db729e8c86e87edaa0b256c01adb549206690726215ba888a4903c5a06b1d5ab6390e8d5e68805a10a64924d4005a82d7fd02fb04c0ea4ab4222931af45a493102142cb99ada86728aeb4f01a11981b90162d5717492a01e0463aa89f23d36c41503ec75b,0x84db4ca8ac8c6b039e2a8c4748899a4d5549214d55232765195c52d41dbc1c217c30a0c92126da5a8141a0342643447258142adbb63c47eb92b002b08670ce848215304a82c249df4dbd8859e046c65f11ccba9c3d25263b024435b25a618c9272e7180495698b9ac1ddfd2404a952454b6869a72d912920fc335107b23049bbd15442ca2491f8dc1836c44bb045244f98d21835cdb68a0bd241090bb44556e0a17005c6a3f888f08c949378d26c3026888031747551134c3931e00c440643210e92041bb61bcab685938787114f93bd2113186481448932ec0d0c358fa2aca64631a108285fdb122700803e4e251a49f0a2a6996ef872cc991b064b625cab69,0x76456eafa881d3e3238830487f012363fa854818446d95051010ca2401064e49001f22ad5a1598ca92251f736bad21062f459ad9f6745dd100f9ba4235208412cad03e6446720358921fb3c5b1db714a7ea92d940c024838aab0f9909ecc89cd91349daf33248d8f688d031deb43d991d93cdce4626f8245c13c9c65b79378d365433b2c21d548a43cd3e02922a270314165a49915a6c732548c79a21b8e3fabb34515490ed735b4423b494b44fb58ce4456c052cf6d455e587663165a88086466658cb2338b91c7594404326e21f5ed8e19e375dff4e927d9a3100c68bd892a4765c1a0b685bc52f5440e328f809c73ea5724245aacc9c0119a0605e4cf9968,0x7ab7304a246471296fe0cca4032a4bd31b9841242028aa4a1f7bb51f54da5df24cba00a92426078095da33dd94141d0653845492f8d3d34620808b4534c866404142924f8959000b8ead6824a92698a561f8db04619ddeaf937806d3805c2104010080ccd73a49d05ed8658a0f41d2ca365b289df02011365d249409cad992cfaba5101099be4b17d4bb9f0caa7612880a0d3163c113fabf501e892b4824dabd713542041840e80e8cc49367f90b32a821abe8963c011942600a480d55766e34405684870e56b712898d46ec78088b896ad3cdb48b8b59a0649016314cc5500006ab07010986adce06325001640879444d758d349995d030ad5a67e6369ea14d]
private def bank1:Array Nat:=#[0xa1da2504241367b39d25b9a48bd888203ad3963f548f96f56099643e6068d8a2c615492b2732e1b0773a64609379d4805ad46797c1c492408ddcccd699a725b33226132418d68cc6d4c0b50ed262480ecc87004a5f8b5ecc4b10337413b2a91589a064fa6f38571a874c71035125140ee60998a01da6548cc9b81c924e9a7b04499e2b07b48ad672860b00b4ead66249e30cd21080ba6020989b3736230b8d21ba32b586b1843d528ce88bc9320f0d194149c9368ab219905666de01978ae23a7e7e61a4e389ab05993725d6bce66f34a4809399a274b6039ce0371332e46f242812773a83948e3010fccdc25be093201a0b490059980090e9d52b90d9f89212,0x49a06134481336ba022d490893349960aa09e6d46cc909129245817664cda33435f1939be0e589fd418c55cda20c49f42b9b0d374900a79a1066602a57587e1685a324a7c02037933e996869403a8c91a7d320edd1c1a117532af08a490d9a20ed3e00c899683a2e65e7a27c27ca8c3c442498e3368908abac03225bf1c2879737e11eeb0b46321c5788f52e0a1e07266523241800824514ce67089b9937b24149ae6f6b9a11c4ca636a45a4854dfa72b41c92d34aa0530a32ce5f4eca6144d43181f663156cbe49f9931cb95a92a14d69325434626fe3312857491a4c04904a6588d26d17b68620895653625e1a090b72832d286d659a954491d1d4d38ed5b0,0xc00000004f9964e92846130051682b59c842830b6b99d0047e04b8a24a0321a2e35e9414a8ce3d74a26383318cad4934b19900361902004cd23296137a8a06a8d362fb33cf16c3d35a14d4dc64d46095ab2492f885ad26d5c28a36c1852b4919c9b9700c114cd8ca5572f1d051194da3de2536a3cab51194814cd18a2473df8e1d8dfa7c]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x513fa89f903b18b2945946076004e261f930fc587e083ce4b1b258d5079804e129b894dc02a44238e11c60548409c00000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0x87547b646f6e6709576e4ae43fad37ca29f91eb412cf0cda0063 >>> (16*(i%32))) % 65536
private def key (i:Nat):Nat:=
  let j:=i/32
  (0x16ace4f7356a39883 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (child (root 853) 213 0) 298 1) 305 2
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 853 1024 17 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 13 p 5 0 13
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
theorem c12:C 12:=by decide +kernel
private theorem catalog:CertificateBank.All C 13 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 13 lookup anchor) readAt (PointerBits.gap getWord) selectLow 853 17 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 853 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 13 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN853Differ_Third.Propagated853

namespace TargetSums.KardashevN853Differ_Third.FixedPalette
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

end TargetSums.KardashevN853Differ_Third.FixedPalette

open TargetSums.KardashevN853Differ_Third.FixedPalette in
theorem TargetSums.prime_853_differ_213_298_third_305 : TargetSums.prime_853_differ_213_298_third_305.Statement := by
  intro f different outsideFirst outsideSecond
  apply Classical.byContradiction
  intro absent
  let k := f 305
  have cover := triple (f 213) (f 298) k different outsideFirst outsideSecond
  have s0 := start 853 f (f 213) (f 298) k
  have s1 := step (x:=213) 0 s0 (by decide) (by decide) (by decide +kernel) rfl
  have s2 := step (x:=298) 1 s1 (by decide) (by decide) (by decide +kernel) rfl
  have s3 := step (x:=305) 2 s2 (by decide) (by decide) (by decide +kernel) rfl
  exact TargetSums.KardashevN853Differ_Third.Propagated853.excludes (fits absent cover s3)
#print axioms TargetSums.prime_853_differ_213_298_third_305
