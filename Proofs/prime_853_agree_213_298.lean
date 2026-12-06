import TargetSums.Statements.prime_cases_853_857_by_two_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN853Agree.KernelSearch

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

end TargetSums.KardashevN853Agree.KernelSearch


namespace TargetSums.KardashevN853Agree.WitnessTree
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

end TargetSums.KardashevN853Agree.WitnessTree

namespace TargetSums.KardashevN853Agree.StreamMasks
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

end TargetSums.KardashevN853Agree.StreamMasks
namespace TargetSums.KardashevN853Agree.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN853Agree.StreamProof

namespace TargetSums.KardashevN853Agree.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN853Agree.StreamBits

namespace TargetSums.KardashevN853Agree.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN853Agree.PointerBits

namespace TargetSums.KardashevN853Agree.PersistentBoard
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

end TargetSums.KardashevN853Agree.PersistentBoard

namespace TargetSums.KardashevN853Agree.FastBoard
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
end TargetSums.KardashevN853Agree.FastBoard

namespace TargetSums.KardashevN853Agree.FastTree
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
end TargetSums.KardashevN853Agree.FastTree

namespace TargetSums.KardashevN853Agree.CertificateBank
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
end TargetSums.KardashevN853Agree.CertificateBank
namespace TargetSums.KardashevN853Agree.Propagated853
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1ad6ba246bf17894cd6c29bc63308995f338346c573a7104c6544cc4dc89d275831233d4e0d41f6c84d5d237a74d4415d6c6a1751441cc8ab3761d8a3474a1ea5857fc4d403417b53ed90da49081bb6cec913a745d5538e201a78fa3559e41a5075d95c6c2f8619051add109c5cce0e2b07f3789687a6e8a73ad20c44a43a7ac8758aae60074c515c5054b344a85f2465424db68930dd5992a8e086916f1156d0b8b2a2f13c249d5225da095525c8e69480ae2a7eb83ec64359bf67da541e619458976118659f6c70000c01b865b76466a51d11b79f210cbb71847cd35083d332b6cd202c037e3e25ef687e329bcbf8a816cef40d24523140c4aaeb0ec6e7b027221ca58e87abddf606781d5abc569957571509255304b34a152a7455f57991ec7544f89382db6e0c253380e2ac568a692d57a3cb608a07a4ab66f65f45b546d50f2e74eb2e3c8c014142e9096859da9748e135dcf682aaa556059750d8eae7a54f480ee5b8d37a8139ae4573f2a2194e935d3b7008e682bb698b14205998b03948fe6285e766a44672565c677ded1c74eb000ca0c4d9071d38693d6e1fe649c29ac84520904491fb7da27ce67112bd2f00971da8122c4cd4b3d44118410a4d0e62b85bb39d020664b04e3383058fc9f26254bdf08881008cde69c18c302428ac6005d2fcf1dbd04a2d2aa614eff3191b0349b4af27bb32b0f1991be577b4690a280225f972efa592d3a22f0ac31f7830b608ed9e5691d8006b223c58cca6b2f578335c90350cdb49b115341e1323634dd5858402aa1cd19e95f93f5ead8921bab227354a003e59d93d940b98fb71c48347e2566dce4c30e486ab47356d4a29e45930925628da41142de2e08d218225ba4ee1adc636f9a49818845df5d541a6da69441f12e846d3d32b32bf8f6f58c4be0573f1440bba86d099c9a19de9ddaaa61704904a853445e2c63dc2c82f37aaca5558b581ab597b5343b4d8ec13ba284a5a123d6a98110cb98f3b91364e056a84e84e88dae8b0163023f45da8f2419ad03a8c9361d24f1fd7048323d1e68666af00869ec32c810424e5169cf98ce2c109e94f073fde562e4117d2e768a1a96fe4689ac9b2a662561a27f7e2f9b4aefc7b0a3b1680022232f2e0c90236b10076357503f86de84fad76e6727fd9c64d8e70c7d9b0c221472526442468c44e2d4825ab806268d877d0199a1f011531afaf42f73e0286c721dd6a56f12743b142bcd8a42d2b4d4b4c04a83846a842cf24d45539c8c2bf0117323b3cc8745fc2091d99407b080f391ce3849dc19e49012d282fd267299567ebe2eec25678872d4070f8d03e79ed69c59b6347c3047190e8b8b25918586061ef4c2f3cf46b7716ed082a28eb3d2e82a9cf11508bc032231dfb47006039cd271e34b2fcca27dbb566cb30e0f6d56687b1c28a961857baf21a96d0a6b2a04f022b217e805731e2bee7c5970db507aa2584bc56cac4efc80047867bc307960d6b3b8039e8785a8021dc0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%859))) % 1024
private def bank0:Array Nat:=#[0x5c6cb6bc4da3ddae44b332d336e010309b1e44c157ad2028582ac0d9d99bacd6f56c324dedd21b72ff5c2130b48c32906460854c0e35ec322558aa5411966aed909f35808515a43b4953b8161904204e95328102a4099688420ab05a806490096e01502649fd72f5019403345f3c5a02f40ad5013c4d82158404668184fc50edd69f45362900117174ed275dca946c6587936c941b3320191495a86c065b008cb26536c36071c1e5d8e57005523644468c6680974c19a01a19a01e52a57b46afa32172f422bd493e5029d5a0fd4692b100cafae2a8ad49568125fad61aac5394452008207ab37320e9075822806263d6eb04fd4217bb8b7aab1135e9ab4e30bb,0x16ac261748b34429f09912072fd4ea4a083216a0296af6f8f52a3a6686c27400ab1e098c4ba02d226babd363906ae81b57942cf4683c0201a321cba0a333d4415d9b1b5dd02245c0c6c6406232d29ebc60195669002334ca4aa61badc03079251c26c094399a735acf3115c3298a8481446ebb66e760f124673b206b088932bfb618d2d3b95ea779604195fd0f2457a1cd25d100a7e04124a880264f1c571d3a6d46e4d83a462f2443f3353553c53ae4f3c24b0fc3834f6b32083419b611e689c65c50d7115a9c79d4b35a46735c09699ba286ead5d610f66d40332c64a3805d742999442026a59aa4c6310070c9ea62588c165b69310d864dfcd292249a4513,0xa04a16467194301517222ab70a2a4a68948315a0e8bf68248921a6a26878e4308ef7960b3e4111122f856daa0895336a5dc92433a08b6820c9b431a125f8d21d3c92a22e10b924ecbb8d057d6d1a33bc6f34868279bd814de661ac1a86558b596ead268d8f22365a69d1a9229d286c32664d4c67fb17335fd569ad24a7af99cd401de892a7d2463526d96e56939c31f1f066d3a82d13da881ed85a23110aeb49743298c852299d685846b0886d254518961431369e9a19a8dd6cd0863f17f0c4832bb9b64d6343264cd78e664f0b39a40894d93599a6aadab3fc4239a8ad9a493ad88b63479115b32ef8d4782c92e9e79133479a29cd2426e644a6b1020cdb97,0x547d5e641297a9261bae1daca265e69e00b32af89941b4c1f6d34b18c32d0702c3b142c3b464353d73dc909473431a13e9111773ed864e0ac81cf3a68f20259d6cbb490630d2326d2963d8d765fbc9371a726b4d38ccea7601496387412cae92490205c594620f1a8c6a27245c5c5e29cc81da91b0025580627b4016b6202290f1a912ce00cb09b77d245b3f8f87d5691c8d4699e594d9795975238fdba89d486241c95b6d3338a661496198e656a0b9df865d45b07355db1ccb28c665a25e6d622b6d30445c6ed4f1b2514ff8b32ca2a9f08a64d4524bc4846e37565b8353893b8429e6e2640e063461e2ac0804ec178789b6837f2130bfafc569aaa241036e,0xe4db5c040ed2098df05ccc6429d6c85b02ed219c5c92d3b44081e2b42e49024060328e9e9548f32032983f00354944acc1c2ab5a5745b6820ce00b46064c5da2d1968ad880d6cac5d4558a0c7a4926d03f236a6a7c90390e026a046a4f162eb5a5d24a8a0b20d48cb02d254b716fc375e05d2c2d9102cd07b0f1255ee36d865570b05a6a5682d25113e54f2d2489e5a645fcad773ceb5c0d38f8e468e3029ddef32c7136650208ebe018e6baa3936478e23955a88e1cc06d8804aaa4d8dc692b80c522fea0f1a0a4c0d9ac51723f1c40555898ccea1e69ec349a366665a0ba40da01f8882646548c23996934ada15ea2d0e6ee4a06d9988863e86327bb5e75de,0x82c422209721145f215e290caed0152095d0962aa3ed1a6c763e1114171a9221e2b42e4ce062e2f74537a9066bc3d0405b2ad406ce5f4e2c0f1240514d9a03038709b3f1fc793f62e92025005a22ad8447bad40b6498f100206080f4d9a2493f34489865b9319401b755a44c6389969e247f870a9196b35100408263b948892e848996353bb25bb56a0f3cf620e5c8820cd19029241c008b66eb9079193fa4823c0264732ca3c1cda26e5f19248b66c666ce8b66260e2d8218d19a498945a00a9b9b144ff1d28c864d879a4ccb5d7e1c18b0839c798e49a7fdd8e59fdc0176f11d0f0ce95cbb1299ede60308bb00c142663a6d72eadb05cb2ec89865dc0369a3,0x8a644e4ad7971454345b249dbd3c5a0d382da309813a3b144d23333b6a4ca4d28afd4fcd94c0c4b674cc0711c64f0cfc1c0cb04e9932220671196692ac481481f6d90b4d9960506d094d412c69ec94d9cc160ef4515692d0b4921112bd2e188689448c491da6b499e07030cb7745196960d37f9350502c912c56ad12660a56d5bf3994809a91007d0315e5bb296d6f6e14a3234c416c8349674b1a8c7b0d6f17a4a0b1565992b669d13a099a3689980a34804579f62b6eb32f46dd0123ecbd00d223c9b594cb453a43230ca10ce59960330619346d368803622ac97238e908192c1090a393d481258ac642f4688ec07a1e6b52c5a8ba47318ca6c0ad4a116490,0xae40e8d1920e6aa1807ac9024737924d157a2c1912fcc81445ed3a8566c277493e339073db380a3d34d6da6439983d66f4ca4d43dbab062f4ee117a5a4b5c74a3d700438a65254054d24cb2a450cd6427f2e522e4bfaa29da404548218ad453e62619b2b485495e1d3492ec16dd586c6248a088420c5a015ad2f24ad0ccb38a0c18df0a246d306a74424901cdb50cf81c5b2d5242f7e6fd34293e1dea899e67196f8bd601367bbc2c1d5c708e3f9708a91552226c9268e1db169ad866cc888f2818b4b7220ef822c60c158aaf65ca9156aa63342d36602af2e9a2e3dc5f4cda056eb9f8a00fa6048cdde16d27a58e9a39c45ae0f5ee0ab16ee0af449cd22d495,0xb4f55a482c96e05cd364c3103211679b96490e278d68c6f4c03a474c7ea49d0c3b1718ad6a21b190c972e155a401d4448923d9f192a56881237a548c3e2e8349b02a25a148b5a99ba49d2ce61a6d6172201976e49bd240692a9d6e532d00c490b40249023604ec969d25408a1b50bd4280bd4dc26e14c266c70c4d1a918e3d26dd2e9642164a7f94c831992071002b320569c0383900521929c80251f24923a95ad3c57e4639db2741132bd800cc818404aa46518c881490febab18dcc8ab81d04b1bfc089f6670ccdb4f06a0cf86b874dc80044dd44d233c5da702851304cb322c68c0c22f86375327f0bdcb064f04c47c3d9f978069f52180664fe8fc92298,0xe162e4c8281723380119668188ab32d39d77c0e6e1b45c9a2231536602a196198478cd8c24af2b058168ad5984ad443c36147004d515fcf5df03264ee16fe95ca2bf97898c93f24a8a88e65a495d918c662ac99a632e936386642ad4719d2c5dd7d8aa2200412ce09406534518ce8ca84b020348d356b4527567c6a2ea22d12c6e857900a484758a9c5566433552a751d25804eac1fda42ac47327252b550041f71a6c72e4dce1cb2ab0099216a9011660d24815723c952bc9a4059ce0e51028d769726990b97c69099bb805009a8d42ed5ab3490f201591f0414dddb990c1ec5c8faab3dee408a894816101c2e5a8db33594d9e5495c199442474c73900c619,0x8f3ba56165a30cca4ac569f39998c02f6c1327b6ce02d11788066410b18d03825ad149334b1be34d8c99cdf3ea6584e365a6d35138cb4d8a9167b030b29260842d3608a9b6a5249666ce1c409ad3ac296bf1f24992d3314f76934c9c10290ee80269b36c1e608a01f55699328cdd1a7abade8108190b540c7d32b808667225e97e221496509c0f21855f913830d0104db76198c422e5c4aa2991e01eb4d6610183b620cce493222a7e102e6b3d06ed7de1c78bf0f98c4df4c78667f42b115e8558a6d9a2e46a530f8df72d251558f3aaa568d593a5ad1953f4ca497a4ba55727329932976a666c658193458305323e051b0e0968fa6ddc8b5a18aede8c206402,0x138c8a18249c05698789219863735dad8201d7214e2299142ccc523f6bf9e5584fe6f9a9190b45e33568a525ea2c69055245380733fd2225538d7a5b0be90c87d041242c26c200582502d310c1023cc856b957a3e9bd661054936a35e55a2da47f1da260d821ca71041569245c0235ad5926033222e172482c17054880c161365234dbe072c6eae502af24d9f5ea49620501932ba4f17b5c26e90069096348088ca8ec557b4451572edde8318a1548eca578aaea2c64db14038c874281840362d482248a3a1994b0acd62b6101381d26deb1cd5a87aa3b38339496a974721000f2d3340280e3632a588b4c89026ef6948ec6b4f5633c662b0ae4599b01c1c9b4,0x1598399f1d26cb1332ff20b576f32a3c45cb91596bedd1054805aca320a4e4b9285184ea668cb042340eb3cd3a4a9b80d44c2adc7f441cb02c651512492412622410891b633248496a348e8832c160945100225e2b752922d99e218001cd2494e29237b636c332ba422bfa816034192569bd2460b411a7faad368d991bdc9c3105564b9cb230996a4aa641d1158e0dec724b0005191e51c866e50f140acd1830e0b0e2e95c41f642e57e9d4483aa823232e39ca8ce1714e244e5813380559d57362a6c7578cc2c38702cc80964c9b80e796c0b4a62ba91c5a202496335c271eca41982c6f20d473d4488b0e33c178591c6e923a005991f84d93a76c19e69e48,0x922602e200802ac8048b137790401c4a0796c2c465869d05461afd364910872a8a155a50a5c85c1a5a2506325383dbe6573e2c990d4068d9ce3ba489a49468a8b619d5ad44b3e3bd20491522065cb96d4fa6582b40b4659a64ec0d3e6f3134fc699051a12480c0b36630e43804c83ce4313446b0806440d3e323e0201966c9c41a58a242aedb23cdb38cae88174aef761a69b16806eb0f9060f013a8ff5fbc13d72f16c6c61c492a47010e37ac1515c0b008f4dac69b478e49d8e0715e2b2e52932188c2852a3a390b2230cb25616a482c69eff3556656ebe2f7dc66f60746542daf6913580c964e8c1334bc2ed406587858035b72c2467e1baad40680e8fb58,0xab45cce0484ba70372b990f2089c8ed38f03cf5aa6a2174d20040131c8b9a6b0a487e4052e326d0254a4368c429b850d8da30eae48111b23a5f4670236868c28cba1c1691a8e22d91c70d525bc1c38b5c3c4db1d452280c006831f32145192181f8048b43a494997df04ab6700ef35ea2cf7e47a4e90920717654b2cfb31eb5202c281f3198d2511455322f01617b354f50a6c04490ba9e03cc15b22e44327aa164944e82a7013084edcd5e9319930a98a1a6870486c264da3a3600b083c2324400ccc7cc964404856c2614d2f28768fe018d622529249f24c84946b088355a854cbc30417112c52c4c80c85124b38b164a1a78861db25db809189a529204839,0x82ab5019f148f46ac51485edac6e65384536a5ba96f0f3dfa48d041f91c5e9caeb082ed05ad56519957ee049a14350f044e552467544a05d324cac97283c3c5a5ca9b8d444ca0ae1e633a97d244ec7e7403030f9f1bc0812c2734dc6a408136c09c3a8251f8fc0612030100d5f9317c93019a50c1c924266fb3ed05995a7b4919261a42458923cdc8cb78def928dcf2ce6fa6a6d9ad281409139f10633315360e3612299f37ab9075e63e0bbdc0400866d13b8095da448532fe376983675698c8c55b2f9038c9bdf19a4827a5a6925533b5147abf52638765ca1088b2e0190896bf81a481a98bf1e003a91e7522486392e908221f510d42e7e249ea771723625]
private def bank1:Array Nat:=#[0xad16b407e21da8798c28e7b424bc5e5d6a6afb4dd815790932076cb2901cfad7365caa0401327a0468cb29b66be0e5132b482edc763089966c4de7042b69102e491b4e07d1cd5a0105e338da9db122bd514f072465c49225920bafb3903ab48a842631b969ba08b2c174450e5d562c32d44c33905292883bb5126ad9ef4e7d40f2ba802dce71018c82d32a649054b6150e40f0f39a925793e08b602ca535a4a890b0a1a2aeea26198e408cd1774c86f3939a805f4dd06231e816907aef2a1e832490caf4a42655b485db72dd8f3879fc33a6f2884812375d978b378afc105f24a9204a547369b0d4c1ba915c83036e364030b2964f5b2c125218400385b90f23,0x92ad72ab592d69444b250317c32074a20f7268c276bd0c5c1a66055384dc50170301c643688d251b2c1251919d253dad756df75c23bc1c8b9879a9a9a0959289fcd8c13208bc7ccb9ba6e92222a50b4f3f4907c054912f00994b6a2762e8c80d57b3251618048494b0d8aaf6a52fc2493468b4842d8f09b325a3ef514907454f95144d240a1e40d4fd365658984cd270baad862416df2dd4022619018898644c5cc19b1a36e01946eba5fabd2443067441c92444888a446822f0701cbf2ca4b41a6d6b267b4e58e049133a81a2adad0a2be336d71233426962a0049289824e865d7f4a4d8a4c52c933473aa42d31686673d039953342a615553a49c449343421,0x9202c6c070586a740d3e12418c9524ef6dcdd05a8c9d8c753900ae6468d4606383ae53682275643ab47001c5c9649269f128a8ca73b5e9b258a21d19ea51ed3c96530d4801a48222c42c4c90ae49c920e9a7ba4cb0c294b8b89231dcc921612841f4d8df5b5367446fb080cae4a716d3fcc0fd2451248a2b8c4d33779b06c81665c89c593ccb0462b538da2222c65b71038cae66e302ce5af5d9fc488e23902f014540330658007246926709b516e2b6bc322c4715cd60eb3a8152528073f870436ba3d428d14df80f2fdbc901d3c3d892839ad0915892f25347723936514f128f15f96d4e8c8c40ab338066d0cb10f86ac3851268871977e5cb8e224de0262c,0x88632075c003946c46846a26162480a02db164bf3ee4faaf08d41d452fd14008b31448a3489a226118a584c25a4e49324cdb626dbc8e1b13e7a1c4942c4409c9e9b9ea665a27ada59d3ad4a308333af9664791404639a8802ff9da433a92408ab48642b7c71bc85f91054926c53b6e1e4deac413630cea1ba8929929423c65f7ac492025900544d1180b34fab6589274aa35a01260154467a3e2e5910622b24db02198c8a334156be5dce219645201d87eb4179f081c4215be00e25aac388f4d5856b38949870e03591a8ac9507291db9eb723238c0e55a149b34342725b219240ca26d9891dcca592574f83b6afc98475338fccf0126d8a70445134b199d248,0xb9e417e9199d967915ccbdec992647861019218992644b6a2253328919160d5965563ac82361d8de6d164941e95cb999284588803074ab4200da4c4374044c49932030ea495281e297968c20915cb26d1738b0cad3140a0b6ab92450ec6a39e574cd51609622828232595701e81ed6f0d851e9b36f2e1f3c458564efe9b23d333f196c06cdf95cc6c96558d8804c8f043d24c7c9d1a763ea408f3f09b51d3a6c3683ab643e1d127878a2d1198925910e502eafd904919a64a89bd5afa05e7825021c2b4d1249bd3b2d645f8b69200b489267304d40f65c1c56a19256cb2721792d1b4d7fda092b263609bcc460b148b18612d92dcbca6d640535239192b64c92,0x5a092c13a1897e2b686c11f528ac866f49a8d107c1c2e0733c9b0869f19f8d6841d2c85819895249d9f650d740d6c254f51eeeb2df8ad4a12ac969c08ad0f168a00a87df5bab01378f589e98ea8c82e201151961664a491681664021dcb5b5a8aa89a66482e36c70842e9b8b5fc92b20366f0288e9421b258d4ca95a568c175502f37c21d38cc85041e029974a0724a369a06572c5d838cc3ea9086e8064ec95b4f30a89e1910f893f19109edac0c82b07dbaa646c0e53016beb6beae2e902d4351248123d24030359b1da8ae5e102ad8d332be6d100465270e69d800f29078d1d60bba9869336159920367c58330f19f1919b242643c2c0977a8319b4da5185,0x5c4a8634]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x1a379d1bc4d3fae60573009a7ed0eca876334fc0a713d469ea32f518498f288f96b24b591511ea4c7029c263ce31e68948865bc32dc1290853800ab20000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0xa8bd9c7c9323875b7da2743d68f25e2b519343c33df72f7325351e480f1c006c >>> (16*(i%32))) % 65536
private def key (i:Nat):Nat:=
  let j:=i/32
  (0xe6f38b5651839ac41ca4 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (root 853) 213 0) 298 0
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 853 1024 23 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 16 p 6 0 16
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 853 23 (start i) (anchor i)=true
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
private theorem catalog:CertificateBank.All C 16 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 16 lookup anchor) readAt (PointerBits.gap getWord) selectLow 853 23 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 853 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 16 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN853Agree.Propagated853

namespace TargetSums.KardashevN853Agree.TwoSites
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

end TargetSums.KardashevN853Agree.TwoSites

theorem TargetSums.prime_853_agree_213_298 : TargetSums.prime_853_agree_213_298.Statement :=
  TargetSums.KardashevN853Agree.TwoSites.agree (n:=853) (a:=213) (b:=298)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    TargetSums.KardashevN853Agree.Propagated853.excludes
#print axioms TargetSums.prime_853_agree_213_298
