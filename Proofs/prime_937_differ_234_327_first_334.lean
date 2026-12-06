import TargetSums.Statements.prime_cases_937_937_by_three_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN937Differ_First.KernelSearch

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

end TargetSums.KardashevN937Differ_First.KernelSearch


namespace TargetSums.KardashevN937Differ_First.WitnessTree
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

end TargetSums.KardashevN937Differ_First.WitnessTree

namespace TargetSums.KardashevN937Differ_First.StreamMasks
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

end TargetSums.KardashevN937Differ_First.StreamMasks
namespace TargetSums.KardashevN937Differ_First.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN937Differ_First.StreamProof

namespace TargetSums.KardashevN937Differ_First.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN937Differ_First.StreamBits

namespace TargetSums.KardashevN937Differ_First.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN937Differ_First.PointerBits

namespace TargetSums.KardashevN937Differ_First.PersistentBoard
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

end TargetSums.KardashevN937Differ_First.PersistentBoard

namespace TargetSums.KardashevN937Differ_First.FastBoard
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
end TargetSums.KardashevN937Differ_First.FastBoard

namespace TargetSums.KardashevN937Differ_First.FastTree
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
end TargetSums.KardashevN937Differ_First.FastTree

namespace TargetSums.KardashevN937Differ_First.CertificateBank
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
end TargetSums.KardashevN937Differ_First.CertificateBank
namespace TargetSums.KardashevN937Differ_First.Propagated937
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1d675c71762961c99b766b8a5f691cf876713176ba1ae537a6036da9491d356e2153675ac4ca3776e04e8a5baea304e222a66640dd02daf7852aea1d560d5e3ce26a45507d67b7e6b46d4ce578e27d7709b81681e8f90972deaec288c5f14e72e88efea6b9a995e00e0b540c47db351de74c52cd2badf71d8eb5849fd62cf8f690e28f6a9688555b71f8cb67c57dfe096b8bd1bb664d150960ff8e46a9f9ee7774927285818fca0a13e92f4e461697585b7d6eaf26c0a7a78ca787c9e94e8d7cbef78933abfd3fa6d0ee6f9499ac47840f0e58c2da194124f1231bdb6b4d4a60de824d34f2532f034d88bb1187e0dc1df603b2e258aab28094d651cb41718fb24a462be2eca3debfa9979a25c2559fc6e26f1fda6333346808c1602ce017e829c96bce02f8001bd99d9d2f4d5475463596620402e88e87b1ae7b9fedc7befc77845d29f52768ea18c981f643f5eca0e118516ce95e7bd53de480d85f19978f0618dab80925be29af5c09b7320a9c7ea12d8cee69e6fa7ccc77a96a4ef1736227cc12bbe16889566cef3dc00505033fa712343f02e715be545299eafb154278b12043410e8156369e2dc1e86925414a4941111245ec7304db9d3ad79ed4e019855ddec9809797d38e83cc5453746bc6693510b626b1bb75d466c77e489375441e042d85e43b5bdb8f1458d20ab012285d025743d683f4743cb44ae5c8178fed4c958fa48328b2a0e30b1b2cb93e274b0020a9d755ea1ca280970d2755c1a7f5076e4aa9c0a62024269e5233465cd513686d72344b164840b460e07285ff1e82f0c72b066c192387702fe46001d51c29566ab7da3864c3a04d83552355549ab8da0396a2f8866340777ba55f8eea31f37d1b2569f09aa038fb74277c32dbf79977cb411b50d2cd17d8ea27acea3cf5a1db632856820bcd954f3f8697b748a10fb84af3855845b66be9a777a0d6bdb394f90de4ec30398b8624ec6ab397c233c6ef61d1736f5fb86aa24d1b5c3238aac9af978705fb9b9a5ccc8b0ad7d720dfea5984b9468d21fb9c7a9eadbbec447d28d323637ae105ade64f00cc60ef364918a1bfcc5c64b2e5be4c65a7168992a59d65cf04fcf922c055a146ae50711d0014a741d490a34405dc0dd2e760057097e58e714f459a10aac35cb188850c4178dbcc4d1f045cfd083e0ecad05ad363831a7cb02e27307d7486c0849819418a9296419446444ad61288317f27c770bc1591dbe4575294adb85e7c34d51aa80a2e98b7657aa2df2552678e09b2ce60b3d3cd03a6cd3d1b5154bb53868d1cfabc9839aa7635738432c262a4dac822bb916d7aa946b22b21777e9a42297c379975161e1e6da10e8cd8a0f7940b3b8906f9c5b90c5c55295904e48559ab71004c1c2885c745ff258e6d1109d6c87101bb479ce0f4acb48302be725cc07060a890063b5482c9b0a64244a4f840cda98b775a8654e372b2c8cfb31b42e8673e5829d737b064c08515aa3215d9a35ed96876d9a2e0e0288f710c44a04d5630f06c5b7f8e5420866e9cd2ac2f9c40629c622070990f836a37494f2a339b319981cda4b4532068995b620d238c31330e168e4215cc0b80518708e0b73ca5b26024ac7d94830c2c34e372c04c1f726c64964cc138803dc6483000291c0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%941))) % 1024
private def bank0:Array Nat:=#[0xde01ba4067474dce74a6fa6e40d6b6bfb7924dd671e0a296407bfdc27299e59f0dcdbcabd0f2ed38d175e7441926011ae433d40168cb6526c78ad9a9db4f74a6cc25e604e832fb7af01ba544424e132dc2c872bd6044e5f551ddab40ab377dfbf176b3ad32e4c1a6e496362b7639410c929007cfe89d2bfedc4718e24d4f127ad709344a1bc9b9a4b5635ff5cd633ce61b51520c273ba25a8c899ae91005a30039e99341a1ced049c05d172b91d2523971724e965ccad568f82655abccde0da6617cc818b791208cdba09bac324d774aa0a45e484d39cec94abfa6d3c45a6a3202a48d6265434db0e53566b45f1ea214ee07c55016a236aac7089f10b8e1ff53,0x8f5fb0524ab00720390091f3bf5272b7b7123f5102338cd69908b8639c20a27327ebf3c308e684298141d3842d1ca640f74b58444e588b517a3232e631c9c3e52388ed538c65634909c9b2aa0499e881780132a330f9a84e4425df26506a3d360426d16e39bb137538f88ce71ae3073932e673297cf6c278b9cca0dace338d054ca93144232481520665eae773197bec9b4c1a609b6d229822d79cdfc673c0300512ad1c145c6f31be012e67d12ddc4d7b75f025695b3a539c5664e31d2e8abb5139ccb8b17c4fb6a90cc2268058bf62ce33b28eccff7e9cc4e5ec70991726093a9f3427da0cf4df24de8d1fcc96408992e82278da47380209e5c93326668e84,0x572718a2752c71aa74cc2e8e8c9c230e406034e23a8f4f46ba904ac182971aa3fd8b819497eb24dc4391b1a1a49608271632e8d4dac03c64d3001956ea3496719bc0670438cc7138e5f39be13a4538d85b554b23ccd999572348bf5cf2ac04673cd197d3b48b1906c74013009575432d46ceb385efc7acfc22c9bf5fb0c944a3b3251028ab23d44f0ee762592901249c04a26784e79dcccfdf465f833b78e2aa6d0b3b98c469e011264040ade96f700030cd0e9868c65510db9c3c78814ec763625139cc6d8e268c76fd9c0f24a692e2a2bab60b524069b3d0e6746ae326da492349389c7378d6b47058161ce7148322c24c3203d25aa6e25cdad8035d08c5fa,0x9c92d1a303a46df8383931ce480656730ea4e30e2e711afc9c4dafd977e55733efe4409c8ec6dc4a4060371921281746301d2892889243c95654d656633986e2371b30c0575b02991c9a32195d11e1be2f889d9e014c9efa1d24e997932e630849399c4e49468c78b54cb70656471cb1dea8ba3490084df3796cbbf6004f874824e64107fd073805adbcbcb9801b9c0e74a4ba4e9108086172c19d346c792e9a9d2bf03a0f2128df738c545f74b8402ed0e66f19b463d249f1a1b8ad85f997a87124ab6ecd80327980a42ba14c494da6dad23d6d5c01eb36b99ccdb05d513a0c0009ef71dce6504e7b46e62a6e878dd067a2e574616d59c4ac0a125a251c3ecd,0x9b4bd10d32530f99330d7220d9d480e6570c95d6540a14908ce298c62b45b409ae50da341e80c64d0d33a5ca5b41496c221ad38d8d2bddd24ba00bc8875ce920bd129264c48e5d8624ac22106685b6bda144886c32299d715635c4006921cc9263d3355955b9b355afb19d96c40332d6b99163a224853b66669f630edb3788b593938c12d4408034842edba40934065358237aa4a91b77cb57337e7d4ca5031872a64078557551df9ce08dd304470021431e63aea4809444440eada28cdb8f0d0d80548ead3c249d9a8c7046ca3885b3c70cca993a3839516b0074db4b56c67926f380a66638632770489e2a200b2333fb6815adb700e9596d9c95e6a00b623a,0xee11b8792486070130a6290d2ac3864a6e333478496993202548044b4556333421c9dc9dad9312c4a90df2244e2164880920c825088cb2196e4ae12e9637396a224804091ab83c62e92ba19232890e539b21d0e82b56892410ee155f0a89b01841383542e294ddf021c3c6d744e510a2ca2e029590e462919294c3c3503954aa49004aa039517f1e71f62e9cd9d9c03c391c4d88c9bca9e5ee4e4c983725a4f2a89fd5a7bc9e420112175c154998249175ba07661de93718751102c02e33d4319ac69d561888d22de888c0ad9b5b0b85cc2d235045cd20dd98e604a380e923b337607dee2a1e11bd8ce209a392069ac56336137a057db0e4248de9a56ab2ad0c,0x201521d373a49d043a49cc03e98223c68625387455a974974381a8f92e5d0e7bbd6c594892521dfbc24f20158e7d2bab2f95b9140f21d092b9d368a0923397237cca6986160d7519d00968330bf5f24380e0e9ce732e87824c8a050f181a11b7b4f04260cb0b8e640cf4408eb2df3f8ce82aba63996fef9d1aaea279b0b8010eb35e7419f574db9e622a786732126fb06f5004e126c20e838eacbf764a6e6ad643aad9e64995c55ea6e293fe828cbf2b4c49de46a6406199030906a1f41064865cce20d1972d08865be96b74085941dfa5681126493e680691492dc6464063f092682a5d6a0d3c1ac4d974dc42c2357cb0e959990752f4b3fb516823a6a836e,0x2f0060562d0d27537aa61d7e9f892cd0d292201af197a4c424934ff435325a7c79a4b6bfdddda7262a25b193750b918d3491a9be83c7d7f8c248d25e2f1251321f50d5a4245d15cf881e43906572a901734a48eb6bdfd1c0080ab813ad8ae9ba48c4ad431f4ee3aa32fc373f023df8a6d861e9baab4dfb781ad6f448f0eac127c473c331968c496047a4636c9b383365824d46b232c016901b9b163be95f69b5e9248b59f80d18c39f3808a6c1924cc6d19b2a243763a0205da87327140ac046a89a47120b4049b464f312bbeb9ad1167be6a4b873a11ae708226fc808c432158b454611243ab5185da300a0bdc8b119ee86a92bf4a0282b57f77495fc4dc38a,0x5fd260468934c9be338804713a63aa49473805515b6c472b1ec33b458e1702b31a5746b8fb10a99907d52f50003a1f540ae1924472490e32df91cad8c54ff13806b56a3390083e0b834170f404209bb0416690286ce55b12ebf02a4941f4db21d24b565732e1570c317544e8c5124dada68855c28cb65b4db519c6802a640e242106e289b69c21533a327d0a1e7121683ca5fa49b8433863ba0cf475bb8a19254009d0703a3a12404248080170846ad74992bd74228b6012a70854ed2480801372468074d244e6aa0e2a5fa1f445415723738a0c5762bc963361532751324caa3016d002d90ab5f33d44c232f44dda342288f491d04e660dba74b1d2635cb4fe,0x8e6c89e86cc4653920a4719c1ce3157103e088e65693d24ee64690c8973a866eacff7b87e800856681d265d0a581998c9770c3276f27e8b34055dcbde85b3a525b1566b46a19023ae0f5ec3dca2029916580d1a1a9b197a8976b833232ae0233ab3fa2e9d3c7e9bc4744d5fe191e2a958c80a19dcc0d170c87fa6fa870324735d1902e4383f33360d509a679838de80e6a7bc447d30229e2818a9137e900d4ea6a59257373008a4567876923f4b2894a5bb46034730d110588e40dc233787feaf23106328640a92339a34a4c3a32f6c2629b9c032199b3d581179b609902a4019cce901b36b640a46e164e8348f2ce954ae2d47296ef1026cd1910925c7ee412,0x92d856928665a2759229e9199153a4d68d4a219144070cdef1f2a54aa29b16e440d4ac670e82a1948034249540f9c80466df0a6a39acd14d321563e39a4a870d9ce0556531bc4dec65d07c64e5cf892554c6b1284db9a7e318b20d5df9a681900829a4a94cc8c09646699731100452344150cb98bcc521974c50f769925ba0cb74b6d24e6b2c711996b891ee2e9a5594af2a023255b7c66ae324b3ef1a11c64868379903663c5032ae99bcca4dcc3a2129c17e5b35edcc9d00d5887624054901225e52668a2e819898012622d5dd2432787c80614cab8f8608f78e81ead01248a648dea6140962ce3894ba0795937501c8eb015f5420c1446c2349018e1ad0a9,0x7f2b478c2dc05e5726c863c36828bfb174345e4d1a49a0df889a27a7e0bb554d524a75dbbca7cc61a5dcccd1146f83051864d05c72a0433a37a9776359d5b18d2a93b9d421d0103368c6f49489b6d830a4066b7f87f9a6b5d8b0ea48066584206b8a5ce11ab40492a935b5a72e9ba44f61308d69c2a26499111a6da8d4a519714cea48380f00892fbb61129b94332f67974934c7b7a019466e815e1a125148f460632f32972eaae84dbfa7c3804ef7444692468e8d320205e5a14cb433856e715646e6b7d89300d5aef54de8a926c040e105ab4763a850d6d44c8328d549a7b90d4b43abb06b5a4ba32e54dd5ea414415a46d42a7c40fb74998199c107cc17e0,0xa8ccba694540d1ac72f492075a7824c794f9c3c0598e9ba3a125cd7d1f80a5b5b0e13f843a881260b4fa03c26dfa017244348bdf1193f3a4480abe196139dcab1aa2729b1f07ed143f32831461c0c54aa17f0730207b1837192e0ac0052ca26491c6ae3538b64eac3e9fee1ec932d211965aedca0d2ab68244e672db65321e99d4cca931ce7733a0a1929ba566410aba6c282017333a5d2722fe69e9c128cb252040497735248eda2ae15a415249d00d8080626146b4f2483a877d8240f11aa2c66e31dad672496f390c90ef9c2232d1b463c2acd0104b7b998b90c87058d24cba6794fab8c072a14d716fa00693348026b49746af0219c085b5a53a5d8a01e,0xd311d2ca5a61fe6c9b954c69cb88161927c276b83141e5a3e6b09b49870d1caacba40f3701155d60a662586ba714c9c5c2e208a4c390cb880442eb4ad1249463cde88e869b5a77a623013f3010c831d01ca7c51060b4491f692740b4d21a0d4083db9536742c9cedb3a52402536b458527a69791cec50c22b68ba641826d3c4c0544ef326dcc1bc102643e0229c8c83800232831c04900452493e1facc416d4732b01131304d9d59bcaba56de4b04d60124809aed68e2ad052addfa8d2b9b8f9865d0e86324c9d40937009a277ab85c9436936c5b462c21ac144da3360159f8cce2711b9f39800ccb8cbe9a0385035a102b84ca173201401afdf49b311fb7312,0x44ae9a921c7395c00725c9c384baa8174b662a6f9e1adb0e932e67433ab42d0e4ab66e921095b6a30c63329189c857888e71b15506735a2327671384f91d37a380a6f7f548d8eeae36aa33fa73378c8d30e5240139b1c55a802deda3bc09730ccb600a4975b645228c62b719057f52134010c86c26c4c291d0081758404a171375a8882636c8eb46750f8ed9846929507117152d928e4c4df4e48d00dfa7081bfa4947aaa8c9cb6bcd4ec6bf9ce0707a32fc1687336d441759bf3c9a02cb9020f2ade340bb19c4c5955526da21c80407493b8bc58ac1eaf0d69809b547ee273632031d4d58e8c87d9719cf2535240b12816d19709ead3824f6144dd59fc7213a,0x7dc20144e36e10e04df138a4a954ef56000e63cecf87c9e5fd61d8c182ea6e0c53c21f49e4b40299a1dfee5c8eaa877101ca4b1bb9aa8717f786726ce5cc9e57ac61c63c7607525a7bf0301719081b8cb33291042e50a8085b0052402b5c5ad4ee564197a883a65ccce35f6e5d06409ba89201b98ada7d18b2b398ac01191039800c48a20d95692d983b5501536f742b4d60018cc9205c3051d12daa18b49233b692130185f661e07d4902d99c3a057e18d8a8a59bd2c6390d4a72d51999bb7b24a6f170c26cfc71c8e8f055a348712680c0435002d136ccda7ae52452b7535649b01841b89c2e279c0c482596ea249962b451a3ead4724ad128d2018aea972e]
private def bank1:Array Nat:=#[0xd3f44200481321904b023c1437226c74494371ec945a3c25cf6a23a41731444edd265d06b60406aa4a4b5ec0bf989cacb3c2908eabc67cbb2f76239c200824b1b0280ca8512d99e93a40eb7e652e4daa257a7d3e01a5c0a9484ad29228936cfd64200a602050040a1560532006050102aad042484ac8e9c1751e5945d458ca44a3524041660870a13053fe98490153601a677f22e5dc8d3c401549f20bd51379461932e04037271b325683d27461b6906b847286c0892d99a3a4905d8f0bbe55b1c5443045c5346944de332d8c9be0218ce075f8aa708179e712a922953207d8]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x1237191b82d5c9e834f4185ab8b16398b1ab57002e31ce98e74a73a409e3088086b5435a9110084f100b8a0000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0xf43dbeef1f6d5478bd30125b442d9945be55907a6006c >>> (15*(i%32))) % 32768
private def key (i:Nat):Nat:=
  let j:=i/32
  (742584260461074596 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (child (root 937) 234 0) 327 1) 334 0
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 937 1024 19 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 12 p 5 0 12
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 937 19 (start i) (anchor i)=true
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
private theorem top:FastTree.check (CertificateBank.known 12 lookup anchor) readAt (PointerBits.gap getWord) selectLow 937 19 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 937 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 12 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN937Differ_First.Propagated937

namespace TargetSums.KardashevN937Differ_First.FixedPalette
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

end TargetSums.KardashevN937Differ_First.FixedPalette

open TargetSums.KardashevN937Differ_First.FixedPalette in
theorem TargetSums.prime_937_differ_234_327_first_334 : TargetSums.prime_937_differ_234_327_first_334.Statement := by
  intro f different atThird
  apply Classical.byContradiction
  intro absent
  obtain ⟨k,cover⟩ := pair (f 234) (f 327) different
  have s0 := start 937 f (f 234) (f 327) k
  have s1 := step (x:=234) 0 s0 (by decide) (by decide) (by decide +kernel) rfl
  have s2 := step (x:=327) 1 s1 (by decide) (by decide) (by decide +kernel) rfl
  have s3 := step (x:=334) 0 s2 (by decide) (by decide) (by decide +kernel) atThird
  exact TargetSums.KardashevN937Differ_First.Propagated937.excludes (fits absent cover s3)
#print axioms TargetSums.prime_937_differ_234_327_first_334
