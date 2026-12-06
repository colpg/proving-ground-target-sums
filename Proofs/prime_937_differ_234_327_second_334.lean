import TargetSums.Statements.prime_cases_937_937_by_three_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN937Differ_Second.KernelSearch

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

end TargetSums.KardashevN937Differ_Second.KernelSearch


namespace TargetSums.KardashevN937Differ_Second.WitnessTree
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

end TargetSums.KardashevN937Differ_Second.WitnessTree

namespace TargetSums.KardashevN937Differ_Second.StreamMasks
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

end TargetSums.KardashevN937Differ_Second.StreamMasks
namespace TargetSums.KardashevN937Differ_Second.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN937Differ_Second.StreamProof

namespace TargetSums.KardashevN937Differ_Second.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN937Differ_Second.StreamBits

namespace TargetSums.KardashevN937Differ_Second.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN937Differ_Second.PointerBits

namespace TargetSums.KardashevN937Differ_Second.PersistentBoard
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

end TargetSums.KardashevN937Differ_Second.PersistentBoard

namespace TargetSums.KardashevN937Differ_Second.FastBoard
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
end TargetSums.KardashevN937Differ_Second.FastBoard

namespace TargetSums.KardashevN937Differ_Second.FastTree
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
end TargetSums.KardashevN937Differ_Second.FastTree

namespace TargetSums.KardashevN937Differ_Second.CertificateBank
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
end TargetSums.KardashevN937Differ_Second.CertificateBank
namespace TargetSums.KardashevN937Differ_Second.Propagated937
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1d675c71762961c99b766b8a5f691cf876713176ba1ae537a6036da9491d356e2153675ac4ca3776e04e8a5baea304e222a66640dd02daf7852aea1d560d5e3ce26a45507d67b7e6b46d4ce578e27d7709b81681e8f90972deaec288c5f14e72e88efea6b9a995e00e0b540c47db351de74c52cd2badf71d8eb5849fd62cf8f690e28f6a9688555b71f8cb67c57dfe096b8bd1bb664d150960ff8e46a9f9ee7774927285818fca0a13e92f4e461697585b7d6eaf26c0a7a78ca787c9e94e8d7cbef78933abfd3fa6d0ee6f9499ac47840f0e58c2da194124f1231bdb6b4d4a60de824d34f2532f034d88bb1187e0dc1df603b2e258aab28094d651cb41718fb24a462be2eca3debfa9979a25c2559fc6e26f1fda6333346808c1602ce017e829c96bce02f8001bd99d9d2f4d5475463596620402e88e87b1ae7b9fedc7befc77845d29f52768ea18c981f643f5eca0e118516ce95e7bd53de480d85f19978f0618dab80925be29af5c09b7320a9c7ea12d8cee69e6fa7ccc77a96a4ef1736227cc12bbe16889566cef3dc00505033fa712343f02e715be545299eafb154278b12043410e8156369e2dc1e86925414a4941111245ec7304db9d3ad79ed4e019855ddec9809797d38e83cc5453746bc6693510b626b1bb75d466c77e489375441e042d85e43b5bdb8f1458d20ab012285d025743d683f4743cb44ae5c8178fed4c958fa48328b2a0e30b1b2cb93e274b0020a9d755ea1ca280970d2755c1a7f5076e4aa9c0a62024269e5233465cd513686d72344b164840b460e07285ff1e82f0c72b066c192387702fe46001d51c29566ab7da3864c3a04d83552355549ab8da0396a2f8866340777ba55f8eea31f37d1b2569f09aa038fb74277c32dbf79977cb411b50d2cd17d8ea27acea3cf5a1db632856820bcd954f3f8697b748a10fb84af3855845b66be9a777a0d6bdb394f90de4ec30398b8624ec6ab397c233c6ef61d1736f5fb86aa24d1b5c3238aac9af978705fb9b9a5ccc8b0ad7d720dfea5984b9468d21fb9c7a9eadbbec447d28d323637ae105ade64f00cc60ef364918a1bfcc5c64b2e5be4c65a7168992a59d65cf04fcf922c055a146ae50711d0014a741d490a34405dc0dd2e760057097e58e714f459a10aac35cb188850c4178dbcc4d1f045cfd083e0ecad05ad363831a7cb02e27307d7486c0849819418a9296419446444ad61288317f27c770bc1591dbe4575294adb85e7c34d51aa80a2e98b7657aa2df2552678e09b2ce60b3d3cd03a6cd3d1b5154bb53868d1cfabc9839aa7635738432c262a4dac822bb916d7aa946b22b21777e9a42297c379975161e1e6da10e8cd8a0f7940b3b8906f9c5b90c5c55295904e48559ab71004c1c2885c745ff258e6d1109d6c87101bb479ce0f4acb48302be725cc07060a890063b5482c9b0a64244a4f840cda98b775a8654e372b2c8cfb31b42e8673e5829d737b064c08515aa3215d9a35ed96876d9a2e0e0288f710c44a04d5630f06c5b7f8e5420866e9cd2ac2f9c40629c622070990f836a37494f2a339b319981cda4b4532068995b620d238c31330e168e4215cc0b80518708e0b73ca5b26024ac7d94830c2c34e372c04c1f726c64964cc138803dc6483000291c0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%941))) % 1024
private def bank0:Array Nat:=#[0x89c5ccb7ec0012a555984c823d368d8f9bb074ccacee41c4c48a06ed513c0b7d9d2e674b40ad0ca42999b0ac1eb35ba959257234a4020568412ca134aa4596566142d46bdb232cef08d774998d0b724b6e1b1315901ef97b0434124e289125633d65d6e4f1cabb491482b8fbd61db634488de2de6da3286d49cd24689a0d80456b09924dedc9b3d20eb6ced848548e0425d9e939a6c082044992855f008687da2c6c491a23523e672219ccc0ab6d99cbf34082ce4965ab9c8ee96cdbeddedd9ab6f488bb42f6d89128781cd2f0338008a422137c50ee4bd139494e269416675e1fe249c06c158fa93a93424b1a114fdd8ac224bbf5ebab0aaf08c8d68a61e1a6,0x608aa59dcbbee45d585a5853969bc46cd2829081aaea414949016a70a14d6ca1d84fa5a606adb9ccfd72d1240c8341428cb455d18b575a86b7429273514a9a8a3d544950e9f53eef9252a814aad2d94cb6095535819d605411d46a2319f2334d5489bd5433aa00d6e064940d1dcca8d7f8d6df9cff56c6ad4490d89e491b35e261bd10d40957c1934f4d24b99d236b733b340c8d2ed43224468a18497ad33e129ad269249649dddbbfc111807351340c88c232148c2642462346952806708d7292c20f44d8507614c20821432a05480b36a4d19a1b73c4224c6acf18a19d307a5cb5829b36288a665657634677b3d25586626e3e085abb3455117b7b2ad3464f,0x9988a68dc6b2b4bae4494ded4a3f1ff9d04ea296f3794e54fc601196e8490a19db0a915aa59983c162bdb0a7016a69b26744082ed59a880a6bf4b32665075307a2918086c4426e584970cc64badb06df65f26cf20232e1d86802af6ee3629ce14e64da95b58b22adf5a3c47bbcab23ef6be1259dab94c24567841857f6a288f886092034f1d8ca783449899497710c5a0c3d3438da00924a1d54a6606536372195628ac6e0501ceae28949b909432e032eec665c684b8c565281a93e964e9e2a16f3cfccf2a8019900c8cc0eda238abcacee38888c648cb891cc5e739cdcd064e10a9bbc42b1934481b24de0fde638928b6e735597130817d0ac9337ab0c8cb8,0x36db6e68494b83e1616804d06ab449919925b7069db6ef35e44cf065ab486826fca6b7e85bc5c2f35802490a4968c81096e2aab7c5bd3f7029a9b12a4e7cbcd2fa8569274db09f000628c3f8b26ea6aa35118bf5a34987ae8322b496b14d5b4037e5dab407a6612f136a537824447111acde9b41e8c026d42e996b3a401f9cc98b4124de5ccbcdb9ab2299dc29ad3da04f6872e4274c5fae50b185293a6e8193e66320138035070555440132124106864b95b0a2c116462d309a144443a1f5266738b34718cb6a48576d0969199d502f565332d56206d975ada1a49b9768c9be56c1924121ecdc0b46c3219343093d54132d64045fe3925151bafcdf99c0e193,0x9c86aca5326abba4eb6840c74da326d31d0408d49c74c58e8baa29b98d8fa8d1510eef645ce03d8bd8a1dee6578e32aa1a9afd515d322d1399a6445a85a4a4d1834fbf241e723851a23111b1149432e7800cc8204e732c415dab3054a1aff94a27a00c94b26eab632d2eb6122738b5ce013a128950163201219143082f5fca2264060a35ebf289ce8bf85d3adee32167ea9202a0e33b5390da9bb80604a1829bca2469970b2deb72c9fc64a3032a36001bc01565e465ff103ae562ac65aae051939b438082aa222124fa509b2a2569250543a8404a1a6cfadd819535b2a24e19e6544d1aa94508b259103699958fc922f91292278a0122d972e77aa435144a4a,0x75e9359bf30a491d73b104e552491a1de44d4e7016c7044b01011d3628042a82ae833ad34fcc2d0283b223a16547ccc9bb55240c35f2799175737cc02a0dfb1562c0c16a49347aaec06816b13682e29a2065b30977239b666e61b02d41a88c22ea6b42b0a4a823dea6bcb6d69ae390e8ec641130eaa5828b6178a4a16660546d5b994d09c081569c0141805a48173894736ade70eddd82d5b12ef69492feb8ca32bc952925c0ecf57dab78853c9b447c29344865c96b4859cc80702992e24ba129264b809992c94da8c8a2610d022ae96820c808064eb1d4d6593be48eb2d9fbc3510ca9cc323773600ea8b647248a9dad68c8b4eabc4508c85b77151b52e26,0xe2194f122492303aba8496c5191cda79647ec2d371db8df856aa524e032464451e8c89bb0761190b274b8ba2322d9b091154f36a4bc934bb4c3366b8ab6d021c4970221dceb3e96a32df6bb9c2d002b7ae0eba25ac32084dd3aae0cb9681077212fd70920c7937316da29e710c146799a764939c48af54152bfa6ccc0e990360f8c525d121c08a05061199747d7708045f85d24ecbadc567064b8220cb2eaf575ea023a382ea4086900e1108844965548cc89b797112d72d24d79821c2d7efb56423366c0e155f768ca2a61352e351004e149324b9646d6dcfe929c3909264ec32466d45c932e24715ee8944790e2cd948878a931297a9a3dd2af6b7d3d2496f,0x28664ee734f5faac6a591a5cb1e06494247e9ac991ab23f93b346761f5f85125a30670ebc8d88557176d83cc652248f83865cc3168a2339a2036f495cbd205a349a391d2d72bf5ba33581d9538cd56d0a2a6a5a79d5139cc249345b15c066d4228f15c227be26c4f8818052835cdab1a342e69f611e1c3aed6af893258ab849102174ca9926dd25a24d02df0e60119e314d880b488766c203ec65357e1c0684f23d993c967bd4f8af852320329b25f507b3c9d5d5569f124e39172f1ba2407d75c0737148ce59cc6c49e5db0e8fe63259216874b530e913a123a525544d0334a241b081dded279d1b2d8a25932713266981a49929f665c4cf6c94f285020ea4d,0xdad8589b8687ac16019a926cb1c92439337dbad6012449976413e67245e2920b9af834cfaee416ceaba01a499b79b4866280812c536438b2a2d97c9273ba00b63524e873348924285a008cba6c070ab3e2d4f17e10790ad604c2aa64262486aead4c336527cad814bf40a48322d38a60812e7320d5804c93cdc4c6ab8e1360e3b1cb21ca743a18c7ca6f9e0339c08051d8749202b137e632cb9c0625ee464f14664deb5cdb99f96c8cd89a0c366758c345c97005a895554a2950e4a9c6438793bb832ec18edd1cab983b49604922d8d814c481d561dc4d2488c0a18b03118aac6664e7694fadaac727b7ecb3096c5107df13993275776232932e825e043410ac,0x3d55b5cc2c4da719779078eac43d96335250a333c8be4ac8b36dbbc0ac0cc94ec50eb4dbaa66a60d9230a4874dd7ea44425ea32c3176b4ca144e6324f231afa2ada90810645585cc7acb068cd275cf2b419545d11d2455ca480c70e931aac746a873536a9b58b1569050818e654d4299469bb8ccb2cc6d6017320b8b0ca1914463a48a618e4d32e7fab3de512449009c5ad1916c3e55f8cc64d18e8d7252433393b9cedcd2406fb42492008c0544023242dd1ab06466ac216212db8a41a78493adc85b62c9d5d0e9fc555850990b641b0d12abb774ba250ed251325213a70a65c64d64c63a61ad1d19084c805fa7537d53a7b67702330d5afc2a6e125e6643e5,0x47e9222414a08c9b5a6d427d005d004699ce9274d339b53941ad0e674df77b7c811a065c3c929221969298c8d227b32d78af493b3653dac0bf89a4882a8e5f58509947283db14cad6474b465849f6531972a6907e1a9b588000bac151373f01688055cbe6897f48a75a4051385605d16573574a449245ba018302d80e71cc332282e820ea2918830e8d02067cf13460cd144a532d9029afb0df74e9d288ac647673a7213277289860c80462624bb30f4261310e9248c2013368cbb491e30752669b7e1a778f456d20f466466f4502d492e136a9c0c1562d3c57df9ac0b2cf33c4415491a9810cad0844320b4b5c31e688400a4912425701db9936d219b593a36,0x40c4c3305139cc8c8fe6acc2a9f4ff7a5e8f3478744906067a7924740b083a5aa7f6b0405b1d124883a6b513a085387dc2b004cb0b2482a1d578fe30579fafa0d15e06526ea9e49198095afe4cd256dad7b9990150ca2c04d32743b0afba144f680550059ed7265c25245979522a956ba092cc4a3a93d2b467317f91a0c91c9b43724b40b5b485246c4b579332820099b3a5767ca901d51a25c9c22f3da04ec957543258019be1f188b13e5e42b025e4aa2ac066f19033580c5a06448b4a9201580510732d196caba2f6c4a2c43936aadaee974b34928ccbc9250ba49974b940b532e92912492577493143a0b65587964014a92146fda55be4ce2730b8352994,0x3a6f5e7fa91734f7c141d8cb73996286f85c0aab39f46278155ae949d5831a8884c2bd093d8c8581440319780bd245b35d99035f4e9d24b4389cb8a34934c820310820c134eb29b665ea19c412b2641d8cef424d02761ac0588c98655468d0d541d6d54d093a40a378d5240ca6cb08d5800b5a8f5b6811ae62b58292f772b4842a88103303197239c80d86f022d5eb9c4654e9036f032ee3047272eb661e02096bf58a6cc04087e48720faa4a8891487eb0294e1e4493c2629e13098032b474914892375bbc879d77d48a4641191dd0e24a3a03a1932de8447cb90cd43d7290bd805c82fbbc5ed542125331770e2a5b509140c15c1212996094938c08888055a,0x43592ac98029780bdc491367ab583199c6406186b41258c391c4d5fe84e71358bd74e1e9245ea4b4462df4a93465168b9ba5d5ca289ba65be053462d4859023829b74a9e611445a3d23373779492f80b523068d1b8c38e879d4ca853d2531c74758456882e971f4b37556d734a781877e3292a10b3971aaf96311171436e5ea354a89d26387d48bd5ad32f37825e8ad4de6312534919177a4ba1c8e62ea329b7e633a34485eb9d44fe357891180144a2a5d203328bdf50cb48a4ba8ecd85caad65ac81aeda15dae31715cb8fecd430018b4aa190d234da814c57c0ae009d12baef497c49b589b6026c12aa11e294947ee83b0bd7f5aa4ad65d09333c5f3a4c81,0x3e0c67969274642172752571211baaa52077191164ea48888037c5b42a88ea656a3bba9c7470640752d1e8c849005acbc0f96cd2aad4f6812d6caf4d4e7d0d350e99488081ab5aa21bc32336d11d0655a24e9da4298884616e9db1a99045e5b3249b692f4196965da49c2e87482b46196d65998c58e92482924663a6055a2f0c09efe70b3c920a9396287b2945cc8e89269e8b517474e045027925d365984bfb743275749741d188226ab009c5758ada101519aec22174c9144883266aaa6e12a804968e3e0cdab296bca9ac190662e07e923faf59ae4d3d3124d709032e0061b33214473ef9250b82d1e561d45a3a4c004647964f1dcce1000524aea6424af5,0x5635f99107fcff7441152e5c01845e920a22d99e49cb2705b15659322d25908a62aa5aac6bf3026cdda8d8d7333b76a649464baacd4124d61f91692c4442929e2a871c8d4249ba76bff80b61dcf6ccb3e62594d91a462983322b7867d19be924286dd4b2c76158f2b75303823a09e2b4492a8716d0012d92597d428b17b26330d021d3253a63a92557d575034a5dbdac199f80406dbe4c58f1786945ab4b008cd66e5d36f279144009b3c0ad961ef2df65d249001c02c3abd3252519e08941c2ab8199111f0d3c3ac4d20ee48040ede3842920f850a23146eaa2be44b611a49021adb1fc41193531706590e40c249288354dd9da0171cdd3869e924d6f50b4bf]
private def bank1:Array Nat:=#[0xc90882a04311a891d226cad14ac045144ca48273947c1f31071251f9682abf224ae9334da02dc6da2405f31ba156d4325a1ad80a378b5335d25a42a13b7dd9de89229a88494091b1c4950928a25419174c4dcd4232c964a1b0a1d84bd61a89bbf0b66d445270940421f6e4624ab681910219e61490135124a6722509ac244c9591ee5c319a15a334de6989b949b8ae8bc5dab2514914d76a31a15a88908d0ac3d8489207150130aa2422cf11]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x50dba86d9261d930e2d0e9ea6cf5345a1cb1b198d8ab43802291c3a8e1d270e80b5710b08858022de116e05ab408a00000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0x7ca2ea6dbc2b0d3d5639600f24d81ea806470c5d807e48053 >>> (15*(i%32))) % 32768
private def key (i:Nat):Nat:=
  let j:=i/32
  (0x16ace3073549418a3 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (child (root 937) 234 0) 327 1) 334 1
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 937 1024 16 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 13 p 5 0 13
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 937 16 (start i) (anchor i)=true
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
private theorem top:FastTree.check (CertificateBank.known 13 lookup anchor) readAt (PointerBits.gap getWord) selectLow 937 16 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 937 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 13 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN937Differ_Second.Propagated937

namespace TargetSums.KardashevN937Differ_Second.FixedPalette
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

end TargetSums.KardashevN937Differ_Second.FixedPalette

open TargetSums.KardashevN937Differ_Second.FixedPalette in
theorem TargetSums.prime_937_differ_234_327_second_334 : TargetSums.prime_937_differ_234_327_second_334.Statement := by
  intro f different atThird
  apply Classical.byContradiction
  intro absent
  obtain ⟨k,cover⟩ := pair (f 234) (f 327) different
  have s0 := start 937 f (f 234) (f 327) k
  have s1 := step (x:=234) 0 s0 (by decide) (by decide) (by decide +kernel) rfl
  have s2 := step (x:=327) 1 s1 (by decide) (by decide) (by decide +kernel) rfl
  have s3 := step (x:=334) 1 s2 (by decide) (by decide) (by decide +kernel) atThird
  exact TargetSums.KardashevN937Differ_Second.Propagated937.excludes (fits absent cover s3)
#print axioms TargetSums.prime_937_differ_234_327_second_334
