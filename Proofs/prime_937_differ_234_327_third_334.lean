import TargetSums.Statements.prime_cases_937_937_by_three_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN937Differ_Third.KernelSearch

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

end TargetSums.KardashevN937Differ_Third.KernelSearch


namespace TargetSums.KardashevN937Differ_Third.WitnessTree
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

end TargetSums.KardashevN937Differ_Third.WitnessTree

namespace TargetSums.KardashevN937Differ_Third.StreamMasks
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

end TargetSums.KardashevN937Differ_Third.StreamMasks
namespace TargetSums.KardashevN937Differ_Third.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN937Differ_Third.StreamProof

namespace TargetSums.KardashevN937Differ_Third.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN937Differ_Third.StreamBits

namespace TargetSums.KardashevN937Differ_Third.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN937Differ_Third.PointerBits

namespace TargetSums.KardashevN937Differ_Third.PersistentBoard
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

end TargetSums.KardashevN937Differ_Third.PersistentBoard

namespace TargetSums.KardashevN937Differ_Third.FastBoard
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
end TargetSums.KardashevN937Differ_Third.FastBoard

namespace TargetSums.KardashevN937Differ_Third.FastTree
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
end TargetSums.KardashevN937Differ_Third.FastTree

namespace TargetSums.KardashevN937Differ_Third.CertificateBank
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
end TargetSums.KardashevN937Differ_Third.CertificateBank
namespace TargetSums.KardashevN937Differ_Third.Propagated937
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1d675c71762961c99b766b8a5f691cf876713176ba1ae537a6036da9491d356e2153675ac4ca3776e04e8a5baea304e222a66640dd02daf7852aea1d560d5e3ce26a45507d67b7e6b46d4ce578e27d7709b81681e8f90972deaec288c5f14e72e88efea6b9a995e00e0b540c47db351de74c52cd2badf71d8eb5849fd62cf8f690e28f6a9688555b71f8cb67c57dfe096b8bd1bb664d150960ff8e46a9f9ee7774927285818fca0a13e92f4e461697585b7d6eaf26c0a7a78ca787c9e94e8d7cbef78933abfd3fa6d0ee6f9499ac47840f0e58c2da194124f1231bdb6b4d4a60de824d34f2532f034d88bb1187e0dc1df603b2e258aab28094d651cb41718fb24a462be2eca3debfa9979a25c2559fc6e26f1fda6333346808c1602ce017e829c96bce02f8001bd99d9d2f4d5475463596620402e88e87b1ae7b9fedc7befc77845d29f52768ea18c981f643f5eca0e118516ce95e7bd53de480d85f19978f0618dab80925be29af5c09b7320a9c7ea12d8cee69e6fa7ccc77a96a4ef1736227cc12bbe16889566cef3dc00505033fa712343f02e715be545299eafb154278b12043410e8156369e2dc1e86925414a4941111245ec7304db9d3ad79ed4e019855ddec9809797d38e83cc5453746bc6693510b626b1bb75d466c77e489375441e042d85e43b5bdb8f1458d20ab012285d025743d683f4743cb44ae5c8178fed4c958fa48328b2a0e30b1b2cb93e274b0020a9d755ea1ca280970d2755c1a7f5076e4aa9c0a62024269e5233465cd513686d72344b164840b460e07285ff1e82f0c72b066c192387702fe46001d51c29566ab7da3864c3a04d83552355549ab8da0396a2f8866340777ba55f8eea31f37d1b2569f09aa038fb74277c32dbf79977cb411b50d2cd17d8ea27acea3cf5a1db632856820bcd954f3f8697b748a10fb84af3855845b66be9a777a0d6bdb394f90de4ec30398b8624ec6ab397c233c6ef61d1736f5fb86aa24d1b5c3238aac9af978705fb9b9a5ccc8b0ad7d720dfea5984b9468d21fb9c7a9eadbbec447d28d323637ae105ade64f00cc60ef364918a1bfcc5c64b2e5be4c65a7168992a59d65cf04fcf922c055a146ae50711d0014a741d490a34405dc0dd2e760057097e58e714f459a10aac35cb188850c4178dbcc4d1f045cfd083e0ecad05ad363831a7cb02e27307d7486c0849819418a9296419446444ad61288317f27c770bc1591dbe4575294adb85e7c34d51aa80a2e98b7657aa2df2552678e09b2ce60b3d3cd03a6cd3d1b5154bb53868d1cfabc9839aa7635738432c262a4dac822bb916d7aa946b22b21777e9a42297c379975161e1e6da10e8cd8a0f7940b3b8906f9c5b90c5c55295904e48559ab71004c1c2885c745ff258e6d1109d6c87101bb479ce0f4acb48302be725cc07060a890063b5482c9b0a64244a4f840cda98b775a8654e372b2c8cfb31b42e8673e5829d737b064c08515aa3215d9a35ed96876d9a2e0e0288f710c44a04d5630f06c5b7f8e5420866e9cd2ac2f9c40629c622070990f836a37494f2a339b319981cda4b4532068995b620d238c31330e168e4215cc0b80518708e0b73ca5b26024ac7d94830c2c34e372c04c1f726c64964cc138803dc6483000291c0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%941))) % 1024
private def bank0:Array Nat:=#[0xe033226cb40cab9aa772196b149cb626156503223ddda7d228c2571d3c5c6b873508c9d1d701c920404e725f46b1974b03af4e4660ae03bb1f182659e09e92519ac22354733c71a44a880667504f201135ac924db9bb025f52b601a4ff10cdf8496668e48ceb11f47e56510129b5b009391f87982d4599324040203190a88086acfe32de8c74f416261e226fb83f4283933439a516a23756323fe6cc332148c11693a0d1c3328206d6e245440b664501a2240c8a6d6453ad75cd2850c5b41936d0ab2215b479254449e66c15904cf03cd6c44490608bbf537d04db4303494e26790e46b45c22fc295fd93922dd2dbb3e9c7a8db4675f15ca20b2daaeaae1915e,0xa015a874208839baa7928020624a904a248283c870052a39c02aa0cca79c9255191def0191e81df62995ad6315f25278a55a5e495c8b46bde72ae906bb416ae76ab72196aab8d19c255634042a074907191a8d700d185057451234c9e87268c14063a0143c88b21248624934088666c5327e64149024e8fcca68d4342081243cca465484334fccaae7113e858742d80e56819247c87db2dc30651114929575262201a80ee88b6b89cfab9799b460e249666bb10a5e3058388a665cfa73680aa8004bc3648c32ae4d5a79b156a868c5739cd1ca444324289428808a1aac0c9b3ff3398619b9889567338969e1cb6684936951520cc01bf00f969633270ee7746c,0x730b2ff63c3bd7939e5b913be670273b48e922713240032bce9b4c7fc1901018248098b3a4035f43011a1d0c18c8549285536ce7498f007196c156aa6f2d5c83532012f992013a3a520afc90913403b71f03809b446a526c0cd201ca5c324a325e39cae24cee005bf20e5580add6839c78ce039a74defcab4762690844edc6c58e5b21d2c06dc77e418b0c80001924d70592507206320b421029cea856d75246f4d6d40139719558e492388e390066a4ed8ce29b7d0ee26f964997266b24b80cccba5ce7ee451004920a15ca21e4ec1ae2d45289ff11ae8835ca55b88c9ff3e8671c836a2024e2420280d2890a4b3c85e390cb601474a8e4b8a491d39072478d,0xadd5f1d5848d8b7939efbfe473899d16cb108a92d63ba52ce25d26c484a66746113374ce6c0b524c261492198a2011909273b802afcdcf8ef0346ef901c333099b6a98e72b1b64f22d0a81c91c5332e80a245500ff5226f8206076e627f6197690d84c93cf5106ccc323e0f897864ca3b34f82a8ae9744069a5a008c5a3005244605dd85509dc0ac9202715350aad8469e5e4e3726cf1666d18ae92c3c451b8c766518c20e39a9f97f4949a4d64a4e6a5b5c1252a1b70fc025cc7977e752c12532f1b2004300167f48254e9212bd3e83a41c937469bcfa019a4d2492668d7e32ccb5e16d24d06b9f4c91406dce202512e4914d86ccad5d28a5d03e1449b188cc,0x18925a81ba23c2b5ce3107463233cc94954913a600119762bc293704a11ef1b19c5f162806a331313ca8e470af449c9b15013db9640608333238179e01955372911f7047f2c07bf44d3752a86fd545b523a2068d4289a32e1245c2fe00992702ce9d5c5386255984101c63714e292e98a5d373391168cab702808e95a2781909e722f4d273dfa6b9990f1a54052a6e4f09b0a310aad5318755a8ad885b0e124cb7f6c706270ca8ca1e70c75116a8b038339fd2a37a19448c35b61c5a571e5c923ca29f3345d3338735b106e788886655513461122284338e6399264f69329a019743a269452a2011137a6b2f743600d1e9c8294945c9268ea2210a2ba14490b8,0xa28b4a90c84d266755eda9c02acc864649268a1c4f2929928c72486d27c0ea93248ca4d2517af051a3a59cbb722f1868b8ce8dca8c7ae05401011f0c72a954e45688d2442156c67939aa0e714d8996e10ce383c075991109202004e73a1ce010196ce949dd9a9b1ab2a1c98d254c900a6dab0e6ebfb58d5218347375b8c945c71c8c49aa2e26323310aaa412c16b92004847604fbc9a8971315d89d66e3cd32e24056ccdcb60e4dd079ae8c1462a6262c0c65bf1c2635ef4b86fd946244ce736c5e28e1ab86ef1da23924807018ff8c00a4806f5d691ab66501010ba00808081f83949d4076c75c5b402247a03a481284911e5c70d084884e2b89207cb0075b3,0x2451910cce35b0cd19500886a7a09940a609b084bb739cad4da03ea530ea7732c05a32adb6b0c91224957095b4bcadd6733062d2ce3ed5609008b2596a4185b4e53609a86fcfe5b3c822695948a6bb98622b86d2b00b9da6772fc169d9915393af0170942c136624124b8d6004bd5b2a137cf56ca98009158b326eb203775eb486416073134e82565e52b536063cc07b55f968922a1360557cfa69b60426d6a02077abfc814b86a544a2a452c04161536dbe6eca9550138870f2921c9ce48ccbd8a1c06e207740aaa6c021d489067a43918924200884232d99895a480501b190b0720c540df403a9ea4908fde1d80b60510edae41b8ca45dedfb55471c79c324,0x20401845009904828d3ec0a2e96838896ac017a6c9290a67d015d2d7bd13653204b8445fb74808c8521f9c42f676b1038e33ee22da0c22b7536229946bb1921782d26ce4ccf851342b528be2e656bd0321ab4512073c5b99cf3fa60ea41510f40a7c29578a2e667a22f7b882d4fb4dc4077ac646706ae3f0f248a73d94dc18216ca7d1c954b481f2ca96898234be04403e495efadb9aa56c323e5da64e673802264d380b965564c379bc8c4075106ccba5bbb80e1590ce9b0648ee30c0e8981d104b9d36b9809248549ccdb535d60890a7a1b40a334916b69496245a396adce2c6ab59996dc23375ad1b005c9de93863890a20116dd78ed164f2e9236aee760b,0xe14049e87d45290f52601d90d7b93324be7f6b8749b17249510786d170fa90824904e661118c308ed69889b56a4f8d4202992684db2c2e13a382ebd484369b245240803dee17d741b5a4726c46a42ecb1021980cf550233d510d8c86a496df52a326c472d2e8193b1992201d4807ab404a30db2ecd0b6a5298e02287e074d91454cda9579cfad010555a256955828a66d596d0ac02065440fa6d35245218ea34d4b6d8a490601221534ad7094dbc5a05a883265c6d0a36769327e05b01ec056eb32537ba446d55159cd6e72066b5cc9e45cb339f2121b14d074968431cd9696c7506486032a100d82c25564c248e6034896c044fb1691d828666cf487d3c9225,0x92e660424d05258c85926df0b9313235b9978a4af471d10321d11b02414a8267951240728580565680609009f0b60a2443de65d45e05b4129dd20933d369b01b2e42c8d34ab6fd67203192d12b248a85d971396ca46e64e429a4ce70cf4d0b696c1924a43e434ab5b92c779bd5a1c0c8a49d6b00a0a6ea3c144939c54742fd5accb9c0608d5b51068b81a4e60a9d192d94dac7364cd0b2cf66286f31c274900689b53956cf401eb5aa518488c5c5252a55daaa8c22b5b5969e2d4525026b69154c1f1ac390fee56648ab4739f36726d824a20e0180024d519324e57602011455440924058640a027bd05a88993a862a435a6c99bc4294ab64c915603363e0a20,0xad924ae5bdd2c1d20049241224ca5fb84e9d60a27d5b3a1208c825d3d2419678241b0186a19009c1639d3830b601a80fd1a900f952a7cb48b949066d904c100cc0ca6490184d06ed6cc94911335be06db4720217273995bd0c3a060a124815b4e5c90b66b145da643ce155633ad366a2a3039907c01ee09d5526c8f59141401c4013a64455e3bf0713892272ee4a0cd26962f94092e1794529264b859214eec58b7622330b8bfe606c224961da5ad3419da5c1cc41422322cceb490a51971969e65544e15c55a740046b16d0a0da27395a3cceb5bf6b0eb591a5a25c5949e338a484458374d827666c6784db20a65840248d52502ee0ad0ad367155972a9bf23,0x9716c3945da68db9b0e8b62505024dc0e8d855259c489220901678062da360d4c953639940a665d34492978ba9241f463d9dcb8159e4ee7956cf9240f226a35407eb146ed536391422f8e52a4a0181463490100b1fc4d5a0de1808de80a94034d22092546989218cae6c02d4048bc5e096e46524a7b468d9352540498d494920097255cc64b04a324822ee0a515240407ada1e928d9b0dca99250ecc2f52e489b512b0c84fc157aac8140b1134f5a52ca3a2017b6c199b431164955a0f4901e7b8e0e6708588002962482604cb0200891e55884c4373e6e7b29902010a6651001990f858d582ea20c970264896a4a6b2ed224aad4e3afc66a57ca6c88350f53f,0x33a465523924ce466a2c75b9beab9bc1a6c2c022397f8778eece1ad0b433cf9a4a932667eb1492fe59684c17e504d81879b18512b33128b544db1450c00ec5302666804ac2992aca61d0644e73d2955a891ab2fe81eb603f783201a126a0269c09349700f469cd6c1206afc0d4901e65d14895a07369a89d5b49034314901c9ce9a6402a553264d32480e03a480f3e04d320418461386e7239f103e51170cb82a248213c36570b66d7320469902149349baab783741973b58a49d0cbc275b46663b12d1202016a0183921899552912e475253225b281da480c5df80041b4d00bdf6c9490a69207e366403b0321ad3a5ad2c204ac219faeb4e03cc80d8202099,0x26457674fb66a8999493ee6a165e55a38e0133b67b7c9867c619a92379bc0bcc08db88d22a03d1a538c81c8f8161cb18c81dc71e2075b3c4e817316a14492051b692a33770c8c8392641d6325d0486568569031c62156d4f8ff4901ea8f48e21e6c69321b09b491ce9b54e4cbe01365165824b5035519b6b60825492e65c45a47540a896a832480e4dd8d8c2a3272f2aa3b568d29492541d4cb72c67f4a9a78e890e471b061e7ed382e6b0b1486e0896a74b695a4ea6e5b55d2e572e19c61c5250a34fca9a4d24134aab87994b08cd18de67011d9225c0cc9c3569211801f1423632139a04963cb30574a69332d23899b4668945190c83264a693603a6b4f18a,0xb481912806a116ca688e320c19305804238c8312b69ecf515a9172f7c9935a88580eaab6098ffa248b74494bfa0ccbfc64d24640768099a36fc4b333848a4cf46accf9363e26c454647ce74985ad1af6b046a4df465fe459d066085a892e64579ddd11d268db98a2ead9824a9260bfc00f2dfa2ec48312f69c12156c557884ac351a8a9ac1ad7577c462041b0d4a3c01d42adf8ecdc4d9c8cedc1ad62b558eb871ad98092a670c6b36ac728892638e0ed1cad9b870e38e3cc3c5b8678ad24dcde1b8e3d8136cd6daa2075b02397371c683b0e7a2c18e252e8624dc5d19e81a9c826c1a32d243104bf8b35b16884526b6192d188c0c0d9f516d0394d82864accd,0xecab3099099e119ca496b1277d5538698558fccecd1b70785e16ab076535379151467dd2a785137a449063719b25580289129c16b624136ed01ff21d831c79253e19e8a2de69f07c305a5254447c2dc1555cd8cf7d3d6b0400e3e440bfa2249c4dc4563cb2a2a589e19979d5b2174a23449892413322622f703640eb584c32e7b7a882f625c531c9165c449330198215ca4a06aacf05b4f210c8592780445747320e00a4a0b68dabbfa75270ec02fe7936022426cb9c10663445114c48c807d2c0e015bad04f491a20e49571a241ab6a25d92fa79b3aa0d864909924490192c09e849f52a6d07a1c28f3754d261304cac8ab241952558d1801461910150fd032]
private def bank1:Array Nat:=#[0x3d525d100c0e8313e6c9bb6aa3df65af1c40b364da7a9b24342ba4a432ba0c29a464baeef2559e85d103b483a182b515710c8f35359c3813592e666fec6bd279f47670bfda525b8a482329379cfa8013741968f44d1846a20708b9e6a0cb45b03a4b568bc2ac52334870f0d6715c62b491680a4814dae53461ae594997214cc8188bb1d910de080aea8a9e64d62eebd5273ea0844db4c08efe65ceacad0090bd2474ba1b5556b932e6921b0ae38fa26d067027b6266625167d1038224c7c0a5326cb2d2480c65bf101998b4413133315f2f4944045f4296b55819e8ca5914331fa35ab2235a245dfb29acc0cb6ada4ac6754a351d9e895905c73e124190bb246,0xa0c9ed4077625513743a0cb885220e194e8d6b4f4b9a01d210cb8004b72195c046d7db8b405feea48589295c24158da441e661f5b601248c2741ec9e199b47491a2c32666d25d20cb627a48d090d44ba8ce00ee4f4c652e9af569b6f936e6018aee96f0ecb02d2495e2f93d6f8b94f6ca4a645b2c8bde02851158dcc2927c7fc8647f90247ce1384556ae12400dc690d02b63a8db380e6676c1c95d8153580aa020d76eced40a92d4d24461e8195a56de8978c92440c3399c05ab1898bd08defd0240f7f28b1d31cb8575cad017018c8520d36a990672cb309217bac42024675b4c5443d622d85892187ab5acd8ca0faa1c83055d9a004cb0137124dc1692411,0x7e8b0461188bdce09a48122fd20c0ad1068dde50e4668c9fc88a3251febfe5d8c0837c5382e8c899065831e8d1d5aad98d92e8adc22cf321c2c8490d39406646cf00999364d888976eb4232d4815cdc7d44e49b7cd6ef41cf774bdac87c3224ad12ea4ae94964cf9ccae95aa0d2cd1e5341826437dac9203a33a873819065ceb0e9d36d12ce8cbdf22047a4b041880865604325e6adac251b0224c2d62ec892ce4d3cba632d01560c64c6013920389390c8da0e46499612f9e649c53692438e4922bc64dccc8a1b85abc9c1cea49a0bba4a5b346fb83510d744c585984b51a1912082865d19ba920d46750447f249852cf119eb671acfa9033aa7c48efda385e,0xe84f883504261973a12120480224803a8d68d0adab34e8955c4a560f64c936fde4a3e97b14090fa65286580c9b582a40b0ad6a58522903374ba9b311364db05294ccf59772ea25a41054a7a4b8125ca7912405378f6e10a632df01a40011b1a42d9244a72524520ada371ad1c789138d131497a371a6e4bddb224bd145e7a6444532e7514203c56840695322120adba66b5525a380478dc564320130041c65ce12402378071974b7aca809382d890929f27b8ed232e778be15a32d6347c5d92f73990fcff24b807c9f835428c8089274c1f19706e38ed57838045bd1e31373d77e7b3d73d5b7449020f9a40d58958c1d8c976898245630c74e70d191d1e79c92,0xc1000000a41e85b2cd6e7a2bcb830ad230549636e733ca2d1cbaa5444d6de8abb9ab50dcd9e8a515d4a24a3cd6e1d44a5d17020c263e45d2e0fe6924baf012518b8d1bfd2655249b94de15063caab46700645601b4f11aad24a88378c089200d0b105b00a2b0e90428808670857cbdd428f18acd2ba73e4e5a956c83705ab8eae9b29ef41a6cccda2f7656aba1f36a5d9ce6515c0437e0287c0b6a37b05f8f935707466c05251244ca503effc0751174f929b968fdcb9cc8496c9c0f55aac69b2887159bcc8c894a65cf279262cfa265]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x615cb0ae14419ab7355b9688300556722b413fa09f8e455722a290d96d94b6c9521a01554a78a673a339c94f102b5423e211f0056a40aa80000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0x96f089c87cc773f36ac55dac58304a6b429e328e2c001f9b1a190eb70063 >>> (16*(i%32))) % 65536
private def key (i:Nat):Nat:=
  let j:=i/32
  (0x6b37b4e517b58941c83 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (child (root 937) 234 0) 327 1) 334 2
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 937 1024 20 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 15 p 5 0 15
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 937 20 (start i) (anchor i)=true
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
private theorem catalog:CertificateBank.All C 15 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 15 lookup anchor) readAt (PointerBits.gap getWord) selectLow 937 20 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 937 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 15 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN937Differ_Third.Propagated937

namespace TargetSums.KardashevN937Differ_Third.FixedPalette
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

end TargetSums.KardashevN937Differ_Third.FixedPalette

open TargetSums.KardashevN937Differ_Third.FixedPalette in
theorem TargetSums.prime_937_differ_234_327_third_334 : TargetSums.prime_937_differ_234_327_third_334.Statement := by
  intro f different outsideFirst outsideSecond
  apply Classical.byContradiction
  intro absent
  let k := f 334
  have cover := triple (f 234) (f 327) k different outsideFirst outsideSecond
  have s0 := start 937 f (f 234) (f 327) k
  have s1 := step (x:=234) 0 s0 (by decide) (by decide) (by decide +kernel) rfl
  have s2 := step (x:=327) 1 s1 (by decide) (by decide) (by decide +kernel) rfl
  have s3 := step (x:=334) 2 s2 (by decide) (by decide) (by decide +kernel) rfl
  exact TargetSums.KardashevN937Differ_Third.Propagated937.excludes (fits absent cover s3)
#print axioms TargetSums.prime_937_differ_234_327_third_334
