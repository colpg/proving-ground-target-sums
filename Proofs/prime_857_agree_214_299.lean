import TargetSums.Statements.prime_cases_853_857_by_two_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN857Agree.KernelSearch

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

end TargetSums.KardashevN857Agree.KernelSearch


namespace TargetSums.KardashevN857Agree.WitnessTree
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

end TargetSums.KardashevN857Agree.WitnessTree

namespace TargetSums.KardashevN857Agree.StreamMasks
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

end TargetSums.KardashevN857Agree.StreamMasks
namespace TargetSums.KardashevN857Agree.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN857Agree.StreamProof

namespace TargetSums.KardashevN857Agree.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN857Agree.StreamBits

namespace TargetSums.KardashevN857Agree.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN857Agree.PointerBits

namespace TargetSums.KardashevN857Agree.PersistentBoard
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

end TargetSums.KardashevN857Agree.PersistentBoard

namespace TargetSums.KardashevN857Agree.FastBoard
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
end TargetSums.KardashevN857Agree.FastBoard

namespace TargetSums.KardashevN857Agree.FastTree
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
end TargetSums.KardashevN857Agree.FastTree

namespace TargetSums.KardashevN857Agree.CertificateBank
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
end TargetSums.KardashevN857Agree.CertificateBank
namespace TargetSums.KardashevN857Agree.Propagated857
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1ad6ba246bf17894cd6c29bc63308995f338346c573a7104c6544cc4dc89d275831233d4e0d41f6c84d5d237a74d4415d6c6a1751441cc8ab3761d8a3474a1ea5857fc4d403417b53ed90da49081bb6cec913a745d5538e201a78fa3559e41a5075d95c6c2f8619051add109c5cce0e2b07f3789687a6e8a73ad20c44a43a7ac8758aae60074c515c5054b344a85f2465424db68930dd5992a8e086916f1156d0b8b2a2f13c249d5225da095525c8e69480ae2a7eb83ec64359bf67da541e619458976118659f6c73560c01b865b76466a51d11b79f210cbb71847cd35083d332b6cd202c037e3e25ef687e329bcbf8a816cef40d24523140c4aaeb0ec6e7b027221ca58e87abddf606781d5abc569957571509255304b34a152a7455f57991ec7544f89382db6e0c253380e2ac568a692d57a3cb608a07a4ab66f65f45b546d50f2e74eb2e3c8c014142e9096859da9748e135dcf682aaa556059750d8eae7a54f480ee5b8d37a8139ae4573f2a2194e935d3b7008e682bb698b14205998b03948fe6285e766a44672565c677ded1c74ebd5cca0c4d9071d38693d6e1fe649c29ac84520904491fb7da27ce67112bd2f00971da8122c4cd4b3d44118410a4d0e62b85bb39d020664b04e3383058fc9f26254bdf08881008cde69c18c302428ac6005d2fcf1dbd04a2d2aa614eff3191b0349b4af27bb32b0f1991be577b4690a280225f972efa592d3a22f0ac31f7830b608ed9e5691db596b223c58cca6b2f578335c90350cdb49b115341e1323634dd5858402aa1cd19e95f93f5ead8921bab227354a003e59d93d940b98fb71c48347e2566dce4c30e486ab47356d4a29e45930925628da41142de2e08d218225ba4ee1adc636f9a49818845df5d541a6da69441f12e846d3d32b32bf8f6f58c4be0573f1440bba86d099c9a19de9ddaaa61704904a853445e2c63dc2c82f37aaca5558b581ab597b5343b4d8ec13ba284a5a123d6a98110cb98f3b91364e056a84e84e88dae8b0163023f45da8f2419ad03a8c9361d24f1fd7048323d1e68666af00869ec32c810424e5169cf98ce2c109e94f073fde562e4117d2e768a1a96fe4689ac9b2a662561a27f7e2f9b4aefc7b0a3b168d622232f2e0c90236b10076357503f86de84fad76e6727fd9c64d8e70c7d9b0c221472526442468c44e2d4825ab806268d877d0199a1f011531afaf42f73e0286c721dd6a56f12743b142bcd8a42d2b4d4b4c04a83846a842cf24d45539c8c2bf0117323b3cc8745fc2091d99407b080f391ce3849dc19e49012d282fd267299567ebe2eec25678872d4070f8d03e79ed69c59b6347c3047190e8b8b25918586061ef4c2f3cf46b7716ed082a28eb3d2e82a9cf11508bc032231dfb47006039cd271e34b2fcca27dbb566cb30e0f6d56687b1c28a961857baf21a96d0a6b2a04f022b217e805731e2bee7c5970db507aa2584bc56cac4efc80047867bc307960d6b3b8039e8785a8021dc0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%859))) % 1024
private def bank0:Array Nat:=#[0x349b89895655d5ad67b249574c890409c0b4c68db6b860c5924b459ae45ad8584934d88cc9dac4d526c512acc79e356c992240ced805256f82c30452b66892934c3512ea7c71eb6808cd923b924604016035a04a3a8b038086264d0b20fbf4f444a46289161f339629bc8219646cd600daeda84ee5a82fb959ea030f47ca42664b131f81fa44db3ba235bb57ef2e74532402030aace5e3537d480404126930c82648492b0922f2a97da3ab4920212154592d9789b92b73bd9264d70f35d8115c4c26c08b56583eb6272ee5e472687d4943eae49587774c0269cae07c3d04b7d3e5204ab90f1e720a08cddba2a85a5c76e0150d3a57aaab7a0f0f54e9ac4e70c2,0xe490184e6a05d6cc4d137a99af13c96bb2d38654475deaccc49025a406e02ee45ab4aa925bcb3d4394671811ed31377591a07e9b600e73a3d3a03e9b1887c9214d363e60d26393221ad2592642b8ca1b34b0024d7d6cae49a69927885124ccc9a7d68d84dc5b4f79d8a87ccd6007f482c8deef77a381db00411e0ec5da430137f8f9bf0796863d5dcbb8b6ef6024899038903ead1f2186b3dd36ed45c706e8d5484c358007da45dd9e0bd5c989389c0f090ca705491ea56088fcd0c86484ae41562832c9999ac1459b2c89cb349a4be0326ce529d4752b65705ba8f24c99cbba6807bb8bd413ca493e05bb5629819cba76a92832bea6fb516b32687a3d65a31c,0xdd1d20c58dc4dbec1b1f2fc944046588124d2873053156b5ece76ddd9bcb5dc947026dda343512586df80cb6fe28eb5ff49882e9a5176a004d4b93314857ab7567377bbba3e75e4c93cc6a3cbd67f90cf4bcd2c45e2db49153aab8bce35520ff77023d9714dde002d15b96ca5a775455ee01a49dd4d8ec823cbb08516e09e09ba2b10924080f06bb750fad48f6ad6a2d3b5ad1ad38450c0e9a8a149018354c8e32ce2499645c7668a6f44864c57e4979e1451ad43e8865a53646a3560272cf5901364c86a2e0c0cb887c8bbb06f5238dd6cb2669ee747055a9c7ae5a109a035334945c6117c72a6eb26e3705df93ab68580efd786e9126f944c35997026619ed,0x509d1bb96a481c6036c74591315a2d4902261b613e644009c09c22843e4526f290a37038c063ecb12e6008a6cba494a20308c696603039fca4209376615db1ad8be3b5ffc3260177787ad3d308cb529e65c996904d2496198ad692c78a10099aac4db94c6ea5469f334056738a20699d19c0d2d804ea4196194cad047e93495f189b1eb1235a05eb7e004553cb400da0ad0640d8fec48c4d58b6c5f23afb7b89240ad1490a047493689201e5808b0ab672a0b3a3bd681732cb22da7d0d0c339615bccb1f366ac175122822728109b8e9a21a190e701011bc76911362cb64d6df0365a6589227ab1f96e13c601d42d1f1849fccabcda1f6b43234ea6012577451,0xd37033f9969b3e02c5413e3dad054672875361cc9b8653cc122792a8692008a0404bb341b95601335259d3c40e024d9f4f04d8282f4ce4ef16d54451185222ae734f0991d964fc436c6e4913419ad3ed098d5230ac146402524072a325117bc4c1278815f1023e90d7d2490cfcd8e3aa2f2033bd81015ab304509b0b051081a024e33329a1976be8f51fcb4390d849c813cc312109354cb378252428122ccc1adcc810ced7a165158b7dac1a486907df34ce25784627d4336c8f4932acd5991df14e13195a423d48cac90d95655491d2f1b28e97840a943ea41c15ae391b71d18d2601dc2e580503c9c3ec00fd5c9278008439122409d46a40d9393155a8ac92,0x7c32c02d7ab4ba92767db61248cb556c986076a988ad1924a990631c69532126d5146643d1b0f96ac9e672c80c8e402b68d65d1c09a40b53d6a41c821f8c9b219112b2f49047f279dd88028092890265af5bb4fa574986ea242a1684c021b00df6bb83c1f4da6804a8dfd6caaddc06b1def321e08e2d3e07f47b8e42130fa48f3524a8794d8ec5a0a0e6a27641cc991ff77699698a1464bedfec70fadb0749068d1a2865139b3e2180fa48199724132f3e4c1dd92bf0e248f41ce81b724938c539e9014c3e321c45b089fcba110843e9026738e64413a288da022675d302f460496599cb23655aea0b40c0f6659c0302661aad7a83756434a27c3da1497865bc,0xd2586a18a8229734e193d1e9d1adcab534481c16b8e5198d680b3386b949a8a97159de31b152931bdd0668778b9b0a88243495ede78cd36c61b41d7203152692a4961a6a61f70b692b670494a69b75c2e928cd69070f970607bc848d9285ba2f03db3da6ccdecb7252154490ad011acfd34dacc2756e86b40587eb9b6d21adef070b686b42a49134cd6a24b64067b4a5fd45863358ad068d7c99c9653e9584a2dcc8e9203c350d9689a2e37afb0d3675deed75b50148e3adb8b4dcc950f379089ab22797240a4056531902c27234d82b18495ce3790cb6c780e5d858b6b1d372612f66aa22f2fd219c2f702b48fa4901481c4467aea889201936d9aa932cb7c4,0x1d5da6e0315a48c9f3c679b66b211634232050a1c8c6632136e42a954533ca0996174ec02670c33340cc4400a32896c63855db46d82edecfe1892750059927b46da85aa2fb8c4ecc5f3bca2c32480f862b1a6b625904920ed25633f6ab19b532daac046561840d5139920849a5c9b69186a66cd638524cf36d7d23c35eb5a69a76ae3146713b2c84b1996164a4a599d42d3c9a98d4292d41209a2a4892a03013511526d262ba41c3846cfb1b0a23e996bd9744d1db9b4d362d650656b02c6e648109c9205f03a14c73a1b4f63ba900f0e24aaa705b8936c98008640e70c0493850929d59b486cab74a866d3b409a50385b48d4ab00c83ca08c67d751053721db,0x47eb0f733200557790ac8099d138dc60a90ca6f4703924dc9c3c7542467a789b17370a9a1c903925b279f75df974ba89452fb830045d7c008923ac68487aab57a350c8a348ba490f1154b367291a9218cee92b88a627c6884b65624967274657e4d80f4dd08948466ab46179af6d26040124128079eba5f9cc19f7a98bc6d180a565a48513032e2b30621b216d211aa4697ae6dae48d2303c06e4d819a60c980a6d86048b65b4f0149b3cc0c682846a56869d005fc0da6c4578921636ed8dcd4370c5b1acf9641259ba4d7c93ecd4fbc1332cb2a963557796b5124d52b69063550e03b041647d396a23de69bd6856927274082028c8562b1c85855993658fc06,0x724560e8be35524f48bb963c2325d6e20f3668c25140400a130c9fc1160c2251d360602412bf291303822ea69124307558e1119b313480264d190a92be0cc2448eec69d4794d8ee7aab6b17632f71d1e0b05e2b3a0315e49c609b9405d990eacca1a46b9cce5580cc0494ed7ae898706dc30672ec2d49614f5ad26d6174bd19a015d0c8c00440c012dd248d3ac0199bd7640e6d4a855a69e34c472e14c46f649d4986bc39e3f28c231915225b0c94ab286429960d62a4847382482ac8665810b6d359afab9a79ed3986a5e6c8e388588c92d403d58922381aa93c9c592c1279193fafd58002658eb8e92399281100b54d50724952ceae40256c452476e46a2f2,0xacba64d64534fa92a4181cac866341cb8d5e84558bacb6c250afd21b42d673660c528c1295b1b066d2aa25015e19052f599031a02d8649bbdb036a4bc0674c3c8ea01cb832cc884f49ce6e97934ec45264164900d900cc60864901385f8aaadd05ba0b1b51a8910cab2975ec49319326c76ab152d9440132802c423122ad6aa46506a084016231932610770805039488dea410c1b19885748cec9b07639ed8ad04cf00995b000264356767c50132c7669a334d4461d1dccb601ee48c6d80184442288226124802d5b4d6a2106d6601c6924b65aa70398cd69e41da739cd0cb4dcf2ea4de8abf65a60112c4854ec6d10d1008659ec08c5660a6b6d126ed25cdcd,0x8a25a9916e2783948569c5242b0c70a603689122f492a4dc0d2355a73e8d329b385562ac1752b7ba0502bbbe0a476a9893262f4c837292ab578649c40492341843a321801c7998d2118e417e80aa9e0b8cae337b717e2576bb307120c02643618ec04cc63734f34464ad655d0029383a81a6f3d3cea23eb6b1b2cb88060ca48052b270af4e15cacbb1dd3656fe6d887580e5a76c45ae0cc2bbc9250f26cc6c62f44ad57180c870cae11697a923200cf1458f0093406c9b3b45e09c3351350cb37a169e4999cb0f99a45aab5ea3203b326e80afa263f850921480c011e0ba2d52d25287c3be3b5b32563c5827e3fd20dd158d9a63221fcb1fae74dc68f8849745,0xb6ce0920d269193704db2670426269e72312533c1614520324d199a35a664d2a4ad24aa202ac7865ba79346890e249582314723a4ac8be0a1a8ba412c7226d214f02024146b1749ba481f57ac648230078e448c8a3401245199b1cb9c67219561d17c38bbea54d6c6cc9be3263499379cce299c27a35511922d6ac8d1914993448d229101b34651a26891375376a83b4acb44e32c9b4f1da11a092723e6c488bbd6c7649f1911b1de9603c51a11aa49104db44080828129343609492d456892dbd0b5148491add4381697e609c36fe88853991748c304391b2d850929c8586f35525932fe3004322636c3b262646acc8927a882388c8120c8ea91ea64a3c2c05,0x7f93377acb2d971e1999f0c02ad2665ac09c4f34426cfc45cc30ccb15a6d86d32493d1204bdb7c01b1273abb17dcb2c1f2706a46ab196274f65a4a3bf518a05b49b9bb8cc519460645690d24885ba3abf24a311b126331829224442271aab646a6885339caf0086539269808891453435132d33db3c618313de486a96c11246a2871c545d5d6e223522f3329a9b4b292a5aca950c5aa482073a94034aada5092e1adb7e44446b49b7ae59f66f0443e920840e7046d5ac2492322147a0c92340cac885110a977771601ee28b295864eb623465a28a482c67551a8c391125aa61bbcb60b2f4d33b92c1b0b35525a889d25d5b9df8de50aa18ade0237ad21acd864,0x851496a4c24917edf4caa86adaa185e0207d31a68b59d027b600a497590d69208ba896efa65c24b0925db4d59ead1a0c32cf7383aaacf532c603b4671b227863419111aea48060593032f88d21687d906bed532a8c1f4935186d8cf6d22dc188ccbed379fa6c0e343e73b630556425aac08a524d44d532acc09b080d2242f801b10d2376f6b63aa42b030d8db1a6411f806926aa24020080a1456cb1f737026e1c6a35afc1418f904e240a4d9049261b868027200b62ea49d56864c3056b2d244428ad634b141619ef94dc5656d92069bc6e2684b0c6e7555536065990d175a386f55240019540620672c5873652a6d9b71a9287494159aa96190048756a2c34,0x8ccb78612f8c82196c226c51692929d4b3855c2bb4192d51144c026496cbc4956999adcb9214437c9206dbed4ccd6a0e92410008335207c2f40d44179dddc69c672492036d87b2b10b4cea89405c865a6f6d800bc22d05a62053fb4f08953b4060f26e36ced6a34be428945d031e668f24b050ec3c2fd789cc5d88c18fe511b8d5ae864016b821744e4187c26d21f0a4969d4889185bb525da065ec03b6a0f2a060b1c27a6f67e4cc8040932eed97814eb0f26e064d8480677acd86093c10e0ac315aef4c9c27363948913cbb3d5a426098e3d1d29e86632d36be4d34d198e50d5e4db11a66a019666a19c185253286a63d17e128890371b12ea4881598432ff]
private def bank1:Array Nat:=#[0x29edf29b543e5ea9086422156a800b3861b080d35a820721598398a61a0f32b549b5aacf884c83e7dd856db8cc48c0b49b9c664c2f4c776aab06b0556dc32806b71b265b274339ccb490d5a803021b07ad8c1c9b70c7139bf0c24b520500419968033228b91a79d1769d0dcc0b8653385c0c8b17aa749010920c88015ce2b55c3b922237ab31bd10567618e910061244126e9435932fc0745d4282d205135cc8eaa968cb8d43a1f6654204268d892c59a7918c8b51c0b6799a41249310c24b0c4be30fb5999f1ec42e604030444b490bc92492ec63c32bd8d3124a3372caadea90602e92a64f20a3295ba892b4dcf0cc0ebe6d47762201f7da6cc0a35a114900,0x46937691dd0381ace788948703681218e1ca6c9a4c8918147b6d511527255ded9eccc393b6789269462277923f5b678632c51c197de1765891f2225ba64075d374ac4de0894492b19966325255576d694521d0780601d88699dc5a92249de6965eb8b6bc38fc6e8efb52c57c56b7b1326ac8101600924c0be0036c5bc0cb2a4490024952c38e13b619689dcc656adc0925929c4048d194c955168e559088280115b7e491164105851104c9d44d68c145a0d1aced004823213e9b4199dd4f0d3c5b44d14460b8f6cf8e2da9250cca0252054a4660881624d20482a2a29d2504970741da889a69320e982b6b3cad1c3a2465cd45a6042a33048b693a4917864bab,0x246a5ab401569dd18249054b403b081d4920cd6085d17e869c01289cd4928540134643c97f5b4ea7e034db14f27fa89739e26c08d488e1623a4b530bd6a86b694f44eeb814575222690c9989663b5c3231d8810c0e2913cb6264d26d48a8caccc233207d998b81e97c5aa21d4aeb920d236098693a43574374343b49474970cc7f26c5a8bb27e34f642a746752dba2fe660fd36e126c9a1fea5605b4792c201817e90496eb75b1b9aea642d2cf5a038cb0c92272519235f94abd648c7213007a5ae949444562e6019200e207440afdae03a80c6d327942197af05065da2489b6920e39ba1a51bc122824dd2b071c1fe6958241480caeaf015062292400e8de64,0x49da32db7148b5a3429bd6536bd6381638323313265a49876924a883332e8741e1d20a4241441c14b3893601836cc9230e405500406834b81da8b566b7e4834fca73c8593e1f04ca1349240a664500e08316aaefa7d656c84db50d4183b6a2b5380d1c19022a4abd4930cfad626d5ad5859acd5bc0ccd40b9b64c51441350d038bf28249ae78e5d29086a8fa034e491aa85bb1dcca521dc4736bf690a963d8e4c49899712abd0f14a3a985b8fea64e6488d245127ea6a25616e51a8a5c9b7596b6301adacc19a9aa9749a8cab33188e98e3e30b756bd9419a19a33491d9003697c966520856203433286033d1209269be0d3100715149070d3e9c659d4aeaecc,0x6c10cbb2051242c075eb067cd370601b5c25a40d1966495d302865a2f2d1a1935a0e49381c9a8b9966a61493f1296832510981686e4d2528866b4d5528c6e7440d967bd26a434b994c8ea2280133db86da84344e884345e4e524680170e745b0134dab2f9a01e0107233533615ecc144b61643cd09a1253088632e313651460c08cbfe3bd250b114032da31469f56a1d6ed28bd14118c8f0e7e259911e3b83cea39665244da400a0392d6d7b87c8acdc8a3665cc0760816a5146cc82ebb97ba10323a3988c860e49b3270382492389519a168c86376d7b6d11a22acbcf534e920e092010327056a00a5d5635248799e046706448869804cb144d132a9819ab24,0x78a71c9072b613173a8dc052492c69a8053486600be413ccc400a6620815610595218c5bb991c361227ca49387b32b28c814b3e25b0965486ff889ca9940a019d9797c5e9018b4df8e830cd63e2d2404a6ef047be81373463d8440a09a7d36acaf00a30cc85127cf7325968658f9b8fabfd241f881ae8d38a0a8fcc01440133be685afb181e3305cdcf893369195d0d04fe32775991315a8fe3270615493a8fc100e6d06256b13d6cb49294258d117555b0c1258913720191943251a672c6d6898c889d9c1e0e5d536196969d624fb512a0c9e9fe68c795166b1d227326cf896f8636bf78645b626136c64ddb700a0d28eac1e4761d9904f52a4a070b081bb4,0x5761d80020466389323596890266382901bbd2efac4940c5]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  (0x1a381d1c04d40ae60d73049a80d0eea877335000a733d479ea3af51c4991289096b34b5995120a4c8029ca63d631ea894a865bc32dc1294853900ac20000 >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0xa5c69ad29253863e7ab76e5264c8586b4dbe41863bbe310825681dc10e6d006c >>> (16*(i%32))) % 65536
private def key (i:Nat):Nat:=
  let j:=i/32
  (0xe6f38b5651839ac41ca4 >>> (5*(i%32))) % 32
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (root 857) 214 0) 299 0
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 857 1024 18 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 16 p 6 0 16
private def C (i:Nat):Prop:=FastTree.check (fun _ _=>false) readAt (PointerBits.gap getWord) selectLow 857 18 (start i) (anchor i)=true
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
private theorem top:FastTree.check (CertificateBank.known 16 lookup anchor) readAt (PointerBits.gap getWord) selectLow 857 18 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 857 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 16 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN857Agree.Propagated857

namespace TargetSums.KardashevN857Agree.TwoSites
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

end TargetSums.KardashevN857Agree.TwoSites

theorem TargetSums.prime_857_agree_214_299 : TargetSums.prime_857_agree_214_299.Statement :=
  TargetSums.KardashevN857Agree.TwoSites.agree (n:=857) (a:=214) (b:=299)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    TargetSums.KardashevN857Agree.Propagated857.excludes
#print axioms TargetSums.prime_857_agree_214_299
