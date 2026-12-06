import TargetSums.Statements.prime_cases_937_937_by_three_sites
/- Subset-sum invariant by Reticuli, Target Sums registry, Apache-2.0. Propagation and certificate by kardashev. -/
namespace TargetSums.KardashevN937Agree.KernelSearch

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

end TargetSums.KardashevN937Agree.KernelSearch


namespace TargetSums.KardashevN937Agree.WitnessTree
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

end TargetSums.KardashevN937Agree.WitnessTree

namespace TargetSums.KardashevN937Agree.StreamMasks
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

end TargetSums.KardashevN937Agree.StreamMasks
namespace TargetSums.KardashevN937Agree.StreamProof
abbrev Reader:=Nat→Nat×Nat
abbrev Selector:=WitnessTree.Board→Nat→Nat
end TargetSums.KardashevN937Agree.StreamProof

namespace TargetSums.KardashevN937Agree.StreamBits
open KernelSearch
def peek (words:Nat→Nat) (w pos:Nat):Nat:=
  let offset:=pos%32
  if offset+w≤32 then ((words (pos/32)) >>> (32-offset-w)) % (1 <<< w)
  else (((words (pos/32) <<< 32) ||| words (pos/32+1)) >>> (64-offset-w)) % (1 <<< w)

end TargetSums.KardashevN937Agree.StreamBits

namespace TargetSums.KardashevN937Agree.PointerBits
open StreamBits KernelSearch

def widths (t:Nat):Nat:=match t with
  | 0=>2 | 1=>4 | 2=>6 | 3=>8 | 4=>10 | 5=>13 | 6=>17 | _=>24

def gap (words:Nat→Nat) (pos:Nat):Nat×Nat:=
  withNat (widths (peek words 3 pos)) fun w=>(peek words w (pos+3),pos+3+w)
end TargetSums.KardashevN937Agree.PointerBits

namespace TargetSums.KardashevN937Agree.PersistentBoard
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

end TargetSums.KardashevN937Agree.PersistentBoard

namespace TargetSums.KardashevN937Agree.FastBoard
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
end TargetSums.KardashevN937Agree.FastBoard

namespace TargetSums.KardashevN937Agree.FastTree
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
end TargetSums.KardashevN937Agree.FastTree

namespace TargetSums.KardashevN937Agree.CertificateBank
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
end TargetSums.KardashevN937Agree.CertificateBank
namespace TargetSums.KardashevN937Agree.Propagated937
open WitnessTree StreamBits StreamProof
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000000
private def indexTable:Nat:=0x1d675c71762961c99b766b8a5f691cf876713176ba1ae537a6036da9491d356e2153675ac4ca3776e04e8a5baea304e222a66640dd02daf7852aea1d560d5e3ce26a45507d67b7e6b46d4ce578e27d7709b81681e8f90972deaec288c5f14e72e88efea6b9a995e00e0b540c47db351de74c52cd2badf71d8eb5849fd62cf8f690e28f6a9688555b71f8cb67c57dfe096b8bd1bb664d150960ff8e46a9f9ee7774927285818fca0a13e92f4e461697585b7d6eaf26c0a7a78ca787c9e94e8d7cbef78933abfd3fa6d0ee6f9499ac47840f0e58c2da194124f1231bdb6b4d4a60de824d34f2532f034d88bb1187e0dc1df603b2e258aab28094d651cb41718fb24a462be2eca3debfa9979a25c2559fc6e26f1fda6333346808c1602ce017e829c96bce02f8001bd99d9d2f4d5475463596620402e88e87b1ae7b9fedc7befc77845d29f52768ea18c981f643f5eca0e118516ce95e7bd53de480d85f19978f0618dab80925be29af5c09b7320a9c7ea12d8cee69e6fa7ccc77a96a4ef1736227cc12bbe16889566cef3dc00505033fa712343f02e715be545299eafb154278b12043410e8156369e2dc1e86925414a4941111245ec7304db9d3ad79ed4e019855ddec9809797d38e83cc5453746bc6693510b626b1bb75d466c77e489375441e042d85e43b5bdb8f1458d20ab012285d025743d683f4743cb44ae5c8178fed4c958fa48328b2a0e30b1b2cb93e274b0020a9d755ea1ca280970d2755c1a7f5076e4aa9c0a62024269e5233465cd513686d72344b164840b460e07285ff1e82f0c72b066c192387702fe46001d51c29566ab7da3864c3a04d83552355549ab8da0396a2f8866340777ba55f8eea31f37d1b2569f09aa038fb74277c32dbf79977cb411b50d2cd17d8ea27acea3cf5a1db632856820bcd954f3f8697b748a10fb84af3855845b66be9a777a0d6bdb394f90de4ec30398b8624ec6ab397c233c6ef61d1736f5fb86aa24d1b5c3238aac9af978705fb9b9a5ccc8b0ad7d720dfea5984b9468d21fb9c7a9eadbbec447d28d323637ae105ade64f00cc60ef364918a1bfcc5c64b2e5be4c65a7168992a59d65cf04fcf922c055a146ae50711d0014a741d490a34405dc0dd2e760057097e58e714f459a10aac35cb188850c4178dbcc4d1f045cfd083e0ecad05ad363831a7cb02e27307d7486c0849819418a9296419446444ad61288317f27c770bc1591dbe4575294adb85e7c34d51aa80a2e98b7657aa2df2552678e09b2ce60b3d3cd03a6cd3d1b5154bb53868d1cfabc9839aa7635738432c262a4dac822bb916d7aa946b22b21777e9a42297c379975161e1e6da10e8cd8a0f7940b3b8906f9c5b90c5c55295904e48559ab71004c1c2885c745ff258e6d1109d6c87101bb479ce0f4acb48302be725cc07060a890063b5482c9b0a64244a4f840cda98b775a8654e372b2c8cfb31b42e8673e5829d737b064c08515aa3215d9a35ed96876d9a2e0e0288f710c44a04d5630f06c5b7f8e5420866e9cd2ac2f9c40629c622070990f836a37494f2a339b319981cda4b4532068995b620d238c31330e168e4215cc0b80518708e0b73ca5b26024ac7d94830c2c34e372c04c1f726c64964cc138803dc6483000291c0100000
private def selectLow (v:Nat):Nat:=
  let bit:=((v ^^^ (v-1))+1) >>> 1
  (indexTable >>> (10*(bit%941))) % 1024
private def bank0:Array Nat:=#[0x1f4d70b2c74667d8d20029b589d199410c8271c00a0d5e84892258ab73e818599426a2661a8ab449d0b300de6c525316d8c3d07756c04e65de899aba09b7e4ddcc5f8139b44b75c1a8e1c121bfb14444b4a92bb499ba58f8090080866d8a4b4b022fae711ad94891e674a074027301c8f5683d2943968070125443136e76f198dd5fb41205f546f1320b58364de4020336f5d998be68804a322c67148d03e63cdd39b0fc8d8a92130c82d5e8140b6e8092804ef4ba4d8143732a46b8dce9b22dcd4f805b41a1ad499c9224c2d7cbb04cf9734917d35d22665951ca112494a33374d692545367ce9701261c79185a929b37c58d5584e58c7bf11b26dbc557106,0xa902510e974b486dd11abcb8730a4b79de1bf5134b5db0ecca4d40f342da5a9289e93637e9bd374b1dc11bf051c8c61b901c193525912e2464cc0d49a01809a84947e6a2cc658c886b251460f5bf3a6eaf99b68ce6ad73240996f378a4ac1020f40b463986ec5bcacf21c0e85197337c7c74b440f4d6034ba4926f9c782ccba6e8cf179ae29254bb446c6d2e0daa54eaa748714754402320bad03e0065d1ca6d4aa0476e0066319c6c694908fa0462916144b31cbb11666a1f4a03696035373a01d2351b6631b9b63f09a1ec3c39a8fa375450935b6589a31cd09ac1c73d8a4a629d4c6151f42e6fb3e29f92aa12b0a4b7337199582bb4c2b1ad4dbf929d542b,0xa6ca4767b290bfb548845a8db6c73ad789124d7196b5465630806ef7b99de88a8043148ba537be64e33488d1a3636426ab51bab68540186e47a6c8a0912408092b95a92ed52416586ea8e56b1abb7b48ab5255a8bb7a16560512bcca7ab16f8bb53d2f53ad80a4b7c8bb4e48cd6c337beafc5f6bbfdf35ad8d2346a33a92910512611d4ad4492903b6a750167482c8c956d42319d9b2fa8dde6326f1905b794ad90a21d916230602ead6f2489546d2319251a17a0498119714f0ca07f24309753a5154cc777a46f45ae2e28dc48a8087bb5c38ce4063846ab5b17612ab6da927e11b48e9f90d23362756eb403023a4801cb467a20d8b6cc800a4a6920f49b59f,0xc178b41487ab47b63b280b6af4334f98792522a24c527ba0b488ca92ef908ca40d26949234af6f38a52b66f93dad40556bcc1cdc7a49bd8499c04658db36525dc032f7625d99e50b21a57a752903919e3c9271d301b86d2c35d4811b6ea26c7202b64a8b6375373e5aeee8d0c205d4aaa339992a40aaf6433993534fc002028055a4735032e3a5cc39f5b0c3c85da9bbd871f4cc3144e932b56530dcd1a073a435150a4af64a05d8d2c73cfcced67ba64991c83180732e07d918925780b7c87a4394360385c2a92729009201c7419738d76e9327bf548128681493ddbc4d4f578b62ee07ad5257e9e35d24c149a468af0d9b24ca21166b630156d629b34e6853,0xa5a22ae27a3019792537566e30dada991954308cc932e26893a8b1b023253299a4a6688d25cb8e6894432a736e8c5be1e18b6aa2ee65d6dc8c1d970fad44993283276b5be5206ed422914601d46d6d4591af10d424cc3f392d706b9d99d445332924e74ed6c8a495eaa069a069a0cbd8202320739b2c184984ad3c904eaf1ee3992d6ad445b41732151540cb3b4654180248ecd3ef52ebf4a2981969160f90742d2d9498b499264d21370187e02c969154ce1d266bc9a4cc3a5b05d3ee5f4dae944e732d00e1a311379c08c7a7604649ba37173b911d10a4227250f648cca2a38231329173e49228920657c720bef48a8cd45009c0248c188421e64802329148,0x45bb311643e5d52136d851a46a3874032c4cb1c818c606d8d49cd07bf615a40a01d69e1348f889f1b9a0e928981a309aa24831ccabe606842355d506aa42073743919480c88c8c012195197004c6b4dded8e91ad0bd51bed18645e81db1a42ab7c6324a9403b42e0c5205c951a4469b6c0060816cecc6d8c13519d2a467bb6e19de4c0e1b4aab4c2444918da58849254984d004a5c1879a24c9984949b683cf6c2a2d98dce282330a3d7288cb807065721a2324c0689b89949a9212f8f31504b9995af434157d19d80e0202dbc9201526921539ddf08d44f2ef8f524e63bc4fcb492257bda8656ab191999b39853336033137cadcc092481f4967dc777ba6c6,0x29bc92a1640cf0499d5b9db532036a3e3c6532ec4996c9cddbdb8a26856e4a8ad10749aa52b7249216b1a7d8048c9b90143301b8836ce0a976083da3760da3b249192475865b2d7799e1da167cfca24844e821ed8cca95662481515829330bad5494a553449609407449369224a12048e56d12499b459bf40899c3350e93606a0a6a013ec589b0b8ac570ca80089c201922245981232d87011193935d968035f8493a5d04c861be2626104ba34f61248dd84d0a64f8773998b2ad84610e79b58f40ba4472a0d83227099d6b38a2524d074dcc929f9376602bba6da40ce16193dd2c9e284f21a49bc4d96058149b6d8e1008e5d724d4473542ea898e680f8f866,0x5d250c06c9295265305a22dce7320b0813a6679688c92e4047aa319c2404dee38e49655d7ac9c6c688e358dcc7803eca5c8034e8a2864da09010e7963949a3b1c71873522a923938f99720acda98ea25846e1db8329c4e23cca8482339ac6927e8325ada65eba544360e6f884758f010a383c05228f88d256e119d8048bd72193337702a9b5bae9bf0137f561980132d389c20ad741d2a67871373189f8bc5a7e798d7039ea1ae4fa00404fffca17995854964abb72ad9506bb65b3b2ab61e9215197bb05d88da496a20549383875adc3017ae4151e838eb5b3e93673d3420e5a4849b9045b8ad5528f4470d45493836a89a06535d6d3a091d203493eaaeb982,0xcabb282c9283cd5121f04654822489c9a1aaefd246142a813d6c024944e024a90ca992e6428c214922ad4c65e355b81b54e46546a0ef18392ab615a460715c1f954dec5c38a855ab03efd36e4e419cbfedc44386e55f0f2224806e8564da736d219160c2a7c5136721e0f4213a43e6f348132305498addc2ce1dd0d4039a469991926da8acddf4b1bd9d5ba4ab43c2e809d351a47995e9b8402cab0d1965bee185fe5d3713d46c78ba6ae0d7f9481136cfc78ce8d2db236586aca70789395dfb043730831a4a6b3424b8711049dfbb7e4d484b429128820642d340503c31419016496d73421c192d04cbf5fb6d0a355870f7925b8f8c9f01cc0abce5d6d4d4d8,0xb9b073631df207ca2439998b4adc51ca711c391c21c9c9b4a9371c15e7e55bac408d6ee1b09294decd265b0d80ee87aaee24da5a03d53434d31a48aa28d4646af3f27572b84d98ef9a8e537e8c87073359523ce3712741d25396549d0726c0ed7074089e55056a948c1095956ea725228407a2ab994ce8408b47954d74d8d039a32d1186b6c6db4fa9abaac3b4efccae04f5032435aea2487203803590066e2046928e6a71c2031155b9a55324aa8e34b191ee26be6acb6382c799c946f63282404519032f4908385ad3515bd0ce3c37cba00665b4d2790476fe71e9872199ab1765332d62d531b56928adc707dfa8dc2568af7de3b86fc71a3ffc770e3292a5,0x46332078b11cce2c1490e62ac2ea97f3aa8a10c9a0b3a34031179685a4ba28260512ad3d73256010490132e8cf2d092408851508c7120404e3ca48f08026668e5d808ce91466f4dda26ece74168e3cd5c8ee3169014937865ad3396c66f474a729bad02a51b4ad91aad693d320612ae9328523380237369b8ea1852449378d1170055a026d46e8c364205f495d2d3c5cc51af2f8d91dc66d0609201637486d18259b9a75eac78523110139ccf44a4ac9d385cd34b09401731ef492b0a32e773aabd5a327b6ab6d190808cd2d39e5e4dc646c8edb97ef6f48355772ae8b1e807c9977814c3132ef66e55956a86a8e0718e15030168e6731c022e01c0e35afc9c9,0xf55812599c2b49c5dd46b4fc72119680c5cab69548301d180b6a3d511240641dd230568d69246872daa32b58832d4836579b646d282882058d8518be30db4611903a8c04062ab1997602660acb6562441101c6202050092fbcb35240308147068092422316a2da5c012ed78544bb32bcd59a35ee39e0188587981b692008c9091a30ea0980a2399ab99ab092248f004de404421f180a4d0473e53ad980d328227cbfeb841379573168cc049569d6d80415868f7a524c2138d2750196dd474a46e92013d0155238092e4aad4490363e28ca55b3851c4871ae63e1d7f948af4ad798a1eff56ae12487d4edbb83365b9998324b62348aa7143754ad91ae156f2d4,0xacf84f0d27d2500d201440d361c6943c74775f0d355c738e2aec07329349948f8c8a0506d14555985b40cf0edd926699d8c492e88b373232fa493923842b113b3849203b5ae8494c2c4704c9e81ab058673a6cb42ad8d66b4d5674e08be901ede8ce628069f965a09d694c416b70d71ab124a0cb9063a56dd2e3b41f2de6fa495768c0337d8156d9c5230e2afc8e479896c8749634e95683401ff4835530d72a20b1d60386ec672cc32dd018122b156c6464f1aa2e8672885f46065dc61892058320299424b38328d2b4c492c418b6a39b11555b61900ab5977a810625963f4d8bc3149308cc9cb22db493306318adaf5120a66b11d59ae64402327c40f091fd,0x3aa674a955496fc77191a97e8cb8d46432cedf933716ac399cfa1e290238f2f10e49c6361d5ac049907191ca872721c300ca9c92a499d384c97f4e03a64ded39cee549374544932599e1b9c589a0e7648b69273eeb731fad7c7fbe18471542b16306327689ca703899275a8370808e0a40aa54ca0ede9febcbae2f502ebb9996311249ae00265a2a375b0df2219a7a51659265c926068e822ad3ce29a3c68804023fa49bfccb80066e62955992e9c0d6854adb9dc56331985253493e634e5f801538ccc6ca88e15555009291da321cc89191f4018478f88952d088c81a9e12412179d62110dde06564727638c512acee0da49343bcec1c7980524ca368c88056,0xa9b0e8783613550999b26b7d074a218125349ba7cd456821e01ca471d37b14ac9a6a5b217a45c3a22c1c04324083f492046249526922622db559824388f46517b5b46242e0447b87014900943d4c38484900a940261d5a48a4d53511daa87553f29b40212635c4fcb03a986371247923afaae2755bd44900c1b4c0919256dd509602fd58ebe35939a2007a846532ca01d4b2882e4ac390cb2a6406803b0d52aef2921c5540c674fb804c80d86c0c0c652e29c322c692d5670e3e72d8925510182dc6ab70f2d68c692e901ba421a38013af29ce4940403ce1d5192a80c2a97b9440d1f35a99198d460f2bd2a9fa367447cd71b3883d526d9d0cad40bce4b4e357,0xe9e1afb808a5cfde62c651188e863d253a4cb9406dd204745d0e73cac49201ba004dfad9784db75a33a1d8eed567332070013aba89b1911e973c2fcbb7134353c7318aeaa9223ce035064d4a149008070e1ad5a0d3143b5ae34dd71149c727eacaae03cc2ad00a488704138fe9cb8d36df98cab038b47199b55f0f34de8a0b9bd364602ce3517c0800415340d8b9c612a5a474e2431902742962327531acccc739c1aa9bd9c55d53546a496807249157c7b8a567e27066541950e0ce494e18f31cc96d8de1d9071c0679890352fd83a58f7171b54aa95b89d52ac8e654fc1c9548d5a55d085dcdcec649b6002b23a32fd2a71e71482026d104e4b9c3f8384905]
private def bank1:Array Nat:=#[0x95754326b48e929849d386026951b6269c82632382cc8329da4d312317e064942535baaec9f1b01d4073723a8ee34ddc38107264671368e2fea9b18ef382452251170ca177f7cd408405a55ca07a48040ea4b7e53ea4c2034ab03193299ad19c1c69c748439e4ca078a924e375bad01ab97f89a2369aa8e25462642b0469203b38059b36b864d854e546264239b888cc463d2018240241b9eab56b596f1f09dc656895240101808d94bb94791216dab45db251ad4b989265a4ccb90a60ea044596cbe493629543ae3990ae73355699b040ab19ac4de8c0fd6afe2ad51f6548ea4808270f82cb674a259e1703ae265005aac0466664e877275019d5e09561b327,0x951204ca0eba68cac4b269571d6438a711ccd5b32d4f01b7895ca26c550215332a94c26e4cd469e0e6335a0054732f26656205d10402124dddada4b60056cc140f3847d5003796b874199681ab9db6ab80dd2e12ad6ce54d924832ce0a55ba964888651f3b1a3495a0dca552037080cc84901004b50056c0a0ee68712c5eae0a29604a73e69541e993b1ccac0195ae54de336797dc2821448639ec5f3894a0305924c1258141d5b325d0da9f39de8805b81bc6696d24e0b76c2cd56b5546fdabdae7983a85e80c326b00349160226808594c68d2249b86727b0f4c584232aa9d3b00f6757076e8169600eb974248165acc48ed56be68244de81337e490aa0326,0xafafcc80b01be2e1d41c102356aa55ba5ab34960b01a8e01d56eb65a2e161b4232bc5b8bede544b36b6e616526cb874570ea6aae8049356438ccab8c8fe04a61063b5f88403a600ce256d0527248f6a2b4e79080b80cccc0c124bd94e48e09be0a7c2da6e924532524234c0eb9ba49071c249c18ba426b5ae0d12b952750e4944d268651c936f045d320448d5a2e19a0e13b620f80e729b601321a9d6cc864c08261c5162d290c949a4898b383dd2ad2f67306239250240cc65b56ef8d7b073671afe297c9414e0e0a924504fc38bf8351b1db65a711d869c74a99d874dda81cd8ee1aa873712aa3ab4f29201d53638a7b20c980b29d049204d24045d950035b,0x49712c9b64406056b40292014ab5155a805673a4bbe9ad161544fd3336b0d5e802990e2d624992e5c41c34f74521311bd8a04f12440465b4d6c020cd0124807c2b2c02e02d80c920535375045ebce3211a4b4c85813887995b107a482a5c24b594dce0b92d01264f62192538b06189969b870e666e2e15802b80044d4368323cb8830700e1cada0ef1db35375a6f23b795d2643639c7f30bab617ca90e298030d82a1c35d32954e238728326c032e2b4150e1aa09c3a715a1d0e8aaaac5472667a3d8998f39b8664512404000490e8306df82ad2cd70ed143c9a354f0f1a54c499050093481a0b0088fbf07a4692ea6a7ae4c81f603cafdaa1d065cc9b692193,0x4cfa6b36db138a47adc5cf28501cb86b64e3207360008e55bba26d324511c0c962716ac17b18a8e7957926cca4806501d9c01473ce9503a6ce94900d9273b2d5c6b2b5985884adb68e66fc56e6019800b73b965ed4adac89389e2b5a235bb8d147e4d5181812c8d559de6937a860c6d3ab52fca307a62625e956249a45f14c080139d74a680d2401bf9fcf85991600ccc15f0002536fb64319015f8180dce1c76430e727a7c2880674329d0c3ba61a92d6a72920a28ef4388dac30065ae11a48831c2480f73f05e629405370237202f3070e6235a2701976e3e381e649324f8d8c3d6c46c9d10c5a3324895c299c8b22f199aa20cc6518cc44726c38c72cd940,0x7c6f28808804644096cb4ca203c04cc5fb448e99f43a0ef106178b0c13719124b9c59243e38acc5191c9708008e95b89e29223b7cdc4e2dae34d83a973b40740a47075fe994aa1c23938ab038b8e323800b6b52424e03a39802aa6d6a872491c392ad8b56954931e0e71d8f41201380ecc80f9e7540f559ce632381e018c82c0140b89dc8f492e80537335ad17c73ab3945458f11d4da0110c6e924f233be0205727f7ca3ea202995814cdb58e6d08d54cca474f08540c94126efc4280809aad2955e88cb11b1db8b6ee56493388aa1d190509ee7557949c73005ac0de1cf0be02e12ee6515b4549458ece503406494b299053b8dcd44ab085f4b57238d19f07,0xd5acd8323205572a00095ead2d9649b619240557d7eb25183053408a114cc804d3d644c5c3440d10901631f89533b83114cb322231c190934930808c22e55ac1018b8fc6152a9bdc8080c02310b660a44558ce1c8b28b5945d17490ea9bca0143407bba96d562432b320a9aad55c14552cd00e0e9f24b9501973cbcca2a8bbd10ee5cd4d9d26f6cf948ee6402c4d998484df3e5a42dd69e035449650b02caa7a4d1a6cb6494b0f6790215a4fcd0fc4f2ab51590c79a35c595b6ad24202471c088f88ae24aaa6fab2366752747038c40adc24880346393240edc1583fbfb8a480eb8b7138ccc705a25803758a81917008d187ea21138e3862b30962eda64f5a75,0x6a039a9a1d44b132105a9d133f9ddc79836e990220c9e9ae7063155a01b40cba0cbb72192090602d9ab523130e1c9905d9c726be36aa6000a0242471dc5271820089c6d8e26ad23496a4e21edc71cc54ad1c666251b9763a711cb84e00c4d6ac0567991794cb9c5c472e255b259e82c60c6440db6392381da39c1e139c29c924ab188d439e36c62bf1535e80819e11091264c256d87492465bc3c00a460944a6ad199e928579cf433178ec3274248494a67d91a507f4de874756f96968ae40826b1925c4f458d76bfec4920e4cc6846ab26c00469d9eb6b4a4ceb72b6c317639128bfbf24536f2db6d3ea159fd8d94ca0aa481090a7d64ad29047560500acb52,0x199a4c4711824302d5a3f4901b4c69cdf2420a82511fa902a2bc68ebcbc01018568019a80473239250f5658a4939c0f38b255a10e9c0621a5a08c1e904378cb9232c02e7216b0bb52ea7e6fc29983c22f2734a7b1798b2b8e6923a9c45a36988e2569d5204c786ea3308144d0a1b1621ab40c92e727b6a32a46267b88f59357d572955f8ac62665c01b4f8020cc0b3759b01b7f06a7ad9c451066712731c91b98ad472491979cb7a950ca27400c923ab5b1f8fcb93682a4a0d4dad6f22e8d6c6658a7f325cd8a4a25bfe6ac026dfe0621efebf3c532590e949030e804ff68c782e9ac57520680c091c2fcba9f8b2331c637e6e361310988e491d458288c55ab1,0x78427024110ef3a69090bb100957e8d460c469298285a02e7ec6b224a1db62c94cd1b882ebc3b476b60ec483e5b35d244c8643a1074478014a202192040d855b65686524681e70b98cc4f16726cef6218731974b29a4a4a10da5bb4f334909e74490c02249132dba05d6ea41da346e22d1b019dc96e09c0eb8d6c154aa70230e555e6cce2c7268c179129a7d854dce922743990f242b5d29d9c41acacd756c84344d5791a5200192b5dbc4b89536de2da32073e349151ca2908dcb6a0e6d4314f492ecdc8493794353392406f27a25b1d88c92015346e71a55e349a68cddae159b89a92e44e092645c4a648db69d084949343075c3cad762927c56aeeb676249,0x357329c2496758ad6bbd5a8992c32c402e492b82b95c6fa17463e6e904c13648c820095d49b403329d15a49751208caf8a64f605465149707b0f2ac041900776ceb4d2404d683cb6b22cef50]
private def getWord (i:Nat):Nat:=
 let block:=i/64
 let page:=block/16
 let t:=((if page<1 then bank0 else bank1))[block%16]?.getD 0
 (t >>> (32*(i%64))) % 4294967296
private def parents (i:Nat):Nat:=
  let j:=i/32
  ((if j<1 then 0xf1f05d5cb66adb354bab8e163b0b1b75700aab4d63a6b1b358c69b94186a0c32e2727138b4dc02aaaa436521a896a8e11c708d198f10b18858a331c12d4855500bc20000 else 123873) >>> (17*(i%32))) % 131072
private def start (i:Nat):Nat:=
  let j:=i/32
  (0xc566bbb7adf5a477990388f479786f1763115c235135421f3545279c1d4c14050bac0089 >>> (16*(i%32))) % 65536
private def key (i:Nat):Nat:=
  let j:=i/32
  (0x81f75c69959551244f30b248185 >>> (6*(i%32))) % 64
private def readAt (p:Nat):Nat×Nat:=(peek getWord 9 p,p+9)
open KernelSearch PersistentBoard
private def initial : Board := child (child (root 937) 234 0) 327 0
private def pathFrom (choose table:Nat→Nat) (n base:Nat):Nat→Nat→Board
  | 0,_=>initial
  | depth+1,i=>
    if i=0 then initial else
    withNat (table i) fun code=>
    let parent:=pathFrom choose table n base depth (code/(4*base))
    let next:=child parent (code/4%base) (code%4)
    (normalized next (FastBoard.run choose n)).getD initial
private def anchor (i:Nat):Board:=pathFrom selectLow parents 937 1024 19 (key i)
private def lookup (p:Nat):Nat:=CertificateBank.find start 18 p 6 0 18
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
theorem c12:C 12:=by decide +kernel
theorem c13:C 13:=by decide +kernel
theorem c14:C 14:=by decide +kernel
theorem c15:C 15:=by decide +kernel
theorem c16:C 16:=by decide +kernel
theorem c17:C 17:=by decide +kernel
private theorem catalog:CertificateBank.All C 18 0:=⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,True.intro⟩
private theorem top:FastTree.check (CertificateBank.known 18 lookup anchor) readAt (PointerBits.gap getWord) selectLow 937 19 0 initial=true:=by decide +kernel
theorem excludes:¬Fits 937 initial:=by
  apply FastTree.sound (tip:=(CertificateBank.known 18 lookup anchor)) _ top
  apply CertificateBank.supports
  intro i bound
  have pass:C i:=CertificateBank.access catalog (Nat.zero_le i) (by omega)
  exact FastTree.sound (fun h=>Bool.noConfusion h) pass
end TargetSums.KardashevN937Agree.Propagated937

namespace TargetSums.KardashevN937Agree.TwoSites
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

end TargetSums.KardashevN937Agree.TwoSites

theorem TargetSums.prime_937_agree_234_327 : TargetSums.prime_937_agree_234_327.Statement :=
  TargetSums.KardashevN937Agree.TwoSites.agree (n:=937) (a:=234) (b:=327)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    TargetSums.KardashevN937Agree.Propagated937.excludes
#print axioms TargetSums.prime_937_agree_234_327
