import TargetSums.Statements
namespace Z329Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z329Sum
namespace Z329Axis
open Z329Sum

def low (x : Nat) := (x ^^^ (x-1)).log2

def choose (l : Nat) : List Nat → Nat × List Nat
  | [] => (low l, [])
  | p::ps => if l.testBit p then (p,ps) else choose l ps

def nextSlot (l a b c : Nat) (ps : List Nat) : Nat × List Nat :=
  let f := forced l a b c
  if f=0 then choose l ps else (low f,ps)

def closes : Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0,_,_,_,_,_ => false
  | fuel+1,l,a,b,c,ps =>
    if l &&& a &&& b &&& c != 0 then true else
    let (p,rest) := nextSlot l a b c ps
    let newL := clear l p
    l.testBit p &&
      (a.testBit p || closes fuel newL (next a p) b c rest) &&
      (b==a || b.testBit p || closes fuel newL a (next b p) c rest) &&
      (c==a || c==b || c.testBit p || closes fuel newL a b (next c p) rest)

end Z329Axis

namespace Z329Aux
open Z329Sum Z329Axis

def SumAt (f : Nat → Fin 3) (k : Fin 3) (l s : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ xs.sum = s ∧ ∀ v ∈ xs, l.testBit v = true ∧ f v = k

def Safe (f : Nat → Fin 3) (k : Fin 3) (l m : Nat) : Prop :=
  ∀ s, m.testBit s = true → ¬ SumAt f k l s

def Possible (l a b c : Nat) : Prop :=
  ∃ (f : Nat → Fin 3) (i j k : Fin 3), (∀ z, z=i ∨ z=j ∨ z=k) ∧
    Safe f i l a ∧ Safe f j l b ∧ Safe f k l c

private theorem bit_clear (l p i : Nat) :
    (clear l p).testBit i = (l.testBit i && decide (i ≠ p)) := by
  simp only [clear, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases same : i = p <;> simp_all <;> cases l.testBit i <;> simp_all <;> omega

private theorem deny {f k l m p} (h : Safe f k l m)
    (mem : l.testBit p=true) (col : f p=k) : m.testBit p=false := by
  cases e : m.testBit p
  · rfl
  · exact False.elim (h p e ⟨[p],by simp,by simp,by simpa using And.intro mem col⟩)

private theorem drop {f k l m} (h : Safe f k l m) (p : Nat) : Safe f k (clear l p) m := by
  intro s b
  rintro ⟨xs,nd,sm,all⟩
  apply h s b ⟨xs,nd,sm,?_⟩
  intro v hv
  obtain ⟨mem,col⟩ := all v hv
  rw [bit_clear,Bool.and_eq_true] at mem
  exact ⟨mem.1,col⟩

private theorem take {f k l m p} (h : Safe f k l m)
    (mem : l.testBit p=true) (col : f p=k) : Safe f k (clear l p) (next m p) := by
  intro s b
  rw [next,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at b
  rcases b with b | b
  · exact drop h p s b
  · rintro ⟨xs,nd,sm,all⟩
    have absent : p ∉ xs := by
      intro hp
      have e := (all p hp).1
      simp [bit_clear] at e
    apply h (p+s) b
    refine ⟨p::xs,List.nodup_cons.mpr ⟨absent,nd⟩,by simp [sm],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hit
    · exact ⟨mem,col⟩
    · obtain ⟨mem,col⟩ := all v hit
      rw [bit_clear,Bool.and_eq_true] at mem
      exact ⟨mem.1,col⟩

private theorem swapAB {l a b c} : Possible l a b c → Possible l b a c := by
  rintro ⟨f,i,j,k,all,sa,sb,sc⟩
  exact ⟨f,j,i,k,fun z => by rcases all z with h|h|h <;> simp_all,sb,sa,sc⟩
private theorem swapAC {l a b c} : Possible l a b c → Possible l c b a := by
  rintro ⟨f,i,j,k,all,sa,sb,sc⟩
  exact ⟨f,k,j,i,fun z => by rcases all z with h|h|h <;> simp_all,sc,sb,sa⟩
private theorem swapBC {l a b c} : Possible l a b c → Possible l a c b := by
  rintro ⟨f,i,j,k,all,sa,sb,sc⟩
  exact ⟨f,i,k,j,fun z => by rcases all z with h|h|h <;> simp_all,sa,sc,sb⟩

theorem splitSafe {l a b c p} (mem : l.testBit p=true)
    (one : a.testBit p=false → ¬Possible (clear l p) (next a p) b c)
    (two : b≠a → b.testBit p=false → ¬Possible (clear l p) a (next b p) c)
    (three : c≠a → c≠b → c.testBit p=false → ¬Possible (clear l p) a b (next c p)) :
    ¬Possible l a b c := by
  have second : b.testBit p=false → ¬Possible (clear l p) a (next b p) c := by
    by_cases eq : b=a
    · subst b; exact fun e h => one e (swapAB h)
    · exact two eq
  have third : c.testBit p=false → ¬Possible (clear l p) a b (next c p) := by
    intro e h
    by_cases ea : c=a
    · subst c; exact one e (swapAC h)
    by_cases eb : c=b
    · subst c; exact second e (swapBC h)
    exact three ea eb e h
  rintro ⟨f,i,j,k,all,ha,hb,hc⟩
  rcases all (f p) with x|x|x
  · exact one (deny ha mem x) ⟨f,i,j,k,all,take ha mem x,drop hb p,drop hc p⟩
  · exact second (deny hb mem x) ⟨f,i,j,k,all,drop ha p,take hb mem x,drop hc p⟩
  · exact third (deny hc mem x) ⟨f,i,j,k,all,drop ha p,drop hb p,take hc mem x⟩

theorem conflictSafe {l a b c : Nat} (dead : l &&& a &&& b &&& c ≠ 0) : ¬Possible l a b c := by
  rintro ⟨f,i,j,k,all,ha,hb,hc⟩
  obtain ⟨p,hp⟩ := Nat.exists_testBit_of_ne_zero dead
  simp only [Nat.testBit_and,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hl,aa⟩,bb⟩,cc⟩ := hp
  rcases all (f p) with x|x|x
  · have := deny ha hl x; simp_all
  · have := deny hb hl x; simp_all
  · have := deny hc hl x; simp_all

theorem sound (fuel l a b c : Nat) (ps : List Nat)
    (ok : closes fuel l a b c ps=true) : ¬ Possible l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [closes] at ok
    split at ok
    · apply conflictSafe; intro e; simp [e] at *
    · cases slot : nextSlot l a b c ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply splitSafe hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

theorem from_number {f : Nat → Fin 3} {l t : Nat}
    (h : ¬Possible l (2^t) (2^t) (2^t)) : ∃ k, SumAt f k l t := by
  apply Classical.byContradiction
  intro avoid
  have z (k : Fin 3) : Safe f k l (2^t) := by
    intro s bit hit
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact avoid ⟨k,bit ▸ hit⟩
  exact h ⟨f,0,1,2,by decide,z 0,z 1,z 2⟩

end Z329Aux
namespace Z329Aux
open Z329Sum

def mask : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| mask xs

theorem mask_mem (xs : List Nat) (v : Nat) : (mask xs).testBit v=true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih => simp only [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; exact or_congr eq_comm Iff.rfl

def outside (d lim : Nat) := mask ((List.range lim).filter (fun x => decide (¬ d ∣ x)))

private theorem outside_mem {d t x} (h : (outside d t).testBit x=true) :
    0<x ∧ x<t ∧ ¬ d ∣ x := by
  rw [outside,mask_mem,List.mem_filter] at h
  have small := List.mem_range.mp h.1
  have rem := of_decide_eq_true h.2
  refine ⟨?_,small,rem⟩
  by_cases zero : x=0
  · subst x; exact False.elim (rem (Nat.dvd_zero d))
  · omega

private theorem domain_mem {n x} (h : (domain n).testBit x=true) : 0<x ∧ x<n := by
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega

private theorem prod_sum (d : Nat) (xs : List Nat) : (xs.map (d*·)).sum=d*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem sortedWitness {n : Nat} {f : Nat → Fin 3} {k : Fin 3} {xs : List Nat}
    (unique : xs.Nodup) (total : xs.sum=n) (ok : ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k) :
    TargetSums.Represented n f := by
  let cmp : Nat → Nat → Bool := fun u v => decide (u ≤ v)
  have perm := List.mergeSort_perm xs cmp
  have weak := List.pairwise_mergeSort (le:=cmp)
    (by intro a b c h t; exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true t)))
    (by intro a b; simp [cmp, Nat.le_total]) xs
  have nd := perm.symm.nodup unique
  refine ⟨k,_,List.Pairwise.imp₂ (fun a b ab neq => Nat.lt_of_le_of_ne (of_decide_eq_true ab) neq) weak nd,?_,?_⟩
  · exact fun v h => ok v (perm.mem_iff.mp h)
  · have sum_perm {l q : List Nat} (h : l.Perm q) : l.sum=q.sum := by
      induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ ih jh => exact ih.trans jh
    exact (sum_perm perm).trans total

theorem join {f : Nat → Fin 3} {k : Fin 3} {d q s j : Nat} (hd : 0<d) (sj : s+j=q) (jq : j≤q)
    (a : SumAt (fun x => f (d*x)) k (domain q) s)
    (b : SumAt f k (outside d (d*j)) (d*j)) : TargetSums.Represented (d*q) f := by
  obtain ⟨xs,nx,tx,hx⟩ := a
  obtain ⟨ys,ny,ty,hy⟩ := b
  have nx' : (xs.map (d*·)).Nodup := by
    apply List.Pairwise.imp (R:=fun x y : Nat => x≠y) (S:=fun x y : Nat => d*x≠d*y) _ nx |> List.pairwise_map.mpr
    intro a b ne e; exact ne (Nat.eq_of_mul_eq_mul_left hd e)
  have nd : ((xs.map (d*·)) ++ ys).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nx',ny,?_⟩
    intro x hx y hit e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact (outside_mem (hy y hit).1).2.2 (e ▸ ⟨z,rfl⟩)
  apply sortedWitness (xs:=xs.map (d*·) ++ ys) nd
  · rw [List.sum_append,prod_sum,tx,ty,←Nat.mul_add,sj]
  · intro x hit
    rcases List.mem_append.mp hit with left|right
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp left
      obtain ⟨bits,col⟩ := hx v mem
      obtain ⟨pos,lt⟩ := domain_mem bits
      exact ⟨Nat.mul_pos hd pos,Nat.mul_lt_mul_of_pos_left lt hd,col⟩
    · obtain ⟨bits,col⟩ := hy x right
      obtain ⟨pos,lt,_⟩ := outside_mem bits
      exact ⟨pos,Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left d jq),col⟩

def pair (q s : Nat) := 2^q ||| 2^(q-s)
def triple (q s t : Nat) := pair q s ||| 2^(q-t)

end Z329Aux
namespace Z329AuxP
open Z329Sum Z329Axis Z329Aux
structure St where
  left : Nat
  a : Nat
  b : Nat
  c : Nat

def start (n : Nat) : St := ⟨domain n,2^n,2^n,2^n⟩
def Dead (s : St) := ¬Possible s.left s.a s.b s.c
def child (s : St) (p col : Nat) : St :=
  let l := clear s.left p
  if col=0 then ⟨l,next s.a p,s.b,s.c⟩ else if col=1 then ⟨l,s.a,next s.b p,s.c⟩ else ⟨l,s.a,s.b,next s.c p⟩
def allowed (s : St) (p col : Nat) : Bool :=
  if col=0 then !s.a.testBit p else if col=1 then s.b != s.a && !s.b.testBit p
  else s.c != s.a && s.c != s.b && !s.c.testBit p

theorem splitAt {p : Nat} {s : St} (mem : s.left.testBit p=true)
    (h0 : allowed s p 0=true → Dead (child s p 0))
    (h1 : allowed s p 1=true → Dead (child s p 1))
    (h2 : allowed s p 2=true → Dead (child s p 2)) : Dead s := by
  apply Z329Aux.splitSafe mem
  · intro bit; exact h0 (by simp [allowed,bit])
  · intro ne bit; exact h1 (by simp [allowed,ne,bit])
  · intro n1 n2 bit; exact h2 (by simp [allowed,n1,n2,bit])

def walkForced : Nat → St → St
  | 0,s => s
  | t+1,s =>
    let p := low (forced s.left s.a s.b s.c)
    if s.left.testBit p && s.a.testBit p && s.b.testBit p then walkForced t (child s p 2) else
    if s.left.testBit p && s.a.testBit p && s.c.testBit p then walkForced t (child s p 1) else
    if s.left.testBit p && s.b.testBit p && s.c.testBit p then walkForced t (child s p 0) else s

theorem forced_sound (fuel : Nat) (s : St) (h : Dead (walkForced fuel s)) : Dead s := by
  induction fuel generalizing s with
  | zero => exact h
  | succ t ih =>
    simp only [walkForced] at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨mem,a⟩,b⟩ := e
      apply splitAt mem
      · simp [allowed,a]
      · simp [allowed,b]
      · exact fun _ => ih _ h
    · split at h
      · rename_i e
        simp only [Bool.and_eq_true] at e
        obtain ⟨⟨mem,a⟩,c⟩ := e
        apply splitAt mem
        · simp [allowed,a]
        · exact fun _ => ih _ h
        · simp [allowed,c]
      · split at h
        · rename_i e
          simp only [Bool.and_eq_true] at e
          obtain ⟨⟨mem,b⟩,c⟩ := e
          apply splitAt mem
          · exact fun _ => ih _ h
          · simp [allowed,b]
          · simp [allowed,c]
        · exact h

theorem checked {fuel : Nat} {s : St} {ps : List Nat}
    (ok : closes fuel s.left s.a s.b s.c ps = true) : Dead s :=
  Z329Aux.sound _ _ _ _ _ ps ok
end Z329AuxP
namespace Z329Aux
open Z329Sum

def Uniform (q h : Nat) : Prop :=
  ∀ (f : Nat → Fin 3), (∃ c, SumAt f c (domain q) q) ∨ ∀ c, SumAt f c (domain q) (q-h)

theorem uniform_of_check {q h : Nat}
    (axis : ¬Possible (domain q) (pair q h) (2^q) (2^q)) : Uniform q h := by
  intro f
  by_cases rep : ∃ c, SumAt f c (domain q) q
  · exact Or.inl rep
  right
  intro k
  apply Classical.byContradiction
  intro missing
  have free (c : Fin 3) : Safe f c (domain q) (2^q) := by
    intro s e z
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at e
    subst s; exact rep ⟨c,z⟩
  have marked : Safe f k (domain q) (pair q h) := by
    intro s e z
    rw [pair,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with b|b
    · exact free k s b z
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at b
      subst s; exact missing z
  obtain ⟨a,b,cov⟩ := (show ∀ k : Fin 3, ∃ a b : Fin 3, ∀ x : Fin 3, x=k ∨ x=a ∨ x=b by decide) k
  exact axis ⟨f,k,a,b,cov,marked,free a,free b⟩

private theorem sum_map (d : Nat) (xs : List Nat) : (xs.map (d*·)).sum=d*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem scaled {f : Nat → Fin 3} {k : Fin 3} {l z a d : Nat} (pos : 0<d)
    (hm : ∀ x, l.testBit x=true → a.testBit (d*x)=true)
    (src : SumAt (fun x => f (d*x)) k l z) : SumAt f k a (d*z) := by
  obtain ⟨xs,nd,sm,g⟩ := src
  refine ⟨xs.map (d*·),List.pairwise_map.mpr (nd.imp ?_),by rw [sum_map,sm],?_⟩
  · intro a b ne e; exact ne (Nat.eq_of_mul_eq_mul_left pos e)
  · intro x hx
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hx
    exact ⟨hm _ (g v mem).1,(g v mem).2⟩

private theorem sub_bound {q x} (h : (domain q).testBit x=true) : 0<x ∧ x<q := by
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega

private theorem outside_ok {d t x} (lt : x<t) (nd : ¬d ∣ x) : (outside d t).testBit x=true := by
  rw [outside,mask_mem,List.mem_filter]
  exact ⟨List.mem_range.mpr lt,decide_eq_true nd⟩

/-- A product reduction using only certified facts on the two small coordinate intervals. -/
theorem cross {q d j k h v : Nat} (d0 : 0<d) (j0 : 0<j) (jq : j≤q) (kq : k≤q)
    (aj : Uniform q j) (ak : Uniform q k) (bh : Uniform d h)
    (sep : ∀ x : Fin d, 0<x.val → ¬d ∣ j*x.val)
    (fresh : ∀ x : Fin d, 0<x.val → j*x.val≠v)
    (nd : ¬d ∣ v) (vt : v<d*k) (le : j≤k) (fill : v+j*(d-h)=d*k) :
    ¬TargetSums.Avoidable (d*q) 3 := by
  rintro ⟨f,no⟩
  let a := fun x => f (d*x)
  let b := fun x => f (j*x)
  have nA : ¬ ∃ c, SumAt a c (domain q) q := by
    rintro ⟨c,z⟩
    have e : SumAt f c (outside d (d*0)) (d*0) := ⟨[],by simp,by simp,by simp⟩
    exact no (join d0 (Nat.add_zero q) (Nat.zero_le q) z e)
  have aJ := (aj a).resolve_left nA
  have aK := (ak a).resolve_left nA
  have loc {z : Nat} (jz : j≤z) (x : Nat) (mem : (domain d).testBit x=true) :
      (outside d (d*z)).testBit (j*x)=true := by
    obtain ⟨pos,lt⟩ := sub_bound mem
    have small := Nat.mul_lt_mul_of_pos_left lt j0
    have up := Nat.mul_le_mul_right d jz
    apply outside_ok (Nat.lt_of_lt_of_le small (by simpa [Nat.mul_comm] using up))
    exact sep ⟨x,lt⟩ pos
  rcases bh b with ⟨c,z⟩|all
  · have w : SumAt f c (outside d (d*j)) (d*j) := by
      rw [Nat.mul_comm d j]
      exact scaled j0 (by simpa [Nat.mul_comm d j] using loc (Nat.le_refl j)) z
    exact no (join d0 (Nat.sub_add_cancel jq) jq (aJ c) w)
  · let c := f v
    obtain ⟨xs,nx,total,inside⟩ := all c
    have uniq : (xs.map (j*·)).Nodup := List.pairwise_map.mpr (nx.imp (by intro a b ne e; exact ne (Nat.eq_of_mul_eq_mul_left j0 e)))
    have apart : v ∉ xs.map (j*·) := by
      intro hit
      obtain ⟨x,mem,e⟩ := List.mem_map.mp hit
      obtain ⟨pos,lt⟩ := sub_bound (inside x mem).1
      exact fresh ⟨x,lt⟩ pos e
    have w : SumAt f c (outside d (d*k)) (d*k) := by
      refine ⟨v :: xs.map (j*·),List.nodup_cons.mpr ⟨apart,uniq⟩,?_,?_⟩
      · simpa only [List.sum_cons,sum_map,total] using fill
      · intro x hit
        rcases List.mem_cons.mp hit with rfl|rest
        · exact ⟨outside_ok vt nd,rfl⟩
        · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp rest
          exact ⟨loc le y (inside y mem).1,(inside y mem).2⟩
    exact no (join d0 (Nat.sub_add_cancel kq) kq (aK c) w)

end Z329Aux
namespace Z329Aux
open Z329Sum

def Full (q : Nat) (f : Nat → Fin 3) := ∃ c, SumAt f c (domain q) q
def Rich (q h : Nat) (f : Nat → Fin 3) := ∀ c, SumAt f c (domain q) (q-h)
def Menu (q h k : Nat) := ∀ f, Full q f ∨ Rich q h f ∨ Rich q k f

theorem menu_of_checks {q h k : Nat}
    (same : ¬Possible (domain q) (triple q h k) (2^q) (2^q))
    (diff : ¬Possible (domain q) (pair q h) (pair q k) (2^q)) : Menu q h k := by
  intro f
  by_cases rep : Full q f
  · exact Or.inl rep
  right
  by_cases a : Rich q h f
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  have missing (z : Nat) (v : ¬Rich q z f) : ∃ c, ¬SumAt f c (domain q) (q-z) := by
    apply Classical.byContradiction
    intro nope; apply v; intro c
    exact Classical.byContradiction (fun neg => nope ⟨c,neg⟩)
  obtain ⟨u,ua⟩ := missing h a
  obtain ⟨v,vb⟩ := missing k b
  have free (c : Fin 3) : Safe f c (domain q) (2^q) := by
    intro x bit z
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    subst x; exact rep ⟨c,z⟩
  have add {c m t} (o : Safe f c (domain q) m) (bad : ¬SumAt f c (domain q) t) :
      Safe f c (domain q) (m ||| 2^t) := by
    intro x bit z
    rw [Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with l|r
    · exact o x l z
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at r
      subst x; exact bad z
  have sa : Safe f u (domain q) (pair q h) := add (free u) ua
  by_cases eq : v=u
  · subst v
    obtain ⟨x,y,cover⟩ := (show ∀ a : Fin 3, ∃ x y : Fin 3, ∀ z : Fin 3, z=a ∨ z=x ∨ z=y by decide) u
    exact same ⟨f,u,x,y,cover,add sa vb,free x,free y⟩
  · obtain ⟨w,cover⟩ := (show ∀ u v : Fin 3, v≠u → ∃ w : Fin 3, ∀ z : Fin 3, z=u ∨ z=v ∨ z=w by decide) u v eq
    exact diff ⟨f,u,v,w,cover,sa,add (free v) vb,free w⟩

theorem axis_free {q d : Nat} {f : Nat → Fin 3} (hd : 0<d) (no : ¬TargetSums.Represented (d*q) f) :
    ¬Full q (fun x => f (d*x)) := by
  rintro ⟨c,z⟩
  have empty : SumAt f c (outside d (d*0)) (d*0) := ⟨[],by simp,by simp,by simp⟩
  exact no (join hd (Nat.add_zero q) (Nat.zero_le q) z empty)

private theorem menu_sum_map (d : Nat) (xs : List Nat) : (xs.map (d*·)).sum=d*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem menu_scaled {f : Nat → Fin 3} {k : Fin 3} {l z a d : Nat} (pos : 0<d)
    (hm : ∀ x, l.testBit x=true → a.testBit (d*x)=true)
    (src : SumAt (fun x => f (d*x)) k l z) : SumAt f k a (d*z) := by
  obtain ⟨xs,nd,sm,g⟩ := src
  refine ⟨xs.map (d*·),List.pairwise_map.mpr (nd.imp ?_),by rw [menu_sum_map,sm],?_⟩
  · intro a b ne e; exact ne (Nat.eq_of_mul_eq_mul_left pos e)
  · intro x hx
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hx
    exact ⟨hm _ (g v mem).1,(g v mem).2⟩

private theorem menu_bound {q x} (h : (domain q).testBit x=true) : 0<x ∧ x<q := by
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega

private theorem menu_outside {d t x} (lt : x<t) (nd : ¬d ∣ x) : (outside d t).testBit x=true := by
  rw [outside,mask_mem,List.mem_filter]
  exact ⟨List.mem_range.mpr lt,decide_eq_true nd⟩

theorem cross_at {f : Nat → Fin 3} {q d j k h v : Nat} (d0 : 0<d) (j0 : 0<j) (jq : j≤q) (kq : k≤q)
    (aJ : Rich q j (fun x => f (d*x))) (aK : Rich q k (fun x => f (d*x)))
    (bh : Full d (fun x => f (j*x)) ∨ Rich d h (fun x => f (j*x)))
    (sep : ∀ x : Fin d, 0<x.val → ¬d ∣ j*x.val)
    (fresh : ∀ x : Fin d, 0<x.val → j*x.val≠v)
    (nd : ¬d ∣ v) (vt : v<d*k) (le : j≤k) (fill : v+j*(d-h)=d*k) :
    TargetSums.Represented (d*q) f := by
  have loc {z : Nat} (jz : j≤z) (x : Nat) (mem : (domain d).testBit x=true) :
      (outside d (d*z)).testBit (j*x)=true := by
    obtain ⟨pos,lt⟩ := menu_bound mem
    have small := Nat.mul_lt_mul_of_pos_left lt j0
    have up := Nat.mul_le_mul_right d jz
    apply menu_outside (Nat.lt_of_lt_of_le small (by simpa [Nat.mul_comm] using up))
    exact sep ⟨x,lt⟩ pos
  rcases bh with ⟨c,z⟩|all
  · have w : SumAt f c (outside d (d*j)) (d*j) := by
      rw [Nat.mul_comm d j]
      exact menu_scaled j0 (by simpa [Nat.mul_comm d j] using loc (Nat.le_refl j)) z
    exact join d0 (Nat.sub_add_cancel jq) jq (aJ c) w
  · let c := f v
    obtain ⟨xs,nx,total,inside⟩ := all c
    have uniq : (xs.map (j*·)).Nodup := List.pairwise_map.mpr (nx.imp (by intro a b ne e; exact ne (Nat.eq_of_mul_eq_mul_left j0 e)))
    have apart : v ∉ xs.map (j*·) := by
      intro hit
      obtain ⟨x,mem,e⟩ := List.mem_map.mp hit
      obtain ⟨pos,lt⟩ := menu_bound (inside x mem).1
      exact fresh ⟨x,lt⟩ pos e
    have w : SumAt f c (outside d (d*k)) (d*k) := by
      refine ⟨v :: xs.map (j*·),List.nodup_cons.mpr ⟨apart,uniq⟩,?_,?_⟩
      · simpa only [List.sum_cons,menu_sum_map,total] using fill
      · intro x hit
        rcases List.mem_cons.mp hit with rfl|rest
        · exact ⟨menu_outside vt nd,rfl⟩
        · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp rest
          exact ⟨loc le y (inside y mem).1,(inside y mem).2⟩
    exact join d0 (Nat.sub_add_cancel kq) kq (aK c) w

end Z329Aux
namespace Z329Aux
open Z329Sum

private theorem entry_le {x : Nat} {xs : List Nat} (h : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · have := ih e; omega

private theorem restrict_outside {f : Nat → Fin 3} {c : Fin 3} {d lim j : Nat}
    (rep : SumAt f c (outside d lim) (d*j)) : SumAt f c (outside d (d*j)) (d*j) := by
  obtain ⟨xs,nd,sm,all⟩ := rep
  refine ⟨xs,nd,sm,?_⟩
  intro x h
  obtain ⟨hit,col⟩ := all x h
  rw [outside,mask_mem,List.mem_filter] at hit
  have rem := of_decide_eq_true hit.2
  have bound := entry_le h
  have neq : x ≠ d*j := fun eq => rem (eq ▸ ⟨j,rfl⟩)
  refine ⟨?_,col⟩
  rw [outside,mask_mem,List.mem_filter]
  exact ⟨List.mem_range.mpr (by omega),decide_eq_true rem⟩

def weights (d : Nat) (js : List Nat) := mask (js.map (d*·))

theorem many_at {q d lim : Nat} {f : Nat → Fin 3} {js : List Nat} (dpos : 0<d)
    (rich : ∀ j∈js, j≤q ∧ Rich q j (fun x => f (d*x)))
    (out : ¬Possible (outside d lim) (weights d js) (weights d js) (weights d js)) :
    TargetSums.Represented (d*q) f := by
  apply Classical.byContradiction
  intro no
  have free (c : Fin 3) : Safe f c (outside d lim) (weights d js) := by
    intro v bit rep
    rw [weights,mask_mem] at bit
    obtain ⟨j,hit,rfl⟩ := List.mem_map.mp bit
    obtain ⟨leq,w⟩ := rich j hit
    exact no (join dpos (Nat.sub_add_cancel leq) leq (w c) (restrict_outside rep))
  exact out ⟨f,0,1,2,by decide,free 0,free 1,free 2⟩
end Z329Aux
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Z329Axis47Gap1
open Z329Aux Z329AuxP Z329Axis Z329Sum
private def ps : List Nat := [22,25,4,7,10,13,16,6,14,9,15,11]
private def s0 : St := ⟨0x7ffffffffffe,0xc00000000000,0x800000000000,0x800000000000⟩
private def s1 : St := child s0 22 0
private def s2 : St := child s1 25 1
private def s3 : St := child s2 4 0
private def s4 : St := child s3 7 0
private theorem h4 : Dead s4 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 7 1
private theorem h5 : Dead s5 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 7 2
private theorem h6 : Dead s6 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private def s7 : St := child s2 4 1
private def s8 : St := child s7 7 0
private theorem h8 : Dead s8 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s9 : St := child s7 7 1
private theorem h9 : Dead s9 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s10 : St := child s7 7 2
private theorem h10 : Dead s10 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h7 : Dead s7 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h8
  · exact fun _ => h9
  · exact fun _ => h10
private def s11 : St := child s2 4 2
private def s12 : St := child s11 7 0
private theorem h12 : Dead s12 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s13 : St := child s11 7 1
private theorem h13 : Dead s13 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s14 : St := child s11 7 2
private theorem h14 : Dead s14 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h11 : Dead s11 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ => h14
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h7
  · exact fun _ => h11
private theorem h1 : Dead s1 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 25 0 ≠ true)=true)) h)
  · exact fun _ => h2
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 25 2 ≠ true)=true)) h)
private def s15 : St := child s0 22 1
private def s16 : St := child s15 25 0
private def s17 : St := child s16 4 0
private def s18 : St := child s17 7 0
private theorem h18 : Dead s18 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s19 : St := child s17 7 1
private theorem h19 : Dead s19 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s20 : St := child s17 7 2
private theorem h20 : Dead s20 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private def s21 : St := child s16 4 1
private theorem h21 : Dead s21 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s22 : St := child s16 4 2
private def s23 : St := child s22 7 0
private theorem h23 : Dead s23 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s24 : St := child s22 7 1
private theorem h24 : Dead s24 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s25 : St := child s22 7 2
private theorem h25 : Dead s25 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h24
  · exact fun _ => h25
private theorem h16 : Dead s16 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h21
  · exact fun _ => h22
private def s26 : St := child s15 25 2
private def s27 : St := child s26 4 0
private def s28 : St := child s27 7 0
private def s29 : St := child s28 10 0
private theorem h29 : Dead s29 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s30 : St := child s28 10 1
private theorem h30 : Dead s30 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s31 : St := child s28 10 2
private theorem h31 : Dead s31 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h28 : Dead s28 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h29
  · exact fun _ => h30
  · exact fun _ => h31
private def s32 : St := child s27 7 1
private def s33 : St := child s32 10 0
private theorem h33 : Dead s33 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s34 : St := child s32 10 1
private theorem h34 : Dead s34 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s35 : St := child s32 10 2
private theorem h35 : Dead s35 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h32 : Dead s32 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h34
  · exact fun _ => h35
private def s36 : St := child s27 7 2
private def s37 : St := child s36 10 0
private theorem h37 : Dead s37 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s38 : St := child s36 10 1
private theorem h38 : Dead s38 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s39 : St := child s36 10 2
private theorem h39 : Dead s39 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private theorem h27 : Dead s27 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h32
  · exact fun _ => h36
private def s40 : St := child s26 4 1
private def s41 : St := child s40 7 0
private def s42 : St := child s41 10 0
private theorem h42 : Dead s42 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s43 : St := child s41 10 1
private theorem h43 : Dead s43 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s44 : St := child s41 10 2
private theorem h44 : Dead s44 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h41 : Dead s41 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h43
  · exact fun _ => h44
private def s45 : St := child s40 7 1
private theorem h45 : Dead s45 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s46 : St := child s40 7 2
private theorem h46 : Dead s46 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h40 : Dead s40 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h45
  · exact fun _ => h46
private def s47 : St := child s26 4 2
private def s48 : St := child s47 7 0
private def s49 : St := child s48 10 0
private theorem h49 : Dead s49 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s50 : St := child s48 10 1
private theorem h50 : Dead s50 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s51 : St := child s48 10 2
private theorem h51 : Dead s51 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h48 : Dead s48 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h49
  · exact fun _ => h50
  · exact fun _ => h51
private def s52 : St := child s47 7 1
private theorem h52 : Dead s52 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s53 : St := child s47 7 2
private theorem h53 : Dead s53 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h47 : Dead s47 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h48
  · exact fun _ => h52
  · exact fun _ => h53
private theorem h26 : Dead s26 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h40
  · exact fun _ => h47
private theorem h15 : Dead s15 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h16
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s15 25 1 ≠ true)=true)) h)
  · exact fun _ => h26
private theorem h0 : Dead s0 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h15
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 22 2 ≠ true)=true)) h)
theorem result : ¬Possible (domain 47) (pair 47 1) (2^47) (2^47) := h0
end Z329Axis47Gap1
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Z329Axis47Gap3
open Z329Aux Z329AuxP Z329Axis Z329Sum
private def ps : List Nat := [3,8,11,7,15,13,9,10,14,2,16]
private def s0 : St := ⟨0x7ffffffffffe,0x900000000000,0x800000000000,0x800000000000⟩
private def s1 : St := child s0 3 0
private def s2 : St := child s1 8 0
private def s3 : St := child s2 11 0
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 11 1
private def b4 := walkForced 1 s4
private def s5 : St := child b4 7 0
private theorem h5 : Dead s5 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s6 : St := child b4 7 1
private theorem h6 : Dead s6 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s7 : St := child b4 7 2
private theorem h7 : Dead s7 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h4 : Dead s4 := by
  apply forced_sound 1
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h7
private theorem h2 : Dead s2 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 11 2 ≠ true)=true)) h)
private def s8 : St := child s1 8 1
private def s9 : St := child s8 11 0
private def s10 : St := child s9 7 0
private theorem h10 : Dead s10 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 7 1
private theorem h11 : Dead s11 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 7 2
private theorem h12 : Dead s12 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private def s13 : St := child s8 11 1
private def s14 : St := child s13 7 0
private theorem h14 : Dead s14 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s15 : St := child s13 7 1
private theorem h15 : Dead s15 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s16 : St := child s13 7 2
private theorem h16 : Dead s16 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h13 : Dead s13 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h14
  · exact fun _ => h15
  · exact fun _ => h16
private def s17 : St := child s8 11 2
private def s18 : St := child s17 7 0
private theorem h18 : Dead s18 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s19 : St := child s17 7 1
private theorem h19 : Dead s19 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s20 : St := child s17 7 2
private theorem h20 : Dead s20 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private theorem h8 : Dead s8 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h13
  · exact fun _ => h17
private theorem h1 : Dead s1 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 8 2 ≠ true)=true)) h)
private def s21 : St := child s0 3 1
private def b21 := walkForced 1 s21
private def s22 : St := child b21 8 0
private def s23 : St := child s22 11 0
private def s24 : St := child s23 7 0
private theorem h24 : Dead s24 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s25 : St := child s23 7 1
private theorem h25 : Dead s25 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s26 : St := child s23 7 2
private theorem h26 : Dead s26 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h23 : Dead s23 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h24
  · exact fun _ => h25
  · exact fun _ => h26
private def s27 : St := child s22 11 1
private def b27 := walkForced 1 s27
private def s28 : St := child b27 7 0
private theorem h28 : Dead s28 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s29 : St := child b27 7 1
private theorem h29 : Dead s29 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s30 : St := child b27 7 2
private theorem h30 : Dead s30 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private theorem h27 : Dead s27 := by
  apply forced_sound 1
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
private def s31 : St := child s22 11 2
private def b31 := walkForced 1 s31
private def s32 : St := child b31 7 0
private theorem h32 : Dead s32 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s33 : St := child b31 7 1
private theorem h33 : Dead s33 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s34 : St := child b31 7 2
private theorem h34 : Dead s34 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h31 : Dead s31 := by
  apply forced_sound 1
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h33
  · exact fun _ => h34
private theorem h22 : Dead s22 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h27
  · exact fun _ => h31
private def s35 : St := child b21 8 2
private def s36 : St := child s35 11 0
private def s37 : St := child s36 7 0
private theorem h37 : Dead s37 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s38 : St := child s36 7 1
private theorem h38 : Dead s38 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s39 : St := child s36 7 2
private theorem h39 : Dead s39 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private def s40 : St := child s35 11 2
private theorem h40 : Dead s40 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h35 : Dead s35 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h36
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s35 11 1 ≠ true)=true)) h)
  · exact fun _ => h40
private theorem h21 : Dead s21 := by
  apply forced_sound 1
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h22
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b21 8 1 ≠ true)=true)) h)
  · exact fun _ => h35
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h21
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 3 2 ≠ true)=true)) h)
theorem result : ¬Possible (domain 47) (pair 47 3) (2^47) (2^47) := h0
end Z329Axis47Gap3
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Z329Axis47Gap5
open Z329Aux Z329AuxP Z329Axis Z329Sum
private def ps : List Nat := [5,13,8,12,9,6,15,14,11,7,36,18]
private def s0 : St := ⟨0x7ffffffffffe,0x840000000000,0x800000000000,0x800000000000⟩
private def s1 : St := child s0 5 0
private def s2 : St := child s1 13 0
private def s3 : St := child s2 8 0
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 8 1
private def s5 : St := child s4 12 0
private theorem h5 : Dead s5 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s6 : St := child s4 12 1
private theorem h6 : Dead s6 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s7 : St := child s4 12 2
private theorem h7 : Dead s7 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h4 : Dead s4 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h7
private theorem h2 : Dead s2 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 8 2 ≠ true)=true)) h)
private def s8 : St := child s1 13 1
private def s9 : St := child s8 8 0
private def b9 := walkForced 1 s9
private def s10 : St := child b9 12 0
private theorem h10 : Dead s10 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s11 : St := child b9 12 1
private theorem h11 : Dead s11 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s12 : St := child b9 12 2
private theorem h12 : Dead s12 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply forced_sound 1
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private def s13 : St := child s8 8 1
private def s14 : St := child s13 12 0
private theorem h14 : Dead s14 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s15 : St := child s13 12 1
private theorem h15 : Dead s15 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s16 : St := child s13 12 2
private theorem h16 : Dead s16 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h13 : Dead s13 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h14
  · exact fun _ => h15
  · exact fun _ => h16
private def s17 : St := child s8 8 2
private def s18 : St := child s17 12 0
private theorem h18 : Dead s18 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s19 : St := child s17 12 1
private theorem h19 : Dead s19 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s20 : St := child s17 12 2
private theorem h20 : Dead s20 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private theorem h8 : Dead s8 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h13
  · exact fun _ => h17
private theorem h1 : Dead s1 := by
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 13 2 ≠ true)=true)) h)
private def s21 : St := child s0 5 1
private def b21 := walkForced 1 s21
private def s22 : St := child b21 13 0
private def s23 : St := child s22 8 0
private def s24 : St := child s23 12 0
private theorem h24 : Dead s24 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s25 : St := child s23 12 1
private theorem h25 : Dead s25 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s26 : St := child s23 12 2
private theorem h26 : Dead s26 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h23 : Dead s23 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h24
  · exact fun _ => h25
  · exact fun _ => h26
private def s27 : St := child s22 8 1
private def b27 := walkForced 1 s27
private def s28 : St := child b27 12 0
private theorem h28 : Dead s28 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s29 : St := child b27 12 1
private theorem h29 : Dead s29 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s30 : St := child b27 12 2
private theorem h30 : Dead s30 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h27 : Dead s27 := by
  apply forced_sound 1
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
private def s31 : St := child s22 8 2
private def s32 : St := child s31 12 0
private theorem h32 : Dead s32 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s33 : St := child s31 12 1
private theorem h33 : Dead s33 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s34 : St := child s31 12 2
private theorem h34 : Dead s34 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h31 : Dead s31 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h33
  · exact fun _ => h34
private theorem h22 : Dead s22 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h27
  · exact fun _ => h31
private def s35 : St := child b21 13 2
private def s36 : St := child s35 8 0
private def b36 := walkForced 1 s36
private def s37 : St := child b36 12 0
private theorem h37 : Dead s37 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s38 : St := child b36 12 1
private theorem h38 : Dead s38 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s39 : St := child b36 12 2
private theorem h39 : Dead s39 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply forced_sound 1
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private def s40 : St := child s35 8 2
private theorem h40 : Dead s40 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h35 : Dead s35 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h36
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s35 8 1 ≠ true)=true)) h)
  · exact fun _ => h40
private theorem h21 : Dead s21 := by
  apply forced_sound 1
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h22
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b21 13 1 ≠ true)=true)) h)
  · exact fun _ => h35
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h21
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 2 ≠ true)=true)) h)
theorem result : ¬Possible (domain 47) (pair 47 5) (2^47) (2^47) := h0
end Z329Axis47Gap5
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Z329Axis47Gap7
open Z329Aux Z329AuxP Z329Axis Z329Sum
private def ps : List Nat := [7,6,8,9,10,13,11,12,4,16]
private def s0 : St := ⟨0x7ffffffffffe,0x810000000000,0x800000000000,0x800000000000⟩
private def s1 : St := child s0 7 0
private def s2 : St := child s1 6 0
private def s3 : St := child s2 8 0
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 8 1
private def s5 : St := child s4 9 0
private theorem h5 : Dead s5 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s6 : St := child s4 9 1
private theorem h6 : Dead s6 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s7 : St := child s4 9 2
private theorem h7 : Dead s7 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h4 : Dead s4 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h7
private theorem h2 : Dead s2 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 8 2 ≠ true)=true)) h)
private def s8 : St := child s1 6 1
private def s9 : St := child s8 8 0
private def s10 : St := child s9 9 0
private theorem h10 : Dead s10 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 9 1
private theorem h11 : Dead s11 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 9 2
private theorem h12 : Dead s12 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private def s13 : St := child s8 8 1
private def b13 := walkForced 1 s13
private def s14 : St := child b13 9 0
private theorem h14 : Dead s14 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s15 : St := child b13 9 1
private theorem h15 : Dead s15 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s16 : St := child b13 9 2
private theorem h16 : Dead s16 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h13 : Dead s13 := by
  apply forced_sound 1
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h14
  · exact fun _ => h15
  · exact fun _ => h16
private def s17 : St := child s8 8 2
private def s18 : St := child s17 9 0
private theorem h18 : Dead s18 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s19 : St := child s17 9 1
private theorem h19 : Dead s19 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s20 : St := child s17 9 2
private theorem h20 : Dead s20 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private theorem h8 : Dead s8 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h13
  · exact fun _ => h17
private theorem h1 : Dead s1 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 6 2 ≠ true)=true)) h)
private def s21 : St := child s0 7 1
private def b21 := walkForced 1 s21
private def s22 : St := child b21 6 0
private def s23 : St := child s22 8 0
private def s24 : St := child s23 9 0
private theorem h24 : Dead s24 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s25 : St := child s23 9 1
private theorem h25 : Dead s25 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s26 : St := child s23 9 2
private theorem h26 : Dead s26 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h23 : Dead s23 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h24
  · exact fun _ => h25
  · exact fun _ => h26
private def s27 : St := child s22 8 1
private def s28 : St := child s27 9 0
private theorem h28 : Dead s28 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s29 : St := child s27 9 1
private theorem h29 : Dead s29 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s30 : St := child s27 9 2
private theorem h30 : Dead s30 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h27 : Dead s27 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
private def s31 : St := child s22 8 2
private def s32 : St := child s31 9 0
private theorem h32 : Dead s32 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s33 : St := child s31 9 1
private theorem h33 : Dead s33 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s34 : St := child s31 9 2
private theorem h34 : Dead s34 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h31 : Dead s31 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h33
  · exact fun _ => h34
private theorem h22 : Dead s22 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h27
  · exact fun _ => h31
private def s35 : St := child b21 6 2
private def s36 : St := child s35 8 0
private def s37 : St := child s36 9 0
private theorem h37 : Dead s37 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s38 : St := child s36 9 1
private theorem h38 : Dead s38 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s39 : St := child s36 9 2
private theorem h39 : Dead s39 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private def s40 : St := child s35 8 2
private theorem h40 : Dead s40 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h35 : Dead s35 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h36
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s35 8 1 ≠ true)=true)) h)
  · exact fun _ => h40
private theorem h21 : Dead s21 := by
  apply forced_sound 1
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h22
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b21 6 1 ≠ true)=true)) h)
  · exact fun _ => h35
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h21
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 7 2 ≠ true)=true)) h)
theorem result : ¬Possible (domain 47) (pair 47 7) (2^47) (2^47) := h0
end Z329Axis47Gap7
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Z329Outside329Set0
open Z329Aux Z329AuxP Z329Axis Z329Sum
private def ps : List Nat := []
private def s0 : St := ⟨0x1fbf7efdfbf7e,0x2000800200080,0x2000800200080,0x2000800200080⟩
private theorem h0 : Dead s0 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
theorem result : ¬Possible (outside 7 49) (weights 7 [1,3,5,7]) (weights 7 [1,3,5,7]) (weights 7 [1,3,5,7]) := h0
end Z329Outside329Set0

theorem TargetSums.composite_329 : TargetSums.composite_329.Statement := by
  rintro ⟨f,no⟩
  have na : ¬ Z329Aux.Full 47 (fun x => f (7*x)) := Z329Aux.axis_free (by decide) no
  have r1 := (Z329Aux.uniform_of_check Z329Axis47Gap1.result (fun x => f (7*x))).resolve_left na
  have r3 := (Z329Aux.uniform_of_check Z329Axis47Gap3.result (fun x => f (7*x))).resolve_left na
  have r5 := (Z329Aux.uniform_of_check Z329Axis47Gap5.result (fun x => f (7*x))).resolve_left na
  have r7 := (Z329Aux.uniform_of_check Z329Axis47Gap7.result (fun x => f (7*x))).resolve_left na
  apply no; apply Z329Aux.many_at (q:=47) (d:=7) (lim:=49) (js:=[1,3,5,7]) (by decide) _ Z329Outside329Set0.result
  intro j hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · exact ⟨by decide,r1⟩
  · exact ⟨by decide,r3⟩
  · exact ⟨by decide,r5⟩
  · exact ⟨by decide,r7⟩
