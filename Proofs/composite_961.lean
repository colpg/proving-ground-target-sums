import TargetSums.Statements
namespace KFast961Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end KFast961Sum
namespace KFast961Axis
open KFast961Sum

/- Binary highest-bit calculation from colonist-one’s accepted target-361 proof, Apache-2.0. The factor-pattern certificate and its proof are kardashev’s. -/
def hstep (n s : Nat) (k : Nat → Nat → Nat) (acc : Nat) : Nat :=
  if n >>> s = 0 then k n acc else k (n >>> s) (acc + s)
def hb (n : Nat) : Nat :=
  hstep n 512 (fun n a => hstep n 256 (fun n a => hstep n 128 (fun n a => hstep n 64 (fun n a => hstep n 32 (fun n a =>
  hstep n 16 (fun n a => hstep n 8 (fun n a => hstep n 4 (fun n a => hstep n 2 (fun n a => hstep n 1 (fun _ a => a)
  a) a) a) a) a) a) a) a) a) 0
def low (x : Nat) := hb (x ^^^ (x-1))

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

end KFast961Axis

namespace KFast961Aux
open KFast961Sum KFast961Axis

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

end KFast961Aux
namespace KFast961Aux
open KFast961Sum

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

end KFast961Aux
namespace KFast961AuxP
open KFast961Sum KFast961Axis KFast961Aux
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
  apply KFast961Aux.splitSafe mem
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
  KFast961Aux.sound _ _ _ _ _ ps ok
end KFast961AuxP
namespace KFast961Aux
open KFast961Sum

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

end KFast961Aux
namespace KFast961Aux
open KFast961Sum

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

end KFast961Aux
namespace KFast961Aux
open KFast961Sum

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
end KFast961Aux

namespace KFast961KPalette
variable {P : (Nat → Fin 3) → Prop}
abbrev Mask := Nat

def clear (left p : Nat) := left ^^^ (left &&& 2^p)

private theorem clear_at (left p i : Nat) :
    (clear left p).testBit i = (left.testBit i && decide (i ≠ p)) := by
  simp only [clear, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases same : i = p <;> simp_all <;> cases left.testBit i <;> simp_all <;> omega

def Supply (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (left mask : Nat) : Prop :=
  ∀ s, mask.testBit s = true → ∃ xs : List Nat,
    xs.Nodup ∧ xs.sum+s=n ∧ ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k ∧ left.testBit v=false

def Fits (P : (Nat → Fin 3) → Prop) (n left a b c : Nat) : Prop :=
  (∀ x, left.testBit x=true → 0<x ∧ x<n) ∧
  ∃ (f : Nat → Fin 3) (i j k : Fin 3), (∀ z, z=i ∨ z=j ∨ z=k) ∧
    ¬TargetSums.Represented n f ∧ P f ∧ Supply n f i left a ∧ Supply n f j left b ∧ Supply n f k left c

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

private theorem idle {n f k left a} (h : Supply n f k left a) (p : Nat) :
    Supply n f k (clear left p) a := by
  intro s hs
  obtain ⟨xs,nd,sm,ok⟩ := h s hs
  refine ⟨xs,nd,sm,?_⟩
  intro v hv
  obtain ⟨pos,lt,col,un⟩ := ok v hv
  exact ⟨pos,lt,col,by simp [clear_at,un]⟩

private theorem update {n f k left a p} (h : Supply n f k left a)
    (hp : left.testBit p=true) (pos : 0<p) (lt : p<n) (color : f p=k) :
    Supply n f k (clear left p) (a ||| (a >>> p)) := by
  intro s hs
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hs
  rcases hs with old | add
  · exact idle h p s old
  · obtain ⟨xs,nd,sm,ok⟩ := h (p+s) add
    have unused : p ∉ xs := by intro hit; have := (ok p hit).2.2.2; simp_all
    refine ⟨p::xs,List.nodup_cons.mpr ⟨unused,nd⟩,by simp only [List.sum_cons]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨pos,lt,color,by simp [clear_at]⟩
    · obtain ⟨pos',lt',col,un⟩ := ok v hv
      exact ⟨pos',lt',col,by simp [clear_at,un]⟩

private theorem deny {n f k left a p} (h : Supply n f k left a)
    (hp : left.testBit p=true) (pos : 0<p) (lt : p<n) (color : f p=k)
    (blocked : a.testBit p=true) : TargetSums.Represented n f := by
  obtain ⟨xs,nd,sm,ok⟩ := h p blocked
  have unused : p ∉ xs := by intro hit; have := (ok p hit).2.2.2; simp_all
  apply sortedWitness (xs:=p::xs) (List.nodup_cons.mpr ⟨unused,nd⟩) (by simp only [List.sum_cons]; omega)
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨pos,lt,color⟩
  · obtain ⟨hp',hl,hc,_⟩:=ok v hv
    exact ⟨hp',hl,hc⟩

theorem conflict {n left a b c : Nat} (dead : left &&& a &&& b &&& c ≠ 0) : ¬Fits P n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,pred,ha,hb,hc⟩
  obtain ⟨p,hp⟩ := Nat.exists_testBit_of_ne_zero dead
  simp only [Nat.testBit_and,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hl,aa⟩,bb⟩,cc⟩ := hp
  obtain ⟨pos,lt⟩:=bounds p hl
  rcases all (f p) with first | second | third
  · exact no (deny ha hl pos lt first aa)
  · exact no (deny hb hl pos lt second bb)
  · exact no (deny hc hl pos lt third cc)

theorem branch {n left a b c p} (mem : left.testBit p=true)
    (h₁ : a.testBit p=false → ¬Fits P n (clear left p) (a ||| (a >>> p)) b c)
    (h₂ : b.testBit p=false → ¬Fits P n (clear left p) a (b ||| (b >>> p)) c)
    (h₃ : c.testBit p=false → ¬Fits P n (clear left p) a b (c ||| (c >>> p))) :
    ¬Fits P n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,pred,ha,hb,hc⟩
  obtain ⟨pos,lt⟩:=bounds p mem
  have smaller : ∀ x, (clear left p).testBit x=true → 0<x ∧ x<n := by
    intro x hx; rw [clear_at,Bool.and_eq_true] at hx; exact bounds x hx.1
  rcases all (f p) with first | second | third
  · cases e : a.testBit p with
    | true => exact no (deny ha mem pos lt first e)
    | false => exact h₁ e ⟨smaller,f,i,j,k,all,no,pred,update ha mem pos lt first,idle hb p,idle hc p⟩
  · cases e : b.testBit p with
    | true => exact no (deny hb mem pos lt second e)
    | false => exact h₂ e ⟨smaller,f,i,j,k,all,no,pred,idle ha p,update hb mem pos lt second,idle hc p⟩
  · cases e : c.testBit p with
    | true => exact no (deny hc mem pos lt third e)
    | false => exact h₃ e ⟨smaller,f,i,j,k,all,no,pred,idle ha p,idle hb p,update hc mem pos lt third⟩

def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
theorem initial {n} (closed : ¬Fits P n (domain n) (2^n) (2^n) (2^n)) : ∀ f, P f → ¬TargetSums.Represented n f → False := by
  intro f pred no
  have supply (color : Fin 3) : Supply n f color (domain n) (2^n) := by
    intro x hx
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hx
    exact ⟨[],by simp,by simp_all,by simp⟩
  apply closed
  refine ⟨?_,f,0,1,2,by decide,no,pred,supply 0,supply 1,supply 2⟩
  intro x h
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega
end KFast961KPalette

namespace KFast961KPalette
variable {P : (Nat → Fin 3) → Prop}

private theorem swapAB {n l a b c} : Fits P n l a b c → Fits P n l b a c := by
  rintro ⟨bounds,f,i,j,k,all,no,pred,sa,sb,sc⟩
  exact ⟨bounds,f,j,i,k,fun z => by rcases all z with h|h|h <;> simp_all,no,pred,sb,sa,sc⟩
private theorem swapAC {n l a b c} : Fits P n l a b c → Fits P n l c b a := by
  rintro ⟨bounds,f,i,j,k,all,no,pred,sa,sb,sc⟩
  exact ⟨bounds,f,k,j,i,fun z => by rcases all z with h|h|h <;> simp_all,no,pred,sc,sb,sa⟩
private theorem swapBC {n l a b c} : Fits P n l a b c → Fits P n l a c b := by
  rintro ⟨bounds,f,i,j,k,all,no,pred,sa,sb,sc⟩
  exact ⟨bounds,f,i,k,j,fun z => by rcases all z with h|h|h <;> simp_all,no,pred,sa,sc,sb⟩

abbrev next (m p : Nat) := m ||| (m >>> p)
def pick (left a b c : Nat) : Nat :=
  let pair := left &&& ((a &&& b) ||| (b &&& c) ||| (a &&& c))
  let one := left &&& (a ||| b ||| c)
  let mask := if pair != 0 then pair else if one != 0 then one else left
  KFast961Axis.low mask

theorem split {n left a b c p} (mem : left.testBit p=true)
    (one : a.testBit p=false → ¬Fits P n (clear left p) (next a p) b c)
    (two : b≠a → b.testBit p=false → ¬Fits P n (clear left p) a (next b p) c)
    (three : c≠a → c≠b → c.testBit p=false → ¬Fits P n (clear left p) a b (next c p)) :
    ¬Fits P n left a b c := by
  have second : b.testBit p=false → ¬Fits P n (clear left p) a (next b p) c := by
    by_cases eq : b=a
    · subst b; exact fun e h => one e (swapAB h)
    · exact two eq
  apply branch mem one second
  intro e h
  by_cases ea : c=a
  · subst c; exact one e (swapAC h)
  by_cases eb : c=b
  · subst c; exact second e (swapBC h)
  exact three ea eb e h

end KFast961KPalette

namespace KFast961KPalette
open KFast961Aux
structure Rule where
  a : Nat
  b : Nat
  c : Nat
def HasBits (q : Nat) (f : Nat → Fin 3) (k : Fin 3) (m : Nat) : Prop :=
  ∀ h, m.testBit h=true → SumAt f k (domain q) (q-h)
def Has (q : Nat) (f : Nat → Fin 3) (r : Rule) : Prop :=
  ∃ i j k : Fin 3, (∀ z, z=i ∨ z=j ∨ z=k) ∧ HasBits q f i r.a ∧ HasBits q f j r.b ∧ HasBits q f k r.c
def Miss (q : Nat) (rules : List Rule) (f : Nat → Fin 3) := ∀ r∈rules, ¬Has q f r

theorem mem_dom {x n : Nat} (pos : 0<x) (lt : x<n) : (domain n).testBit x=true := by
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem from_supply {q f k l m s} (sub : s &&& m=s)
    (supply : Supply q f k l m) : HasBits q f k s := by
  intro h hit
  have eq := congrArg (fun v : Nat => v.testBit h) sub
  simp [Nat.testBit_and,hit] at eq
  obtain ⟨xs,nd,total,mem⟩ := supply h eq
  refine ⟨xs,nd,by omega,?_⟩
  intro v hv
  obtain ⟨lo,hi,col,_⟩ := mem v hv
  exact ⟨mem_dom lo hi,col⟩

def hasMatch (a b c : Nat) (r : Rule) : Bool :=
  r.a &&& a == r.a && r.b &&& b == r.b && r.c &&& c == r.c

theorem match_sound {q f i j k l a b c r}
    (all : ∀ z : Fin 3, z=i ∨ z=j ∨ z=k)
    (sa : Supply q f i l a) (sb : Supply q f j l b) (sc : Supply q f k l c)
    (m : hasMatch a b c r=true) : Has q f r := by
  simp only [hasMatch,Bool.and_eq_true,beq_iff_eq] at m
  exact ⟨i,j,k,all,from_supply m.1.1 sa,from_supply m.1.2 sb,from_supply m.2 sc⟩

def found (a b c : Nat) (r : Rule) := hasMatch a b c r || hasMatch a c b r || hasMatch b a c r ||
  hasMatch b c a r || hasMatch c a b r || hasMatch c b a r

theorem found_dead {q l a b c r rs} (mem : r∈rs) (m : found a b c r=true) : ¬ Fits (Miss q rs) q l a b c := by
  rintro ⟨_,f,i,j,k,all,_,bad,sa,sb,sc⟩
  apply bad r mem
  simp only [found,Bool.or_eq_true] at m
  rcases m with (((((e|e)|e)|e)|e)|e)
  · exact match_sound all sa sb sc e
  · exact match_sound (fun z => by rcases all z with eq|eq|eq <;> simp_all) sa sc sb e
  · exact match_sound (fun z => by rcases all z with eq|eq|eq <;> simp_all) sb sa sc e
  · exact match_sound (fun z => by rcases all z with eq|eq|eq <;> simp_all) sb sc sa e
  · exact match_sound (fun z => by rcases all z with eq|eq|eq <;> simp_all) sc sa sb e
  · exact match_sound (fun z => by rcases all z with eq|eq|eq <;> simp_all) sc sb sa e

theorem covering {q rs} (dead : ¬ Fits (Miss q rs) q (domain q) (2^q) (2^q) (2^q)) (f : Nat → Fin 3)
    (no : ¬TargetSums.Represented q f) : ∃ r∈rs, Has q f r := by
  apply Classical.byContradiction; intro avoid
  exact initial dead f (fun r hr h => avoid ⟨r,hr,h⟩) no

end KFast961KPalette
namespace KFast961KPalette
open KFast961Aux

def indices (q m : Nat) := (List.range (q+1)).filter (fun j => m.testBit j)
def spread (q d m : Nat) := weights d (indices q m)

private theorem sum_bound {x : Nat} {xs : List Nat} (hx : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|mem
    · omega
    · have := ih mem; omega

theorem localize {d lim j : Nat} {f : Nat → Fin 3} {c : Fin 3}
    (s : SumAt f c (outside d lim) (d*j)) : SumAt f c (outside d (d*j)) (d*j) := by
  obtain ⟨xs,nd,sm,ok⟩ := s
  refine ⟨xs,nd,sm,?_⟩
  intro v hv
  obtain ⟨bit,col⟩ := ok v hv
  rw [outside,mask_mem,List.mem_filter] at bit
  have rem := of_decide_eq_true bit.2
  have le := sum_bound hv
  have ne : v≠d*j := fun e => rem (e ▸ ⟨j,rfl⟩)
  refine ⟨?_,col⟩
  rw [outside,mask_mem,List.mem_filter]
  exact ⟨List.mem_range.mpr (by omega),decide_eq_true rem⟩

theorem apply_rule {q d lim : Nat} {r : Rule} {f : Nat → Fin 3} (hd : 0<d)
    (pat : Has q (fun x => f (d*x)) r)
    (out : ¬Possible (outside d lim) (spread q d r.a) (spread q d r.b) (spread q d r.c)) :
    TargetSums.Represented (d*q) f := by
  apply Classical.byContradiction; intro no
  obtain ⟨i,j,k,colors,ai,aj,ak⟩ := pat
  have avoid {t m} (h : HasBits q (fun x => f (d*x)) t m) : Safe f t (outside d lim) (spread q d m) := by
    intro v bit rep
    rw [spread,weights,mask_mem] at bit
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp bit
    rw [indices,List.mem_filter] at hj
    have jq := List.mem_range.mp hj.1
    have le : j≤q := by omega
    exact no (join hd (Nat.sub_add_cancel le) le (h j hj.2) (localize rep))
  exact out ⟨f,i,j,k,colors,avoid ai,avoid aj,avoid ak⟩

theorem reduce {q d lim : Nat} {rs : List Rule} (hd : 0<d)
    (cov : ∀ f, ¬TargetSums.Represented q f → ∃ r∈rs,Has q f r)
    (proofs : ∀ r∈rs, ¬Possible (outside d lim) (spread q d r.a) (spread q d r.b) (spread q d r.c)) :
    ¬TargetSums.Avoidable (d*q) 3 := by
  rintro ⟨f,no⟩
  let a := fun x => f (d*x)
  have axisNo : ¬TargetSums.Represented q a := by
    rintro ⟨c,xs,order,mem,sm⟩
    apply axis_free hd no
    refine ⟨c,xs,order.imp Nat.ne_of_lt,sm,?_⟩
    intro x hit
    obtain ⟨lo,hi,col⟩ := mem x hit
    exact ⟨mem_dom lo hi,col⟩
  obtain ⟨r,hr,pat⟩ := cov a axisNo
  exact no (apply_rule hd pat (proofs r hr))

end KFast961KPalette
namespace KFast961KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  KFast961Axis.low (if f=0 then l else f)

def walk (rs : List Rule) (bits : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0,_,_,_,_,_ => none
  | d+1,l,a,b,c,t =>
    if l &&& a &&& b &&& c != 0 then some t else
    if t.testBit 0 then
      let idx := (t >>> 1) % (2^bits)
      match rs[idx]? with
      | none => none
      | some r => if found a b c r then some (t >>> (bits+1)) else none
    else
      let p := fixedPoint l a b c
      let nl := clear l p
      if l.testBit p then
        (if a.testBit p then some (t >>> 1) else walk rs bits d nl (next a p) b c (t >>> 1)).bind fun u =>
          (if b==a || b.testBit p then some u else walk rs bits d nl a (next b p) c u).bind fun v =>
            if c==a || c==b || c.testBit p then some v else walk rs bits d nl a b (next c p) v
      else none

private theorem bind_ok {w : Option Nat} {f : Nat → Option Nat} {z}
    (h : w.bind f = some z) : ∃ v, w=some v ∧ f v=some z := by
  cases w with
  | none => contradiction
  | some v => exact ⟨v,rfl,h⟩

theorem walk_sound {rs bits} (depth l a b c t out : Nat)
    (ok : walk rs bits depth l a b c t=some out) (q : Nat) : ¬Fits (Miss q rs) q l a b c := by
  induction depth generalizing l a b c t out with
  | zero => contradiction
  | succ d ih =>
    simp only [walk] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    split at ok
    · split at ok
      · contradiction
      · rename_i r foundRule
        split at ok
        · apply found_dead (List.mem_of_getElem? foundRule) ‹found a b c r=true›
        · contradiction
    · split at ok
      · obtain ⟨u,au,rest⟩ := bind_ok ok
        obtain ⟨v,bv,cv⟩ := bind_ok rest
        apply split ‹Nat.testBit _ _ = true›
        · intro e; apply ih; simpa only [e,Bool.false_eq_true,ite_false] using au
        · intro ne e; apply ih; simpa [ne,e] using bv
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cv
      · contradiction
end KFast961KPalette
namespace Palette961
private abbrev u0 : Nat := 0x1fffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffe
private abbrev u7 : Nat := 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u15 : Nat := 0x2000000040000000000000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000000000010000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u28 : Nat := 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000000000000000000000000000000000000000000000000000
private abbrev u29 : Nat := 0x2000000000000000000000000000000200000000000000000000000000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u30 : Nat := 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u31 : Nat := 0x2000000000000000000000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000004000000080000000
private abbrev u32 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u129 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000800000000000000000000004000000080000000
private abbrev u130 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000000000000000000000000000000000000
private abbrev u131 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000800000010000000000000000000000000000000
private abbrev u132 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000400000008000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u133 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000008000000100000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000040000000000000000000000000000000000000000000000
private abbrev u134 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000000000000000000000000000000000000000000000000000000000020000000400000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u135 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000400000000000000100000002000000040000000800000000000000200000000000000080000000
private abbrev u136 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000800000000000000200000000000000000000000000000000000000000000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u137 : Nat := 0x2000000040000000000000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000000000000400000008000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u138 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000800000010000000000000000000000000000001000000020000000000000008000000100000000000000040000000000000010000000200000004000000080000000
private abbrev u139 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000000000000000000000000000000200000004000000080000000000000000000000400000008000000100000002000000000000000000000010000000200000004000000080000000
private abbrev u140 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000
private abbrev u141 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u142 : Nat := 0x2000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000
private abbrev u143 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000200000004000000080000000
private abbrev u144 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000000000000200000004000000080000000
private abbrev u145 : Nat := 0x2000000000000000800000010000000000000000000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000000000010000000000000000000000000000000
private abbrev u146 : Nat := 0x2000000000000000000000000000000000000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000010000000200000000000000080000000
private abbrev u147 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000002000000040000000800000000000000200000004000000080000000
private abbrev u148 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000800000000000000200000000000000000000000
private abbrev u149 : Nat := 0x2000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000001000000000000000000000000000000100000002000000000000000000000010000000200000000000000000000000
private abbrev u150 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u151 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u152 : Nat := 0x2000000040000000000000010000000200000004000000080000000000000020000000400000008000000100000002000000040000000800000010000000200000004000000000000001000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u153 : Nat := 0x2000000000000000000000000000000000000000000000000000001000000020000000000000008000000000000002000000000000000000000010000000000000004000000080000001000000020000000000000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u154 : Nat := 0x2000000000000000000000000000000000000004000000000000000000000000000000400000000000000100000000000000040000000800000000000000200000000000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u155 : Nat := 0x2000000040000000800000010000000000000000000000080000001000000020000000400000008000000100000002000000040000000000000010000000200000004000000080000001000000020000000400000008000000000000000000000040000000800000010000000200000000000000000000000
private abbrev u156 : Nat := 0x2000000000000000000000010000000000000000000000000000001000000000000000000000008000000100000000000000000000000800000010000000000000004000000080000001000000000000000400000008000000100000002000000040000000800000000000000200000004000000080000000
private abbrev u157 : Nat := 0x2000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000002000000040000000000000000000000200000004000000080000000000000020000000400000008000000000000002000000040000000800000000000000200000004000000080000000
private abbrev u158 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000010000000000000004000000000000000000000020000000400000000000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u159 : Nat := 0x2000000000000000000000000000000000000000000000080000000000000000000000000000008000000000000000000000000000000000000000000000200000000000000000000001000000020000000000000008000000100000000000000040000000800000000000000200000004000000080000000
private abbrev u160 : Nat := 0x2000000000000000800000000000000200000004000000080000000000000000000000400000000000000100000002000000040000000800000010000000200000004000000000000000000000020000000400000000000000100000000000000040000000800000000000000000000000000000000000000
private abbrev u161 : Nat := 0x2000000000000000800000000000000000000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000010000000200000004000000080000000
private abbrev u162 : Nat := 0x2000000000000000800000000000000000000000000000000000000000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u163 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000008000000100000000000000000000000800000000000000200000000000000080000001000000020000000400000000000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u164 : Nat := 0x2000000000000000000000000000000000000004000000000000001000000020000000000000000000000000000002000000040000000000000010000000000000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u165 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000100000002000000040000000800000010000000200000000000000080000000
private abbrev u166 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000020000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u167 : Nat := 0x2000000000000000000000000000000200000000000000080000000000000000000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000100000002000000000000000800000010000000200000004000000080000000
private abbrev u168 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000002000000040000000000000000000000200000000000000000000000000000020000000400000008000000000000000000000040000000800000000000000200000004000000080000000
private abbrev u169 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000008000000100000000000000000000000000000010000000000000000000000080000001000000000000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u170 : Nat := 0x2000000040000000800000010000000000000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u171 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000040000000000000000000000200000004000000000000001000000000000000000000008000000100000002000000000000000800000010000000200000004000000080000000
private abbrev u172 : Nat := 0x2000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000002000000000000000800000010000000000000004000000080000000000000000000000400000000000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u173 : Nat := 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u174 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000002000000000000000000000010000000000000000000000080000000000000020000000400000000000000100000002000000000000000800000010000000000000004000000080000000
private abbrev u175 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000020000000000000000000000100000000000000040000000000000000000000200000000000000000000001000000000000000400000008000000000000002000000040000000000000010000000000000004000000080000000
private abbrev u176 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000000000000800000000000000200000000000000080000001000000020000000400000000000000100000000000000040000000800000010000000200000004000000080000000
private abbrev u177 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000002000000000000000000000010000000000000004000000080000000000000020000000000000008000000100000000000000040000000000000010000000200000004000000080000000
private abbrev u178 : Nat := 0x2000000040000000000000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000000000000000000000000000000000000000000000000000000000000
private abbrev u179 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000008000000100000002000000040000000800000000000000200000000000000000000000
private abbrev u180 : Nat := 0x2000000000000000000000000000000000000000000000080000001000000000000000400000000000000000000000000000040000000000000010000000200000004000000000000000000000020000000400000008000000100000002000000000000000800000010000000000000000000000000000000
private abbrev u181 : Nat := 0x2000000000000000000000000000000000000000000000080000000000000020000000000000000000000000000000000000000000000000000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u182 : Nat := 0x2000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u183 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000000000000000000010000000000000004000000000000001000000020000000400000000000000100000002000000040000000800000000000000200000000000000080000000
private abbrev u184 : Nat := 0x2000000040000000000000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000000000010000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000080000000
private abbrev u185 : Nat := 0x2000000000000000000000000000000000000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u186 : Nat := 0x2000000000000000000000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000
private abbrev u187 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000040000000000000000000000200000000000000000000000000000020000000400000008000000000000002000000040000000800000000000000200000004000000080000000
private abbrev u188 : Nat := 0x2000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000800000010000000000000000000000080000001000000000000000400000008000000100000000000000040000000800000010000000000000004000000080000000
private abbrev u189 : Nat := 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000000000000000000000000000000000000000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000000000000000000000000000
private abbrev u190 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000002000000000000000800000010000000000000000000000080000000000000020000000400000000000000100000002000000040000000800000010000000000000004000000080000000
private abbrev u191 : Nat := 0x2000000000000000000000000000000000000000000000080000001000000000000000000000008000000000000000000000040000000000000000000000200000004000000000000001000000020000000000000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u192 : Nat := 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000000000000000000000000000000000000000000000000000000000000
private abbrev u193 : Nat := 0x2000000000000000800000000000000000000004000000000000001000000000000000400000000000000100000002000000040000000800000000000000200000000000000080000001000000020000000400000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u194 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000040000000800000000000000200000000000000000000000000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u195 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000020000000000000008000000000000000000000000000000000000010000000000000004000000080000000000000020000000000000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u196 : Nat := 0x2000000000000000000000000000000000000000000000080000000000000000000000400000000000000100000000000000040000000000000010000000000000004000000000000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000
private abbrev u197 : Nat := 0x2000000000000000000000000000000200000000000000000000000000000020000000000000008000000000000002000000000000000800000000000000200000000000000080000000000000020000000000000008000000000000002000000040000000800000000000000200000004000000080000000
end Palette961
open Palette961
namespace Palette961
def rules : List KFast961KPalette.Rule := [
  KFast961KPalette.Rule.mk 0x80002026 0x8000ffe0 0x80040130,
  KFast961KPalette.Rule.mk 0x80000e00 0x80300840 0x80500c00,
  KFast961KPalette.Rule.mk 0x800145ea 0x802282aa 0xdffff600,
  KFast961KPalette.Rule.mk 0x80071b5e 0x8018e79e 0xffffff80,
  KFast961KPalette.Rule.mk 0x80001080 0x80081000 0x81081080,
  KFast961KPalette.Rule.mk 0x8000804e 0x8001014e 0xb3ffffd0,
  KFast961KPalette.Rule.mk 0x82aaaaba 0x88555ffe 0xffffe000,
  KFast961KPalette.Rule.mk 0x800020ee 0x800808a8 0x81009198,
  KFast961KPalette.Rule.mk 0x8002aaaa 0x80055eaa 0xdeffd800,
  KFast961KPalette.Rule.mk 0x81a97bfe 0x8456bffe 0xffff8000,
  KFast961KPalette.Rule.mk 0x848ceeee 0x9913777e 0xf3fffffc,
  KFast961KPalette.Rule.mk 0xf3fdfe78 0x913377ee 0x840ceeee,
  KFast961KPalette.Rule.mk 0x80094dfe 0x82209b6e 0xae5fcd60,
  KFast961KPalette.Rule.mk 0x88555ffe 0xa2aaaabe 0xdffd8000,
  KFast961KPalette.Rule.mk 0x8aaaaaae 0xa0555ffe 0xdffd8000,
  KFast961KPalette.Rule.mk 0x802b23fe 0x80c4defe 0xfffffff8,
  KFast961KPalette.Rule.mk 0x8072bdfe 0x858d7ffe 0xffff8000,
  KFast961KPalette.Rule.mk 0x80555ffa 0x8aaaaaae 0xffffe000,
  KFast961KPalette.Rule.mk 0x80d55ffe 0x8a2aabbe 0xffffe000,
  KFast961KPalette.Rule.mk 0x804c8e6e 0x803137fe 0xf7fff400,
  KFast961KPalette.Rule.mk 0x8024d3be 0x900b65fe 0xfffff800,
  KFast961KPalette.Rule.mk 0x80492db6 0x809496d6 0xffffff80,
  KFast961KPalette.Rule.mk 0x8052bd7e 0x80296b5e 0xdfffff00,
  KFast961KPalette.Rule.mk 0x800103e8 0x8345cfb0 0x8280aaaa,
  KFast961KPalette.Rule.mk 0x80555ffe 0xaaaaaaaa 0xdffd8000,
  KFast961KPalette.Rule.mk 0x80515dea 0xdffd8006 0x82aaaaaa,
  KFast961KPalette.Rule.mk 0x80555ffe 0x8aaaaaaa 0xffffe000,
  KFast961KPalette.Rule.mk 0x80448eee 0x81033776 0xffe0fff0,
  KFast961KPalette.Rule.mk 0x805b2df6 0x8324dbfe 0xffffff00,
  KFast961KPalette.Rule.mk 0xa55ebc00 0x80568ffe 0x80a16bfe,
  KFast961KPalette.Rule.mk 0x82555ffe 0x88aaaaee 0xffffe000,
  KFast961KPalette.Rule.mk 0x905fcffe 0xcf30fffe 0xa5ef7bde]
end Palette961
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette961
open KFast961KPalette
private theorem h6 : ¬Fits (Miss 31 rules) 31 0x7fffff80 0xfffffc00 0x80000000 0x80000000 := walk_sound (bits:=5) 20 _ _ _ _ 0xc00129c0030048247890000c1d92270000810482c00224020004810209008900008104804b048004080c0000300209e0096110200104b000022c0802082c08004585000204000 0 (by decide +kernel) 31
private theorem h7 : ¬Fits (Miss 31 rules) 31 0x7fffff80 0xffff0000 0x82000000 0x80000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x12090e000060c02003009090024000480004080000030600600e003900000a022000c02800030e04000204080244016081c000081020081408000 0 (by decide +kernel) 31
private theorem h5 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xffff0000 0x80000000 0x80000000 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h10 : ¬Fits (Miss 31 rules) 31 0x7bffff80 0xffff8000 0x84000000 0x80000020 := walk_sound (bits:=5) 19 _ _ _ _ 0x162c4c90b16020901200081016008048f0900240095a0002400c18024048b000122104081090584812009005a00006000 0 (by decide +kernel) 31
private theorem h11 : ¬Fits (Miss 31 rules) 31 0x7bffff80 0xffe00000 0x86100000 0x80000020 := walk_sound (bits:=5) 21 _ _ _ _ 0x400012048700002000400010000090024000000000040800000002001000001c000 0 (by decide +kernel) 31
private theorem h12 : ¬Fits (Miss 31 rules) 31 0x7bffff80 0xffe00000 0x84000000 0x82000020 := walk_sound (bits:=5) 19 _ _ _ _ 0x20070000400100000000000090000480120482400060ac0004000e0e0000 0 (by decide +kernel) 31
private theorem h9 : ¬Fits (Miss 31 rules) 31 0x7bffffc0 0xffe00000 0x84000000 0x80000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact h12
private theorem h8 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xffe00000 0x84000000 0x80000000 := by
  apply split (p:=26) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xffe00000 : Nat).testBit 26 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x84000000 : Nat).testBit 26 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h9
private theorem h4 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xffe00000 0x80000000 0x80000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h5
  · intro e0 bit; exact h8
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h16 : ¬Fits (Miss 31 rules) 31 0x77ffff80 0xffffc000 0x88000000 0x80000010 := walk_sound (bits:=5) 19 _ _ _ _ 0xb0100800004040dc000480091b8002000120000527001381400064404e0000 0 (by decide +kernel) 31
private theorem h17 : ¬Fits (Miss 31 rules) 31 0x77ffff80 0xfff00000 0x8a200000 0x80000010 := walk_sound (bits:=5) 24 _ _ _ _ 0x241204800000012820201000600201ac6d63358dac6358dac66b1b58c0505028050002a20000 0 (by decide +kernel) 31
private theorem h18 : ¬Fits (Miss 31 rules) 31 0x77ffff80 0xfff00000 0x88000000 0x82000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x3000060c000004000000000000002401a28285e00a00f4100b0240008022011000 0 (by decide +kernel) 31
private theorem h15 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xfff00000 0x88000000 0x80000010 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h19 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xfe000000 0x8c400000 0x80000010 := walk_sound (bits:=5) 18 _ _ _ _ 0x48000000000000000001800000006000090480000048480240480020003c0000 0 (by decide +kernel) 31
private theorem h20 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xfe000000 0x88000000 0x84000010 := walk_sound (bits:=5) 21 _ _ _ _ 0x48000080000000000000032000480202240004812000000000003c0001e00001201201200000120000b0002c2c000000 0 (by decide +kernel) 31
private theorem h14 : ¬Fits (Miss 31 rules) 31 0x77ffffe0 0xfe000000 0x88000000 0x80000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h19
  · intro e0 e1 bit; exact h20
private theorem h13 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xfe000000 0x88000000 0x80000000 := by
  apply split (p:=27) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xfe000000 : Nat).testBit 27 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x88000000 : Nat).testBit 27 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h14
private theorem h3 : ¬Fits (Miss 31 rules) 31 0x7ffffff0 0xfe000000 0x80000000 0x80000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h13
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h24 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xfff80000 0x90000000 0x80000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x837800000000014820200000900000800002b00b0000102000102000030000009024048001000ac0000008000020404801020480012004000800123cb000902405800800014000000 0 (by decide +kernel) 31
private theorem h25 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xff000000 0x94800000 0x80000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x90000020000000000000ac000000600024040000800480000000900000240240002400090078b000040000 0 (by decide +kernel) 31
private theorem h26 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xff000000 0x90000000 0x84000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x2400000090000009000000000000000240480000c00000ac00000000048090000000057582c00058000000 0 (by decide +kernel) 31
private theorem h23 : ¬Fits (Miss 31 rules) 31 0x6fffffe0 0xff000000 0x90000000 0x80000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h24
  · intro e0 bit; exact h25
  · intro e0 e1 bit; exact h26
private theorem h28 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xf7800000 0x99000000 0x80000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x24000080000000000060120048000020002424270780002400902400120012000 0 (by decide +kernel) 31
private theorem h29 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xf0000000 0x9dc80000 0x80000008 := walk_sound (bits:=5) 16 _ _ _ _ 0x4800000000060000009000000c000000000000000 0 (by decide +kernel) 31
private theorem h30 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xf0000000 0x99000000 0x84000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x48000000009000120000000012024090000000000079e0005cf000004803c00001600000000 0 (by decide +kernel) 31
private theorem h27 : ¬Fits (Miss 31 rules) 31 0x6fffffe0 0xf0000000 0x99000000 0x80000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h28
  · intro e0 bit; exact h29
  · intro e0 e1 bit; exact h30
private theorem h32 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xf7800000 0x90000000 0x88000008 := walk_sound (bits:=5) 24 _ _ _ _ 0x240000000004800000000000009004e7a73c9cf4e78160001000244e020000000000000 0 (by decide +kernel) 31
private theorem h33 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xf0000000 0x94800000 0x88000008 := walk_sound (bits:=5) 16 _ _ _ _ 0x90000000000000300000000000200012000020000000000 0 (by decide +kernel) 31
private theorem h34 : ¬Fits (Miss 31 rules) 31 0x6fffffc0 0xf0000000 0x90000000 0x8c400008 := walk_sound (bits:=5) 20 _ _ _ _ 0x30000000000000b800170000001e0b0000b0000058000 0 (by decide +kernel) 31
private theorem h31 : ¬Fits (Miss 31 rules) 31 0x6fffffe0 0xf0000000 0x90000000 0x88000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h33
  · intro e0 e1 bit; exact h34
private theorem h22 : ¬Fits (Miss 31 rules) 31 0x6ffffff0 0xf0000000 0x90000000 0x80000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h27
  · intro e0 e1 bit; exact h31
private theorem h21 : ¬Fits (Miss 31 rules) 31 0x7ffffff0 0xf0000000 0x90000000 0x80000000 := by
  apply split (p:=28) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xf0000000 : Nat).testBit 28 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x90000000 : Nat).testBit 28 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h22
private theorem h2 : ¬Fits (Miss 31 rules) 31 0x7ffffff8 0xf0000000 0x80000000 0x80000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h21
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h38 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xdfec0000 0xa0000000 0x80000000 := walk_sound (bits:=5) 21 _ _ _ _ 0x220000905e0024004800089101400222804400200a000440088000000a000024000280011140a0a002200a000140006000480240000000c0120000002801100044000 0 (by decide +kernel) 31
private theorem h39 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xdd800000 0xa5000000 0x80000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x480000008004809000000000010000000012000009000000 0 (by decide +kernel) 31
private theorem h40 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xdd800000 0xa0000000 0x84000000 := walk_sound (bits:=5) 21 _ _ _ _ 0x240000000024000000000000024000120000000000000090001201200604800c00b412000024004800000 0 (by decide +kernel) 31
private theorem h37 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xdd800000 0xa0000000 0x80000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h40
private theorem h43 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xdec00000 0xaa000000 0x80000010 := walk_sound (bits:=5) 25 _ _ _ _ 0x110000001040000005ec7363998e6c7318e6c7331cd8e617af052f639b1ccc736398c7363998e6c730bc014050050044500000000048240030000140140050002202200014000 0 (by decide +kernel) 31
private theorem h44 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xd8000000 0xaf500000 0x80000010 := walk_sound (bits:=5) 20 _ _ _ _ 0x121900000001000000000000000000400000000000000000000000 0 (by decide +kernel) 31
private theorem h45 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xd8000000 0xaa000000 0x84000010 := walk_sound (bits:=5) 14 _ _ _ _ 0x18000000000000000001e000000000009090480000c0000000 0 (by decide +kernel) 31
private theorem h42 : ¬Fits (Miss 31 rules) 31 0x77ffffe0 0xd8000000 0xaa000000 0x80000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h41 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xd8000000 0xaa000000 0x80000000 := by
  apply split (p:=27) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xd8000000 : Nat).testBit 27 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xaa000000 : Nat).testBit 27 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h42
private theorem h48 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xdec00000 0xa0000014 0x88000000 := walk_sound (bits:=5) 25 _ _ _ _ 0x180000440000018080000ee67731dccee61dccee63b99dcc2f0a14ee67731dccee61dccee63b99dcc2f00a05002802228000000880018000000d826c0a028028022008800400200120000000004800140001400220044000 0 (by decide +kernel) 31
private theorem h49 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xd8000000 0xa5000014 0x88000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x30000009090000012000000000000048009000000000000000480 0 (by decide +kernel) 31
private theorem h50 : ¬Fits (Miss 31 rules) 31 0x77ffffc0 0xd8000000 0xa0000014 0x8c400000 := walk_sound (bits:=5) 16 _ _ _ _ 0x18000000001800606000400000000000000000000000000 0 (by decide +kernel) 31
private theorem h47 : ¬Fits (Miss 31 rules) 31 0x77ffffe0 0xd8000000 0xa0000014 0x88000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h48
  · intro e0 bit; exact h49
  · intro e0 e1 bit; exact h50
private theorem h46 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xd8000000 0xa0000000 0x88000000 := by
  apply split (p:=27) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xd8000000 : Nat).testBit 27 ≠ false) = true)) bit)
  · intro e0 bit; exact h47
  · intro e0 e1 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x88000000 : Nat).testBit 27 ≠ false) = true)) bit)
private theorem h36 : ¬Fits (Miss 31 rules) 31 0x7ffffff0 0xd8000000 0xa0000000 0x80000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h37
  · intro e0 bit; exact h41
  · intro e0 e1 bit; exact h46
private theorem h52 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xcc000000 0xb4000000 0x80000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x800000000000000180003000300000000000000000000000000000800000000000080018000000000000000000900000000000600800009000024000000 0 (by decide +kernel) 31
private theorem h54 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc6000000 0xbf400000 0x80000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x24004800000000000040240480904800400000000 0 (by decide +kernel) 31
private theorem h55 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xbffa0000 0x80000000 := walk_sound (bits:=5) 22 _ _ _ _ 0x80030300003000000020200000000300000020800100001600240c0059600b00000000902001000000200090200058200000400000 0 (by decide +kernel) 31
private theorem h56 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xbf400000 0x84000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x800009000000000000012000120004848480c0000000120000000000000000000 0 (by decide +kernel) 31
private theorem h53 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xc0000000 0xbf400000 0x80000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h54
  · intro e0 bit; exact h55
  · intro e0 e1 bit; exact h56
private theorem h58 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc6000000 0xb4000000 0x88000000 := walk_sound (bits:=5) 15 _ _ _ _ 0x48012000000000000000000000000012000900000000 0 (by decide +kernel) 31
private theorem h59 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xb5a00000 0x88000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x8000000000000000801200 0 (by decide +kernel) 31
private theorem h60 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xb4000000 0x8c400000 := walk_sound (bits:=5) 18 _ _ _ _ 0x800000000000000001200000000000 0 (by decide +kernel) 31
private theorem h57 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xc0000000 0xb4000000 0x88000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h51 : ¬Fits (Miss 31 rules) 31 0x7ffffff0 0xc0000000 0xb4000000 0x80000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h52
  · intro e0 bit; exact h53
  · intro e0 e1 bit; exact h57
private theorem h63 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xce600000 0xa0000000 0x90000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x8000000000000000000048000000000 0 (by decide +kernel) 31
private theorem h64 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xcc000000 0xa5000000 0x90000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x12000000000000000000003f00024000100000 0 (by decide +kernel) 31
private theorem h65 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xcc000000 0xa0000000 0x94800000 := walk_sound (bits:=5) 16 _ _ _ _ 0x0 0 (by decide +kernel) 31
private theorem h62 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xcc000000 0xa0000000 0x90000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h63
  · intro e0 bit; exact h64
  · intro e0 e1 bit; exact h65
private theorem h67 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc6000000 0xaa000000 0x90000000 := walk_sound (bits:=5) 14 _ _ _ _ 0x4848000000 0 (by decide +kernel) 31
private theorem h68 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xaf500000 0x90000000 := walk_sound (bits:=5) 17 _ _ _ _ 0x12003000000000c0000000 0 (by decide +kernel) 31
private theorem h69 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xaa000000 0x94800000 := walk_sound (bits:=5) 17 _ _ _ _ 0x30000000018000020000000048000000048024000000000 0 (by decide +kernel) 31
private theorem h66 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xc0000000 0xaa000000 0x90000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h67
  · intro e0 bit; exact h68
  · intro e0 e1 bit; exact h69
private theorem h71 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc6000000 0xa0000000 0x99000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x2400000000000000000000000120000000000000001201200000 0 (by decide +kernel) 31
private theorem h72 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xa5000000 0x99000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x480000000000012000080000 0 (by decide +kernel) 31
private theorem h73 : ¬Fits (Miss 31 rules) 31 0x7fffffc0 0xc0000000 0xa0000000 0x9dc80000 := walk_sound (bits:=5) 20 _ _ _ _ 0x30000002002000004001204800000 0 (by decide +kernel) 31
private theorem h70 : ¬Fits (Miss 31 rules) 31 0x7fffffe0 0xc0000000 0xa0000000 0x99000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h71
  · intro e0 bit; exact h72
  · intro e0 e1 bit; exact h73
private theorem h61 : ¬Fits (Miss 31 rules) 31 0x7ffffff0 0xc0000000 0xa0000000 0x90000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h62
  · intro e0 bit; exact h66
  · intro e0 e1 bit; exact h70
private theorem h35 : ¬Fits (Miss 31 rules) 31 0x7ffffff8 0xc0000000 0xa0000000 0x80000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h36
  · intro e0 bit; exact h51
  · intro e0 e1 bit; exact h61
private theorem h1 : ¬Fits (Miss 31 rules) 31 0x7ffffffc 0xc0000000 0x80000000 0x80000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h35
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h0 : ¬Fits (Miss 31 rules) 31 0x7ffffffe 0x80000000 0x80000000 0x80000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem coverage (f : Nat → Fin 3) (no : ¬TargetSums.Represented 31 f) : ∃ r∈rules,Has 31 f r := covering h0 f no
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part0
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45]
private def s0 : St := ⟨u0,u129,u130,u131⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u129 u130 u131 := h0
end Chunk961Part0
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked0 : ¬Possible u0 u129 u130 u131 := Chunk961Part0.result
theorem ans0 : ¬Possible (outside 31 961) (spread 31 31 0x80002026) (spread 31 31 0x8000ffe0) (spread 31 31 0x80040130) := checked0
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part1
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u132,u133,u134⟩
private def s1 : St := child s0 11 0
private def s2 : St := child s1 22 0
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 22 1
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 22 2
private theorem h4 : Dead s4 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 11 1
private def s6 : St := child s5 22 0
private theorem h6 : Dead s6 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 22 1
private theorem h7 : Dead s7 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 22 2
private theorem h8 : Dead s8 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 11 2
private theorem h9 : Dead s9 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u132 u133 u134 := h0
end Chunk961Part1
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked1 : ¬Possible u0 u132 u133 u134 := Chunk961Part1.result
theorem ans1 : ¬Possible (outside 31 961) (spread 31 31 0x80000e00) (spread 31 31 0x80300840) (spread 31 31 0x80500c00) := checked1
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part2
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81,90,99,108,117,126,135]
private def s0 : St := ⟨u0,u135,u136,u137⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u135 u136 u137 := h0
end Chunk961Part2
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked2 : ¬Possible u0 u135 u136 u137 := Chunk961Part2.result
theorem ans2 : ¬Possible (outside 31 961) (spread 31 31 0x800145ea) (spread 31 31 0x802282aa) (spread 31 31 0xdffff600) := checked2
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part3
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72]
private def s0 : St := ⟨u0,u138,u139,u28⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u138 u139 u28 := h0
end Chunk961Part3
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked3 : ¬Possible u0 u138 u139 u28 := Chunk961Part3.result
theorem ans3 : ¬Possible (outside 31 961) (spread 31 31 0x80071b5e) (spread 31 31 0x8018e79e) (spread 31 31 0xffffff80) := checked3
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part4
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [12,24,36,48,60,72,84,96,108]
private def s0 : St := ⟨u0,u140,u141,u142⟩
private def s1 : St := child s0 12 0
private def s2 : St := child s1 24 0
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 24 1
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 24 2
private theorem h4 : Dead s4 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=24) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 12 1
private def s6 : St := child s5 24 0
private theorem h6 : Dead s6 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 24 1
private theorem h7 : Dead s7 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 24 2
private theorem h8 : Dead s8 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=24) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 12 2
private theorem h9 : Dead s9 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u140 u141 u142 := h0
end Chunk961Part4
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked4 : ¬Possible u0 u140 u141 u142 := Chunk961Part4.result
theorem ans4 : ¬Possible (outside 31 961) (spread 31 31 0x80001080) (spread 31 31 0x80081000) (spread 31 31 0x81081080) := checked4
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part5
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22]
private def s0 : St := ⟨u0,u143,u144,u145⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u143 u144 u145 := h0
end Chunk961Part5
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked5 : ¬Possible u0 u143 u144 u145 := Chunk961Part5.result
theorem ans5 : ¬Possible (outside 31 961) (spread 31 31 0x8000804e) (spread 31 31 0x8001014e) (spread 31 31 0xb3ffffd0) := checked5
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part6
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u146,u29,u7⟩
private def s1 : St := child s0 10 0
private def s2 : St := child s1 20 0
private theorem h2 : Dead s2 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 20 1
private theorem h3 : Dead s3 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 20 2
private theorem h4 : Dead s4 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 10 1
private theorem h5 : Dead s5 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 10 2
private def s7 : St := child s6 20 0
private theorem h7 : Dead s7 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 20 1
private theorem h8 : Dead s8 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 20 2
private theorem h9 : Dead s9 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u146 u29 u7 := h0
end Chunk961Part6
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked6 : ¬Possible u0 u146 u29 u7 := Chunk961Part6.result
theorem ans6 : ¬Possible (outside 31 961) (spread 31 31 0x82aaaaba) (spread 31 31 0x88555ffe) (spread 31 31 0xffffe000) := checked6
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part7
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27]
private def s0 : St := ⟨u0,u147,u148,u149⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u147 u148 u149 := h0
end Chunk961Part7
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked7 : ¬Possible u0 u147 u148 u149 := Chunk961Part7.result
theorem ans7 : ¬Possible (outside 31 961) (spread 31 31 0x800020ee) (spread 31 31 0x800808a8) (spread 31 31 0x81009198) := checked7
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part8
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u150,u151,u152⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u150 u151 u152 := h0
end Chunk961Part8
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked8 : ¬Possible u0 u150 u151 u152 := Chunk961Part8.result
theorem ans8 : ¬Possible (outside 31 961) (spread 31 31 0x8002aaaa) (spread 31 31 0x80055eaa) (spread 31 31 0xdeffd800) := checked8
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part9
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u153,u154,u30⟩
private def s1 : St := child s0 11 0
private def s2 : St := child s1 22 0
private theorem h2 : Dead s2 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 22 1
private theorem h3 : Dead s3 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 22 2
private theorem h4 : Dead s4 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 11 1
private def s6 : St := child s5 22 0
private theorem h6 : Dead s6 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 22 1
private theorem h7 : Dead s7 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 22 2
private theorem h8 : Dead s8 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 11 2
private def s10 : St := child s9 22 0
private theorem h10 : Dead s10 := checked (fuel:=53) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 22 1
private theorem h11 : Dead s11 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 22 2
private theorem h12 : Dead s12 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u153 u154 u30 := h0
end Chunk961Part9
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked9 : ¬Possible u0 u153 u154 u30 := Chunk961Part9.result
theorem ans9 : ¬Possible (outside 31 961) (spread 31 31 0x81a97bfe) (spread 31 31 0x8456bffe) (spread 31 31 0xffff8000) := checked9
end Palette961
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked10 : ¬Possible u0 0x2000000000000000000000000000000000000004000000000000000000000020000000000000000000000000000002000000040000000000000000000000200000004000000080000000000000020000000400000008000000000000002000000040000000800000000000000200000004000000080000000 0x2000000000000000000000010000000200000000000000000000001000000000000000000000000000000100000000000000000000000800000010000000000000004000000080000001000000000000000400000008000000100000000000000040000000800000010000000200000004000000080000000 0x2000000040000000800000010000000000000000000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000000000000 := KFast961Aux.sound 30 _ _ _ _ [9,18,27,36,45,54,63,72] (by decide +kernel)
theorem ans10 : ¬Possible (outside 31 961) (spread 31 31 0x848ceeee) (spread 31 31 0x9913777e) (spread 31 31 0xf3fffffc) := checked10
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part11
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [14,28,42,56,70,84,98,112]
private def s0 : St := ⟨u0,u155,u156,u157⟩
private def s1 : St := child s0 14 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 14 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 14 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u155 u156 u157 := h0
end Chunk961Part11
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked11 : ¬Possible u0 u155 u156 u157 := Chunk961Part11.result
theorem ans11 : ¬Possible (outside 31 961) (spread 31 31 0xf3fdfe78) (spread 31 31 0x913377ee) (spread 31 31 0x840ceeee) := checked11
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part12
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u158,u159,u160⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u158 u159 u160 := h0
end Chunk961Part12
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked12 : ¬Possible u0 u158 u159 u160 := Chunk961Part12.result
theorem ans12 : ¬Possible (outside 31 961) (spread 31 31 0x80094dfe) (spread 31 31 0x82209b6e) (spread 31 31 0xae5fcd60) := checked12
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part13
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u29,u161,u15⟩
private def s1 : St := child s0 10 0
private def s2 : St := child s1 20 0
private theorem h2 : Dead s2 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 20 1
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 20 2
private theorem h4 : Dead s4 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 10 1
private def s6 : St := child s5 20 0
private theorem h6 : Dead s6 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 20 1
private theorem h7 : Dead s7 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 20 2
private theorem h8 : Dead s8 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 10 2
private def s10 : St := child s9 20 0
private theorem h10 : Dead s10 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 20 1
private theorem h11 : Dead s11 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 20 2
private theorem h12 : Dead s12 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u29 u161 u15 := h0
end Chunk961Part13
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked13 : ¬Possible u0 u29 u161 u15 := Chunk961Part13.result
theorem ans13 : ¬Possible (outside 31 961) (spread 31 31 0x88555ffe) (spread 31 31 0xa2aaaabe) (spread 31 31 0xdffd8000) := checked13
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part14
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u31,u162,u15⟩
private def s1 : St := child s0 10 0
private def s2 : St := child s1 20 0
private theorem h2 : Dead s2 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 20 1
private theorem h3 : Dead s3 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 20 2
private theorem h4 : Dead s4 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 10 1
private def s6 : St := child s5 20 0
private theorem h6 : Dead s6 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 20 1
private theorem h7 : Dead s7 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 20 2
private theorem h8 : Dead s8 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 10 2
private def s10 : St := child s9 20 0
private theorem h10 : Dead s10 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 20 1
private theorem h11 : Dead s11 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 20 2
private theorem h12 : Dead s12 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u31 u162 u15 := h0
end Chunk961Part14
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked14 : ¬Possible u0 u31 u162 u15 := Chunk961Part14.result
theorem ans14 : ¬Possible (outside 31 961) (spread 31 31 0x8aaaaaae) (spread 31 31 0xa0555ffe) (spread 31 31 0xdffd8000) := checked14
end Palette961
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked15 : ¬Possible u0 0x2000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000002000000000000000800000010000000000000000000000080000000000000000000000000000008000000100000002000000040000000800000010000000200000004000000080000000 0x2000000000000000000000000000000000000000000000000000000000000020000000400000000000000000000000000000040000000000000000000000200000004000000000000001000000020000000400000008000000000000002000000040000000800000010000000200000004000000080000000 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000000000000000000000 := KFast961Aux.sound 29 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans15 : ¬Possible (outside 31 961) (spread 31 31 0x802b23fe) (spread 31 31 0x80c4defe) (spread 31 31 0xfffffff8) := checked15
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part16
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u163,u164,u30⟩
private def s1 : St := child s0 11 0
private def s2 : St := child s1 22 0
private theorem h2 : Dead s2 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 22 1
private theorem h3 : Dead s3 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 22 2
private theorem h4 : Dead s4 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 11 1
private def s6 : St := child s5 22 0
private theorem h6 : Dead s6 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 22 1
private theorem h7 : Dead s7 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 22 2
private theorem h8 : Dead s8 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 11 2
private def s10 : St := child s9 22 0
private theorem h10 : Dead s10 := checked (fuel:=52) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 22 1
private theorem h11 : Dead s11 := checked (fuel:=50) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 22 2
private theorem h12 : Dead s12 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u163 u164 u30 := h0
end Chunk961Part16
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked16 : ¬Possible u0 u163 u164 u30 := Chunk961Part16.result
theorem ans16 : ¬Possible (outside 31 961) (spread 31 31 0x8072bdfe) (spread 31 31 0x858d7ffe) (spread 31 31 0xffff8000) := checked16
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part17
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u165,u31,u7⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private def s3 : St := child s2 20 0
private theorem h3 : Dead s3 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 20 1
private theorem h4 : Dead s4 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 20 2
private theorem h5 : Dead s5 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 10 2
private def s7 : St := child s6 20 0
private theorem h7 : Dead s7 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 20 1
private theorem h8 : Dead s8 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 20 2
private theorem h9 : Dead s9 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u165 u31 u7 := h0
end Chunk961Part17
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked17 : ¬Possible u0 u165 u31 u7 := Chunk961Part17.result
theorem ans17 : ¬Possible (outside 31 961) (spread 31 31 0x80555ffa) (spread 31 31 0x8aaaaaae) (spread 31 31 0xffffe000) := checked17
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part18
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u166,u167,u7⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u166 u167 u7 := h0
end Chunk961Part18
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked18 : ¬Possible u0 u166 u167 u7 := Chunk961Part18.result
theorem ans18 : ¬Possible (outside 31 961) (spread 31 31 0x80d55ffe) (spread 31 31 0x8a2aabbe) (spread 31 31 0xffffe000) := checked18
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part19
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80]
private def s0 : St := ⟨u0,u168,u169,u170⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u168 u169 u170 := h0
end Chunk961Part19
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked19 : ¬Possible u0 u168 u169 u170 := Chunk961Part19.result
theorem ans19 : ¬Possible (outside 31 961) (spread 31 31 0x804c8e6e) (spread 31 31 0x803137fe) (spread 31 31 0xf7fff400) := checked19
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part20
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [14,28,42,56,70,84,98,112,126]
private def s0 : St := ⟨u0,u171,u172,u173⟩
private def s1 : St := child s0 14 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 14 1
private theorem h2 : Dead s2 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 14 2
private theorem h3 : Dead s3 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u171 u172 u173 := h0
end Chunk961Part20
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked20 : ¬Possible u0 u171 u172 u173 := Chunk961Part20.result
theorem ans20 : ¬Possible (outside 31 961) (spread 31 31 0x8024d3be) (spread 31 31 0x900b65fe) (spread 31 31 0xfffff800) := checked20
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part21
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56]
private def s0 : St := ⟨u0,u174,u175,u28⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u174 u175 u28 := h0
end Chunk961Part21
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked21 : ¬Possible u0 u174 u175 u28 := Chunk961Part21.result
theorem ans21 : ¬Possible (outside 31 961) (spread 31 31 0x80492db6) (spread 31 31 0x809496d6) (spread 31 31 0xffffff80) := checked21
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part22
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [13,26,39,52,65,78,91,104]
private def s0 : St := ⟨u0,u176,u177,u178⟩
private def s1 : St := child s0 13 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 13 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 13 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u176 u177 u178 := h0
end Chunk961Part22
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked22 : ¬Possible u0 u176 u177 u178 := Chunk961Part22.result
theorem ans22 : ¬Possible (outside 31 961) (spread 31 31 0x8052bd7e) (spread 31 31 0x80296b5e) (spread 31 31 0xdfffff00) := checked22
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part23
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72]
private def s0 : St := ⟨u0,u179,u180,u181⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u179 u180 u181 := h0
end Chunk961Part23
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked23 : ¬Possible u0 u179 u180 u181 := Chunk961Part23.result
theorem ans23 : ¬Possible (outside 31 961) (spread 31 31 0x800103e8) (spread 31 31 0x8345cfb0) (spread 31 31 0x8280aaaa) := checked23
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part24
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u32,u182,u15⟩
private def s1 : St := child s0 10 0
private def s2 : St := child s1 20 0
private theorem h2 : Dead s2 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 20 1
private theorem h3 : Dead s3 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 20 2
private theorem h4 : Dead s4 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 10 1
private def s6 : St := child s5 20 0
private theorem h6 : Dead s6 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 20 1
private theorem h7 : Dead s7 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 20 2
private theorem h8 : Dead s8 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 10 2
private def s10 : St := child s9 20 0
private theorem h10 : Dead s10 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 20 1
private theorem h11 : Dead s11 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s12 : St := child s9 20 2
private theorem h12 : Dead s12 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u32 u182 u15 := h0
end Chunk961Part24
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked24 : ¬Possible u0 u32 u182 u15 := Chunk961Part24.result
theorem ans24 : ¬Possible (outside 31 961) (spread 31 31 0x80555ffe) (spread 31 31 0xaaaaaaaa) (spread 31 31 0xdffd8000) := checked24
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part25
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u183,u184,u185⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u183 u184 u185 := h0
end Chunk961Part25
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked25 : ¬Possible u0 u183 u184 u185 := Chunk961Part25.result
theorem ans25 : ¬Possible (outside 31 961) (spread 31 31 0x80515dea) (spread 31 31 0xdffd8006) (spread 31 31 0x82aaaaaa) := checked25
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part26
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u32,u186,u7⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private def s3 : St := child s2 20 0
private theorem h3 : Dead s3 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 20 1
private theorem h4 : Dead s4 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 20 2
private theorem h5 : Dead s5 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 10 2
private def s7 : St := child s6 20 0
private theorem h7 : Dead s7 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 20 1
private theorem h8 : Dead s8 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 20 2
private theorem h9 : Dead s9 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u32 u186 u7 := h0
end Chunk961Part26
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked26 : ¬Possible u0 u32 u186 u7 := Chunk961Part26.result
theorem ans26 : ¬Possible (outside 31 961) (spread 31 31 0x80555ffe) (spread 31 31 0x8aaaaaaa) (spread 31 31 0xffffe000) := checked26
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part27
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72]
private def s0 : St := ⟨u0,u187,u188,u189⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u187 u188 u189 := h0
end Chunk961Part27
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked27 : ¬Possible u0 u187 u188 u189 := Chunk961Part27.result
theorem ans27 : ¬Possible (outside 31 961) (spread 31 31 0x80448eee) (spread 31 31 0x81033776) (spread 31 31 0xffe0fff0) := checked27
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part28
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u190,u191,u192⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u190 u191 u192 := h0
end Chunk961Part28
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked28 : ¬Possible u0 u190 u191 u192 := Chunk961Part28.result
theorem ans28 : ¬Possible (outside 31 961) (spread 31 31 0x805b2df6) (spread 31 31 0x8324dbfe) (spread 31 31 0xffffff00) := checked28
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part29
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u193,u194,u195⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u193 u194 u195 := h0
end Chunk961Part29
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked29 : ¬Possible u0 u193 u194 u195 := Chunk961Part29.result
theorem ans29 : ¬Possible (outside 31 961) (spread 31 31 0xa55ebc00) (spread 31 31 0x80568ffe) (spread 31 31 0x80a16bfe) := checked29
end Palette961
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk961Part30
open KFast961Aux KFast961AuxP KFast961Axis KFast961Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140,150]
private def s0 : St := ⟨u0,u196,u197,u7⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private def s3 : St := child s2 20 0
private theorem h3 : Dead s3 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 20 1
private theorem h4 : Dead s4 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 20 2
private theorem h5 : Dead s5 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 10 2
private def s7 : St := child s6 20 0
private theorem h7 : Dead s7 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 20 1
private theorem h8 : Dead s8 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 20 2
private theorem h9 : Dead s9 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u196 u197 u7 := h0
end Chunk961Part30
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked30 : ¬Possible u0 u196 u197 u7 := Chunk961Part30.result
theorem ans30 : ¬Possible (outside 31 961) (spread 31 31 0x82555ffe) (spread 31 31 0x88aaaaee) (spread 31 31 0xffffe000) := checked30
end Palette961
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette961
open KFast961Aux KFast961KPalette
private theorem checked31 : ¬Possible u0 0x2000000000000000000000010000000000000000000000000000000000000000000000400000000000000100000002000000040000000800000010000000200000004000000000000000000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000 0x2000000040000000000000000000000200000004000000080000001000000000000000000000008000000100000000000000000000000000000000000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000 0x2000000000000000800000000000000000000004000000000000001000000020000000400000008000000000000002000000040000000800000010000000000000004000000080000001000000020000000000000008000000100000002000000040000000000000010000000200000004000000080000000 := KFast961Aux.sound 27 _ _ _ _ [4,8,12,16,20,24,28,32] (by decide +kernel)
theorem ans31 : ¬Possible (outside 31 961) (spread 31 31 0x905fcffe) (spread 31 31 0xcf30fffe) (spread 31 31 0xa5ef7bde) := checked31
end Palette961
set_option maxRecDepth 40000
namespace Palette961
open KFast961Aux KFast961KPalette
def group0 : List Rule := [Rule.mk 0x80002026 0x8000ffe0 0x80040130,Rule.mk 0x80000e00 0x80300840 0x80500c00,Rule.mk 0x800145ea 0x802282aa 0xdffff600,Rule.mk 0x80071b5e 0x8018e79e 0xffffff80,Rule.mk 0x80001080 0x80081000 0x81081080,Rule.mk 0x8000804e 0x8001014e 0xb3ffffd0,Rule.mk 0x82aaaaba 0x88555ffe 0xffffe000,Rule.mk 0x800020ee 0x800808a8 0x81009198]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 31 961) (spread 31 31 r.a) (spread 31 31 r.b) (spread 31 31 r.c) := by
  simp only [group0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans0
  · exact ans1
  · exact ans2
  · exact ans3
  · exact ans4
  · exact ans5
  · exact ans6
  · exact ans7
end Palette961
set_option maxRecDepth 40000
namespace Palette961
open KFast961Aux KFast961KPalette
def group8 : List Rule := [Rule.mk 0x8002aaaa 0x80055eaa 0xdeffd800,Rule.mk 0x81a97bfe 0x8456bffe 0xffff8000,Rule.mk 0x848ceeee 0x9913777e 0xf3fffffc,Rule.mk 0xf3fdfe78 0x913377ee 0x840ceeee,Rule.mk 0x80094dfe 0x82209b6e 0xae5fcd60,Rule.mk 0x88555ffe 0xa2aaaabe 0xdffd8000,Rule.mk 0x8aaaaaae 0xa0555ffe 0xdffd8000,Rule.mk 0x802b23fe 0x80c4defe 0xfffffff8]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 31 961) (spread 31 31 r.a) (spread 31 31 r.b) (spread 31 31 r.c) := by
  simp only [group8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans8
  · exact ans9
  · exact ans10
  · exact ans11
  · exact ans12
  · exact ans13
  · exact ans14
  · exact ans15
end Palette961
set_option maxRecDepth 40000
namespace Palette961
open KFast961Aux KFast961KPalette
def group16 : List Rule := [Rule.mk 0x8072bdfe 0x858d7ffe 0xffff8000,Rule.mk 0x80555ffa 0x8aaaaaae 0xffffe000,Rule.mk 0x80d55ffe 0x8a2aabbe 0xffffe000,Rule.mk 0x804c8e6e 0x803137fe 0xf7fff400,Rule.mk 0x8024d3be 0x900b65fe 0xfffff800,Rule.mk 0x80492db6 0x809496d6 0xffffff80,Rule.mk 0x8052bd7e 0x80296b5e 0xdfffff00,Rule.mk 0x800103e8 0x8345cfb0 0x8280aaaa]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 31 961) (spread 31 31 r.a) (spread 31 31 r.b) (spread 31 31 r.c) := by
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans16
  · exact ans17
  · exact ans18
  · exact ans19
  · exact ans20
  · exact ans21
  · exact ans22
  · exact ans23
end Palette961
set_option maxRecDepth 40000
namespace Palette961
open KFast961Aux KFast961KPalette
def group24 : List Rule := [Rule.mk 0x80555ffe 0xaaaaaaaa 0xdffd8000,Rule.mk 0x80515dea 0xdffd8006 0x82aaaaaa,Rule.mk 0x80555ffe 0x8aaaaaaa 0xffffe000,Rule.mk 0x80448eee 0x81033776 0xffe0fff0,Rule.mk 0x805b2df6 0x8324dbfe 0xffffff00,Rule.mk 0xa55ebc00 0x80568ffe 0x80a16bfe,Rule.mk 0x82555ffe 0x88aaaaee 0xffffe000,Rule.mk 0x905fcffe 0xcf30fffe 0xa5ef7bde]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 31 961) (spread 31 31 r.a) (spread 31 31 r.b) (spread 31 31 r.c) := by
  simp only [group24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans24
  · exact ans25
  · exact ans26
  · exact ans27
  · exact ans28
  · exact ans29
  · exact ans30
  · exact ans31
end Palette961
set_option maxRecDepth 40000
namespace Palette961
open KFast961Aux KFast961KPalette
theorem result : ¬TargetSums.Avoidable 961 3 := by
  apply reduce (q:=31) (d:=31) (lim:=961) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
end Palette961

theorem TargetSums.composite_961 : TargetSums.composite_961.Statement := Palette961.result
