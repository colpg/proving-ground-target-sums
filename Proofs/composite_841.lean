import TargetSums.Statements
namespace KFast841Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end KFast841Sum
namespace KFast841Axis
open KFast841Sum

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

end KFast841Axis

namespace KFast841Aux
open KFast841Sum KFast841Axis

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

end KFast841Aux
namespace KFast841Aux
open KFast841Sum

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

end KFast841Aux
namespace KFast841AuxP
open KFast841Sum KFast841Axis KFast841Aux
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
  apply KFast841Aux.splitSafe mem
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
  KFast841Aux.sound _ _ _ _ _ ps ok
end KFast841AuxP
namespace KFast841Aux
open KFast841Sum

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

end KFast841Aux
namespace KFast841Aux
open KFast841Sum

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

end KFast841Aux
namespace KFast841Aux
open KFast841Sum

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
end KFast841Aux

namespace KFast841KPalette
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
end KFast841KPalette

namespace KFast841KPalette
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
  KFast841Axis.low mask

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

end KFast841KPalette

namespace KFast841KPalette
open KFast841Aux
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

end KFast841KPalette
namespace KFast841KPalette
open KFast841Aux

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

end KFast841KPalette
namespace KFast841KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  KFast841Axis.low (if f=0 then l else f)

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
end KFast841KPalette
namespace Palette841
private abbrev u0 : Nat := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffe
private abbrev u3 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u5 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u19 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u20 : Nat := 0x2000000100000000000000400000020000001000000080000004000000200000010000000800000040000002000000100000000000000400000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u21 : Nat := 0x2000000000000000000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000
private abbrev u39 : Nat := 0x2000000000000000000000000000000000000000000000000004000000200000000000000000000040000002000000000000000000000400000020000000000000080000004000000200000000000000800000040000002000000100000008000000400000020000000
private abbrev u40 : Nat := 0x2000000000000008000000000000000000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000100000008000000400000020000000
private abbrev u41 : Nat := 0x2000000100000000000000400000020000001000000080000000000000200000010000000000000000000000000000100000008000000000000000000001000000080000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u42 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000010000000800000040000000000000000000000000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u43 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000000000000000000000000000000000000000000000000
private abbrev u44 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u45 : Nat := 0x2000000000000000000000000000020000000000000000000000000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u46 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000000000020000000
private abbrev u47 : Nat := 0x2000000000000000000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000400000020000000
private abbrev u48 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000010000000800000000000000000000100000008000000000000000000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u205 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000040000000000000100000000000000000000000000000
private abbrev u206 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000004000000000000010000000000000000000002000000100000008000000400000000000000
private abbrev u207 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000004000000200000010000000800000040000002000000000000000000000000000000000000
private abbrev u208 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000080000004000000000000000000000000000040000000000000000000000000000000000000000000
private abbrev u209 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000400000000000000000000080000004000000000000010000000000000000000000000000100000000000000400000000000000
private abbrev u210 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000400000020000000
private abbrev u211 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000400000000000001000000000000004000000000000000000000000000000000002000000000000008000000000000020000000
private abbrev u212 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000
private abbrev u213 : Nat := 0x2000000100000000000000000000000000000000000000000000000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000000000000000000000000000000000000000000000000000000000000000
private abbrev u214 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000040000000000000000000008000000000000000000000
private abbrev u215 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000010000000000000040000000000000100000000000000400000000000000
private abbrev u216 : Nat := 0x2000000000000000000000400000000000000000000080000000000000000000010000000800000040000000000000100000008000000400000020000001000000080000004000000200000010000000800000040000000000000000000000000000000000000000000
private abbrev u217 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000000000040000000000000000000000000000400000000000001000000080000004000000000000000000000800000040000002000000100000008000000000000020000000
private abbrev u218 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000020000000000000080000000000000000000000000000000000000000002000000000000000000000000000020000000
private abbrev u219 : Nat := 0x2000000100000000000000400000020000001000000080000000000000000000010000000800000000000002000000100000008000000400000020000001000000080000004000000000000000000000800000040000000000000100000008000000400000020000000
private abbrev u220 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000200000000000000800000040000002000000000000000000000000000020000000
private abbrev u221 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000001000000000000000000000200000000000000800000040000000000000100000000000000000000000000000
private abbrev u222 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000400000000000000000000000000004000000000000010000000000000000000002000000100000000000000000000000000000
private abbrev u223 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000020000000000000000000000000000000000000000000000000000000002000000100000000000000400000020000000
private abbrev u224 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000010000000000000000000000000000000000008000000400000020000000
private abbrev u225 : Nat := 0x2000000100000008000000400000000000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000000000002000000100000008000000000000000000000
private abbrev u226 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000008000000000000000000000
private abbrev u227 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000001000000000000000000000200000000000000000000000000000000000000000000000000000000000000000
private abbrev u228 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000040000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000008000000000000000000000
private abbrev u229 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000080000004000000200000000000000000000000000000000000000000008000000400000020000000
private abbrev u230 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000001000000080000000000000000000000000000800000040000002000000000000008000000400000020000000
private abbrev u231 : Nat := 0x2000000000000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000000000000000000000000000000000000000000000000000000000000000
private abbrev u232 : Nat := 0x2000000100000008000000400000000000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000000000000200000010000000800000040000000000000000000000000000000000000000000
private abbrev u233 : Nat := 0x2000000000000000000000000000020000000000000000000000000000200000000000000000000000000002000000000000000000000400000020000000000000000000004000000200000000000000800000040000002000000000000008000000400000020000000
private abbrev u234 : Nat := 0x2000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000100000008000000000000020000001000000080000000000000200000010000000000000000000002000000100000000000000400000000000000
private abbrev u235 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000200000010000000000000040000000000000000000000000000000000000000000
private abbrev u236 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000020000000000000080000004000000000000010000000000000000000000000000100000000000000000000020000000
private abbrev u237 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000800000000000000000000000000008000000000000000000000000000000000004000000000000000000000000000040000000000000100000008000000000000020000000
private abbrev u238 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000020000000000000000000000000000000000010000000000000000000002000000000000000000000000000020000000
private abbrev u239 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000100000000000000400000000000000000000000000000000000200000010000000800000040000000000000100000000000000000000020000000
private abbrev u240 : Nat := 0x2000000000000000000000000000000000000000000000000004000000200000010000000000000040000000000000100000008000000400000020000001000000080000004000000200000010000000800000000000002000000100000000000000000000000000000
private abbrev u241 : Nat := 0x2000000000000000000000000000020000000000000000000000000000000000010000000800000000000000000000100000008000000000000000000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u242 : Nat := 0x2000000000000000000000000000000000000000000080000000000000200000000000000000000040000000000000000000008000000000000020000001000000000000004000000200000000000000800000040000002000000100000000000000400000020000000
private abbrev u243 : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000000000000800000000000002000000100000000000000400000000000001000000080000000000000200000010000000800000040000000000000100000008000000400000020000000
private abbrev u244 : Nat := 0x2000000100000008000000400000020000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000001000000080000004000000000000010000000800000040000002000000100000008000000000000000000000
private abbrev u245 : Nat := 0x2000000000000000000000000000020000000000000000000004000000000000000000000000000040000000000000100000000000000400000000000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u246 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000001000000080000000000000000000000000000000000040000002000000100000008000000400000020000000
private abbrev u247 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000001000000080000004000000000000000000000800000040000002000000100000008000000400000020000000
private abbrev u248 : Nat := 0x2000000000000008000000000000000000000000000080000000000000000000000000000000000040000000000000000000000000000000000020000001000000080000000000000000000010000000000000040000002000000100000000000000000000000000000
private abbrev u249 : Nat := 0x2000000000000000000000000000000000000000000080000000000000200000000000000000000000000002000000100000008000000000000000000000000000080000004000000200000010000000800000000000002000000100000008000000400000020000000
private abbrev u250 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u251 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000001000000000000004000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u252 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000800000000000000000000000000000000000400000000000001000000080000000000000200000000000000800000000000000000000100000000000000400000020000000
private abbrev u253 : Nat := 0x2000000000000008000000400000000000000000000080000004000000000000010000000800000040000002000000000000000000000400000020000001000000080000004000000000000010000000800000040000002000000000000000000000000000000000000
private abbrev u254 : Nat := 0x2000000000000000000000000000000000000000000080000000000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u255 : Nat := 0x2000000000000000000000000000020000000000000000000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000040000002000000000000008000000400000020000000
private abbrev u256 : Nat := 0x2000000000000000000000000000020000001000000000000000000000000000010000000000000000000000000000100000008000000000000000000001000000080000004000000000000010000000800000040000000000000100000008000000400000020000000
private abbrev u257 : Nat := 0x2000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000
private abbrev u258 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000000000000000000000020000000000000080000004000000000000010000000000000000000000000000100000008000000400000020000000
private abbrev u259 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000000000040000000000000100000000000000000000000000001000000000000004000000200000010000000800000040000002000000100000000000000000000020000000
private abbrev u260 : Nat := 0x2000000100000000000000400000020000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000000000010000000000000000000000000000000000000000000000000000000000
private abbrev u261 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000080000004000000200000010000000800000040000002000000100000000000000000000000000000
private abbrev u262 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000800000040000000000000100000000000000400000020000000000000080000000000000200000010000000800000040000002000000100000008000000000000000000000
private abbrev u263 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000800000040000000000000000000000000000000000000000000000000000000000000000200000010000000800000000000000000000100000008000000400000000000000
private abbrev u264 : Nat := 0x2000000000000000000000000000000000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000100000008000000000000020000000
private abbrev u265 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000000000040000000000000100000000000000000000000000000000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u266 : Nat := 0x2000000000000000000000000000000000000000000080000000000000000000000000000800000000000000000000000000000000000000000020000000000000080000000000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u267 : Nat := 0x2000000100000000000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000000000010000000800000000000000000000000000000000000000000000000000
private abbrev u268 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000010000000000000040000000000000000000008000000000000020000001000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u269 : Nat := 0x2000000000000000000000000000000000001000000000000000000000200000000000000800000000000002000000100000000000000400000000000001000000080000000000000200000010000000800000040000000000000100000008000000400000020000000
private abbrev u270 : Nat := 0x2000000000000000000000000000000000001000000000000004000000000000000000000000000000000002000000000000008000000000000020000001000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u271 : Nat := 0x2000000000000008000000000000000000000000000080000000000000200000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000000000020000000
private abbrev u272 : Nat := 0x2000000100000000000000400000020000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000000000010000000800000040000000000000100000008000000000000000000000
private abbrev u273 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000004000000000000010000000800000000000002000000000000000000000000000000000000
private abbrev u274 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000400000000000000000000000000004000000200000000000000000000000000002000000000000000000000400000020000000
private abbrev u275 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000008000000000000000000001000000000000000000000000000010000000000000040000000000000100000008000000400000000000000
private abbrev u276 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000100000000000000400000000000001000000000000004000000000000010000000000000040000002000000000000008000000000000020000000
private abbrev u277 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000000000000800000000000002000000000000008000000000000020000000
private abbrev u278 : Nat := 0x2000000100000000000000400000020000001000000000000004000000200000010000000800000000000002000000100000008000000400000020000001000000080000004000000000000010000000800000000000000000000000000000000000000000000000000
private abbrev u279 : Nat := 0x2000000100000008000000400000020000001000000080000000000000000000010000000800000040000002000000100000008000000400000020000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u280 : Nat := 0x2000000000000000000000000000000000000000000080000000000000000000000000000800000000000000000000000000000000000000000020000001000000000000000000000200000010000000800000040000002000000000000008000000400000020000000
private abbrev u281 : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000000000000000000000000002000000100000000000000000000000000001000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u282 : Nat := 0x2000000000000000000000000000000000001000000000000000000000200000000000000000000000000002000000100000008000000000000000000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u283 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000000000040000000000000100000000000000400000000000000000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u284 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000010000000000000000000000000000000000008000000000000020000001000000080000004000000000000010000000000000040000002000000100000008000000400000020000000
private abbrev u285 : Nat := 0x2000000100000000000000400000020000001000000080000004000000200000010000000800000040000000000000100000008000000400000020000001000000080000004000000200000010000000000000000000000000000000000000000000000000000000000
private abbrev u286 : Nat := 0x2000000000000000000000000000000000000000000000000004000000200000000000000800000000000000000000100000000000000400000000000001000000080000000000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u287 : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000010000000000000040000002000000000000008000000000000020000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u288 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000800000000000000000000100000000000000400000000000001000000080000000000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u289 : Nat := 0x2000000000000000000000000000000000001000000000000004000000000000010000000000000040000002000000000000008000000000000020000001000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u290 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000800000000000002000000000000000000000400000000000000000000080000004000000000000010000000800000000000002000000100000000000000400000020000000
private abbrev u291 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000008000000000000000000001000000000000004000000200000000000000000000040000002000000100000008000000400000020000000
private abbrev u292 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u293 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000000000040000000000000000000000000000400000000000001000000080000004000000200000010000000800000040000002000000100000008000000000000020000000
private abbrev u294 : Nat := 0x2000000100000000000000000000000000000000000000000000000000000000000000000000000000000002000000100000000000000400000000000000000000080000004000000200000010000000800000040000002000000100000000000000400000020000000
private abbrev u295 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000400000020000001000000000000000000000000000010000000800000040000000000000100000008000000400000020000000
private abbrev u296 : Nat := 0x2000000000000000000000400000000000000000000080000000000000000000010000000000000040000000000000100000008000000000000020000000000000000000004000000200000010000000800000000000000000000100000000000000000000000000000
private abbrev u297 : Nat := 0x2000000000000008000000000000000000000000000080000004000000200000010000000800000040000000000000100000008000000400000020000001000000080000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u298 : Nat := 0x2000000000000000000000000000000000000000000000000004000000200000010000000000000000000000000000000000000000000400000020000000000000080000000000000000000000000000800000040000002000000100000008000000400000000000000
private abbrev u299 : Nat := 0x2000000100000000000000000000000000000000000000000000000000000000000000000000000040000002000000100000008000000400000000000000000000000000000000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u300 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000000004000000000000010000000000000040000002000000100000008000000400000000000000
private abbrev u301 : Nat := 0x2000000000000000000000000000000000001000000000000004000000000000000000000000000000000000000000000000000000000000000020000000000000000000004000000200000000000000000000040000002000000100000008000000400000000000000
private abbrev u302 : Nat := 0x2000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000004000000200000010000000800000040000000000000000000000000000400000000000000
private abbrev u303 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000020000000000000080000000000000000000010000000000000040000000000000100000000000000000000000000000
private abbrev u304 : Nat := 0x2000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000004000000000000010000000000000000000002000000100000000000000400000000000000
private abbrev u305 : Nat := 0x2000000000000008000000000000000000000000000000000000000000000000000000000000000040000000000000100000000000000400000000000000000000000000000000000000000010000000800000000000000000000000000000000000000000000000000
private abbrev u306 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000800000000000002000000100000008000000000000000000000000000080000004000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u307 : Nat := 0x2000000000000000000000000000000000000000000000000004000000200000000000000000000040000000000000000000000000000400000020000001000000080000004000000200000000000000800000040000002000000100000008000000400000020000000
private abbrev u308 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000000000000000000000000000000000000000000000000000000
private abbrev u309 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000008000000000000000000000000000000000000000000200000000000000800000000000002000000100000008000000400000000000000
private abbrev u310 : Nat := 0x2000000000000008000000400000000000000000000080000004000000000000010000000800000040000002000000000000008000000400000020000001000000000000004000000200000010000000000000000000000000000000000000000000000000000000000
private abbrev u311 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000400000020000000000000080000004000000000000000000000800000040000002000000100000000000000400000020000000
private abbrev u312 : Nat := 0x2000000000000000000000000000000000001000000000000000000000200000000000000000000000000002000000100000008000000000000000000001000000080000004000000200000000000000000000000000000000000000000000000000000000000000000
private abbrev u313 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000000000000000400000020000000000000080000004000000000000000000000000000000000002000000100000008000000400000020000000
private abbrev u314 : Nat := 0x2000000000000000000000400000000000000000000000000000000000000000000000000800000040000000000000100000008000000000000020000001000000000000000000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u315 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000010000000000000040000002000000000000008000000000000020000000000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u316 : Nat := 0x2000000000000000000000000000000000001000000000000000000000200000000000000800000000000000000000100000000000000400000000000001000000080000000000000200000010000000800000040000000000000100000008000000400000020000000
private abbrev u317 : Nat := 0x2000000000000000000000000000020000000000000000000004000000000000000000000000000040000002000000000000000000000400000020000000000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u318 : Nat := 0x2000000100000000000000000000000000001000000080000000000000000000000000000000000000000000000000000000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000000000000
private abbrev u319 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000000000000800000000000002000000000000000000000000000000000000000000080000000000000200000000000000800000000000000000000000000008000000000000020000000
private abbrev u320 : Nat := 0x2000000000000000000000000000020000000000000000000004000000000000000000000000000000000000000000100000000000000400000020000001000000080000004000000200000010000000800000000000002000000000000008000000400000020000000
private abbrev u321 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000010000000800000040000000000000000000008000000000000020000001000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u322 : Nat := 0x2000000000000000000000000000000000001000000000000000000000200000000000000000000000000002000000100000000000000400000000000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u323 : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000010000000000000000000000000000100000008000000000000000000001000000080000004000000000000010000000800000040000000000000100000008000000400000020000000
private abbrev u324 : Nat := 0x2000000000000000000000000000020000000000000000000004000000000000000000000000000040000002000000000000000000000400000020000000000000080000004000000200000000000000800000040000002000000000000008000000400000020000000
private abbrev u325 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u326 : Nat := 0x2000000000000000000000000000020000000000000080000000000000000000000000000800000000000002000000000000008000000000000020000000000000080000000000000200000010000000800000000000002000000100000008000000400000020000000
private abbrev u327 : Nat := 0x2000000100000000000000400000020000001000000080000004000000200000010000000800000040000002000000100000000000000400000020000000000000000000000000000000000000000000000000000000000000000000000000000000400000020000000
private abbrev u328 : Nat := 0x2000000000000008000000000000000000000000000000000000000000000000010000000000000040000000000000100000000000000400000000000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u329 : Nat := 0x2000000000000000000000000000000000001000000000000004000000000000000000000000000040000002000000000000000000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u330 : Nat := 0x2000000000000000000000000000000000000000000000000000000000200000010000000800000000000000000000100000000000000400000000000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u331 : Nat := 0x2000000000000000000000000000000000001000000000000004000000000000000000000000000040000002000000000000008000000000000020000001000000080000004000000200000010000000000000040000002000000100000008000000400000020000000
private abbrev u332 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000000000000000400000020000000000000080000004000000000000010000000800000000000002000000100000000000000400000020000000
private abbrev u333 : Nat := 0x2000000000000000000000000000000000000000000000000004000000000000000000000800000040000000000000000000008000000000000000000001000000080000000000000200000010000000000000040000002000000100000000000000400000020000000
private abbrev u334 : Nat := 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000000000000000000000000000000000000000000000000000000000000000
private abbrev u335 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000800000000000000000000100000008000000000000000000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000000
private abbrev u336 : Nat := 0x2000000000000000000000000000020000000000000000000004000000200000000000000000000040000002000000000000000000000400000020000000000000080000004000000200000000000000800000040000002000000000000008000000400000020000000
private abbrev u337 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000010000000800000040000000000000000000008000000000000020000001000000000000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u338 : Nat := 0x2000000000000000000000000000000000001000000000000004000000200000000000000000000000000002000000100000000000000400000000000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000
private abbrev u346 : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000000000000800000040000002000000000000000000000400000020000001000000000000000000000200000010000000800000040000000000000100000008000000400000020000000
end Palette841
open Palette841
namespace Palette841
def rules : List KFast841KPalette.Rule := [
  KFast841KPalette.Rule.mk 0x200000d0 0x20000d3c 0x20000fe0,
  KFast841KPalette.Rule.mk 0x20001c40 0x20104d14 0x20200406,
  KFast841KPalette.Rule.mk 0x2001542a 0x2002aaaa 0x303ffe00,
  KFast841KPalette.Rule.mk 0x214a5ade 0x2494b6fe 0x3fdffdfe,
  KFast841KPalette.Rule.mk 0x20002048 0x20010154 0x249dffc0,
  KFast841KPalette.Rule.mk 0x20445cfa 0x2000a822 0x379bfcde,
  KFast841KPalette.Rule.mk 0x200042e2 0x200092d0 0x20024530,
  KFast841KPalette.Rule.mk 0x20006036 0x2000810e 0x3dffffb8,
  KFast841KPalette.Rule.mk 0x20000208 0x20101200 0x20140208,
  KFast841KPalette.Rule.mk 0x20020e0e 0x200818ee 0x2ffffe00,
  KFast841KPalette.Rule.mk 0x3dfffbc0 0x222266ee 0x2401bb34,
  KFast841KPalette.Rule.mk 0x20000b40 0x20022d12 0x2018845a,
  KFast841KPalette.Rule.mk 0x2000a122 0x202143d2 0x2075ffb0,
  KFast841KPalette.Rule.mk 0x20666efe 0x22199dfe 0x3ffff000,
  KFast841KPalette.Rule.mk 0x20a4b6f6 0x210b5bde 0x3fdffdf8,
  KFast841KPalette.Rule.mk 0x22455ffe 0x28aaaabe 0x37b19800,
  KFast841KPalette.Rule.mk 0x2000587e 0x20201cfe 0x28843970,
  KFast841KPalette.Rule.mk 0x205c7ffe 0x20a38fbe 0x3fffc000,
  KFast841KPalette.Rule.mk 0x200095fe 0x20485a96 0x2cde7de0,
  KFast841KPalette.Rule.mk 0x209557fe 0x222aaaee 0x3ffff800,
  KFast841KPalette.Rule.mk 0x23119dde 0x20666efe 0x3fffff80,
  KFast841KPalette.Rule.mk 0x201557fe 0x2aaaaaaa 0x37ff6000,
  KFast841KPalette.Rule.mk 0x20122d1e 0x202517f2 0x377ffd00,
  KFast841KPalette.Rule.mk 0x20002ff0 0x202d6bf8 0x201c039c,
  KFast841KPalette.Rule.mk 0x20aaaaba 0x221557fe 0x3ffff800,
  KFast841KPalette.Rule.mk 0x202507fe 0x208829fe 0x37fffd80,
  KFast841KPalette.Rule.mk 0x201557fa 0x22aaaaae 0x3ffff800,
  KFast841KPalette.Rule.mk 0x2054bf7e 0x212b5bde 0x3fffe000,
  KFast841KPalette.Rule.mk 0x2142bf7e 0x28b557fa 0x377ffdd8,
  KFast841KPalette.Rule.mk 0x200105a0 0x20404626 0x2040915c,
  KFast841KPalette.Rule.mk 0x2005556a 0x202aaaaa 0x377bfd80,
  KFast841KPalette.Rule.mk 0x3f9ff000 0x208833ee 0x21031f7e,
  KFast841KPalette.Rule.mk 0x205c7ffe 0x21239ffe 0x3fffe000,
  KFast841KPalette.Rule.mk 0x202547fe 0x2050bd7e 0x37fdff00,
  KFast841KPalette.Rule.mk 0x20695bfe 0x2116b7fe 0x3fffe000,
  KFast841KPalette.Rule.mk 0x20295bfe 0x2156bf7e 0x3fffe000,
  KFast841KPalette.Rule.mk 0x201a4db6 0x2004967e 0x3ffffc00,
  KFast841KPalette.Rule.mk 0x20445ffa 0x22aaaaaa 0x37b19800,
  KFast841KPalette.Rule.mk 0x30034ff6 0x200471de 0x2495a790,
  KFast841KPalette.Rule.mk 0x28fdf800 0x207068fc 0x3007c3fe,
  KFast841KPalette.Rule.mk 0x2001157c 0x2140267c 0x240017c4,
  KFast841KPalette.Rule.mk 0x20402950 0x20804534 0x28054180,
  KFast841KPalette.Rule.mk 0x201b8dfe 0x20647efe 0x3fffff00,
  KFast841KPalette.Rule.mk 0x200482bc 0x2cdef700 0x20406cf6,
  KFast841KPalette.Rule.mk 0x21239e00 0x20126c3e 0x240db37e,
  KFast841KPalette.Rule.mk 0x2056af7e 0x21295bde 0x3fffe000,
  KFast841KPalette.Rule.mk 0x210e73de 0x22119dee 0x3ffffffc,
  KFast841KPalette.Rule.mk 0x20399dfe 0x22466ffe 0x3ffff000,
  KFast841KPalette.Rule.mk 0x3180fffc 0x202a0a8a 0x22417fae,
  KFast841KPalette.Rule.mk 0x205cbf7e 0x21235ffe 0x3fffe000,
  KFast841KPalette.Rule.mk 0x21119dde 0x3fffff80 0x22466eee,
  KFast841KPalette.Rule.mk 0x203557fe 0x228aabbe 0x3ffff800,
  KFast841KPalette.Rule.mk 0x201557fa 0x22aaaaaa 0x37ff6006,
  KFast841KPalette.Rule.mk 0x210e73de 0x3761fffe 0x28fdfdf8,
  KFast841KPalette.Rule.mk 0x22aaaaae 0x281557fe 0x37ff6000,
  KFast841KPalette.Rule.mk 0x221557fe 0x28aaaabe 0x37ff6000,
  KFast841KPalette.Rule.mk 0x20399dfe 0x21467ffe 0x3fffe000,
  KFast841KPalette.Rule.mk 0x20395dfe 0x2146bf7e 0x3fffe000,
  KFast841KPalette.Rule.mk 0x20126db6 0x204c9b76 0x3ffffe00,
  KFast841KPalette.Rule.mk 0x201557fe 0x22aaaaaa 0x3ffff800,
  KFast841KPalette.Rule.mk 0x20199dfe 0x22666eee 0x3ffff000,
  KFast841KPalette.Rule.mk 0x201cb7fe 0x21635ffe 0x3fffe000]
end Palette841
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette841
open KFast841KPalette
private theorem h5 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x3fffc000 0x20000000 0x20000000 := walk_sound (bits:=6) 20 _ _ _ _ 0x3c078100441100905024002306030180f00884418013001050002200eaa6004a4822000089810781001100884802400222424000440044665a0880023252402200132609930004457430440011222a96826022057112b80004488220881206048180183020022440912022004848021204448220121204890000 0 (by decide +kernel) 29
private theorem h8 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3fffe000 0x21000000 0x20000020 := walk_sound (bits:=6) 20 _ _ _ _ 0x40882289012020021e243c483c4878900084804802400c68200824040b66e02090020409007848012320002040004944a0007173008090102008890088102008e04121900240f6040209090c80224c02408000484448008800224448012000 0 (by decide +kernel) 29
private theorem h9 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3ff80000 0x21840000 0x20000020 := walk_sound (bits:=6) 19 _ _ _ _ 0x4c000110000408303030304c000000240013000018180002040800bb008100000061200489024003c009000 0 (by decide +kernel) 29
private theorem h10 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3ff80000 0x21000000 0x20800020 := walk_sound (bits:=6) 17 _ _ _ _ 0x40001100020100081000000020002203f001f845d80ec4400d09000091d00101000fc0204088078048c800440009000 0 (by decide +kernel) 29
private theorem h7 : ¬Fits (Miss 29 rules) 29 0x1effffc0 0x3ff80000 0x21000000 0x20000020 := by
  apply split (p:=6) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h6 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x3ff80000 0x21000000 0x20000000 := by
  apply split (p:=24) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x3ff80000 : Nat).testBit 24 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x21000000 : Nat).testBit 24 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h7
private theorem h4 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x3ff80000 0x20000000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h5
  · intro e0 bit; exact h6
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h13 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3ffc0000 0x22000000 0x20000010 := walk_sound (bits:=6) 23 _ _ _ _ 0x2002202000606008888000a001400020044088028003022110005001885000a009c28024005004400440130500044220050013050000220000ce2200240120a003bb5776a776aeed4776aeed4eed5dda8050280044000d81048032120c80024140009804c000be120100010502401e41824120002260000480a002212000484811000 0 (by decide +kernel) 29
private theorem h14 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3f800000 0x23100000 0x20000010 := walk_sound (bits:=6) 20 _ _ _ _ 0x44000016042c03400008844000009000000000880000111a0000011000018a4000900000888800110003c000 0 (by decide +kernel) 29
private theorem h15 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3f800000 0x22000000 0x21000010 := walk_sound (bits:=6) 20 _ _ _ _ 0x60000800c011002222221111048000058fc3f000053a600040800b00008101020102020401c20384038407080100000116005c0000000005122000260002120ca0008040006ca00000005d00f0000 0 (by decide +kernel) 29
private theorem h12 : ¬Fits (Miss 29 rules) 29 0x1dffffe0 0x3f800000 0x22000000 0x20000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h11 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x3f800000 0x22000000 0x20000000 := by
  apply split (p:=25) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x3f800000 : Nat).testBit 25 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x22000000 : Nat).testBit 25 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h12
private theorem h3 : ¬Fits (Miss 29 rules) 29 0x1ffffff0 0x3f800000 0x20000000 0x20000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h19 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3ffe0000 0x24000000 0x20000008 := walk_sound (bits:=6) 19 _ _ _ _ 0x8010011076000101030000000ae0003a801244800491e000040f00090100003001103aba800000002202203c3c0000d000600020444803c3c120001a00600242400111e000240030003000 0 (by decide +kernel) 29
private theorem h20 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3fc00000 0x25200000 0x20000008 := walk_sound (bits:=6) 19 _ _ _ _ 0x8010004800003a03400000020000000080686800000022000000008022000008868044000 0 (by decide +kernel) 29
private theorem h21 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3fc00000 0x24000000 0x21000008 := walk_sound (bits:=6) 20 _ _ _ _ 0x4000800002000402f0000012400001c2200000e0e044440000000001200088000001090011001100080110000003c01e000 0 (by decide +kernel) 29
private theorem h18 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3fc00000 0x24000000 0x20000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3de00000 0x26400000 0x20000008 := walk_sound (bits:=6) 17 _ _ _ _ 0x7800002200008800022000000080200000c0078000240000 0 (by decide +kernel) 29
private theorem h24 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x27720000 0x20000008 := walk_sound (bits:=6) 17 _ _ _ _ 0x13b760007600022000001100004000120000000002200 0 (by decide +kernel) 29
private theorem h25 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x26400000 0x21000008 := walk_sound (bits:=6) 19 _ _ _ _ 0x4008000a600000d003000000000c001000808802c81800008800c02200880020004025021a004080000000000001000040024000 0 (by decide +kernel) 29
private theorem h22 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3c000000 0x26400000 0x20000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3de00000 0x24000000 0x22000008 := walk_sound (bits:=6) 19 _ _ _ _ 0x2000000000000c0880000000602200000f0f0780000000000000150007878ec0000a82a0481200008300000000 0 (by decide +kernel) 29
private theorem h28 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x25200000 0x22000008 := walk_sound (bits:=6) 15 _ _ _ _ 0x6001006800000000000000008811001100000044000000000 0 (by decide +kernel) 29
private theorem h29 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x24000000 0x23100008 := walk_sound (bits:=6) 15 _ _ _ _ 0x2022000000600089100000000889000 0 (by decide +kernel) 29
private theorem h26 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3c000000 0x24000000 0x22000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h27
  · intro e0 bit; exact h28
  · intro e0 e1 bit; exact h29
private theorem h17 : ¬Fits (Miss 29 rules) 29 0x1bfffff0 0x3c000000 0x24000000 0x20000008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h18
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h26
private theorem h16 : ¬Fits (Miss 29 rules) 29 0x1ffffff0 0x3c000000 0x24000000 0x20000000 := by
  apply split (p:=26) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x3c000000 : Nat).testBit 26 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x24000000 : Nat).testBit 26 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h17
private theorem h2 : ¬Fits (Miss 29 rules) 29 0x1ffffff8 0x3c000000 0x20000000 0x20000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h33 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37fb0000 0x28000000 0x20000000 := walk_sound (bits:=6) 19 _ _ _ _ 0x808000440f400000600f40000022140004428000500110004403d00115a00530000044280002041102401100c80002800080500000002200000280088008800 0 (by decide +kernel) 29
private theorem h34 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37600000 0x29400000 0x20000000 := walk_sound (bits:=6) 20 _ _ _ _ 0xc000c00180440002800140000891044000000190000040008800011000 0 (by decide +kernel) 29
private theorem h35 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37600000 0x28000000 0x21000000 := walk_sound (bits:=6) 20 _ _ _ _ 0x1020101000000000000000020000000014000000004b400e4000400990300006b000110001400000c80044230c08004400006400000002224001800 0 (by decide +kernel) 29
private theorem h32 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x37600000 0x28000000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h38 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x37b00000 0x2a800000 0x20000010 := walk_sound (bits:=6) 23 _ _ _ _ 0x96452c8a59108a5914b22110880962c14012c000044af495e915e92bd215e92bd22bd257a4088440a0880a008800881400440500000881100066003d004802801e8000 0 (by decide +kernel) 29
private theorem h39 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x2bd40000 0x20000010 := walk_sound (bits:=6) 15 _ _ _ _ 0x110000000000088034000000000000100000000103000044440000 0 (by decide +kernel) 29
private theorem h40 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x2a800000 0x21000010 := walk_sound (bits:=6) 18 _ _ _ _ 0x50000000000000a0000880076008bb014c000002200012000000 0 (by decide +kernel) 29
private theorem h37 : ¬Fits (Miss 29 rules) 29 0x1dffffe0 0x36000000 0x2a800000 0x20000010 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h38
  · intro e0 bit; exact h39
  · intro e0 e1 bit; exact h40
private theorem h36 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x36000000 0x2a800000 0x20000000 := by
  apply split (p:=25) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x36000000 : Nat).testBit 25 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x2a800000 : Nat).testBit 25 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h37
private theorem h43 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x37b00000 0x28000014 0x22000000 := walk_sound (bits:=6) 23 _ _ _ _ 0x10004000100404000480009600002204804406dd2dba4dba5b748dba5b749b74b6e9022220a04402800a00088f91110000f8b00a007c2800002201bc281100a002200a00000a11088140000440000f4003d000 0 (by decide +kernel) 29
private theorem h44 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x29400014 0x22000000 := walk_sound (bits:=6) 17 _ _ _ _ 0x200a2000000225111110880002800006000000001700000180000880000000000 0 (by decide +kernel) 29
private theorem h45 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x28000014 0x23100000 := walk_sound (bits:=6) 15 _ _ _ _ 0x440110440000003400500000000000004400 0 (by decide +kernel) 29
private theorem h42 : ¬Fits (Miss 29 rules) 29 0x1dffffe0 0x36000000 0x28000014 0x22000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h43
  · intro e0 bit; exact h44
  · intro e0 e1 bit; exact h45
private theorem h41 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x36000000 0x28000000 0x22000000 := by
  apply split (p:=25) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x36000000 : Nat).testBit 25 ≠ false) = true)) bit)
  · intro e0 bit; exact h42
  · intro e0 e1 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x22000000 : Nat).testBit 25 ≠ false) = true)) bit)
private theorem h31 : ¬Fits (Miss 29 rules) 29 0x1ffffff0 0x36000000 0x28000000 0x20000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h32
  · intro e0 bit; exact h36
  · intro e0 e1 bit; exact h41
private theorem h47 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x33000000 0x2d000000 0x20000000 := walk_sound (bits:=6) 21 _ _ _ _ 0x4000000000000000060880000006800048000100001800000000000220440008100006001000000203400000003030000000000c0000000020b8000000018000000000102000000 0 (by decide +kernel) 29
private theorem h49 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x31800000 0x2fd00000 0x20000000 := walk_sound (bits:=6) 20 _ _ _ _ 0x240480088013000000081044012000110002100100225000109000010801a040000020000 0 (by decide +kernel) 29
private theorem h50 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2ffe8000 0x20000000 := walk_sound (bits:=6) 20 _ _ _ _ 0x22000220000090880008930000044004f099e0019d82222001212001200009700012120024000000810440100000120000000001100010000 0 (by decide +kernel) 29
private theorem h51 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2fd00000 0x21000000 := walk_sound (bits:=6) 19 _ _ _ _ 0x8122000018000c000024534000c000004000010000030000006000048020000001000000001100084004848008088100000000800101000088000 0 (by decide +kernel) 29
private theorem h48 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2fd00000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x31800000 0x2d000000 0x22000000 := walk_sound (bits:=6) 19 _ _ _ _ 0x1000000000280000000c0c001a1a0000000000000800000000 0 (by decide +kernel) 29
private theorem h54 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2d680000 0x22000000 := walk_sound (bits:=6) 22 _ _ _ _ 0x60c0c0c1818000005c0000300048000000000000000000 0 (by decide +kernel) 29
private theorem h55 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2d000000 0x23100000 := walk_sound (bits:=6) 19 _ _ _ _ 0x2f0000000000001100000000001a000000004000000000000000 0 (by decide +kernel) 29
private theorem h52 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2d000000 0x22000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h53
  · intro e0 bit; exact h54
  · intro e0 e1 bit; exact h55
private theorem h46 : ¬Fits (Miss 29 rules) 29 0x1ffffff0 0x30000000 0x2d000000 0x20000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h47
  · intro e0 bit; exact h48
  · intro e0 e1 bit; exact h52
private theorem h58 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33980000 0x28000000 0x24000000 := walk_sound (bits:=6) 17 _ _ _ _ 0xc000000000030300000000000000000ec1800340000000000 0 (by decide +kernel) 29
private theorem h59 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33000000 0x29400000 0x24000000 := walk_sound (bits:=6) 17 _ _ _ _ 0x1000000000880000006000100000000200040000044001a00000000000 0 (by decide +kernel) 29
private theorem h60 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33000000 0x28000000 0x25200000 := walk_sound (bits:=6) 15 _ _ _ _ 0x2200022000000000000000006000000000 0 (by decide +kernel) 29
private theorem h57 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x33000000 0x28000000 0x24000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h61 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2a800000 0x24000000 := walk_sound (bits:=6) 19 _ _ _ _ 0x5c0004402200000004400000000000001100000000008000088880d1a0000000005c0000000000000000000088000000000000a0000bc00000020002e0000 0 (by decide +kernel) 29
private theorem h62 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x28000000 0x26400000 := walk_sound (bits:=6) 20 _ _ _ _ 0x90004800008800001010000000000002200022000000000001080002200000009000000083000003000000000401080102000018000004000000280000000010000034000 0 (by decide +kernel) 29
private theorem h56 : ¬Fits (Miss 29 rules) 29 0x1ffffff0 0x30000000 0x28000000 0x24000000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h57
  · intro e0 bit; exact h61
  · intro e0 e1 bit; exact h62
private theorem h30 : ¬Fits (Miss 29 rules) 29 0x1ffffff8 0x30000000 0x28000000 0x20000000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h31
  · intro e0 bit; exact h46
  · intro e0 e1 bit; exact h56
private theorem h1 : ¬Fits (Miss 29 rules) 29 0x1ffffffc 0x30000000 0x20000000 0x20000000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h30
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h0 : ¬Fits (Miss 29 rules) 29 0x1ffffffe 0x20000000 0x20000000 0x20000000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem coverage (f : Nat → Fin 3) (no : ¬TargetSums.Represented 29 f) : ∃ r∈rules,Has 29 f r := covering h0 f no
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part0Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84,91,98]
private def s0 : St := ⟨u0,u205,u206,u207⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u205 u206 u207 := h0
end Chunk841Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked0 : ¬Possible u0 u205 u206 u207 := Chunk841Part0Cap3200.result
theorem ans0 : ¬Possible (outside 29 841) (spread 29 29 0x200000d0) (spread 29 29 0x20000d3c) (spread 29 29 0x20000fe0) := checked0
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part1Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24,26]
private def s0 : St := ⟨u0,u208,u209,u210⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 1
private theorem h5 : Dead s5 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u208 u209 u210 := h0
end Chunk841Part1Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked1 : ¬Possible u0 u208 u209 u210 := Chunk841Part1Cap3200.result
theorem ans1 : ¬Possible (outside 29 841) (spread 29 29 0x20001c40) (spread 29 29 0x20104d14) (spread 29 29 0x20200406) := checked1
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part2Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u211,u212,u213⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u211 u212 u213 := h0
end Chunk841Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked2 : ¬Possible u0 u211 u212 u213 := Chunk841Part2Cap3200.result
theorem ans2 : ¬Possible (outside 29 841) (spread 29 29 0x2001542a) (spread 29 29 0x2002aaaa) (spread 29 29 0x303ffe00) := checked2
end Palette841
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked3 : ¬Possible u0 0x2000000000000000000000000000000000001000000000000004000000000000000000000800000000000002000000000000000000000400000000000001000000080000000000000200000000000000800000040000000000000100000008000000400000020000000 0x2000000000000000000000400000000000000000000080000000000000000000010000000000000040000000000000000000008000000000000020000001000000000000004000000200000000000000800000040000002000000100000008000000400000020000000 0x2000000100000008000000400000020000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000001000000080000004000000000000010000000800000040000002000000100000008000000400000020000000 := KFast841Aux.sound 26 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans3 : ¬Possible (outside 29 841) (spread 29 29 0x214a5ade) (spread 29 29 0x2494b6fe) (spread 29 29 0x3fdffdfe) := checked3
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part4Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30,33]
private def s0 : St := ⟨u0,u214,u215,u216⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private def s3 : St := child s2 6 0
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 6 1
private theorem h4 : Dead s4 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 6 2
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 3 2
private def s7 : St := child s6 6 0
private theorem h7 : Dead s7 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 6 1
private theorem h8 : Dead s8 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 6 2
private theorem h9 : Dead s9 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u214 u215 u216 := h0
end Chunk841Part4Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked4 : ¬Possible u0 u214 u215 u216 := Chunk841Part4Cap3200.result
theorem ans4 : ¬Possible (outside 29 841) (spread 29 29 0x20002048) (spread 29 29 0x20010154) (spread 29 29 0x249dffc0) := checked4
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part5Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u217,u218,u219⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u217 u218 u219 := h0
end Chunk841Part5Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked5 : ¬Possible u0 u217 u218 u219 := Chunk841Part5Cap3200.result
theorem ans5 : ¬Possible (outside 29 841) (spread 29 29 0x20445cfa) (spread 29 29 0x2000a822) (spread 29 29 0x379bfcde) := checked5
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part6Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81,90,99,108,117,126]
private def s0 : St := ⟨u0,u220,u221,u222⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u220 u221 u222 := h0
end Chunk841Part6Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked6 : ¬Possible u0 u220 u221 u222 := Chunk841Part6Cap3200.result
theorem ans6 : ¬Possible (outside 29 841) (spread 29 29 0x200042e2) (spread 29 29 0x200092d0) (spread 29 29 0x20024530) := checked6
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part7Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44]
private def s0 : St := ⟨u0,u223,u224,u225⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u223 u224 u225 := h0
end Chunk841Part7Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked7 : ¬Possible u0 u223 u224 u225 := Chunk841Part7Cap3200.result
theorem ans7 : ¬Possible (outside 29 841) (spread 29 29 0x20006036) (spread 29 29 0x2000810e) (spread 29 29 0x3dffffb8) := checked7
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part8Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81]
private def s0 : St := ⟨u0,u226,u227,u228⟩
private def s1 : St := child s0 9 0
private def s2 : St := child s1 18 0
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 18 1
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 18 2
private theorem h4 : Dead s4 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 9 1
private theorem h5 : Dead s5 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 9 2
private theorem h6 : Dead s6 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u226 u227 u228 := h0
end Chunk841Part8Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked8 : ¬Possible u0 u226 u227 u228 := Chunk841Part8Cap3200.result
theorem ans8 : ¬Possible (outside 29 841) (spread 29 29 0x20000208) (spread 29 29 0x20101200) (spread 29 29 0x20140208) := checked8
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part9Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u229,u230,u231⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u229 u230 u231 := h0
end Chunk841Part9Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked9 : ¬Possible u0 u229 u230 u231 := Chunk841Part9Cap3200.result
theorem ans9 : ¬Possible (outside 29 841) (spread 29 29 0x20020e0e) (spread 29 29 0x200818ee) (spread 29 29 0x2ffffe00) := checked9
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part10Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72]
private def s0 : St := ⟨u0,u232,u233,u234⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u232 u233 u234 := h0
end Chunk841Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked10 : ¬Possible u0 u232 u233 u234 := Chunk841Part10Cap3200.result
theorem ans10 : ¬Possible (outside 29 841) (spread 29 29 0x3dfffbc0) (spread 29 29 0x222266ee) (spread 29 29 0x2401bb34) := checked10
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part11Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44]
private def s0 : St := ⟨u0,u235,u236,u237⟩
private def s1 : St := child s0 4 0
private def s2 : St := child s1 8 0
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 8 1
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 8 2
private theorem h4 : Dead s4 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 4 1
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 4 2
private theorem h6 : Dead s6 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u235 u236 u237 := h0
end Chunk841Part11Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked11 : ¬Possible u0 u235 u236 u237 := Chunk841Part11Cap3200.result
theorem ans11 : ¬Possible (outside 29 841) (spread 29 29 0x20000b40) (spread 29 29 0x20022d12) (spread 29 29 0x2018845a) := checked11
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part12Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44]
private def s0 : St := ⟨u0,u238,u239,u240⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u238 u239 u240 := h0
end Chunk841Part12Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked12 : ¬Possible u0 u238 u239 u240 := Chunk841Part12Cap3200.result
theorem ans12 : ¬Possible (outside 29 841) (spread 29 29 0x2000a122) (spread 29 29 0x202143d2) (spread 29 29 0x2075ffb0) := checked12
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part13Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110]
private def s0 : St := ⟨u0,u39,u241,u19⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u39 u241 u19 := h0
end Chunk841Part13Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked13 : ¬Possible u0 u39 u241 u19 := Chunk841Part13Cap3200.result
theorem ans13 : ¬Possible (outside 29 841) (spread 29 29 0x20666efe) (spread 29 29 0x22199dfe) (spread 29 29 0x3ffff000) := checked13
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part14Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56]
private def s0 : St := ⟨u0,u242,u243,u244⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u242 u243 u244 := h0
end Chunk841Part14Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked14 : ¬Possible u0 u242 u243 u244 := Chunk841Part14Cap3200.result
theorem ans14 : ¬Possible (outside 29 841) (spread 29 29 0x20a4b6f6) (spread 29 29 0x210b5bde) (spread 29 29 0x3fdffdf8) := checked14
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part15Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u245,u40,u41⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u245 u40 u41 := h0
end Chunk841Part15Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked15 : ¬Possible u0 u245 u40 u41 := Chunk841Part15Cap3200.result
theorem ans15 : ¬Possible (outside 29 841) (spread 29 29 0x22455ffe) (spread 29 29 0x28aaaabe) (spread 29 29 0x37b19800) := checked15
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part16Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u246,u247,u248⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u246 u247 u248 := h0
end Chunk841Part16Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked16 : ¬Possible u0 u246 u247 u248 := Chunk841Part16Cap3200.result
theorem ans16 : ¬Possible (outside 29 841) (spread 29 29 0x2000587e) (spread 29 29 0x20201cfe) (spread 29 29 0x28843970) := checked16
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part17Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u42,u249,u250⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u42 u249 u250 := h0
end Chunk841Part17Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked17 : ¬Possible u0 u42 u249 u250 := Chunk841Part17Cap3200.result
theorem ans17 : ¬Possible (outside 29 841) (spread 29 29 0x205c7ffe) (spread 29 29 0x20a38fbe) (spread 29 29 0x3fffc000) := checked17
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part18Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56]
private def s0 : St := ⟨u0,u251,u252,u253⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u251 u252 u253 := h0
end Chunk841Part18Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked18 : ¬Possible u0 u251 u252 u253 := Chunk841Part18Cap3200.result
theorem ans18 : ¬Possible (outside 29 841) (spread 29 29 0x200095fe) (spread 29 29 0x20485a96) (spread 29 29 0x2cde7de0) := checked18
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part19Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u254,u255,u5⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u254 u255 u5 := h0
end Chunk841Part19Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked19 : ¬Possible u0 u254 u255 u5 := Chunk841Part19Cap3200.result
theorem ans19 : ¬Possible (outside 29 841) (spread 29 29 0x209557fe) (spread 29 29 0x222aaaee) (spread 29 29 0x3ffff800) := checked19
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part20Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u256,u39,u43⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u256 u39 u43 := h0
end Chunk841Part20Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked20 : ¬Possible u0 u256 u39 u43 := Chunk841Part20Cap3200.result
theorem ans20 : ¬Possible (outside 29 841) (spread 29 29 0x23119dde) (spread 29 29 0x20666efe) (spread 29 29 0x3fffff80) := checked20
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part21Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140]
private def s0 : St := ⟨u0,u44,u257,u20⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private def s4 : St := child s3 20 0
private theorem h4 : Dead s4 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 20 1
private theorem h5 : Dead s5 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 20 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u44 u257 u20 := h0
end Chunk841Part21Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked21 : ¬Possible u0 u44 u257 u20 := Chunk841Part21Cap3200.result
theorem ans21 : ¬Possible (outside 29 841) (spread 29 29 0x201557fe) (spread 29 29 0x2aaaaaaa) (spread 29 29 0x37ff6000) := checked21
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part22Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u258,u259,u260⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u258 u259 u260 := h0
end Chunk841Part22Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked22 : ¬Possible u0 u258 u259 u260 := Chunk841Part22Cap3200.result
theorem ans22 : ¬Possible (outside 29 841) (spread 29 29 0x20122d1e) (spread 29 29 0x202517f2) (spread 29 29 0x377ffd00) := checked22
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part23Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56]
private def s0 : St := ⟨u0,u261,u262,u263⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u261 u262 u263 := h0
end Chunk841Part23Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked23 : ¬Possible u0 u261 u262 u263 := Chunk841Part23Cap3200.result
theorem ans23 : ¬Possible (outside 29 841) (spread 29 29 0x20002ff0) (spread 29 29 0x202d6bf8) (spread 29 29 0x201c039c) := checked23
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part24Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u264,u45,u5⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u264 u45 u5 := h0
end Chunk841Part24Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked24 : ¬Possible u0 u264 u45 u5 := Chunk841Part24Cap3200.result
theorem ans24 : ¬Possible (outside 29 841) (spread 29 29 0x20aaaaba) (spread 29 29 0x221557fe) (spread 29 29 0x3ffff800) := checked24
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part25Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u265,u266,u267⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u265 u266 u267 := h0
end Chunk841Part25Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked25 : ¬Possible u0 u265 u266 u267 := Chunk841Part25Cap3200.result
theorem ans25 : ¬Possible (outside 29 841) (spread 29 29 0x202507fe) (spread 29 29 0x208829fe) (spread 29 29 0x37fffd80) := checked25
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part26Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u46,u47,u5⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u46 u47 u5 := h0
end Chunk841Part26Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked26 : ¬Possible u0 u46 u47 u5 := Chunk841Part26Cap3200.result
theorem ans26 : ¬Possible (outside 29 841) (spread 29 29 0x201557fa) (spread 29 29 0x22aaaaae) (spread 29 29 0x3ffff800) := checked26
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part27Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u268,u269,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u268 u269 u3 := h0
end Chunk841Part27Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked27 : ¬Possible u0 u268 u269 u3 := Chunk841Part27Cap3200.result
theorem ans27 : ¬Possible (outside 29 841) (spread 29 29 0x2054bf7e) (spread 29 29 0x212b5bde) (spread 29 29 0x3fffe000) := checked27
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part28Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81,90]
private def s0 : St := ⟨u0,u270,u271,u272⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u270 u271 u272 := h0
end Chunk841Part28Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked28 : ¬Possible u0 u270 u271 u272 := Chunk841Part28Cap3200.result
theorem ans28 : ¬Possible (outside 29 841) (spread 29 29 0x2142bf7e) (spread 29 29 0x28b557fa) (spread 29 29 0x377ffdd8) := checked28
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part29Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u273,u274,u275⟩
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 10 1
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 10 2
private theorem h4 : Dead s4 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 5 1
private theorem h5 : Dead s5 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 5 2
private theorem h6 : Dead s6 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u273 u274 u275 := h0
end Chunk841Part29Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked29 : ¬Possible u0 u273 u274 u275 := Chunk841Part29Cap3200.result
theorem ans29 : ¬Possible (outside 29 841) (spread 29 29 0x200105a0) (spread 29 29 0x20404626) (spread 29 29 0x2040915c) := checked29
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part30Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u276,u277,u278⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u276 u277 u278 := h0
end Chunk841Part30Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked30 : ¬Possible u0 u276 u277 u278 := Chunk841Part30Cap3200.result
theorem ans30 : ¬Possible (outside 29 841) (spread 29 29 0x2005556a) (spread 29 29 0x202aaaaa) (spread 29 29 0x377bfd80) := checked30
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part31Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [12,24,36,48,60,72,84,96]
private def s0 : St := ⟨u0,u279,u280,u281⟩
private def s1 : St := child s0 12 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 12 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 12 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u279 u280 u281 := h0
end Chunk841Part31Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked31 : ¬Possible u0 u279 u280 u281 := Chunk841Part31Cap3200.result
theorem ans31 : ¬Possible (outside 29 841) (spread 29 29 0x3f9ff000) (spread 29 29 0x208833ee) (spread 29 29 0x21031f7e) := checked31
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part32Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u42,u282,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u42 u282 u3 := h0
end Chunk841Part32Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked32 : ¬Possible u0 u42 u282 u3 := Chunk841Part32Cap3200.result
theorem ans32 : ¬Possible (outside 29 841) (spread 29 29 0x205c7ffe) (spread 29 29 0x21239ffe) (spread 29 29 0x3fffe000) := checked32
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part33Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u283,u284,u285⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u283 u284 u285 := h0
end Chunk841Part33Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked33 : ¬Possible u0 u283 u284 u285 := Chunk841Part33Cap3200.result
theorem ans33 : ¬Possible (outside 29 841) (spread 29 29 0x202547fe) (spread 29 29 0x2050bd7e) (spread 29 29 0x37fdff00) := checked33
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part34Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u286,u287,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u286 u287 u3 := h0
end Chunk841Part34Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked34 : ¬Possible u0 u286 u287 u3 := Chunk841Part34Cap3200.result
theorem ans34 : ¬Possible (outside 29 841) (spread 29 29 0x20695bfe) (spread 29 29 0x2116b7fe) (spread 29 29 0x3fffe000) := checked34
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part35Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u288,u289,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u288 u289 u3 := h0
end Chunk841Part35Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked35 : ¬Possible u0 u288 u289 u3 := Chunk841Part35Cap3200.result
theorem ans35 : ¬Possible (outside 29 841) (spread 29 29 0x20295bfe) (spread 29 29 0x2156bf7e) (spread 29 29 0x3fffe000) := checked35
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part36Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154,1,30]
private def s0 : St := ⟨u0,u290,u291,u292⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u290 u291 u292 := h0
end Chunk841Part36Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked36 : ¬Possible u0 u290 u291 u292 := Chunk841Part36Cap3200.result
theorem ans36 : ¬Possible (outside 29 841) (spread 29 29 0x201a4db6) (spread 29 29 0x2004967e) (spread 29 29 0x3ffffc00) := checked36
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part37Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u293,u21,u41⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u293 u21 u41 := h0
end Chunk841Part37Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked37 : ¬Possible u0 u293 u21 u41 := Chunk841Part37Cap3200.result
theorem ans37 : ¬Possible (outside 29 841) (spread 29 29 0x20445ffa) (spread 29 29 0x22aaaaaa) (spread 29 29 0x37b19800) := checked37
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part38Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56]
private def s0 : St := ⟨u0,u294,u295,u296⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u294 u295 u296 := h0
end Chunk841Part38Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked38 : ¬Possible u0 u294 u295 u296 := Chunk841Part38Cap3200.result
theorem ans38 : ¬Possible (outside 29 841) (spread 29 29 0x30034ff6) (spread 29 29 0x200471de) (spread 29 29 0x2495a790) := checked38
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part39Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [14,28,42,56,70,84,98,112]
private def s0 : St := ⟨u0,u297,u298,u299⟩
private def s1 : St := child s0 14 0
private theorem h1 : Dead s1 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 14 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 14 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u297 u298 u299 := h0
end Chunk841Part39Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked39 : ¬Possible u0 u297 u298 u299 := Chunk841Part39Cap3200.result
theorem ans39 : ¬Possible (outside 29 841) (spread 29 29 0x28fdf800) (spread 29 29 0x207068fc) (spread 29 29 0x3007c3fe) := checked39
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part40Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36]
private def s0 : St := ⟨u0,u300,u301,u302⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u300 u301 u302 := h0
end Chunk841Part40Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked40 : ¬Possible u0 u300 u301 u302 := Chunk841Part40Cap3200.result
theorem ans40 : ¬Possible (outside 29 841) (spread 29 29 0x2001157c) (spread 29 29 0x2140267c) (spread 29 29 0x240017c4) := checked40
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part41Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [8,16,24,32,40,48,56,64,72]
private def s0 : St := ⟨u0,u303,u304,u305⟩
private def s1 : St := child s0 8 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 8 1
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 8 2
private def s4 : St := child s3 16 0
private theorem h4 : Dead s4 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 16 1
private theorem h5 : Dead s5 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 16 2
private theorem h6 : Dead s6 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=16) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u303 u304 u305 := h0
end Chunk841Part41Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked41 : ¬Possible u0 u303 u304 u305 := Chunk841Part41Cap3200.result
theorem ans41 : ¬Possible (outside 29 841) (spread 29 29 0x20402950) (spread 29 29 0x20804534) (spread 29 29 0x28054180) := checked41
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part42Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u306,u307,u308⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u306 u307 u308 := h0
end Chunk841Part42Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked42 : ¬Possible u0 u306 u307 u308 := Chunk841Part42Cap3200.result
theorem ans42 : ¬Possible (outside 29 841) (spread 29 29 0x201b8dfe) (spread 29 29 0x20647efe) (spread 29 29 0x3fffff00) := checked42
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part43Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u309,u310,u311⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u309 u310 u311 := h0
end Chunk841Part43Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked43 : ¬Possible u0 u309 u310 u311 := Chunk841Part43Cap3200.result
theorem ans43 : ¬Possible (outside 29 841) (spread 29 29 0x200482bc) (spread 29 29 0x2cdef700) (spread 29 29 0x20406cf6) := checked43
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part44Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u312,u313,u314⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u312 u313 u314 := h0
end Chunk841Part44Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked44 : ¬Possible u0 u312 u313 u314 := Chunk841Part44Cap3200.result
theorem ans44 : ¬Possible (outside 29 841) (spread 29 29 0x21239e00) (spread 29 29 0x20126c3e) (spread 29 29 0x240db37e) := checked44
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part45Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u315,u316,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u315 u316 u3 := h0
end Chunk841Part45Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked45 : ¬Possible u0 u315 u316 u3 := Chunk841Part45Cap3200.result
theorem ans45 : ¬Possible (outside 29 841) (spread 29 29 0x2056af7e) (spread 29 29 0x21295bde) (spread 29 29 0x3fffe000) := checked45
end Palette841
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked46 : ¬Possible u0 u346 0x2000000000000000000000000000020000000000000000000000000000000000010000000000000000000000000000100000008000000000000000000001000000080000004000000000000010000000800000040000002000000000000008000000400000020000000 0x2000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000000000000 := KFast841Aux.sound 26 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans46 : ¬Possible (outside 29 841) (spread 29 29 0x210e73de) (spread 29 29 0x22119dee) (spread 29 29 0x3ffffffc) := checked46
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part47Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110]
private def s0 : St := ⟨u0,u48,u317,u19⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u48 u317 u19 := h0
end Chunk841Part47Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked47 : ¬Possible u0 u48 u317 u19 := Chunk841Part47Cap3200.result
theorem ans47 : ¬Possible (outside 29 841) (spread 29 29 0x20399dfe) (spread 29 29 0x22466ffe) (spread 29 29 0x3ffff000) := checked47
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part48Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u318,u319,u320⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u318 u319 u320 := h0
end Chunk841Part48Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked48 : ¬Possible u0 u318 u319 u320 := Chunk841Part48Cap3200.result
theorem ans48 : ¬Possible (outside 29 841) (spread 29 29 0x3180fffc) (spread 29 29 0x202a0a8a) (spread 29 29 0x22417fae) := checked48
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part49Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u321,u322,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u321 u322 u3 := h0
end Chunk841Part49Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked49 : ¬Possible u0 u321 u322 u3 := Chunk841Part49Cap3200.result
theorem ans49 : ¬Possible (outside 29 841) (spread 29 29 0x205cbf7e) (spread 29 29 0x21235ffe) (spread 29 29 0x3fffe000) := checked49
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part50Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u323,u43,u324⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u323 u43 u324 := h0
end Chunk841Part50Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked50 : ¬Possible u0 u323 u43 u324 := Chunk841Part50Cap3200.result
theorem ans50 : ¬Possible (outside 29 841) (spread 29 29 0x21119dde) (spread 29 29 0x3fffff80) (spread 29 29 0x22466eee) := checked50
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part51Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u325,u326,u5⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u325 u326 u5 := h0
end Chunk841Part51Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked51 : ¬Possible u0 u325 u326 u5 := Chunk841Part51Cap3200.result
theorem ans51 : ¬Possible (outside 29 841) (spread 29 29 0x203557fe) (spread 29 29 0x228aabbe) (spread 29 29 0x3ffff800) := checked51
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part52Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u46,u21,u327⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u46 u21 u327 := h0
end Chunk841Part52Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked52 : ¬Possible u0 u46 u21 u327 := Chunk841Part52Cap3200.result
theorem ans52 : ¬Possible (outside 29 841) (spread 29 29 0x201557fa) (spread 29 29 0x22aaaaaa) (spread 29 29 0x37ff6006) := checked52
end Palette841
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked53 : ¬Possible u0 u346 0x2000000100000000000000400000020000001000000000000004000000200000000000000000000000000000000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000000 0x2000000000000008000000000000000000000000000080000004000000200000010000000800000040000000000000100000008000000400000020000001000000080000004000000000000010000000800000040000002000000100000008000000000000000000000 := KFast841Aux.sound 29 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans53 : ¬Possible (outside 29 841) (spread 29 29 0x210e73de) (spread 29 29 0x3761fffe) (spread 29 29 0x28fdfdf8) := checked53
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part54Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140]
private def s0 : St := ⟨u0,u47,u328,u20⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private def s4 : St := child s3 20 0
private theorem h4 : Dead s4 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 20 1
private theorem h5 : Dead s5 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 20 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u47 u328 u20 := h0
end Chunk841Part54Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked54 : ¬Possible u0 u47 u328 u20 := Chunk841Part54Cap3200.result
theorem ans54 : ¬Possible (outside 29 841) (spread 29 29 0x22aaaaae) (spread 29 29 0x281557fe) (spread 29 29 0x37ff6000) := checked54
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part55Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,130,140]
private def s0 : St := ⟨u0,u45,u40,u20⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private def s4 : St := child s3 20 0
private theorem h4 : Dead s4 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 20 1
private theorem h5 : Dead s5 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 20 2
private theorem h6 : Dead s6 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u45 u40 u20 := h0
end Chunk841Part55Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked55 : ¬Possible u0 u45 u40 u20 := Chunk841Part55Cap3200.result
theorem ans55 : ¬Possible (outside 29 841) (spread 29 29 0x221557fe) (spread 29 29 0x28aaaabe) (spread 29 29 0x37ff6000) := checked55
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part56Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u48,u329,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u48 u329 u3 := h0
end Chunk841Part56Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked56 : ¬Possible u0 u48 u329 u3 := Chunk841Part56Cap3200.result
theorem ans56 : ¬Possible (outside 29 841) (spread 29 29 0x20399dfe) (spread 29 29 0x21467ffe) (spread 29 29 0x3fffe000) := checked56
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part57Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u330,u331,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private def s4 : St := child s3 22 0
private theorem h4 : Dead s4 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 22 1
private theorem h5 : Dead s5 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 22 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u330 u331 u3 := h0
end Chunk841Part57Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked57 : ¬Possible u0 u330 u331 u3 := Chunk841Part57Cap3200.result
theorem ans57 : ¬Possible (outside 29 841) (spread 29 29 0x20395dfe) (spread 29 29 0x2146bf7e) (spread 29 29 0x3fffe000) := checked57
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part58Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u332,u333,u334⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u332 u333 u334 := h0
end Chunk841Part58Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked58 : ¬Possible u0 u332 u333 u334 := Chunk841Part58Cap3200.result
theorem ans58 : ¬Possible (outside 29 841) (spread 29 29 0x20126db6) (spread 29 29 0x204c9b76) (spread 29 29 0x3ffffe00) := checked58
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part59Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,143,154]
private def s0 : St := ⟨u0,u44,u21,u5⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u44 u21 u5 := h0
end Chunk841Part59Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked59 : ¬Possible u0 u44 u21 u5 := Chunk841Part59Cap3200.result
theorem ans59 : ¬Possible (outside 29 841) (spread 29 29 0x201557fe) (spread 29 29 0x22aaaaaa) (spread 29 29 0x3ffff800) := checked59
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part60Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110]
private def s0 : St := ⟨u0,u335,u336,u19⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u335 u336 u19 := h0
end Chunk841Part60Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked60 : ¬Possible u0 u335 u336 u19 := Chunk841Part60Cap3200.result
theorem ans60 : ¬Possible (outside 29 841) (spread 29 29 0x20199dfe) (spread 29 29 0x22666eee) (spread 29 29 0x3ffff000) := checked60
end Palette841
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk841Part61Cap3200
open KFast841Aux KFast841AuxP KFast841Axis KFast841Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110]
private def s0 : St := ⟨u0,u337,u338,u3⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private def s4 : St := child s3 20 0
private theorem h4 : Dead s4 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 20 1
private theorem h5 : Dead s5 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 20 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u337 u338 u3 := h0
end Chunk841Part61Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette841
open KFast841Aux KFast841KPalette
private theorem checked61 : ¬Possible u0 u337 u338 u3 := Chunk841Part61Cap3200.result
theorem ans61 : ¬Possible (outside 29 841) (spread 29 29 0x201cb7fe) (spread 29 29 0x21635ffe) (spread 29 29 0x3fffe000) := checked61
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group0 : List Rule := [Rule.mk 0x200000d0 0x20000d3c 0x20000fe0,Rule.mk 0x20001c40 0x20104d14 0x20200406,Rule.mk 0x2001542a 0x2002aaaa 0x303ffe00,Rule.mk 0x214a5ade 0x2494b6fe 0x3fdffdfe,Rule.mk 0x20002048 0x20010154 0x249dffc0,Rule.mk 0x20445cfa 0x2000a822 0x379bfcde,Rule.mk 0x200042e2 0x200092d0 0x20024530,Rule.mk 0x20006036 0x2000810e 0x3dffffb8]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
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
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group8 : List Rule := [Rule.mk 0x20000208 0x20101200 0x20140208,Rule.mk 0x20020e0e 0x200818ee 0x2ffffe00,Rule.mk 0x3dfffbc0 0x222266ee 0x2401bb34,Rule.mk 0x20000b40 0x20022d12 0x2018845a,Rule.mk 0x2000a122 0x202143d2 0x2075ffb0,Rule.mk 0x20666efe 0x22199dfe 0x3ffff000,Rule.mk 0x20a4b6f6 0x210b5bde 0x3fdffdf8,Rule.mk 0x22455ffe 0x28aaaabe 0x37b19800]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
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
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group16 : List Rule := [Rule.mk 0x2000587e 0x20201cfe 0x28843970,Rule.mk 0x205c7ffe 0x20a38fbe 0x3fffc000,Rule.mk 0x200095fe 0x20485a96 0x2cde7de0,Rule.mk 0x209557fe 0x222aaaee 0x3ffff800,Rule.mk 0x23119dde 0x20666efe 0x3fffff80,Rule.mk 0x201557fe 0x2aaaaaaa 0x37ff6000,Rule.mk 0x20122d1e 0x202517f2 0x377ffd00,Rule.mk 0x20002ff0 0x202d6bf8 0x201c039c]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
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
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group24 : List Rule := [Rule.mk 0x20aaaaba 0x221557fe 0x3ffff800,Rule.mk 0x202507fe 0x208829fe 0x37fffd80,Rule.mk 0x201557fa 0x22aaaaae 0x3ffff800,Rule.mk 0x2054bf7e 0x212b5bde 0x3fffe000,Rule.mk 0x2142bf7e 0x28b557fa 0x377ffdd8,Rule.mk 0x200105a0 0x20404626 0x2040915c,Rule.mk 0x2005556a 0x202aaaaa 0x377bfd80,Rule.mk 0x3f9ff000 0x208833ee 0x21031f7e]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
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
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group32 : List Rule := [Rule.mk 0x205c7ffe 0x21239ffe 0x3fffe000,Rule.mk 0x202547fe 0x2050bd7e 0x37fdff00,Rule.mk 0x20695bfe 0x2116b7fe 0x3fffe000,Rule.mk 0x20295bfe 0x2156bf7e 0x3fffe000,Rule.mk 0x201a4db6 0x2004967e 0x3ffffc00,Rule.mk 0x20445ffa 0x22aaaaaa 0x37b19800,Rule.mk 0x30034ff6 0x200471de 0x2495a790,Rule.mk 0x28fdf800 0x207068fc 0x3007c3fe]
theorem group32_ok (r : Rule) (h : r ∈ group32) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
  simp only [group32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans32
  · exact ans33
  · exact ans34
  · exact ans35
  · exact ans36
  · exact ans37
  · exact ans38
  · exact ans39
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group40 : List Rule := [Rule.mk 0x2001157c 0x2140267c 0x240017c4,Rule.mk 0x20402950 0x20804534 0x28054180,Rule.mk 0x201b8dfe 0x20647efe 0x3fffff00,Rule.mk 0x200482bc 0x2cdef700 0x20406cf6,Rule.mk 0x21239e00 0x20126c3e 0x240db37e,Rule.mk 0x2056af7e 0x21295bde 0x3fffe000,Rule.mk 0x210e73de 0x22119dee 0x3ffffffc,Rule.mk 0x20399dfe 0x22466ffe 0x3ffff000]
theorem group40_ok (r : Rule) (h : r ∈ group40) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
  simp only [group40,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans40
  · exact ans41
  · exact ans42
  · exact ans43
  · exact ans44
  · exact ans45
  · exact ans46
  · exact ans47
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group48 : List Rule := [Rule.mk 0x3180fffc 0x202a0a8a 0x22417fae,Rule.mk 0x205cbf7e 0x21235ffe 0x3fffe000,Rule.mk 0x21119dde 0x3fffff80 0x22466eee,Rule.mk 0x203557fe 0x228aabbe 0x3ffff800,Rule.mk 0x201557fa 0x22aaaaaa 0x37ff6006,Rule.mk 0x210e73de 0x3761fffe 0x28fdfdf8,Rule.mk 0x22aaaaae 0x281557fe 0x37ff6000,Rule.mk 0x221557fe 0x28aaaabe 0x37ff6000]
theorem group48_ok (r : Rule) (h : r ∈ group48) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
  simp only [group48,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans48
  · exact ans49
  · exact ans50
  · exact ans51
  · exact ans52
  · exact ans53
  · exact ans54
  · exact ans55
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
def group56 : List Rule := [Rule.mk 0x20399dfe 0x21467ffe 0x3fffe000,Rule.mk 0x20395dfe 0x2146bf7e 0x3fffe000,Rule.mk 0x20126db6 0x204c9b76 0x3ffffe00,Rule.mk 0x201557fe 0x22aaaaaa 0x3ffff800,Rule.mk 0x20199dfe 0x22666eee 0x3ffff000,Rule.mk 0x201cb7fe 0x21635ffe 0x3fffe000]
theorem group56_ok (r : Rule) (h : r ∈ group56) : ¬Possible (outside 29 841) (spread 29 29 r.a) (spread 29 29 r.b) (spread 29 29 r.c) := by
  simp only [group56,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans56
  · exact ans57
  · exact ans58
  · exact ans59
  · exact ans60
  · exact ans61
end Palette841
set_option maxRecDepth 40000
namespace Palette841
open KFast841Aux KFast841KPalette
theorem result : ¬TargetSums.Avoidable 841 3 := by
  apply reduce (q:=29) (d:=29) (lim:=841) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24 ++ group32 ++ group40 ++ group48 ++ group56) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h|h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
  · exact group32_ok r h
  · exact group40_ok r h
  · exact group48_ok r h
  · exact group56_ok r h
end Palette841

theorem TargetSums.composite_841 : TargetSums.composite_841.Statement := Palette841.result
