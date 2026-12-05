import TargetSums.Statements
/- The subset-sum library is kardashev’s. The branch rule and fast highest-bit function are from colonist-one’s accepted 361 answer, using reticuli’s half-domain observation. Kardashev generated the orders and proofs for these primes. Apache-2.0. -/
namespace KBand313Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end KBand313Sum
namespace KBand313Axis
open KBand313Sum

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

end KBand313Axis

namespace KBand313Aux
open KBand313Sum KBand313Axis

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

end KBand313Aux
namespace KBand313Aux
open KBand313Sum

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
end KBand313Aux
namespace KBand313AuxP
open KBand313Sum KBand313Axis KBand313Aux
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
  apply KBand313Aux.splitSafe mem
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
  KBand313Aux.sound _ _ _ _ _ ps ok
end KBand313AuxP
namespace KBand313Aux
open KBand313Sum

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

end KBand313Aux

namespace KBand313Axis3
open KBand313Sum

/- (ColonistOne) The highest set bit by ten shifts (exact below 2^1024). The kernel reduces `Nat.log2` one bit at a time
(measured 6.4 ms on a 320-bit number, this 0.27 ms); `sound3` never depends on which number is chosen. -/
def hstep (n s : Nat) (k : Nat → Nat → Nat) (acc : Nat) : Nat :=
  if n >>> s = 0 then k n acc else k (n >>> s) (acc + s)
def hb (n : Nat) : Nat :=
  hstep n 512 (fun n a => hstep n 256 (fun n a => hstep n 128 (fun n a => hstep n 64 (fun n a => hstep n 32 (fun n a =>
  hstep n 16 (fun n a => hstep n 8 (fun n a => hstep n 4 (fun n a => hstep n 2 (fun n a => hstep n 1 (fun _ a => a)
  a) a) a) a) a) a) a) a) a) 0
def low3 (x : Nat) := hb (x ^^^ (x-1))

/-- (ColonistOne) kardashev's `closes` with another rule for the next number: a forced one first (as before), else the largest
number of `M` with two colours left, else the next of `ps`, else the largest number of `M`. Only the rule differs. -/
def choose3 (l M : Nat) : List Nat → Nat × List Nat
  | [] => (if l &&& M != 0 then hb (l &&& M) else low3 l, [])
  | p::ps => if l.testBit p then (p,ps) else choose3 l M ps

def nextSlot3 (l a b c M : Nat) (ps : List Nat) : Nat × List Nat :=
  let f := forced l a b c
  if f=0 then
    let two := l &&& M &&& (a ||| b ||| c)
    if two=0 then choose3 l M ps else (hb two, ps)
  else (low3 f, ps)

def closes3 : Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0,_,_,_,_,_,_ => false
  | fuel+1,l,a,b,c,M,ps =>
    if l &&& a &&& b &&& c != 0 then true else
    let (p,rest) := nextSlot3 l a b c M ps
    let newL := clear l p
    l.testBit p &&
      (a.testBit p || closes3 fuel newL (next a p) b c M rest) &&
      (b==a || b.testBit p || closes3 fuel newL a (next b p) c M rest) &&
      (c==a || c==b || c.testBit p || closes3 fuel newL a b (next c p) M rest)
end KBand313Axis3

namespace KBand313Aux
open KBand313Sum

/-- (ColonistOne) kardashev's `sound`, for `closes3`: the proof never looks at how the number is chosen. -/
theorem sound3 (fuel l a b c M : Nat) (ps : List Nat)
    (ok : KBand313Axis3.closes3 fuel l a b c M ps=true) : ¬ Possible l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [KBand313Axis3.closes3] at ok
    split at ok
    · apply conflictSafe; intro e; simp [e] at *
    · cases slot : KBand313Axis3.nextSlot3 l a b c M ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply splitSafe hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc
end KBand313Aux

namespace KBand313AuxP
open KBand313Sum KBand313Aux
theorem checked3 {fuel : Nat} {s : St} {M : Nat} {ps : List Nat}
    (ok : KBand313Axis3.closes3 fuel s.left s.a s.b s.c M ps = true) : Dead s :=
  KBand313Aux.sound3 _ _ _ _ _ _ ps ok
end KBand313AuxP

namespace KBand313Aux
open KBand313Sum

/-- (ColonistOne) If no 3-colouring of a set `S` of numbers between 1 and `p-1` avoids `p` (`dead`), then `p` is not avoidable:
`from_number` gives a one-colour set inside `S` summing to `p`, and `sortedWitness` (both kardashev's) makes it a witness. -/
theorem prime_of {p S : Nat} (hlt : S < 2^p) (h0 : S.testBit 0 = false)
    (dead : ¬Possible S (2^p) (2^p) (2^p)) : ¬TargetSums.Avoidable p 3 := by
  rintro ⟨f,no⟩
  obtain ⟨k,xs,nd,sm,all⟩ := from_number (f:=f) dead
  apply no
  apply sortedWitness nd sm
  intro v hv
  obtain ⟨bit,col⟩ := all v hv
  refine ⟨?_,?_,col⟩
  · rcases Nat.eq_zero_or_pos v with h|h
    · subst h; rw [h0] at bit; exact absurd bit (by decide)
    · exact h
  · apply Classical.byContradiction
    intro hge
    have off : S.testBit v = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [off] at bit; exact absurd bit (by decide)
end KBand313Aux
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace KBand313Leaf313
open KBand313Aux KBand313AuxP
private def priority : List Nat := [29,42,112,102,41,95,84,129,64,110,114,14,19,101]
private def small : Nat := 0x3fffffffffffffffffffffffffffffffffe
private def pool : Nat := 0x1ffffffffffffffffffffffffffffffffffffffe00003fffffffffffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^313,2^313,2^313⟩
private def s1 : St := child s0 29 0
private def s2 : St := child s1 42 0
private def s3 : St := child s2 112 0
private def s4 : St := child s3 130 1
private def s5 : St := child s4 102 0
private def s6 : St := child s5 99 1
private theorem h6 : Dead s6 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s5 99 2
private theorem h7 : Dead s7 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 99 0 ≠ true)=true)) h)
  · exact fun _ => h6
  · exact fun _ => h7
private def s8 : St := child s4 102 1
private def s9 : St := child s8 81 0
private theorem h9 : Dead s9 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 81 2
private def s11 : St := child s10 41 0
private theorem h11 : Dead s11 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s12 : St := child s10 41 1
private theorem h12 : Dead s12 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s13 : St := child s10 41 2
private theorem h13 : Dead s13 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h10 : Dead s10 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h11
  · exact fun _ => h12
  · exact fun _ => h13
private theorem h8 : Dead s8 := by
  apply splitAt (p:=81) (by decide +kernel)
  · exact fun _ => h9
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s8 81 1 ≠ true)=true)) h)
  · exact fun _ => h10
private def s14 : St := child s4 102 2
private def s15 : St := child s14 41 0
private def s16 : St := child s15 131 1
private theorem h16 : Dead s16 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s15 131 2
private theorem h17 : Dead s17 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h15 : Dead s15 := by
  apply splitAt (p:=131) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s15 131 0 ≠ true)=true)) h)
  · exact fun _ => h16
  · exact fun _ => h17
private def s18 : St := child s14 41 1
private def s19 : St := child s18 95 0
private theorem h19 : Dead s19 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s20 : St := child s18 95 1
private theorem h20 : Dead s20 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s21 : St := child s18 95 2
private theorem h21 : Dead s21 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h18 : Dead s18 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h19
  · exact fun _ => h20
  · exact fun _ => h21
private def s22 : St := child s14 41 2
private def s23 : St := child s22 95 0
private theorem h23 : Dead s23 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s22 95 1
private theorem h24 : Dead s24 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s25 : St := child s22 95 2
private theorem h25 : Dead s25 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h24
  · exact fun _ => h25
private theorem h14 : Dead s14 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h15
  · exact fun _ => h18
  · exact fun _ => h22
private theorem h4 : Dead s4 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h8
  · exact fun _ => h14
private theorem h3 : Dead s3 := by
  apply splitAt (p:=130) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 130 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 130 2 ≠ true)=true)) h)
private def s26 : St := child s2 112 1
private def s27 : St := child s26 102 0
private def s28 : St := child s27 41 0
private def s29 : St := child s28 201 2
private def s30 : St := child s29 128 1
private theorem h30 : Dead s30 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s31 : St := child s29 128 2
private theorem h31 : Dead s31 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h29 : Dead s29 := by
  apply splitAt (p:=128) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s29 128 0 ≠ true)=true)) h)
  · exact fun _ => h30
  · exact fun _ => h31
private theorem h28 : Dead s28 := by
  apply splitAt (p:=201) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s28 201 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s28 201 1 ≠ true)=true)) h)
  · exact fun _ => h29
private def s32 : St := child s27 41 1
private def s33 : St := child s32 95 0
private def s34 : St := child s33 116 1
private theorem h34 : Dead s34 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s35 : St := child s33 116 2
private theorem h35 : Dead s35 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h33 : Dead s33 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s33 116 0 ≠ true)=true)) h)
  · exact fun _ => h34
  · exact fun _ => h35
private def s36 : St := child s32 95 1
private theorem h36 : Dead s36 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s37 : St := child s32 95 2
private def s38 : St := child s37 84 0
private theorem h38 : Dead s38 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s39 : St := child s37 84 1
private theorem h39 : Dead s39 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s40 : St := child s37 84 2
private theorem h40 : Dead s40 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h37 : Dead s37 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h38
  · exact fun _ => h39
  · exact fun _ => h40
private theorem h32 : Dead s32 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h36
  · exact fun _ => h37
private def s41 : St := child s27 41 2
private def s42 : St := child s41 95 0
private theorem h42 : Dead s42 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s41 95 1
private def s44 : St := child s43 106 0
private theorem h44 : Dead s44 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s45 : St := child s43 106 2
private theorem h45 : Dead s45 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h43 : Dead s43 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h44
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s43 106 1 ≠ true)=true)) h)
  · exact fun _ => h45
private def s46 : St := child s41 95 2
private def s47 : St := child s46 84 0
private theorem h47 : Dead s47 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s46 84 1
private theorem h48 : Dead s48 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s49 : St := child s46 84 2
private theorem h49 : Dead s49 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h46 : Dead s46 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h48
  · exact fun _ => h49
private theorem h41 : Dead s41 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h43
  · exact fun _ => h46
private theorem h27 : Dead s27 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h32
  · exact fun _ => h41
private def s50 : St := child s26 102 1
private def s51 : St := child s50 99 0
private def s52 : St := child s51 41 0
private def s53 : St := child s52 201 2
private def s54 : St := child s53 131 1
private theorem h54 : Dead s54 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s53 131 2
private theorem h55 : Dead s55 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h53 : Dead s53 := by
  apply splitAt (p:=131) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s53 131 0 ≠ true)=true)) h)
  · exact fun _ => h54
  · exact fun _ => h55
private theorem h52 : Dead s52 := by
  apply splitAt (p:=201) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s52 201 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s52 201 1 ≠ true)=true)) h)
  · exact fun _ => h53
private def s56 : St := child s51 41 1
private def s57 : St := child s56 58 0
private theorem h57 : Dead s57 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s58 : St := child s56 58 2
private theorem h58 : Dead s58 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h56 : Dead s56 := by
  apply splitAt (p:=58) (by decide +kernel)
  · exact fun _ => h57
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s56 58 1 ≠ true)=true)) h)
  · exact fun _ => h58
private def s59 : St := child s51 41 2
private def s60 : St := child s59 95 0
private theorem h60 : Dead s60 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s59 95 1
private theorem h61 : Dead s61 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s62 : St := child s59 95 2
private theorem h62 : Dead s62 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h59 : Dead s59 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h61
  · exact fun _ => h62
private theorem h51 : Dead s51 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h52
  · exact fun _ => h56
  · exact fun _ => h59
private def s63 : St := child s50 99 2
private def s64 : St := child s63 41 0
private def s65 : St := child s64 201 2
private def s66 : St := child s65 13 0
private def s67 : St := child s66 95 0
private theorem h67 : Dead s67 := checked3 (fuel:=285) (M:=small) (ps:=priority) (by decide +kernel)
private def s68 : St := child s66 95 1
private theorem h68 : Dead s68 := checked3 (fuel:=285) (M:=small) (ps:=priority) (by decide +kernel)
private def s69 : St := child s66 95 2
private theorem h69 : Dead s69 := checked3 (fuel:=285) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h66 : Dead s66 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h68
  · exact fun _ => h69
private def s70 : St := child s65 13 1
private theorem h70 : Dead s70 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h65 : Dead s65 := by
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h66
  · exact fun _ => h70
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s65 13 2 ≠ true)=true)) h)
private theorem h64 : Dead s64 := by
  apply splitAt (p:=201) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s64 201 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s64 201 1 ≠ true)=true)) h)
  · exact fun _ => h65
private def s71 : St := child s63 41 1
private def s72 : St := child s71 58 0
private theorem h72 : Dead s72 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s73 : St := child s71 58 2
private def s74 : St := child s73 95 0
private theorem h74 : Dead s74 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s73 95 1
private theorem h75 : Dead s75 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s76 : St := child s73 95 2
private theorem h76 : Dead s76 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h73 : Dead s73 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h74
  · exact fun _ => h75
  · exact fun _ => h76
private theorem h71 : Dead s71 := by
  apply splitAt (p:=58) (by decide +kernel)
  · exact fun _ => h72
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s71 58 1 ≠ true)=true)) h)
  · exact fun _ => h73
private def s77 : St := child s63 41 2
private def s78 : St := child s77 95 0
private theorem h78 : Dead s78 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s79 : St := child s77 95 1
private theorem h79 : Dead s79 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s80 : St := child s77 95 2
private theorem h80 : Dead s80 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h77 : Dead s77 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h78
  · exact fun _ => h79
  · exact fun _ => h80
private theorem h63 : Dead s63 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h64
  · exact fun _ => h71
  · exact fun _ => h77
private theorem h50 : Dead s50 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h51
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s50 99 1 ≠ true)=true)) h)
  · exact fun _ => h63
private def s81 : St := child s26 102 2
private def s82 : St := child s81 41 0
private def s83 : St := child s82 201 2
private def s84 : St := child s83 10 0
private def s85 : St := child s84 95 0
private theorem h85 : Dead s85 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s86 : St := child s84 95 1
private theorem h86 : Dead s86 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s87 : St := child s84 95 2
private theorem h87 : Dead s87 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h84 : Dead s84 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h85
  · exact fun _ => h86
  · exact fun _ => h87
private def s88 : St := child s83 10 1
private def s89 : St := child s88 95 0
private theorem h89 : Dead s89 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s90 : St := child s88 95 1
private theorem h90 : Dead s90 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s91 : St := child s88 95 2
private theorem h91 : Dead s91 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h88 : Dead s88 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h89
  · exact fun _ => h90
  · exact fun _ => h91
private theorem h83 : Dead s83 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h84
  · exact fun _ => h88
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s83 10 2 ≠ true)=true)) h)
private theorem h82 : Dead s82 := by
  apply splitAt (p:=201) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s82 201 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s82 201 1 ≠ true)=true)) h)
  · exact fun _ => h83
private def s92 : St := child s81 41 1
private def s93 : St := child s92 95 0
private def s94 : St := child s93 84 0
private theorem h94 : Dead s94 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s95 : St := child s93 84 1
private theorem h95 : Dead s95 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s96 : St := child s93 84 2
private theorem h96 : Dead s96 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h93 : Dead s93 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h94
  · exact fun _ => h95
  · exact fun _ => h96
private def s97 : St := child s92 95 1
private def s98 : St := child s97 106 0
private theorem h98 : Dead s98 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s99 : St := child s97 106 2
private theorem h99 : Dead s99 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h97 : Dead s97 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h98
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s97 106 1 ≠ true)=true)) h)
  · exact fun _ => h99
private def s100 : St := child s92 95 2
private def s101 : St := child s100 116 0
private theorem h101 : Dead s101 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s102 : St := child s100 116 1
private theorem h102 : Dead s102 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h100 : Dead s100 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun _ => h101
  · exact fun _ => h102
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s100 116 2 ≠ true)=true)) h)
private theorem h92 : Dead s92 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h93
  · exact fun _ => h97
  · exact fun _ => h100
private def s103 : St := child s81 41 2
private def s104 : St := child s103 95 0
private def s105 : St := child s104 84 0
private theorem h105 : Dead s105 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s106 : St := child s104 84 1
private theorem h106 : Dead s106 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s107 : St := child s104 84 2
private theorem h107 : Dead s107 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h104 : Dead s104 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h105
  · exact fun _ => h106
  · exact fun _ => h107
private def s108 : St := child s103 95 1
private def s109 : St := child s108 106 0
private theorem h109 : Dead s109 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s110 : St := child s108 106 2
private theorem h110 : Dead s110 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h108 : Dead s108 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h109
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s108 106 1 ≠ true)=true)) h)
  · exact fun _ => h110
private def s111 : St := child s103 95 2
private theorem h111 : Dead s111 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h103 : Dead s103 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h104
  · exact fun _ => h108
  · exact fun _ => h111
private theorem h81 : Dead s81 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h92
  · exact fun _ => h103
private theorem h26 : Dead s26 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h50
  · exact fun _ => h81
private theorem h2 : Dead s2 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h26
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 112 2 ≠ true)=true)) h)
private def s112 : St := child s1 42 1
private def s113 : St := child s112 112 0
private def s114 : St := child s113 102 0
private def s115 : St := child s114 99 1
private def s116 : St := child s115 172 2
private def s117 : St := child s116 70 1
private theorem h117 : Dead s117 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s118 : St := child s116 70 2
private def s119 : St := child s118 71 0
private theorem h119 : Dead s119 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s120 : St := child s118 71 1
private theorem h120 : Dead s120 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h118 : Dead s118 := by
  apply splitAt (p:=71) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h120
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s118 71 2 ≠ true)=true)) h)
private theorem h116 : Dead s116 := by
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s116 70 0 ≠ true)=true)) h)
  · exact fun _ => h117
  · exact fun _ => h118
private theorem h115 : Dead s115 := by
  apply splitAt (p:=172) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s115 172 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s115 172 1 ≠ true)=true)) h)
  · exact fun _ => h116
private def s121 : St := child s114 99 2
private def s122 : St := child s121 70 1
private def s123 : St := child s122 201 2
private def s124 : St := child s123 13 0
private theorem h124 : Dead s124 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private def s125 : St := child s123 13 1
private theorem h125 : Dead s125 := checked3 (fuel:=286) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h123 : Dead s123 := by
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h124
  · exact fun _ => h125
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s123 13 2 ≠ true)=true)) h)
private theorem h122 : Dead s122 := by
  apply splitAt (p:=201) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s122 201 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s122 201 1 ≠ true)=true)) h)
  · exact fun _ => h123
private def s126 : St := child s121 70 2
private def s127 : St := child s126 41 0
private theorem h127 : Dead s127 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s128 : St := child s126 41 1
private theorem h128 : Dead s128 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s129 : St := child s126 41 2
private theorem h129 : Dead s129 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h126 : Dead s126 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h127
  · exact fun _ => h128
  · exact fun _ => h129
private theorem h121 : Dead s121 := by
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s121 70 0 ≠ true)=true)) h)
  · exact fun _ => h122
  · exact fun _ => h126
private theorem h114 : Dead s114 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s114 99 0 ≠ true)=true)) h)
  · exact fun _ => h115
  · exact fun _ => h121
private def s130 : St := child s113 102 1
private def s131 : St := child s130 41 0
private def s132 : St := child s131 131 1
private def s133 : St := child s132 80 0
private theorem h133 : Dead s133 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s134 : St := child s132 80 2
private theorem h134 : Dead s134 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h132 : Dead s132 := by
  apply splitAt (p:=80) (by decide +kernel)
  · exact fun _ => h133
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s132 80 1 ≠ true)=true)) h)
  · exact fun _ => h134
private def s135 : St := child s131 131 2
private def s136 : St := child s135 95 0
private theorem h136 : Dead s136 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s137 : St := child s135 95 1
private theorem h137 : Dead s137 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s138 : St := child s135 95 2
private theorem h138 : Dead s138 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h135 : Dead s135 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h136
  · exact fun _ => h137
  · exact fun _ => h138
private theorem h131 : Dead s131 := by
  apply splitAt (p:=131) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s131 131 0 ≠ true)=true)) h)
  · exact fun _ => h132
  · exact fun _ => h135
private def s139 : St := child s130 41 1
private def s140 : St := child s139 128 0
private def s141 : St := child s140 73 1
private theorem h141 : Dead s141 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s142 : St := child s140 73 2
private theorem h142 : Dead s142 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h140 : Dead s140 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s140 73 0 ≠ true)=true)) h)
  · exact fun _ => h141
  · exact fun _ => h142
private def s143 : St := child s139 128 2
private def s144 : St := child s143 95 0
private theorem h144 : Dead s144 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s145 : St := child s143 95 1
private theorem h145 : Dead s145 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s146 : St := child s143 95 2
private theorem h146 : Dead s146 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h143 : Dead s143 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h144
  · exact fun _ => h145
  · exact fun _ => h146
private theorem h139 : Dead s139 := by
  apply splitAt (p:=128) (by decide +kernel)
  · exact fun _ => h140
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s139 128 1 ≠ true)=true)) h)
  · exact fun _ => h143
private def s147 : St := child s130 41 2
private def s148 : St := child s147 95 0
private theorem h148 : Dead s148 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s149 : St := child s147 95 1
private def s150 : St := child s149 116 0
private theorem h150 : Dead s150 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s151 : St := child s149 116 2
private theorem h151 : Dead s151 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h149 : Dead s149 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun _ => h150
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s149 116 1 ≠ true)=true)) h)
  · exact fun _ => h151
private def s152 : St := child s147 95 2
private def s153 : St := child s152 84 0
private theorem h153 : Dead s153 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s154 : St := child s152 84 1
private theorem h154 : Dead s154 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s155 : St := child s152 84 2
private theorem h155 : Dead s155 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h152 : Dead s152 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h153
  · exact fun _ => h154
  · exact fun _ => h155
private theorem h147 : Dead s147 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h148
  · exact fun _ => h149
  · exact fun _ => h152
private theorem h130 : Dead s130 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h131
  · exact fun _ => h139
  · exact fun _ => h147
private def s156 : St := child s113 102 2
private def s157 : St := child s156 41 0
private def s158 : St := child s157 131 1
private def s159 : St := child s158 95 0
private theorem h159 : Dead s159 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s160 : St := child s158 95 1
private theorem h160 : Dead s160 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s161 : St := child s158 95 2
private theorem h161 : Dead s161 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h158 : Dead s158 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h159
  · exact fun _ => h160
  · exact fun _ => h161
private def s162 : St := child s157 131 2
private def s163 : St := child s162 80 0
private theorem h163 : Dead s163 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s164 : St := child s162 80 1
private theorem h164 : Dead s164 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h162 : Dead s162 := by
  apply splitAt (p:=80) (by decide +kernel)
  · exact fun _ => h163
  · exact fun _ => h164
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s162 80 2 ≠ true)=true)) h)
private theorem h157 : Dead s157 := by
  apply splitAt (p:=131) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s157 131 0 ≠ true)=true)) h)
  · exact fun _ => h158
  · exact fun _ => h162
private def s165 : St := child s156 41 1
private def s166 : St := child s165 95 0
private def s167 : St := child s166 106 1
private theorem h167 : Dead s167 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s168 : St := child s166 106 2
private theorem h168 : Dead s168 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h166 : Dead s166 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s166 106 0 ≠ true)=true)) h)
  · exact fun _ => h167
  · exact fun _ => h168
private def s169 : St := child s165 95 1
private def s170 : St := child s169 135 0
private theorem h170 : Dead s170 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s171 : St := child s169 135 2
private theorem h171 : Dead s171 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h169 : Dead s169 := by
  apply splitAt (p:=135) (by decide +kernel)
  · exact fun _ => h170
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s169 135 1 ≠ true)=true)) h)
  · exact fun _ => h171
private def s172 : St := child s165 95 2
private def s173 : St := child s172 116 0
private theorem h173 : Dead s173 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s174 : St := child s172 116 1
private theorem h174 : Dead s174 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h172 : Dead s172 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun _ => h173
  · exact fun _ => h174
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s172 116 2 ≠ true)=true)) h)
private theorem h165 : Dead s165 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h166
  · exact fun _ => h169
  · exact fun _ => h172
private def s175 : St := child s156 41 2
private def s176 : St := child s175 95 0
private theorem h176 : Dead s176 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s177 : St := child s175 95 1
private def s178 : St := child s177 84 0
private theorem h178 : Dead s178 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s179 : St := child s177 84 1
private theorem h179 : Dead s179 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s180 : St := child s177 84 2
private theorem h180 : Dead s180 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h177 : Dead s177 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h178
  · exact fun _ => h179
  · exact fun _ => h180
private def s181 : St := child s175 95 2
private theorem h181 : Dead s181 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h175 : Dead s175 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h176
  · exact fun _ => h177
  · exact fun _ => h181
private theorem h156 : Dead s156 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h157
  · exact fun _ => h165
  · exact fun _ => h175
private theorem h113 : Dead s113 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h114
  · exact fun _ => h130
  · exact fun _ => h156
private def s182 : St := child s112 112 1
private def s183 : St := child s182 102 0
private def s184 : St := child s183 41 0
private def s185 : St := child s184 95 0
private theorem h185 : Dead s185 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s186 : St := child s184 95 1
private theorem h186 : Dead s186 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s187 : St := child s184 95 2
private def s188 : St := child s187 84 0
private theorem h188 : Dead s188 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s189 : St := child s187 84 1
private theorem h189 : Dead s189 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s190 : St := child s187 84 2
private theorem h190 : Dead s190 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h187 : Dead s187 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h188
  · exact fun _ => h189
  · exact fun _ => h190
private theorem h184 : Dead s184 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h185
  · exact fun _ => h186
  · exact fun _ => h187
private def s191 : St := child s183 41 1
private def s192 : St := child s191 118 0
private theorem h192 : Dead s192 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s193 : St := child s191 118 2
private def s194 : St := child s193 95 0
private theorem h194 : Dead s194 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s195 : St := child s193 95 1
private theorem h195 : Dead s195 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s196 : St := child s193 95 2
private theorem h196 : Dead s196 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h193 : Dead s193 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h194
  · exact fun _ => h195
  · exact fun _ => h196
private theorem h191 : Dead s191 := by
  apply splitAt (p:=118) (by decide +kernel)
  · exact fun _ => h192
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s191 118 1 ≠ true)=true)) h)
  · exact fun _ => h193
private def s197 : St := child s183 41 2
private def s198 : St := child s197 95 0
private theorem h198 : Dead s198 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s199 : St := child s197 95 1
private theorem h199 : Dead s199 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s200 : St := child s197 95 2
private def s201 : St := child s200 84 0
private theorem h201 : Dead s201 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s202 : St := child s200 84 1
private theorem h202 : Dead s202 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s203 : St := child s200 84 2
private theorem h203 : Dead s203 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h200 : Dead s200 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h201
  · exact fun _ => h202
  · exact fun _ => h203
private theorem h197 : Dead s197 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h198
  · exact fun _ => h199
  · exact fun _ => h200
private theorem h183 : Dead s183 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h184
  · exact fun _ => h191
  · exact fun _ => h197
private def s204 : St := child s182 102 1
private def s205 : St := child s204 99 0
private def s206 : St := child s205 57 0
private theorem h206 : Dead s206 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s207 : St := child s205 57 2
private def s208 : St := child s207 41 0
private theorem h208 : Dead s208 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s209 : St := child s207 41 1
private theorem h209 : Dead s209 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s210 : St := child s207 41 2
private theorem h210 : Dead s210 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h207 : Dead s207 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h208
  · exact fun _ => h209
  · exact fun _ => h210
private theorem h205 : Dead s205 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h206
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s205 57 1 ≠ true)=true)) h)
  · exact fun _ => h207
private def s211 : St := child s204 99 2
private def s212 : St := child s211 57 0
private def s213 : St := child s212 41 0
private theorem h213 : Dead s213 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s214 : St := child s212 41 1
private theorem h214 : Dead s214 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s215 : St := child s212 41 2
private theorem h215 : Dead s215 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h212 : Dead s212 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h213
  · exact fun _ => h214
  · exact fun _ => h215
private def s216 : St := child s211 57 2
private def s217 : St := child s216 41 0
private theorem h217 : Dead s217 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s218 : St := child s216 41 1
private theorem h218 : Dead s218 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s219 : St := child s216 41 2
private theorem h219 : Dead s219 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h216 : Dead s216 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h217
  · exact fun _ => h218
  · exact fun _ => h219
private theorem h211 : Dead s211 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h212
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s211 57 1 ≠ true)=true)) h)
  · exact fun _ => h216
private theorem h204 : Dead s204 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h205
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s204 99 1 ≠ true)=true)) h)
  · exact fun _ => h211
private def s220 : St := child s182 102 2
private def s221 : St := child s220 41 0
private def s222 : St := child s221 95 0
private def s223 : St := child s222 84 0
private theorem h223 : Dead s223 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s224 : St := child s222 84 1
private theorem h224 : Dead s224 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s225 : St := child s222 84 2
private theorem h225 : Dead s225 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h222 : Dead s222 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h223
  · exact fun _ => h224
  · exact fun _ => h225
private def s226 : St := child s221 95 1
private def s227 : St := child s226 106 0
private theorem h227 : Dead s227 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s228 : St := child s226 106 2
private theorem h228 : Dead s228 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h226 : Dead s226 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h227
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s226 106 1 ≠ true)=true)) h)
  · exact fun _ => h228
private def s229 : St := child s221 95 2
private def s230 : St := child s229 116 0
private theorem h230 : Dead s230 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s231 : St := child s229 116 1
private theorem h231 : Dead s231 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h229 : Dead s229 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun _ => h230
  · exact fun _ => h231
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s229 116 2 ≠ true)=true)) h)
private theorem h221 : Dead s221 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h222
  · exact fun _ => h226
  · exact fun _ => h229
private def s232 : St := child s220 41 1
private def s233 : St := child s232 118 0
private def s234 : St := child s233 95 0
private theorem h234 : Dead s234 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s235 : St := child s233 95 1
private theorem h235 : Dead s235 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s236 : St := child s233 95 2
private theorem h236 : Dead s236 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h233 : Dead s233 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h234
  · exact fun _ => h235
  · exact fun _ => h236
private def s237 : St := child s232 118 2
private def s238 : St := child s237 93 0
private theorem h238 : Dead s238 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s239 : St := child s237 93 1
private theorem h239 : Dead s239 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h237 : Dead s237 := by
  apply splitAt (p:=93) (by decide +kernel)
  · exact fun _ => h238
  · exact fun _ => h239
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s237 93 2 ≠ true)=true)) h)
private theorem h232 : Dead s232 := by
  apply splitAt (p:=118) (by decide +kernel)
  · exact fun _ => h233
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s232 118 1 ≠ true)=true)) h)
  · exact fun _ => h237
private def s240 : St := child s220 41 2
private def s241 : St := child s240 95 0
private def s242 : St := child s241 84 0
private theorem h242 : Dead s242 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s243 : St := child s241 84 1
private theorem h243 : Dead s243 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s244 : St := child s241 84 2
private theorem h244 : Dead s244 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h241 : Dead s241 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h242
  · exact fun _ => h243
  · exact fun _ => h244
private def s245 : St := child s240 95 1
private theorem h245 : Dead s245 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s246 : St := child s240 95 2
private theorem h246 : Dead s246 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h240 : Dead s240 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h241
  · exact fun _ => h245
  · exact fun _ => h246
private theorem h220 : Dead s220 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h221
  · exact fun _ => h232
  · exact fun _ => h240
private theorem h182 : Dead s182 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h183
  · exact fun _ => h204
  · exact fun _ => h220
private def s247 : St := child s112 112 2
private def s248 : St := child s247 102 0
private def s249 : St := child s248 41 0
private def s250 : St := child s249 95 0
private theorem h250 : Dead s250 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s251 : St := child s249 95 1
private def s252 : St := child s251 84 0
private theorem h252 : Dead s252 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s253 : St := child s251 84 1
private theorem h253 : Dead s253 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s254 : St := child s251 84 2
private theorem h254 : Dead s254 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h251 : Dead s251 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h252
  · exact fun _ => h253
  · exact fun _ => h254
private def s255 : St := child s249 95 2
private theorem h255 : Dead s255 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h249 : Dead s249 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h250
  · exact fun _ => h251
  · exact fun _ => h255
private def s256 : St := child s248 41 1
private def s257 : St := child s256 95 0
private theorem h257 : Dead s257 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s258 : St := child s256 95 1
private theorem h258 : Dead s258 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s259 : St := child s256 95 2
private def s260 : St := child s259 106 0
private theorem h260 : Dead s260 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s261 : St := child s259 106 1
private theorem h261 : Dead s261 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h259 : Dead s259 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h260
  · exact fun _ => h261
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s259 106 2 ≠ true)=true)) h)
private theorem h256 : Dead s256 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h257
  · exact fun _ => h258
  · exact fun _ => h259
private def s262 : St := child s248 41 2
private def s263 : St := child s262 95 0
private theorem h263 : Dead s263 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s264 : St := child s262 95 1
private def s265 : St := child s264 84 0
private theorem h265 : Dead s265 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s266 : St := child s264 84 1
private theorem h266 : Dead s266 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s267 : St := child s264 84 2
private theorem h267 : Dead s267 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h264 : Dead s264 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h265
  · exact fun _ => h266
  · exact fun _ => h267
private def s268 : St := child s262 95 2
private theorem h268 : Dead s268 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h262 : Dead s262 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h263
  · exact fun _ => h264
  · exact fun _ => h268
private theorem h248 : Dead s248 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h249
  · exact fun _ => h256
  · exact fun _ => h262
private def s269 : St := child s247 102 1
private def s270 : St := child s269 41 0
private def s271 : St := child s270 95 0
private def s272 : St := child s271 84 0
private theorem h272 : Dead s272 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s273 : St := child s271 84 1
private theorem h273 : Dead s273 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s274 : St := child s271 84 2
private theorem h274 : Dead s274 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h271 : Dead s271 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h272
  · exact fun _ => h273
  · exact fun _ => h274
private def s275 : St := child s270 95 1
private theorem h275 : Dead s275 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private def s276 : St := child s270 95 2
private theorem h276 : Dead s276 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h270 : Dead s270 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h271
  · exact fun _ => h275
  · exact fun _ => h276
private def s277 : St := child s269 41 1
private def s278 : St := child s277 128 0
private def s279 : St := child s278 95 0
private theorem h279 : Dead s279 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s280 : St := child s278 95 1
private theorem h280 : Dead s280 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s281 : St := child s278 95 2
private theorem h281 : Dead s281 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h278 : Dead s278 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h279
  · exact fun _ => h280
  · exact fun _ => h281
private def s282 : St := child s277 128 2
private def s283 : St := child s282 73 0
private theorem h283 : Dead s283 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s284 : St := child s282 73 1
private theorem h284 : Dead s284 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h282 : Dead s282 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h283
  · exact fun _ => h284
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s282 73 2 ≠ true)=true)) h)
private theorem h277 : Dead s277 := by
  apply splitAt (p:=128) (by decide +kernel)
  · exact fun _ => h278
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s277 128 1 ≠ true)=true)) h)
  · exact fun _ => h282
private def s285 : St := child s269 41 2
private def s286 : St := child s285 95 0
private def s287 : St := child s286 84 0
private theorem h287 : Dead s287 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s288 : St := child s286 84 1
private theorem h288 : Dead s288 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s289 : St := child s286 84 2
private theorem h289 : Dead s289 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h286 : Dead s286 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h287
  · exact fun _ => h288
  · exact fun _ => h289
private def s290 : St := child s285 95 1
private def s291 : St := child s290 116 0
private theorem h291 : Dead s291 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s292 : St := child s290 116 2
private theorem h292 : Dead s292 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h290 : Dead s290 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun _ => h291
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s290 116 1 ≠ true)=true)) h)
  · exact fun _ => h292
private def s293 : St := child s285 95 2
private theorem h293 : Dead s293 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h285 : Dead s285 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h286
  · exact fun _ => h290
  · exact fun _ => h293
private theorem h269 : Dead s269 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h270
  · exact fun _ => h277
  · exact fun _ => h285
private def s294 : St := child s247 102 2
private def s295 : St := child s294 99 0
private def s296 : St := child s295 41 0
private def s297 : St := child s296 95 0
private theorem h297 : Dead s297 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s298 : St := child s296 95 1
private theorem h298 : Dead s298 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s299 : St := child s296 95 2
private theorem h299 : Dead s299 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h296 : Dead s296 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h297
  · exact fun _ => h298
  · exact fun _ => h299
private def s300 : St := child s295 41 1
private def s301 : St := child s300 95 0
private theorem h301 : Dead s301 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s302 : St := child s300 95 1
private theorem h302 : Dead s302 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s303 : St := child s300 95 2
private theorem h303 : Dead s303 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h300 : Dead s300 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h301
  · exact fun _ => h302
  · exact fun _ => h303
private def s304 : St := child s295 41 2
private def s305 : St := child s304 58 0
private theorem h305 : Dead s305 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s306 : St := child s304 58 1
private theorem h306 : Dead s306 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h304 : Dead s304 := by
  apply splitAt (p:=58) (by decide +kernel)
  · exact fun _ => h305
  · exact fun _ => h306
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s304 58 2 ≠ true)=true)) h)
private theorem h295 : Dead s295 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h296
  · exact fun _ => h300
  · exact fun _ => h304
private def s307 : St := child s294 99 1
private def s308 : St := child s307 41 0
private def s309 : St := child s308 95 0
private theorem h309 : Dead s309 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s310 : St := child s308 95 1
private theorem h310 : Dead s310 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s311 : St := child s308 95 2
private theorem h311 : Dead s311 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h308 : Dead s308 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun _ => h309
  · exact fun _ => h310
  · exact fun _ => h311
private def s312 : St := child s307 41 1
private def s313 : St := child s312 131 0
private theorem h313 : Dead s313 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private def s314 : St := child s312 131 2
private theorem h314 : Dead s314 := checked3 (fuel:=287) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h312 : Dead s312 := by
  apply splitAt (p:=131) (by decide +kernel)
  · exact fun _ => h313
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s312 131 1 ≠ true)=true)) h)
  · exact fun _ => h314
private def s315 : St := child s307 41 2
private theorem h315 : Dead s315 := checked3 (fuel:=288) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h307 : Dead s307 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h308
  · exact fun _ => h312
  · exact fun _ => h315
private theorem h294 : Dead s294 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h295
  · exact fun _ => h307
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s294 99 2 ≠ true)=true)) h)
private theorem h247 : Dead s247 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h248
  · exact fun _ => h269
  · exact fun _ => h294
private theorem h112 : Dead s112 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun _ => h113
  · exact fun _ => h182
  · exact fun _ => h247
private theorem h1 : Dead s1 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h112
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 42 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=29) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 29 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 29 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 313 3 := KBand313Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand313Leaf313

namespace KBand313Leaf317
open KBand313Aux KBand313AuxP
private def priority : List Nat := [29,43,113,104,41,96,85,131,65,111,115,14,19,102]
private def small : Nat := 0xffffffffffffffffffffffffffffffffffe
private def pool : Nat := 0x1fffffffffffffffffffffffffffffffffffffff80000ffffffffffffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^317,2^317,2^317⟩
private def s1 : St := child s0 29 0
private def s2 : St := child s1 43 0
private def s3 : St := child s2 113 0
private def s4 : St := child s3 132 1
private def s5 : St := child s4 104 0
private def s6 : St := child s5 100 1
private theorem h6 : Dead s6 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s5 100 2
private def s8 : St := child s7 71 1
private theorem h8 : Dead s8 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s9 : St := child s7 71 2
private theorem h9 : Dead s9 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h7 : Dead s7 := by
  apply splitAt (p:=71) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s7 71 0 ≠ true)=true)) h)
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h5 : Dead s5 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 100 0 ≠ true)=true)) h)
  · exact fun _ => h6
  · exact fun _ => h7
private def s10 : St := child s4 104 1
private def s11 : St := child s10 81 0
private def s12 : St := child s11 123 1
private theorem h12 : Dead s12 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s13 : St := child s11 123 2
private theorem h13 : Dead s13 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h11 : Dead s11 := by
  apply splitAt (p:=123) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s11 123 0 ≠ true)=true)) h)
  · exact fun _ => h12
  · exact fun _ => h13
private def s14 : St := child s10 81 2
private def s15 : St := child s14 41 0
private theorem h15 : Dead s15 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s16 : St := child s14 41 1
private theorem h16 : Dead s16 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s14 41 2
private def s18 : St := child s17 96 0
private theorem h18 : Dead s18 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s19 : St := child s17 96 1
private theorem h19 : Dead s19 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s20 : St := child s17 96 2
private theorem h20 : Dead s20 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private theorem h14 : Dead s14 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h15
  · exact fun _ => h16
  · exact fun _ => h17
private theorem h10 : Dead s10 := by
  apply splitAt (p:=81) (by decide +kernel)
  · exact fun _ => h11
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s10 81 1 ≠ true)=true)) h)
  · exact fun _ => h14
private def s21 : St := child s4 104 2
private def s22 : St := child s21 41 0
private def s23 : St := child s22 134 1
private theorem h23 : Dead s23 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s22 134 2
private theorem h24 : Dead s24 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=134) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s22 134 0 ≠ true)=true)) h)
  · exact fun _ => h23
  · exact fun _ => h24
private def s25 : St := child s21 41 1
private def s26 : St := child s25 96 0
private theorem h26 : Dead s26 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s27 : St := child s25 96 1
private theorem h27 : Dead s27 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s28 : St := child s25 96 2
private theorem h28 : Dead s28 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h25 : Dead s25 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h26
  · exact fun _ => h27
  · exact fun _ => h28
private def s29 : St := child s21 41 2
private def s30 : St := child s29 96 0
private theorem h30 : Dead s30 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s31 : St := child s29 96 1
private theorem h31 : Dead s31 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s32 : St := child s29 96 2
private theorem h32 : Dead s32 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h29 : Dead s29 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h30
  · exact fun _ => h31
  · exact fun _ => h32
private theorem h21 : Dead s21 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h25
  · exact fun _ => h29
private theorem h4 : Dead s4 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h10
  · exact fun _ => h21
private theorem h3 : Dead s3 := by
  apply splitAt (p:=132) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 132 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 132 2 ≠ true)=true)) h)
private def s33 : St := child s2 113 1
private def s34 : St := child s33 104 0
private def s35 : St := child s34 41 0
private def s36 : St := child s35 204 2
private def s37 : St := child s36 129 1
private theorem h37 : Dead s37 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s36 129 2
private def s39 : St := child s38 100 1
private theorem h39 : Dead s39 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s40 : St := child s38 100 2
private theorem h40 : Dead s40 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h38 : Dead s38 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s38 100 0 ≠ true)=true)) h)
  · exact fun _ => h39
  · exact fun _ => h40
private theorem h36 : Dead s36 := by
  apply splitAt (p:=129) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s36 129 0 ≠ true)=true)) h)
  · exact fun _ => h37
  · exact fun _ => h38
private theorem h35 : Dead s35 := by
  apply splitAt (p:=204) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s35 204 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s35 204 1 ≠ true)=true)) h)
  · exact fun _ => h36
private def s41 : St := child s34 41 1
private def s42 : St := child s41 96 0
private def s43 : St := child s42 117 1
private theorem h43 : Dead s43 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s44 : St := child s42 117 2
private theorem h44 : Dead s44 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h42 : Dead s42 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s42 117 0 ≠ true)=true)) h)
  · exact fun _ => h43
  · exact fun _ => h44
private def s45 : St := child s41 96 1
private theorem h45 : Dead s45 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s46 : St := child s41 96 2
private def s47 : St := child s46 85 0
private theorem h47 : Dead s47 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s46 85 1
private theorem h48 : Dead s48 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s49 : St := child s46 85 2
private theorem h49 : Dead s49 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h46 : Dead s46 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h48
  · exact fun _ => h49
private theorem h41 : Dead s41 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h45
  · exact fun _ => h46
private def s50 : St := child s34 41 2
private def s51 : St := child s50 96 0
private theorem h51 : Dead s51 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s52 : St := child s50 96 1
private def s53 : St := child s52 108 0
private theorem h53 : Dead s53 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s54 : St := child s52 108 2
private theorem h54 : Dead s54 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h52 : Dead s52 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h53
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s52 108 1 ≠ true)=true)) h)
  · exact fun _ => h54
private def s55 : St := child s50 96 2
private def s56 : St := child s55 85 0
private theorem h56 : Dead s56 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s57 : St := child s55 85 1
private theorem h57 : Dead s57 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s58 : St := child s55 85 2
private theorem h58 : Dead s58 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h55 : Dead s55 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h56
  · exact fun _ => h57
  · exact fun _ => h58
private theorem h50 : Dead s50 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h55
private theorem h34 : Dead s34 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h41
  · exact fun _ => h50
private def s59 : St := child s33 104 1
private def s60 : St := child s59 100 0
private def s61 : St := child s60 41 0
private def s62 : St := child s61 204 2
private def s63 : St := child s62 133 1
private theorem h63 : Dead s63 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s62 133 2
private theorem h64 : Dead s64 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h62 : Dead s62 := by
  apply splitAt (p:=133) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s62 133 0 ≠ true)=true)) h)
  · exact fun _ => h63
  · exact fun _ => h64
private theorem h61 : Dead s61 := by
  apply splitAt (p:=204) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s61 204 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s61 204 1 ≠ true)=true)) h)
  · exact fun _ => h62
private def s65 : St := child s60 41 1
private def s66 : St := child s65 59 0
private theorem h66 : Dead s66 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s67 : St := child s65 59 2
private theorem h67 : Dead s67 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h65 : Dead s65 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun _ => h66
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s65 59 1 ≠ true)=true)) h)
  · exact fun _ => h67
private def s68 : St := child s60 41 2
private def s69 : St := child s68 96 0
private theorem h69 : Dead s69 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s70 : St := child s68 96 1
private theorem h70 : Dead s70 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s71 : St := child s68 96 2
private theorem h71 : Dead s71 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h68 : Dead s68 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h69
  · exact fun _ => h70
  · exact fun _ => h71
private theorem h60 : Dead s60 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h61
  · exact fun _ => h65
  · exact fun _ => h68
private def s72 : St := child s59 100 2
private def s73 : St := child s72 41 0
private def s74 : St := child s73 204 2
private def s75 : St := child s74 13 0
private def s76 : St := child s75 96 0
private theorem h76 : Dead s76 := checked3 (fuel:=289) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s75 96 1
private theorem h77 : Dead s77 := checked3 (fuel:=289) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s75 96 2
private theorem h78 : Dead s78 := checked3 (fuel:=289) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h75 : Dead s75 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private def s79 : St := child s74 13 1
private theorem h79 : Dead s79 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h74 : Dead s74 := by
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h75
  · exact fun _ => h79
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s74 13 2 ≠ true)=true)) h)
private theorem h73 : Dead s73 := by
  apply splitAt (p:=204) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s73 204 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s73 204 1 ≠ true)=true)) h)
  · exact fun _ => h74
private def s80 : St := child s72 41 1
private def s81 : St := child s80 59 0
private theorem h81 : Dead s81 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s82 : St := child s80 59 2
private def s83 : St := child s82 96 0
private theorem h83 : Dead s83 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s84 : St := child s82 96 1
private theorem h84 : Dead s84 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s82 96 2
private theorem h85 : Dead s85 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h82 : Dead s82 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun _ => h85
private theorem h80 : Dead s80 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun _ => h81
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s80 59 1 ≠ true)=true)) h)
  · exact fun _ => h82
private def s86 : St := child s72 41 2
private def s87 : St := child s86 96 0
private theorem h87 : Dead s87 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s88 : St := child s86 96 1
private theorem h88 : Dead s88 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s89 : St := child s86 96 2
private theorem h89 : Dead s89 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h86 : Dead s86 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h87
  · exact fun _ => h88
  · exact fun _ => h89
private theorem h72 : Dead s72 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h73
  · exact fun _ => h80
  · exact fun _ => h86
private theorem h59 : Dead s59 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun _ => h60
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s59 100 1 ≠ true)=true)) h)
  · exact fun _ => h72
private def s90 : St := child s33 104 2
private def s91 : St := child s90 41 0
private def s92 : St := child s91 204 2
private def s93 : St := child s92 9 0
private def s94 : St := child s93 96 0
private theorem h94 : Dead s94 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s95 : St := child s93 96 1
private theorem h95 : Dead s95 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s96 : St := child s93 96 2
private theorem h96 : Dead s96 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h93 : Dead s93 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h94
  · exact fun _ => h95
  · exact fun _ => h96
private def s97 : St := child s92 9 1
private def s98 : St := child s97 96 0
private theorem h98 : Dead s98 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s99 : St := child s97 96 1
private theorem h99 : Dead s99 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s100 : St := child s97 96 2
private theorem h100 : Dead s100 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h97 : Dead s97 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h98
  · exact fun _ => h99
  · exact fun _ => h100
private theorem h92 : Dead s92 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h93
  · exact fun _ => h97
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s92 9 2 ≠ true)=true)) h)
private theorem h91 : Dead s91 := by
  apply splitAt (p:=204) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s91 204 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s91 204 1 ≠ true)=true)) h)
  · exact fun _ => h92
private def s101 : St := child s90 41 1
private def s102 : St := child s101 96 0
private def s103 : St := child s102 85 0
private theorem h103 : Dead s103 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s104 : St := child s102 85 1
private theorem h104 : Dead s104 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s105 : St := child s102 85 2
private theorem h105 : Dead s105 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h102 : Dead s102 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h103
  · exact fun _ => h104
  · exact fun _ => h105
private def s106 : St := child s101 96 1
private theorem h106 : Dead s106 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s107 : St := child s101 96 2
private def s108 : St := child s107 117 0
private theorem h108 : Dead s108 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s109 : St := child s107 117 1
private theorem h109 : Dead s109 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h107 : Dead s107 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun _ => h108
  · exact fun _ => h109
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s107 117 2 ≠ true)=true)) h)
private theorem h101 : Dead s101 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h102
  · exact fun _ => h106
  · exact fun _ => h107
private def s110 : St := child s90 41 2
private def s111 : St := child s110 96 0
private def s112 : St := child s111 85 0
private theorem h112 : Dead s112 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s113 : St := child s111 85 1
private theorem h113 : Dead s113 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s114 : St := child s111 85 2
private theorem h114 : Dead s114 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h111 : Dead s111 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h112
  · exact fun _ => h113
  · exact fun _ => h114
private def s115 : St := child s110 96 1
private theorem h115 : Dead s115 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s116 : St := child s110 96 2
private def s117 : St := child s116 117 0
private theorem h117 : Dead s117 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s118 : St := child s116 117 1
private theorem h118 : Dead s118 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h116 : Dead s116 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun _ => h117
  · exact fun _ => h118
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s116 117 2 ≠ true)=true)) h)
private theorem h110 : Dead s110 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h111
  · exact fun _ => h115
  · exact fun _ => h116
private theorem h90 : Dead s90 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h91
  · exact fun _ => h101
  · exact fun _ => h110
private theorem h33 : Dead s33 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h34
  · exact fun _ => h59
  · exact fun _ => h90
private theorem h2 : Dead s2 := by
  apply splitAt (p:=113) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h33
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 113 2 ≠ true)=true)) h)
private def s119 : St := child s1 43 1
private def s120 : St := child s119 113 0
private def s121 : St := child s120 104 0
private def s122 : St := child s121 100 1
private def s123 : St := child s122 71 1
private def s124 : St := child s123 103 0
private theorem h124 : Dead s124 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s125 : St := child s123 103 2
private theorem h125 : Dead s125 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h123 : Dead s123 := by
  apply splitAt (p:=103) (by decide +kernel)
  · exact fun _ => h124
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s123 103 1 ≠ true)=true)) h)
  · exact fun _ => h125
private def s126 : St := child s122 71 2
private def s127 : St := child s126 41 0
private theorem h127 : Dead s127 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s128 : St := child s126 41 1
private theorem h128 : Dead s128 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s129 : St := child s126 41 2
private theorem h129 : Dead s129 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h126 : Dead s126 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h127
  · exact fun _ => h128
  · exact fun _ => h129
private theorem h122 : Dead s122 := by
  apply splitAt (p:=71) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s122 71 0 ≠ true)=true)) h)
  · exact fun _ => h123
  · exact fun _ => h126
private def s130 : St := child s121 100 2
private def s131 : St := child s130 71 1
private def s132 : St := child s131 41 0
private theorem h132 : Dead s132 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s133 : St := child s131 41 1
private theorem h133 : Dead s133 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s134 : St := child s131 41 2
private theorem h134 : Dead s134 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h131 : Dead s131 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h132
  · exact fun _ => h133
  · exact fun _ => h134
private def s135 : St := child s130 71 2
private def s136 : St := child s135 41 0
private theorem h136 : Dead s136 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s137 : St := child s135 41 1
private def s138 : St := child s137 96 0
private theorem h138 : Dead s138 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s139 : St := child s137 96 1
private theorem h139 : Dead s139 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s140 : St := child s137 96 2
private theorem h140 : Dead s140 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h137 : Dead s137 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h138
  · exact fun _ => h139
  · exact fun _ => h140
private def s141 : St := child s135 41 2
private theorem h141 : Dead s141 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h135 : Dead s135 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h136
  · exact fun _ => h137
  · exact fun _ => h141
private theorem h130 : Dead s130 := by
  apply splitAt (p:=71) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s130 71 0 ≠ true)=true)) h)
  · exact fun _ => h131
  · exact fun _ => h135
private theorem h121 : Dead s121 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s121 100 0 ≠ true)=true)) h)
  · exact fun _ => h122
  · exact fun _ => h130
private def s142 : St := child s120 104 1
private def s143 : St := child s142 41 0
private def s144 : St := child s143 134 1
private def s145 : St := child s144 79 0
private theorem h145 : Dead s145 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s146 : St := child s144 79 2
private theorem h146 : Dead s146 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h144 : Dead s144 := by
  apply splitAt (p:=79) (by decide +kernel)
  · exact fun _ => h145
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s144 79 1 ≠ true)=true)) h)
  · exact fun _ => h146
private def s147 : St := child s143 134 2
private def s148 : St := child s147 96 0
private theorem h148 : Dead s148 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s149 : St := child s147 96 1
private theorem h149 : Dead s149 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s150 : St := child s147 96 2
private theorem h150 : Dead s150 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h147 : Dead s147 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h148
  · exact fun _ => h149
  · exact fun _ => h150
private theorem h143 : Dead s143 := by
  apply splitAt (p:=134) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s143 134 0 ≠ true)=true)) h)
  · exact fun _ => h144
  · exact fun _ => h147
private def s151 : St := child s142 41 1
private def s152 : St := child s151 129 0
private def s153 : St := child s152 75 1
private theorem h153 : Dead s153 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s154 : St := child s152 75 2
private theorem h154 : Dead s154 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h152 : Dead s152 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s152 75 0 ≠ true)=true)) h)
  · exact fun _ => h153
  · exact fun _ => h154
private def s155 : St := child s151 129 2
private def s156 : St := child s155 96 0
private theorem h156 : Dead s156 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s157 : St := child s155 96 1
private theorem h157 : Dead s157 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s158 : St := child s155 96 2
private theorem h158 : Dead s158 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h155 : Dead s155 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h156
  · exact fun _ => h157
  · exact fun _ => h158
private theorem h151 : Dead s151 := by
  apply splitAt (p:=129) (by decide +kernel)
  · exact fun _ => h152
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s151 129 1 ≠ true)=true)) h)
  · exact fun _ => h155
private def s159 : St := child s142 41 2
private def s160 : St := child s159 96 0
private def s161 : St := child s160 108 1
private theorem h161 : Dead s161 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s162 : St := child s160 108 2
private theorem h162 : Dead s162 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h160 : Dead s160 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s160 108 0 ≠ true)=true)) h)
  · exact fun _ => h161
  · exact fun _ => h162
private def s163 : St := child s159 96 1
private theorem h163 : Dead s163 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s164 : St := child s159 96 2
private def s165 : St := child s164 85 0
private theorem h165 : Dead s165 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s166 : St := child s164 85 1
private theorem h166 : Dead s166 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s167 : St := child s164 85 2
private theorem h167 : Dead s167 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h164 : Dead s164 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h165
  · exact fun _ => h166
  · exact fun _ => h167
private theorem h159 : Dead s159 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h160
  · exact fun _ => h163
  · exact fun _ => h164
private theorem h142 : Dead s142 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h143
  · exact fun _ => h151
  · exact fun _ => h159
private def s168 : St := child s120 104 2
private def s169 : St := child s168 41 0
private def s170 : St := child s169 134 1
private def s171 : St := child s170 96 0
private theorem h171 : Dead s171 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s172 : St := child s170 96 1
private theorem h172 : Dead s172 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s173 : St := child s170 96 2
private theorem h173 : Dead s173 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h170 : Dead s170 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h171
  · exact fun _ => h172
  · exact fun _ => h173
private def s174 : St := child s169 134 2
private def s175 : St := child s174 79 0
private theorem h175 : Dead s175 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s176 : St := child s174 79 1
private theorem h176 : Dead s176 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h174 : Dead s174 := by
  apply splitAt (p:=79) (by decide +kernel)
  · exact fun _ => h175
  · exact fun _ => h176
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s174 79 2 ≠ true)=true)) h)
private theorem h169 : Dead s169 := by
  apply splitAt (p:=134) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s169 134 0 ≠ true)=true)) h)
  · exact fun _ => h170
  · exact fun _ => h174
private def s177 : St := child s168 41 1
private def s178 : St := child s177 96 0
private def s179 : St := child s178 108 1
private def s180 : St := child s179 125 0
private theorem h180 : Dead s180 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private def s181 : St := child s179 125 2
private theorem h181 : Dead s181 := checked3 (fuel:=290) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h179 : Dead s179 := by
  apply splitAt (p:=125) (by decide +kernel)
  · exact fun _ => h180
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s179 125 1 ≠ true)=true)) h)
  · exact fun _ => h181
private def s182 : St := child s178 108 2
private theorem h182 : Dead s182 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h178 : Dead s178 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s178 108 0 ≠ true)=true)) h)
  · exact fun _ => h179
  · exact fun _ => h182
private def s183 : St := child s177 96 1
private theorem h183 : Dead s183 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s184 : St := child s177 96 2
private def s185 : St := child s184 117 0
private theorem h185 : Dead s185 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s186 : St := child s184 117 1
private theorem h186 : Dead s186 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h184 : Dead s184 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun _ => h185
  · exact fun _ => h186
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s184 117 2 ≠ true)=true)) h)
private theorem h177 : Dead s177 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h178
  · exact fun _ => h183
  · exact fun _ => h184
private def s187 : St := child s168 41 2
private def s188 : St := child s187 96 0
private theorem h188 : Dead s188 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s189 : St := child s187 96 1
private def s190 : St := child s189 85 0
private theorem h190 : Dead s190 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s191 : St := child s189 85 1
private theorem h191 : Dead s191 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s192 : St := child s189 85 2
private theorem h192 : Dead s192 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h189 : Dead s189 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h190
  · exact fun _ => h191
  · exact fun _ => h192
private def s193 : St := child s187 96 2
private theorem h193 : Dead s193 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h187 : Dead s187 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h188
  · exact fun _ => h189
  · exact fun _ => h193
private theorem h168 : Dead s168 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h169
  · exact fun _ => h177
  · exact fun _ => h187
private theorem h120 : Dead s120 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h121
  · exact fun _ => h142
  · exact fun _ => h168
private def s194 : St := child s119 113 1
private def s195 : St := child s194 104 0
private def s196 : St := child s195 41 0
private def s197 : St := child s196 96 0
private def s198 : St := child s197 117 1
private theorem h198 : Dead s198 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s199 : St := child s197 117 2
private theorem h199 : Dead s199 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h197 : Dead s197 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s197 117 0 ≠ true)=true)) h)
  · exact fun _ => h198
  · exact fun _ => h199
private def s200 : St := child s196 96 1
private theorem h200 : Dead s200 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s201 : St := child s196 96 2
private def s202 : St := child s201 85 0
private theorem h202 : Dead s202 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s203 : St := child s201 85 1
private theorem h203 : Dead s203 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s204 : St := child s201 85 2
private theorem h204 : Dead s204 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h201 : Dead s201 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h202
  · exact fun _ => h203
  · exact fun _ => h204
private theorem h196 : Dead s196 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h197
  · exact fun _ => h200
  · exact fun _ => h201
private def s205 : St := child s195 41 1
private def s206 : St := child s205 120 0
private def s207 : St := child s206 93 1
private theorem h207 : Dead s207 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s208 : St := child s206 93 2
private theorem h208 : Dead s208 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h206 : Dead s206 := by
  apply splitAt (p:=93) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s206 93 0 ≠ true)=true)) h)
  · exact fun _ => h207
  · exact fun _ => h208
private def s209 : St := child s205 120 2
private def s210 : St := child s209 96 0
private theorem h210 : Dead s210 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s211 : St := child s209 96 1
private theorem h211 : Dead s211 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s212 : St := child s209 96 2
private theorem h212 : Dead s212 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h209 : Dead s209 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h210
  · exact fun _ => h211
  · exact fun _ => h212
private theorem h205 : Dead s205 := by
  apply splitAt (p:=120) (by decide +kernel)
  · exact fun _ => h206
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s205 120 1 ≠ true)=true)) h)
  · exact fun _ => h209
private def s213 : St := child s195 41 2
private def s214 : St := child s213 96 0
private theorem h214 : Dead s214 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s215 : St := child s213 96 1
private def s216 : St := child s215 108 0
private theorem h216 : Dead s216 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s217 : St := child s215 108 2
private theorem h217 : Dead s217 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h215 : Dead s215 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h216
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s215 108 1 ≠ true)=true)) h)
  · exact fun _ => h217
private def s218 : St := child s213 96 2
private def s219 : St := child s218 85 0
private theorem h219 : Dead s219 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s220 : St := child s218 85 1
private theorem h220 : Dead s220 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s221 : St := child s218 85 2
private theorem h221 : Dead s221 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h218 : Dead s218 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h219
  · exact fun _ => h220
  · exact fun _ => h221
private theorem h213 : Dead s213 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h214
  · exact fun _ => h215
  · exact fun _ => h218
private theorem h195 : Dead s195 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h196
  · exact fun _ => h205
  · exact fun _ => h213
private def s222 : St := child s194 104 1
private def s223 : St := child s222 100 0
private def s224 : St := child s223 57 0
private def s225 : St := child s224 131 1
private theorem h225 : Dead s225 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s226 : St := child s224 131 2
private theorem h226 : Dead s226 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h224 : Dead s224 := by
  apply splitAt (p:=131) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s224 131 0 ≠ true)=true)) h)
  · exact fun _ => h225
  · exact fun _ => h226
private def s227 : St := child s223 57 2
private def s228 : St := child s227 41 0
private theorem h228 : Dead s228 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s229 : St := child s227 41 1
private theorem h229 : Dead s229 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s230 : St := child s227 41 2
private theorem h230 : Dead s230 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h227 : Dead s227 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h228
  · exact fun _ => h229
  · exact fun _ => h230
private theorem h223 : Dead s223 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h224
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s223 57 1 ≠ true)=true)) h)
  · exact fun _ => h227
private def s231 : St := child s222 100 2
private def s232 : St := child s231 57 0
private def s233 : St := child s232 41 0
private theorem h233 : Dead s233 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s234 : St := child s232 41 1
private theorem h234 : Dead s234 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s235 : St := child s232 41 2
private theorem h235 : Dead s235 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h232 : Dead s232 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h233
  · exact fun _ => h234
  · exact fun _ => h235
private def s236 : St := child s231 57 2
private def s237 : St := child s236 41 0
private theorem h237 : Dead s237 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s238 : St := child s236 41 1
private theorem h238 : Dead s238 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s239 : St := child s236 41 2
private theorem h239 : Dead s239 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h236 : Dead s236 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h237
  · exact fun _ => h238
  · exact fun _ => h239
private theorem h231 : Dead s231 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h232
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s231 57 1 ≠ true)=true)) h)
  · exact fun _ => h236
private theorem h222 : Dead s222 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun _ => h223
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s222 100 1 ≠ true)=true)) h)
  · exact fun _ => h231
private def s240 : St := child s194 104 2
private def s241 : St := child s240 41 0
private def s242 : St := child s241 96 0
private def s243 : St := child s242 85 0
private theorem h243 : Dead s243 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s244 : St := child s242 85 1
private theorem h244 : Dead s244 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s245 : St := child s242 85 2
private theorem h245 : Dead s245 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h242 : Dead s242 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h243
  · exact fun _ => h244
  · exact fun _ => h245
private def s246 : St := child s241 96 1
private def s247 : St := child s246 108 0
private theorem h247 : Dead s247 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s248 : St := child s246 108 2
private theorem h248 : Dead s248 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h246 : Dead s246 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h247
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s246 108 1 ≠ true)=true)) h)
  · exact fun _ => h248
private def s249 : St := child s241 96 2
private def s250 : St := child s249 117 0
private theorem h250 : Dead s250 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s251 : St := child s249 117 1
private theorem h251 : Dead s251 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h249 : Dead s249 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun _ => h250
  · exact fun _ => h251
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s249 117 2 ≠ true)=true)) h)
private theorem h241 : Dead s241 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h242
  · exact fun _ => h246
  · exact fun _ => h249
private def s252 : St := child s240 41 1
private def s253 : St := child s252 120 0
private def s254 : St := child s253 96 0
private theorem h254 : Dead s254 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s255 : St := child s253 96 1
private theorem h255 : Dead s255 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s256 : St := child s253 96 2
private theorem h256 : Dead s256 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h253 : Dead s253 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h254
  · exact fun _ => h255
  · exact fun _ => h256
private def s257 : St := child s252 120 2
private def s258 : St := child s257 93 0
private theorem h258 : Dead s258 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s259 : St := child s257 93 1
private theorem h259 : Dead s259 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h257 : Dead s257 := by
  apply splitAt (p:=93) (by decide +kernel)
  · exact fun _ => h258
  · exact fun _ => h259
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s257 93 2 ≠ true)=true)) h)
private theorem h252 : Dead s252 := by
  apply splitAt (p:=120) (by decide +kernel)
  · exact fun _ => h253
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s252 120 1 ≠ true)=true)) h)
  · exact fun _ => h257
private def s260 : St := child s240 41 2
private def s261 : St := child s260 96 0
private def s262 : St := child s261 85 0
private theorem h262 : Dead s262 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s263 : St := child s261 85 1
private theorem h263 : Dead s263 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s264 : St := child s261 85 2
private theorem h264 : Dead s264 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h261 : Dead s261 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h262
  · exact fun _ => h263
  · exact fun _ => h264
private def s265 : St := child s260 96 1
private theorem h265 : Dead s265 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s266 : St := child s260 96 2
private theorem h266 : Dead s266 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h260 : Dead s260 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h261
  · exact fun _ => h265
  · exact fun _ => h266
private theorem h240 : Dead s240 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h241
  · exact fun _ => h252
  · exact fun _ => h260
private theorem h194 : Dead s194 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h195
  · exact fun _ => h222
  · exact fun _ => h240
private def s267 : St := child s119 113 2
private def s268 : St := child s267 104 0
private def s269 : St := child s268 41 0
private def s270 : St := child s269 96 0
private def s271 : St := child s270 117 1
private theorem h271 : Dead s271 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s272 : St := child s270 117 2
private theorem h272 : Dead s272 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h270 : Dead s270 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s270 117 0 ≠ true)=true)) h)
  · exact fun _ => h271
  · exact fun _ => h272
private def s273 : St := child s269 96 1
private def s274 : St := child s273 85 0
private theorem h274 : Dead s274 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s275 : St := child s273 85 1
private theorem h275 : Dead s275 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s276 : St := child s273 85 2
private theorem h276 : Dead s276 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h273 : Dead s273 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h274
  · exact fun _ => h275
  · exact fun _ => h276
private def s277 : St := child s269 96 2
private def s278 : St := child s277 108 0
private theorem h278 : Dead s278 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s279 : St := child s277 108 1
private theorem h279 : Dead s279 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h277 : Dead s277 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h278
  · exact fun _ => h279
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s277 108 2 ≠ true)=true)) h)
private theorem h269 : Dead s269 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h270
  · exact fun _ => h273
  · exact fun _ => h277
private def s280 : St := child s268 41 1
private def s281 : St := child s280 96 0
private def s282 : St := child s281 117 1
private theorem h282 : Dead s282 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s283 : St := child s281 117 2
private theorem h283 : Dead s283 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h281 : Dead s281 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s281 117 0 ≠ true)=true)) h)
  · exact fun _ => h282
  · exact fun _ => h283
private def s284 : St := child s280 96 1
private theorem h284 : Dead s284 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s285 : St := child s280 96 2
private def s286 : St := child s285 108 0
private theorem h286 : Dead s286 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s287 : St := child s285 108 1
private theorem h287 : Dead s287 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h285 : Dead s285 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h286
  · exact fun _ => h287
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s285 108 2 ≠ true)=true)) h)
private theorem h280 : Dead s280 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h281
  · exact fun _ => h284
  · exact fun _ => h285
private def s288 : St := child s268 41 2
private def s289 : St := child s288 96 0
private def s290 : St := child s289 117 1
private theorem h290 : Dead s290 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s291 : St := child s289 117 2
private theorem h291 : Dead s291 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h289 : Dead s289 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s289 117 0 ≠ true)=true)) h)
  · exact fun _ => h290
  · exact fun _ => h291
private def s292 : St := child s288 96 1
private def s293 : St := child s292 85 0
private theorem h293 : Dead s293 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s294 : St := child s292 85 1
private theorem h294 : Dead s294 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s295 : St := child s292 85 2
private theorem h295 : Dead s295 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h292 : Dead s292 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h293
  · exact fun _ => h294
  · exact fun _ => h295
private def s296 : St := child s288 96 2
private def s297 : St := child s296 108 0
private theorem h297 : Dead s297 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s298 : St := child s296 108 1
private theorem h298 : Dead s298 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h296 : Dead s296 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h297
  · exact fun _ => h298
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s296 108 2 ≠ true)=true)) h)
private theorem h288 : Dead s288 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h289
  · exact fun _ => h292
  · exact fun _ => h296
private theorem h268 : Dead s268 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h269
  · exact fun _ => h280
  · exact fun _ => h288
private def s299 : St := child s267 104 1
private def s300 : St := child s299 41 0
private def s301 : St := child s300 96 0
private def s302 : St := child s301 85 0
private theorem h302 : Dead s302 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s303 : St := child s301 85 1
private theorem h303 : Dead s303 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s304 : St := child s301 85 2
private theorem h304 : Dead s304 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h301 : Dead s301 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h302
  · exact fun _ => h303
  · exact fun _ => h304
private def s305 : St := child s300 96 1
private theorem h305 : Dead s305 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s306 : St := child s300 96 2
private def s307 : St := child s306 108 0
private theorem h307 : Dead s307 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s308 : St := child s306 108 1
private theorem h308 : Dead s308 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h306 : Dead s306 := by
  apply splitAt (p:=108) (by decide +kernel)
  · exact fun _ => h307
  · exact fun _ => h308
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s306 108 2 ≠ true)=true)) h)
private theorem h300 : Dead s300 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h301
  · exact fun _ => h305
  · exact fun _ => h306
private def s309 : St := child s299 41 1
private def s310 : St := child s309 129 0
private def s311 : St := child s310 96 0
private theorem h311 : Dead s311 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s312 : St := child s310 96 1
private theorem h312 : Dead s312 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s313 : St := child s310 96 2
private theorem h313 : Dead s313 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h310 : Dead s310 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h311
  · exact fun _ => h312
  · exact fun _ => h313
private def s314 : St := child s309 129 2
private def s315 : St := child s314 75 0
private theorem h315 : Dead s315 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s316 : St := child s314 75 1
private theorem h316 : Dead s316 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h314 : Dead s314 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun _ => h315
  · exact fun _ => h316
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s314 75 2 ≠ true)=true)) h)
private theorem h309 : Dead s309 := by
  apply splitAt (p:=129) (by decide +kernel)
  · exact fun _ => h310
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s309 129 1 ≠ true)=true)) h)
  · exact fun _ => h314
private def s317 : St := child s299 41 2
private def s318 : St := child s317 96 0
private def s319 : St := child s318 85 0
private theorem h319 : Dead s319 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s320 : St := child s318 85 1
private theorem h320 : Dead s320 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s321 : St := child s318 85 2
private theorem h321 : Dead s321 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h318 : Dead s318 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h319
  · exact fun _ => h320
  · exact fun _ => h321
private def s322 : St := child s317 96 1
private theorem h322 : Dead s322 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private def s323 : St := child s317 96 2
private theorem h323 : Dead s323 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h317 : Dead s317 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h318
  · exact fun _ => h322
  · exact fun _ => h323
private theorem h299 : Dead s299 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h300
  · exact fun _ => h309
  · exact fun _ => h317
private def s324 : St := child s267 104 2
private def s325 : St := child s324 100 0
private def s326 : St := child s325 41 0
private def s327 : St := child s326 96 0
private theorem h327 : Dead s327 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s328 : St := child s326 96 1
private theorem h328 : Dead s328 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s329 : St := child s326 96 2
private theorem h329 : Dead s329 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h326 : Dead s326 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h327
  · exact fun _ => h328
  · exact fun _ => h329
private def s330 : St := child s325 41 1
private def s331 : St := child s330 96 0
private theorem h331 : Dead s331 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s332 : St := child s330 96 1
private theorem h332 : Dead s332 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s333 : St := child s330 96 2
private theorem h333 : Dead s333 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h330 : Dead s330 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h331
  · exact fun _ => h332
  · exact fun _ => h333
private def s334 : St := child s325 41 2
private theorem h334 : Dead s334 := checked3 (fuel:=292) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h325 : Dead s325 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h326
  · exact fun _ => h330
  · exact fun _ => h334
private def s335 : St := child s324 100 1
private def s336 : St := child s335 41 0
private def s337 : St := child s336 96 0
private theorem h337 : Dead s337 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s338 : St := child s336 96 1
private theorem h338 : Dead s338 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s339 : St := child s336 96 2
private theorem h339 : Dead s339 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h336 : Dead s336 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h337
  · exact fun _ => h338
  · exact fun _ => h339
private def s340 : St := child s335 41 1
private def s341 : St := child s340 133 0
private theorem h341 : Dead s341 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s342 : St := child s340 133 2
private theorem h342 : Dead s342 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h340 : Dead s340 := by
  apply splitAt (p:=133) (by decide +kernel)
  · exact fun _ => h341
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s340 133 1 ≠ true)=true)) h)
  · exact fun _ => h342
private def s343 : St := child s335 41 2
private def s344 : St := child s343 59 0
private theorem h344 : Dead s344 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private def s345 : St := child s343 59 1
private theorem h345 : Dead s345 := checked3 (fuel:=291) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h343 : Dead s343 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun _ => h344
  · exact fun _ => h345
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s343 59 2 ≠ true)=true)) h)
private theorem h335 : Dead s335 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h336
  · exact fun _ => h340
  · exact fun _ => h343
private theorem h324 : Dead s324 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun _ => h325
  · exact fun _ => h335
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s324 100 2 ≠ true)=true)) h)
private theorem h267 : Dead s267 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h268
  · exact fun _ => h299
  · exact fun _ => h324
private theorem h119 : Dead s119 := by
  apply splitAt (p:=113) (by decide +kernel)
  · exact fun _ => h120
  · exact fun _ => h194
  · exact fun _ => h267
private theorem h1 : Dead s1 := by
  apply splitAt (p:=43) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h119
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 43 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=29) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 29 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 29 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 317 3 := KBand313Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand313Leaf317
theorem TargetSums.prime_cases_313_317 : TargetSums.prime_cases_313_317.Statement := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact KBand313Leaf313.result
  · exact KBand313Leaf317.result
