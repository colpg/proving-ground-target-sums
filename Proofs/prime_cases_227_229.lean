import TargetSums.Statements
/- The subset-sum library is kardashev’s. The branch rule and fast highest-bit function are from colonist-one’s accepted 361 answer, using reticuli’s half-domain observation. Kardashev generated the orders and proofs for these primes. Apache-2.0. -/
namespace KBand227Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end KBand227Sum
namespace KBand227Axis
open KBand227Sum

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

end KBand227Axis

namespace KBand227Aux
open KBand227Sum KBand227Axis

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

end KBand227Aux
namespace KBand227Aux
open KBand227Sum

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
end KBand227Aux
namespace KBand227AuxP
open KBand227Sum KBand227Axis KBand227Aux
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
  apply KBand227Aux.splitSafe mem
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
  KBand227Aux.sound _ _ _ _ _ ps ok
end KBand227AuxP
namespace KBand227Aux
open KBand227Sum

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

end KBand227Aux

namespace KBand227Axis3
open KBand227Sum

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
end KBand227Axis3

namespace KBand227Aux
open KBand227Sum

/-- (ColonistOne) kardashev's `sound`, for `closes3`: the proof never looks at how the number is chosen. -/
theorem sound3 (fuel l a b c M : Nat) (ps : List Nat)
    (ok : KBand227Axis3.closes3 fuel l a b c M ps=true) : ¬ Possible l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [KBand227Axis3.closes3] at ok
    split at ok
    · apply conflictSafe; intro e; simp [e] at *
    · cases slot : KBand227Axis3.nextSlot3 l a b c M ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply splitSafe hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc
end KBand227Aux

namespace KBand227AuxP
open KBand227Sum KBand227Aux
theorem checked3 {fuel : Nat} {s : St} {M : Nat} {ps : List Nat}
    (ok : KBand227Axis3.closes3 fuel s.left s.a s.b s.c M ps = true) : Dead s :=
  KBand227Aux.sound3 _ _ _ _ _ _ ps ok
end KBand227AuxP

namespace KBand227Aux
open KBand227Sum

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
end KBand227Aux
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace KBand227Leaf227
open KBand227Aux KBand227AuxP
private def priority : List Nat := [21,31,81,74,30,69,61,94,46,79,83,10,14,73]
private def small : Nat := 0xffffffffffffffffffffffffe
private def pool : Nat := 0x7fffffffffffffffffffffffffffc000ffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^227,2^227,2^227⟩
private def s1 : St := child s0 21 0
private def s2 : St := child s1 31 0
private def s3 : St := child s2 81 0
private def s4 : St := child s3 94 1
private def s5 : St := child s4 74 0
private theorem h5 : Dead s5 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s6 : St := child s4 74 1
private def s7 : St := child s6 59 0
private theorem h7 : Dead s7 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s8 : St := child s6 59 2
private def s9 : St := child s8 30 0
private theorem h9 : Dead s9 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 30 1
private theorem h10 : Dead s10 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s11 : St := child s8 30 2
private theorem h11 : Dead s11 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h8 : Dead s8 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h10
  · exact fun _ => h11
private theorem h6 : Dead s6 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun _ => h7
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 59 1 ≠ true)=true)) h)
  · exact fun _ => h8
private def s12 : St := child s4 74 2
private def s13 : St := child s12 30 0
private theorem h13 : Dead s13 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s12 30 1
private theorem h14 : Dead s14 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s15 : St := child s12 30 2
private theorem h15 : Dead s15 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h12 : Dead s12 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
private theorem h4 : Dead s4 := by
  apply splitAt (p:=74) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h12
private theorem h3 : Dead s3 := by
  apply splitAt (p:=94) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 94 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 94 2 ≠ true)=true)) h)
private def s16 : St := child s2 81 1
private def s17 : St := child s16 74 0
private def s18 : St := child s17 30 0
private def s19 : St := child s18 92 1
private theorem h19 : Dead s19 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s20 : St := child s18 92 2
private theorem h20 : Dead s20 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h18 : Dead s18 := by
  apply splitAt (p:=92) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s18 92 0 ≠ true)=true)) h)
  · exact fun _ => h19
  · exact fun _ => h20
private def s21 : St := child s17 30 1
private def s22 : St := child s21 69 0
private theorem h22 : Dead s22 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s23 : St := child s21 69 1
private theorem h23 : Dead s23 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s21 69 2
private theorem h24 : Dead s24 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h21 : Dead s21 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h23
  · exact fun _ => h24
private def s25 : St := child s17 30 2
private def s26 : St := child s25 69 0
private theorem h26 : Dead s26 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s27 : St := child s25 69 1
private theorem h27 : Dead s27 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s28 : St := child s25 69 2
private theorem h28 : Dead s28 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h25 : Dead s25 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h26
  · exact fun _ => h27
  · exact fun _ => h28
private theorem h17 : Dead s17 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h21
  · exact fun _ => h25
private def s29 : St := child s16 74 1
private def s30 : St := child s29 72 0
private def s31 : St := child s30 30 0
private theorem h31 : Dead s31 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s32 : St := child s30 30 1
private theorem h32 : Dead s32 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s33 : St := child s30 30 2
private theorem h33 : Dead s33 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h30 : Dead s30 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h31
  · exact fun _ => h32
  · exact fun _ => h33
private def s34 : St := child s29 72 2
private def s35 : St := child s34 30 0
private def s36 : St := child s35 69 0
private theorem h36 : Dead s36 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s37 : St := child s35 69 1
private theorem h37 : Dead s37 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s35 69 2
private theorem h38 : Dead s38 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h35 : Dead s35 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h36
  · exact fun _ => h37
  · exact fun _ => h38
private def s39 : St := child s34 30 1
private theorem h39 : Dead s39 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s40 : St := child s34 30 2
private def s41 : St := child s40 69 0
private theorem h41 : Dead s41 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s40 69 1
private theorem h42 : Dead s42 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s40 69 2
private theorem h43 : Dead s43 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h40 : Dead s40 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h42
  · exact fun _ => h43
private theorem h34 : Dead s34 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h39
  · exact fun _ => h40
private theorem h29 : Dead s29 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun _ => h30
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s29 72 1 ≠ true)=true)) h)
  · exact fun _ => h34
private def s44 : St := child s16 74 2
private def s45 : St := child s44 30 0
private def s46 : St := child s45 69 0
private theorem h46 : Dead s46 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s47 : St := child s45 69 1
private theorem h47 : Dead s47 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s45 69 2
private theorem h48 : Dead s48 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h45 : Dead s45 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h46
  · exact fun _ => h47
  · exact fun _ => h48
private def s49 : St := child s44 30 1
private def s50 : St := child s49 69 0
private theorem h50 : Dead s50 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s51 : St := child s49 69 1
private theorem h51 : Dead s51 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s52 : St := child s49 69 2
private theorem h52 : Dead s52 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h49 : Dead s49 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h50
  · exact fun _ => h51
  · exact fun _ => h52
private def s53 : St := child s44 30 2
private def s54 : St := child s53 69 0
private theorem h54 : Dead s54 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s53 69 1
private theorem h55 : Dead s55 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s56 : St := child s53 69 2
private theorem h56 : Dead s56 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h53 : Dead s53 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h54
  · exact fun _ => h55
  · exact fun _ => h56
private theorem h44 : Dead s44 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h45
  · exact fun _ => h49
  · exact fun _ => h53
private theorem h16 : Dead s16 := by
  apply splitAt (p:=74) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h29
  · exact fun _ => h44
private theorem h2 : Dead s2 := by
  apply splitAt (p:=81) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h16
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 81 2 ≠ true)=true)) h)
private def s57 : St := child s1 31 1
private def s58 : St := child s57 81 0
private def s59 : St := child s58 74 0
private def s60 : St := child s59 72 1
private def s61 : St := child s60 51 1
private theorem h61 : Dead s61 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s62 : St := child s60 51 2
private theorem h62 : Dead s62 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h60 : Dead s60 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s60 51 0 ≠ true)=true)) h)
  · exact fun _ => h61
  · exact fun _ => h62
private def s63 : St := child s59 72 2
private def s64 : St := child s63 51 1
private theorem h64 : Dead s64 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s65 : St := child s63 51 2
private def s66 : St := child s65 30 0
private theorem h66 : Dead s66 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s67 : St := child s65 30 1
private theorem h67 : Dead s67 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s68 : St := child s65 30 2
private theorem h68 : Dead s68 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h65 : Dead s65 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h66
  · exact fun _ => h67
  · exact fun _ => h68
private theorem h63 : Dead s63 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s63 51 0 ≠ true)=true)) h)
  · exact fun _ => h64
  · exact fun _ => h65
private theorem h59 : Dead s59 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s59 72 0 ≠ true)=true)) h)
  · exact fun _ => h60
  · exact fun _ => h63
private def s69 : St := child s58 74 1
private def s70 : St := child s69 30 0
private def s71 : St := child s70 95 1
private theorem h71 : Dead s71 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s72 : St := child s70 95 2
private theorem h72 : Dead s72 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h70 : Dead s70 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s70 95 0 ≠ true)=true)) h)
  · exact fun _ => h71
  · exact fun _ => h72
private def s73 : St := child s69 30 1
private def s74 : St := child s73 92 0
private theorem h74 : Dead s74 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s73 92 2
private theorem h75 : Dead s75 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h73 : Dead s73 := by
  apply splitAt (p:=92) (by decide +kernel)
  · exact fun _ => h74
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s73 92 1 ≠ true)=true)) h)
  · exact fun _ => h75
private def s76 : St := child s69 30 2
private def s77 : St := child s76 69 0
private theorem h77 : Dead s77 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s76 69 1
private theorem h78 : Dead s78 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s79 : St := child s76 69 2
private theorem h79 : Dead s79 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h76 : Dead s76 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h77
  · exact fun _ => h78
  · exact fun _ => h79
private theorem h69 : Dead s69 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h70
  · exact fun _ => h73
  · exact fun _ => h76
private def s80 : St := child s58 74 2
private def s81 : St := child s80 30 0
private def s82 : St := child s81 95 1
private theorem h82 : Dead s82 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s83 : St := child s81 95 2
private def s84 : St := child s83 58 0
private theorem h84 : Dead s84 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s83 58 1
private theorem h85 : Dead s85 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h83 : Dead s83 := by
  apply splitAt (p:=58) (by decide +kernel)
  · exact fun _ => h84
  · exact fun _ => h85
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s83 58 2 ≠ true)=true)) h)
private theorem h81 : Dead s81 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s81 95 0 ≠ true)=true)) h)
  · exact fun _ => h82
  · exact fun _ => h83
private def s86 : St := child s80 30 1
private def s87 : St := child s86 69 0
private theorem h87 : Dead s87 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s88 : St := child s86 69 1
private theorem h88 : Dead s88 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s89 : St := child s86 69 2
private theorem h89 : Dead s89 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h86 : Dead s86 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h87
  · exact fun _ => h88
  · exact fun _ => h89
private def s90 : St := child s80 30 2
private def s91 : St := child s90 69 0
private theorem h91 : Dead s91 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s92 : St := child s90 69 1
private theorem h92 : Dead s92 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s93 : St := child s90 69 2
private theorem h93 : Dead s93 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h90 : Dead s90 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h91
  · exact fun _ => h92
  · exact fun _ => h93
private theorem h80 : Dead s80 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h81
  · exact fun _ => h86
  · exact fun _ => h90
private theorem h58 : Dead s58 := by
  apply splitAt (p:=74) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h69
  · exact fun _ => h80
private def s94 : St := child s57 81 1
private def s95 : St := child s94 74 0
private def s96 : St := child s95 30 0
private def s97 : St := child s96 69 0
private theorem h97 : Dead s97 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s98 : St := child s96 69 1
private theorem h98 : Dead s98 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s99 : St := child s96 69 2
private theorem h99 : Dead s99 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h96 : Dead s96 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h97
  · exact fun _ => h98
  · exact fun _ => h99
private def s100 : St := child s95 30 1
private def s101 : St := child s100 85 0
private theorem h101 : Dead s101 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s102 : St := child s100 85 2
private theorem h102 : Dead s102 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h100 : Dead s100 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h101
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s100 85 1 ≠ true)=true)) h)
  · exact fun _ => h102
private def s103 : St := child s95 30 2
private def s104 : St := child s103 69 0
private theorem h104 : Dead s104 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s105 : St := child s103 69 1
private theorem h105 : Dead s105 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s106 : St := child s103 69 2
private theorem h106 : Dead s106 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h103 : Dead s103 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h104
  · exact fun _ => h105
  · exact fun _ => h106
private theorem h95 : Dead s95 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h96
  · exact fun _ => h100
  · exact fun _ => h103
private def s107 : St := child s94 74 1
private def s108 : St := child s107 72 0
private def s109 : St := child s108 41 0
private theorem h109 : Dead s109 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s110 : St := child s108 41 2
private theorem h110 : Dead s110 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h108 : Dead s108 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h109
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s108 41 1 ≠ true)=true)) h)
  · exact fun _ => h110
private def s111 : St := child s107 72 2
private def s112 : St := child s111 41 0
private def s113 : St := child s112 30 0
private theorem h113 : Dead s113 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s114 : St := child s112 30 1
private theorem h114 : Dead s114 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s115 : St := child s112 30 2
private theorem h115 : Dead s115 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h112 : Dead s112 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h113
  · exact fun _ => h114
  · exact fun _ => h115
private def s116 : St := child s111 41 2
private theorem h116 : Dead s116 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h111 : Dead s111 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h112
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s111 41 1 ≠ true)=true)) h)
  · exact fun _ => h116
private theorem h107 : Dead s107 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun _ => h108
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s107 72 1 ≠ true)=true)) h)
  · exact fun _ => h111
private def s117 : St := child s94 74 2
private def s118 : St := child s117 30 0
private def s119 : St := child s118 69 0
private theorem h119 : Dead s119 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s120 : St := child s118 69 1
private theorem h120 : Dead s120 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s121 : St := child s118 69 2
private theorem h121 : Dead s121 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h118 : Dead s118 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h120
  · exact fun _ => h121
private def s122 : St := child s117 30 1
private def s123 : St := child s122 85 0
private theorem h123 : Dead s123 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s124 : St := child s122 85 2
private theorem h124 : Dead s124 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h122 : Dead s122 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h123
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s122 85 1 ≠ true)=true)) h)
  · exact fun _ => h124
private def s125 : St := child s117 30 2
private def s126 : St := child s125 69 0
private theorem h126 : Dead s126 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s127 : St := child s125 69 1
private theorem h127 : Dead s127 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s128 : St := child s125 69 2
private theorem h128 : Dead s128 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h125 : Dead s125 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h126
  · exact fun _ => h127
  · exact fun _ => h128
private theorem h117 : Dead s117 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h118
  · exact fun _ => h122
  · exact fun _ => h125
private theorem h94 : Dead s94 := by
  apply splitAt (p:=74) (by decide +kernel)
  · exact fun _ => h95
  · exact fun _ => h107
  · exact fun _ => h117
private def s129 : St := child s57 81 2
private def s130 : St := child s129 74 0
private def s131 : St := child s130 30 0
private def s132 : St := child s131 69 0
private theorem h132 : Dead s132 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s133 : St := child s131 69 1
private theorem h133 : Dead s133 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s134 : St := child s131 69 2
private theorem h134 : Dead s134 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h131 : Dead s131 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h132
  · exact fun _ => h133
  · exact fun _ => h134
private def s135 : St := child s130 30 1
private def s136 : St := child s135 69 0
private theorem h136 : Dead s136 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s137 : St := child s135 69 1
private theorem h137 : Dead s137 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s138 : St := child s135 69 2
private theorem h138 : Dead s138 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h135 : Dead s135 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h136
  · exact fun _ => h137
  · exact fun _ => h138
private def s139 : St := child s130 30 2
private def s140 : St := child s139 69 0
private theorem h140 : Dead s140 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s141 : St := child s139 69 1
private theorem h141 : Dead s141 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s142 : St := child s139 69 2
private theorem h142 : Dead s142 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h139 : Dead s139 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h140
  · exact fun _ => h141
  · exact fun _ => h142
private theorem h130 : Dead s130 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h131
  · exact fun _ => h135
  · exact fun _ => h139
private def s143 : St := child s129 74 1
private def s144 : St := child s143 30 0
private def s145 : St := child s144 69 0
private theorem h145 : Dead s145 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s146 : St := child s144 69 1
private theorem h146 : Dead s146 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s147 : St := child s144 69 2
private theorem h147 : Dead s147 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h144 : Dead s144 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h145
  · exact fun _ => h146
  · exact fun _ => h147
private def s148 : St := child s143 30 1
private def s149 : St := child s148 92 0
private theorem h149 : Dead s149 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s150 : St := child s148 92 2
private theorem h150 : Dead s150 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h148 : Dead s148 := by
  apply splitAt (p:=92) (by decide +kernel)
  · exact fun _ => h149
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s148 92 1 ≠ true)=true)) h)
  · exact fun _ => h150
private def s151 : St := child s143 30 2
private def s152 : St := child s151 69 0
private theorem h152 : Dead s152 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s153 : St := child s151 69 1
private theorem h153 : Dead s153 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s154 : St := child s151 69 2
private theorem h154 : Dead s154 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h151 : Dead s151 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h152
  · exact fun _ => h153
  · exact fun _ => h154
private theorem h143 : Dead s143 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h144
  · exact fun _ => h148
  · exact fun _ => h151
private def s155 : St := child s129 74 2
private def s156 : St := child s155 72 0
private def s157 : St := child s156 30 0
private def s158 : St := child s157 69 0
private theorem h158 : Dead s158 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s159 : St := child s157 69 1
private theorem h159 : Dead s159 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s160 : St := child s157 69 2
private theorem h160 : Dead s160 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h157 : Dead s157 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h158
  · exact fun _ => h159
  · exact fun _ => h160
private def s161 : St := child s156 30 1
private theorem h161 : Dead s161 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s162 : St := child s156 30 2
private theorem h162 : Dead s162 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h156 : Dead s156 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h157
  · exact fun _ => h161
  · exact fun _ => h162
private def s163 : St := child s155 72 1
private def s164 : St := child s163 30 0
private def s165 : St := child s164 69 0
private theorem h165 : Dead s165 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s166 : St := child s164 69 1
private theorem h166 : Dead s166 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private def s167 : St := child s164 69 2
private theorem h167 : Dead s167 := checked3 (fuel:=206) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h164 : Dead s164 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h165
  · exact fun _ => h166
  · exact fun _ => h167
private def s168 : St := child s163 30 1
private theorem h168 : Dead s168 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s169 : St := child s163 30 2
private theorem h169 : Dead s169 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h163 : Dead s163 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h164
  · exact fun _ => h168
  · exact fun _ => h169
private theorem h155 : Dead s155 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun _ => h156
  · exact fun _ => h163
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s155 72 2 ≠ true)=true)) h)
private theorem h129 : Dead s129 := by
  apply splitAt (p:=74) (by decide +kernel)
  · exact fun _ => h130
  · exact fun _ => h143
  · exact fun _ => h155
private theorem h57 : Dead s57 := by
  apply splitAt (p:=81) (by decide +kernel)
  · exact fun _ => h58
  · exact fun _ => h94
  · exact fun _ => h129
private theorem h1 : Dead s1 := by
  apply splitAt (p:=31) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h57
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 31 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=21) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 21 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 21 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 227 3 := KBand227Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand227Leaf227

namespace KBand227Leaf229
open KBand227Aux KBand227AuxP
private def priority : List Nat := [21,31,82,75,30,69,61,94,47,80,83,10,14,74]
private def small : Nat := 0x1ffffffffffffffffffffffffe
private def pool : Nat := 0x1ffffffffffffffffffffffffffff8001ffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^229,2^229,2^229⟩
private def s1 : St := child s0 21 0
private def s2 : St := child s1 31 0
private def s3 : St := child s2 82 0
private def s4 : St := child s3 95 1
private def s5 : St := child s4 75 0
private theorem h5 : Dead s5 := checked3 (fuel:=210) (M:=small) (ps:=priority) (by decide +kernel)
private def s6 : St := child s4 75 1
private def s7 : St := child s6 59 0
private theorem h7 : Dead s7 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s8 : St := child s6 59 2
private def s9 : St := child s8 30 0
private theorem h9 : Dead s9 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 30 1
private theorem h10 : Dead s10 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s11 : St := child s8 30 2
private theorem h11 : Dead s11 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h8 : Dead s8 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h10
  · exact fun _ => h11
private theorem h6 : Dead s6 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun _ => h7
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 59 1 ≠ true)=true)) h)
  · exact fun _ => h8
private def s12 : St := child s4 75 2
private def s13 : St := child s12 30 0
private theorem h13 : Dead s13 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s12 30 1
private theorem h14 : Dead s14 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s15 : St := child s12 30 2
private theorem h15 : Dead s15 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h12 : Dead s12 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
private theorem h4 : Dead s4 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h12
private theorem h3 : Dead s3 := by
  apply splitAt (p:=95) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 95 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 95 2 ≠ true)=true)) h)
private def s16 : St := child s2 82 1
private def s17 : St := child s16 75 0
private def s18 : St := child s17 30 0
private def s19 : St := child s18 147 2
private def s20 : St := child s19 93 1
private theorem h20 : Dead s20 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s21 : St := child s19 93 2
private theorem h21 : Dead s21 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h19 : Dead s19 := by
  apply splitAt (p:=93) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s19 93 0 ≠ true)=true)) h)
  · exact fun _ => h20
  · exact fun _ => h21
private theorem h18 : Dead s18 := by
  apply splitAt (p:=147) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s18 147 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s18 147 1 ≠ true)=true)) h)
  · exact fun _ => h19
private def s22 : St := child s17 30 1
private def s23 : St := child s22 69 0
private theorem h23 : Dead s23 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s22 69 1
private theorem h24 : Dead s24 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s25 : St := child s22 69 2
private theorem h25 : Dead s25 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h24
  · exact fun _ => h25
private def s26 : St := child s17 30 2
private def s27 : St := child s26 69 0
private theorem h27 : Dead s27 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s28 : St := child s26 69 1
private theorem h28 : Dead s28 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s29 : St := child s26 69 2
private theorem h29 : Dead s29 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h26 : Dead s26 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h28
  · exact fun _ => h29
private theorem h17 : Dead s17 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h22
  · exact fun _ => h26
private def s30 : St := child s16 75 1
private def s31 : St := child s30 72 0
private def s32 : St := child s31 30 0
private theorem h32 : Dead s32 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s33 : St := child s31 30 1
private theorem h33 : Dead s33 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s34 : St := child s31 30 2
private def s35 : St := child s34 69 0
private theorem h35 : Dead s35 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s36 : St := child s34 69 1
private theorem h36 : Dead s36 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s37 : St := child s34 69 2
private theorem h37 : Dead s37 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h34 : Dead s34 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h36
  · exact fun _ => h37
private theorem h31 : Dead s31 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h33
  · exact fun _ => h34
private def s38 : St := child s30 72 2
private def s39 : St := child s38 30 0
private def s40 : St := child s39 147 2
private def s41 : St := child s40 10 0
private theorem h41 : Dead s41 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s40 10 1
private theorem h42 : Dead s42 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h40 : Dead s40 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h42
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s40 10 2 ≠ true)=true)) h)
private theorem h39 : Dead s39 := by
  apply splitAt (p:=147) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s39 147 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s39 147 1 ≠ true)=true)) h)
  · exact fun _ => h40
private def s43 : St := child s38 30 1
private def s44 : St := child s43 42 0
private theorem h44 : Dead s44 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s45 : St := child s43 42 2
private theorem h45 : Dead s45 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h43 : Dead s43 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h44
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s43 42 1 ≠ true)=true)) h)
  · exact fun _ => h45
private def s46 : St := child s38 30 2
private def s47 : St := child s46 69 0
private theorem h47 : Dead s47 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s46 69 1
private theorem h48 : Dead s48 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s49 : St := child s46 69 2
private theorem h49 : Dead s49 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h46 : Dead s46 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h48
  · exact fun _ => h49
private theorem h38 : Dead s38 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h39
  · exact fun _ => h43
  · exact fun _ => h46
private theorem h30 : Dead s30 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s30 72 1 ≠ true)=true)) h)
  · exact fun _ => h38
private def s50 : St := child s16 75 2
private def s51 : St := child s50 30 0
private def s52 : St := child s51 147 2
private def s53 : St := child s52 7 0
private def s54 : St := child s53 69 0
private theorem h54 : Dead s54 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s53 69 1
private theorem h55 : Dead s55 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private def s56 : St := child s53 69 2
private theorem h56 : Dead s56 := checked3 (fuel:=207) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h53 : Dead s53 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h54
  · exact fun _ => h55
  · exact fun _ => h56
private def s57 : St := child s52 7 1
private theorem h57 : Dead s57 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h52 : Dead s52 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h53
  · exact fun _ => h57
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s52 7 2 ≠ true)=true)) h)
private theorem h51 : Dead s51 := by
  apply splitAt (p:=147) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s51 147 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s51 147 1 ≠ true)=true)) h)
  · exact fun _ => h52
private def s58 : St := child s50 30 1
private def s59 : St := child s58 69 0
private theorem h59 : Dead s59 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s60 : St := child s58 69 1
private theorem h60 : Dead s60 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s58 69 2
private theorem h61 : Dead s61 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h58 : Dead s58 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h60
  · exact fun _ => h61
private def s62 : St := child s50 30 2
private def s63 : St := child s62 69 0
private theorem h63 : Dead s63 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s62 69 1
private theorem h64 : Dead s64 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s65 : St := child s62 69 2
private theorem h65 : Dead s65 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h62 : Dead s62 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h63
  · exact fun _ => h64
  · exact fun _ => h65
private theorem h50 : Dead s50 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h58
  · exact fun _ => h62
private theorem h16 : Dead s16 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h30
  · exact fun _ => h50
private theorem h2 : Dead s2 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h16
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 82 2 ≠ true)=true)) h)
private def s66 : St := child s1 31 1
private def s67 : St := child s66 82 0
private def s68 : St := child s67 75 0
private def s69 : St := child s68 72 1
private def s70 : St := child s69 126 2
private def s71 : St := child s70 51 1
private theorem h71 : Dead s71 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s72 : St := child s70 51 2
private theorem h72 : Dead s72 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h70 : Dead s70 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s70 51 0 ≠ true)=true)) h)
  · exact fun _ => h71
  · exact fun _ => h72
private theorem h69 : Dead s69 := by
  apply splitAt (p:=126) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s69 126 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s69 126 1 ≠ true)=true)) h)
  · exact fun _ => h70
private def s73 : St := child s68 72 2
private def s74 : St := child s73 51 1
private theorem h74 : Dead s74 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s73 51 2
private def s76 : St := child s75 30 0
private theorem h76 : Dead s76 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s75 30 1
private theorem h77 : Dead s77 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s75 30 2
private theorem h78 : Dead s78 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h75 : Dead s75 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private theorem h73 : Dead s73 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s73 51 0 ≠ true)=true)) h)
  · exact fun _ => h74
  · exact fun _ => h75
private theorem h68 : Dead s68 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s68 72 0 ≠ true)=true)) h)
  · exact fun _ => h69
  · exact fun _ => h73
private def s79 : St := child s67 75 1
private def s80 : St := child s79 30 0
private def s81 : St := child s80 96 1
private theorem h81 : Dead s81 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s82 : St := child s80 96 2
private theorem h82 : Dead s82 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h80 : Dead s80 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s80 96 0 ≠ true)=true)) h)
  · exact fun _ => h81
  · exact fun _ => h82
private def s83 : St := child s79 30 1
private def s84 : St := child s83 93 0
private theorem h84 : Dead s84 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s83 93 2
private theorem h85 : Dead s85 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h83 : Dead s83 := by
  apply splitAt (p:=93) (by decide +kernel)
  · exact fun _ => h84
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s83 93 1 ≠ true)=true)) h)
  · exact fun _ => h85
private def s86 : St := child s79 30 2
private def s87 : St := child s86 69 0
private theorem h87 : Dead s87 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s88 : St := child s86 69 1
private theorem h88 : Dead s88 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s89 : St := child s86 69 2
private theorem h89 : Dead s89 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h86 : Dead s86 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h87
  · exact fun _ => h88
  · exact fun _ => h89
private theorem h79 : Dead s79 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h80
  · exact fun _ => h83
  · exact fun _ => h86
private def s90 : St := child s67 75 2
private def s91 : St := child s90 30 0
private def s92 : St := child s91 96 1
private theorem h92 : Dead s92 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s93 : St := child s91 96 2
private theorem h93 : Dead s93 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h91 : Dead s91 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s91 96 0 ≠ true)=true)) h)
  · exact fun _ => h92
  · exact fun _ => h93
private def s94 : St := child s90 30 1
private def s95 : St := child s94 69 0
private theorem h95 : Dead s95 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s96 : St := child s94 69 1
private theorem h96 : Dead s96 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s97 : St := child s94 69 2
private theorem h97 : Dead s97 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h94 : Dead s94 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h95
  · exact fun _ => h96
  · exact fun _ => h97
private def s98 : St := child s90 30 2
private def s99 : St := child s98 69 0
private theorem h99 : Dead s99 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s100 : St := child s98 69 1
private def s101 : St := child s100 61 0
private theorem h101 : Dead s101 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s102 : St := child s100 61 1
private theorem h102 : Dead s102 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s103 : St := child s100 61 2
private theorem h103 : Dead s103 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h100 : Dead s100 := by
  apply splitAt (p:=61) (by decide +kernel)
  · exact fun _ => h101
  · exact fun _ => h102
  · exact fun _ => h103
private def s104 : St := child s98 69 2
private theorem h104 : Dead s104 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h98 : Dead s98 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h99
  · exact fun _ => h100
  · exact fun _ => h104
private theorem h90 : Dead s90 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h91
  · exact fun _ => h94
  · exact fun _ => h98
private theorem h67 : Dead s67 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun _ => h68
  · exact fun _ => h79
  · exact fun _ => h90
private def s105 : St := child s66 82 1
private def s106 : St := child s105 75 0
private def s107 : St := child s106 30 0
private def s108 : St := child s107 69 0
private theorem h108 : Dead s108 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s109 : St := child s107 69 1
private theorem h109 : Dead s109 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s110 : St := child s107 69 2
private theorem h110 : Dead s110 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h107 : Dead s107 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h108
  · exact fun _ => h109
  · exact fun _ => h110
private def s111 : St := child s106 30 1
private def s112 : St := child s111 86 0
private theorem h112 : Dead s112 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s113 : St := child s111 86 2
private theorem h113 : Dead s113 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h111 : Dead s111 := by
  apply splitAt (p:=86) (by decide +kernel)
  · exact fun _ => h112
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s111 86 1 ≠ true)=true)) h)
  · exact fun _ => h113
private def s114 : St := child s106 30 2
private def s115 : St := child s114 69 0
private theorem h115 : Dead s115 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s116 : St := child s114 69 1
private theorem h116 : Dead s116 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s117 : St := child s114 69 2
private theorem h117 : Dead s117 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h114 : Dead s114 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h115
  · exact fun _ => h116
  · exact fun _ => h117
private theorem h106 : Dead s106 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h107
  · exact fun _ => h111
  · exact fun _ => h114
private def s118 : St := child s105 75 1
private def s119 : St := child s118 72 0
private def s120 : St := child s119 41 0
private theorem h120 : Dead s120 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s121 : St := child s119 41 2
private def s122 : St := child s121 30 0
private theorem h122 : Dead s122 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s123 : St := child s121 30 1
private theorem h123 : Dead s123 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s124 : St := child s121 30 2
private theorem h124 : Dead s124 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h121 : Dead s121 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h122
  · exact fun _ => h123
  · exact fun _ => h124
private theorem h119 : Dead s119 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h120
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s119 41 1 ≠ true)=true)) h)
  · exact fun _ => h121
private def s125 : St := child s118 72 2
private def s126 : St := child s125 41 0
private def s127 : St := child s126 30 0
private theorem h127 : Dead s127 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s128 : St := child s126 30 1
private theorem h128 : Dead s128 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s129 : St := child s126 30 2
private theorem h129 : Dead s129 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h126 : Dead s126 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h127
  · exact fun _ => h128
  · exact fun _ => h129
private def s130 : St := child s125 41 2
private theorem h130 : Dead s130 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h125 : Dead s125 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h126
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s125 41 1 ≠ true)=true)) h)
  · exact fun _ => h130
private theorem h118 : Dead s118 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun _ => h119
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s118 72 1 ≠ true)=true)) h)
  · exact fun _ => h125
private def s131 : St := child s105 75 2
private def s132 : St := child s131 30 0
private def s133 : St := child s132 69 0
private theorem h133 : Dead s133 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s134 : St := child s132 69 1
private theorem h134 : Dead s134 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s135 : St := child s132 69 2
private theorem h135 : Dead s135 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h132 : Dead s132 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h133
  · exact fun _ => h134
  · exact fun _ => h135
private def s136 : St := child s131 30 1
private def s137 : St := child s136 86 0
private theorem h137 : Dead s137 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s138 : St := child s136 86 2
private theorem h138 : Dead s138 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h136 : Dead s136 := by
  apply splitAt (p:=86) (by decide +kernel)
  · exact fun _ => h137
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s136 86 1 ≠ true)=true)) h)
  · exact fun _ => h138
private def s139 : St := child s131 30 2
private def s140 : St := child s139 69 0
private theorem h140 : Dead s140 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s141 : St := child s139 69 1
private theorem h141 : Dead s141 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s142 : St := child s139 69 2
private theorem h142 : Dead s142 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h139 : Dead s139 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h140
  · exact fun _ => h141
  · exact fun _ => h142
private theorem h131 : Dead s131 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h132
  · exact fun _ => h136
  · exact fun _ => h139
private theorem h105 : Dead s105 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun _ => h106
  · exact fun _ => h118
  · exact fun _ => h131
private def s143 : St := child s66 82 2
private def s144 : St := child s143 75 0
private def s145 : St := child s144 30 0
private def s146 : St := child s145 69 0
private theorem h146 : Dead s146 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s147 : St := child s145 69 1
private theorem h147 : Dead s147 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s148 : St := child s145 69 2
private theorem h148 : Dead s148 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h145 : Dead s145 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h146
  · exact fun _ => h147
  · exact fun _ => h148
private def s149 : St := child s144 30 1
private def s150 : St := child s149 69 0
private theorem h150 : Dead s150 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s151 : St := child s149 69 1
private theorem h151 : Dead s151 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s152 : St := child s149 69 2
private theorem h152 : Dead s152 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h149 : Dead s149 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h150
  · exact fun _ => h151
  · exact fun _ => h152
private def s153 : St := child s144 30 2
private def s154 : St := child s153 69 0
private theorem h154 : Dead s154 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s155 : St := child s153 69 1
private theorem h155 : Dead s155 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s156 : St := child s153 69 2
private theorem h156 : Dead s156 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h153 : Dead s153 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h154
  · exact fun _ => h155
  · exact fun _ => h156
private theorem h144 : Dead s144 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h145
  · exact fun _ => h149
  · exact fun _ => h153
private def s157 : St := child s143 75 1
private def s158 : St := child s157 30 0
private def s159 : St := child s158 69 0
private theorem h159 : Dead s159 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s160 : St := child s158 69 1
private theorem h160 : Dead s160 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s161 : St := child s158 69 2
private theorem h161 : Dead s161 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h158 : Dead s158 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h159
  · exact fun _ => h160
  · exact fun _ => h161
private def s162 : St := child s157 30 1
private def s163 : St := child s162 93 0
private theorem h163 : Dead s163 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s164 : St := child s162 93 2
private theorem h164 : Dead s164 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h162 : Dead s162 := by
  apply splitAt (p:=93) (by decide +kernel)
  · exact fun _ => h163
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s162 93 1 ≠ true)=true)) h)
  · exact fun _ => h164
private def s165 : St := child s157 30 2
private def s166 : St := child s165 69 0
private theorem h166 : Dead s166 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s167 : St := child s165 69 1
private theorem h167 : Dead s167 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s168 : St := child s165 69 2
private theorem h168 : Dead s168 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h165 : Dead s165 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h166
  · exact fun _ => h167
  · exact fun _ => h168
private theorem h157 : Dead s157 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h158
  · exact fun _ => h162
  · exact fun _ => h165
private def s169 : St := child s143 75 2
private def s170 : St := child s169 72 0
private def s171 : St := child s170 30 0
private def s172 : St := child s171 69 0
private theorem h172 : Dead s172 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s173 : St := child s171 69 1
private theorem h173 : Dead s173 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s174 : St := child s171 69 2
private theorem h174 : Dead s174 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h171 : Dead s171 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h172
  · exact fun _ => h173
  · exact fun _ => h174
private def s175 : St := child s170 30 1
private theorem h175 : Dead s175 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s176 : St := child s170 30 2
private def s177 : St := child s176 42 0
private theorem h177 : Dead s177 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s178 : St := child s176 42 1
private theorem h178 : Dead s178 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h176 : Dead s176 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h177
  · exact fun _ => h178
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s176 42 2 ≠ true)=true)) h)
private theorem h170 : Dead s170 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h171
  · exact fun _ => h175
  · exact fun _ => h176
private def s179 : St := child s169 72 1
private def s180 : St := child s179 30 0
private def s181 : St := child s180 69 0
private theorem h181 : Dead s181 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s182 : St := child s180 69 1
private theorem h182 : Dead s182 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private def s183 : St := child s180 69 2
private theorem h183 : Dead s183 := checked3 (fuel:=208) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h180 : Dead s180 := by
  apply splitAt (p:=69) (by decide +kernel)
  · exact fun _ => h181
  · exact fun _ => h182
  · exact fun _ => h183
private def s184 : St := child s179 30 1
private theorem h184 : Dead s184 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private def s185 : St := child s179 30 2
private theorem h185 : Dead s185 := checked3 (fuel:=209) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h179 : Dead s179 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h180
  · exact fun _ => h184
  · exact fun _ => h185
private theorem h169 : Dead s169 := by
  apply splitAt (p:=72) (by decide +kernel)
  · exact fun _ => h170
  · exact fun _ => h179
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s169 72 2 ≠ true)=true)) h)
private theorem h143 : Dead s143 := by
  apply splitAt (p:=75) (by decide +kernel)
  · exact fun _ => h144
  · exact fun _ => h157
  · exact fun _ => h169
private theorem h66 : Dead s66 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h105
  · exact fun _ => h143
private theorem h1 : Dead s1 := by
  apply splitAt (p:=31) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h66
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 31 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=21) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 21 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 21 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 229 3 := KBand227Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand227Leaf229
theorem TargetSums.prime_cases_227_229 : TargetSums.prime_cases_227_229.Statement := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact KBand227Leaf227.result
  · exact KBand227Leaf229.result
