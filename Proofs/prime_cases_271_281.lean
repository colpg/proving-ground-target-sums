import TargetSums.Statements
/- The subset-sum library is kardashev’s. The branch rule and fast highest-bit function are from colonist-one’s accepted 361 answer, using reticuli’s half-domain observation. Kardashev generated the orders and proofs for these primes. Apache-2.0. -/
namespace KBand271Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end KBand271Sum
namespace KBand271Axis
open KBand271Sum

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

end KBand271Axis

namespace KBand271Aux
open KBand271Sum KBand271Axis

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

end KBand271Aux
namespace KBand271Aux
open KBand271Sum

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
end KBand271Aux
namespace KBand271AuxP
open KBand271Sum KBand271Axis KBand271Aux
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
  apply KBand271Aux.splitSafe mem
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
  KBand271Aux.sound _ _ _ _ _ ps ok
end KBand271AuxP
namespace KBand271Aux
open KBand271Sum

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

end KBand271Aux

namespace KBand271Axis3
open KBand271Sum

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
end KBand271Axis3

namespace KBand271Aux
open KBand271Sum

/-- (ColonistOne) kardashev's `sound`, for `closes3`: the proof never looks at how the number is chosen. -/
theorem sound3 (fuel l a b c M : Nat) (ps : List Nat)
    (ok : KBand271Axis3.closes3 fuel l a b c M ps=true) : ¬ Possible l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [KBand271Axis3.closes3] at ok
    split at ok
    · apply conflictSafe; intro e; simp [e] at *
    · cases slot : KBand271Axis3.nextSlot3 l a b c M ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply splitSafe hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc
end KBand271Aux

namespace KBand271AuxP
open KBand271Sum KBand271Aux
theorem checked3 {fuel : Nat} {s : St} {M : Nat} {ps : List Nat}
    (ok : KBand271Axis3.closes3 fuel s.left s.a s.b s.c M ps = true) : Dead s :=
  KBand271Aux.sound3 _ _ _ _ _ _ ps ok
end KBand271AuxP

namespace KBand271Aux
open KBand271Sum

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
end KBand271Aux
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace KBand271Leaf271
open KBand271Aux KBand271AuxP
private def priority : List Nat := [25,37,97,89,35,82,73,112,55,95,99,12,16,87]
private def small : Nat := 0x7ffffffffffffffffffffffffffffe
private def pool : Nat := 0x7fffffffffffffffffffffffffffffffff00007ffffffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^271,2^271,2^271⟩
private def s1 : St := child s0 25 0
private def s2 : St := child s1 37 0
private def s3 : St := child s2 97 0
private def s4 : St := child s3 112 1
private def s5 : St := child s4 89 0
private def s6 : St := child s5 85 1
private theorem h6 : Dead s6 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s5 85 2
private def s8 : St := child s7 60 1
private theorem h8 : Dead s8 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s9 : St := child s7 60 2
private theorem h9 : Dead s9 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h7 : Dead s7 := by
  apply splitAt (p:=60) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s7 60 0 ≠ true)=true)) h)
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h5 : Dead s5 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 85 0 ≠ true)=true)) h)
  · exact fun _ => h6
  · exact fun _ => h7
private def s10 : St := child s4 89 1
private def s11 : St := child s10 70 0
private theorem h11 : Dead s11 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s12 : St := child s10 70 2
private def s13 : St := child s12 35 0
private theorem h13 : Dead s13 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s12 35 1
private theorem h14 : Dead s14 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s15 : St := child s12 35 2
private theorem h15 : Dead s15 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h12 : Dead s12 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
private theorem h10 : Dead s10 := by
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h11
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s10 70 1 ≠ true)=true)) h)
  · exact fun _ => h12
private def s16 : St := child s4 89 2
private def s17 : St := child s16 35 0
private def s18 : St := child s17 114 1
private theorem h18 : Dead s18 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s19 : St := child s17 114 2
private theorem h19 : Dead s19 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s17 114 0 ≠ true)=true)) h)
  · exact fun _ => h18
  · exact fun _ => h19
private def s20 : St := child s16 35 1
private def s21 : St := child s20 82 0
private theorem h21 : Dead s21 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s22 : St := child s20 82 1
private theorem h22 : Dead s22 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s23 : St := child s20 82 2
private theorem h23 : Dead s23 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h20 : Dead s20 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
private def s24 : St := child s16 35 2
private def s25 : St := child s24 82 0
private theorem h25 : Dead s25 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s26 : St := child s24 82 1
private theorem h26 : Dead s26 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s27 : St := child s24 82 2
private theorem h27 : Dead s27 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h24 : Dead s24 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h25
  · exact fun _ => h26
  · exact fun _ => h27
private theorem h16 : Dead s16 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h20
  · exact fun _ => h24
private theorem h4 : Dead s4 := by
  apply splitAt (p:=89) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h10
  · exact fun _ => h16
private theorem h3 : Dead s3 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 112 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 112 2 ≠ true)=true)) h)
private def s28 : St := child s2 97 1
private def s29 : St := child s28 89 0
private def s30 : St := child s29 35 0
private def s31 : St := child s30 174 2
private def s32 : St := child s31 110 1
private theorem h32 : Dead s32 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s33 : St := child s31 110 2
private def s34 : St := child s33 85 1
private theorem h34 : Dead s34 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s35 : St := child s33 85 2
private theorem h35 : Dead s35 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h33 : Dead s33 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s33 85 0 ≠ true)=true)) h)
  · exact fun _ => h34
  · exact fun _ => h35
private theorem h31 : Dead s31 := by
  apply splitAt (p:=110) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s31 110 0 ≠ true)=true)) h)
  · exact fun _ => h32
  · exact fun _ => h33
private theorem h30 : Dead s30 := by
  apply splitAt (p:=174) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s30 174 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s30 174 1 ≠ true)=true)) h)
  · exact fun _ => h31
private def s36 : St := child s29 35 1
private def s37 : St := child s36 82 0
private theorem h37 : Dead s37 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s36 82 1
private theorem h38 : Dead s38 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s39 : St := child s36 82 2
private def s40 : St := child s39 73 0
private theorem h40 : Dead s40 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s41 : St := child s39 73 1
private theorem h41 : Dead s41 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s39 73 2
private theorem h42 : Dead s42 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h39 : Dead s39 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h40
  · exact fun _ => h41
  · exact fun _ => h42
private theorem h36 : Dead s36 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private def s43 : St := child s29 35 2
private def s44 : St := child s43 82 0
private theorem h44 : Dead s44 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s45 : St := child s43 82 1
private theorem h45 : Dead s45 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s46 : St := child s43 82 2
private theorem h46 : Dead s46 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h43 : Dead s43 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h44
  · exact fun _ => h45
  · exact fun _ => h46
private theorem h29 : Dead s29 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h30
  · exact fun _ => h36
  · exact fun _ => h43
private def s47 : St := child s28 89 1
private def s48 : St := child s47 85 0
private def s49 : St := child s48 35 0
private theorem h49 : Dead s49 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s50 : St := child s48 35 1
private theorem h50 : Dead s50 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s51 : St := child s48 35 2
private def s52 : St := child s51 82 0
private theorem h52 : Dead s52 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s53 : St := child s51 82 1
private theorem h53 : Dead s53 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s54 : St := child s51 82 2
private theorem h54 : Dead s54 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h51 : Dead s51 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h52
  · exact fun _ => h53
  · exact fun _ => h54
private theorem h48 : Dead s48 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h49
  · exact fun _ => h50
  · exact fun _ => h51
private def s55 : St := child s47 85 2
private def s56 : St := child s55 35 0
private def s57 : St := child s56 174 2
private def s58 : St := child s57 12 0
private def s59 : St := child s58 82 0
private theorem h59 : Dead s59 := checked3 (fuel:=245) (M:=small) (ps:=priority) (by decide +kernel)
private def s60 : St := child s58 82 1
private theorem h60 : Dead s60 := checked3 (fuel:=245) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s58 82 2
private theorem h61 : Dead s61 := checked3 (fuel:=245) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h58 : Dead s58 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h60
  · exact fun _ => h61
private def s62 : St := child s57 12 1
private theorem h62 : Dead s62 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h57 : Dead s57 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h58
  · exact fun _ => h62
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s57 12 2 ≠ true)=true)) h)
private theorem h56 : Dead s56 := by
  apply splitAt (p:=174) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s56 174 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s56 174 1 ≠ true)=true)) h)
  · exact fun _ => h57
private def s63 : St := child s55 35 1
private def s64 : St := child s63 50 0
private theorem h64 : Dead s64 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s65 : St := child s63 50 2
private theorem h65 : Dead s65 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h63 : Dead s63 := by
  apply splitAt (p:=50) (by decide +kernel)
  · exact fun _ => h64
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s63 50 1 ≠ true)=true)) h)
  · exact fun _ => h65
private def s66 : St := child s55 35 2
private def s67 : St := child s66 82 0
private theorem h67 : Dead s67 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s68 : St := child s66 82 1
private theorem h68 : Dead s68 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s69 : St := child s66 82 2
private theorem h69 : Dead s69 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h66 : Dead s66 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h68
  · exact fun _ => h69
private theorem h55 : Dead s55 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h56
  · exact fun _ => h63
  · exact fun _ => h66
private theorem h47 : Dead s47 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h48
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s47 85 1 ≠ true)=true)) h)
  · exact fun _ => h55
private def s70 : St := child s28 89 2
private def s71 : St := child s70 35 0
private def s72 : St := child s71 174 2
private def s73 : St := child s72 8 0
private def s74 : St := child s73 82 0
private theorem h74 : Dead s74 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s73 82 1
private theorem h75 : Dead s75 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s76 : St := child s73 82 2
private theorem h76 : Dead s76 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h73 : Dead s73 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h74
  · exact fun _ => h75
  · exact fun _ => h76
private def s77 : St := child s72 8 1
private def s78 : St := child s77 82 0
private theorem h78 : Dead s78 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s79 : St := child s77 82 1
private theorem h79 : Dead s79 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s80 : St := child s77 82 2
private theorem h80 : Dead s80 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h77 : Dead s77 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h78
  · exact fun _ => h79
  · exact fun _ => h80
private theorem h72 : Dead s72 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h73
  · exact fun _ => h77
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s72 8 2 ≠ true)=true)) h)
private theorem h71 : Dead s71 := by
  apply splitAt (p:=174) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s71 174 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s71 174 1 ≠ true)=true)) h)
  · exact fun _ => h72
private def s81 : St := child s70 35 1
private def s82 : St := child s81 82 0
private def s83 : St := child s82 73 0
private theorem h83 : Dead s83 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s84 : St := child s82 73 1
private theorem h84 : Dead s84 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s82 73 2
private theorem h85 : Dead s85 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h82 : Dead s82 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun _ => h85
private def s86 : St := child s81 82 1
private theorem h86 : Dead s86 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s87 : St := child s81 82 2
private theorem h87 : Dead s87 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h81 : Dead s81 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h86
  · exact fun _ => h87
private def s88 : St := child s70 35 2
private def s89 : St := child s88 82 0
private def s90 : St := child s89 73 0
private theorem h90 : Dead s90 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s91 : St := child s89 73 1
private theorem h91 : Dead s91 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s92 : St := child s89 73 2
private theorem h92 : Dead s92 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h89 : Dead s89 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h90
  · exact fun _ => h91
  · exact fun _ => h92
private def s93 : St := child s88 82 1
private theorem h93 : Dead s93 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s94 : St := child s88 82 2
private theorem h94 : Dead s94 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h88 : Dead s88 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h89
  · exact fun _ => h93
  · exact fun _ => h94
private theorem h70 : Dead s70 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h71
  · exact fun _ => h81
  · exact fun _ => h88
private theorem h28 : Dead s28 := by
  apply splitAt (p:=89) (by decide +kernel)
  · exact fun _ => h29
  · exact fun _ => h47
  · exact fun _ => h70
private theorem h2 : Dead s2 := by
  apply splitAt (p:=97) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h28
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 97 2 ≠ true)=true)) h)
private def s95 : St := child s1 37 1
private def s96 : St := child s95 97 0
private def s97 : St := child s96 89 0
private def s98 : St := child s97 85 1
private def s99 : St := child s98 149 2
private def s100 : St := child s99 60 1
private theorem h100 : Dead s100 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s101 : St := child s99 60 2
private theorem h101 : Dead s101 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h99 : Dead s99 := by
  apply splitAt (p:=60) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s99 60 0 ≠ true)=true)) h)
  · exact fun _ => h100
  · exact fun _ => h101
private theorem h98 : Dead s98 := by
  apply splitAt (p:=149) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s98 149 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s98 149 1 ≠ true)=true)) h)
  · exact fun _ => h99
private def s102 : St := child s97 85 2
private def s103 : St := child s102 60 1
private theorem h103 : Dead s103 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s104 : St := child s102 60 2
private def s105 : St := child s104 35 0
private theorem h105 : Dead s105 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s106 : St := child s104 35 1
private theorem h106 : Dead s106 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s107 : St := child s104 35 2
private theorem h107 : Dead s107 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h104 : Dead s104 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h105
  · exact fun _ => h106
  · exact fun _ => h107
private theorem h102 : Dead s102 := by
  apply splitAt (p:=60) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s102 60 0 ≠ true)=true)) h)
  · exact fun _ => h103
  · exact fun _ => h104
private theorem h97 : Dead s97 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s97 85 0 ≠ true)=true)) h)
  · exact fun _ => h98
  · exact fun _ => h102
private def s108 : St := child s96 89 1
private def s109 : St := child s108 35 0
private def s110 : St := child s109 114 1
private theorem h110 : Dead s110 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s111 : St := child s109 114 2
private def s112 : St := child s111 82 0
private theorem h112 : Dead s112 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s113 : St := child s111 82 1
private theorem h113 : Dead s113 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s114 : St := child s111 82 2
private theorem h114 : Dead s114 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h111 : Dead s111 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h112
  · exact fun _ => h113
  · exact fun _ => h114
private theorem h109 : Dead s109 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s109 114 0 ≠ true)=true)) h)
  · exact fun _ => h110
  · exact fun _ => h111
private def s115 : St := child s108 35 1
private def s116 : St := child s115 110 0
private def s117 : St := child s116 64 1
private theorem h117 : Dead s117 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s118 : St := child s116 64 2
private theorem h118 : Dead s118 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h116 : Dead s116 := by
  apply splitAt (p:=64) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s116 64 0 ≠ true)=true)) h)
  · exact fun _ => h117
  · exact fun _ => h118
private def s119 : St := child s115 110 2
private def s120 : St := child s119 82 0
private theorem h120 : Dead s120 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s121 : St := child s119 82 1
private theorem h121 : Dead s121 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s122 : St := child s119 82 2
private theorem h122 : Dead s122 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h119 : Dead s119 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h120
  · exact fun _ => h121
  · exact fun _ => h122
private theorem h115 : Dead s115 := by
  apply splitAt (p:=110) (by decide +kernel)
  · exact fun _ => h116
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s115 110 1 ≠ true)=true)) h)
  · exact fun _ => h119
private def s123 : St := child s108 35 2
private def s124 : St := child s123 82 0
private theorem h124 : Dead s124 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s125 : St := child s123 82 1
private theorem h125 : Dead s125 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s126 : St := child s123 82 2
private def s127 : St := child s126 73 0
private theorem h127 : Dead s127 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s128 : St := child s126 73 1
private theorem h128 : Dead s128 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s129 : St := child s126 73 2
private theorem h129 : Dead s129 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h126 : Dead s126 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h127
  · exact fun _ => h128
  · exact fun _ => h129
private theorem h123 : Dead s123 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h124
  · exact fun _ => h125
  · exact fun _ => h126
private theorem h108 : Dead s108 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h109
  · exact fun _ => h115
  · exact fun _ => h123
private def s130 : St := child s96 89 2
private def s131 : St := child s130 35 0
private def s132 : St := child s131 114 1
private def s133 : St := child s132 82 0
private theorem h133 : Dead s133 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s134 : St := child s132 82 1
private theorem h134 : Dead s134 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s135 : St := child s132 82 2
private theorem h135 : Dead s135 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h132 : Dead s132 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h133
  · exact fun _ => h134
  · exact fun _ => h135
private def s136 : St := child s131 114 2
private def s137 : St := child s136 68 0
private theorem h137 : Dead s137 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s138 : St := child s136 68 1
private theorem h138 : Dead s138 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h136 : Dead s136 := by
  apply splitAt (p:=68) (by decide +kernel)
  · exact fun _ => h137
  · exact fun _ => h138
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s136 68 2 ≠ true)=true)) h)
private theorem h131 : Dead s131 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s131 114 0 ≠ true)=true)) h)
  · exact fun _ => h132
  · exact fun _ => h136
private def s139 : St := child s130 35 1
private def s140 : St := child s139 82 0
private theorem h140 : Dead s140 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s141 : St := child s139 82 1
private theorem h141 : Dead s141 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s142 : St := child s139 82 2
private theorem h142 : Dead s142 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h139 : Dead s139 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h140
  · exact fun _ => h141
  · exact fun _ => h142
private def s143 : St := child s130 35 2
private def s144 : St := child s143 82 0
private theorem h144 : Dead s144 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s145 : St := child s143 82 1
private def s146 : St := child s145 73 0
private theorem h146 : Dead s146 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s147 : St := child s145 73 1
private theorem h147 : Dead s147 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s148 : St := child s145 73 2
private theorem h148 : Dead s148 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h145 : Dead s145 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h146
  · exact fun _ => h147
  · exact fun _ => h148
private def s149 : St := child s143 82 2
private theorem h149 : Dead s149 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h143 : Dead s143 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h144
  · exact fun _ => h145
  · exact fun _ => h149
private theorem h130 : Dead s130 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h131
  · exact fun _ => h139
  · exact fun _ => h143
private theorem h96 : Dead s96 := by
  apply splitAt (p:=89) (by decide +kernel)
  · exact fun _ => h97
  · exact fun _ => h108
  · exact fun _ => h130
private def s150 : St := child s95 97 1
private def s151 : St := child s150 89 0
private def s152 : St := child s151 35 0
private def s153 : St := child s152 82 0
private theorem h153 : Dead s153 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s154 : St := child s152 82 1
private theorem h154 : Dead s154 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s155 : St := child s152 82 2
private def s156 : St := child s155 73 0
private theorem h156 : Dead s156 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s157 : St := child s155 73 1
private theorem h157 : Dead s157 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s158 : St := child s155 73 2
private theorem h158 : Dead s158 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h155 : Dead s155 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h156
  · exact fun _ => h157
  · exact fun _ => h158
private theorem h152 : Dead s152 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h153
  · exact fun _ => h154
  · exact fun _ => h155
private def s159 : St := child s151 35 1
private def s160 : St := child s159 102 0
private theorem h160 : Dead s160 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s161 : St := child s159 102 2
private def s162 : St := child s161 82 0
private theorem h162 : Dead s162 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s163 : St := child s161 82 1
private theorem h163 : Dead s163 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s164 : St := child s161 82 2
private theorem h164 : Dead s164 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h161 : Dead s161 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h162
  · exact fun _ => h163
  · exact fun _ => h164
private theorem h159 : Dead s159 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h160
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s159 102 1 ≠ true)=true)) h)
  · exact fun _ => h161
private def s165 : St := child s151 35 2
private def s166 : St := child s165 82 0
private theorem h166 : Dead s166 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s167 : St := child s165 82 1
private theorem h167 : Dead s167 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s168 : St := child s165 82 2
private def s169 : St := child s168 73 0
private theorem h169 : Dead s169 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s170 : St := child s168 73 1
private theorem h170 : Dead s170 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s171 : St := child s168 73 2
private theorem h171 : Dead s171 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h168 : Dead s168 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h169
  · exact fun _ => h170
  · exact fun _ => h171
private theorem h165 : Dead s165 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h166
  · exact fun _ => h167
  · exact fun _ => h168
private theorem h151 : Dead s151 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h152
  · exact fun _ => h159
  · exact fun _ => h165
private def s172 : St := child s150 89 1
private def s173 : St := child s172 85 0
private def s174 : St := child s173 48 0
private def s175 : St := child s174 113 1
private theorem h175 : Dead s175 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s176 : St := child s174 113 2
private theorem h176 : Dead s176 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h174 : Dead s174 := by
  apply splitAt (p:=113) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s174 113 0 ≠ true)=true)) h)
  · exact fun _ => h175
  · exact fun _ => h176
private def s177 : St := child s173 48 2
private def s178 : St := child s177 35 0
private theorem h178 : Dead s178 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s179 : St := child s177 35 1
private theorem h179 : Dead s179 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s180 : St := child s177 35 2
private theorem h180 : Dead s180 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h177 : Dead s177 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h178
  · exact fun _ => h179
  · exact fun _ => h180
private theorem h173 : Dead s173 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun _ => h174
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s173 48 1 ≠ true)=true)) h)
  · exact fun _ => h177
private def s181 : St := child s172 85 2
private def s182 : St := child s181 48 0
private def s183 : St := child s182 35 0
private theorem h183 : Dead s183 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s184 : St := child s182 35 1
private theorem h184 : Dead s184 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s185 : St := child s182 35 2
private theorem h185 : Dead s185 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h182 : Dead s182 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h183
  · exact fun _ => h184
  · exact fun _ => h185
private def s186 : St := child s181 48 2
private def s187 : St := child s186 35 0
private theorem h187 : Dead s187 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s188 : St := child s186 35 1
private theorem h188 : Dead s188 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s189 : St := child s186 35 2
private theorem h189 : Dead s189 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h186 : Dead s186 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h187
  · exact fun _ => h188
  · exact fun _ => h189
private theorem h181 : Dead s181 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun _ => h182
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s181 48 1 ≠ true)=true)) h)
  · exact fun _ => h186
private theorem h172 : Dead s172 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h173
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s172 85 1 ≠ true)=true)) h)
  · exact fun _ => h181
private def s190 : St := child s150 89 2
private def s191 : St := child s190 35 0
private def s192 : St := child s191 82 0
private theorem h192 : Dead s192 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s193 : St := child s191 82 1
private def s194 : St := child s193 92 0
private theorem h194 : Dead s194 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s195 : St := child s193 92 2
private theorem h195 : Dead s195 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h193 : Dead s193 := by
  apply splitAt (p:=92) (by decide +kernel)
  · exact fun _ => h194
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s193 92 1 ≠ true)=true)) h)
  · exact fun _ => h195
private def s196 : St := child s191 82 2
private def s197 : St := child s196 100 0
private theorem h197 : Dead s197 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s198 : St := child s196 100 1
private theorem h198 : Dead s198 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h196 : Dead s196 := by
  apply splitAt (p:=100) (by decide +kernel)
  · exact fun _ => h197
  · exact fun _ => h198
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s196 100 2 ≠ true)=true)) h)
private theorem h191 : Dead s191 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h192
  · exact fun _ => h193
  · exact fun _ => h196
private def s199 : St := child s190 35 1
private def s200 : St := child s199 102 0
private def s201 : St := child s200 82 0
private theorem h201 : Dead s201 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s202 : St := child s200 82 1
private theorem h202 : Dead s202 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s203 : St := child s200 82 2
private theorem h203 : Dead s203 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h200 : Dead s200 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h201
  · exact fun _ => h202
  · exact fun _ => h203
private def s204 : St := child s199 102 2
private def s205 : St := child s204 80 0
private theorem h205 : Dead s205 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s206 : St := child s204 80 1
private theorem h206 : Dead s206 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h204 : Dead s204 := by
  apply splitAt (p:=80) (by decide +kernel)
  · exact fun _ => h205
  · exact fun _ => h206
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s204 80 2 ≠ true)=true)) h)
private theorem h199 : Dead s199 := by
  apply splitAt (p:=102) (by decide +kernel)
  · exact fun _ => h200
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s199 102 1 ≠ true)=true)) h)
  · exact fun _ => h204
private def s207 : St := child s190 35 2
private def s208 : St := child s207 82 0
private theorem h208 : Dead s208 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s209 : St := child s207 82 1
private theorem h209 : Dead s209 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s210 : St := child s207 82 2
private theorem h210 : Dead s210 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h207 : Dead s207 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h208
  · exact fun _ => h209
  · exact fun _ => h210
private theorem h190 : Dead s190 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h191
  · exact fun _ => h199
  · exact fun _ => h207
private theorem h150 : Dead s150 := by
  apply splitAt (p:=89) (by decide +kernel)
  · exact fun _ => h151
  · exact fun _ => h172
  · exact fun _ => h190
private def s211 : St := child s95 97 2
private def s212 : St := child s211 89 0
private def s213 : St := child s212 35 0
private def s214 : St := child s213 82 0
private theorem h214 : Dead s214 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s215 : St := child s213 82 1
private def s216 : St := child s215 73 0
private theorem h216 : Dead s216 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s217 : St := child s215 73 1
private theorem h217 : Dead s217 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s218 : St := child s215 73 2
private theorem h218 : Dead s218 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h215 : Dead s215 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h216
  · exact fun _ => h217
  · exact fun _ => h218
private def s219 : St := child s213 82 2
private theorem h219 : Dead s219 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h213 : Dead s213 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h214
  · exact fun _ => h215
  · exact fun _ => h219
private def s220 : St := child s212 35 1
private def s221 : St := child s220 82 0
private theorem h221 : Dead s221 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s222 : St := child s220 82 1
private theorem h222 : Dead s222 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s223 : St := child s220 82 2
private theorem h223 : Dead s223 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h220 : Dead s220 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h221
  · exact fun _ => h222
  · exact fun _ => h223
private def s224 : St := child s212 35 2
private def s225 : St := child s224 82 0
private theorem h225 : Dead s225 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s226 : St := child s224 82 1
private theorem h226 : Dead s226 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s227 : St := child s224 82 2
private theorem h227 : Dead s227 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h224 : Dead s224 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h225
  · exact fun _ => h226
  · exact fun _ => h227
private theorem h212 : Dead s212 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h213
  · exact fun _ => h220
  · exact fun _ => h224
private def s228 : St := child s211 89 1
private def s229 : St := child s228 35 0
private def s230 : St := child s229 82 0
private theorem h230 : Dead s230 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s231 : St := child s229 82 1
private theorem h231 : Dead s231 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s232 : St := child s229 82 2
private theorem h232 : Dead s232 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h229 : Dead s229 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h230
  · exact fun _ => h231
  · exact fun _ => h232
private def s233 : St := child s228 35 1
private def s234 : St := child s233 110 0
private theorem h234 : Dead s234 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s235 : St := child s233 110 2
private def s236 : St := child s235 64 0
private theorem h236 : Dead s236 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s237 : St := child s235 64 1
private theorem h237 : Dead s237 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h235 : Dead s235 := by
  apply splitAt (p:=64) (by decide +kernel)
  · exact fun _ => h236
  · exact fun _ => h237
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s235 64 2 ≠ true)=true)) h)
private theorem h233 : Dead s233 := by
  apply splitAt (p:=110) (by decide +kernel)
  · exact fun _ => h234
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s233 110 1 ≠ true)=true)) h)
  · exact fun _ => h235
private def s238 : St := child s228 35 2
private def s239 : St := child s238 82 0
private def s240 : St := child s239 73 0
private theorem h240 : Dead s240 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s241 : St := child s239 73 1
private theorem h241 : Dead s241 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s242 : St := child s239 73 2
private theorem h242 : Dead s242 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h239 : Dead s239 := by
  apply splitAt (p:=73) (by decide +kernel)
  · exact fun _ => h240
  · exact fun _ => h241
  · exact fun _ => h242
private def s243 : St := child s238 82 1
private theorem h243 : Dead s243 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s244 : St := child s238 82 2
private theorem h244 : Dead s244 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h238 : Dead s238 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h239
  · exact fun _ => h243
  · exact fun _ => h244
private theorem h228 : Dead s228 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h229
  · exact fun _ => h233
  · exact fun _ => h238
private def s245 : St := child s211 89 2
private def s246 : St := child s245 85 0
private def s247 : St := child s246 35 0
private def s248 : St := child s247 82 0
private theorem h248 : Dead s248 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s249 : St := child s247 82 1
private theorem h249 : Dead s249 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s250 : St := child s247 82 2
private theorem h250 : Dead s250 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h247 : Dead s247 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h248
  · exact fun _ => h249
  · exact fun _ => h250
private def s251 : St := child s246 35 1
private def s252 : St := child s251 82 0
private theorem h252 : Dead s252 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s253 : St := child s251 82 1
private theorem h253 : Dead s253 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s254 : St := child s251 82 2
private theorem h254 : Dead s254 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h251 : Dead s251 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h252
  · exact fun _ => h253
  · exact fun _ => h254
private def s255 : St := child s246 35 2
private def s256 : St := child s255 50 0
private theorem h256 : Dead s256 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s257 : St := child s255 50 1
private theorem h257 : Dead s257 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h255 : Dead s255 := by
  apply splitAt (p:=50) (by decide +kernel)
  · exact fun _ => h256
  · exact fun _ => h257
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s255 50 2 ≠ true)=true)) h)
private theorem h246 : Dead s246 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h247
  · exact fun _ => h251
  · exact fun _ => h255
private def s258 : St := child s245 85 1
private def s259 : St := child s258 35 0
private def s260 : St := child s259 82 0
private theorem h260 : Dead s260 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s261 : St := child s259 82 1
private theorem h261 : Dead s261 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s262 : St := child s259 82 2
private theorem h262 : Dead s262 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h259 : Dead s259 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h260
  · exact fun _ => h261
  · exact fun _ => h262
private def s263 : St := child s258 35 1
private def s264 : St := child s263 114 0
private theorem h264 : Dead s264 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s265 : St := child s263 114 2
private theorem h265 : Dead s265 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h263 : Dead s263 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h264
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s263 114 1 ≠ true)=true)) h)
  · exact fun _ => h265
private def s266 : St := child s258 35 2
private theorem h266 : Dead s266 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h258 : Dead s258 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h259
  · exact fun _ => h263
  · exact fun _ => h266
private theorem h245 : Dead s245 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun _ => h246
  · exact fun _ => h258
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s245 85 2 ≠ true)=true)) h)
private theorem h211 : Dead s211 := by
  apply splitAt (p:=89) (by decide +kernel)
  · exact fun _ => h212
  · exact fun _ => h228
  · exact fun _ => h245
private theorem h95 : Dead s95 := by
  apply splitAt (p:=97) (by decide +kernel)
  · exact fun _ => h96
  · exact fun _ => h150
  · exact fun _ => h211
private theorem h1 : Dead s1 := by
  apply splitAt (p:=37) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h95
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 37 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 25 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 25 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 271 3 := KBand271Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand271Leaf271

namespace KBand271Leaf277
open KBand271Aux KBand271AuxP
private def priority : List Nat := [25,38,99,91,36,32,84,74,114,41,97,101,87,21,3]
private def small : Nat := 0x1ffffffffffffffffffffffffffffe
private def pool : Nat := 0x1ffffffffffffffffffffffffffffffffff800001ffffffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^277,2^277,2^277⟩
private def s1 : St := child s0 25 0
private def s2 : St := child s1 38 0
private def s3 : St := child s2 99 0
private def s4 : St := child s3 115 1
private def s5 : St := child s4 91 0
private def s6 : St := child s5 87 1
private theorem h6 : Dead s6 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s5 87 2
private theorem h7 : Dead s7 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=87) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 87 0 ≠ true)=true)) h)
  · exact fun _ => h6
  · exact fun _ => h7
private def s8 : St := child s4 91 1
private def s9 : St := child s8 71 0
private theorem h9 : Dead s9 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 71 2
private def s11 : St := child s10 36 0
private theorem h11 : Dead s11 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s12 : St := child s10 36 1
private theorem h12 : Dead s12 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s13 : St := child s10 36 2
private theorem h13 : Dead s13 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h10 : Dead s10 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h11
  · exact fun _ => h12
  · exact fun _ => h13
private theorem h8 : Dead s8 := by
  apply splitAt (p:=71) (by decide +kernel)
  · exact fun _ => h9
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s8 71 1 ≠ true)=true)) h)
  · exact fun _ => h10
private def s14 : St := child s4 91 2
private def s15 : St := child s14 36 0
private def s16 : St := child s15 104 1
private theorem h16 : Dead s16 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s15 104 2
private theorem h17 : Dead s17 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h15 : Dead s15 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s15 104 0 ≠ true)=true)) h)
  · exact fun _ => h16
  · exact fun _ => h17
private def s18 : St := child s14 36 1
private def s19 : St := child s18 32 0
private theorem h19 : Dead s19 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s20 : St := child s18 32 1
private theorem h20 : Dead s20 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s21 : St := child s18 32 2
private theorem h21 : Dead s21 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h18 : Dead s18 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h19
  · exact fun _ => h20
  · exact fun _ => h21
private def s22 : St := child s14 36 2
private def s23 : St := child s22 32 0
private theorem h23 : Dead s23 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s22 32 1
private theorem h24 : Dead s24 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s25 : St := child s22 32 2
private theorem h25 : Dead s25 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h24
  · exact fun _ => h25
private theorem h14 : Dead s14 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h15
  · exact fun _ => h18
  · exact fun _ => h22
private theorem h4 : Dead s4 := by
  apply splitAt (p:=91) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h8
  · exact fun _ => h14
private theorem h3 : Dead s3 := by
  apply splitAt (p:=115) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 115 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 115 2 ≠ true)=true)) h)
private def s26 : St := child s2 99 1
private def s27 : St := child s26 91 0
private def s28 : St := child s27 36 0
private def s29 : St := child s28 178 2
private def s30 : St := child s29 112 1
private theorem h30 : Dead s30 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s31 : St := child s29 112 2
private theorem h31 : Dead s31 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h29 : Dead s29 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s29 112 0 ≠ true)=true)) h)
  · exact fun _ => h30
  · exact fun _ => h31
private theorem h28 : Dead s28 := by
  apply splitAt (p:=178) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s28 178 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s28 178 1 ≠ true)=true)) h)
  · exact fun _ => h29
private def s32 : St := child s27 36 1
private def s33 : St := child s32 32 0
private theorem h33 : Dead s33 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s34 : St := child s32 32 1
private theorem h34 : Dead s34 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s35 : St := child s32 32 2
private theorem h35 : Dead s35 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h32 : Dead s32 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h34
  · exact fun _ => h35
private def s36 : St := child s27 36 2
private def s37 : St := child s36 32 0
private theorem h37 : Dead s37 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s36 32 1
private theorem h38 : Dead s38 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s39 : St := child s36 32 2
private theorem h39 : Dead s39 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private theorem h27 : Dead s27 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h32
  · exact fun _ => h36
private def s40 : St := child s26 91 1
private def s41 : St := child s40 87 0
private def s42 : St := child s41 36 0
private theorem h42 : Dead s42 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s41 36 1
private theorem h43 : Dead s43 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s44 : St := child s41 36 2
private def s45 : St := child s44 32 0
private theorem h45 : Dead s45 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s46 : St := child s44 32 1
private theorem h46 : Dead s46 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s47 : St := child s44 32 2
private theorem h47 : Dead s47 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h44 : Dead s44 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h45
  · exact fun _ => h46
  · exact fun _ => h47
private theorem h41 : Dead s41 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h43
  · exact fun _ => h44
private def s48 : St := child s40 87 2
private def s49 : St := child s48 36 0
private def s50 : St := child s49 178 2
private def s51 : St := child s50 12 0
private def s52 : St := child s51 32 0
private theorem h52 : Dead s52 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s53 : St := child s51 32 1
private theorem h53 : Dead s53 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private def s54 : St := child s51 32 2
private theorem h54 : Dead s54 := checked3 (fuel:=246) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h51 : Dead s51 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h52
  · exact fun _ => h53
  · exact fun _ => h54
private def s55 : St := child s50 12 1
private theorem h55 : Dead s55 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h50 : Dead s50 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h55
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s50 12 2 ≠ true)=true)) h)
private theorem h49 : Dead s49 := by
  apply splitAt (p:=178) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s49 178 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s49 178 1 ≠ true)=true)) h)
  · exact fun _ => h50
private def s56 : St := child s48 36 1
private def s57 : St := child s56 51 0
private theorem h57 : Dead s57 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s58 : St := child s56 51 2
private theorem h58 : Dead s58 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h56 : Dead s56 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun _ => h57
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s56 51 1 ≠ true)=true)) h)
  · exact fun _ => h58
private def s59 : St := child s48 36 2
private def s60 : St := child s59 32 0
private theorem h60 : Dead s60 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s59 32 1
private theorem h61 : Dead s61 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s62 : St := child s59 32 2
private theorem h62 : Dead s62 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h59 : Dead s59 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h61
  · exact fun _ => h62
private theorem h48 : Dead s48 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h49
  · exact fun _ => h56
  · exact fun _ => h59
private theorem h40 : Dead s40 := by
  apply splitAt (p:=87) (by decide +kernel)
  · exact fun _ => h41
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s40 87 1 ≠ true)=true)) h)
  · exact fun _ => h48
private def s63 : St := child s26 91 2
private def s64 : St := child s63 36 0
private def s65 : St := child s64 178 2
private def s66 : St := child s65 8 0
private def s67 : St := child s66 32 0
private theorem h67 : Dead s67 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s68 : St := child s66 32 1
private theorem h68 : Dead s68 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s69 : St := child s66 32 2
private theorem h69 : Dead s69 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h66 : Dead s66 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h68
  · exact fun _ => h69
private def s70 : St := child s65 8 1
private def s71 : St := child s70 32 0
private theorem h71 : Dead s71 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s72 : St := child s70 32 1
private theorem h72 : Dead s72 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private def s73 : St := child s70 32 2
private theorem h73 : Dead s73 := checked3 (fuel:=247) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h70 : Dead s70 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h71
  · exact fun _ => h72
  · exact fun _ => h73
private theorem h65 : Dead s65 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h66
  · exact fun _ => h70
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s65 8 2 ≠ true)=true)) h)
private theorem h64 : Dead s64 := by
  apply splitAt (p:=178) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s64 178 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s64 178 1 ≠ true)=true)) h)
  · exact fun _ => h65
private def s74 : St := child s63 36 1
private def s75 : St := child s74 32 0
private def s76 : St := child s75 84 0
private theorem h76 : Dead s76 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s75 84 1
private theorem h77 : Dead s77 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s75 84 2
private theorem h78 : Dead s78 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h75 : Dead s75 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private def s79 : St := child s74 32 1
private theorem h79 : Dead s79 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s80 : St := child s74 32 2
private def s81 : St := child s80 84 0
private theorem h81 : Dead s81 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s82 : St := child s80 84 1
private theorem h82 : Dead s82 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s83 : St := child s80 84 2
private theorem h83 : Dead s83 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h80 : Dead s80 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h81
  · exact fun _ => h82
  · exact fun _ => h83
private theorem h74 : Dead s74 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h75
  · exact fun _ => h79
  · exact fun _ => h80
private def s84 : St := child s63 36 2
private def s85 : St := child s84 32 0
private def s86 : St := child s85 84 0
private theorem h86 : Dead s86 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s87 : St := child s85 84 1
private theorem h87 : Dead s87 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s88 : St := child s85 84 2
private theorem h88 : Dead s88 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h85 : Dead s85 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h86
  · exact fun _ => h87
  · exact fun _ => h88
private def s89 : St := child s84 32 1
private theorem h89 : Dead s89 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s90 : St := child s84 32 2
private def s91 : St := child s90 84 0
private theorem h91 : Dead s91 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s92 : St := child s90 84 1
private theorem h92 : Dead s92 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s93 : St := child s90 84 2
private theorem h93 : Dead s93 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h90 : Dead s90 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h91
  · exact fun _ => h92
  · exact fun _ => h93
private theorem h84 : Dead s84 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h85
  · exact fun _ => h89
  · exact fun _ => h90
private theorem h63 : Dead s63 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h64
  · exact fun _ => h74
  · exact fun _ => h84
private theorem h26 : Dead s26 := by
  apply splitAt (p:=91) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h40
  · exact fun _ => h63
private theorem h2 : Dead s2 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h26
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 99 2 ≠ true)=true)) h)
private def s94 : St := child s1 38 1
private def s95 : St := child s94 99 0
private def s96 : St := child s95 91 0
private def s97 : St := child s96 87 1
private def s98 : St := child s97 62 1
private def s99 : St := child s98 90 0
private theorem h99 : Dead s99 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s100 : St := child s98 90 2
private theorem h100 : Dead s100 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h98 : Dead s98 := by
  apply splitAt (p:=90) (by decide +kernel)
  · exact fun _ => h99
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s98 90 1 ≠ true)=true)) h)
  · exact fun _ => h100
private def s101 : St := child s97 62 2
private def s102 : St := child s101 36 0
private theorem h102 : Dead s102 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s103 : St := child s101 36 1
private theorem h103 : Dead s103 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s104 : St := child s101 36 2
private theorem h104 : Dead s104 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h101 : Dead s101 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h102
  · exact fun _ => h103
  · exact fun _ => h104
private theorem h97 : Dead s97 := by
  apply splitAt (p:=62) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s97 62 0 ≠ true)=true)) h)
  · exact fun _ => h98
  · exact fun _ => h101
private def s105 : St := child s96 87 2
private def s106 : St := child s105 62 1
private def s107 : St := child s106 36 0
private theorem h107 : Dead s107 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s108 : St := child s106 36 1
private theorem h108 : Dead s108 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s109 : St := child s106 36 2
private theorem h109 : Dead s109 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h106 : Dead s106 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h107
  · exact fun _ => h108
  · exact fun _ => h109
private def s110 : St := child s105 62 2
private def s111 : St := child s110 36 0
private theorem h111 : Dead s111 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s112 : St := child s110 36 1
private theorem h112 : Dead s112 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s113 : St := child s110 36 2
private theorem h113 : Dead s113 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h110 : Dead s110 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h111
  · exact fun _ => h112
  · exact fun _ => h113
private theorem h105 : Dead s105 := by
  apply splitAt (p:=62) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s105 62 0 ≠ true)=true)) h)
  · exact fun _ => h106
  · exact fun _ => h110
private theorem h96 : Dead s96 := by
  apply splitAt (p:=87) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s96 87 0 ≠ true)=true)) h)
  · exact fun _ => h97
  · exact fun _ => h105
private def s114 : St := child s95 91 1
private def s115 : St := child s114 36 0
private def s116 : St := child s115 32 0
private theorem h116 : Dead s116 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s117 : St := child s115 32 1
private theorem h117 : Dead s117 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s118 : St := child s115 32 2
private def s119 : St := child s118 84 0
private theorem h119 : Dead s119 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s120 : St := child s118 84 1
private theorem h120 : Dead s120 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s121 : St := child s118 84 2
private theorem h121 : Dead s121 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h118 : Dead s118 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h120
  · exact fun _ => h121
private theorem h115 : Dead s115 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h116
  · exact fun _ => h117
  · exact fun _ => h118
private def s122 : St := child s114 36 1
private def s123 : St := child s122 112 0
private theorem h123 : Dead s123 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s124 : St := child s122 112 2
private def s125 : St := child s124 32 0
private theorem h125 : Dead s125 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s126 : St := child s124 32 1
private theorem h126 : Dead s126 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s127 : St := child s124 32 2
private theorem h127 : Dead s127 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h124 : Dead s124 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h125
  · exact fun _ => h126
  · exact fun _ => h127
private theorem h122 : Dead s122 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun _ => h123
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s122 112 1 ≠ true)=true)) h)
  · exact fun _ => h124
private def s128 : St := child s114 36 2
private def s129 : St := child s128 32 0
private def s130 : St := child s129 84 0
private theorem h130 : Dead s130 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s131 : St := child s129 84 1
private theorem h131 : Dead s131 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s132 : St := child s129 84 2
private theorem h132 : Dead s132 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h129 : Dead s129 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h130
  · exact fun _ => h131
  · exact fun _ => h132
private def s133 : St := child s128 32 1
private theorem h133 : Dead s133 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s134 : St := child s128 32 2
private def s135 : St := child s134 84 0
private theorem h135 : Dead s135 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s136 : St := child s134 84 1
private theorem h136 : Dead s136 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s137 : St := child s134 84 2
private theorem h137 : Dead s137 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h134 : Dead s134 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h135
  · exact fun _ => h136
  · exact fun _ => h137
private theorem h128 : Dead s128 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h129
  · exact fun _ => h133
  · exact fun _ => h134
private theorem h114 : Dead s114 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h115
  · exact fun _ => h122
  · exact fun _ => h128
private def s138 : St := child s95 91 2
private def s139 : St := child s138 36 0
private def s140 : St := child s139 32 0
private theorem h140 : Dead s140 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s141 : St := child s139 32 1
private def s142 : St := child s141 84 0
private theorem h142 : Dead s142 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s143 : St := child s141 84 1
private theorem h143 : Dead s143 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s144 : St := child s141 84 2
private theorem h144 : Dead s144 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h141 : Dead s141 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h142
  · exact fun _ => h143
  · exact fun _ => h144
private def s145 : St := child s139 32 2
private theorem h145 : Dead s145 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h139 : Dead s139 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h140
  · exact fun _ => h141
  · exact fun _ => h145
private def s146 : St := child s138 36 1
private def s147 : St := child s146 32 0
private def s148 : St := child s147 84 0
private theorem h148 : Dead s148 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s149 : St := child s147 84 1
private theorem h149 : Dead s149 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s150 : St := child s147 84 2
private theorem h150 : Dead s150 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h147 : Dead s147 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h148
  · exact fun _ => h149
  · exact fun _ => h150
private def s151 : St := child s146 32 1
private def s152 : St := child s151 84 0
private theorem h152 : Dead s152 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s153 : St := child s151 84 1
private theorem h153 : Dead s153 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s154 : St := child s151 84 2
private theorem h154 : Dead s154 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h151 : Dead s151 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h152
  · exact fun _ => h153
  · exact fun _ => h154
private def s155 : St := child s146 32 2
private def s156 : St := child s155 84 0
private theorem h156 : Dead s156 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s157 : St := child s155 84 1
private theorem h157 : Dead s157 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s158 : St := child s155 84 2
private theorem h158 : Dead s158 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h155 : Dead s155 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h156
  · exact fun _ => h157
  · exact fun _ => h158
private theorem h146 : Dead s146 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h147
  · exact fun _ => h151
  · exact fun _ => h155
private def s159 : St := child s138 36 2
private def s160 : St := child s159 32 0
private def s161 : St := child s160 84 0
private theorem h161 : Dead s161 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s162 : St := child s160 84 1
private theorem h162 : Dead s162 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s163 : St := child s160 84 2
private theorem h163 : Dead s163 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h160 : Dead s160 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h161
  · exact fun _ => h162
  · exact fun _ => h163
private def s164 : St := child s159 32 1
private theorem h164 : Dead s164 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s165 : St := child s159 32 2
private theorem h165 : Dead s165 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h159 : Dead s159 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h160
  · exact fun _ => h164
  · exact fun _ => h165
private theorem h138 : Dead s138 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h139
  · exact fun _ => h146
  · exact fun _ => h159
private theorem h95 : Dead s95 := by
  apply splitAt (p:=91) (by decide +kernel)
  · exact fun _ => h96
  · exact fun _ => h114
  · exact fun _ => h138
private def s166 : St := child s94 99 1
private def s167 : St := child s166 91 0
private def s168 : St := child s167 36 0
private def s169 : St := child s168 32 0
private theorem h169 : Dead s169 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s170 : St := child s168 32 1
private theorem h170 : Dead s170 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s171 : St := child s168 32 2
private theorem h171 : Dead s171 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h168 : Dead s168 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h169
  · exact fun _ => h170
  · exact fun _ => h171
private def s172 : St := child s167 36 1
private def s173 : St := child s172 104 0
private theorem h173 : Dead s173 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s174 : St := child s172 104 2
private def s175 : St := child s174 32 0
private theorem h175 : Dead s175 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s176 : St := child s174 32 1
private theorem h176 : Dead s176 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s177 : St := child s174 32 2
private theorem h177 : Dead s177 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h174 : Dead s174 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h175
  · exact fun _ => h176
  · exact fun _ => h177
private theorem h172 : Dead s172 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h173
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s172 104 1 ≠ true)=true)) h)
  · exact fun _ => h174
private def s178 : St := child s167 36 2
private def s179 : St := child s178 32 0
private def s180 : St := child s179 84 0
private theorem h180 : Dead s180 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s181 : St := child s179 84 1
private theorem h181 : Dead s181 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s182 : St := child s179 84 2
private theorem h182 : Dead s182 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h179 : Dead s179 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h180
  · exact fun _ => h181
  · exact fun _ => h182
private def s183 : St := child s178 32 1
private theorem h183 : Dead s183 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s184 : St := child s178 32 2
private theorem h184 : Dead s184 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h178 : Dead s178 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h179
  · exact fun _ => h183
  · exact fun _ => h184
private theorem h167 : Dead s167 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h168
  · exact fun _ => h172
  · exact fun _ => h178
private def s185 : St := child s166 91 1
private def s186 : St := child s185 87 0
private def s187 : St := child s186 49 0
private def s188 : St := child s187 116 1
private theorem h188 : Dead s188 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s189 : St := child s187 116 2
private theorem h189 : Dead s189 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h187 : Dead s187 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s187 116 0 ≠ true)=true)) h)
  · exact fun _ => h188
  · exact fun _ => h189
private def s190 : St := child s186 49 2
private def s191 : St := child s190 36 0
private theorem h191 : Dead s191 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s192 : St := child s190 36 1
private theorem h192 : Dead s192 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s193 : St := child s190 36 2
private theorem h193 : Dead s193 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h190 : Dead s190 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h191
  · exact fun _ => h192
  · exact fun _ => h193
private theorem h186 : Dead s186 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h187
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s186 49 1 ≠ true)=true)) h)
  · exact fun _ => h190
private def s194 : St := child s185 87 2
private def s195 : St := child s194 49 0
private def s196 : St := child s195 36 0
private theorem h196 : Dead s196 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s197 : St := child s195 36 1
private theorem h197 : Dead s197 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s198 : St := child s195 36 2
private theorem h198 : Dead s198 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h195 : Dead s195 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h196
  · exact fun _ => h197
  · exact fun _ => h198
private def s199 : St := child s194 49 2
private def s200 : St := child s199 36 0
private theorem h200 : Dead s200 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s201 : St := child s199 36 1
private theorem h201 : Dead s201 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s202 : St := child s199 36 2
private theorem h202 : Dead s202 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h199 : Dead s199 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h200
  · exact fun _ => h201
  · exact fun _ => h202
private theorem h194 : Dead s194 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h195
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s194 49 1 ≠ true)=true)) h)
  · exact fun _ => h199
private theorem h185 : Dead s185 := by
  apply splitAt (p:=87) (by decide +kernel)
  · exact fun _ => h186
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s185 87 1 ≠ true)=true)) h)
  · exact fun _ => h194
private def s203 : St := child s166 91 2
private def s204 : St := child s203 36 0
private def s205 : St := child s204 32 0
private def s206 : St := child s205 84 0
private theorem h206 : Dead s206 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s207 : St := child s205 84 1
private theorem h207 : Dead s207 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s208 : St := child s205 84 2
private theorem h208 : Dead s208 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h205 : Dead s205 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h206
  · exact fun _ => h207
  · exact fun _ => h208
private def s209 : St := child s204 32 1
private theorem h209 : Dead s209 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s210 : St := child s204 32 2
private def s211 : St := child s210 84 0
private theorem h211 : Dead s211 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s212 : St := child s210 84 1
private theorem h212 : Dead s212 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s213 : St := child s210 84 2
private theorem h213 : Dead s213 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h210 : Dead s210 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h211
  · exact fun _ => h212
  · exact fun _ => h213
private theorem h204 : Dead s204 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h205
  · exact fun _ => h209
  · exact fun _ => h210
private def s214 : St := child s203 36 1
private def s215 : St := child s214 104 0
private def s216 : St := child s215 32 0
private theorem h216 : Dead s216 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s217 : St := child s215 32 1
private theorem h217 : Dead s217 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s218 : St := child s215 32 2
private theorem h218 : Dead s218 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h215 : Dead s215 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h216
  · exact fun _ => h217
  · exact fun _ => h218
private def s219 : St := child s214 104 2
private def s220 : St := child s219 82 0
private theorem h220 : Dead s220 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s221 : St := child s219 82 1
private theorem h221 : Dead s221 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h219 : Dead s219 := by
  apply splitAt (p:=82) (by decide +kernel)
  · exact fun _ => h220
  · exact fun _ => h221
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s219 82 2 ≠ true)=true)) h)
private theorem h214 : Dead s214 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h215
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s214 104 1 ≠ true)=true)) h)
  · exact fun _ => h219
private def s222 : St := child s203 36 2
private def s223 : St := child s222 32 0
private def s224 : St := child s223 84 0
private theorem h224 : Dead s224 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s225 : St := child s223 84 1
private theorem h225 : Dead s225 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s226 : St := child s223 84 2
private theorem h226 : Dead s226 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h223 : Dead s223 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h224
  · exact fun _ => h225
  · exact fun _ => h226
private def s227 : St := child s222 32 1
private theorem h227 : Dead s227 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s228 : St := child s222 32 2
private theorem h228 : Dead s228 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h222 : Dead s222 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h223
  · exact fun _ => h227
  · exact fun _ => h228
private theorem h203 : Dead s203 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h204
  · exact fun _ => h214
  · exact fun _ => h222
private theorem h166 : Dead s166 := by
  apply splitAt (p:=91) (by decide +kernel)
  · exact fun _ => h167
  · exact fun _ => h185
  · exact fun _ => h203
private def s229 : St := child s94 99 2
private def s230 : St := child s229 91 0
private def s231 : St := child s230 36 0
private def s232 : St := child s231 32 0
private theorem h232 : Dead s232 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s233 : St := child s231 32 1
private theorem h233 : Dead s233 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s234 : St := child s231 32 2
private theorem h234 : Dead s234 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h231 : Dead s231 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h232
  · exact fun _ => h233
  · exact fun _ => h234
private def s235 : St := child s230 36 1
private def s236 : St := child s235 32 0
private def s237 : St := child s236 84 0
private theorem h237 : Dead s237 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s238 : St := child s236 84 1
private theorem h238 : Dead s238 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s239 : St := child s236 84 2
private theorem h239 : Dead s239 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h236 : Dead s236 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h237
  · exact fun _ => h238
  · exact fun _ => h239
private def s240 : St := child s235 32 1
private def s241 : St := child s240 84 0
private theorem h241 : Dead s241 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s242 : St := child s240 84 1
private theorem h242 : Dead s242 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s243 : St := child s240 84 2
private theorem h243 : Dead s243 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h240 : Dead s240 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h241
  · exact fun _ => h242
  · exact fun _ => h243
private def s244 : St := child s235 32 2
private theorem h244 : Dead s244 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h235 : Dead s235 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h236
  · exact fun _ => h240
  · exact fun _ => h244
private def s245 : St := child s230 36 2
private def s246 : St := child s245 32 0
private def s247 : St := child s246 84 0
private theorem h247 : Dead s247 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s248 : St := child s246 84 1
private theorem h248 : Dead s248 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s249 : St := child s246 84 2
private theorem h249 : Dead s249 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h246 : Dead s246 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h247
  · exact fun _ => h248
  · exact fun _ => h249
private def s250 : St := child s245 32 1
private def s251 : St := child s250 84 0
private theorem h251 : Dead s251 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s252 : St := child s250 84 1
private theorem h252 : Dead s252 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s253 : St := child s250 84 2
private theorem h253 : Dead s253 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h250 : Dead s250 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h251
  · exact fun _ => h252
  · exact fun _ => h253
private def s254 : St := child s245 32 2
private theorem h254 : Dead s254 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h245 : Dead s245 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h246
  · exact fun _ => h250
  · exact fun _ => h254
private theorem h230 : Dead s230 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h231
  · exact fun _ => h235
  · exact fun _ => h245
private def s255 : St := child s229 91 1
private def s256 : St := child s255 36 0
private def s257 : St := child s256 32 0
private def s258 : St := child s257 84 0
private theorem h258 : Dead s258 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s259 : St := child s257 84 1
private theorem h259 : Dead s259 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s260 : St := child s257 84 2
private theorem h260 : Dead s260 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h257 : Dead s257 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h258
  · exact fun _ => h259
  · exact fun _ => h260
private def s261 : St := child s256 32 1
private theorem h261 : Dead s261 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s262 : St := child s256 32 2
private theorem h262 : Dead s262 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h256 : Dead s256 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h257
  · exact fun _ => h261
  · exact fun _ => h262
private def s263 : St := child s255 36 1
private def s264 : St := child s263 112 0
private theorem h264 : Dead s264 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s265 : St := child s263 112 2
private def s266 : St := child s265 66 0
private theorem h266 : Dead s266 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s267 : St := child s265 66 1
private theorem h267 : Dead s267 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h265 : Dead s265 := by
  apply splitAt (p:=66) (by decide +kernel)
  · exact fun _ => h266
  · exact fun _ => h267
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s265 66 2 ≠ true)=true)) h)
private theorem h263 : Dead s263 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun _ => h264
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s263 112 1 ≠ true)=true)) h)
  · exact fun _ => h265
private def s268 : St := child s255 36 2
private def s269 : St := child s268 32 0
private def s270 : St := child s269 84 0
private theorem h270 : Dead s270 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s271 : St := child s269 84 1
private theorem h271 : Dead s271 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s272 : St := child s269 84 2
private theorem h272 : Dead s272 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h269 : Dead s269 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun _ => h270
  · exact fun _ => h271
  · exact fun _ => h272
private def s273 : St := child s268 32 1
private theorem h273 : Dead s273 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private def s274 : St := child s268 32 2
private theorem h274 : Dead s274 := checked3 (fuel:=249) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h268 : Dead s268 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h269
  · exact fun _ => h273
  · exact fun _ => h274
private theorem h255 : Dead s255 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h256
  · exact fun _ => h263
  · exact fun _ => h268
private def s275 : St := child s229 91 2
private def s276 : St := child s275 87 0
private def s277 : St := child s276 36 0
private def s278 : St := child s277 32 0
private theorem h278 : Dead s278 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s279 : St := child s277 32 1
private theorem h279 : Dead s279 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s280 : St := child s277 32 2
private theorem h280 : Dead s280 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h277 : Dead s277 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h278
  · exact fun _ => h279
  · exact fun _ => h280
private def s281 : St := child s276 36 1
private def s282 : St := child s281 32 0
private theorem h282 : Dead s282 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s283 : St := child s281 32 1
private theorem h283 : Dead s283 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s284 : St := child s281 32 2
private theorem h284 : Dead s284 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h281 : Dead s281 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h282
  · exact fun _ => h283
  · exact fun _ => h284
private def s285 : St := child s276 36 2
private def s286 : St := child s285 51 0
private theorem h286 : Dead s286 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s287 : St := child s285 51 1
private theorem h287 : Dead s287 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h285 : Dead s285 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun _ => h286
  · exact fun _ => h287
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s285 51 2 ≠ true)=true)) h)
private theorem h276 : Dead s276 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h277
  · exact fun _ => h281
  · exact fun _ => h285
private def s288 : St := child s275 87 1
private def s289 : St := child s288 36 0
private def s290 : St := child s289 32 0
private theorem h290 : Dead s290 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s291 : St := child s289 32 1
private theorem h291 : Dead s291 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s292 : St := child s289 32 2
private theorem h292 : Dead s292 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h289 : Dead s289 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h290
  · exact fun _ => h291
  · exact fun _ => h292
private def s293 : St := child s288 36 1
private def s294 : St := child s293 116 0
private theorem h294 : Dead s294 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s295 : St := child s293 116 2
private theorem h295 : Dead s295 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h293 : Dead s293 := by
  apply splitAt (p:=116) (by decide +kernel)
  · exact fun _ => h294
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s293 116 1 ≠ true)=true)) h)
  · exact fun _ => h295
private def s296 : St := child s288 36 2
private def s297 : St := child s296 51 0
private theorem h297 : Dead s297 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private def s298 : St := child s296 51 1
private theorem h298 : Dead s298 := checked3 (fuel:=248) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h296 : Dead s296 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun _ => h297
  · exact fun _ => h298
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s296 51 2 ≠ true)=true)) h)
private theorem h288 : Dead s288 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun _ => h289
  · exact fun _ => h293
  · exact fun _ => h296
private theorem h275 : Dead s275 := by
  apply splitAt (p:=87) (by decide +kernel)
  · exact fun _ => h276
  · exact fun _ => h288
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s275 87 2 ≠ true)=true)) h)
private theorem h229 : Dead s229 := by
  apply splitAt (p:=91) (by decide +kernel)
  · exact fun _ => h230
  · exact fun _ => h255
  · exact fun _ => h275
private theorem h94 : Dead s94 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h95
  · exact fun _ => h166
  · exact fun _ => h229
private theorem h1 : Dead s1 := by
  apply splitAt (p:=38) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h94
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 38 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 25 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 25 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 277 3 := KBand271Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand271Leaf277

namespace KBand271Leaf281
open KBand271Aux KBand271AuxP
private def priority : List Nat := [57,107,49,65,19,78,114,93]
private def small : Nat := 0x3fffffffffffffffffffffffffffffe
private def pool : Nat := 0x1ffffffffffffffffffffffffffffffffffe00003fffffffffffffffffffffffffffffe
private def s0 : St := ⟨pool,2^281,2^281,2^281⟩
private def s1 : St := child s0 57 0
private def s2 : St := child s1 107 0
private def s3 : St := child s2 117 1
private def s4 : St := child s3 49 0
private def s5 : St := child s4 68 1
private def s6 : St := child s5 96 0
private def s7 : St := child s6 79 1
private theorem h7 : Dead s7 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s8 : St := child s6 79 2
private def s9 : St := child s8 78 1
private theorem h9 : Dead s9 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 78 2
private theorem h10 : Dead s10 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h8 : Dead s8 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s8 78 0 ≠ true)=true)) h)
  · exact fun _ => h9
  · exact fun _ => h10
private theorem h6 : Dead s6 := by
  apply splitAt (p:=79) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 79 0 ≠ true)=true)) h)
  · exact fun _ => h7
  · exact fun _ => h8
private def s11 : St := child s5 96 2
private def s12 : St := child s11 65 0
private theorem h12 : Dead s12 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s13 : St := child s11 65 1
private theorem h13 : Dead s13 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s11 65 2
private theorem h14 : Dead s14 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h11 : Dead s11 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ => h14
private theorem h5 : Dead s5 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h6
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 96 1 ≠ true)=true)) h)
  · exact fun _ => h11
private def s15 : St := child s4 68 2
private def s16 : St := child s15 65 0
private theorem h16 : Dead s16 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s15 65 1
private def s18 : St := child s17 99 0
private theorem h18 : Dead s18 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s19 : St := child s17 99 2
private theorem h19 : Dead s19 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h18
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s17 99 1 ≠ true)=true)) h)
  · exact fun _ => h19
private def s20 : St := child s15 65 2
private def s21 : St := child s20 19 0
private theorem h21 : Dead s21 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s22 : St := child s20 19 1
private theorem h22 : Dead s22 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s23 : St := child s20 19 2
private theorem h23 : Dead s23 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h20 : Dead s20 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
private theorem h15 : Dead s15 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h17
  · exact fun _ => h20
private theorem h4 : Dead s4 := by
  apply splitAt (p:=68) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 68 0 ≠ true)=true)) h)
  · exact fun _ => h5
  · exact fun _ => h15
private def s24 : St := child s3 49 1
private def s25 : St := child s24 115 0
private def s26 : St := child s25 109 1
private def s27 : St := child s26 59 1
private theorem h27 : Dead s27 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s28 : St := child s26 59 2
private theorem h28 : Dead s28 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h26 : Dead s26 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s26 59 0 ≠ true)=true)) h)
  · exact fun _ => h27
  · exact fun _ => h28
private def s29 : St := child s25 109 2
private def s30 : St := child s29 59 1
private def s31 : St := child s30 105 0
private theorem h31 : Dead s31 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private def s32 : St := child s30 105 2
private theorem h32 : Dead s32 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h30 : Dead s30 := by
  apply splitAt (p:=105) (by decide +kernel)
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s30 105 1 ≠ true)=true)) h)
  · exact fun _ => h32
private def s33 : St := child s29 59 2
private theorem h33 : Dead s33 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h29 : Dead s29 := by
  apply splitAt (p:=59) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s29 59 0 ≠ true)=true)) h)
  · exact fun _ => h30
  · exact fun _ => h33
private theorem h25 : Dead s25 := by
  apply splitAt (p:=109) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s25 109 0 ≠ true)=true)) h)
  · exact fun _ => h26
  · exact fun _ => h29
private def s34 : St := child s24 115 2
private def s35 : St := child s34 65 0
private theorem h35 : Dead s35 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s36 : St := child s34 65 1
private def s37 : St := child s36 99 0
private theorem h37 : Dead s37 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s36 99 2
private theorem h38 : Dead s38 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h37
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s36 99 1 ≠ true)=true)) h)
  · exact fun _ => h38
private def s39 : St := child s34 65 2
private theorem h39 : Dead s39 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h34 : Dead s34 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h36
  · exact fun _ => h39
private theorem h24 : Dead s24 := by
  apply splitAt (p:=115) (by decide +kernel)
  · exact fun _ => h25
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s24 115 1 ≠ true)=true)) h)
  · exact fun _ => h34
private def s40 : St := child s3 49 2
private def s41 : St := child s40 65 0
private def s42 : St := child s41 109 1
private def s43 : St := child s42 55 0
private theorem h43 : Dead s43 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s44 : St := child s42 55 2
private theorem h44 : Dead s44 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h42 : Dead s42 := by
  apply splitAt (p:=55) (by decide +kernel)
  · exact fun _ => h43
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s42 55 1 ≠ true)=true)) h)
  · exact fun _ => h44
private def s45 : St := child s41 109 2
private def s46 : St := child s45 52 1
private theorem h46 : Dead s46 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s47 : St := child s45 52 2
private theorem h47 : Dead s47 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h45 : Dead s45 := by
  apply splitAt (p:=52) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s45 52 0 ≠ true)=true)) h)
  · exact fun _ => h46
  · exact fun _ => h47
private theorem h41 : Dead s41 := by
  apply splitAt (p:=109) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s41 109 0 ≠ true)=true)) h)
  · exact fun _ => h42
  · exact fun _ => h45
private def s48 : St := child s40 65 1
private def s49 : St := child s48 99 0
private theorem h49 : Dead s49 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s50 : St := child s48 99 2
private def s51 : St := child s50 19 0
private theorem h51 : Dead s51 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s52 : St := child s50 19 1
private theorem h52 : Dead s52 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s53 : St := child s50 19 2
private theorem h53 : Dead s53 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h50 : Dead s50 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h53
private theorem h48 : Dead s48 := by
  apply splitAt (p:=99) (by decide +kernel)
  · exact fun _ => h49
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s48 99 1 ≠ true)=true)) h)
  · exact fun _ => h50
private def s54 : St := child s40 65 2
private def s55 : St := child s54 19 0
private def s56 : St := child s55 98 1
private theorem h56 : Dead s56 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s57 : St := child s55 98 2
private theorem h57 : Dead s57 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h55 : Dead s55 := by
  apply splitAt (p:=98) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s55 98 0 ≠ true)=true)) h)
  · exact fun _ => h56
  · exact fun _ => h57
private def s58 : St := child s54 19 1
private def s59 : St := child s58 78 0
private theorem h59 : Dead s59 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s60 : St := child s58 78 1
private theorem h60 : Dead s60 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s58 78 2
private theorem h61 : Dead s61 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h58 : Dead s58 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h60
  · exact fun _ => h61
private def s62 : St := child s54 19 2
private def s63 : St := child s62 78 0
private theorem h63 : Dead s63 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s62 78 1
private theorem h64 : Dead s64 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s65 : St := child s62 78 2
private theorem h65 : Dead s65 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h62 : Dead s62 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h63
  · exact fun _ => h64
  · exact fun _ => h65
private theorem h54 : Dead s54 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h55
  · exact fun _ => h58
  · exact fun _ => h62
private theorem h40 : Dead s40 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h48
  · exact fun _ => h54
private theorem h3 : Dead s3 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h24
  · exact fun _ => h40
private theorem h2 : Dead s2 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 117 0 ≠ true)=true)) h)
  · exact fun _ => h3
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 117 2 ≠ true)=true)) h)
private def s66 : St := child s1 107 1
private def s67 : St := child s66 49 0
private def s68 : St := child s67 65 0
private def s69 : St := child s68 110 1
private def s70 : St := child s69 64 0
private def s71 : St := child s70 111 1
private def s72 : St := child s71 103 1
private theorem h72 : Dead s72 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private def s73 : St := child s71 103 2
private theorem h73 : Dead s73 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h71 : Dead s71 := by
  apply splitAt (p:=103) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s71 103 0 ≠ true)=true)) h)
  · exact fun _ => h72
  · exact fun _ => h73
private def s74 : St := child s70 111 2
private theorem h74 : Dead s74 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h70 : Dead s70 := by
  apply splitAt (p:=111) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s70 111 0 ≠ true)=true)) h)
  · exact fun _ => h71
  · exact fun _ => h74
private def s75 : St := child s69 64 2
private def s76 : St := child s75 19 0
private theorem h76 : Dead s76 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s75 19 1
private theorem h77 : Dead s77 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s75 19 2
private theorem h78 : Dead s78 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h75 : Dead s75 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private theorem h69 : Dead s69 := by
  apply splitAt (p:=64) (by decide +kernel)
  · exact fun _ => h70
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s69 64 1 ≠ true)=true)) h)
  · exact fun _ => h75
private def s79 : St := child s68 110 2
private def s80 : St := child s79 19 0
private def s81 : St := child s80 91 1
private theorem h81 : Dead s81 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s82 : St := child s80 91 2
private theorem h82 : Dead s82 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h80 : Dead s80 := by
  apply splitAt (p:=91) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s80 91 0 ≠ true)=true)) h)
  · exact fun _ => h81
  · exact fun _ => h82
private def s83 : St := child s79 19 1
private def s84 : St := child s83 78 0
private theorem h84 : Dead s84 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s83 78 1
private theorem h85 : Dead s85 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s86 : St := child s83 78 2
private theorem h86 : Dead s86 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h83 : Dead s83 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h84
  · exact fun _ => h85
  · exact fun _ => h86
private def s87 : St := child s79 19 2
private def s88 : St := child s87 78 0
private theorem h88 : Dead s88 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s89 : St := child s87 78 1
private theorem h89 : Dead s89 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s90 : St := child s87 78 2
private theorem h90 : Dead s90 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h87 : Dead s87 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h88
  · exact fun _ => h89
  · exact fun _ => h90
private theorem h79 : Dead s79 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h80
  · exact fun _ => h83
  · exact fun _ => h87
private theorem h68 : Dead s68 := by
  apply splitAt (p:=110) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s68 110 0 ≠ true)=true)) h)
  · exact fun _ => h69
  · exact fun _ => h79
private def s91 : St := child s67 65 1
private def s92 : St := child s91 109 0
private def s93 : St := child s92 115 1
private def s94 : St := child s93 101 0
private def s95 : St := child s94 74 1
private theorem h95 : Dead s95 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private def s96 : St := child s94 74 2
private theorem h96 : Dead s96 := checked3 (fuel:=254) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h94 : Dead s94 := by
  apply splitAt (p:=74) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s94 74 0 ≠ true)=true)) h)
  · exact fun _ => h95
  · exact fun _ => h96
private def s97 : St := child s93 101 2
private theorem h97 : Dead s97 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h93 : Dead s93 := by
  apply splitAt (p:=101) (by decide +kernel)
  · exact fun _ => h94
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s93 101 1 ≠ true)=true)) h)
  · exact fun _ => h97
private def s98 : St := child s92 115 2
private def s99 : St := child s98 66 1
private theorem h99 : Dead s99 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s100 : St := child s98 66 2
private theorem h100 : Dead s100 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h98 : Dead s98 := by
  apply splitAt (p:=66) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s98 66 0 ≠ true)=true)) h)
  · exact fun _ => h99
  · exact fun _ => h100
private theorem h92 : Dead s92 := by
  apply splitAt (p:=115) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s92 115 0 ≠ true)=true)) h)
  · exact fun _ => h93
  · exact fun _ => h98
private def s101 : St := child s91 109 2
private def s102 : St := child s101 19 0
private def s103 : St := child s102 78 0
private theorem h103 : Dead s103 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s104 : St := child s102 78 1
private theorem h104 : Dead s104 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s105 : St := child s102 78 2
private theorem h105 : Dead s105 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h102 : Dead s102 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h103
  · exact fun _ => h104
  · exact fun _ => h105
private def s106 : St := child s101 19 1
private def s107 : St := child s106 90 0
private theorem h107 : Dead s107 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s108 : St := child s106 90 2
private theorem h108 : Dead s108 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h106 : Dead s106 := by
  apply splitAt (p:=90) (by decide +kernel)
  · exact fun _ => h107
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s106 90 1 ≠ true)=true)) h)
  · exact fun _ => h108
private def s109 : St := child s101 19 2
private def s110 : St := child s109 78 0
private theorem h110 : Dead s110 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s111 : St := child s109 78 1
private theorem h111 : Dead s111 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s112 : St := child s109 78 2
private theorem h112 : Dead s112 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h109 : Dead s109 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h110
  · exact fun _ => h111
  · exact fun _ => h112
private theorem h101 : Dead s101 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h102
  · exact fun _ => h106
  · exact fun _ => h109
private theorem h91 : Dead s91 := by
  apply splitAt (p:=109) (by decide +kernel)
  · exact fun _ => h92
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s91 109 1 ≠ true)=true)) h)
  · exact fun _ => h101
private def s113 : St := child s67 65 2
private def s114 : St := child s113 19 0
private def s115 : St := child s114 78 0
private def s116 : St := child s115 97 1
private theorem h116 : Dead s116 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s117 : St := child s115 97 2
private theorem h117 : Dead s117 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h115 : Dead s115 := by
  apply splitAt (p:=97) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s115 97 0 ≠ true)=true)) h)
  · exact fun _ => h116
  · exact fun _ => h117
private def s118 : St := child s114 78 1
private def s119 : St := child s118 96 0
private theorem h119 : Dead s119 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s120 : St := child s118 96 2
private theorem h120 : Dead s120 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h118 : Dead s118 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h119
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s118 96 1 ≠ true)=true)) h)
  · exact fun _ => h120
private def s121 : St := child s114 78 2
private def s122 : St := child s121 114 0
private theorem h122 : Dead s122 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s123 : St := child s121 114 1
private theorem h123 : Dead s123 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s124 : St := child s121 114 2
private theorem h124 : Dead s124 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h121 : Dead s121 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h122
  · exact fun _ => h123
  · exact fun _ => h124
private theorem h114 : Dead s114 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h115
  · exact fun _ => h118
  · exact fun _ => h121
private def s125 : St := child s113 19 1
private def s126 : St := child s125 78 0
private theorem h126 : Dead s126 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s127 : St := child s125 78 1
private def s128 : St := child s127 96 0
private theorem h128 : Dead s128 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s129 : St := child s127 96 2
private theorem h129 : Dead s129 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h127 : Dead s127 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h128
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s127 96 1 ≠ true)=true)) h)
  · exact fun _ => h129
private def s130 : St := child s125 78 2
private def s131 : St := child s130 114 0
private theorem h131 : Dead s131 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s132 : St := child s130 114 1
private theorem h132 : Dead s132 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s133 : St := child s130 114 2
private theorem h133 : Dead s133 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h130 : Dead s130 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h131
  · exact fun _ => h132
  · exact fun _ => h133
private theorem h125 : Dead s125 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h126
  · exact fun _ => h127
  · exact fun _ => h130
private def s134 : St := child s113 19 2
private def s135 : St := child s134 78 0
private def s136 : St := child s135 97 1
private theorem h136 : Dead s136 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s137 : St := child s135 97 2
private theorem h137 : Dead s137 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h135 : Dead s135 := by
  apply splitAt (p:=97) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s135 97 0 ≠ true)=true)) h)
  · exact fun _ => h136
  · exact fun _ => h137
private def s138 : St := child s134 78 1
private def s139 : St := child s138 96 0
private theorem h139 : Dead s139 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s140 : St := child s138 96 2
private theorem h140 : Dead s140 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h138 : Dead s138 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h139
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s138 96 1 ≠ true)=true)) h)
  · exact fun _ => h140
private def s141 : St := child s134 78 2
private def s142 : St := child s141 119 0
private theorem h142 : Dead s142 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s143 : St := child s141 119 1
private theorem h143 : Dead s143 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h141 : Dead s141 := by
  apply splitAt (p:=119) (by decide +kernel)
  · exact fun _ => h142
  · exact fun _ => h143
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s141 119 2 ≠ true)=true)) h)
private theorem h134 : Dead s134 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h135
  · exact fun _ => h138
  · exact fun _ => h141
private theorem h113 : Dead s113 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h114
  · exact fun _ => h125
  · exact fun _ => h134
private theorem h67 : Dead s67 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h68
  · exact fun _ => h91
  · exact fun _ => h113
private def s144 : St := child s66 49 1
private def s145 : St := child s144 65 0
private def s146 : St := child s145 19 0
private def s147 : St := child s146 78 0
private theorem h147 : Dead s147 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s148 : St := child s146 78 1
private theorem h148 : Dead s148 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s149 : St := child s146 78 2
private def s150 : St := child s149 114 0
private theorem h150 : Dead s150 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s151 : St := child s149 114 1
private theorem h151 : Dead s151 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s152 : St := child s149 114 2
private theorem h152 : Dead s152 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h149 : Dead s149 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h150
  · exact fun _ => h151
  · exact fun _ => h152
private theorem h146 : Dead s146 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h147
  · exact fun _ => h148
  · exact fun _ => h149
private def s153 : St := child s145 19 1
private def s154 : St := child s153 106 0
private theorem h154 : Dead s154 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s155 : St := child s153 106 2
private def s156 : St := child s155 78 0
private theorem h156 : Dead s156 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s157 : St := child s155 78 1
private theorem h157 : Dead s157 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s158 : St := child s155 78 2
private theorem h158 : Dead s158 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h155 : Dead s155 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h156
  · exact fun _ => h157
  · exact fun _ => h158
private theorem h153 : Dead s153 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h154
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s153 106 1 ≠ true)=true)) h)
  · exact fun _ => h155
private def s159 : St := child s145 19 2
private def s160 : St := child s159 78 0
private def s161 : St := child s160 81 1
private theorem h161 : Dead s161 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s162 : St := child s160 81 2
private theorem h162 : Dead s162 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h160 : Dead s160 := by
  apply splitAt (p:=81) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s160 81 0 ≠ true)=true)) h)
  · exact fun _ => h161
  · exact fun _ => h162
private def s163 : St := child s159 78 1
private theorem h163 : Dead s163 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s164 : St := child s159 78 2
private def s165 : St := child s164 114 0
private theorem h165 : Dead s165 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s166 : St := child s164 114 1
private theorem h166 : Dead s166 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s167 : St := child s164 114 2
private theorem h167 : Dead s167 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h164 : Dead s164 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h165
  · exact fun _ => h166
  · exact fun _ => h167
private theorem h159 : Dead s159 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h160
  · exact fun _ => h163
  · exact fun _ => h164
private theorem h145 : Dead s145 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h146
  · exact fun _ => h153
  · exact fun _ => h159
private def s168 : St := child s144 65 1
private def s169 : St := child s168 109 0
private def s170 : St := child s169 115 1
private def s171 : St := child s170 117 0
private theorem h171 : Dead s171 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s172 : St := child s170 117 2
private theorem h172 : Dead s172 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h170 : Dead s170 := by
  apply splitAt (p:=117) (by decide +kernel)
  · exact fun _ => h171
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s170 117 1 ≠ true)=true)) h)
  · exact fun _ => h172
private def s173 : St := child s169 115 2
private theorem h173 : Dead s173 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h169 : Dead s169 := by
  apply splitAt (p:=115) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s169 115 0 ≠ true)=true)) h)
  · exact fun _ => h170
  · exact fun _ => h173
private def s174 : St := child s168 109 2
private def s175 : St := child s174 60 0
private def s176 : St := child s175 19 0
private theorem h176 : Dead s176 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s177 : St := child s175 19 1
private theorem h177 : Dead s177 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s178 : St := child s175 19 2
private theorem h178 : Dead s178 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h175 : Dead s175 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h176
  · exact fun _ => h177
  · exact fun _ => h178
private def s179 : St := child s174 60 2
private def s180 : St := child s179 112 0
private theorem h180 : Dead s180 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s181 : St := child s179 112 1
private theorem h181 : Dead s181 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h179 : Dead s179 := by
  apply splitAt (p:=112) (by decide +kernel)
  · exact fun _ => h180
  · exact fun _ => h181
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s179 112 2 ≠ true)=true)) h)
private theorem h174 : Dead s174 := by
  apply splitAt (p:=60) (by decide +kernel)
  · exact fun _ => h175
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s174 60 1 ≠ true)=true)) h)
  · exact fun _ => h179
private theorem h168 : Dead s168 := by
  apply splitAt (p:=109) (by decide +kernel)
  · exact fun _ => h169
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s168 109 1 ≠ true)=true)) h)
  · exact fun _ => h174
private def s182 : St := child s144 65 2
private def s183 : St := child s182 19 0
private def s184 : St := child s183 78 0
private def s185 : St := child s184 114 0
private theorem h185 : Dead s185 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s186 : St := child s184 114 1
private theorem h186 : Dead s186 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s187 : St := child s184 114 2
private theorem h187 : Dead s187 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h184 : Dead s184 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h185
  · exact fun _ => h186
  · exact fun _ => h187
private def s188 : St := child s183 78 1
private def s189 : St := child s188 96 0
private theorem h189 : Dead s189 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s190 : St := child s188 96 2
private theorem h190 : Dead s190 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h188 : Dead s188 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h189
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s188 96 1 ≠ true)=true)) h)
  · exact fun _ => h190
private def s191 : St := child s183 78 2
private def s192 : St := child s191 114 0
private theorem h192 : Dead s192 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s193 : St := child s191 114 1
private theorem h193 : Dead s193 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s194 : St := child s191 114 2
private theorem h194 : Dead s194 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h191 : Dead s191 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h192
  · exact fun _ => h193
  · exact fun _ => h194
private theorem h183 : Dead s183 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h184
  · exact fun _ => h188
  · exact fun _ => h191
private def s195 : St := child s182 19 1
private def s196 : St := child s195 106 0
private theorem h196 : Dead s196 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s197 : St := child s195 106 2
private def s198 : St := child s197 110 0
private theorem h198 : Dead s198 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s199 : St := child s197 110 1
private theorem h199 : Dead s199 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h197 : Dead s197 := by
  apply splitAt (p:=110) (by decide +kernel)
  · exact fun _ => h198
  · exact fun _ => h199
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s197 110 2 ≠ true)=true)) h)
private theorem h195 : Dead s195 := by
  apply splitAt (p:=106) (by decide +kernel)
  · exact fun _ => h196
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s195 106 1 ≠ true)=true)) h)
  · exact fun _ => h197
private def s200 : St := child s182 19 2
private def s201 : St := child s200 78 0
private def s202 : St := child s201 114 0
private theorem h202 : Dead s202 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s203 : St := child s201 114 1
private theorem h203 : Dead s203 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s204 : St := child s201 114 2
private theorem h204 : Dead s204 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h201 : Dead s201 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h202
  · exact fun _ => h203
  · exact fun _ => h204
private def s205 : St := child s200 78 1
private def s206 : St := child s205 96 0
private theorem h206 : Dead s206 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s207 : St := child s205 96 2
private theorem h207 : Dead s207 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h205 : Dead s205 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h206
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s205 96 1 ≠ true)=true)) h)
  · exact fun _ => h207
private def s208 : St := child s200 78 2
private theorem h208 : Dead s208 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h200 : Dead s200 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h201
  · exact fun _ => h205
  · exact fun _ => h208
private theorem h182 : Dead s182 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h183
  · exact fun _ => h195
  · exact fun _ => h200
private theorem h144 : Dead s144 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h145
  · exact fun _ => h168
  · exact fun _ => h182
private def s209 : St := child s66 49 2
private def s210 : St := child s209 65 0
private def s211 : St := child s210 19 0
private def s212 : St := child s211 78 0
private theorem h212 : Dead s212 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s213 : St := child s211 78 1
private def s214 : St := child s213 96 0
private theorem h214 : Dead s214 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s215 : St := child s213 96 2
private theorem h215 : Dead s215 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h213 : Dead s213 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h214
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s213 96 1 ≠ true)=true)) h)
  · exact fun _ => h215
private def s216 : St := child s211 78 2
private def s217 : St := child s216 114 0
private theorem h217 : Dead s217 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s218 : St := child s216 114 1
private theorem h218 : Dead s218 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s219 : St := child s216 114 2
private theorem h219 : Dead s219 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h216 : Dead s216 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h217
  · exact fun _ => h218
  · exact fun _ => h219
private theorem h211 : Dead s211 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h212
  · exact fun _ => h213
  · exact fun _ => h216
private def s220 : St := child s210 19 1
private def s221 : St := child s220 78 0
private theorem h221 : Dead s221 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s222 : St := child s220 78 1
private theorem h222 : Dead s222 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s223 : St := child s220 78 2
private def s224 : St := child s223 114 0
private theorem h224 : Dead s224 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s225 : St := child s223 114 1
private theorem h225 : Dead s225 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s226 : St := child s223 114 2
private theorem h226 : Dead s226 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h223 : Dead s223 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h224
  · exact fun _ => h225
  · exact fun _ => h226
private theorem h220 : Dead s220 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h221
  · exact fun _ => h222
  · exact fun _ => h223
private def s227 : St := child s210 19 2
private def s228 : St := child s227 78 0
private def s229 : St := child s228 81 1
private theorem h229 : Dead s229 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s230 : St := child s228 81 2
private theorem h230 : Dead s230 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h228 : Dead s228 := by
  apply splitAt (p:=81) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s228 81 0 ≠ true)=true)) h)
  · exact fun _ => h229
  · exact fun _ => h230
private def s231 : St := child s227 78 1
private def s232 : St := child s231 96 0
private theorem h232 : Dead s232 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s233 : St := child s231 96 2
private theorem h233 : Dead s233 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h231 : Dead s231 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h232
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s231 96 1 ≠ true)=true)) h)
  · exact fun _ => h233
private def s234 : St := child s227 78 2
private def s235 : St := child s234 114 0
private theorem h235 : Dead s235 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s236 : St := child s234 114 1
private theorem h236 : Dead s236 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s237 : St := child s234 114 2
private theorem h237 : Dead s237 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h234 : Dead s234 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h235
  · exact fun _ => h236
  · exact fun _ => h237
private theorem h227 : Dead s227 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h228
  · exact fun _ => h231
  · exact fun _ => h234
private theorem h210 : Dead s210 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h211
  · exact fun _ => h220
  · exact fun _ => h227
private def s238 : St := child s209 65 1
private def s239 : St := child s238 109 0
private def s240 : St := child s239 115 1
private def s241 : St := child s240 101 0
private theorem h241 : Dead s241 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s242 : St := child s240 101 2
private theorem h242 : Dead s242 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h240 : Dead s240 := by
  apply splitAt (p:=101) (by decide +kernel)
  · exact fun _ => h241
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s240 101 1 ≠ true)=true)) h)
  · exact fun _ => h242
private def s243 : St := child s239 115 2
private theorem h243 : Dead s243 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h239 : Dead s239 := by
  apply splitAt (p:=115) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s239 115 0 ≠ true)=true)) h)
  · exact fun _ => h240
  · exact fun _ => h243
private def s244 : St := child s238 109 2
private def s245 : St := child s244 19 0
private def s246 : St := child s245 78 0
private theorem h246 : Dead s246 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s247 : St := child s245 78 1
private theorem h247 : Dead s247 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s248 : St := child s245 78 2
private theorem h248 : Dead s248 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h245 : Dead s245 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h246
  · exact fun _ => h247
  · exact fun _ => h248
private def s249 : St := child s244 19 1
private theorem h249 : Dead s249 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s250 : St := child s244 19 2
private def s251 : St := child s250 104 0
private theorem h251 : Dead s251 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s252 : St := child s250 104 1
private theorem h252 : Dead s252 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h250 : Dead s250 := by
  apply splitAt (p:=104) (by decide +kernel)
  · exact fun _ => h251
  · exact fun _ => h252
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s250 104 2 ≠ true)=true)) h)
private theorem h244 : Dead s244 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h245
  · exact fun _ => h249
  · exact fun _ => h250
private theorem h238 : Dead s238 := by
  apply splitAt (p:=109) (by decide +kernel)
  · exact fun _ => h239
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s238 109 1 ≠ true)=true)) h)
  · exact fun _ => h244
private def s253 : St := child s209 65 2
private def s254 : St := child s253 19 0
private def s255 : St := child s254 78 0
private def s256 : St := child s255 114 0
private theorem h256 : Dead s256 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s257 : St := child s255 114 1
private theorem h257 : Dead s257 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s258 : St := child s255 114 2
private theorem h258 : Dead s258 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h255 : Dead s255 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h256
  · exact fun _ => h257
  · exact fun _ => h258
private def s259 : St := child s254 78 1
private def s260 : St := child s259 96 0
private theorem h260 : Dead s260 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s261 : St := child s259 96 2
private theorem h261 : Dead s261 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h259 : Dead s259 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h260
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s259 96 1 ≠ true)=true)) h)
  · exact fun _ => h261
private def s262 : St := child s254 78 2
private def s263 : St := child s262 89 0
private theorem h263 : Dead s263 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s264 : St := child s262 89 1
private theorem h264 : Dead s264 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h262 : Dead s262 := by
  apply splitAt (p:=89) (by decide +kernel)
  · exact fun _ => h263
  · exact fun _ => h264
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s262 89 2 ≠ true)=true)) h)
private theorem h254 : Dead s254 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h255
  · exact fun _ => h259
  · exact fun _ => h262
private def s265 : St := child s253 19 1
private def s266 : St := child s265 78 0
private theorem h266 : Dead s266 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private def s267 : St := child s265 78 1
private def s268 : St := child s267 96 0
private theorem h268 : Dead s268 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s269 : St := child s267 96 2
private theorem h269 : Dead s269 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h267 : Dead s267 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h268
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s267 96 1 ≠ true)=true)) h)
  · exact fun _ => h269
private def s270 : St := child s265 78 2
private theorem h270 : Dead s270 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h265 : Dead s265 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h266
  · exact fun _ => h267
  · exact fun _ => h270
private def s271 : St := child s253 19 2
private def s272 : St := child s271 78 0
private def s273 : St := child s272 114 0
private theorem h273 : Dead s273 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s274 : St := child s272 114 1
private theorem h274 : Dead s274 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s275 : St := child s272 114 2
private theorem h275 : Dead s275 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h272 : Dead s272 := by
  apply splitAt (p:=114) (by decide +kernel)
  · exact fun _ => h273
  · exact fun _ => h274
  · exact fun _ => h275
private def s276 : St := child s271 78 1
private def s277 : St := child s276 96 0
private theorem h277 : Dead s277 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private def s278 : St := child s276 96 2
private theorem h278 : Dead s278 := checked3 (fuel:=255) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h276 : Dead s276 := by
  apply splitAt (p:=96) (by decide +kernel)
  · exact fun _ => h277
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s276 96 1 ≠ true)=true)) h)
  · exact fun _ => h278
private def s279 : St := child s271 78 2
private theorem h279 : Dead s279 := checked3 (fuel:=256) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h271 : Dead s271 := by
  apply splitAt (p:=78) (by decide +kernel)
  · exact fun _ => h272
  · exact fun _ => h276
  · exact fun _ => h279
private theorem h253 : Dead s253 := by
  apply splitAt (p:=19) (by decide +kernel)
  · exact fun _ => h254
  · exact fun _ => h265
  · exact fun _ => h271
private theorem h209 : Dead s209 := by
  apply splitAt (p:=65) (by decide +kernel)
  · exact fun _ => h210
  · exact fun _ => h238
  · exact fun _ => h253
private theorem h66 : Dead s66 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h144
  · exact fun _ => h209
private theorem h1 : Dead s1 := by
  apply splitAt (p:=107) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h66
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 107 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 57 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 57 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 281 3 := KBand271Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand271Leaf281
theorem TargetSums.prime_cases_271_281 : TargetSums.prime_cases_271_281.Statement := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact KBand271Leaf271.result
  · exact KBand271Leaf277.result
  · exact KBand271Leaf281.result
