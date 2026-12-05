import TargetSums.Statements
/- The subset-sum library is kardashev’s. The branch rule and fast highest-bit function are from colonist-one’s accepted 361 answer, using reticuli’s half-domain observation. Kardashev generated the orders and proofs for these primes. Apache-2.0. -/
namespace KBand131Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end KBand131Sum
namespace KBand131Axis
open KBand131Sum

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

end KBand131Axis

namespace KBand131Aux
open KBand131Sum KBand131Axis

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

end KBand131Aux
namespace KBand131Aux
open KBand131Sum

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
end KBand131Aux
namespace KBand131AuxP
open KBand131Sum KBand131Axis KBand131Aux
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
  apply KBand131Aux.splitSafe mem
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
  KBand131Aux.sound _ _ _ _ _ ps ok
end KBand131AuxP
namespace KBand131Aux
open KBand131Sum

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

end KBand131Aux

namespace KBand131Axis3
open KBand131Sum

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
end KBand131Axis3

namespace KBand131Aux
open KBand131Sum

/-- (ColonistOne) kardashev's `sound`, for `closes3`: the proof never looks at how the number is chosen. -/
theorem sound3 (fuel l a b c M : Nat) (ps : List Nat)
    (ok : KBand131Axis3.closes3 fuel l a b c M ps=true) : ¬ Possible l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [KBand131Axis3.closes3] at ok
    split at ok
    · apply conflictSafe; intro e; simp [e] at *
    · cases slot : KBand131Axis3.nextSlot3 l a b c M ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply splitSafe hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc
end KBand131Aux

namespace KBand131AuxP
open KBand131Sum KBand131Aux
theorem checked3 {fuel : Nat} {s : St} {M : Nat} {ps : List Nat}
    (ok : KBand131Axis3.closes3 fuel s.left s.a s.b s.c M ps = true) : Dead s :=
  KBand131Aux.sound3 _ _ _ _ _ _ ps ok
end KBand131AuxP

namespace KBand131Aux
open KBand131Sum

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
end KBand131Aux
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace KBand131Leaf131
open KBand131Aux KBand131AuxP
private def priority : List Nat := [12,18,47,43,17,40,35,54,27,46,48,6,8,42]
private def small : Nat := 0x3fffffffffffffe
private def pool : Nat := 0x7fffffffffffffffc03fffffffffffffe
private def s0 : St := ⟨pool,2^131,2^131,2^131⟩
private def s1 : St := child s0 12 0
private def s2 : St := child s1 18 0
private def s3 : St := child s2 47 0
private def s4 : St := child s3 54 1
private def s5 : St := child s4 43 0
private theorem h5 : Dead s5 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s6 : St := child s4 43 1
private theorem h6 : Dead s6 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s4 43 2
private theorem h7 : Dead s7 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h4 : Dead s4 := by
  apply splitAt (p:=43) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h7
private theorem h3 : Dead s3 := by
  apply splitAt (p:=54) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 54 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 54 2 ≠ true)=true)) h)
private def s8 : St := child s2 47 1
private def s9 : St := child s8 43 0
private def s10 : St := child s9 17 0
private theorem h10 : Dead s10 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s11 : St := child s9 17 1
private theorem h11 : Dead s11 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s12 : St := child s9 17 2
private theorem h12 : Dead s12 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h9 : Dead s9 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private def s13 : St := child s8 43 1
private def s14 : St := child s13 41 0
private theorem h14 : Dead s14 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s15 : St := child s13 41 2
private def s16 : St := child s15 17 0
private theorem h16 : Dead s16 := checked3 (fuel:=117) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s15 17 1
private theorem h17 : Dead s17 := checked3 (fuel:=117) (M:=small) (ps:=priority) (by decide +kernel)
private def s18 : St := child s15 17 2
private theorem h18 : Dead s18 := checked3 (fuel:=117) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h15 : Dead s15 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h17
  · exact fun _ => h18
private theorem h13 : Dead s13 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h14
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s13 41 1 ≠ true)=true)) h)
  · exact fun _ => h15
private def s19 : St := child s8 43 2
private def s20 : St := child s19 17 0
private def s21 : St := child s20 84 2
private def s22 : St := child s21 4 0
private theorem h22 : Dead s22 := checked3 (fuel:=116) (M:=small) (ps:=priority) (by decide +kernel)
private def s23 : St := child s21 4 1
private theorem h23 : Dead s23 := checked3 (fuel:=116) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h21 : Dead s21 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h23
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s21 4 2 ≠ true)=true)) h)
private theorem h20 : Dead s20 := by
  apply splitAt (p:=84) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s20 84 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s20 84 1 ≠ true)=true)) h)
  · exact fun _ => h21
private def s24 : St := child s19 17 1
private theorem h24 : Dead s24 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s25 : St := child s19 17 2
private theorem h25 : Dead s25 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h19 : Dead s19 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h20
  · exact fun _ => h24
  · exact fun _ => h25
private theorem h8 : Dead s8 := by
  apply splitAt (p:=43) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h13
  · exact fun _ => h19
private theorem h2 : Dead s2 := by
  apply splitAt (p:=47) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 47 2 ≠ true)=true)) h)
private def s26 : St := child s1 18 1
private def s27 : St := child s26 47 0
private def s28 : St := child s27 43 0
private def s29 : St := child s28 41 1
private theorem h29 : Dead s29 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s30 : St := child s28 41 2
private theorem h30 : Dead s30 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h28 : Dead s28 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s28 41 0 ≠ true)=true)) h)
  · exact fun _ => h29
  · exact fun _ => h30
private def s31 : St := child s27 43 1
private def s32 : St := child s31 17 0
private theorem h32 : Dead s32 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s33 : St := child s31 17 1
private theorem h33 : Dead s33 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s34 : St := child s31 17 2
private theorem h34 : Dead s34 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h31 : Dead s31 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h33
  · exact fun _ => h34
private def s35 : St := child s27 43 2
private def s36 : St := child s35 17 0
private theorem h36 : Dead s36 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s37 : St := child s35 17 1
private theorem h37 : Dead s37 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s35 17 2
private theorem h38 : Dead s38 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h35 : Dead s35 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h36
  · exact fun _ => h37
  · exact fun _ => h38
private theorem h27 : Dead s27 := by
  apply splitAt (p:=43) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h31
  · exact fun _ => h35
private def s39 : St := child s26 47 1
private def s40 : St := child s39 43 0
private def s41 : St := child s40 17 0
private theorem h41 : Dead s41 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s40 17 1
private theorem h42 : Dead s42 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s40 17 2
private theorem h43 : Dead s43 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h40 : Dead s40 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h42
  · exact fun _ => h43
private def s44 : St := child s39 43 1
private def s45 : St := child s44 41 0
private theorem h45 : Dead s45 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s46 : St := child s44 41 2
private theorem h46 : Dead s46 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h44 : Dead s44 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h45
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s44 41 1 ≠ true)=true)) h)
  · exact fun _ => h46
private def s47 : St := child s39 43 2
private def s48 : St := child s47 17 0
private theorem h48 : Dead s48 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s49 : St := child s47 17 1
private theorem h49 : Dead s49 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s50 : St := child s47 17 2
private theorem h50 : Dead s50 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h47 : Dead s47 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h48
  · exact fun _ => h49
  · exact fun _ => h50
private theorem h39 : Dead s39 := by
  apply splitAt (p:=43) (by decide +kernel)
  · exact fun _ => h40
  · exact fun _ => h44
  · exact fun _ => h47
private def s51 : St := child s26 47 2
private def s52 : St := child s51 43 0
private def s53 : St := child s52 17 0
private theorem h53 : Dead s53 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s54 : St := child s52 17 1
private theorem h54 : Dead s54 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s52 17 2
private theorem h55 : Dead s55 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h52 : Dead s52 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h53
  · exact fun _ => h54
  · exact fun _ => h55
private def s56 : St := child s51 43 1
private def s57 : St := child s56 17 0
private theorem h57 : Dead s57 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s58 : St := child s56 17 1
private theorem h58 : Dead s58 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s59 : St := child s56 17 2
private theorem h59 : Dead s59 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h56 : Dead s56 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h57
  · exact fun _ => h58
  · exact fun _ => h59
private def s60 : St := child s51 43 2
private def s61 : St := child s60 41 0
private theorem h61 : Dead s61 := checked3 (fuel:=118) (M:=small) (ps:=priority) (by decide +kernel)
private def s62 : St := child s60 41 1
private def s63 : St := child s62 17 0
private theorem h63 : Dead s63 := checked3 (fuel:=117) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s62 17 1
private theorem h64 : Dead s64 := checked3 (fuel:=117) (M:=small) (ps:=priority) (by decide +kernel)
private def s65 : St := child s62 17 2
private theorem h65 : Dead s65 := checked3 (fuel:=117) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h62 : Dead s62 := by
  apply splitAt (p:=17) (by decide +kernel)
  · exact fun _ => h63
  · exact fun _ => h64
  · exact fun _ => h65
private theorem h60 : Dead s60 := by
  apply splitAt (p:=41) (by decide +kernel)
  · exact fun _ => h61
  · exact fun _ => h62
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s60 41 2 ≠ true)=true)) h)
private theorem h51 : Dead s51 := by
  apply splitAt (p:=43) (by decide +kernel)
  · exact fun _ => h52
  · exact fun _ => h56
  · exact fun _ => h60
private theorem h26 : Dead s26 := by
  apply splitAt (p:=47) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h39
  · exact fun _ => h51
private theorem h1 : Dead s1 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h26
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 18 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 12 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 12 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 131 3 := KBand131Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand131Leaf131

namespace KBand131Leaf137
open KBand131Aux KBand131AuxP
private def priority : List Nat := [28,52,24,32,9,38,56,45]
private def small : Nat := 0xffffffffffffffe
private def pool : Nat := 0x1ffffffffffffffffe00ffffffffffffffe
private def s0 : St := ⟨pool,2^137,2^137,2^137⟩
private def s1 : St := child s0 28 0
private def s2 : St := child s1 52 0
private def s3 : St := child s2 57 1
private def s4 : St := child s3 24 0
private def s5 : St := child s4 33 1
private def s6 : St := child s5 47 0
private theorem h6 : Dead s6 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s5 47 2
private theorem h7 : Dead s7 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=47) (by decide +kernel)
  · exact fun _ => h6
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 47 1 ≠ true)=true)) h)
  · exact fun _ => h7
private def s8 : St := child s4 33 2
private def s9 : St := child s8 32 0
private theorem h9 : Dead s9 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 32 1
private theorem h10 : Dead s10 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s11 : St := child s8 32 2
private theorem h11 : Dead s11 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h8 : Dead s8 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h10
  · exact fun _ => h11
private theorem h4 : Dead s4 := by
  apply splitAt (p:=33) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 33 0 ≠ true)=true)) h)
  · exact fun _ => h5
  · exact fun _ => h8
private def s12 : St := child s3 24 1
private def s13 : St := child s12 56 0
private theorem h13 : Dead s13 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s12 56 2
private theorem h14 : Dead s14 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h12 : Dead s12 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h13
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s12 56 1 ≠ true)=true)) h)
  · exact fun _ => h14
private def s15 : St := child s3 24 2
private def s16 : St := child s15 32 0
private theorem h16 : Dead s16 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s15 32 1
private def s18 : St := child s17 48 0
private theorem h18 : Dead s18 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s19 : St := child s17 48 2
private theorem h19 : Dead s19 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun _ => h18
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s17 48 1 ≠ true)=true)) h)
  · exact fun _ => h19
private def s20 : St := child s15 32 2
private def s21 : St := child s20 9 0
private theorem h21 : Dead s21 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s22 : St := child s20 9 1
private theorem h22 : Dead s22 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s23 : St := child s20 9 2
private theorem h23 : Dead s23 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h20 : Dead s20 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
private theorem h15 : Dead s15 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h17
  · exact fun _ => h20
private theorem h3 : Dead s3 := by
  apply splitAt (p:=24) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h12
  · exact fun _ => h15
private theorem h2 : Dead s2 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 57 0 ≠ true)=true)) h)
  · exact fun _ => h3
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 57 2 ≠ true)=true)) h)
private def s24 : St := child s1 52 1
private def s25 : St := child s24 24 0
private def s26 : St := child s25 85 2
private def s27 : St := child s26 32 0
private def s28 : St := child s27 53 1
private theorem h28 : Dead s28 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s29 : St := child s27 53 2
private theorem h29 : Dead s29 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h27 : Dead s27 := by
  apply splitAt (p:=53) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s27 53 0 ≠ true)=true)) h)
  · exact fun _ => h28
  · exact fun _ => h29
private def s30 : St := child s26 32 1
private def s31 : St := child s30 53 0
private theorem h31 : Dead s31 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s32 : St := child s30 53 2
private theorem h32 : Dead s32 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h30 : Dead s30 := by
  apply splitAt (p:=53) (by decide +kernel)
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s30 53 1 ≠ true)=true)) h)
  · exact fun _ => h32
private def s33 : St := child s26 32 2
private def s34 : St := child s33 20 0
private theorem h34 : Dead s34 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s35 : St := child s33 20 1
private theorem h35 : Dead s35 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h33 : Dead s33 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h34
  · exact fun _ => h35
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s33 20 2 ≠ true)=true)) h)
private theorem h26 : Dead s26 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h30
  · exact fun _ => h33
private theorem h25 : Dead s25 := by
  apply splitAt (p:=85) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s25 85 0 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s25 85 1 ≠ true)=true)) h)
  · exact fun _ => h26
private def s36 : St := child s24 24 1
private def s37 : St := child s36 32 0
private def s38 : St := child s37 9 0
private theorem h38 : Dead s38 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s39 : St := child s37 9 1
private theorem h39 : Dead s39 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s40 : St := child s37 9 2
private def s41 : St := child s40 38 0
private theorem h41 : Dead s41 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s40 38 1
private theorem h42 : Dead s42 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s40 38 2
private theorem h43 : Dead s43 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h40 : Dead s40 := by
  apply splitAt (p:=38) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h42
  · exact fun _ => h43
private theorem h37 : Dead s37 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h38
  · exact fun _ => h39
  · exact fun _ => h40
private def s44 : St := child s36 32 1
private def s45 : St := child s44 53 0
private theorem h45 : Dead s45 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s46 : St := child s44 53 2
private theorem h46 : Dead s46 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h44 : Dead s44 := by
  apply splitAt (p:=53) (by decide +kernel)
  · exact fun _ => h45
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s44 53 1 ≠ true)=true)) h)
  · exact fun _ => h46
private def s47 : St := child s36 32 2
private def s48 : St := child s47 9 0
private def s49 : St := child s48 38 0
private theorem h49 : Dead s49 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s50 : St := child s48 38 1
private theorem h50 : Dead s50 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s51 : St := child s48 38 2
private theorem h51 : Dead s51 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h48 : Dead s48 := by
  apply splitAt (p:=38) (by decide +kernel)
  · exact fun _ => h49
  · exact fun _ => h50
  · exact fun _ => h51
private def s52 : St := child s47 9 1
private def s53 : St := child s52 38 0
private theorem h53 : Dead s53 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s54 : St := child s52 38 1
private theorem h54 : Dead s54 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s52 38 2
private theorem h55 : Dead s55 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h52 : Dead s52 := by
  apply splitAt (p:=38) (by decide +kernel)
  · exact fun _ => h53
  · exact fun _ => h54
  · exact fun _ => h55
private def s56 : St := child s47 9 2
private theorem h56 : Dead s56 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h47 : Dead s47 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h48
  · exact fun _ => h52
  · exact fun _ => h56
private theorem h36 : Dead s36 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h44
  · exact fun _ => h47
private def s57 : St := child s24 24 2
private def s58 : St := child s57 32 0
private def s59 : St := child s58 9 0
private def s60 : St := child s59 38 0
private theorem h60 : Dead s60 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s59 38 1
private theorem h61 : Dead s61 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s62 : St := child s59 38 2
private theorem h62 : Dead s62 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h59 : Dead s59 := by
  apply splitAt (p:=38) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h61
  · exact fun _ => h62
private def s63 : St := child s58 9 1
private theorem h63 : Dead s63 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s58 9 2
private def s65 : St := child s64 38 0
private theorem h65 : Dead s65 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s66 : St := child s64 38 1
private theorem h66 : Dead s66 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s67 : St := child s64 38 2
private theorem h67 : Dead s67 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h64 : Dead s64 := by
  apply splitAt (p:=38) (by decide +kernel)
  · exact fun _ => h65
  · exact fun _ => h66
  · exact fun _ => h67
private theorem h58 : Dead s58 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h63
  · exact fun _ => h64
private def s68 : St := child s57 32 1
private def s69 : St := child s68 53 0
private theorem h69 : Dead s69 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s70 : St := child s68 53 2
private def s71 : St := child s70 9 0
private theorem h71 : Dead s71 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s72 : St := child s70 9 1
private theorem h72 : Dead s72 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private def s73 : St := child s70 9 2
private theorem h73 : Dead s73 := checked3 (fuel:=122) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h70 : Dead s70 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h71
  · exact fun _ => h72
  · exact fun _ => h73
private theorem h68 : Dead s68 := by
  apply splitAt (p:=53) (by decide +kernel)
  · exact fun _ => h69
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s68 53 1 ≠ true)=true)) h)
  · exact fun _ => h70
private def s74 : St := child s57 32 2
private def s75 : St := child s74 9 0
private theorem h75 : Dead s75 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s76 : St := child s74 9 1
private theorem h76 : Dead s76 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s74 9 2
private theorem h77 : Dead s77 := checked3 (fuel:=123) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h74 : Dead s74 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h75
  · exact fun _ => h76
  · exact fun _ => h77
private theorem h57 : Dead s57 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h58
  · exact fun _ => h68
  · exact fun _ => h74
private theorem h24 : Dead s24 := by
  apply splitAt (p:=24) (by decide +kernel)
  · exact fun _ => h25
  · exact fun _ => h36
  · exact fun _ => h57
private theorem h1 : Dead s1 := by
  apply splitAt (p:=52) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h24
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 52 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 28 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 28 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 137 3 := KBand131Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand131Leaf137

namespace KBand131Leaf139
open KBand131Aux KBand131AuxP
private def priority : List Nat := [28,53,24,32,9,39,56,46]
private def small : Nat := 0x1ffffffffffffffe
private def pool : Nat := 0x7ffffffffffffffffc01ffffffffffffffe
private def s0 : St := ⟨pool,2^139,2^139,2^139⟩
private def s1 : St := child s0 28 0
private def s2 : St := child s1 53 0
private def s3 : St := child s2 58 1
private def s4 : St := child s3 24 0
private def s5 : St := child s4 34 1
private theorem h5 : Dead s5 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s6 : St := child s4 34 2
private def s7 : St := child s6 32 0
private theorem h7 : Dead s7 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s8 : St := child s6 32 1
private theorem h8 : Dead s8 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s9 : St := child s6 32 2
private theorem h9 : Dead s9 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h4 : Dead s4 := by
  apply splitAt (p:=34) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 34 0 ≠ true)=true)) h)
  · exact fun _ => h5
  · exact fun _ => h6
private def s10 : St := child s3 24 1
private def s11 : St := child s10 57 0
private theorem h11 : Dead s11 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s12 : St := child s10 57 2
private theorem h12 : Dead s12 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h10 : Dead s10 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h11
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s10 57 1 ≠ true)=true)) h)
  · exact fun _ => h12
private def s13 : St := child s3 24 2
private def s14 : St := child s13 32 0
private theorem h14 : Dead s14 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s15 : St := child s13 32 1
private theorem h15 : Dead s15 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s16 : St := child s13 32 2
private def s17 : St := child s16 9 0
private theorem h17 : Dead s17 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s18 : St := child s16 9 1
private theorem h18 : Dead s18 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s19 : St := child s16 9 2
private theorem h19 : Dead s19 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h16 : Dead s16 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h18
  · exact fun _ => h19
private theorem h13 : Dead s13 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h14
  · exact fun _ => h15
  · exact fun _ => h16
private theorem h3 : Dead s3 := by
  apply splitAt (p:=24) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h10
  · exact fun _ => h13
private theorem h2 : Dead s2 := by
  apply splitAt (p:=58) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 58 0 ≠ true)=true)) h)
  · exact fun _ => h3
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 58 2 ≠ true)=true)) h)
private def s20 : St := child s1 53 1
private def s21 : St := child s20 24 0
private def s22 : St := child s21 32 0
private def s23 : St := child s22 55 1
private theorem h23 : Dead s23 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s22 55 2
private theorem h24 : Dead s24 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=55) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s22 55 0 ≠ true)=true)) h)
  · exact fun _ => h23
  · exact fun _ => h24
private def s25 : St := child s21 32 1
private def s26 : St := child s25 54 0
private theorem h26 : Dead s26 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s27 : St := child s25 54 2
private def s28 : St := child s27 9 0
private theorem h28 : Dead s28 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s29 : St := child s27 9 1
private theorem h29 : Dead s29 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s30 : St := child s27 9 2
private theorem h30 : Dead s30 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h27 : Dead s27 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
private theorem h25 : Dead s25 := by
  apply splitAt (p:=54) (by decide +kernel)
  · exact fun _ => h26
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s25 54 1 ≠ true)=true)) h)
  · exact fun _ => h27
private def s31 : St := child s21 32 2
private def s32 : St := child s31 9 0
private def s33 : St := child s32 39 0
private theorem h33 : Dead s33 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s34 : St := child s32 39 1
private theorem h34 : Dead s34 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s35 : St := child s32 39 2
private theorem h35 : Dead s35 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h32 : Dead s32 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h34
  · exact fun _ => h35
private def s36 : St := child s31 9 1
private theorem h36 : Dead s36 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s37 : St := child s31 9 2
private theorem h37 : Dead s37 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h31 : Dead s31 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h36
  · exact fun _ => h37
private theorem h21 : Dead s21 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h25
  · exact fun _ => h31
private def s38 : St := child s20 24 1
private def s39 : St := child s38 32 0
private def s40 : St := child s39 9 0
private theorem h40 : Dead s40 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s41 : St := child s39 9 1
private theorem h41 : Dead s41 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s39 9 2
private def s43 : St := child s42 39 0
private theorem h43 : Dead s43 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s44 : St := child s42 39 1
private theorem h44 : Dead s44 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s45 : St := child s42 39 2
private theorem h45 : Dead s45 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h42 : Dead s42 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h43
  · exact fun _ => h44
  · exact fun _ => h45
private theorem h39 : Dead s39 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h40
  · exact fun _ => h41
  · exact fun _ => h42
private def s46 : St := child s38 32 1
private def s47 : St := child s46 54 0
private theorem h47 : Dead s47 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s46 54 2
private theorem h48 : Dead s48 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h46 : Dead s46 := by
  apply splitAt (p:=54) (by decide +kernel)
  · exact fun _ => h47
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s46 54 1 ≠ true)=true)) h)
  · exact fun _ => h48
private def s49 : St := child s38 32 2
private def s50 : St := child s49 9 0
private def s51 : St := child s50 39 0
private theorem h51 : Dead s51 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s52 : St := child s50 39 1
private theorem h52 : Dead s52 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s53 : St := child s50 39 2
private theorem h53 : Dead s53 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h50 : Dead s50 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h53
private def s54 : St := child s49 9 1
private def s55 : St := child s54 39 0
private theorem h55 : Dead s55 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s56 : St := child s54 39 1
private theorem h56 : Dead s56 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s57 : St := child s54 39 2
private theorem h57 : Dead s57 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h54 : Dead s54 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h55
  · exact fun _ => h56
  · exact fun _ => h57
private def s58 : St := child s49 9 2
private def s59 : St := child s58 39 0
private theorem h59 : Dead s59 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s60 : St := child s58 39 1
private theorem h60 : Dead s60 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s58 39 2
private theorem h61 : Dead s61 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h58 : Dead s58 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h60
  · exact fun _ => h61
private theorem h49 : Dead s49 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h50
  · exact fun _ => h54
  · exact fun _ => h58
private theorem h38 : Dead s38 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h39
  · exact fun _ => h46
  · exact fun _ => h49
private def s62 : St := child s20 24 2
private def s63 : St := child s62 32 0
private def s64 : St := child s63 9 0
private def s65 : St := child s64 39 0
private theorem h65 : Dead s65 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s66 : St := child s64 39 1
private theorem h66 : Dead s66 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s67 : St := child s64 39 2
private theorem h67 : Dead s67 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h64 : Dead s64 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h65
  · exact fun _ => h66
  · exact fun _ => h67
private def s68 : St := child s63 9 1
private theorem h68 : Dead s68 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s69 : St := child s63 9 2
private def s70 : St := child s69 39 0
private theorem h70 : Dead s70 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s71 : St := child s69 39 1
private theorem h71 : Dead s71 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s72 : St := child s69 39 2
private theorem h72 : Dead s72 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h69 : Dead s69 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h70
  · exact fun _ => h71
  · exact fun _ => h72
private theorem h63 : Dead s63 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h64
  · exact fun _ => h68
  · exact fun _ => h69
private def s73 : St := child s62 32 1
private def s74 : St := child s73 54 0
private theorem h74 : Dead s74 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s73 54 2
private def s76 : St := child s75 9 0
private theorem h76 : Dead s76 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s75 9 1
private theorem h77 : Dead s77 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s75 9 2
private theorem h78 : Dead s78 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h75 : Dead s75 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private theorem h73 : Dead s73 := by
  apply splitAt (p:=54) (by decide +kernel)
  · exact fun _ => h74
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s73 54 1 ≠ true)=true)) h)
  · exact fun _ => h75
private def s79 : St := child s62 32 2
private def s80 : St := child s79 9 0
private theorem h80 : Dead s80 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s81 : St := child s79 9 1
private theorem h81 : Dead s81 := checked3 (fuel:=125) (M:=small) (ps:=priority) (by decide +kernel)
private def s82 : St := child s79 9 2
private def s83 : St := child s82 39 0
private theorem h83 : Dead s83 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s84 : St := child s82 39 1
private theorem h84 : Dead s84 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s82 39 2
private theorem h85 : Dead s85 := checked3 (fuel:=124) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h82 : Dead s82 := by
  apply splitAt (p:=39) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun _ => h85
private theorem h79 : Dead s79 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h80
  · exact fun _ => h81
  · exact fun _ => h82
private theorem h62 : Dead s62 := by
  apply splitAt (p:=32) (by decide +kernel)
  · exact fun _ => h63
  · exact fun _ => h73
  · exact fun _ => h79
private theorem h20 : Dead s20 := by
  apply splitAt (p:=24) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h38
  · exact fun _ => h62
private theorem h1 : Dead s1 := by
  apply splitAt (p:=53) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h20
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 53 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 28 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 28 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 139 3 := KBand131Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand131Leaf139

namespace KBand131Leaf149
open KBand131Aux KBand131AuxP
private def priority : List Nat := [30,57,26,35,10,42,60,49]
private def small : Nat := 0x1fffffffffffffffe
private def pool : Nat := 0x1ffffffffffffffffff801fffffffffffffffe
private def s0 : St := ⟨pool,2^149,2^149,2^149⟩
private def s1 : St := child s0 30 0
private def s2 : St := child s1 57 0
private def s3 : St := child s2 62 1
private def s4 : St := child s3 26 0
private def s5 : St := child s4 36 1
private def s6 : St := child s5 51 0
private theorem h6 : Dead s6 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s5 51 2
private theorem h7 : Dead s7 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun _ => h6
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 51 1 ≠ true)=true)) h)
  · exact fun _ => h7
private def s8 : St := child s4 36 2
private def s9 : St := child s8 35 0
private theorem h9 : Dead s9 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s10 : St := child s8 35 1
private theorem h10 : Dead s10 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s11 : St := child s8 35 2
private theorem h11 : Dead s11 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h8 : Dead s8 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h10
  · exact fun _ => h11
private theorem h4 : Dead s4 := by
  apply splitAt (p:=36) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 36 0 ≠ true)=true)) h)
  · exact fun _ => h5
  · exact fun _ => h8
private def s12 : St := child s3 26 1
private def s13 : St := child s12 61 0
private theorem h13 : Dead s13 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s12 61 2
private def s15 : St := child s14 35 0
private theorem h15 : Dead s15 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s16 : St := child s14 35 1
private theorem h16 : Dead s16 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s17 : St := child s14 35 2
private theorem h17 : Dead s17 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h14 : Dead s14 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h15
  · exact fun _ => h16
  · exact fun _ => h17
private theorem h12 : Dead s12 := by
  apply splitAt (p:=61) (by decide +kernel)
  · exact fun _ => h13
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s12 61 1 ≠ true)=true)) h)
  · exact fun _ => h14
private def s18 : St := child s3 26 2
private def s19 : St := child s18 35 0
private def s20 : St := child s19 27 1
private theorem h20 : Dead s20 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s21 : St := child s19 27 2
private theorem h21 : Dead s21 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h19 : Dead s19 := by
  apply splitAt (p:=27) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s19 27 0 ≠ true)=true)) h)
  · exact fun _ => h20
  · exact fun _ => h21
private def s22 : St := child s18 35 1
private def s23 : St := child s22 52 0
private theorem h23 : Dead s23 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s22 52 2
private theorem h24 : Dead s24 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h22 : Dead s22 := by
  apply splitAt (p:=52) (by decide +kernel)
  · exact fun _ => h23
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s22 52 1 ≠ true)=true)) h)
  · exact fun _ => h24
private def s25 : St := child s18 35 2
private def s26 : St := child s25 10 0
private theorem h26 : Dead s26 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s27 : St := child s25 10 1
private theorem h27 : Dead s27 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s28 : St := child s25 10 2
private theorem h28 : Dead s28 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h25 : Dead s25 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h26
  · exact fun _ => h27
  · exact fun _ => h28
private theorem h18 : Dead s18 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h19
  · exact fun _ => h22
  · exact fun _ => h25
private theorem h3 : Dead s3 := by
  apply splitAt (p:=26) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h12
  · exact fun _ => h18
private theorem h2 : Dead s2 := by
  apply splitAt (p:=62) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 62 0 ≠ true)=true)) h)
  · exact fun _ => h3
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 62 2 ≠ true)=true)) h)
private def s29 : St := child s1 57 1
private def s30 : St := child s29 26 0
private def s31 : St := child s30 35 0
private def s32 : St := child s31 58 1
private def s33 : St := child s32 34 0
private theorem h33 : Dead s33 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s34 : St := child s32 34 2
private theorem h34 : Dead s34 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h32 : Dead s32 := by
  apply splitAt (p:=34) (by decide +kernel)
  · exact fun _ => h33
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s32 34 1 ≠ true)=true)) h)
  · exact fun _ => h34
private def s35 : St := child s31 58 2
private def s36 : St := child s35 10 0
private theorem h36 : Dead s36 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s37 : St := child s35 10 1
private theorem h37 : Dead s37 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s35 10 2
private theorem h38 : Dead s38 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h35 : Dead s35 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h36
  · exact fun _ => h37
  · exact fun _ => h38
private theorem h31 : Dead s31 := by
  apply splitAt (p:=58) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s31 58 0 ≠ true)=true)) h)
  · exact fun _ => h32
  · exact fun _ => h35
private def s39 : St := child s30 35 1
private def s40 : St := child s39 10 0
private def s41 : St := child s40 42 0
private theorem h41 : Dead s41 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s42 : St := child s40 42 1
private theorem h42 : Dead s42 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s40 42 2
private theorem h43 : Dead s43 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h40 : Dead s40 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h42
  · exact fun _ => h43
private def s44 : St := child s39 10 1
private theorem h44 : Dead s44 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s45 : St := child s39 10 2
private def s46 : St := child s45 42 0
private theorem h46 : Dead s46 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s47 : St := child s45 42 1
private theorem h47 : Dead s47 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s45 42 2
private theorem h48 : Dead s48 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h45 : Dead s45 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h46
  · exact fun _ => h47
  · exact fun _ => h48
private theorem h39 : Dead s39 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h40
  · exact fun _ => h44
  · exact fun _ => h45
private def s49 : St := child s30 35 2
private def s50 : St := child s49 10 0
private def s51 : St := child s50 42 0
private theorem h51 : Dead s51 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s52 : St := child s50 42 1
private theorem h52 : Dead s52 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s53 : St := child s50 42 2
private theorem h53 : Dead s53 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h50 : Dead s50 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h53
private def s54 : St := child s49 10 1
private theorem h54 : Dead s54 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s49 10 2
private def s56 : St := child s55 42 0
private theorem h56 : Dead s56 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s57 : St := child s55 42 1
private theorem h57 : Dead s57 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s58 : St := child s55 42 2
private theorem h58 : Dead s58 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h55 : Dead s55 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h56
  · exact fun _ => h57
  · exact fun _ => h58
private theorem h49 : Dead s49 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h50
  · exact fun _ => h54
  · exact fun _ => h55
private theorem h30 : Dead s30 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h31
  · exact fun _ => h39
  · exact fun _ => h49
private def s59 : St := child s29 26 1
private def s60 : St := child s59 35 0
private def s61 : St := child s60 10 0
private def s62 : St := child s61 42 0
private theorem h62 : Dead s62 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s63 : St := child s61 42 1
private theorem h63 : Dead s63 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s61 42 2
private theorem h64 : Dead s64 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h61 : Dead s61 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h62
  · exact fun _ => h63
  · exact fun _ => h64
private def s65 : St := child s60 10 1
private theorem h65 : Dead s65 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s66 : St := child s60 10 2
private def s67 : St := child s66 42 0
private theorem h67 : Dead s67 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s68 : St := child s66 42 1
private theorem h68 : Dead s68 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s69 : St := child s66 42 2
private theorem h69 : Dead s69 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h66 : Dead s66 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h68
  · exact fun _ => h69
private theorem h60 : Dead s60 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h61
  · exact fun _ => h65
  · exact fun _ => h66
private def s70 : St := child s59 35 1
private def s71 : St := child s70 31 0
private theorem h71 : Dead s71 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s72 : St := child s70 31 2
private def s73 : St := child s72 10 0
private theorem h73 : Dead s73 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s74 : St := child s72 10 1
private theorem h74 : Dead s74 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s72 10 2
private theorem h75 : Dead s75 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h72 : Dead s72 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h73
  · exact fun _ => h74
  · exact fun _ => h75
private theorem h70 : Dead s70 := by
  apply splitAt (p:=31) (by decide +kernel)
  · exact fun _ => h71
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s70 31 1 ≠ true)=true)) h)
  · exact fun _ => h72
private def s76 : St := child s59 35 2
private def s77 : St := child s76 10 0
private def s78 : St := child s77 42 0
private theorem h78 : Dead s78 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s79 : St := child s77 42 1
private theorem h79 : Dead s79 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s80 : St := child s77 42 2
private theorem h80 : Dead s80 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h77 : Dead s77 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h78
  · exact fun _ => h79
  · exact fun _ => h80
private def s81 : St := child s76 10 1
private theorem h81 : Dead s81 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s82 : St := child s76 10 2
private def s83 : St := child s82 42 0
private theorem h83 : Dead s83 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s84 : St := child s82 42 1
private theorem h84 : Dead s84 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s82 42 2
private theorem h85 : Dead s85 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h82 : Dead s82 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun _ => h85
private theorem h76 : Dead s76 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h77
  · exact fun _ => h81
  · exact fun _ => h82
private theorem h59 : Dead s59 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h70
  · exact fun _ => h76
private def s86 : St := child s29 26 2
private def s87 : St := child s86 35 0
private def s88 : St := child s87 10 0
private def s89 : St := child s88 42 0
private theorem h89 : Dead s89 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s90 : St := child s88 42 1
private theorem h90 : Dead s90 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s91 : St := child s88 42 2
private theorem h91 : Dead s91 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h88 : Dead s88 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h89
  · exact fun _ => h90
  · exact fun _ => h91
private def s92 : St := child s87 10 1
private def s93 : St := child s92 42 0
private theorem h93 : Dead s93 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s94 : St := child s92 42 1
private theorem h94 : Dead s94 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s95 : St := child s92 42 2
private theorem h95 : Dead s95 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h92 : Dead s92 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h93
  · exact fun _ => h94
  · exact fun _ => h95
private def s96 : St := child s87 10 2
private def s97 : St := child s96 42 0
private theorem h97 : Dead s97 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s98 : St := child s96 42 1
private theorem h98 : Dead s98 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s99 : St := child s96 42 2
private theorem h99 : Dead s99 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h96 : Dead s96 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h97
  · exact fun _ => h98
  · exact fun _ => h99
private theorem h87 : Dead s87 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h88
  · exact fun _ => h92
  · exact fun _ => h96
private def s100 : St := child s86 35 1
private def s101 : St := child s100 10 0
private def s102 : St := child s101 42 0
private theorem h102 : Dead s102 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s103 : St := child s101 42 1
private theorem h103 : Dead s103 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s104 : St := child s101 42 2
private theorem h104 : Dead s104 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h101 : Dead s101 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h102
  · exact fun _ => h103
  · exact fun _ => h104
private def s105 : St := child s100 10 1
private def s106 : St := child s105 47 0
private theorem h106 : Dead s106 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s107 : St := child s105 47 2
private theorem h107 : Dead s107 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h105 : Dead s105 := by
  apply splitAt (p:=47) (by decide +kernel)
  · exact fun _ => h106
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s105 47 1 ≠ true)=true)) h)
  · exact fun _ => h107
private def s108 : St := child s100 10 2
private def s109 : St := child s108 42 0
private theorem h109 : Dead s109 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s110 : St := child s108 42 1
private theorem h110 : Dead s110 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s111 : St := child s108 42 2
private theorem h111 : Dead s111 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h108 : Dead s108 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h109
  · exact fun _ => h110
  · exact fun _ => h111
private theorem h100 : Dead s100 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h101
  · exact fun _ => h105
  · exact fun _ => h108
private def s112 : St := child s86 35 2
private def s113 : St := child s112 10 0
private def s114 : St := child s113 42 0
private theorem h114 : Dead s114 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s115 : St := child s113 42 1
private theorem h115 : Dead s115 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s116 : St := child s113 42 2
private theorem h116 : Dead s116 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h113 : Dead s113 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h114
  · exact fun _ => h115
  · exact fun _ => h116
private def s117 : St := child s112 10 1
private theorem h117 : Dead s117 := checked3 (fuel:=134) (M:=small) (ps:=priority) (by decide +kernel)
private def s118 : St := child s112 10 2
private def s119 : St := child s118 42 0
private theorem h119 : Dead s119 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s120 : St := child s118 42 1
private theorem h120 : Dead s120 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private def s121 : St := child s118 42 2
private theorem h121 : Dead s121 := checked3 (fuel:=133) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h118 : Dead s118 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h120
  · exact fun _ => h121
private theorem h112 : Dead s112 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h113
  · exact fun _ => h117
  · exact fun _ => h118
private theorem h86 : Dead s86 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h87
  · exact fun _ => h100
  · exact fun _ => h112
private theorem h29 : Dead s29 := by
  apply splitAt (p:=26) (by decide +kernel)
  · exact fun _ => h30
  · exact fun _ => h59
  · exact fun _ => h86
private theorem h1 : Dead s1 := by
  apply splitAt (p:=57) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h29
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 57 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 30 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 30 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 149 3 := KBand131Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand131Leaf149

namespace KBand131Leaf151
open KBand131Aux KBand131AuxP
private def priority : List Nat := [14,20,54,49,46,40,62,31,53,55,7,9]
private def small : Nat := 0x7fffffffffffffffe
private def pool : Nat := 0x7ffffffffffffffffff007fffffffffffffffe
private def s0 : St := ⟨pool,2^151,2^151,2^151⟩
private def s1 : St := child s0 14 0
private def s2 : St := child s1 20 0
private def s3 : St := child s2 54 0
private def s4 : St := child s3 63 1
private def s5 : St := child s4 49 0
private theorem h5 : Dead s5 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s6 : St := child s4 49 1
private theorem h6 : Dead s6 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s7 : St := child s4 49 2
private theorem h7 : Dead s7 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h4 : Dead s4 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h6
  · exact fun _ => h7
private theorem h3 : Dead s3 := by
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 63 0 ≠ true)=true)) h)
  · exact fun _ => h4
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 63 2 ≠ true)=true)) h)
private def s8 : St := child s2 54 1
private def s9 : St := child s8 49 0
private def s10 : St := child s9 46 0
private theorem h10 : Dead s10 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s11 : St := child s9 46 1
private theorem h11 : Dead s11 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s12 : St := child s9 46 2
private def s13 : St := child s12 40 0
private theorem h13 : Dead s13 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s14 : St := child s12 40 1
private theorem h14 : Dead s14 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s15 : St := child s12 40 2
private theorem h15 : Dead s15 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h12 : Dead s12 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
private theorem h9 : Dead s9 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h10
  · exact fun _ => h11
  · exact fun _ => h12
private def s16 : St := child s8 49 1
private def s17 : St := child s16 48 0
private def s18 : St := child s17 46 0
private theorem h18 : Dead s18 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s19 : St := child s17 46 1
private theorem h19 : Dead s19 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s20 : St := child s17 46 2
private theorem h20 : Dead s20 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h17 : Dead s17 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private def s21 : St := child s16 48 2
private def s22 : St := child s21 46 0
private theorem h22 : Dead s22 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s23 : St := child s21 46 1
private theorem h23 : Dead s23 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s24 : St := child s21 46 2
private theorem h24 : Dead s24 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h21 : Dead s21 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h23
  · exact fun _ => h24
private theorem h16 : Dead s16 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun _ => h17
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s16 48 1 ≠ true)=true)) h)
  · exact fun _ => h21
private def s25 : St := child s8 49 2
private def s26 : St := child s25 46 0
private def s27 : St := child s26 40 0
private theorem h27 : Dead s27 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s28 : St := child s26 40 1
private theorem h28 : Dead s28 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s29 : St := child s26 40 2
private theorem h29 : Dead s29 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h26 : Dead s26 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h28
  · exact fun _ => h29
private def s30 : St := child s25 46 1
private def s31 : St := child s30 51 0
private theorem h31 : Dead s31 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s32 : St := child s30 51 2
private def s33 : St := child s32 40 0
private theorem h33 : Dead s33 := checked3 (fuel:=135) (M:=small) (ps:=priority) (by decide +kernel)
private def s34 : St := child s32 40 1
private theorem h34 : Dead s34 := checked3 (fuel:=135) (M:=small) (ps:=priority) (by decide +kernel)
private def s35 : St := child s32 40 2
private theorem h35 : Dead s35 := checked3 (fuel:=135) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h32 : Dead s32 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h34
  · exact fun _ => h35
private theorem h30 : Dead s30 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s30 51 1 ≠ true)=true)) h)
  · exact fun _ => h32
private def s36 : St := child s25 46 2
private def s37 : St := child s36 56 0
private theorem h37 : Dead s37 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s38 : St := child s36 56 1
private theorem h38 : Dead s38 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h36 : Dead s36 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s36 56 2 ≠ true)=true)) h)
private theorem h25 : Dead s25 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h26
  · exact fun _ => h30
  · exact fun _ => h36
private theorem h8 : Dead s8 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h16
  · exact fun _ => h25
private theorem h2 : Dead s2 := by
  apply splitAt (p:=54) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 54 2 ≠ true)=true)) h)
private def s39 : St := child s1 20 1
private def s40 : St := child s39 54 0
private def s41 : St := child s40 49 0
private def s42 : St := child s41 48 1
private theorem h42 : Dead s42 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s43 : St := child s41 48 2
private def s44 : St := child s43 34 1
private theorem h44 : Dead s44 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s45 : St := child s43 34 2
private theorem h45 : Dead s45 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h43 : Dead s43 := by
  apply splitAt (p:=34) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s43 34 0 ≠ true)=true)) h)
  · exact fun _ => h44
  · exact fun _ => h45
private theorem h41 : Dead s41 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s41 48 0 ≠ true)=true)) h)
  · exact fun _ => h42
  · exact fun _ => h43
private def s46 : St := child s40 49 1
private def s47 : St := child s46 46 0
private theorem h47 : Dead s47 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s48 : St := child s46 46 1
private theorem h48 : Dead s48 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s49 : St := child s46 46 2
private theorem h49 : Dead s49 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h46 : Dead s46 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h48
  · exact fun _ => h49
private def s50 : St := child s40 49 2
private def s51 : St := child s50 46 0
private theorem h51 : Dead s51 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s52 : St := child s50 46 1
private def s53 : St := child s52 40 0
private theorem h53 : Dead s53 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s54 : St := child s52 40 1
private theorem h54 : Dead s54 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s55 : St := child s52 40 2
private theorem h55 : Dead s55 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h52 : Dead s52 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h53
  · exact fun _ => h54
  · exact fun _ => h55
private def s56 : St := child s50 46 2
private theorem h56 : Dead s56 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h50 : Dead s50 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h56
private theorem h40 : Dead s40 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h46
  · exact fun _ => h50
private def s57 : St := child s39 54 1
private def s58 : St := child s57 49 0
private def s59 : St := child s58 46 0
private theorem h59 : Dead s59 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s60 : St := child s58 46 1
private theorem h60 : Dead s60 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s61 : St := child s58 46 2
private def s62 : St := child s61 40 0
private theorem h62 : Dead s62 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s63 : St := child s61 40 1
private theorem h63 : Dead s63 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s64 : St := child s61 40 2
private theorem h64 : Dead s64 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h61 : Dead s61 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h62
  · exact fun _ => h63
  · exact fun _ => h64
private theorem h58 : Dead s58 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h60
  · exact fun _ => h61
private def s65 : St := child s57 49 1
private def s66 : St := child s65 48 0
private theorem h66 : Dead s66 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s67 : St := child s65 48 2
private theorem h67 : Dead s67 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h65 : Dead s65 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun _ => h66
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s65 48 1 ≠ true)=true)) h)
  · exact fun _ => h67
private def s68 : St := child s57 49 2
private def s69 : St := child s68 46 0
private theorem h69 : Dead s69 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s70 : St := child s68 46 1
private theorem h70 : Dead s70 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s71 : St := child s68 46 2
private theorem h71 : Dead s71 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h68 : Dead s68 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h69
  · exact fun _ => h70
  · exact fun _ => h71
private theorem h57 : Dead s57 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h58
  · exact fun _ => h65
  · exact fun _ => h68
private def s72 : St := child s39 54 2
private def s73 : St := child s72 49 0
private def s74 : St := child s73 46 0
private theorem h74 : Dead s74 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s75 : St := child s73 46 1
private def s76 : St := child s75 40 0
private theorem h76 : Dead s76 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s77 : St := child s75 40 1
private theorem h77 : Dead s77 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s78 : St := child s75 40 2
private theorem h78 : Dead s78 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h75 : Dead s75 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private def s79 : St := child s73 46 2
private def s80 : St := child s79 51 0
private theorem h80 : Dead s80 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s81 : St := child s79 51 1
private theorem h81 : Dead s81 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h79 : Dead s79 := by
  apply splitAt (p:=51) (by decide +kernel)
  · exact fun _ => h80
  · exact fun _ => h81
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s79 51 2 ≠ true)=true)) h)
private theorem h73 : Dead s73 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h74
  · exact fun _ => h75
  · exact fun _ => h79
private def s82 : St := child s72 49 1
private def s83 : St := child s82 46 0
private theorem h83 : Dead s83 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s84 : St := child s82 46 1
private theorem h84 : Dead s84 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private def s85 : St := child s82 46 2
private theorem h85 : Dead s85 := checked3 (fuel:=137) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h82 : Dead s82 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun _ => h85
private def s86 : St := child s72 49 2
private def s87 : St := child s86 48 0
private def s88 : St := child s87 46 0
private theorem h88 : Dead s88 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s89 : St := child s87 46 1
private theorem h89 : Dead s89 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s90 : St := child s87 46 2
private theorem h90 : Dead s90 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h87 : Dead s87 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h88
  · exact fun _ => h89
  · exact fun _ => h90
private def s91 : St := child s86 48 1
private def s92 : St := child s91 46 0
private theorem h92 : Dead s92 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s93 : St := child s91 46 1
private theorem h93 : Dead s93 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private def s94 : St := child s91 46 2
private theorem h94 : Dead s94 := checked3 (fuel:=136) (M:=small) (ps:=priority) (by decide +kernel)
private theorem h91 : Dead s91 := by
  apply splitAt (p:=46) (by decide +kernel)
  · exact fun _ => h92
  · exact fun _ => h93
  · exact fun _ => h94
private theorem h86 : Dead s86 := by
  apply splitAt (p:=48) (by decide +kernel)
  · exact fun _ => h87
  · exact fun _ => h91
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s86 48 2 ≠ true)=true)) h)
private theorem h72 : Dead s72 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h73
  · exact fun _ => h82
  · exact fun _ => h86
private theorem h39 : Dead s39 := by
  apply splitAt (p:=54) (by decide +kernel)
  · exact fun _ => h40
  · exact fun _ => h57
  · exact fun _ => h72
private theorem h1 : Dead s1 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h39
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 20 2 ≠ true)=true)) h)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 14 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 14 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 151 3 := KBand131Aux.prime_of (S:=pool) (by decide) (by decide) h0
end KBand131Leaf151
theorem TargetSums.prime_cases_131_151 : TargetSums.prime_cases_131_151.Statement := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact KBand131Leaf131.result
  · exact KBand131Leaf137.result
  · exact KBand131Leaf139.result
  · exact KBand131Leaf149.result
  · exact KBand131Leaf151.result
