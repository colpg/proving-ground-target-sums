import TargetSums.Statements
namespace Z209Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z209Sum
namespace Z209Axis
open Z209Sum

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

end Z209Axis

namespace Z209Aux
open Z209Sum Z209Axis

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

end Z209Aux
namespace Z209Aux
open Z209Sum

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

end Z209Aux
namespace Z209AuxP
open Z209Sum Z209Axis Z209Aux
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
  apply Z209Aux.splitSafe mem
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
  Z209Aux.sound _ _ _ _ _ ps ok
end Z209AuxP
namespace Z209Aux
open Z209Sum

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

end Z209Aux
namespace Z209Aux
open Z209Sum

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

end Z209Aux
namespace Z209Aux
open Z209Sum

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
end Z209Aux

namespace Z209KPalette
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
end Z209KPalette

namespace Z209KPalette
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
  (mask ^^^ (mask-1)).log2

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

end Z209KPalette

namespace Z209KPalette
open Z209Aux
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

end Z209KPalette
namespace Z209KPalette
open Z209Aux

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

end Z209KPalette
namespace Z209KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z209Axis.low (if f=0 then l else f)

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
end Z209KPalette
namespace Palette209
private abbrev u0 : Nat := 0x1ffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe
private abbrev u6 : Nat := 0x20040000100200000000000000000000000000000000000000000
private abbrev u17 : Nat := 0x20000000000000000000000000000000020000000000000000000
private abbrev u18 : Nat := 0x20000000000000000000002004000000000000000000000400000
private abbrev u19 : Nat := 0x20000000000000000000000000000000000040000000000000000
private abbrev u20 : Nat := 0x20000000000000000800000000000000000000000100000000800
private abbrev u21 : Nat := 0x20000000000000000000000000000000000000000100000000000
private abbrev u25 : Nat := 0x20000000000000000000000000000000000000000000200000000
private abbrev u26 : Nat := 0x20000000000000000000002000008000000000000000000000800
private abbrev u130 : Nat := 0x20000000000000000000000000000000000000080000000000000
private abbrev u131 : Nat := 0x20000000000000000000000000000000020040000100000000000
private abbrev u132 : Nat := 0x20000000000000000000000004000010000040000100000000800
private abbrev u133 : Nat := 0x20000000000000000000000000000000000000000100000400000
private abbrev u134 : Nat := 0x20000000000000000000000004000000020040000000000000000
private abbrev u135 : Nat := 0x20000000000000000000000000008010000000000100000000000
private abbrev u136 : Nat := 0x20000000000000000000000000008000000040000000000000000
private abbrev u137 : Nat := 0x20000000000000000000002000008000000000080000000000000
private abbrev u138 : Nat := 0x20000000000000400000000004000010000000080000000000000
private abbrev u139 : Nat := 0x20000000000000000800000000000000000000080100000000000
private abbrev u140 : Nat := 0x20000000000200400000000004000000000000000000000000000
private abbrev u141 : Nat := 0x20000080100000400000000000000000020040080100000000000
private abbrev u142 : Nat := 0x20000000000000000000000000000000000000000000000400800
private abbrev u143 : Nat := 0x20040080100000000000000000000000000000000100200000000
private abbrev u144 : Nat := 0x20000000000000000000000000000010020000000000000000000
private abbrev u145 : Nat := 0x20000000000000000800000000008000000000080000000000800
private abbrev u146 : Nat := 0x20000000000000400000000000000000000040000000000000800
private abbrev u147 : Nat := 0x20000000000000000000000000000000020000080100000000000
private abbrev u148 : Nat := 0x20000000000000000001000000000000000040000100200000000
private abbrev u149 : Nat := 0x20000000000000000000000000000000000000000000000400000
private abbrev u150 : Nat := 0x20000000000000000000000000008000000000000000000000800
private abbrev u151 : Nat := 0x20040000000000000000000000000000000000000000200400000
private abbrev u152 : Nat := 0x20000000000000000000002000000000000040000000000400800
private abbrev u153 : Nat := 0x20000000000000000800000000000010000000000000200400800
private abbrev u154 : Nat := 0x20000080000000000001002000000000000000000000000000000
private abbrev u155 : Nat := 0x20000000000000000000000000008000020000080000000000000
private abbrev u156 : Nat := 0x20000000000000000001000000000000000000000000200400000
private abbrev u157 : Nat := 0x20000000000000400001002000008000000000000000000000000
private abbrev u158 : Nat := 0x20000000000000000000000000000010000000080000200000000
private abbrev u159 : Nat := 0x20000000000000000000002000000000020000000000000000800
private abbrev u160 : Nat := 0x20000000000000000001000000008010000000000000000000000
private abbrev u161 : Nat := 0x20000000000000000000000000008010000000000000000400000
private abbrev u162 : Nat := 0x20000080000000000801000004000000000000000000000000000
private abbrev u163 : Nat := 0x20000000000000000000000000000000000000080000000000800
private abbrev u164 : Nat := 0x20000000000000400001000000000000000040000000000000000
private abbrev u165 : Nat := 0x20040000000000000000000004008000020040000000200000000
private abbrev u166 : Nat := 0x20000000000000000000000000000010020000000100000000000
private abbrev u167 : Nat := 0x20000000000000000000000000008010000000080000000400800
private abbrev u168 : Nat := 0x20000000000000400000000004000000000000080000000000000
private abbrev u169 : Nat := 0x20000000100000000000000004000000000000000000000000000
private abbrev u170 : Nat := 0x20000000000000000000000000000010000000000000000000800
private abbrev u171 : Nat := 0x20000000000000000000000000000010000040000000200000000
private abbrev u172 : Nat := 0x20000000000000000001000000000010000000000000000000000
private abbrev u173 : Nat := 0x20000000000200000000000000000010000000000100000400000
private abbrev u174 : Nat := 0x20000000000000000000000000000010000040080000200000000
private abbrev u175 : Nat := 0x20000000000000000000000000008000020000080000000000800
private abbrev u176 : Nat := 0x20000000000000400000000000000000000000000100000000000
private abbrev u177 : Nat := 0x20000000000000000000000000008000000040000100200400800
private abbrev u178 : Nat := 0x20000000000000000800000004000000000000080100000400800
private abbrev u179 : Nat := 0x20040080100000400801000000000000000000000000000000000
private abbrev u180 : Nat := 0x20000000000000000001000000000010000040000000000000800
private abbrev u181 : Nat := 0x20000000000000000800000004000000000000000000000000000
private abbrev u182 : Nat := 0x20000000000000000800002000000000020000000000000000800
private abbrev u183 : Nat := 0x20000000000000000000000004000010000000080000000000800
private abbrev u184 : Nat := 0x20000000000000000000002000008000000000000000200000800
private abbrev u185 : Nat := 0x20000000000000000001002000000000000000000000000000000
private abbrev u186 : Nat := 0x20000080000000000800002000008000020000080100200400800
private abbrev u187 : Nat := 0x20000000000200400001000004000010020040080100200400800
private abbrev u188 : Nat := 0x20000000000000400001000004000010020040080100200400800
private abbrev u189 : Nat := 0x20000080000200000800002000008000020000080000200000800
private abbrev u190 : Nat := 0x20000000000000000000000000000000000040080000000000000
private abbrev u191 : Nat := 0x20000000000000400800000000000000000040000100000000800
private abbrev u192 : Nat := 0x20000000000000000801000000000010000040000100200400800
private abbrev u193 : Nat := 0x20000000000200000000002000000000020040000000200400000
private abbrev u194 : Nat := 0x20000080000200400800000000000000000000000000000000000
private abbrev u195 : Nat := 0x20000000000000000000000000000010000040000100200000000
private abbrev u196 : Nat := 0x20000000000000000800002000000000000000080100000400800
private abbrev u197 : Nat := 0x20000080000200000800000004000010000000000000000000000
private abbrev u198 : Nat := 0x20000000000200000000002000000000020000000000200000800
private abbrev u199 : Nat := 0x20040000000000000000000000008000020000000000000000000
private abbrev u200 : Nat := 0x20000000000200000801000000008010000040080100200400800
private abbrev u201 : Nat := 0x20000000100000400000002004000010020040080100200400800
private abbrev u202 : Nat := 0x20040080100000000000000000000000000000000000000000000
private abbrev u203 : Nat := 0x20000000000200000800002000008000020000080000200400800
private abbrev u204 : Nat := 0x20000080000000400001000004000010020040080100200400800
end Palette209
open Palette209
namespace Palette209
def rules : List Z209KPalette.Rule := [
  Z209KPalette.Rule.mk 0x80020 0x800d0 0x80552,
  Z209KPalette.Rule.mk 0x80014 0x804c0 0x80310,
  Z209KPalette.Rule.mk 0x80240 0x80a20 0x84520,
  Z209KPalette.Rule.mk 0x82030 0x8c400 0xb40f0,
  Z209KPalette.Rule.mk 0x80006 0x80008 0xf0018,
  Z209KPalette.Rule.mk 0x80180 0x82222 0x84042,
  Z209KPalette.Rule.mk 0x80080 0x800b0 0x81058,
  Z209KPalette.Rule.mk 0x80004 0x80202 0xc000c,
  Z209KPalette.Rule.mk 0x80846 0x8210e 0xa1800,
  Z209KPalette.Rule.mk 0x802a0 0x8100c 0x85a00,
  Z209KPalette.Rule.mk 0x80128 0x80882 0x81300,
  Z209KPalette.Rule.mk 0x8a39e 0xc0600 0x91b7e,
  Z209KPalette.Rule.mk 0x80304 0x80c04 0xa3400,
  Z209KPalette.Rule.mk 0x80022 0x85040 0xc06c8,
  Z209KPalette.Rule.mk 0x80040 0x80040 0x80190,
  Z209KPalette.Rule.mk 0x80500 0x80a02 0xcb600,
  Z209KPalette.Rule.mk 0x80aa2 0x8559a 0xd8006,
  Z209KPalette.Rule.mk 0x80300 0x81c78 0x884ea,
  Z209KPalette.Rule.mk 0x80326 0x84420 0x90400,
  Z209KPalette.Rule.mk 0x80102 0x80148 0x82012,
  Z209KPalette.Rule.mk 0x80a02 0x81100 0x88114,
  Z209KPalette.Rule.mk 0x80168 0x802a2 0x84010,
  Z209KPalette.Rule.mk 0x80010 0x80010 0x80c04,
  Z209KPalette.Rule.mk 0x8025e 0x82436 0xf7000,
  Z209KPalette.Rule.mk 0x81142 0x82400 0x82882,
  Z209KPalette.Rule.mk 0x80522 0x80a0a 0x81800,
  Z209KPalette.Rule.mk 0x8232e 0x84cf6 0xfe000,
  Z209KPalette.Rule.mk 0xa2abe 0x8d5fe 0xd8000,
  Z209KPalette.Rule.mk 0x80008 0x8019e 0x8418c,
  Z209KPalette.Rule.mk 0xa2800 0x9136e 0xc66fe,
  Z209KPalette.Rule.mk 0x855fe 0xaaaaa 0xd8000,
  Z209KPalette.Rule.mk 0x80060 0x82012 0x86052,
  Z209KPalette.Rule.mk 0x8315e 0x888cc 0xae000,
  Z209KPalette.Rule.mk 0x80158 0x82836 0xaa500,
  Z209KPalette.Rule.mk 0x873de 0x90dfc 0xff000,
  Z209KPalette.Rule.mk 0x90bde 0xaa57e 0xc3000,
  Z209KPalette.Rule.mk 0x80080 0x8888a 0xc0280,
  Z209KPalette.Rule.mk 0x8b37e 0x94dfe 0xf0000,
  Z209KPalette.Rule.mk 0x8539e 0xaa000 0xd8ffe,
  Z209KPalette.Rule.mk 0x82a2a 0x845fa 0xfe000,
  Z209KPalette.Rule.mk 0x8aaae 0xa55fe 0xd8000]
end Palette209
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette209
open Z209KPalette
private theorem h3 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xfe000 0x80000 0x80000 := walk_sound (bits:=6) 14 _ _ _ _ 0x82040405041818e8e8e828e890302a6406a242c2d3c58585859a89090b0b0b0b0695124322a001d3c083838383a0830707070b0a00d3c3838385830b020165405a06004047407c641f0098f882640c42d0f030133e0c818f80b47cb41680647c11220e8c47c441b018281e1201911024e832260e864140060a048c80c8283e1a0069d1883a0 0 (by decide +kernel) 19
private theorem h6 : ¬Fits (Miss 19 rules) 19 0x6ffe0 0xff000 0x90000 0x80008 := walk_sound (bits:=6) 12 _ _ _ _ 0x178101451a1a3a2f120a028c800cbc484819789090d024240424743a3a01a140c064940092f12126a040424741a5e24343434062a0123a0101015190540347c640544400d1900b4f878048480 0 (by decide +kernel) 19
private theorem h7 : ¬Fits (Miss 19 rules) 19 0x6ffe0 0xf0000 0x99000 0x80008 := walk_sound (bits:=6) 12 _ _ _ _ 0x1d023a1285050525022220c240485090481d1d010601604042c48e8e8162c4848e80190f028905a340a320289018034e9d02205a0c00480bc4824480d0d7e1e0061200c8a8900 0 (by decide +kernel) 19
private theorem h8 : ¬Fits (Miss 19 rules) 19 0x6ffe0 0xf0000 0x90000 0x88008 := walk_sound (bits:=6) 14 _ _ _ _ 0x3a3474681a0404747405c4818181803408e834a069406940d2806892d1d12062402c58909091d0582502665a05064941998481448230505460404b121a3a741a0c74e8160c7474e82c481818e9d04a1245830b163c48082c7890100b1206061624242c48480948832d1681281d0a01206604cc08324e5a3306660c2d2d0e891696968088311060309019d0051a24990316040012f121225120121203010493afc07419681915120e9680 0 (by decide +kernel) 19
private theorem h5 : ¬Fits (Miss 19 rules) 19 0x6fff0 0xf0000 0x90000 0x80008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h4 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xf0000 0x90000 0x80000 := by
  apply split (p:=16) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xf0000 : Nat).testBit 16 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x90000 : Nat).testBit 16 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h5
private theorem h2 : ¬Fits (Miss 19 rules) 19 0x7fff8 0xf0000 0x80000 0x80000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h11 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xdd800 0xa0000 0x80000 := walk_sound (bits:=6) 14 _ _ _ _ 0xcc2898046811d00933a00a0613b902a140cc79b16198695160140c3a0a850131501407c1d05000ccca8d80c6c4a2c94580d4e2a151a2a341a3a002028020a00803a1a3a1f1a0311d00 0 (by decide +kernel) 19
private theorem h12 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xd8000 0xaa000 0x80000 := walk_sound (bits:=6) 15 _ _ _ _ 0xf020a1e34346c1604043a6e68185811d05a64180501a2c58d1e0b1a3c2487a84f508843d087a1108047a10f422102d59581649242d580a912408d4d2481504a2c3e1f16068107c082d2b00c8081520e993a0327e9c0808145a65682702d07c08080c58828d1e0a2907c0e8683a0 0 (by decide +kernel) 19
private theorem h13 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xd8000 0xa0000 0x88000 := walk_sound (bits:=6) 15 _ _ _ _ 0x30300dc7a10f4221008582868f421e8442011e843d0884035206a402d396803053a054280f830e8a800c9819500c080ce818f05142a284421e02163cac0a9203163c2c08781012830b020316040541d5ab40e8d0206810300fad1a03c141d000c0674e83a3103018f02030207c189696818187c03e0980 0 (by decide +kernel) 19
private theorem h10 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xd8000 0xa0000 0x80000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact h13
private theorem h15 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xcc000 0xb4000 0x80000 := walk_sound (bits:=6) 15 _ _ _ _ 0xf2626741d3a1e741e223c0b558f05a4a3c04111e0c7801a3c04c141502d020b46016835a5478b01a05801c781c1c18e85a742d0a1680f051d05a7c2a75c800 0 (by decide +kernel) 19
private theorem h16 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xc0000 0xbf400 0x80000 := walk_sound (bits:=6) 12 _ _ _ _ 0x1d02640183a341a6403a0c0301501060285a74083a04c810013050140c8034980c150130a1a002801d1d191d00 0 (by decide +kernel) 19
private theorem h17 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xc0000 0xb4000 0x88000 := walk_sound (bits:=6) 15 _ _ _ _ 0x402168b4068070e07a50300e542c38180c010a5a00872d0e0018b26261d11061245c1858b0216041681e4c7806423063a3a490a0b409804418783c0f2a041e8c182d260983a744c580560c2cac7958f018583ab53968b05614945818b06604ac06015aac583c580941e3a4a01a3dc87414a878e951e9c2a3d380f4e0494903151e00 0 (by decide +kernel) 19
private theorem h14 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xc0000 0xb4000 0x80000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h15
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact h17
private theorem h19 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xcc000 0xa0000 0x90000 := walk_sound (bits:=6) 14 _ _ _ _ 0x1414168168d720a05560ead0a02a150272152a049c2d00a74ace800206130f1e0060d281a500c0a501a5014a00c0d4e2a360d1e1a3c3a1a3c347874360521e6c169d0604021d006942a0d383006058e805a03cc40780994601500f87c0 0 (by decide +kernel) 19
private theorem h20 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xc0000 0xaa000 0x90000 := walk_sound (bits:=6) 15 _ _ _ _ 0x14040342802c58d0b1a05a48471a2a72e4e47879c8f0f1c8b0f39161e0581601160651c0938a812723811d0040e9d161d3a3a2c1e745a0408f011e0e83c5800a3a75f810106bf02020640e80601947024e2a0c049c72040c010a0080c3020034ac29585158d76562b06634cc68cd599ab02cacac355958068d05064a538e8e80 0 (by decide +kernel) 19
private theorem h21 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xc0000 0xa0000 0x99000 := walk_sound (bits:=6) 13 _ _ _ _ 0x1300ea300ea316340018b262600ca805006a4181d3a0023c013a0b41d02009d00ac1bb0376029587418c41bb03761881d060614190663434014a80 0 (by decide +kernel) 19
private theorem h18 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xc0000 0xa0000 0x90000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h9 : ¬Fits (Miss 19 rules) 19 0x7fff8 0xc0000 0xa0000 0x80000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h18
private theorem h1 : ¬Fits (Miss 19 rules) 19 0x7fffc 0xc0000 0x80000 0x80000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h0 : ¬Fits (Miss 19 rules) 19 0x7fffe 0x80000 0x80000 0x80000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem coverage (f : Nat → Fin 3) (no : ¬TargetSums.Represented 19 f) : ∃ r∈rules,Has 19 f r := covering h0 f no
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part0Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [4,8,12,16,20]
private def s0 : St := ⟨u0,u130,u131,u132⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u130 u131 u132 := h0
end Chunk209Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked0 : ¬Possible u0 u130 u131 u132 := Chunk209Part0Cap3200.result
theorem ans0 : ¬Possible (outside 11 209) (spread 19 11 0x80020) (spread 19 11 0x800d0) (spread 19 11 0x80552) := checked0
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part1Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,1,23]
private def s0 : St := ⟨u0,u133,u134,u135⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u133 u134 u135 := h0
end Chunk209Part1Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked1 : ¬Possible u0 u133 u134 u135 := Chunk209Part1Cap3200.result
theorem ans1 : ¬Possible (outside 11 209) (spread 19 11 0x80014) (spread 19 11 0x804c0) (spread 19 11 0x80310) := checked1
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part2Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [9,18,27,36,45]
private def s0 : St := ⟨u0,u136,u137,u138⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u136 u137 u138 := h0
end Chunk209Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked2 : ¬Possible u0 u136 u137 u138 := Chunk209Part2Cap3200.result
theorem ans2 : ¬Possible (outside 11 209) (spread 19 11 0x80240) (spread 19 11 0x80a20) (spread 19 11 0x84520) := checked2
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part3Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40]
private def s0 : St := ⟨u0,u139,u140,u141⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u139 u140 u141 := h0
end Chunk209Part3Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked3 : ¬Possible u0 u139 u140 u141 := Chunk209Part3Cap3200.result
theorem ans3 : ¬Possible (outside 11 209) (spread 19 11 0x82030) (spread 19 11 0x8c400) (spread 19 11 0xb40f0) := checked3
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part4Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [2,4,6,8,10]
private def s0 : St := ⟨u0,u142,u25,u143⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u142 u25 u143 := h0
end Chunk209Part4Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked4 : ¬Possible u0 u142 u25 u143 := Chunk209Part4Cap3200.result
theorem ans4 : ¬Possible (outside 11 209) (spread 19 11 0x80006) (spread 19 11 0x80008) (spread 19 11 0xf0018) := checked4
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part5Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [2,4,6,8,10]
private def s0 : St := ⟨u0,u144,u145,u146⟩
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
private theorem h5 : Dead s5 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u144 u145 u146 := h0
end Chunk209Part5Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked5 : ¬Possible u0 u144 u145 u146 := Chunk209Part5Cap3200.result
theorem ans5 : ¬Possible (outside 11 209) (spread 19 11 0x80180) (spread 19 11 0x82222) (spread 19 11 0x84042) := checked5
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part6Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40]
private def s0 : St := ⟨u0,u17,u147,u148⟩
private def s1 : St := child s0 4 0
private def s2 : St := child s1 8 0
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 8 1
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 8 2
private theorem h4 : Dead s4 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 4 1
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 4 2
private theorem h6 : Dead s6 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u17 u147 u148 := h0
end Chunk209Part6Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked6 : ¬Possible u0 u17 u147 u148 := Chunk209Part6Cap3200.result
theorem ans6 : ¬Possible (outside 11 209) (spread 19 11 0x80080) (spread 19 11 0x800b0) (spread 19 11 0x81058) := checked6
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part7Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [2,4,6,8,10]
private def s0 : St := ⟨u0,u149,u150,u151⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 1
private theorem h5 : Dead s5 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u149 u150 u151 := h0
end Chunk209Part7Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked7 : ¬Possible u0 u149 u150 u151 := Chunk209Part7Cap3200.result
theorem ans7 : ¬Possible (outside 11 209) (spread 19 11 0x80004) (spread 19 11 0x80202) (spread 19 11 0xc000c) := checked7
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part8Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30]
private def s0 : St := ⟨u0,u152,u153,u154⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private def s4 : St := child s3 6 0
private theorem h4 : Dead s4 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 6 1
private theorem h5 : Dead s5 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 6 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u152 u153 u154 := h0
end Chunk209Part8Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked8 : ¬Possible u0 u152 u153 u154 := Chunk209Part8Cap3200.result
theorem ans8 : ¬Possible (outside 11 209) (spread 19 11 0x80846) (spread 19 11 0x8210e) (spread 19 11 0xa1800) := checked8
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part9Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50]
private def s0 : St := ⟨u0,u155,u156,u157⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u155 u156 u157 := h0
end Chunk209Part9Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked9 : ¬Possible u0 u155 u156 u157 := Chunk209Part9Cap3200.result
theorem ans9 : ¬Possible (outside 11 209) (spread 19 11 0x802a0) (spread 19 11 0x8100c) (spread 19 11 0x85a00) := checked9
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part10Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [5,10,15,20,25,1,12,2,23,21]
private def s0 : St := ⟨u0,u158,u159,u160⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u158 u159 u160 := h0
end Chunk209Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked10 : ¬Possible u0 u158 u159 u160 := Chunk209Part10Cap3200.result
theorem ans10 : ¬Possible (outside 11 209) (spread 19 11 0x80128) (spread 19 11 0x80882) (spread 19 11 0x81300) := checked10
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked11 : ¬Possible u0 0x20000000000200000800000000008010020000000100200400800 0x20040000000000000000000004008000000000000000000000000 0x20000000100000000001002000008010000040080100200400800 := Z209Aux.sound 17 _ _ _ _ [9,18,27,36,45,54,63] (by decide +kernel)
theorem ans11 : ¬Possible (outside 11 209) (spread 19 11 0x8a39e) (spread 19 11 0xc0600) (spread 19 11 0x91b7e) := checked11
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part12Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [1,2,3,4,5,12,10,23,21,34]
private def s0 : St := ⟨u0,u161,u18,u162⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=70) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=54) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private theorem h6 : Dead s6 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u161 u18 u162 := h0
end Chunk209Part12Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked12 : ¬Possible u0 u161 u18 u162 := Chunk209Part12Cap3200.result
theorem ans12 : ¬Possible (outside 11 209) (spread 19 11 0x80304) (spread 19 11 0x80c04) (spread 19 11 0xa3400) := checked12
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part13Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [5,10,15,20,25]
private def s0 : St := ⟨u0,u163,u164,u165⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u163 u164 u165 := h0
end Chunk209Part13Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked13 : ¬Possible u0 u163 u164 u165 := Chunk209Part13Cap3200.result
theorem ans13 : ¬Possible (outside 11 209) (spread 19 11 0x80022) (spread 19 11 0x85040) (spread 19 11 0xc06c8) := checked13
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part14Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,u19,u19,u166⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 2
private def s6 : St := child s5 4 0
private theorem h6 : Dead s6 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 4 2
private theorem h7 : Dead s7 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h6
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 4 1 ≠ true)=true)) h)
  · exact fun _ => h7
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 2 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u19 u19 u166 := h0
end Chunk209Part14Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked14 : ¬Possible u0 u19 u19 u166 := Chunk209Part14Cap3200.result
theorem ans14 : ¬Possible (outside 11 209) (spread 19 11 0x80040) (spread 19 11 0x80040) (spread 19 11 0x80190) := checked14
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked15 : ¬Possible u0 0x20000000000000000000000004000010000000000000000000000 u26 0x20040000000200000801000004008000000000000000000000000 := Z209Aux.sound 32 _ _ _ _ [9,18,27,36,45,54,63,72,81,90] (by decide +kernel)
theorem ans15 : ¬Possible (outside 11 209) (spread 19 11 0x80500) (spread 19 11 0x80a02) (spread 19 11 0xcb600) := checked15
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked16 : ¬Possible u0 0x20000000000000000000002000008000020000080000000000800 0x20000000000000400001000004000010020000000100200000800 0x20040000100200000000000000000000000000000000000400800 := Z209Aux.sound 21 _ _ _ _ [2,4,6,8,10,1,12,23,21] (by decide +kernel)
theorem ans16 : ¬Possible (outside 11 209) (spread 19 11 0x80aa2) (spread 19 11 0x8559a) (spread 19 11 0xd8006) := checked16
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked17 : ¬Possible u0 0x20000000000000000000000000008010000000000000000000000 0x20000000000000000001002004000000000040080100200000000 0x20000000000200000000000004000000020040080000200000800 := Z209Aux.sound 18 _ _ _ _ [9,18,27,36,45,1,12,10] (by decide +kernel)
theorem ans17 : ¬Possible (outside 11 209) (spread 19 11 0x80300) (spread 19 11 0x81c78) (spread 19 11 0x884ea) := checked17
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part18Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,1,12]
private def s0 : St := ⟨u0,u167,u168,u169⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private def s4 : St := child s3 10 0
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 10 1
private theorem h5 : Dead s5 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 10 2
private theorem h6 : Dead s6 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u167 u168 u169 := h0
end Chunk209Part18Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked18 : ¬Possible u0 u167 u168 u169 := Chunk209Part18Cap3200.result
theorem ans18 : ¬Possible (outside 11 209) (spread 19 11 0x80326) (spread 19 11 0x84420) (spread 19 11 0x90400) := checked18
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part19Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u170,u171,u20⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u170 u171 u20 := h0
end Chunk209Part19Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked19 : ¬Possible u0 u170 u171 u20 := Chunk209Part19Cap3200.result
theorem ans19 : ¬Possible (outside 11 209) (spread 19 11 0x80102) (spread 19 11 0x80148) (spread 19 11 0x82012) := checked19
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part20Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [1,2,3,4,5,12,10,23,21,34]
private def s0 : St := ⟨u0,u26,u172,u173⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u26 u172 u173 := h0
end Chunk209Part20Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked20 : ¬Possible u0 u26 u172 u173 := Chunk209Part20Cap3200.result
theorem ans20 : ¬Possible (outside 11 209) (spread 19 11 0x80a02) (spread 19 11 0x81100) (spread 19 11 0x88114) := checked20
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part21Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [1,12,10,2,23,21,3,34,32]
private def s0 : St := ⟨u0,u174,u175,u176⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u174 u175 u176 := h0
end Chunk209Part21Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked21 : ¬Possible u0 u174 u175 u176 := Chunk209Part21Cap3200.result
theorem ans21 : ¬Possible (outside 11 209) (spread 19 11 0x80168) (spread 19 11 0x802a2) (spread 19 11 0x84010) := checked21
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part22Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,u21,u21,u18⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 2
private theorem h5 : Dead s5 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 2 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u21 u21 u18 := h0
end Chunk209Part22Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked22 : ¬Possible u0 u21 u21 u18 := Chunk209Part22Cap3200.result
theorem ans22 : ¬Possible (outside 11 209) (spread 19 11 0x80010) (spread 19 11 0x80010) (spread 19 11 0x80c04) := checked22
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part23Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40]
private def s0 : St := ⟨u0,u177,u178,u179⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u177 u178 u179 := h0
end Chunk209Part23Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked23 : ¬Possible u0 u177 u178 u179 := Chunk209Part23Cap3200.result
theorem ans23 : ¬Possible (outside 11 209) (spread 19 11 0x8025e) (spread 19 11 0x82436) (spread 19 11 0xf7000) := checked23
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part24Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [1,2,3,4,5,12,10,23,21,34]
private def s0 : St := ⟨u0,u180,u181,u182⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private def s3 : St := child s2 2 0
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 2 1
private theorem h4 : Dead s4 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 2 2
private theorem h5 : Dead s5 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 1 2
private theorem h6 : Dead s6 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u180 u181 u182 := h0
end Chunk209Part24Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked24 : ¬Possible u0 u180 u181 u182 := Chunk209Part24Cap3200.result
theorem ans24 : ¬Possible (outside 11 209) (spread 19 11 0x81142) (spread 19 11 0x82400) (spread 19 11 0x82882) := checked24
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part25Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [1,2,3,4,5,6,7,8,9,10,12,23,21,34]
private def s0 : St := ⟨u0,u183,u184,u185⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private def s7 : St := child s6 3 0
private theorem h7 : Dead s7 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 3 1
private theorem h8 : Dead s8 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 3 2
private theorem h9 : Dead s9 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h3 : Dead s3 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u183 u184 u185 := h0
end Chunk209Part25Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked25 : ¬Possible u0 u183 u184 u185 := Chunk209Part25Cap3200.result
theorem ans25 : ¬Possible (outside 11 209) (spread 19 11 0x80522) (spread 19 11 0x80a0a) (spread 19 11 0x81800) := checked25
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked26 : ¬Possible u0 0x20000000000000000800000000008010000000080000200400800 0x20000000000000400000002004000000020040080100000400800 0x20040080100200400800000000000000000000000000000000000 := Z209Aux.sound 27 _ _ _ _ [7,14,21,28,35,42,49,56,63,70,1,12,10] (by decide +kernel)
theorem ans26 : ¬Possible (outside 11 209) (spread 19 11 0x8232e) (spread 19 11 0x84cf6) (spread 19 11 0xfe000) := checked26
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part27Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70]
private def s0 : St := ⟨u0,u186,u187,u6⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u186 u187 u6 := h0
end Chunk209Part27Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked27 : ¬Possible u0 u186 u187 u6 := Chunk209Part27Cap3200.result
theorem ans27 : ¬Possible (outside 11 209) (spread 19 11 0xa2abe) (spread 19 11 0x8d5fe) (spread 19 11 0xd8000) := checked27
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked28 : ¬Possible u0 u25 0x20000000000000000000000000000010020000000100200400800 0x20000000000000400000000000000010020000000000200400000 := Z209Aux.sound 19 _ _ _ _ [1,2,3,4,5,12,10,23,21,34] (by decide +kernel)
theorem ans28 : ¬Possible (outside 11 209) (spread 19 11 0x80008) (spread 19 11 0x8019e) (spread 19 11 0x8418c) := checked28
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked29 : ¬Possible u0 0x20000080000000000800002000000000000000000000000000000 0x20000000100000000001000000008010000040080000200400800 0x20040000000000400800000004008000020040080100200400800 := Z209Aux.sound 24 _ _ _ _ [7,14,21,28,35,1,12,10] (by decide +kernel)
theorem ans29 : ¬Possible (outside 11 209) (spread 19 11 0xa2800) (spread 19 11 0x9136e) (spread 19 11 0xc66fe) := checked29
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part30Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70]
private def s0 : St := ⟨u0,u188,u189,u6⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u188 u189 u6 := h0
end Chunk209Part30Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked30 : ¬Possible u0 u188 u189 u6 := Chunk209Part30Cap3200.result
theorem ans30 : ¬Possible (outside 11 209) (spread 19 11 0x855fe) (spread 19 11 0xaaaaa) (spread 19 11 0xd8000) := checked30
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part31Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u190,u20,u191⟩
private def s1 : St := child s0 1 0
private def s2 : St := child s1 2 0
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 2 1
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 2 2
private theorem h4 : Dead s4 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 1 1
private theorem h5 : Dead s5 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 1 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u190 u20 u191 := h0
end Chunk209Part31Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked31 : ¬Possible u0 u190 u20 u191 := Chunk209Part31Cap3200.result
theorem ans31 : ¬Possible (outside 11 209) (spread 19 11 0x80060) (spread 19 11 0x82012) (spread 19 11 0x86052) := checked31
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part32Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70]
private def s0 : St := ⟨u0,u192,u193,u194⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u192 u193 u194 := h0
end Chunk209Part32Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked32 : ¬Possible u0 u192 u193 u194 := Chunk209Part32Cap3200.result
theorem ans32 : ¬Possible (outside 11 209) (spread 19 11 0x8315e) (spread 19 11 0x888cc) (spread 19 11 0xae000) := checked32
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part33Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32]
private def s0 : St := ⟨u0,u195,u196,u197⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u195 u196 u197 := h0
end Chunk209Part33Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked33 : ¬Possible u0 u195 u196 u197 := Chunk209Part33Cap3200.result
theorem ans33 : ¬Possible (outside 11 209) (spread 19 11 0x80158) (spread 19 11 0x82836) (spread 19 11 0xaa500) := checked33
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked34 : ¬Possible u0 0x20000000000000400801000000008010020040000100200400800 0x20000000100000000000002004000010020040080100200400000 0x20040080100200400801000000000000000000000000000000000 := Z209Aux.sound 29 _ _ _ _ [7,14,21,28,35,42,49] (by decide +kernel)
theorem ans34 : ¬Possible (outside 11 209) (spread 19 11 0x873de) (spread 19 11 0x90dfc) (spread 19 11 0xff000) := checked34
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked35 : ¬Possible u0 0x20000000100000000000002000008010020040000100200400800 0x20000080000200000800000004000010000040080100200400800 0x20040000000000000801000000000000000000000000000000000 := Z209Aux.sound 22 _ _ _ _ [9,18,27,36,45] (by decide +kernel)
theorem ans35 : ¬Possible (outside 11 209) (spread 19 11 0x90bde) (spread 19 11 0xaa57e) (spread 19 11 0xc3000) := checked35
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part36Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30]
private def s0 : St := ⟨u0,u17,u198,u199⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u17 u198 u199 := h0
end Chunk209Part36Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked36 : ¬Possible u0 u17 u198 u199 := Chunk209Part36Cap3200.result
theorem ans36 : ¬Possible (outside 11 209) (spread 19 11 0x80080) (spread 19 11 0x8888a) (spread 19 11 0xc0280) := checked36
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part37Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [8,16,24,32,40,48,56,64,72]
private def s0 : St := ⟨u0,u200,u201,u202⟩
private def s1 : St := child s0 8 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 8 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 8 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u200 u201 u202 := h0
end Chunk209Part37Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked37 : ¬Possible u0 u200 u201 u202 := Chunk209Part37Cap3200.result
theorem ans37 : ¬Possible (outside 11 209) (spread 19 11 0x8b37e) (spread 19 11 0x94dfe) (spread 19 11 0xf0000) := checked37
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked38 : ¬Possible u0 0x20000000000000400001000000008010020000000100200400800 0x20000080000200000800000000000000000000000000000000000 0x20040000100200000000002004008010020040080100200400800 := Z209Aux.sound 23 _ _ _ _ [9,18,27,36,45,54,63,72,81,90] (by decide +kernel)
theorem ans38 : ¬Possible (outside 11 209) (spread 19 11 0x8539e) (spread 19 11 0xaa000) (spread 19 11 0xd8ffe) := checked38
end Palette209
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked39 : ¬Possible u0 0x20000000000000000800002000008000000000080000200000800 0x20000000000000400000000004000010020040080100200000800 0x20040080100200400800000000000000000000000000000000000 := Z209Aux.sound 28 _ _ _ _ [9,18,27,36,45,54,63,72,81,90] (by decide +kernel)
theorem ans39 : ¬Possible (outside 11 209) (spread 19 11 0x82a2a) (spread 19 11 0x845fa) (spread 19 11 0xfe000) := checked39
end Palette209
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk209Part40Cap3200
open Z209Aux Z209AuxP Z209Axis Z209Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70]
private def s0 : St := ⟨u0,u203,u204,u6⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u203 u204 u6 := h0
end Chunk209Part40Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette209
open Z209Aux Z209KPalette
private theorem checked40 : ¬Possible u0 u203 u204 u6 := Chunk209Part40Cap3200.result
theorem ans40 : ¬Possible (outside 11 209) (spread 19 11 0x8aaae) (spread 19 11 0xa55fe) (spread 19 11 0xd8000) := checked40
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
def group0 : List Rule := [Rule.mk 0x80020 0x800d0 0x80552,Rule.mk 0x80014 0x804c0 0x80310,Rule.mk 0x80240 0x80a20 0x84520,Rule.mk 0x82030 0x8c400 0xb40f0,Rule.mk 0x80006 0x80008 0xf0018,Rule.mk 0x80180 0x82222 0x84042,Rule.mk 0x80080 0x800b0 0x81058,Rule.mk 0x80004 0x80202 0xc000c]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 11 209) (spread 19 11 r.a) (spread 19 11 r.b) (spread 19 11 r.c) := by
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
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
def group8 : List Rule := [Rule.mk 0x80846 0x8210e 0xa1800,Rule.mk 0x802a0 0x8100c 0x85a00,Rule.mk 0x80128 0x80882 0x81300,Rule.mk 0x8a39e 0xc0600 0x91b7e,Rule.mk 0x80304 0x80c04 0xa3400,Rule.mk 0x80022 0x85040 0xc06c8,Rule.mk 0x80040 0x80040 0x80190,Rule.mk 0x80500 0x80a02 0xcb600]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 11 209) (spread 19 11 r.a) (spread 19 11 r.b) (spread 19 11 r.c) := by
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
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
def group16 : List Rule := [Rule.mk 0x80aa2 0x8559a 0xd8006,Rule.mk 0x80300 0x81c78 0x884ea,Rule.mk 0x80326 0x84420 0x90400,Rule.mk 0x80102 0x80148 0x82012,Rule.mk 0x80a02 0x81100 0x88114,Rule.mk 0x80168 0x802a2 0x84010,Rule.mk 0x80010 0x80010 0x80c04,Rule.mk 0x8025e 0x82436 0xf7000]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 11 209) (spread 19 11 r.a) (spread 19 11 r.b) (spread 19 11 r.c) := by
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
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
def group24 : List Rule := [Rule.mk 0x81142 0x82400 0x82882,Rule.mk 0x80522 0x80a0a 0x81800,Rule.mk 0x8232e 0x84cf6 0xfe000,Rule.mk 0xa2abe 0x8d5fe 0xd8000,Rule.mk 0x80008 0x8019e 0x8418c,Rule.mk 0xa2800 0x9136e 0xc66fe,Rule.mk 0x855fe 0xaaaaa 0xd8000,Rule.mk 0x80060 0x82012 0x86052]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 11 209) (spread 19 11 r.a) (spread 19 11 r.b) (spread 19 11 r.c) := by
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
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
def group32 : List Rule := [Rule.mk 0x8315e 0x888cc 0xae000,Rule.mk 0x80158 0x82836 0xaa500,Rule.mk 0x873de 0x90dfc 0xff000,Rule.mk 0x90bde 0xaa57e 0xc3000,Rule.mk 0x80080 0x8888a 0xc0280,Rule.mk 0x8b37e 0x94dfe 0xf0000,Rule.mk 0x8539e 0xaa000 0xd8ffe,Rule.mk 0x82a2a 0x845fa 0xfe000]
theorem group32_ok (r : Rule) (h : r ∈ group32) : ¬Possible (outside 11 209) (spread 19 11 r.a) (spread 19 11 r.b) (spread 19 11 r.c) := by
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
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
def group40 : List Rule := [Rule.mk 0x8aaae 0xa55fe 0xd8000]
theorem group40_ok (r : Rule) (h : r ∈ group40) : ¬Possible (outside 11 209) (spread 19 11 r.a) (spread 19 11 r.b) (spread 19 11 r.c) := by
  simp only [group40,List.mem_cons,List.not_mem_nil,or_false] at h
  subst r; exact ans40
end Palette209
set_option maxRecDepth 40000
namespace Palette209
open Z209Aux Z209KPalette
theorem result : ¬TargetSums.Avoidable 209 3 := by
  apply reduce (q:=19) (d:=11) (lim:=209) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24 ++ group32 ++ group40) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
  · exact group32_ok r h
  · exact group40_ok r h
end Palette209

theorem TargetSums.composite_209 : TargetSums.composite_209.Statement := Palette209.result
