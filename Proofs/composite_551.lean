import TargetSums.Statements
namespace Z551Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z551Sum
namespace Z551Axis
open Z551Sum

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

end Z551Axis

namespace Z551Aux
open Z551Sum Z551Axis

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

end Z551Aux
namespace Z551Aux
open Z551Sum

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

end Z551Aux
namespace Z551AuxP
open Z551Sum Z551Axis Z551Aux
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
  apply Z551Aux.splitSafe mem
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
  Z551Aux.sound _ _ _ _ _ ps ok
end Z551AuxP
namespace Z551Aux
open Z551Sum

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

end Z551Aux
namespace Z551Aux
open Z551Sum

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

end Z551Aux
namespace Z551Aux
open Z551Sum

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
end Z551Aux

namespace Z551KPalette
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
end Z551KPalette

namespace Z551KPalette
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

end Z551KPalette

namespace Z551KPalette
open Z551Aux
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

end Z551KPalette
namespace Z551KPalette
open Z551Aux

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

end Z551KPalette
namespace Z551KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z551Axis.low (if f=0 then l else f)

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
end Z551KPalette
namespace Palette551
private abbrev u0 : Nat := 0x7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffe
private abbrev u84 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000200000000000000
private abbrev u85 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000800010000000000000000000
private abbrev u86 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000008000100000000040000000010000000000000000000
private abbrev u87 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000000000000000000000000000200000000000000
private abbrev u88 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000080000000000000400008000000000000000000000000000000000000000000
private abbrev u89 : Nat := 0x800000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000008000000000000000000000000000200000000000000
private abbrev u90 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000001000000000400000000000000000000000000000000200000000080000
private abbrev u91 : Nat := 0x800000000000000000000000000000000000000000000000000000000800000000000000000080000000020000000000000000000000000000000000000200000000080000
private abbrev u92 : Nat := 0x800000000000000000000000000000000000000000000002000000000800000000000004000000001000020000000000000000000000000000000000000000000000000000
private abbrev u93 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000004000000000000020000000000000000002000040000800000000000004000080000
private abbrev u94 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000800000000000004000080000
private abbrev u95 : Nat := 0x800000000000000000000000000000000000000000100000000040000800010000200004000080000000000000000000000000000000000000000000000000000000000000
private abbrev u96 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000800000000000004000000000
private abbrev u97 : Nat := 0x800000000000000000000000000000000000000000000000000000000000010000000000000000000000000000400000000000000000000000800000000200000000080000
private abbrev u98 : Nat := 0x800000000000000000000001000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000800000000000000000000000
private abbrev u99 : Nat := 0x800000000000000000000000000000000000000000100000000040000000010000000004000000001000000000400008000100002000040000800010000200000000080000
private abbrev u100 : Nat := 0x800000000000000000000000000020000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000
private abbrev u101 : Nat := 0x800010000000004000080001000020000400008000100002000040000800010000000004000080000000000000000000000000000000000000000000000000000000000000
private abbrev u102 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000010000200004000080000
private abbrev u103 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000004000000001000020000000008000000002000040000000010000000004000080000
private abbrev u104 : Nat := 0x800000000000000000000000000000000000000000000002000000000000000000000000000080000000000000000000000100002000000000800000000000000000000000
private abbrev u105 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000001000020000000000000000000000040000800010000000004000000000
private abbrev u106 : Nat := 0x800000000000000000000000000020000000000000000000000000000000000000000000000000000000020000400000000000000000000000000000000000000000000000
private abbrev u107 : Nat := 0x800000000000000000000000000020000000000000000000000000000000000000000000000080000000020000000000000000002000000000800010000200000000000000
private abbrev u108 : Nat := 0x800000000000000000000001000000000000008000000002000000000000010000000004000000001000020000000008000100002000040000000010000200004000080000
private abbrev u109 : Nat := 0x800000000000000000000000000000000400000000100000000040000000000000200000000080000000020000400008000100000000040000800010000200004000080000
private abbrev u110 : Nat := 0x800010000200004000080001000020000400008000100002000040000800010000200004000080000000000000000000000000000000000000000000000000000000000000
private abbrev u111 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000000000000040000000000000000000000080000
private abbrev u112 : Nat := 0x800000000000000000080000000000000000000000000000000000000000000000000000000080000000000000000008000000002000000000000000000200000000000000
private abbrev u113 : Nat := 0x800010000000004000000000000000000000000000000000000000000000000000200000000080001000000000000000000000000000000000000000000000000000000000
private abbrev u114 : Nat := 0x800000000000000000000000000000000000000000000002000000000000000000000004000080001000020000000008000100002000040000000010000200004000080000
private abbrev u115 : Nat := 0x800000000000000000000000000020000000008000000000000000000000010000200000000000000000000000400008000100002000000000800010000000004000080000
private abbrev u116 : Nat := 0x800010000200004000080001000020000400008000100002000040000800010000200004000000000000000000000000000000000000000000000000000000000000000000
end Palette551
open Palette551
namespace Palette551
def rules : List Z551KPalette.Rule := [
  Z551KPalette.Rule.mk 0x20000018 0x20000430 0x20001350,
  Z551KPalette.Rule.mk 0x20002208 0x20002600 0x20010208,
  Z551KPalette.Rule.mk 0x2000140a 0x2002280a 0x200a5800,
  Z551KPalette.Rule.mk 0x200048e6 0x20008066 0x2017e000,
  Z551KPalette.Rule.mk 0x2006034c 0x20101c7e 0x3fffff00,
  Z551KPalette.Rule.mk 0x20004024 0x2001042a 0x21000820,
  Z551KPalette.Rule.mk 0x20000394 0x202004bc 0x2cde7dfe,
  Z551KPalette.Rule.mk 0x20924db6 0x20049376 0x3ffffe00,
  Z551KPalette.Rule.mk 0x20019114 0x222266ee 0x281eadf8,
  Z551KPalette.Rule.mk 0x201557fa 0x20aaaaaa 0x37ff6000,
  Z551KPalette.Rule.mk 0x2000011e 0x20005ad6 0x200821a0,
  Z551KPalette.Rule.mk 0x20001874 0x20800c00 0x208028b8,
  Z551KPalette.Rule.mk 0x200c031c 0x20101d6e 0x20180540,
  Z551KPalette.Rule.mk 0x21295bde 0x2054af7e 0x3fffe000,
  Z551KPalette.Rule.mk 0x20002242 0x22002288 0x3400b000,
  Z551KPalette.Rule.mk 0x21039f7e 0x209c77fe 0x3ffff000,
  Z551KPalette.Rule.mk 0x20087bde 0x20a187b6 0x3fffc000]
end Palette551
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette551
open Z551KPalette
private theorem h5 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x3fffc000 0x20000000 0x20000000 := walk_sound (bits:=5) 23 _ _ _ _ 0x408180c00c02104040408180608018b003000c0078090a03000081008060430006003140005003060071e03000183018300e1c00c000a24700018249018000c180c18070a1c01c300120c240000430183002082041010408207020810404102081c0082c0804002180c18001042aa825411504a820009a030020890000 0 (by decide +kernel) 29
private theorem h8 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3fffe000 0x21000000 0x20000020 := walk_sound (bits:=5) 18 _ _ _ _ 0x8100e04280408060020038700808d9b0404010401c050010400800383054a800c87000070e02008080207040401c0800382020402000c18140c870000900c1824000600030c30048000 0 (by decide +kernel) 29
private theorem h9 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3ff80000 0x21840000 0x20000020 := walk_sound (bits:=5) 19 _ _ _ _ 0x1c000060001043060c181c00000008001200002000010410020804100000040081000b00104000 0 (by decide +kernel) 29
private theorem h10 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3ff80000 0x21000000 0x20800020 := walk_sound (bits:=5) 17 _ _ _ _ 0x300001800a0300600000040001803800f85820500506001040000407c040c0280104020002004000 0 (by decide +kernel) 29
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
private theorem h13 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3ffc0000 0x22000000 0x20000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x80010400300060000c0300200180200c0020180006000a01001428005006005c0060e81800c01800000014008010014018000e080800820100070611018007005000702020010208000e58888800e1c000240300062c000c5803000 0 (by decide +kernel) 29
private theorem h14 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3f800000 0x23100000 0x20000010 := walk_sound (bits:=5) 18 _ _ _ _ 0x4000074180000103000200100000b80000000002000600002c280054000000c00002000b0000 0 (by decide +kernel) 29
private theorem h15 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3f800000 0x22000000 0x21000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x601800003020000800001c380c0000d9040038300380018000380040008030000001000a0004480a0010100050280000000c80b0000 0 (by decide +kernel) 29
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
private theorem h19 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3ffe0000 0x24000000 0x20000008 := walk_sound (bits:=5) 19 _ _ _ _ 0x200800100400100000000140007800500280041000204000b00001e3c00000001000408000408000600080030018200102000100201800c100002001000408000 0 (by decide +kernel) 29
private theorem h20 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3fc00000 0x25200000 0x20000008 := walk_sound (bits:=5) 19 _ _ _ _ 0x80200c0200000502000002c01400001002008000000050000000080600000104020100c000 0 (by decide +kernel) 29
private theorem h21 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3fc00000 0x24000000 0x21000008 := walk_sound (bits:=5) 20 _ _ _ _ 0xb00040001600801000100014000010200001404080000000000c00060c000000c8000c001803800c0000002000800 0 (by decide +kernel) 29
private theorem h18 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3fc00000 0x24000000 0x20000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3de00000 0x26400000 0x20000008 := walk_sound (bits:=5) 18 _ _ _ _ 0x200000c0000100080040000000381000058004000040000 0 (by decide +kernel) 29
private theorem h24 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x27720000 0x20000008 := walk_sound (bits:=5) 17 _ _ _ _ 0x38010100001000060000000002000040000000001800 0 (by decide +kernel) 29
private theorem h25 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x26400000 0x21000008 := walk_sound (bits:=5) 17 _ _ _ _ 0x200800018000018020000300001000801810002000020400040000c00280080682c0000000000018004001800 0 (by decide +kernel) 29
private theorem h22 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3c000000 0x26400000 0x20000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3de00000 0x24000000 0x22000008 := walk_sound (bits:=5) 17 _ _ _ _ 0x580000804008000041800000000000b00600000204000000000000007440002040003a0040000000 0 (by decide +kernel) 29
private theorem h28 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x25200000 0x22000008 := walk_sound (bits:=5) 17 _ _ _ _ 0x1600200080000000000000000000010000002000000000 0 (by decide +kernel) 29
private theorem h29 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x24000000 0x23100008 := walk_sound (bits:=5) 15 _ _ _ _ 0x300000c0000008000c300000000300 0 (by decide +kernel) 29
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
private theorem h33 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37fb0000 0x28000000 0x20000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x2008500008050000a0140000018a0000c10001400c000600500020010000062800041008040180280003000e0500000001800001400c002800 0 (by decide +kernel) 29
private theorem h34 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37600000 0x29400000 0x20000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x20001000580500030003000030c060000000040000400050000e000 0 (by decide +kernel) 29
private theorem h35 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37600000 0x28000000 0x21000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x82020c0000c000000000002000000001800000600200100504000010000400060000000206c820006000004100000000010400b000 0 (by decide +kernel) 29
private theorem h32 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x37600000 0x28000000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h38 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x37b00000 0x2a800000 0x20000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x1d01400a00000c986060a141400a00040c00a1400004030000500a00a00400a000 0 (by decide +kernel) 29
private theorem h39 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x2bd40000 0x20000010 := walk_sound (bits:=5) 17 _ _ _ _ 0x80000000000180080000008000000c3018000000000820000000000 0 (by decide +kernel) 29
private theorem h40 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x2a800000 0x21000010 := walk_sound (bits:=5) 18 _ _ _ _ 0x58000000000000c000000000001800020002000c500280000000002000000 0 (by decide +kernel) 29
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
private theorem h43 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x37b00000 0x28000014 0x22000000 := walk_sound (bits:=5) 17 _ _ _ _ 0x4001604000010000a000014008060098a0180500180004b820c00014040010000040131404050006014000020200600000c00001401400 0 (by decide +kernel) 29
private theorem h44 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x29400014 0x22000000 := walk_sound (bits:=5) 15 _ _ _ _ 0x1d0010400000018c81000018060050010000000200005800000800000c00000 0 (by decide +kernel) 29
private theorem h45 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x28000014 0x23100000 := walk_sound (bits:=5) 15 _ _ _ _ 0x300000000000000c0002040000000100280000000000001800 0 (by decide +kernel) 29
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
private theorem h47 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x33000000 0x2d000000 0x20000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x30a80502c0000000000000a03000000060002c000b00000800000000000040c001000280020000e02000000070000c000001000000001408000000040000000400082000000 0 (by decide +kernel) 29
private theorem h49 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x31800000 0x2fd00000 0x20000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x2c0300060018000001040200200006000041008080204000002010000020000 0 (by decide +kernel) 29
private theorem h50 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2ffe8000 0x20000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x180001000001020000c70000008001c041040e001c5038041c000081000080011400002080004000004101804000008000000000180010000 0 (by decide +kernel) 29
private theorem h51 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2fd00000 0x21000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x10000400040003000800100080003000008000010c0000218700000006000000000c00028025400801040000000400300018000 0 (by decide +kernel) 29
private theorem h48 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2fd00000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x31800000 0x2d000000 0x22000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x180000000300300040160c0007000000000000c00000000 0 (by decide +kernel) 29
private theorem h54 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2d680000 0x22000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x580000a00160016000000400000030000000 0 (by decide +kernel) 29
private theorem h55 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2d000000 0x23100000 := walk_sound (bits:=5) 18 _ _ _ _ 0x300000000000000000000002c000000002000000003000000 0 (by decide +kernel) 29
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
private theorem h58 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33980000 0x28000000 0x24000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x10000004b00000000000000000002380004300000000000 0 (by decide +kernel) 29
private theorem h59 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33000000 0x29400000 0x24000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x10058000000c0000016001600000000800200000080000000000000 0 (by decide +kernel) 29
private theorem h60 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33000000 0x28000000 0x25200000 := walk_sound (bits:=5) 15 _ _ _ _ 0x30000020000000000000800000000 0 (by decide +kernel) 29
private theorem h57 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x33000000 0x28000000 0x24000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h61 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2a800000 0x24000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x20000050000000001000c000000000004000820000000001800000000000001000000000000000000180001000000100006000 0 (by decide +kernel) 29
private theorem h62 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x28000000 0x26400000 := walk_sound (bits:=5) 20 _ _ _ _ 0x20000030000042c0000000000000c0001000000000000080000c000000040000080004000000040040404000160000580000100c000000001000001800 0 (by decide +kernel) 29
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
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part0Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36]
private def s0 : St := ⟨u0,u84,u85,u86⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private def s4 : St := child s3 8 0
private theorem h4 : Dead s4 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 8 1
private theorem h5 : Dead s5 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 8 2
private theorem h6 : Dead s6 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u84 u85 u86 := h0
end Chunk551Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked0 : ¬Possible u0 u84 u85 u86 := Chunk551Part0Cap3200.result
theorem ans0 : ¬Possible (outside 19 551) (spread 29 19 0x20000018) (spread 29 19 0x20000430) (spread 29 19 0x20001350) := checked0
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part1Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81]
private def s0 : St := ⟨u0,u87,u88,u89⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private def s3 : St := child s2 18 0
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 18 1
private theorem h4 : Dead s4 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 18 2
private theorem h5 : Dead s5 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 9 2
private def s7 : St := child s6 18 0
private theorem h7 : Dead s7 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 18 1
private theorem h8 : Dead s8 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 18 2
private theorem h9 : Dead s9 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u87 u88 u89 := h0
end Chunk551Part1Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked1 : ¬Possible u0 u87 u88 u89 := Chunk551Part1Cap3200.result
theorem ans1 : ¬Possible (outside 19 551) (spread 29 19 0x20002208) (spread 29 19 0x20002600) (spread 29 19 0x20010208) := checked1
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part2Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,1,20,39,37,3,58]
private def s0 : St := ⟨u0,u90,u91,u92⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=56) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private def s4 : St := child s3 4 0
private theorem h4 : Dead s4 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 4 1
private theorem h5 : Dead s5 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 4 2
private theorem h6 : Dead s6 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u90 u91 u92 := h0
end Chunk551Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked2 : ¬Possible u0 u90 u91 u92 := Chunk551Part2Cap3200.result
theorem ans2 : ¬Possible (outside 19 551) (spread 29 19 0x2000140a) (spread 29 19 0x2002280a) (spread 29 19 0x200a5800) := checked2
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part3Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [1,2,3,4,5,6,7,8,9,20,18,39,37,58,56]
private def s0 : St := ⟨u0,u93,u94,u95⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=62) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=66) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private theorem h6 : Dead s6 := checked (fuel:=78) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u93 u94 u95 := h0
end Chunk551Part3Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked3 : ¬Possible u0 u93 u94 u95 := Chunk551Part3Cap3200.result
theorem ans3 : ¬Possible (outside 19 551) (spread 29 19 0x200048e6) (spread 29 19 0x20008066) (spread 29 19 0x2017e000) := checked3
end Palette551
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked4 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000040000800000000000000000000000000000000000008000100000000040000000000000200004000000000 0x800000000000000000000000000000000000000000100000000000000000000000000000000000001000020000400000000000000000040000800010000200004000080000 0x800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100000000000000000000000000000000000000 := Z551Aux.sound 24 _ _ _ _ [5,10,15,20,25,30,35,40,45] (by decide +kernel)
theorem ans4 : ¬Possible (outside 19 551) (spread 29 19 0x2006034c) (spread 29 19 0x20101c7e) (spread 29 19 0x3fffff00) := checked4
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part5Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45]
private def s0 : St := ⟨u0,u96,u97,u98⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private def s3 : St := child s2 10 0
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 10 1
private theorem h4 : Dead s4 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 10 2
private theorem h5 : Dead s5 := checked (fuel:=62) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 5 2
private theorem h6 : Dead s6 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u96 u97 u98 := h0
end Chunk551Part5Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked5 : ¬Possible u0 u96 u97 u98 := Chunk551Part5Cap3200.result
theorem ans5 : ¬Possible (outside 19 551) (spread 29 19 0x20004024) (spread 29 19 0x2001042a) (spread 29 19 0x21000820) := checked5
end Palette551
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked6 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000100002000000000000010000000004000000000 0x800000000000000000000000000000000000008000000000000000000000000000000000000000000000000000400000000000002000000000800010000200004000000000 0x800000000200004000000000000020000400000000100002000040000800000000000004000080001000020000400000000100002000040000800010000200004000080000 := Z551Aux.sound 16 _ _ _ _ [4,8,12,16,20,24,28] (by decide +kernel)
theorem ans6 : ¬Possible (outside 19 551) (spread 29 19 0x20000394) (spread 29 19 0x202004bc) (spread 29 19 0x2cde7dfe) := checked6
end Palette551
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked7 : ¬Possible u0 0x800000000000000000000000000020000000000000100000000000000800000000000004000000000000020000400000000100002000000000800010000000004000080000 0x800000000000000000000000000000000000000000000000000040000000000000200000000000001000000000000008000100000000040000800010000000004000080000 0x800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000000000000000000000000000000000000000000 := Z551Aux.sound 22 _ _ _ _ [9,18,27,36,45,54,63,72,81] (by decide +kernel)
theorem ans7 : ¬Possible (outside 19 551) (spread 29 19 0x20924db6) (spread 29 19 0x20049376) (spread 29 19 0x3ffffe00) := checked7
end Palette551
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked8 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000000000000010000200000000000001000000000000000000100000000000000000010000000004000000000 0x800000000000000000080000000000000000008000000000000000000800000000000004000080000000000000400008000000002000040000800000000200004000080000 0x800000000200000000000000000000000000000000100002000040000800000000200000000080000000020000400000000100002000040000800010000200000000000000 := Z551Aux.sound 20 _ _ _ _ [4,8,12,16,20,24,28,32,36] (by decide +kernel)
theorem ans8 : ¬Possible (outside 19 551) (spread 29 19 0x20019114) (spread 29 19 0x222266ee) (spread 29 19 0x281eadf8) := checked8
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part9Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u99,u100,u101⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u99 u100 u101 := h0
end Chunk551Part9Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked9 : ¬Possible u0 u99 u100 u101 := Chunk551Part9Cap3200.result
theorem ans9 : ¬Possible (outside 19 551) (spread 29 19 0x201557fa) (spread 29 19 0x20aaaaaa) (spread 29 19 0x37ff6000) := checked9
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part10Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36]
private def s0 : St := ⟨u0,u102,u103,u104⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u102 u103 u104 := h0
end Chunk551Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked10 : ¬Possible u0 u102 u103 u104 := Chunk551Part10Cap3200.result
theorem ans10 : ¬Possible (outside 19 551) (spread 29 19 0x2000011e) (spread 29 19 0x20005ad6) (spread 29 19 0x200821a0) := checked10
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part11Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u105,u106,u107⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private def s3 : St := child s2 22 0
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 22 1
private theorem h4 : Dead s4 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 22 2
private theorem h5 : Dead s5 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 11 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u105 u106 u107 := h0
end Chunk551Part11Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked11 : ¬Possible u0 u105 u106 u107 := Chunk551Part11Cap3200.result
theorem ans11 : ¬Possible (outside 19 551) (spread 29 19 0x20001874) (spread 29 19 0x20800c00) (spread 29 19 0x208028b8) := checked11
end Palette551
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked12 : ¬Possible u0 0x800000000000000000000000000000000000000000000002000040000000000000000000000000000000000000000008000100000000000000000010000200004000000000 0x800000000000000000000000000000000000000000100000000000000000000000000000000000001000020000400000000100000000040000800000000200004000080000 0x800000000000000000000000000000000000000000100002000000000000000000000000000000000000000000400000000100000000040000000000000000000000000000 := Z551Aux.sound 21 _ _ _ _ [8,16,24,32,40,48,56] (by decide +kernel)
theorem ans12 : ¬Possible (outside 19 551) (spread 29 19 0x200c031c) (spread 29 19 0x20101d6e) (spread 29 19 0x20180540) := checked12
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part13Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u108,u109,u110⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u108 u109 u110 := h0
end Chunk551Part13Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked13 : ¬Possible u0 u108 u109 u110 := Chunk551Part13Cap3200.result
theorem ans13 : ¬Possible (outside 19 551) (spread 29 19 0x21295bde) (spread 29 19 0x2054af7e) (spread 29 19 0x3fffe000) := checked13
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part14Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [13,26,39,52,65,78,91,104,117]
private def s0 : St := ⟨u0,u111,u112,u113⟩
private def s1 : St := child s0 13 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 13 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 13 2
private def s4 : St := child s3 26 0
private theorem h4 : Dead s4 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 26 1
private theorem h5 : Dead s5 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 26 2
private theorem h6 : Dead s6 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=26) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=13) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u111 u112 u113 := h0
end Chunk551Part14Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked14 : ¬Possible u0 u111 u112 u113 := Chunk551Part14Cap3200.result
theorem ans14 : ¬Possible (outside 19 551) (spread 29 19 0x20002242) (spread 29 19 0x22002288) (spread 29 19 0x3400b000) := checked14
end Palette551
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked15 : ¬Possible u0 0x800000000000000000000001000000000000000000000000000000000800010000200000000000001000020000400008000100000000040000800010000200004000080000 0x800000000000000000000000000020000000000000100002000040000000000000000004000080001000000000400008000100002000040000800010000200004000080000 0x800010000200004000080001000020000400008000100002000040000800010000200004000080001000000000000000000000000000000000000000000000000000000000 := Z551Aux.sound 28 _ _ _ _ [11,22,33,44,55,66,77,88,99] (by decide +kernel)
theorem ans15 : ¬Possible (outside 19 551) (spread 29 19 0x21039f7e) (spread 29 19 0x209c77fe) (spread 29 19 0x3ffff000) := checked15
end Palette551
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk551Part16Cap3200
open Z551Aux Z551AuxP Z551Axis Z551Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99]
private def s0 : St := ⟨u0,u114,u115,u116⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u114 u115 u116 := h0
end Chunk551Part16Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette551
open Z551Aux Z551KPalette
private theorem checked16 : ¬Possible u0 u114 u115 u116 := Chunk551Part16Cap3200.result
theorem ans16 : ¬Possible (outside 19 551) (spread 29 19 0x20087bde) (spread 29 19 0x20a187b6) (spread 29 19 0x3fffc000) := checked16
end Palette551
set_option maxRecDepth 40000
namespace Palette551
open Z551Aux Z551KPalette
def group0 : List Rule := [Rule.mk 0x20000018 0x20000430 0x20001350,Rule.mk 0x20002208 0x20002600 0x20010208,Rule.mk 0x2000140a 0x2002280a 0x200a5800,Rule.mk 0x200048e6 0x20008066 0x2017e000,Rule.mk 0x2006034c 0x20101c7e 0x3fffff00,Rule.mk 0x20004024 0x2001042a 0x21000820,Rule.mk 0x20000394 0x202004bc 0x2cde7dfe,Rule.mk 0x20924db6 0x20049376 0x3ffffe00]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 19 551) (spread 29 19 r.a) (spread 29 19 r.b) (spread 29 19 r.c) := by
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
end Palette551
set_option maxRecDepth 40000
namespace Palette551
open Z551Aux Z551KPalette
def group8 : List Rule := [Rule.mk 0x20019114 0x222266ee 0x281eadf8,Rule.mk 0x201557fa 0x20aaaaaa 0x37ff6000,Rule.mk 0x2000011e 0x20005ad6 0x200821a0,Rule.mk 0x20001874 0x20800c00 0x208028b8,Rule.mk 0x200c031c 0x20101d6e 0x20180540,Rule.mk 0x21295bde 0x2054af7e 0x3fffe000,Rule.mk 0x20002242 0x22002288 0x3400b000,Rule.mk 0x21039f7e 0x209c77fe 0x3ffff000]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 19 551) (spread 29 19 r.a) (spread 29 19 r.b) (spread 29 19 r.c) := by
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
end Palette551
set_option maxRecDepth 40000
namespace Palette551
open Z551Aux Z551KPalette
def group16 : List Rule := [Rule.mk 0x20087bde 0x20a187b6 0x3fffc000]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 19 551) (spread 29 19 r.a) (spread 29 19 r.b) (spread 29 19 r.c) := by
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at h
  subst r; exact ans16
end Palette551
set_option maxRecDepth 40000
namespace Palette551
open Z551Aux Z551KPalette
theorem result : ¬TargetSums.Avoidable 551 3 := by
  apply reduce (q:=29) (d:=19) (lim:=551) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
end Palette551

theorem TargetSums.composite_551 : TargetSums.composite_551.Statement := Palette551.result
