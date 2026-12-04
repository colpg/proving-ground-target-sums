import TargetSums.Statements
namespace Z221Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z221Sum
namespace Z221Axis
open Z221Sum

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

end Z221Axis

namespace Z221Aux
open Z221Sum Z221Axis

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

end Z221Aux
namespace Z221Aux
open Z221Sum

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

end Z221Aux
namespace Z221AuxP
open Z221Sum Z221Axis Z221Aux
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
  apply Z221Aux.splitSafe mem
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
  Z221Aux.sound _ _ _ _ _ ps ok
end Z221AuxP
namespace Z221Aux
open Z221Sum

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

end Z221Aux
namespace Z221Aux
open Z221Sum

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

end Z221Aux
namespace Z221Aux
open Z221Sum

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
end Z221Aux

namespace Z221KPalette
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
end Z221KPalette

namespace Z221KPalette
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

end Z221KPalette

namespace Z221KPalette
open Z221Aux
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

end Z221KPalette
namespace Z221KPalette
open Z221Aux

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

end Z221KPalette
namespace Z221KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z221Axis.low (if f=0 then l else f)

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
end Z221KPalette
namespace Palette221
private abbrev u0 : Nat := 0x1ffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe
private abbrev u3 : Nat := 0x20010008004000000000000000000000000000000000000000000000
private abbrev u11 : Nat := 0x20000000000000000000000000000000000000020000000000000000
private abbrev u12 : Nat := 0x20000000000000000000000000000000000000000010000000000000
private abbrev u13 : Nat := 0x20010000004002000000000000000000000000000000000000000000
private abbrev u31 : Nat := 0x20000000000000000000000000000000000000000000008000000000
private abbrev u32 : Nat := 0x20000008004000001000000000000000000000000000000000000000
private abbrev u33 : Nat := 0x20000000000002000000800000000100080000020010008004002000
private abbrev u36 : Nat := 0x20000000000000000000800000200000080000020000008000002000
private abbrev u38 : Nat := 0x20000000000000000000000400200000000000000010000004000000
private abbrev u39 : Nat := 0x20000000000002000000000000000100080000000010008004000000
private abbrev u40 : Nat := 0x20000000000000001000800400200000000040020010008004000000
private abbrev u41 : Nat := 0x20010000000000001000800400200100000040020010008004002000
private abbrev u42 : Nat := 0x20000000004002000000000400000000000000000000000000000000
private abbrev u43 : Nat := 0x20010000000000001000800000000000000000000000000000000000
private abbrev u44 : Nat := 0x20000000004000000000000400000100080040020010008004002000
private abbrev u45 : Nat := 0x20000000000000001000800000200000080040000010008004002000
private abbrev u46 : Nat := 0x20000000000000001000000400000100000040020010008004002000
private abbrev u47 : Nat := 0x20000008000002000000800000200000080000020000008000002000
private abbrev u48 : Nat := 0x20000000004000000000000400200000080040020010008004002000
private abbrev u173 : Nat := 0x20000000000000000000000000000000080000020000000000000000
private abbrev u174 : Nat := 0x20000000000000000000000000000100080000000000000000000000
private abbrev u175 : Nat := 0x20000000000000000000000400000000000000020000000004000000
private abbrev u176 : Nat := 0x20000000000000000000000000000000000040020010000000000000
private abbrev u177 : Nat := 0x20000000000000001000000400000000000000020000000000000000
private abbrev u178 : Nat := 0x20000000000000000000000000000100000000000010008000002000
private abbrev u179 : Nat := 0x20000000000000000000000000200000080000000000008000000000
private abbrev u180 : Nat := 0x20010000004000000000000400200000000000000000000000000000
private abbrev u181 : Nat := 0x20000000000000000000000000000100000000000000000000002000
private abbrev u182 : Nat := 0x20000000000000000000000000200000080000000000000000000000
private abbrev u183 : Nat := 0x20000000004000001000800400200100080000000000000000000000
private abbrev u184 : Nat := 0x20000000000000000000000000000000000040000000000000000000
private abbrev u185 : Nat := 0x20000000000000000000000000000100000000000000000004000000
private abbrev u186 : Nat := 0x20000008000000000000000400000000000000000010000004000000
private abbrev u187 : Nat := 0x20000008000000000000000000000100000000000000000000000000
private abbrev u188 : Nat := 0x20000000000002001000800000000100080040000000000004000000
private abbrev u189 : Nat := 0x20000000004000000000000000200000080040000000000000000000
private abbrev u190 : Nat := 0x20000000000000000000000000200000000040000010000000000000
private abbrev u191 : Nat := 0x20000000000002000000000000000100000000000010000000000000
private abbrev u192 : Nat := 0x20000008000002001000800000000000000000000000000000000000
private abbrev u193 : Nat := 0x20000000000000000000000000200000080040000000008004000000
private abbrev u194 : Nat := 0x20000000000000000000800000000100000000000000000004002000
private abbrev u195 : Nat := 0x20000000000000000000800400000000000000000000000000000000
private abbrev u196 : Nat := 0x20000000004000000000000000000000000040000000008000000000
private abbrev u197 : Nat := 0x20000000000002001000000000000100080040000010008004002000
private abbrev u198 : Nat := 0x20010000000000000000000400200100000000020010008004002000
private abbrev u199 : Nat := 0x20000000000000000000000000000100000040000000000000000000
private abbrev u200 : Nat := 0x20000000000000000000000400000000000040000000000000002000
private abbrev u201 : Nat := 0x20000000000000000000800000000000080000000000000000002000
private abbrev u202 : Nat := 0x20000000000000000000000000000100080000020000000000000000
private abbrev u203 : Nat := 0x20000000000000000000000400000000000000000000008004000000
private abbrev u204 : Nat := 0x20000000000000000000000400200000000000020000000000000000
private abbrev u205 : Nat := 0x20000000000000000000000000000000000000000000000000002000
private abbrev u206 : Nat := 0x20000000000000000000000000200000000000000010008004000000
private abbrev u207 : Nat := 0x20000000000002000000000000000100080040020000008004002000
private abbrev u208 : Nat := 0x20000000000000000000000000000000000000020010000004000000
private abbrev u209 : Nat := 0x20000000004000000000000400000000080000000000000000000000
private abbrev u210 : Nat := 0x20000000000002000000000000000100080040000010008004000000
private abbrev u211 : Nat := 0x20000008000002000000800000000000000000000000000000000000
private abbrev u212 : Nat := 0x20000000000000000000000400000100000040000000000000002000
private abbrev u213 : Nat := 0x20010000000002001000800000000100000000000000000000000000
private abbrev u214 : Nat := 0x20000008000000000000000000000100080040020010008000000000
private abbrev u215 : Nat := 0x20000000000000000000000000000000000040000000000004000000
private abbrev u216 : Nat := 0x20000000000002000000800000000000080000000000000000000000
private abbrev u217 : Nat := 0x20000000004000000000000000200000080040020010000004000000
private abbrev u218 : Nat := 0x20000008000000000000000000000100000040020010008000000000
private abbrev u219 : Nat := 0x20000000000000000000000000000100000000000000000000000000
private abbrev u220 : Nat := 0x20000000000000001000000000000100000000000000000000000000
private abbrev u221 : Nat := 0x20010000000000000000000000200100000000000010000000000000
private abbrev u222 : Nat := 0x20000000000000000000800000200000080000020000008004002000
private abbrev u223 : Nat := 0x20000008000000000000800000200000000000000000000000000000
private abbrev u224 : Nat := 0x20000000000000000000000000000100080000000010000004000000
private abbrev u225 : Nat := 0x20000000000000000000000400200000000040000000000004000000
private abbrev u226 : Nat := 0x20010000000000000000800400000000000000000000000000000000
private abbrev u227 : Nat := 0x20000000004002000000000400000100080040020010008004002000
private abbrev u228 : Nat := 0x20000000000000001000800000000100080040000010008004002000
private abbrev u229 : Nat := 0x20000000004002000000000400200000080040020000008004002000
private abbrev u230 : Nat := 0x20000000000002000000800000200000080000020000008004002000
private abbrev u231 : Nat := 0x20000008000000001000000400000100000040020010008004002000
private abbrev u232 : Nat := 0x20010008004002001000800000000000000000000000000000000000
private abbrev u233 : Nat := 0x20000000000000000000000000200000080000000010000000002000
private abbrev u234 : Nat := 0x20000000000000000000000400000100000000000000008000002000
private abbrev u235 : Nat := 0x20000000004000000000000400200000000000000000000000000000
private abbrev u236 : Nat := 0x20000000000002001000000400000100000040020010008004002000
private abbrev u237 : Nat := 0x20000008000000000000800000200000080000020010008004002000
private abbrev u238 : Nat := 0x20000000004000001000000000200000000040000010008000002000
private abbrev u239 : Nat := 0x20010000000000000000000400200000000000000000000000000000
private abbrev u240 : Nat := 0x20000008000000001000000000000000000000020000000000000000
private abbrev u241 : Nat := 0x20000000004000001000000400200000080040020010008004002000
private abbrev u242 : Nat := 0x20000000000002001000800000000100080040000010008004002000
private abbrev u243 : Nat := 0x20000000000002000000000000000100080040020010008004002000
end Palette221
open Palette221
namespace Palette221
def rules : List Z221KPalette.Rule := [
  Z221KPalette.Rule.mk 0x200a0 0x20180 0x20424,
  Z221KPalette.Rule.mk 0x201a8 0x21840 0x377fe,
  Z221KPalette.Rule.mk 0x20020 0x20070 0x21420,
  Z221KPalette.Rule.mk 0x2011a 0x20288 0x34600,
  Z221KPalette.Rule.mk 0x20102 0x20280 0x25f80,
  Z221KPalette.Rule.mk 0x212de 0x24024 0x331f8,
  Z221KPalette.Rule.mk 0x20040 0x20104 0x28414,
  Z221KPalette.Rule.mk 0x20472 0x20aaa 0x30006,
  Z221KPalette.Rule.mk 0x28100 0x239c4 0x242c0,
  Z221KPalette.Rule.mk 0x20010 0x20250 0x22110,
  Z221KPalette.Rule.mk 0x20614 0x2219c 0x2b800,
  Z221KPalette.Rule.mk 0x202cc 0x20906 0x20c00,
  Z221KPalette.Rule.mk 0x20008 0x20008 0x24048,
  Z221KPalette.Rule.mk 0x20604 0x201fe 0x25fdc,
  Z221KPalette.Rule.mk 0x20674 0x2db42 0x339de,
  Z221KPalette.Rule.mk 0x231de 0x2d000 0x3073e,
  Z221KPalette.Rule.mk 0x20140 0x20442 0x20882,
  Z221KPalette.Rule.mk 0x201a0 0x2040c 0x20620,
  Z221KPalette.Rule.mk 0x301f0 0x21e7c 0x2fd00,
  Z221KPalette.Rule.mk 0x20002 0x2021c 0x221ee,
  Z221KPalette.Rule.mk 0x202c0 0x2214a 0x24d80,
  Z221KPalette.Rule.mk 0x20034 0x24480 0x221dc,
  Z221KPalette.Rule.mk 0x31f7e 0x241fc 0x2a800,
  Z221KPalette.Rule.mk 0x20542 0x33900 0x20aaa,
  Z221KPalette.Rule.mk 0x21e7c 0x26400 0x281f8,
  Z221KPalette.Rule.mk 0x20010 0x20010 0x20044,
  Z221KPalette.Rule.mk 0x22880 0x242f4 0x28178,
  Z221KPalette.Rule.mk 0x2a800 0x2195e 0x363fe,
  Z221KPalette.Rule.mk 0x29400 0x209b6 0x33776,
  Z221KPalette.Rule.mk 0x20100 0x21100 0x30310,
  Z221KPalette.Rule.mk 0x21e7e 0x2a800 0x361fe,
  Z221KPalette.Rule.mk 0x20aae 0x31800 0x245fe,
  Z221KPalette.Rule.mk 0x20996 0x28a00 0x222ec,
  Z221KPalette.Rule.mk 0x20194 0x20644 0x30c00,
  Z221KPalette.Rule.mk 0x21ade 0x265fe 0x3c000,
  Z221KPalette.Rule.mk 0x219de 0x266ee 0x3c000,
  Z221KPalette.Rule.mk 0x210de 0x3c780 0x24026,
  Z221KPalette.Rule.mk 0x2816a 0x242d6 0x33cc0,
  Z221KPalette.Rule.mk 0x22aae 0x2957e 0x36000,
  Z221KPalette.Rule.mk 0x2157a 0x222ae 0x3f800,
  Z221KPalette.Rule.mk 0x20292 0x2050a 0x24600,
  Z221KPalette.Rule.mk 0x264ee 0x28a00 0x319ce,
  Z221KPalette.Rule.mk 0x201ca 0x20614 0x37f80,
  Z221KPalette.Rule.mk 0x2357e 0x28abe 0x36000,
  Z221KPalette.Rule.mk 0x2157e 0x2aaaa 0x36000,
  Z221KPalette.Rule.mk 0x339de 0x28a00 0x246fe,
  Z221KPalette.Rule.mk 0x242fe 0x2ad5e 0x31c60,
  Z221KPalette.Rule.mk 0x245ee 0x21ade 0x3fc00,
  Z221KPalette.Rule.mk 0x229be 0x2525a 0x30600,
  Z221KPalette.Rule.mk 0x218de 0x22466 0x3f800,
  Z221KPalette.Rule.mk 0x2d680 0x2219c 0x3071e,
  Z221KPalette.Rule.mk 0x20aaa 0x2157e 0x3f800,
  Z221KPalette.Rule.mk 0x20020 0x20020 0x29020,
  Z221KPalette.Rule.mk 0x229be 0x256fe 0x3c000,
  Z221KPalette.Rule.mk 0x239de 0x246fe 0x3c000,
  Z221KPalette.Rule.mk 0x245fe 0x2aaaa 0x31800,
  Z221KPalette.Rule.mk 0x301c0 0x2666e 0x29e5e,
  Z221KPalette.Rule.mk 0x221fe 0x2d000 0x31f7e,
  Z221KPalette.Rule.mk 0x24db6 0x29400 0x333fe,
  Z221KPalette.Rule.mk 0x21d7e 0x26400 0x3c3fc]
end Palette221
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette221
open Z221KPalette
private theorem h3 : ¬Fits (Miss 17 rules) 17 0x1fff0 0x3f800 0x20000 0x20000 := walk_sound (bits:=6) 14 _ _ _ _ 0x54282a7850505632666c684cccccc2a04059e7b3cf02828289838691202015326666ce141414cc2a04cccc020a02a1204a180a84805509024042ac3048020200424050342409230200 0 (by decide +kernel) 17
private theorem h4 : ¬Fits (Miss 17 rules) 17 0x1fff0 0x3c000 0x24000 0x20000 := walk_sound (bits:=6) 13 _ _ _ _ 0xda6464cccc4484c8c80ab0099015610bb3b0ac686998d08821764214524c4ca409d8511a1a0e430d26002d64c4c0484099350840808c2344c1c689800b332323210bb004280408089828a1870209807320e6407190c90ccc2e660d0664c69331a434c8980151b102b30bdc0a22931321323266644732323266646464426464ccc8c8c8426464ccc8c8c884999191900e4c92340404005d851249803838d01431a0204c383408c8c210a64642176046120038b8c8c824191202043022e1414be2c5cc8c86486142e34164c014480804c5c9898045c0808648634020219048281183812120461200 0 (by decide +kernel) 17
private theorem h2 : ¬Fits (Miss 17 rules) 17 0x1fff8 0x3c000 0x20000 0x20000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h4
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h6 : ¬Fits (Miss 17 rules) 17 0x1fff0 0x36000 0x28000 0x20000 := walk_sound (bits:=6) 15 _ _ _ _ 0x68393332b199115cc8c8085211093034980e641cc8cc0152021409a3d34783c646404350816a6a01c3435083326cc684c690d32260699330020bd08104204260bc98980112048066042bd4e7a9c3206428c856e3319b319196e3266005647ac8f078c8c808f011e0f050510990501c08399008732002047808f0787852344c032545c98661c8414817a10cc24330310a0705289da1064c8ca10601e88c828ec6402240900399028c8690b91a210148c98d13068c012023130480480266a99805999360120480 0 (by decide +kernel) 17
private theorem h7 : ¬Fits (Miss 17 rules) 17 0x1fff0 0x30000 0x2d000 0x20000 := walk_sound (bits:=6) 15 _ _ _ _ 0x7666cc99f009d876d276263e64ccc8ec184986b0930dca1b9402102020903498999809e52603f1e32321e327665080a2632041400a11d834ccec34b4e913732626d20054a76141366849991a0267634015d8664cec68046120081d800868141429d85005666ac0d42e4680cc08243b001323202cc4c5e646400a13a4274427484e8660d0d2d20 0 (by decide +kernel) 17
private theorem h9 : ¬Fits (Miss 17 rules) 17 0x1ffe0 0x33000 0x28000 0x24000 := walk_sound (bits:=6) 12 _ _ _ _ 0x2763b3b004c85008989664d4d40404049644459801a87a908761ae4330d1a2c664c6819b48693096d4d4441400548980132b6cc642f32320d02204c998040990126ac0220 0 (by decide +kernel) 17
private theorem h10 : ¬Fits (Miss 17 rules) 17 0x1ffe0 0x30000 0x2a800 0x24000 := walk_sound (bits:=6) 13 _ _ _ _ 0x82852603468d0d193b042840042e0404642e5c341326640425cecec84d2846bb0840b93172619133b1a01902646f32de3c64641e643cc8323204c8050a6414c802640b9905320a643232172ecc644c66261332195a14644cc80 0 (by decide +kernel) 17
private theorem h11 : ¬Fits (Miss 17 rules) 17 0x1ffe0 0x30000 0x28000 0x26400 := walk_sound (bits:=6) 13 _ _ _ _ 0x48366464040400508012311810e9212642ec1c469999918d333303469310b321663434640693130d26261c468c82918374804c260400d3321f993f3227321e1933329c32a606868140299020532050105026404c8028c099046140a140a148c2b100 0 (by decide +kernel) 17
private theorem h8 : ¬Fits (Miss 17 rules) 17 0x1fff0 0x30000 0x28000 0x24000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h9
  · intro e0 bit; exact h10
  · intro e0 e1 bit; exact h11
private theorem h5 : ¬Fits (Miss 17 rules) 17 0x1fff8 0x30000 0x28000 0x20000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h6
  · intro e0 bit; exact h7
  · intro e0 e1 bit; exact h8
private theorem h1 : ¬Fits (Miss 17 rules) 17 0x1fffc 0x30000 0x20000 0x20000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h0 : ¬Fits (Miss 17 rules) 17 0x1fffe 0x20000 0x20000 0x20000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem coverage (f : Nat → Fin 3) (no : ¬TargetSums.Represented 17 f) : ∃ r∈rules,Has 17 f r := covering h0 f no
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part0Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24]
private def s0 : St := ⟨u0,u173,u174,u175⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u173 u174 u175 := h0
end Chunk221Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked0 : ¬Possible u0 u173 u174 u175 := Chunk221Part0Cap3200.result
theorem ans0 : ¬Possible (outside 13 221) (spread 17 13 0x200a0) (spread 17 13 0x20180) (spread 17 13 0x20424) := checked0
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked1 : ¬Possible u0 0x20000000000000000000000000000100080000020000008000000000 0x20000000000000001000800000000000000040000000000000000000 0x20010000004002001000000400200100080040020010008004002000 := Z221Aux.sound 17 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans1 : ¬Possible (outside 13 221) (spread 17 13 0x201a8) (spread 17 13 0x21840) (spread 17 13 0x377fe) := checked1
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part2Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u11,u176,u177⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=52) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u11 u176 u177 := h0
end Chunk221Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked2 : ¬Possible u0 u11 u176 u177 := Chunk221Part2Cap3200.result
theorem ans2 : ¬Possible (outside 13 221) (spread 17 13 0x20020) (spread 17 13 0x20070) (spread 17 13 0x21420) := checked2
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part3Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [1,2,3,4,5,6,14,12,27,25,40]
private def s0 : St := ⟨u0,u178,u179,u180⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private theorem h6 : Dead s6 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u178 u179 u180 := h0
end Chunk221Part3Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked3 : ¬Possible u0 u178 u179 u180 := Chunk221Part3Cap3200.result
theorem ans3 : ¬Possible (outside 13 221) (spread 17 13 0x2011a) (spread 17 13 0x20288) (spread 17 13 0x34600) := checked3
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part4Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12]
private def s0 : St := ⟨u0,u181,u182,u183⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u181 u182 u183 := h0
end Chunk221Part4Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked4 : ¬Possible u0 u181 u182 u183 := Chunk221Part4Cap3200.result
theorem ans4 : ¬Possible (outside 13 221) (spread 17 13 0x20102) (spread 17 13 0x20280) (spread 17 13 0x25f80) := checked4
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked5 : ¬Possible u0 0x20000000000000001000000000200000080040000010008004002000 0x20000000004000000000000000000000000000020000000004000000 0x20010000000002001000000000000100080040020010008000000000 := Z221Aux.sound 16 _ _ _ _ [4,8,12,16,20,24] (by decide +kernel)
theorem ans5 : ¬Possible (outside 13 221) (spread 17 13 0x212de) (spread 17 13 0x24024) (spread 17 13 0x331f8) := checked5
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part6Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,u184,u185,u186⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 1
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u184 u185 u186 := h0
end Chunk221Part6Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked6 : ¬Possible u0 u184 u185 u186 := Chunk221Part6Cap3200.result
theorem ans6 : ¬Possible (outside 13 221) (spread 17 13 0x20040) (spread 17 13 0x20104) (spread 17 13 0x28414) := checked6
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked7 : ¬Possible u0 0x20000000000000000000000400000000000040020010000000002000 u36 0x20010000000000000000000000000000000000000000000004002000 := Z221Aux.sound 20 _ _ _ _ [] (by decide +kernel)
theorem ans7 : ¬Possible (outside 13 221) (spread 17 13 0x20472) (spread 17 13 0x20aaa) (spread 17 13 0x30006) := checked7
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part8Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12]
private def s0 : St := ⟨u0,u187,u188,u189⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u187 u188 u189 := h0
end Chunk221Part8Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked8 : ¬Possible u0 u187 u188 u189 := Chunk221Part8Cap3200.result
theorem ans8 : ¬Possible (outside 13 221) (spread 17 13 0x28100) (spread 17 13 0x239c4) (spread 17 13 0x242c0) := checked8
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part9Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44,48,1,14]
private def s0 : St := ⟨u0,u12,u190,u191⟩
private def s1 : St := child s0 4 0
private def s2 : St := child s1 8 0
private theorem h2 : Dead s2 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 8 1
private theorem h3 : Dead s3 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 8 2
private theorem h4 : Dead s4 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 4 1
private theorem h5 : Dead s5 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 4 2
private theorem h6 : Dead s6 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u12 u190 u191 := h0
end Chunk221Part9Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked9 : ¬Possible u0 u12 u190 u191 := Chunk221Part9Cap3200.result
theorem ans9 : ¬Possible (outside 13 221) (spread 17 13 0x20010) (spread 17 13 0x20250) (spread 17 13 0x22110) := checked9
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part10Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,u38,u39,u192⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u38 u39 u192 := h0
end Chunk221Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked10 : ¬Possible u0 u38 u39 u192 := Chunk221Part10Cap3200.result
theorem ans10 : ¬Possible (outside 13 221) (spread 17 13 0x20614) (spread 17 13 0x2219c) (spread 17 13 0x2b800) := checked10
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part11Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22]
private def s0 : St := ⟨u0,u193,u194,u195⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private def s4 : St := child s3 4 0
private theorem h4 : Dead s4 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 4 1
private theorem h5 : Dead s5 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 4 2
private theorem h6 : Dead s6 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u193 u194 u195 := h0
end Chunk221Part11Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked11 : ¬Possible u0 u193 u194 u195 := Chunk221Part11Cap3200.result
theorem ans11 : ¬Possible (outside 13 221) (spread 17 13 0x202cc) (spread 17 13 0x20906) (spread 17 13 0x20c00) := checked11
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part12Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [3,6,9,12,15,18,1,14,2,27,25,40]
private def s0 : St := ⟨u0,u31,u31,u196⟩
private def s1 : St := child s0 3 0
private def s2 : St := child s1 6 0
private theorem h2 : Dead s2 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 6 1
private theorem h3 : Dead s3 := checked (fuel:=56) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 6 2
private theorem h4 : Dead s4 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 3 2
private theorem h5 : Dead s5 := checked (fuel:=52) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 3 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u31 u31 u196 := h0
end Chunk221Part12Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked12 : ¬Possible u0 u31 u31 u196 := Chunk221Part12Cap3200.result
theorem ans12 : ¬Possible (outside 13 221) (spread 17 13 0x20008) (spread 17 13 0x20008) (spread 17 13 0x24048) := checked12
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked13 : ¬Possible u0 0x20000000000000000000000400200000000000000000000004000000 0x20000000000000000000000000000100080040020010008004002000 0x20000000004000001000800400200100080040000010008004000000 := Z221Aux.sound 20 _ _ _ _ [2,4,6,8,10,12] (by decide +kernel)
theorem ans13 : ¬Possible (outside 13 221) (spread 17 13 0x20604) (spread 17 13 0x201fe) (spread 17 13 0x25fdc) := checked13
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked14 : ¬Possible u0 0x20000000000000000000000400200000000040020010000004000000 0x20000008004000001000800000200100000040000000000000002000 0x20010000000002001000800000000100080040000010008004002000 := Z221Aux.sound 16 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans14 : ¬Possible (outside 13 221) (spread 17 13 0x20674) (spread 17 13 0x2db42) (spread 17 13 0x339de) := checked14
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part15Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,u197,u32,u198⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u197 u32 u198 := h0
end Chunk221Part15Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked15 : ¬Possible u0 u197 u32 u198 := Chunk221Part15Cap3200.result
theorem ans15 : ¬Possible (outside 13 221) (spread 17 13 0x231de) (spread 17 13 0x2d000) (spread 17 13 0x3073e) := checked15
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part16Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u199,u200,u201⟩
private def s1 : St := child s0 1 0
private def s2 : St := child s1 2 0
private theorem h2 : Dead s2 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 2 1
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 2 2
private theorem h4 : Dead s4 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 1 1
private theorem h5 : Dead s5 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 1 2
private def s7 : St := child s6 2 0
private theorem h7 : Dead s7 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 2 1
private theorem h8 : Dead s8 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 2 2
private theorem h9 : Dead s9 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u199 u200 u201 := h0
end Chunk221Part16Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked16 : ¬Possible u0 u199 u200 u201 := Chunk221Part16Cap3200.result
theorem ans16 : ¬Possible (outside 13 221) (spread 17 13 0x20140) (spread 17 13 0x20442) (spread 17 13 0x20882) := checked16
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part17Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50]
private def s0 : St := ⟨u0,u202,u203,u204⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u202 u203 u204 := h0
end Chunk221Part17Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked17 : ¬Possible u0 u202 u203 u204 := Chunk221Part17Cap3200.result
theorem ans17 : ¬Possible (outside 13 221) (spread 17 13 0x201a0) (spread 17 13 0x2040c) (spread 17 13 0x20620) := checked17
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked18 : ¬Possible u0 0x20010000000000000000000000000100080040020010000000000000 u40 0x20000008004002001000800400000100000000000000000000000000 := Z221Aux.sound 19 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans18 : ¬Possible (outside 13 221) (spread 17 13 0x301f0) (spread 17 13 0x21e7c) (spread 17 13 0x2fd00) := checked18
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part19Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u205,u206,u207⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private def s3 : St := child s2 2 0
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 2 1
private theorem h4 : Dead s4 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 2 2
private theorem h5 : Dead s5 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 1 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u205 u206 u207 := h0
end Chunk221Part19Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked19 : ¬Possible u0 u205 u206 u207 := Chunk221Part19Cap3200.result
theorem ans19 : ¬Possible (outside 13 221) (spread 17 13 0x20002) (spread 17 13 0x2021c) (spread 17 13 0x221ee) := checked19
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked20 : ¬Possible u0 0x20000000000000000000000000200000080040000000000000000000 0x20000000000002000000000000000100000040000000008000002000 0x20000000004000000000800400000100080000000000000000000000 := Z221Aux.sound 18 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans20 : ¬Possible (outside 13 221) (spread 17 13 0x202c0) (spread 17 13 0x2214a) (spread 17 13 0x24d80) := checked20
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part21Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84]
private def s0 : St := ⟨u0,u208,u209,u210⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u208 u209 u210 := h0
end Chunk221Part21Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked21 : ¬Possible u0 u208 u209 u210 := Chunk221Part21Cap3200.result
theorem ans21 : ¬Possible (outside 13 221) (spread 17 13 0x20034) (spread 17 13 0x24480) (spread 17 13 0x221dc) := checked21
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked22 : ¬Possible u0 u41 0x20000000004000000000000000000100080040020010008004000000 u211 := Z221Aux.sound 24 _ _ _ _ [5,10,15,20,25,30,35,40,45] (by decide +kernel)
theorem ans22 : ¬Possible (outside 13 221) (spread 17 13 0x31f7e) (spread 17 13 0x241fc) (spread 17 13 0x2a800) := checked22
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part23Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [11,22,33,44,55,66,1,14,12]
private def s0 : St := ⟨u0,u212,u213,u36⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u212 u213 u36 := h0
end Chunk221Part23Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked23 : ¬Possible u0 u212 u213 u36 := Chunk221Part23Cap3200.result
theorem ans23 : ¬Possible (outside 13 221) (spread 17 13 0x20542) (spread 17 13 0x33900) (spread 17 13 0x20aaa) := checked23
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part24Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40]
private def s0 : St := ⟨u0,u40,u42,u214⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u40 u42 u214 := h0
end Chunk221Part24Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked24 : ¬Possible u0 u40 u42 u214 := Chunk221Part24Cap3200.result
theorem ans24 : ¬Possible (outside 13 221) (spread 17 13 0x21e7c) (spread 17 13 0x26400) (spread 17 13 0x281f8) := checked24
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part25Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24]
private def s0 : St := ⟨u0,u12,u12,u215⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 2
private theorem h5 : Dead s5 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 2 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u12 u12 u215 := h0
end Chunk221Part25Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked25 : ¬Possible u0 u12 u12 u215 := Chunk221Part25Cap3200.result
theorem ans25 : ¬Possible (outside 13 221) (spread 17 13 0x20010) (spread 17 13 0x20010) (spread 17 13 0x20044) := checked25
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part26Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12]
private def s0 : St := ⟨u0,u216,u217,u218⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u216 u217 u218 := h0
end Chunk221Part26Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked26 : ¬Possible u0 u216 u217 u218 := Chunk221Part26Cap3200.result
theorem ans26 : ¬Possible (outside 13 221) (spread 17 13 0x22880) (spread 17 13 0x242f4) (spread 17 13 0x28178) := checked26
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked27 : ¬Possible u0 u211 0x20000000000000001000800000000100000040000010008004002000 0x20010000004002000000000000200100080040020010008004002000 := Z221Aux.sound 21 _ _ _ _ [11,22,33,44,55,66,1,14] (by decide +kernel)
theorem ans27 : ¬Possible (outside 13 221) (spread 17 13 0x2a800) (spread 17 13 0x2195e) (spread 17 13 0x363fe) := checked27
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked28 : ¬Possible u0 0x20000008000000001000000400000000000000000000000000000000 0x20000000000000000000800000000100080000020010000004002000 0x20010000000002001000000400200100000040020010000004002000 := Z221Aux.sound 21 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans28 : ¬Possible (outside 13 221) (spread 17 13 0x29400) (spread 17 13 0x209b6) (spread 17 13 0x33776) := checked28
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part29Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [8,16,24,32,40,48,56,64,72,80]
private def s0 : St := ⟨u0,u219,u220,u221⟩
private def s1 : St := child s0 8 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 8 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 8 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u219 u220 u221 := h0
end Chunk221Part29Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked29 : ¬Possible u0 u219 u220 u221 := Chunk221Part29Cap3200.result
theorem ans29 : ¬Possible (outside 13 221) (spread 17 13 0x20100) (spread 17 13 0x21100) (spread 17 13 0x30310) := checked29
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked30 : ¬Possible u0 0x20000000000000001000800400200000000040020010008004002000 u211 0x20010000004002000000000000000100080040020010008004002000 := Z221Aux.sound 21 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans30 : ¬Possible (outside 13 221) (spread 17 13 0x21e7e) (spread 17 13 0x2a800) (spread 17 13 0x361fe) := checked30
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part31Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u222,u43,u44⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u222 u43 u44 := h0
end Chunk221Part31Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked31 : ¬Possible u0 u222 u43 u44 := Chunk221Part31Cap3200.result
theorem ans31 : ¬Possible (outside 13 221) (spread 17 13 0x20aae) (spread 17 13 0x31800) (spread 17 13 0x245fe) := checked31
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked32 : ¬Possible u0 0x20000000000000000000800000000100080000000010000004002000 u223 0x20000000000002000000000000200000080040020000008004000000 := Z221Aux.sound 24 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans32 : ¬Possible (outside 13 221) (spread 17 13 0x20996) (spread 17 13 0x28a00) (spread 17 13 0x222ec) := checked32
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part33Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22]
private def s0 : St := ⟨u0,u224,u225,u226⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private def s4 : St := child s3 4 0
private theorem h4 : Dead s4 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 4 1
private theorem h5 : Dead s5 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 4 2
private theorem h6 : Dead s6 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u224 u225 u226 := h0
end Chunk221Part33Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked33 : ¬Possible u0 u224 u225 u226 := Chunk221Part33Cap3200.result
theorem ans33 : ¬Possible (outside 13 221) (spread 17 13 0x20194) (spread 17 13 0x20644) (spread 17 13 0x30c00) := checked33
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part34Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,1,14,12,2,27]
private def s0 : St := ⟨u0,u45,u227,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u45 u227 u3 := h0
end Chunk221Part34Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked34 : ¬Possible u0 u45 u227 u3 := Chunk221Part34Cap3200.result
theorem ans34 : ¬Possible (outside 13 221) (spread 17 13 0x21ade) (spread 17 13 0x265fe) (spread 17 13 0x3c000) := checked34
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part35Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,1,14,12,2,27,25]
private def s0 : St := ⟨u0,u228,u229,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u228 u229 u3 := h0
end Chunk221Part35Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked35 : ¬Possible u0 u228 u229 u3 := Chunk221Part35Cap3200.result
theorem ans35 : ¬Possible (outside 13 221) (spread 17 13 0x219de) (spread 17 13 0x266ee) (spread 17 13 0x3c000) := checked35
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked36 : ¬Possible u0 0x20000000000000001000000000000000080040000010008004002000 0x20010008004000000000000400200100080000000000000000000000 0x20000000004000000000000000000000000000020000000004002000 := Z221Aux.sound 21 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans36 : ¬Possible (outside 13 221) (spread 17 13 0x210de) (spread 17 13 0x3c780) (spread 17 13 0x24026) := checked36
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked37 : ¬Possible u0 0x20000008000000000000000000000100000040020000008000002000 0x20000000004000000000000000200000080040000010000004002000 0x20010000000002001000800400000000080040000000000000000000 := Z221Aux.sound 17 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans37 : ¬Possible (outside 13 221) (spread 17 13 0x2816a) (spread 17 13 0x242d6) (spread 17 13 0x33cc0) := checked37
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part38Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [10,20,30,40,50,60,1,14,12,2,27]
private def s0 : St := ⟨u0,u230,u231,u13⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u230 u231 u13 := h0
end Chunk221Part38Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked38 : ¬Possible u0 u230 u231 u13 := Chunk221Part38Cap3200.result
theorem ans38 : ¬Possible (outside 13 221) (spread 17 13 0x22aae) (spread 17 13 0x2957e) (spread 17 13 0x36000) := checked38
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked39 : ¬Possible u0 0x20000000000000001000000400000100000040020010008000002000 0x20000000000002000000000000200000080000020000008004002000 u232 := Z221Aux.sound 27 _ _ _ _ [9,18,27,36,45,54,1,14] (by decide +kernel)
theorem ans39 : ¬Possible (outside 13 221) (spread 17 13 0x2157a) (spread 17 13 0x222ae) (spread 17 13 0x3f800) := checked39
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part40Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,14,27]
private def s0 : St := ⟨u0,u233,u234,u235⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=55) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private theorem h6 : Dead s6 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u233 u234 u235 := h0
end Chunk221Part40Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked40 : ¬Possible u0 u233 u234 u235 := Chunk221Part40Cap3200.result
theorem ans40 : ¬Possible (outside 13 221) (spread 17 13 0x20292) (spread 17 13 0x2050a) (spread 17 13 0x24600) := checked40
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked41 : ¬Possible u0 0x20000000004002000000000400000000080040020000008004002000 u223 0x20010000000000001000800000000100080040000000008004002000 := Z221Aux.sound 19 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans41 : ¬Possible (outside 13 221) (spread 17 13 0x264ee) (spread 17 13 0x28a00) (spread 17 13 0x319ce) := checked41
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked42 : ¬Possible u0 0x20000000000000000000000000000100080040000000008000002000 u38 0x20010000004002001000800400200100080000000000000000000000 := Z221Aux.sound 29 _ _ _ _ [11,22,33,44,55,66,1,14,12] (by decide +kernel)
theorem ans42 : ¬Possible (outside 13 221) (spread 17 13 0x201ca) (spread 17 13 0x20614) (spread 17 13 0x37f80) := checked42
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part43Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81,90,99,108,1,14,12]
private def s0 : St := ⟨u0,u236,u237,u13⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u236 u237 u13 := h0
end Chunk221Part43Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked43 : ¬Possible u0 u236 u237 u13 := Chunk221Part43Cap3200.result
theorem ans43 : ¬Possible (outside 13 221) (spread 17 13 0x2357e) (spread 17 13 0x28abe) (spread 17 13 0x36000) := checked43
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part44Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [10,20,30,40,50,60,70,80,90,100,110,120,1,14,12,2,27]
private def s0 : St := ⟨u0,u46,u47,u13⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u46 u47 u13 := h0
end Chunk221Part44Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked44 : ¬Possible u0 u46 u47 u13 := Chunk221Part44Cap3200.result
theorem ans44 : ¬Possible (outside 13 221) (spread 17 13 0x2157e) (spread 17 13 0x2aaaa) (spread 17 13 0x36000) := checked44
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked45 : ¬Possible u0 0x20010000000002001000800000000100080040000010008004002000 u223 u48 := Z221Aux.sound 20 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans45 : ¬Possible (outside 13 221) (spread 17 13 0x339de) (spread 17 13 0x28a00) (spread 17 13 0x246fe) := checked45
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked46 : ¬Possible u0 0x20000000004000000000000000200000080040020010008004002000 0x20000008000002000000800400000100000040000010008004002000 0x20010000000000001000800400000000000040020000000000000000 := Z221Aux.sound 17 _ _ _ _ [5,10,15,20,25,30] (by decide +kernel)
theorem ans46 : ¬Possible (outside 13 221) (spread 17 13 0x242fe) (spread 17 13 0x2ad5e) (spread 17 13 0x31c60) := checked46
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked47 : ¬Possible u0 0x20000000004000000000000400000100080040020000008004002000 u45 0x20010008004002001000800400000000000000000000000000000000 := Z221Aux.sound 20 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans47 : ¬Possible (outside 13 221) (spread 17 13 0x245ee) (spread 17 13 0x21ade) (spread 17 13 0x3fc00) := checked47
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part48Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12]
private def s0 : St := ⟨u0,u33,u238,u239⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u33 u238 u239 := h0
end Chunk221Part48Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked48 : ¬Possible u0 u33 u238 u239 := Chunk221Part48Cap3200.result
theorem ans48 : ¬Possible (outside 13 221) (spread 17 13 0x229be) (spread 17 13 0x2525a) (spread 17 13 0x30600) := checked48
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked49 : ¬Possible u0 0x20000000000000001000800000000000080040000010008004002000 0x20000000000002000000000400000000000040020000000004002000 u232 := Z221Aux.sound 25 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans49 : ¬Possible (outside 13 221) (spread 17 13 0x218de) (spread 17 13 0x22466) (spread 17 13 0x3f800) := checked49
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked50 : ¬Possible u0 0x20000008004000001000000400200000080000000000000000000000 u39 0x20010000000000000000000400200100000000000010008004002000 := Z221Aux.sound 17 _ _ _ _ [9,18,27,36,45,54,1,14] (by decide +kernel)
theorem ans50 : ¬Possible (outside 13 221) (spread 17 13 0x2d680) (spread 17 13 0x2219c) (spread 17 13 0x3071e) := checked50
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked51 : ¬Possible u0 u36 u46 u232 := Z221Aux.sound 29 _ _ _ _ [11,22,33,44,55,66,1,14,12,2,27] (by decide +kernel)
theorem ans51 : ¬Possible (outside 13 221) (spread 17 13 0x20aaa) (spread 17 13 0x2157e) (spread 17 13 0x3f800) := checked51
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part52Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u11,u11,u240⟩
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private theorem h2 : Dead s2 := checked (fuel:=55) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 10 1
private theorem h3 : Dead s3 := checked (fuel:=54) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 10 2
private theorem h4 : Dead s4 := checked (fuel:=67) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 5 2
private theorem h5 : Dead s5 := checked (fuel:=69) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u11 u11 u240 := h0
end Chunk221Part52Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked52 : ¬Possible u0 u11 u11 u240 := Chunk221Part52Cap3200.result
theorem ans52 : ¬Possible (outside 13 221) (spread 17 13 0x20020) (spread 17 13 0x20020) (spread 17 13 0x29020) := checked52
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part53Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,1,14,12,2,27]
private def s0 : St := ⟨u0,u33,u241,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u33 u241 u3 := h0
end Chunk221Part53Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked53 : ¬Possible u0 u33 u241 u3 := Chunk221Part53Cap3200.result
theorem ans53 : ¬Possible (outside 13 221) (spread 17 13 0x229be) (spread 17 13 0x256fe) (spread 17 13 0x3c000) := checked53
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part54Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,1,14,12,2,27]
private def s0 : St := ⟨u0,u242,u48,u3⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u242 u48 u3 := h0
end Chunk221Part54Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked54 : ¬Possible u0 u242 u48 u3 := Chunk221Part54Cap3200.result
theorem ans54 : ¬Possible (outside 13 221) (spread 17 13 0x239de) (spread 17 13 0x246fe) (spread 17 13 0x3c000) := checked54
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked55 : ¬Possible u0 u44 u47 u43 := Z221Aux.sound 24 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans55 : ¬Possible (outside 13 221) (spread 17 13 0x245fe) (spread 17 13 0x2aaaa) (spread 17 13 0x31800) := checked55
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked56 : ¬Possible u0 0x20010000000000000000000000000100080040000000000000000000 0x20000000004002000000000400200000000040020000008004002000 0x20000008000000001000800400200000000040000010008004002000 := Z221Aux.sound 17 _ _ _ _ [3,6,9,12,15,18,21] (by decide +kernel)
theorem ans56 : ¬Possible (outside 13 221) (spread 17 13 0x301c0) (spread 17 13 0x2666e) (spread 17 13 0x29e5e) := checked56
end Palette221
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk221Part57Cap3200
open Z221Aux Z221AuxP Z221Axis Z221Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84]
private def s0 : St := ⟨u0,u243,u32,u41⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u243 u32 u41 := h0
end Chunk221Part57Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked57 : ¬Possible u0 u243 u32 u41 := Chunk221Part57Cap3200.result
theorem ans57 : ¬Possible (outside 13 221) (spread 17 13 0x221fe) (spread 17 13 0x2d000) (spread 17 13 0x31f7e) := checked57
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked58 : ¬Possible u0 0x20000000004000000000800400000100080000020010000004002000 0x20000008000000001000000400000000000000000000000000000000 0x20010000000002001000000000200100080040020010008004002000 := Z221Aux.sound 19 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans58 : ¬Possible (outside 13 221) (spread 17 13 0x24db6) (spread 17 13 0x29400) (spread 17 13 0x333fe) := checked58
end Palette221
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette221
open Z221Aux Z221KPalette
private theorem checked59 : ¬Possible u0 0x20000000000000001000800400000100000040020010008004002000 u42 0x20010008004000000000000000200100080040020010008004000000 := Z221Aux.sound 19 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans59 : ¬Possible (outside 13 221) (spread 17 13 0x21d7e) (spread 17 13 0x26400) (spread 17 13 0x3c3fc) := checked59
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group0 : List Rule := [Rule.mk 0x200a0 0x20180 0x20424,Rule.mk 0x201a8 0x21840 0x377fe,Rule.mk 0x20020 0x20070 0x21420,Rule.mk 0x2011a 0x20288 0x34600,Rule.mk 0x20102 0x20280 0x25f80,Rule.mk 0x212de 0x24024 0x331f8,Rule.mk 0x20040 0x20104 0x28414,Rule.mk 0x20472 0x20aaa 0x30006]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group8 : List Rule := [Rule.mk 0x28100 0x239c4 0x242c0,Rule.mk 0x20010 0x20250 0x22110,Rule.mk 0x20614 0x2219c 0x2b800,Rule.mk 0x202cc 0x20906 0x20c00,Rule.mk 0x20008 0x20008 0x24048,Rule.mk 0x20604 0x201fe 0x25fdc,Rule.mk 0x20674 0x2db42 0x339de,Rule.mk 0x231de 0x2d000 0x3073e]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group16 : List Rule := [Rule.mk 0x20140 0x20442 0x20882,Rule.mk 0x201a0 0x2040c 0x20620,Rule.mk 0x301f0 0x21e7c 0x2fd00,Rule.mk 0x20002 0x2021c 0x221ee,Rule.mk 0x202c0 0x2214a 0x24d80,Rule.mk 0x20034 0x24480 0x221dc,Rule.mk 0x31f7e 0x241fc 0x2a800,Rule.mk 0x20542 0x33900 0x20aaa]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group24 : List Rule := [Rule.mk 0x21e7c 0x26400 0x281f8,Rule.mk 0x20010 0x20010 0x20044,Rule.mk 0x22880 0x242f4 0x28178,Rule.mk 0x2a800 0x2195e 0x363fe,Rule.mk 0x29400 0x209b6 0x33776,Rule.mk 0x20100 0x21100 0x30310,Rule.mk 0x21e7e 0x2a800 0x361fe,Rule.mk 0x20aae 0x31800 0x245fe]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group32 : List Rule := [Rule.mk 0x20996 0x28a00 0x222ec,Rule.mk 0x20194 0x20644 0x30c00,Rule.mk 0x21ade 0x265fe 0x3c000,Rule.mk 0x219de 0x266ee 0x3c000,Rule.mk 0x210de 0x3c780 0x24026,Rule.mk 0x2816a 0x242d6 0x33cc0,Rule.mk 0x22aae 0x2957e 0x36000,Rule.mk 0x2157a 0x222ae 0x3f800]
theorem group32_ok (r : Rule) (h : r ∈ group32) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group40 : List Rule := [Rule.mk 0x20292 0x2050a 0x24600,Rule.mk 0x264ee 0x28a00 0x319ce,Rule.mk 0x201ca 0x20614 0x37f80,Rule.mk 0x2357e 0x28abe 0x36000,Rule.mk 0x2157e 0x2aaaa 0x36000,Rule.mk 0x339de 0x28a00 0x246fe,Rule.mk 0x242fe 0x2ad5e 0x31c60,Rule.mk 0x245ee 0x21ade 0x3fc00]
theorem group40_ok (r : Rule) (h : r ∈ group40) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group48 : List Rule := [Rule.mk 0x229be 0x2525a 0x30600,Rule.mk 0x218de 0x22466 0x3f800,Rule.mk 0x2d680 0x2219c 0x3071e,Rule.mk 0x20aaa 0x2157e 0x3f800,Rule.mk 0x20020 0x20020 0x29020,Rule.mk 0x229be 0x256fe 0x3c000,Rule.mk 0x239de 0x246fe 0x3c000,Rule.mk 0x245fe 0x2aaaa 0x31800]
theorem group48_ok (r : Rule) (h : r ∈ group48) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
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
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
def group56 : List Rule := [Rule.mk 0x301c0 0x2666e 0x29e5e,Rule.mk 0x221fe 0x2d000 0x31f7e,Rule.mk 0x24db6 0x29400 0x333fe,Rule.mk 0x21d7e 0x26400 0x3c3fc]
theorem group56_ok (r : Rule) (h : r ∈ group56) : ¬Possible (outside 13 221) (spread 17 13 r.a) (spread 17 13 r.b) (spread 17 13 r.c) := by
  simp only [group56,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ans56
  · exact ans57
  · exact ans58
  · exact ans59
end Palette221
set_option maxRecDepth 40000
namespace Palette221
open Z221Aux Z221KPalette
theorem result : ¬TargetSums.Avoidable 221 3 := by
  apply reduce (q:=17) (d:=13) (lim:=221) (by decide) coverage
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
end Palette221

theorem TargetSums.composite_221 : TargetSums.composite_221.Statement := Palette221.result
