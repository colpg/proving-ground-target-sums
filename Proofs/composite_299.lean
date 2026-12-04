import TargetSums.Statements
namespace Z299Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z299Sum
namespace Z299Axis
open Z299Sum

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

end Z299Axis

namespace Z299Aux
open Z299Sum Z299Axis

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

end Z299Aux
namespace Z299Aux
open Z299Sum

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

end Z299Aux
namespace Z299AuxP
open Z299Sum Z299Axis Z299Aux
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
  apply Z299Aux.splitSafe mem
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
  Z299Aux.sound _ _ _ _ _ ps ok
end Z299AuxP
namespace Z299Aux
open Z299Sum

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

end Z299Aux
namespace Z299Aux
open Z299Sum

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

end Z299Aux
namespace Z299Aux
open Z299Sum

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
end Z299Aux

namespace Z299KPalette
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
end Z299KPalette

namespace Z299KPalette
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

end Z299KPalette

namespace Z299KPalette
open Z299Aux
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

end Z299KPalette
namespace Z299KPalette
open Z299Aux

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

end Z299KPalette
namespace Z299KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z299Axis.low (if f=0 then l else f)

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
end Z299KPalette
namespace Palette299
private abbrev u0 : Nat := 0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe
end Palette299
open Palette299
namespace Palette299
def rules : List Z299KPalette.Rule := [
  Z299KPalette.Rule.mk 0x800400 0x800400 0x902400,
  Z299KPalette.Rule.mk 0x800060 0x800084 0x8001f0,
  Z299KPalette.Rule.mk 0x800088 0x80010c 0x800814,
  Z299KPalette.Rule.mk 0x802202 0x80059e 0x828200,
  Z299KPalette.Rule.mk 0x801414 0x802802 0x813000,
  Z299KPalette.Rule.mk 0x844eee 0xf3c000 0x91376e,
  Z299KPalette.Rule.mk 0x800eac 0x803124 0xb7f400,
  Z299KPalette.Rule.mk 0x81e9fe 0x8207be 0x96c000,
  Z299KPalette.Rule.mk 0x80318e 0x808c0e 0xbfe000,
  Z299KPalette.Rule.mk 0x800a80 0x804840 0x8200a2,
  Z299KPalette.Rule.mk 0x8805d8 0x800300 0xa00814,
  Z299KPalette.Rule.mk 0x800100 0x800100 0x818100,
  Z299KPalette.Rule.mk 0x805808 0x820a3c 0x881310,
  Z299KPalette.Rule.mk 0x820c38 0x8022da 0xcc1380,
  Z299KPalette.Rule.mk 0x8049d6 0x82927e 0xffe000,
  Z299KPalette.Rule.mk 0x80150a 0x80a2aa 0xc4a800,
  Z299KPalette.Rule.mk 0x800040 0x80025c 0x800832,
  Z299KPalette.Rule.mk 0x8696fe 0x916dfe 0xff0000,
  Z299KPalette.Rule.mk 0x80288e 0x811438 0xd9b000,
  Z299KPalette.Rule.mk 0x82aaaa 0x8151fa 0xdec000,
  Z299KPalette.Rule.mk 0x88a800 0x854f9e 0x9017c0,
  Z299KPalette.Rule.mk 0x848cfc 0x99377e 0xf3f9e0,
  Z299KPalette.Rule.mk 0x8004ee 0xc01886 0x822880,
  Z299KPalette.Rule.mk 0x81ab7e 0x8657fe 0xffe000,
  Z299KPalette.Rule.mk 0x801550 0xaaaaaa 0xdffffe,
  Z299KPalette.Rule.mk 0x844e7e 0x8a33ee 0xfefc00,
  Z299KPalette.Rule.mk 0x800f78 0xc0f8fe 0xa7d400,
  Z299KPalette.Rule.mk 0x800044 0x800040 0x8210c0,
  Z299KPalette.Rule.mk 0x80b0fc 0x810d3e 0xbff800,
  Z299KPalette.Rule.mk 0x85cffe 0x8a33fe 0xfe0000,
  Z299KPalette.Rule.mk 0x800900 0x802880 0x8500c2,
  Z299KPalette.Rule.mk 0x804ca6 0x813376 0xfff800,
  Z299KPalette.Rule.mk 0x804112 0x8aaaaa 0xd89b16,
  Z299KPalette.Rule.mk 0x800822 0x801420 0x811004,
  Z299KPalette.Rule.mk 0xc33bfe 0x8cceee 0xb56800]
end Palette299
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette299
open Z299KPalette
private theorem h4 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xffe000 0x800000 0x800000 := walk_sound (bits:=6) 16 _ _ _ _ 0xe83110a0a170b8045db9b003a0c143a14263712011061708830985c6e2606e7c6e44037121b890001878303018883030180cbc18180c4418180c06031d060603018dc02908018180c00a2e170b80dcdc02e1a120684801c8480e1202e00170d0907c3801c8480e0b800a0c4209370426e09370029087d08002850dc0e3e0481805c0 0 (by decide +kernel) 23
private theorem h5 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xfe0000 0x880000 0x800000 := walk_sound (bits:=6) 19 _ _ _ _ 0x20a40706e038442411031b81d830303131317008b8261c14384c3828704c261980045c0091100c3e218180110a01170b850b80fd0c0802060b830b802434180031f00c00045c020dc4c02e0626003a3e02870341800c2801717171700dc9800c003007e120b8b8fe1818018038f8701a00008b824180c020600cb8012148621430dcf80dc048882828045c4f047c1f00e0c1c181c1838300c6e00109370f8005c347c370024dc3e000 0 (by decide +kernel) 23
private theorem h3 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xfe0000 0x800000 0x800000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h8 : ¬Fits (Miss 23 rules) 23 0x6fffe0 0xff0000 0x900000 0x800008 := walk_sound (bits:=6) 15 _ _ _ _ 0x4020100846040404dc0203090010280181130b8080c2404000206001170a000424040901006001009b80050a0101015b802009003171b800c0c2400600480cb85c05c2400120c028e4281400812063f060041b81202003f090305c6e8600406020017370200020 0 (by decide +kernel) 23
private theorem h9 : ¬Fits (Miss 23 rules) 23 0x6fffe0 0xf00000 0x990000 0x800008 := walk_sound (bits:=6) 14 _ _ _ _ 0x202e009081705cb850b891742066e00040c004008b8008010042c080809b8de183001414041805c6e0022e002060040414000141406e0c060a005c06e4c000040b80840145d0c2e2e0100700281b9b8145c009010a0080060202800 0 (by decide +kernel) 23
private theorem h10 : ¬Fits (Miss 23 rules) 23 0x6fffe0 0xf00000 0x900000 0x880008 := walk_sound (bits:=6) 14 _ _ _ _ 0x201702e0420417010020200202062e0100401604dcdc0216040404dc2e37002002001026a40020a0a02401030606018481424000800480930489b726000a0b82e0a420037170080985c02801743171b8b83008002061b8022e0017004010020040100 0 (by decide +kernel) 23
private theorem h7 : ¬Fits (Miss 23 rules) 23 0x6ffff0 0xf00000 0x900000 0x800008 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h8
  · intro e0 bit; exact h9
  · intro e0 e1 bit; exact h10
private theorem h6 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xf00000 0x900000 0x800000 := by
  apply split (p:=20) (by decide)
  · intro bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0xf00000 : Nat).testBit 20 ≠ false) = true)) bit)
  · intro e0 bit; exact False.elim ((of_decide_eq_true (by decide : decide ((0x900000 : Nat).testBit 20 ≠ false) = true)) bit)
  · intro e0 e1 bit; exact h7
private theorem h2 : ¬Fits (Miss 23 rules) 23 0x7ffff8 0xf00000 0x800000 0x800000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h3
  · intro e0 bit; exact h6
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h13 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xdd8000 0xa00000 0x800000 := walk_sound (bits:=6) 16 _ _ _ _ 0x5c0d85050510c006e0980b8b89805004806e14264c282828021402e142edc02e3e1f0100f47a05c0060305c004821801302e260501f8600205c5c1b9e80006061f030521807c14213e370060608601f01f001f05c7c05c171f00171f001f000 0 (by decide +kernel) 23
private theorem h14 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xd80000 0xaa0000 0x800000 := walk_sound (bits:=6) 19 _ _ _ _ 0xa02e048430526265c031300261548282e3d7a4cf4289850985130a1e85130a130a26140985130a130a2614130a261426144c280f43930a0a07261414000409130c26190d0c8641430582048986130c868609130c26190d0c009130c26190d0c824300140428020284db8004130370070f0c1e190c4100ba180b8004dc01010030170210a214300b837261b80003003898009e089c987820f040f041e08828213c103e09c01f62005c7c00385006e3e000 0 (by decide +kernel) 23
private theorem h15 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xd80000 0xa00000 0x880000 := walk_sound (bits:=6) 16 _ _ _ _ 0x2a00b85c0a8a85c3d261414650c1e800081224180c0a142a1018542006041a101428300122418028085c140030500a060003070edc030180005003700244817120a06e0010011e805c1b8705005c12005c5c6e14037270f0413218f803061401d680120270a0e1f0a00e0dc09002a003850080090f800 0 (by decide +kernel) 23
private theorem h12 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xd80000 0xa00000 0x800000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xcc0000 0xb40000 0x800000 := walk_sound (bits:=6) 20 _ _ _ _ 0xba10a85e90bd10bd217a0280020b9b00200802043174300c185c0100340c48061c00183000b9e9e80120cdc020020020a1900436320010082864021b0040067c2101717005cb8b80181800c06e017176e0b8b90c00900 0 (by decide +kernel) 23
private theorem h18 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xbf4000 0x800000 := walk_sound (bits:=6) 16 _ _ _ _ 0xa050028500a141400180060c181b81701818113018017015c8003037005c2d02e0c060022e05c005c880066404214e40064064001831e000b82800b806dc6e017002e06003034002a12100000 0 (by decide +kernel) 23
private theorem h19 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xb40000 0x880000 := walk_sound (bits:=6) 15 _ _ _ _ 0x42104c01708402e5c2e00b406e0018185db8006060424c04151414060a0046484001000405050044c4c14000301801b5001bb70028480090850482e002e0090c062602898380f837001130a00dcdc3993700b40d6801c05c02e0b800100 0 (by decide +kernel) 23
private theorem h16 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xc00000 0xb40000 0x800000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xcc0000 0xa00000 0x900000 := walk_sound (bits:=6) 15 _ _ _ _ 0x1b81b700dc0024c985098f49806402e05048260c061206001000085c03703702e1b8045c170008044c0020100401008040cf4040370109021000081400130e042004017010dc040108600217017008480b81a1000 0 (by decide +kernel) 23
private theorem h22 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xaa0000 0x900000 := walk_sound (bits:=6) 17 _ _ _ _ 0x18011b83066e0c18f000f4980028170260a01c1800d0801930040171705c020b80040213005c01018dc004020040200242e1326141426260980400402070a3ea40e147d480e147d481c28fa905205c00c0020102e0010080 0 (by decide +kernel) 23
private theorem h23 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xa00000 0x990000 := walk_sound (bits:=6) 14 _ _ _ _ 0x2600b85c05c01010c018000603700b80100414350a0002e370017060c00c8005cb80142026e0170100e132e0000400200 0 (by decide +kernel) 23
private theorem h20 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xc00000 0xa00000 0x900000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h21
  · intro e0 bit; exact h22
  · intro e0 e1 bit; exact h23
private theorem h11 : ¬Fits (Miss 23 rules) 23 0x7ffff8 0xc00000 0xa00000 0x800000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h12
  · intro e0 bit; exact h16
  · intro e0 e1 bit; exact h20
private theorem h1 : ¬Fits (Miss 23 rules) 23 0x7ffffc 0xc00000 0x800000 0x800000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h11
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h0 : ¬Fits (Miss 23 rules) 23 0x7ffffe 0x800000 0x800000 0x800000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem coverage (f : Nat → Fin 3) (no : ¬TargetSums.Represented 23 f) : ∃ r∈rules,Has 23 f r := covering h0 f no
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked0 : ¬Possible u0 0x800000000000000000000000000000000000000000400000000000000000000000000000000 0x800000000000000000000000000000000000000000400000000000000000000000000000000 0x800000000100000000000000000000002000000000400000000000000000000000000000000 := Z299Aux.sound 52 _ _ _ _ [10,20,30,40,50,60,70,80,90,100,110,120,1,14,12] (by decide +kernel)
theorem ans0 : ¬Possible (outside 13 299) (spread 23 13 0x800400) (spread 23 13 0x800400) (spread 23 13 0x902400) := checked0
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked1 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000000040020000000000000000 0x800000000000000000000000000000000000000000000000000080000000000000004000000 0x800000000000000000000000000000000000000000000000100080040020010000000000000 := Z299Aux.sound 26 _ _ _ _ [5,10,15,20,25,30,1,14,12,2,27] (by decide +kernel)
theorem ans1 : ¬Possible (outside 13 299) (spread 23 13 0x800060) (spread 23 13 0x800084) (spread 23 13 0x8001f0) := checked1
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked2 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000080000000000008000000000 0x800000000000000000000000000000000000000000000000100000000000000008004000000 0x800000000000000000000000000000000000000800000000000000000000010000004000000 := Z299Aux.sound 25 _ _ _ _ [2,4,6,8,10,12,1,14,27,25] (by decide +kernel)
theorem ans2 : ¬Possible (outside 13 299) (spread 23 13 0x800088) (spread 23 13 0x80010c) (spread 23 13 0x800814) := checked2
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked3 : ¬Possible u0 0x800000000000000000000000000000002000000000000200000000000000000000000002000 0x800000000000000000000000000000000000000000400000100080000000010008004002000 0x800000000000000000020000008000000000000000000200000000000000000000000000000 := Z299Aux.sound 38 _ _ _ _ [1,2,3,4,5,6,14,12,27,25,40] (by decide +kernel)
theorem ans3 : ¬Possible (outside 13 299) (spread 23 13 0x802202) (spread 23 13 0x80059e) (spread 23 13 0x828200) := checked3
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked4 : ¬Possible u0 0x800000000000000000000000000000000001000000400000000000000000010000004000000 0x800000000000000000000000000000002000000800000000000000000000000000000002000 0x800000000000000000000010000000002001000000000000000000000000000000000000000 := Z299Aux.sound 71 _ _ _ _ [1,2,3,4,5,6,14,12,27,25,40,38] (by decide +kernel)
theorem ans4 : ¬Possible (outside 13 299) (spread 23 13 0x801414) (spread 23 13 0x802802) (spread 23 13 0x813000) := checked4
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked5 : ¬Possible u0 0x800000000000000040000000000004000000000800400200000080040020000008004002000 0x800400200100000000020010008004000000000000000000000000000000000000000000000 0x800000000100000000000010000000002001000000400200100000040020000008004002000 := Z299Aux.sound 29 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans5 : ¬Possible (outside 13 299) (spread 23 13 0x844eee) (spread 23 13 0xf3c000) (spread 23 13 0x91376e) := checked5
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked6 : ¬Possible u0 0x800000000000000000000000000000000000000800400200000080000020000008004000000 0x800000000000000000000000000000002001000000000000100000000020000000004000000 0x800000200100000040020010008004002001000000400000000000000000000000000000000 := Z299Aux.sound 27 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans6 : ¬Possible (outside 13 299) (spread 23 13 0x800eac) (spread 23 13 0x803124) (spread 23 13 0xb7f400) := checked6
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked7 : ¬Possible u0 0x800000000000000000000010008004002000000800000000100080040020010008004002000 0x800000000000000000020000000000000000000000400200100080000020010008004002000 0x800000000100000040020000008004000000000000000000000000000000000000000000000 := Z299Aux.sound 24 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans7 : ¬Possible (outside 13 299) (spread 23 13 0x81e9fe) (spread 23 13 0x8207be) (spread 23 13 0x96c000) := checked7
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked8 : ¬Possible u0 0x800000000000000000000000000000002001000000000000100080000000000008004002000 0x800000000000000000000000008000000000000800400000000000000000000008004002000 0x800000200100080040020010008004002000000000000000000000000000000000000000000 := Z299Aux.sound 44 _ _ _ _ [3,6,9,12,15,18,21,24,27,30,33] (by decide +kernel)
theorem ans8 : ¬Possible (outside 13 299) (spread 23 13 0x80318e) (spread 23 13 0x808c0e) (spread 23 13 0xbfe000) := checked8
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked9 : ¬Possible u0 0x800000000000000000000000000000000000000800000200000080000000000000000000000 0x800000000000000000000000000004000000000800000000000000040000000000000000000 0x800000000000000000020000000000000000000000000000000080000020000000000002000 := Z299Aux.sound 23 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans9 : ¬Possible (outside 13 299) (spread 23 13 0x800a80) (spread 23 13 0x804840) (spread 23 13 0x8200a2) := checked9
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked10 : ¬Possible u0 0x800000000000080000000000000000000000000000400000100080040000010008000000000 0x800000000000000000000000000000000000000000000200100000000000000000000000000 0x800000200000000000000000000000000000000800000000000000000000010000004000000 := Z299Aux.sound 25 _ _ _ _ [4,8,12,16,20,24,28,32,36] (by decide +kernel)
theorem ans10 : ¬Possible (outside 13 299) (spread 23 13 0x8805d8) (spread 23 13 0x800300) (spread 23 13 0xa00814) := checked10
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked11 : ¬Possible u0 0x800000000000000000000000000000000000000000000000100000000000000000000000000 0x800000000000000000000000000000000000000000000000100000000000000000000000000 0x800000000000000000000010008000000000000000000000100000000000000000000000000 := Z299Aux.sound 54 _ _ _ _ [8,16,24,32,40,48,56,64,72,80,88,96] (by decide +kernel)
theorem ans11 : ¬Possible (outside 13 299) (spread 23 13 0x800100) (spread 23 13 0x800100) (spread 23 13 0x818100) := checked11
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked12 : ¬Possible u0 0x800000000000000000000000000004000001000800000000000000000000000008000000000 0x800000000000000000020000000000000000000800000200000000000020010008004000000 0x800000000000080000000000000000000001000000000200100000000000010000000000000 := Z299Aux.sound 23 _ _ _ _ [3,6,9,12,15,18,21,24,27] (by decide +kernel)
theorem ans12 : ¬Possible (outside 13 299) (spread 23 13 0x805808) (spread 23 13 0x820a3c) (spread 23 13 0x881310) := checked12
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked13 : ¬Possible u0 0x800000000000000000020000000000000000000800400000000000000020010008000000000 0x800000000000000000000000000000002000000000000200000080040000010008000002000 0x800400000000080040000000000000000001000000000200100080000000000000000000000 := Z299Aux.sound 20 _ _ _ _ [3,6,9,12,15,18,21,24,27] (by decide +kernel)
theorem ans13 : ¬Possible (outside 13 299) (spread 23 13 0x820c38) (spread 23 13 0x8022da) (spread 23 13 0xcc1380) := checked13
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked14 : ¬Possible u0 0x800000000000000000000000000004000000000800000000100080040000010000004002000 0x800000000000000000020000008000000001000000000200000000040020010008004002000 0x800400200100080040020010008004002000000000000000000000000000000000000000000 := Z299Aux.sound 24 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans14 : ¬Possible (outside 13 299) (spread 23 13 0x8049d6) (spread 23 13 0x82927e) (spread 23 13 0xffe000) := checked14
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked15 : ¬Possible u0 0x800000000000000000000000000000000001000000400000100000000000000008000002000 0x800000000000000000000000008000002000000000000200000080000020000008000002000 0x800400000000000040000000008000002000000800000000000000000000000000000000000 := Z299Aux.sound 40 _ _ _ _ [3,6,9,12,15,18,21,24,27,30,33] (by decide +kernel)
theorem ans15 : ¬Possible (outside 13 299) (spread 23 13 0x80150a) (spread 23 13 0x80a2aa) (spread 23 13 0xc4a800) := checked15
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked16 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000000040000000000000000000 0x800000000000000000000000000000000000000000000200000000040000010008004000000 0x800000000000000000000000000000000000000800000000000000000020010000000002000 := Z299Aux.sound 23 _ _ _ _ [4,8,12,16,20,24,1,14,2,27] (by decide +kernel)
theorem ans16 : ¬Possible (outside 13 299) (spread 23 13 0x800040) (spread 23 13 0x80025c) (spread 23 13 0x800832) := checked16
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked17 : ¬Possible u0 0x800000000000000040020000008000000001000000400200000080040020010008004002000 0x800000000100000000000010000004002000000800400000100080040020010008004002000 0x800400200100080040020010000000000000000000000000000000000000000000000000000 := Z299Aux.sound 33 _ _ _ _ [10,20,30,40,50,60,70,80] (by decide +kernel)
theorem ans17 : ¬Possible (outside 13 299) (spread 23 13 0x8696fe) (spread 23 13 0x916dfe) (spread 23 13 0xff0000) := checked17
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked18 : ¬Possible u0 0x800000000000000000000000000000002000000800000000000080000000000008004002000 0x800000000000000000000010000000000001000000400000000000000020010008000000000 0x800400000100080000000010008000002001000000000000000000000000000000000000000 := Z299Aux.sound 35 _ _ _ _ [3,6,9,12,15,18,21,24,27,30] (by decide +kernel)
theorem ans18 : ¬Possible (outside 13 299) (spread 23 13 0x80288e) (spread 23 13 0x811438) (spread 23 13 0xd9b000) := checked18
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked19 : ¬Possible u0 0x800000000000000000020000008000002000000800000200000080000020000008000002000 0x800000000000000000000010000004000001000000000000100080040020010008000002000 0x800400000100080040020000008004000000000000000000000000000000000000000000000 := Z299Aux.sound 24 _ _ _ _ [11,22,33,44,55,66,1,14,12] (by decide +kernel)
theorem ans19 : ¬Possible (outside 13 299) (spread 23 13 0x82aaaa) (spread 23 13 0x8151fa) (spread 23 13 0xdec000) := checked19
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked20 : ¬Possible u0 0x800000000000080000000000008000002000000800000000000000000000000000000000000 0x800000000000000040000010000004000000000800400200100080000000010008004002000 0x800000000100000000000000000000000001000000400200100080040000000000000000000 := Z299Aux.sound 21 _ _ _ _ [7,14,21,28,35,42,49,56,63,70,77,84] (by decide +kernel)
theorem ans20 : ¬Possible (outside 13 299) (spread 23 13 0x88a800) (spread 23 13 0x854f9e) (spread 23 13 0x9017c0) := checked20
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked21 : ¬Possible u0 0x800000000000000040000000008000000000000800400000000080040020010008004000000 0x800000000100080000000010000000002001000000400200100000040020010008004002000 0x800400200100000000020010008004002001000800000000100080040020000000000000000 := Z299Aux.sound 19 _ _ _ _ [5,10,15,20,25,30] (by decide +kernel)
theorem ans21 : ¬Possible (outside 13 299) (spread 23 13 0x848cfc) (spread 23 13 0x99377e) (spread 23 13 0xf3f9e0) := checked21
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked22 : ¬Possible u0 0x800000000000000000000000000000000000000000400000000080040020000008004002000 0x800400000000000000000000000000000001000800000000000080000000000000004002000 0x800000000000000000020000000000002000000800000000000080000000000000000000000 := Z299Aux.sound 33 _ _ _ _ [2,4,6,8,10,12,1,14,27,25] (by decide +kernel)
theorem ans22 : ¬Possible (outside 13 299) (spread 23 13 0x8004ee) (spread 23 13 0xc01886) (spread 23 13 0x822880) := checked22
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked23 : ¬Possible u0 0x800000000000000000000010008000002000000800000200100000040020010008004002000 0x800000000000000040020000000004000001000000400200100080040020010008004002000 0x800400200100080040020010008004002000000000000000000000000000000000000000000 := Z299Aux.sound 31 _ _ _ _ [9,18,27,36,45,54,63] (by decide +kernel)
theorem ans23 : ¬Possible (outside 13 299) (spread 23 13 0x81ab7e) (spread 23 13 0x8657fe) (spread 23 13 0xffe000) := checked23
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked24 : ¬Possible u0 0x800000000000000000000000000000000001000000400000100000040000010000000000000 0x800000200000080000020000008000002000000800000200000080000020000008000002000 0x800400000100080040020010008004002001000800400200100080040020010008004002000 := Z299Aux.sound 19 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans24 : ¬Possible (outside 13 299) (spread 23 13 0x801550) (spread 23 13 0xaaaaaa) (spread 23 13 0xdffffe) := checked24
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked25 : ¬Possible u0 0x800000000000000040000000000004000000000800400200000000040020010008004002000 0x800000000000080000020000000000002001000000000200100080040020000008004002000 0x800400200100080040020000008004002001000800400000000000000000000000000000000 := Z299Aux.sound 19 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans25 : ¬Possible (outside 13 299) (spread 23 13 0x844e7e) (spread 23 13 0x8a33ee) (spread 23 13 0xfefc00) := checked25
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked26 : ¬Possible u0 0x800000000000000000000000000000000000000800400200100000040020010008000000000 0x800400000000000000000000008004002001000800000000000080040020010008004002000 0x800000200000000040020010008004000001000000400000000000000000000000000000000 := Z299Aux.sound 22 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans26 : ¬Possible (outside 13 299) (spread 23 13 0x800f78) (spread 23 13 0xc0f8fe) (spread 23 13 0xa7d400) := checked26
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked27 : ¬Possible u0 0x800000000000000000000000000000000000000000000000000000040000000000004000000 0x800000000000000000000000000000000000000000000000000000040000000000000000000 0x800000000000000000020000000000000001000000000000000080040000000000000000000 := Z299Aux.sound 47 _ _ _ _ [6,12,18,24,30,36,42,48,54,60,66,72] (by decide +kernel)
theorem ans27 : ¬Possible (outside 13 299) (spread 23 13 0x800044) (spread 23 13 0x800040) (spread 23 13 0x8210c0) := checked27
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked28 : ¬Possible u0 0x800000000000000000000000008000002001000000000000000080040020010008004000000 0x800000000000000000000010000000000000000800400000100000000020010008004002000 0x800000200100080040020010008004002001000800000000000000000000000000000000000 := Z299Aux.sound 22 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans28 : ¬Possible (outside 13 299) (spread 23 13 0x80b0fc) (spread 23 13 0x810d3e) (spread 23 13 0xbff800) := checked28
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked29 : ¬Possible u0 0x800000000000000040000010008004000000000800400200100080040020010008004002000 0x800000000000080000020000000000002001000000000200100080040020010008004002000 0x800400200100080040020000000000000000000000000000000000000000000000000000000 := Z299Aux.sound 35 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans29 : ¬Possible (outside 13 299) (spread 23 13 0x85cffe) (spread 23 13 0x8a33fe) (spread 23 13 0xfe0000) := checked29
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked30 : ¬Possible u0 0x800000000000000000000000000000000000000800000000100000000000000000000000000 0x800000000000000000000000000000002000000800000000000080000000000000000000000 0x800000000000000040000010000000000000000000000000000080040000000000000002000 := Z299Aux.sound 29 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans30 : ¬Possible (outside 13 299) (spread 23 13 0x800900) (spread 23 13 0x802880) (spread 23 13 0x8500c2) := checked30
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked31 : ¬Possible u0 0x800000000000000000000000000004000000000800400000000080000020000000004002000 0x800000000000000000000010000000002001000000000200100000040020010000004002000 0x800400200100080040020010008004002001000800000000000000000000000000000000000 := Z299Aux.sound 22 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans31 : ¬Possible (outside 13 299) (spread 23 13 0x804ca6) (spread 23 13 0x813376) (spread 23 13 0xfff800) := checked31
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked32 : ¬Possible u0 0x800000000000000000000000000004000000000000000000100000000000010000000002000 0x800000000000080000020000008000002000000800000200000080000020000008000002000 0x800400000100080000000000008000000001000800000200100000000000010000004002000 := Z299Aux.sound 18 _ _ _ _ [] (by decide +kernel)
theorem ans32 : ¬Possible (outside 13 299) (spread 23 13 0x804112) (spread 23 13 0x8aaaaa) (spread 23 13 0xd89b16) := checked32
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked33 : ¬Possible u0 0x800000000000000000000000000000000000000800000000000000000020000000000002000 0x800000000000000000000000000000000001000000400000000000000020000000000000000 0x800000000000000000000010000000000001000000000000000000000000000000004000000 := Z299Aux.sound 26 _ _ _ _ [] (by decide +kernel)
theorem ans33 : ¬Possible (outside 13 299) (spread 23 13 0x800822) (spread 23 13 0x801420) (spread 23 13 0x811004) := checked33
end Palette299
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette299
open Z299Aux Z299KPalette
private theorem checked34 : ¬Possible u0 0x800400000000000000020010000000002001000800000200100080040020010008004002000 0x800000000000080040000000008004000000000800400200000080040020000008004002000 0x800000200100000040000010000004002000000800000000000000000000000000000000000 := Z299Aux.sound 23 _ _ _ _ [11,22,33,44,55,66,77] (by decide +kernel)
theorem ans34 : ¬Possible (outside 13 299) (spread 23 13 0xc33bfe) (spread 23 13 0x8cceee) (spread 23 13 0xb56800) := checked34
end Palette299
set_option maxRecDepth 40000
namespace Palette299
open Z299Aux Z299KPalette
def group0 : List Rule := [Rule.mk 0x800400 0x800400 0x902400,Rule.mk 0x800060 0x800084 0x8001f0,Rule.mk 0x800088 0x80010c 0x800814,Rule.mk 0x802202 0x80059e 0x828200,Rule.mk 0x801414 0x802802 0x813000,Rule.mk 0x844eee 0xf3c000 0x91376e,Rule.mk 0x800eac 0x803124 0xb7f400,Rule.mk 0x81e9fe 0x8207be 0x96c000]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 13 299) (spread 23 13 r.a) (spread 23 13 r.b) (spread 23 13 r.c) := by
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
end Palette299
set_option maxRecDepth 40000
namespace Palette299
open Z299Aux Z299KPalette
def group8 : List Rule := [Rule.mk 0x80318e 0x808c0e 0xbfe000,Rule.mk 0x800a80 0x804840 0x8200a2,Rule.mk 0x8805d8 0x800300 0xa00814,Rule.mk 0x800100 0x800100 0x818100,Rule.mk 0x805808 0x820a3c 0x881310,Rule.mk 0x820c38 0x8022da 0xcc1380,Rule.mk 0x8049d6 0x82927e 0xffe000,Rule.mk 0x80150a 0x80a2aa 0xc4a800]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 13 299) (spread 23 13 r.a) (spread 23 13 r.b) (spread 23 13 r.c) := by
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
end Palette299
set_option maxRecDepth 40000
namespace Palette299
open Z299Aux Z299KPalette
def group16 : List Rule := [Rule.mk 0x800040 0x80025c 0x800832,Rule.mk 0x8696fe 0x916dfe 0xff0000,Rule.mk 0x80288e 0x811438 0xd9b000,Rule.mk 0x82aaaa 0x8151fa 0xdec000,Rule.mk 0x88a800 0x854f9e 0x9017c0,Rule.mk 0x848cfc 0x99377e 0xf3f9e0,Rule.mk 0x8004ee 0xc01886 0x822880,Rule.mk 0x81ab7e 0x8657fe 0xffe000]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 13 299) (spread 23 13 r.a) (spread 23 13 r.b) (spread 23 13 r.c) := by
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
end Palette299
set_option maxRecDepth 40000
namespace Palette299
open Z299Aux Z299KPalette
def group24 : List Rule := [Rule.mk 0x801550 0xaaaaaa 0xdffffe,Rule.mk 0x844e7e 0x8a33ee 0xfefc00,Rule.mk 0x800f78 0xc0f8fe 0xa7d400,Rule.mk 0x800044 0x800040 0x8210c0,Rule.mk 0x80b0fc 0x810d3e 0xbff800,Rule.mk 0x85cffe 0x8a33fe 0xfe0000,Rule.mk 0x800900 0x802880 0x8500c2,Rule.mk 0x804ca6 0x813376 0xfff800]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 13 299) (spread 23 13 r.a) (spread 23 13 r.b) (spread 23 13 r.c) := by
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
end Palette299
set_option maxRecDepth 40000
namespace Palette299
open Z299Aux Z299KPalette
def group32 : List Rule := [Rule.mk 0x804112 0x8aaaaa 0xd89b16,Rule.mk 0x800822 0x801420 0x811004,Rule.mk 0xc33bfe 0x8cceee 0xb56800]
theorem group32_ok (r : Rule) (h : r ∈ group32) : ¬Possible (outside 13 299) (spread 23 13 r.a) (spread 23 13 r.b) (spread 23 13 r.c) := by
  simp only [group32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ans32
  · exact ans33
  · exact ans34
end Palette299
set_option maxRecDepth 40000
namespace Palette299
open Z299Aux Z299KPalette
theorem result : ¬TargetSums.Avoidable 299 3 := by
  apply reduce (q:=23) (d:=13) (lim:=299) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24 ++ group32) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
  · exact group32_ok r h
end Palette299

theorem TargetSums.composite_299 : TargetSums.composite_299.Statement := Palette299.result
