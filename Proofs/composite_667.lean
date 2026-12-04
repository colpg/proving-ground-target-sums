import TargetSums.Statements
namespace Z667Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z667Sum
namespace Z667Axis
open Z667Sum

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

end Z667Axis

namespace Z667Aux
open Z667Sum Z667Axis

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

end Z667Aux
namespace Z667Aux
open Z667Sum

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

end Z667Aux
namespace Z667AuxP
open Z667Sum Z667Axis Z667Aux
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
  apply Z667Aux.splitSafe mem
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
  Z667Aux.sound _ _ _ _ _ ps ok
end Z667AuxP
namespace Z667Aux
open Z667Sum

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

end Z667Aux
namespace Z667Aux
open Z667Sum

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

end Z667Aux
namespace Z667Aux
open Z667Sum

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
end Z667Aux

namespace Z667KPalette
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
end Z667KPalette

namespace Z667KPalette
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

end Z667KPalette

namespace Z667KPalette
open Z667Aux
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

end Z667KPalette
namespace Z667KPalette
open Z667Aux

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

end Z667KPalette
namespace Z667KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z667Axis.low (if f=0 then l else f)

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
end Z667KPalette
namespace Palette667
private abbrev u0 : Nat := 0x7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffe
private abbrev u19 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000200000000000000000
private abbrev u92 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000400000000000
private abbrev u93 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000040000000000100000000000000000000000
private abbrev u94 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000004000000000000000020000040000080000100000000000000000000000
private abbrev u95 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000004000000000010000000000000000080000000000000000000000800000
private abbrev u96 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000080000000000200000000000800000
private abbrev u97 : Nat := 0x80000100000000000400000800000000002000004000008000010000020000040000000000100000200000400000800001000002000004000008000010000000000000000000000000000000000000000000000
private abbrev u98 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000800000000000000000000008000000000000000000000000000000000200000400000800000
private abbrev u99 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000100000200000000000000000000000000004000000000010000000000000000000000100000200000400000000000
private abbrev u100 : Nat := 0x80000000000000000400000800000000000000004000008000010000020000040000080000100000200000400000800001000002000004000008000000000000000000000000000000000000000000000000000
private abbrev u101 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000000000000000000000000000
private abbrev u102 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000100000000000400000000000000000000000000008000010000000000040000080000000000200000000000800000
private abbrev u103 : Nat := 0x80000000000000000000000800000000002000004000008000010000020000000000000000000000200000400000800001000000000000000008000000000000000000000000000000000000000000000000000
private abbrev u104 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000040000080000100000200000000000000000000000000000000008000010000020000040000080000100000200000400000000000
private abbrev u105 : Nat := 0x80000000000000000000000000000000000000004000008000010000000000000000000000000000000000400000800001000002000004000000000000000020000040000080000100000200000400000800000
private abbrev u106 : Nat := 0x80000000000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000000000008000000000000000000000000000000000000000000000000000
private abbrev u107 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000100000000000400000000001000000000004000008000010000020000000000080000000000200000000000800000
private abbrev u108 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000080000000000200000000000800000000002000000000008000000000000000000000080000000000200000000000800000
private abbrev u109 : Nat := 0x80000100000000000400000800000000000000000000008000010000020000000000080000100000200000000000000001000002000000000000000000000000000000000000000000000000000000000000000
private abbrev u110 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000
private abbrev u111 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000
private abbrev u112 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000040000080000000000200000000000000000000002000000000000000000000000000000000000000000000000000000000000000
private abbrev u113 : Nat := 0x80000000000000000000000000000000000000004000000000000000000000040000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000
private abbrev u114 : Nat := 0x80000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u115 : Nat := 0x80000000000000000000000000000000000000000000000000010000020000000000000000100000200000000000000001000002000004000000000010000020000040000080000100000200000400000800000
private abbrev u116 : Nat := 0x80000000000000000000000000000000000000004000000000000000000000040000080000000000000000400000800000000002000004000008000000000020000040000080000000000200000400000800000
private abbrev u117 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000100000000000400000000000000002000000000000000000000020000040000000000100000200000400000800000
private abbrev u118 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000800000000000000000000008000000000000000040000080000100000200000400000800000
private abbrev u119 : Nat := 0x80000000000200000400000800001000002000004000008000010000020000040000080000100000200000400000800000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u120 : Nat := 0x80000000000000000000000000000000000000000000000000010000000000040000000000100000000000400000000001000000000004000008000010000020000040000080000100000200000000000800000
private abbrev u121 : Nat := 0x80000100000000000400000800001000002000004000008000010000020000040000080000100000000000400000800000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u122 : Nat := 0x80000000000000000000000000000000002000000000008000000000020000000000080000000000200000000000800000000002000000000008000000000020000000000080000000000200000000000800000
private abbrev u123 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000010000020000000000000000000000000000000000800000
private abbrev u124 : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000010000000000000000000000100000000000000000000000
private abbrev u125 : Nat := 0x80000000000000000000000000000000002000000000000000010000000000000000000000100000000000000000800000000000000004000000000010000020000000000000000000000000000000000000000
private abbrev u126 : Nat := 0x80000000000000000400000000000000000000000000008000000000000000040000000000100000200000000000800001000000000004000008000010000020000040000080000100000200000400000800000
private abbrev u127 : Nat := 0x80000000000000000000000000000000002000000000000000010000020000000000080000000000000000400000800000000002000004000000000010000020000000000080000100000200000400000800000
private abbrev u128 : Nat := 0x80000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000000000000000000000000000000000000000000000000000000000
private abbrev u129 : Nat := 0x80000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev u130 : Nat := 0x80000000000000000000000000000000000000000000008000000000000000000000080000100000200000000000000000000000000004000008000010000020000000000080000100000200000400000800000
private abbrev u131 : Nat := 0x80000000000000000000000000000000000000004000000000010000020000000000000000000000000000400000800001000002000004000000000010000020000040000080000100000200000400000800000
private abbrev u132 : Nat := 0x80000000000000000000000000000000002000000000000000010000020000040000000000000000000000400000800001000000000004000008000010000020000040000080000100000200000400000800000
private abbrev u133 : Nat := 0x80000000000000000000000000001000000000000000000000000000000000000000080000100000200000000000000001000002000004000008000010000000000040000080000100000200000400000800000
private abbrev u134 : Nat := 0x80000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000000000000000000000000000000000000000000000000000000000000000000000
end Palette667
open Palette667
namespace Palette667
def rules : List Z667KPalette.Rule := [
  Z667KPalette.Rule.mk 0x20000014 0x20000450 0x200014f0,
  Z667KPalette.Rule.mk 0x20004522 0x2000802a 0x36fdff00,
  Z667KPalette.Rule.mk 0x2000620e 0x2001851c 0x267ffe00,
  Z667KPalette.Rule.mk 0x228aabbe 0x20747efe 0x3ffdffe0,
  Z667KPalette.Rule.mk 0x20002200 0x2001436a 0x22f8f200,
  Z667KPalette.Rule.mk 0x200042e6 0x20009176 0x3fbfefe0,
  Z667KPalette.Rule.mk 0x200783fc 0x20707cfe 0x2ffffa00,
  Z667KPalette.Rule.mk 0x200157aa 0x2002aa2a 0x363b9800,
  Z667KPalette.Rule.mk 0x20000008 0x20000048 0x20000048,
  Z667KPalette.Rule.mk 0x20547bfe 0x28aaaaaa 0x37b1bd80,
  Z667KPalette.Rule.mk 0x20000800 0x20068800 0x20440800,
  Z667KPalette.Rule.mk 0x3fffe000 0x20199dfe 0x20466eee,
  Z667KPalette.Rule.mk 0x200148de 0x2004227e 0x2fffe000,
  Z667KPalette.Rule.mk 0x201557fa 0x37ff6000 0x20aaaaaa,
  Z667KPalette.Rule.mk 0x2bfffffe 0x201f87fc 0x36007fe0,
  Z667KPalette.Rule.mk 0x20000382 0x20004110 0x20912580,
  Z667KPalette.Rule.mk 0x2425b7fe 0x209a6dbe 0x3ffffc00,
  Z667KPalette.Rule.mk 0x3fffc000 0x202387be 0x20587dfe,
  Z667KPalette.Rule.mk 0x209c77fe 0x21039f7e 0x3ffff000,
  Z667KPalette.Rule.mk 0x222666ee 0x3dfffbc0 0x2449bb76]
end Palette667
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette667
open Z667KPalette
private theorem h5 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x3fffc000 0x20000000 0x20000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x408885401be00460808081111f0545405415150a000081008220c05400c280c28150001418000c0f800df030183009000a8541830a800141814c8150289001a541a0000208441140020be044880800410886110044108844101910010450000 0 (by decide +kernel) 29
private theorem h8 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3fffe000 0x21000000 0x20000020 := walk_sound (bits:=5) 18 _ _ _ _ 0x4081900810220800800ca300808c820a844881502a2a2c00173202008208044448832040c9002a064111220200183058502a02c5800030601f640a002400060c060c0c990028000 0 (by decide +kernel) 29
private theorem h9 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3ff80000 0x21840000 0x20000020 := walk_sound (bits:=5) 18 _ _ _ _ 0x5400120011030000022001500a81000008208010402040000110880800410000 0 (by decide +kernel) 29
private theorem h10 : ¬Fits (Miss 29 rules) 29 0x1effff80 0x3ff80000 0x21000000 0x20800020 := walk_sound (bits:=5) 17 _ _ _ _ 0x7c00800011008810110000008000900c80128880611000047c025010104408be000200400 0 (by decide +kernel) 29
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
private theorem h13 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3ffc0000 0x22000000 0x20000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x20044049500183000a808801000c112a15008122a150540f00c00f03002211000e002400c2a15150440a854540a80f02000810f0c0044001704040440a8b0a8006054005c08080542e2888580150143e00302800141814030000 0 (by decide +kernel) 29
private theorem h14 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3f800000 0x23100000 0x20000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x1000004408004400a8088300800002a02a0000000041000000000004a80a82a0a950007c011000 0 (by decide +kernel) 29
private theorem h15 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x3f800000 0x22000000 0x21000010 := walk_sound (bits:=5) 21 _ _ _ _ 0x1502a0008022040880100800002244f8000545a22d101002a2c1002a007c0001505400200000000854054000990542a040a8445400a80002244000 0 (by decide +kernel) 29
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
private theorem h19 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3ffe0000 0x24000000 0x20000008 := walk_sound (bits:=5) 18 _ _ _ _ 0x411004010004000000003002a2a01900841000442a00a80a8002a004400880300011007c000844150004088440220008030002000 0 (by decide +kernel) 29
private theorem h20 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3fc00000 0x25200000 0x20000008 := walk_sound (bits:=5) 16 _ _ _ _ 0x110112200220001100000a8081002a0002a4510a800002202a0000881044000 0 (by decide +kernel) 29
private theorem h21 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3fc00000 0x24000000 0x21000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x400040880110040080008003e0000081000a88912200000011001f00327c000000458002a005415190000000811000 0 (by decide +kernel) 29
private theorem h18 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3fc00000 0x24000000 0x20000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h19
  · intro e0 bit; exact h20
  · intro e0 e1 bit; exact h21
private theorem h23 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3de00000 0x26400000 0x20000008 := walk_sound (bits:=5) 20 _ _ _ _ 0x2a044022000010000289000000000408000a9502a040000 0 (by decide +kernel) 29
private theorem h24 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x27720000 0x20000008 := walk_sound (bits:=5) 17 _ _ _ _ 0x11002008000a8002200000000110004400000000008000 0 (by decide +kernel) 29
private theorem h25 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x26400000 0x21000008 := walk_sound (bits:=5) 17 _ _ _ _ 0x15008015010000004402201000088542a0100220000408008800004001100100108800000150000887c0004008800 0 (by decide +kernel) 29
private theorem h22 : ¬Fits (Miss 29 rules) 29 0x1bffffe0 0x3c000000 0x26400000 0x20000008 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h23
  · intro e0 bit; exact h24
  · intro e0 e1 bit; exact h25
private theorem h27 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3de00000 0x24000000 0x22000008 := walk_sound (bits:=5) 18 _ _ _ _ 0x2244088000110111004400004022003e110a8a800000000000540a80224e1509c2a000a80000 0 (by decide +kernel) 29
private theorem h28 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x25200000 0x22000008 := walk_sound (bits:=5) 14 _ _ _ _ 0x220a82200000000000000000000a8110088020110000000 0 (by decide +kernel) 29
private theorem h29 : ¬Fits (Miss 29 rules) 29 0x1bffffc0 0x3c000000 0x24000000 0x23100008 := walk_sound (bits:=5) 14 _ _ _ _ 0x15002200040a80000a804400011001100 0 (by decide +kernel) 29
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
private theorem h33 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37fb0000 0x28000000 0x20000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x8822000441e00a801003c000004860002430000c0180008807800100880001218000410080409000c002a054011000a8000110110030000 0 (by decide +kernel) 29
private theorem h34 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37600000 0x29400000 0x20000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x100008002a08800f001100008a21100000540a8a8008002200012000 0 (by decide +kernel) 29
private theorem h35 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x37600000 0x28000000 0x21000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x2244088222a0a80002a02a011000001e00000040221111001f001100780000000444860018000540000004408800 0 (by decide +kernel) 29
private theorem h32 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x37600000 0x28000000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h33
  · intro e0 bit; exact h34
  · intro e0 e1 bit; exact h35
private theorem h38 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x37b00000 0x2a800000 0x20000010 := walk_sound (bits:=5) 19 _ _ _ _ 0x26893449a22689344007a25401500044da2226d1044881800c00022a00c18000a95001e01e02200803c30000 0 (by decide +kernel) 29
private theorem h39 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x2bd40000 0x20000010 := walk_sound (bits:=5) 17 _ _ _ _ 0x22080000000112a150000000000e890f800000005408000a9101500 0 (by decide +kernel) 29
private theorem h40 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x2a800000 0x21000010 := walk_sound (bits:=5) 17 _ _ _ _ 0x220000004400000f0000000000003c000020110306015002a0002000000 0 (by decide +kernel) 29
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
private theorem h43 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x37b00000 0x28000014 0x22000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x4002001f00a2051000040a8001e0000440d860880c01200449a24d100007820080a8002a01b4444060120180000888a8540a8111500001e18001e08000 0 (by decide +kernel) 29
private theorem h44 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x29400014 0x22000000 := walk_sound (bits:=5) 19 _ _ _ _ 0xa82a00000088f447a20202040400088f00008800000000880008800022110444400000 0 (by decide +kernel) 29
private theorem h45 : ¬Fits (Miss 29 rules) 29 0x1dffffc0 0x36000000 0x28000014 0x23100000 := walk_sound (bits:=5) 14 _ _ _ _ 0x15000000880442a0000000100f00000000000001800 0 (by decide +kernel) 29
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
private theorem h47 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x33000000 0x2d000000 0x20000000 := walk_sound (bits:=5) 19 _ _ _ _ 0x888844000004400000881104000002a45f000220011000010002a0000000044040088004000800004400a80005400054a80001000000002200a80002000000000082000000 0 (by decide +kernel) 29
private theorem h49 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x31800000 0x2fd00000 0x20000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x2205002a0542a0000082010110000a000010211442a00054880150150000 0 (by decide +kernel) 29
private theorem h50 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2ffe8000 0x20000000 := walk_sound (bits:=5) 20 _ _ _ _ 0x110000200003e0004aa0000150006889a00548890000244008801500208000400000410f808800034000150000028a00088000 0 (by decide +kernel) 29
private theorem h51 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2fd00000 0x21000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x80a80100010007c0220010088110228802a0000880152a548800000480014002a002200151522082002a15000881f003e0000 0 (by decide +kernel) 29
private theorem h48 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2fd00000 0x20000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h49
  · intro e0 bit; exact h50
  · intro e0 e1 bit; exact h51
private theorem h53 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x31800000 0x2d000000 0x22000000 := walk_sound (bits:=5) 15 _ _ _ _ 0x2a00001f000880880002a54005400000000000800000000 0 (by decide +kernel) 29
private theorem h54 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2d680000 0x22000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x88000a80a88802200220000044000000011100000 0 (by decide +kernel) 29
private theorem h55 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x30000000 0x2d000000 0x23100000 := walk_sound (bits:=5) 17 _ _ _ _ 0x48000000000000002a0000000540000150044880000008800000 0 (by decide +kernel) 29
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
private theorem h58 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33980000 0x28000000 0x24000000 := walk_sound (bits:=5) 15 _ _ _ _ 0xf8000044000011000000022220000000008004000000000 0 (by decide +kernel) 29
private theorem h59 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33000000 0x29400000 0x24000000 := walk_sound (bits:=5) 16 _ _ _ _ 0x20002a0542a00000005401100000004150082a0001100200a800000000 0 (by decide +kernel) 29
private theorem h60 : ¬Fits (Miss 29 rules) 29 0x1fffffc0 0x33000000 0x28000000 0x25200000 := walk_sound (bits:=5) 15 _ _ _ _ 0x440005400a854000220000005400a80002000000880 0 (by decide +kernel) 29
private theorem h57 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x33000000 0x28000000 0x24000000 := by
  apply split (p:=5) (by decide)
  · intro bit; exact h58
  · intro e0 bit; exact h59
  · intro e0 e1 bit; exact h60
private theorem h61 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x2a800000 0x24000000 := walk_sound (bits:=5) 18 _ _ _ _ 0x2a000540000000002000011000540000000000002a00008803e0000000048000000000000a844000000000000022022000442200004000880000 0 (by decide +kernel) 29
private theorem h62 : ¬Fits (Miss 29 rules) 29 0x1fffffe0 0x30000000 0x28000000 0x26400000 := walk_sound (bits:=5) 19 _ _ _ _ 0x880088000050000008880000001100220220002400000000002a0540011002a00008800000802a020000002211002a00088000104400015000a8054004000 0 (by decide +kernel) 29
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
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part0Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36]
private def s0 : St := ⟨u0,u92,u93,u94⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private def s3 : St := child s2 8 0
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 8 1
private theorem h4 : Dead s4 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 8 2
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 4 2
private def s7 : St := child s6 8 0
private theorem h7 : Dead s7 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 8 1
private theorem h8 : Dead s8 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 8 2
private theorem h9 : Dead s9 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u92 u93 u94 := h0
end Chunk667Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked0 : ¬Possible u0 u92 u93 u94 := Chunk667Part0Cap3200.result
theorem ans0 : ¬Possible (outside 23 667) (spread 29 23 0x20000014) (spread 29 23 0x20000450) (spread 29 23 0x200014f0) := checked0
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part1Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [1,2,3,4,5,6,7,8,9,10,11,24,22,47,45]
private def s0 : St := ⟨u0,u95,u96,u97⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=57) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private theorem h6 : Dead s6 := checked (fuel:=64) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u95 u96 u97 := h0
end Chunk667Part1Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked1 : ¬Possible u0 u95 u96 u97 := Chunk667Part1Cap3200.result
theorem ans1 : ¬Possible (outside 23 667) (spread 29 23 0x20004522) (spread 29 23 0x2000802a) (spread 29 23 0x36fdff00) := checked1
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part2Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,1,24]
private def s0 : St := ⟨u0,u98,u99,u100⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u98 u99 u100 := h0
end Chunk667Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked2 : ¬Possible u0 u98 u99 u100 := Chunk667Part2Cap3200.result
theorem ans2 : ¬Possible (outside 23 667) (spread 29 23 0x2000620e) (spread 29 23 0x2001851c) (spread 29 23 0x267ffe00) := checked2
end Palette667
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked3 : ¬Possible u0 0x80000000000000000000000800000000002000000000000000000000020000000000080000000000200000000000800000000002000000000008000010000020000000000080000100000200000400000800000 0x80000000000000000000000000000000000000004000008000010000000000040000000000000000000000400000800001000002000004000008000000000020000040000080000100000200000400000800000 0x80000100000200000400000800001000002000004000008000010000020000040000000000100000200000400000800001000002000004000008000010000020000040000080000000000000000000000000000 := Z667Aux.sound 26 _ _ _ _ [11,22,33,44,55,66,77] (by decide +kernel)
theorem ans3 : ¬Possible (outside 23 667) (spread 29 23 0x228aabbe) (spread 29 23 0x20747efe) (spread 29 23 0x3ffdffe0) := checked3
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part4Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72]
private def s0 : St := ⟨u0,u101,u102,u103⟩
private def s1 : St := child s0 9 0
private def s2 : St := child s1 18 0
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 18 1
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 18 2
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 9 1
private theorem h5 : Dead s5 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 9 2
private theorem h6 : Dead s6 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u101 u102 u103 := h0
end Chunk667Part4Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked4 : ¬Possible u0 u101 u102 u103 := Chunk667Part4Cap3200.result
theorem ans4 : ¬Possible (outside 23 667) (spread 29 23 0x20002200) (spread 29 23 0x2001436a) (spread 29 23 0x22f8f200) := checked4
end Palette667
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked5 : ¬Possible u0 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000008000000000020000040000080000000000000000400000800000 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000001000000000000000000000010000000000040000080000100000000000400000800000 0x80000100000200000400000800001000002000000000008000010000020000040000080000100000200000400000800000000002000004000008000010000020000040000080000000000000000000000000000 := Z667Aux.sound 20 _ _ _ _ [5,10,15,20,25,30,35,40] (by decide +kernel)
theorem ans5 : ¬Possible (outside 23 667) (spread 29 23 0x200042e6) (spread 29 23 0x20009176) (spread 29 23 0x3fbfefe0) := checked5
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part6Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,1,24]
private def s0 : St := ⟨u0,u104,u105,u106⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u104 u105 u106 := h0
end Chunk667Part6Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked6 : ¬Possible u0 u104 u105 u106 := Chunk667Part6Cap3200.result
theorem ans6 : ¬Possible (outside 23 667) (spread 29 23 0x200783fc) (spread 29 23 0x20707cfe) (spread 29 23 0x2ffffa00) := checked6
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part7Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u107,u108,u109⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u107 u108 u109 := h0
end Chunk667Part7Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked7 : ¬Possible u0 u107 u108 u109 := Chunk667Part7Cap3200.result
theorem ans7 : ¬Possible (outside 23 667) (spread 29 23 0x200157aa) (spread 29 23 0x2002aa2a) (spread 29 23 0x363b9800) := checked7
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part8Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30,33,1,22]
private def s0 : St := ⟨u0,u110,u19,u19⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=65) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private def s3 : St := child s2 6 0
private theorem h3 : Dead s3 := checked (fuel:=99) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 6 1
private theorem h4 : Dead s4 := checked (fuel:=86) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 6 2
private theorem h5 : Dead s5 := checked (fuel:=86) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 3 2 ≠ true)=true)) h)
theorem result : ¬Possible u0 u110 u19 u19 := h0
end Chunk667Part8Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked8 : ¬Possible u0 u110 u19 u19 := Chunk667Part8Cap3200.result
theorem ans8 : ¬Possible (outside 23 667) (spread 29 23 0x20000008) (spread 29 23 0x20000048) (spread 29 23 0x20000048) := checked8
end Palette667
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked9 : ¬Possible u0 0x80000000000000000000000000000000000000004000000000010000000000040000000000000000000000400000800001000002000000000008000010000020000040000080000100000200000400000800000 0x80000000000200000000000000000000002000000000008000000000020000000000080000000000200000000000800000000002000000000008000000000020000000000080000000000200000000000800000 0x80000100000000000400000800001000002000000000008000010000000000000000000000100000200000000000800001000002000004000000000010000020000000000000000000000000000000000000000 := Z667Aux.sound 22 _ _ _ _ [11,22,33,44,55,66,77] (by decide +kernel)
theorem ans9 : ¬Possible (outside 23 667) (spread 29 23 0x20547bfe) (spread 29 23 0x28aaaaaa) (spread 29 23 0x37b1bd80) := checked9
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part10Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88]
private def s0 : St := ⟨u0,u111,u112,u113⟩
private def s1 : St := child s0 11 0
private def s2 : St := child s1 22 0
private theorem h2 : Dead s2 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 22 1
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 22 2
private theorem h4 : Dead s4 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=22) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 11 1
private theorem h5 : Dead s5 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 11 2
private theorem h6 : Dead s6 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u111 u112 u113 := h0
end Chunk667Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked10 : ¬Possible u0 u111 u112 u113 := Chunk667Part10Cap3200.result
theorem ans10 : ¬Possible (outside 23 667) (spread 29 23 0x20000800) (spread 29 23 0x20068800) (spread 29 23 0x20440800) := checked10
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part11Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110]
private def s0 : St := ⟨u0,u114,u115,u116⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u114 u115 u116 := h0
end Chunk667Part11Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked11 : ¬Possible u0 u114 u115 u116 := Chunk667Part11Cap3200.result
theorem ans11 : ¬Possible (outside 23 667) (spread 29 23 0x3fffe000) (spread 29 23 0x20199dfe) (spread 29 23 0x20466eee) := checked11
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part12Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77]
private def s0 : St := ⟨u0,u117,u118,u119⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private def s4 : St := child s3 14 0
private theorem h4 : Dead s4 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 14 1
private theorem h5 : Dead s5 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 14 2
private theorem h6 : Dead s6 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h3 : Dead s3 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h5
  · exact fun _ => h6
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u117 u118 u119 := h0
end Chunk667Part12Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked12 : ¬Possible u0 u117 u118 u119 := Chunk667Part12Cap3200.result
theorem ans12 : ¬Possible (outside 23 667) (spread 29 23 0x200148de) (spread 29 23 0x2004227e) (spread 29 23 0x2fffe000) := checked12
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part13Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u120,u121,u122⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u120 u121 u122 := h0
end Chunk667Part13Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked13 : ¬Possible u0 u120 u121 u122 := Chunk667Part13Cap3200.result
theorem ans13 : ¬Possible (outside 23 667) (spread 29 23 0x201557fa) (spread 29 23 0x37ff6000) (spread 29 23 0x20aaaaaa) := checked13
end Palette667
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked14 : ¬Possible u0 0x80000000000200000000000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800000 0x80000000000000000000000000000000000000000000000000010000020000040000080000100000200000000000000000000000000004000008000010000020000040000080000100000200000400000000000 0x80000100000000000400000800000000000000000000000000000000000000000000000000000000000000400000800001000002000004000008000010000020000040000080000000000000000000000000000 := Z667Aux.sound 25 _ _ _ _ [9,18,27,36,45,54,63] (by decide +kernel)
theorem ans14 : ¬Possible (outside 23 667) (spread 29 23 0x2bfffffe) (spread 29 23 0x201f87fc) (spread 29 23 0x36007fe0) := checked14
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part15Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [8,16,24,32,40,48,56,64,72]
private def s0 : St := ⟨u0,u123,u124,u125⟩
private def s1 : St := child s0 8 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 8 1
private def s3 : St := child s2 16 0
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 16 1
private theorem h4 : Dead s4 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 16 2
private theorem h5 : Dead s5 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=16) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 8 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u123 u124 u125 := h0
end Chunk667Part15Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked15 : ¬Possible u0 u123 u124 u125 := Chunk667Part15Cap3200.result
theorem ans15 : ¬Possible (outside 23 667) (spread 29 23 0x20000382) (spread 29 23 0x20004110) (spread 29 23 0x20912580) := checked15
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part16Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u126,u127,u128⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u126 u127 u128 := h0
end Chunk667Part16Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked16 : ¬Possible u0 u126 u127 u128 := Chunk667Part16Cap3200.result
theorem ans16 : ¬Possible (outside 23 667) (spread 29 23 0x2425b7fe) (spread 29 23 0x209a6dbe) (spread 29 23 0x3ffffc00) := checked16
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part17Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u129,u130,u131⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u129 u130 u131 := h0
end Chunk667Part17Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked17 : ¬Possible u0 u129 u130 u131 := Chunk667Part17Cap3200.result
theorem ans17 : ¬Possible (outside 23 667) (spread 29 23 0x3fffc000) (spread 29 23 0x202387be) (spread 29 23 0x20587dfe) := checked17
end Palette667
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk667Part18Cap3200
open Z667Aux Z667AuxP Z667Axis Z667Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121]
private def s0 : St := ⟨u0,u132,u133,u134⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u132 u133 u134 := h0
end Chunk667Part18Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked18 : ¬Possible u0 u132 u133 u134 := Chunk667Part18Cap3200.result
theorem ans18 : ¬Possible (outside 23 667) (spread 29 23 0x209c77fe) (spread 29 23 0x21039f7e) (spread 29 23 0x3ffff000) := checked18
end Palette667
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette667
open Z667Aux Z667KPalette
private theorem checked19 : ¬Possible u0 0x80000000000000000000000800000000000000000000008000000000000000040000080000000000000000400000800000000000000004000008000000000020000040000080000000000200000400000800000 0x80000100000200000400000000001000002000004000008000010000020000040000080000100000200000400000800001000002000000000008000010000020000040000000000000000000000000000000000 0x80000000000000000400000000000000000000004000000000000000020000000000000000100000200000000000800001000002000000000008000010000000000040000080000100000000000400000800000 := Z667Aux.sound 25 _ _ _ _ [9,18,27,36,45,54,63] (by decide +kernel)
theorem ans19 : ¬Possible (outside 23 667) (spread 29 23 0x222666ee) (spread 29 23 0x3dfffbc0) (spread 29 23 0x2449bb76) := checked19
end Palette667
set_option maxRecDepth 40000
namespace Palette667
open Z667Aux Z667KPalette
def group0 : List Rule := [Rule.mk 0x20000014 0x20000450 0x200014f0,Rule.mk 0x20004522 0x2000802a 0x36fdff00,Rule.mk 0x2000620e 0x2001851c 0x267ffe00,Rule.mk 0x228aabbe 0x20747efe 0x3ffdffe0,Rule.mk 0x20002200 0x2001436a 0x22f8f200,Rule.mk 0x200042e6 0x20009176 0x3fbfefe0,Rule.mk 0x200783fc 0x20707cfe 0x2ffffa00,Rule.mk 0x200157aa 0x2002aa2a 0x363b9800]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 23 667) (spread 29 23 r.a) (spread 29 23 r.b) (spread 29 23 r.c) := by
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
end Palette667
set_option maxRecDepth 40000
namespace Palette667
open Z667Aux Z667KPalette
def group8 : List Rule := [Rule.mk 0x20000008 0x20000048 0x20000048,Rule.mk 0x20547bfe 0x28aaaaaa 0x37b1bd80,Rule.mk 0x20000800 0x20068800 0x20440800,Rule.mk 0x3fffe000 0x20199dfe 0x20466eee,Rule.mk 0x200148de 0x2004227e 0x2fffe000,Rule.mk 0x201557fa 0x37ff6000 0x20aaaaaa,Rule.mk 0x2bfffffe 0x201f87fc 0x36007fe0,Rule.mk 0x20000382 0x20004110 0x20912580]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 23 667) (spread 29 23 r.a) (spread 29 23 r.b) (spread 29 23 r.c) := by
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
end Palette667
set_option maxRecDepth 40000
namespace Palette667
open Z667Aux Z667KPalette
def group16 : List Rule := [Rule.mk 0x2425b7fe 0x209a6dbe 0x3ffffc00,Rule.mk 0x3fffc000 0x202387be 0x20587dfe,Rule.mk 0x209c77fe 0x21039f7e 0x3ffff000,Rule.mk 0x222666ee 0x3dfffbc0 0x2449bb76]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 23 667) (spread 29 23 r.a) (spread 29 23 r.b) (spread 29 23 r.c) := by
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ans16
  · exact ans17
  · exact ans18
  · exact ans19
end Palette667
set_option maxRecDepth 40000
namespace Palette667
open Z667Aux Z667KPalette
theorem result : ¬TargetSums.Avoidable 667 3 := by
  apply reduce (q:=29) (d:=23) (lim:=667) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
end Palette667

theorem TargetSums.composite_667 : TargetSums.composite_667.Statement := Palette667.result
