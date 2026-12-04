import TargetSums.Statements
namespace Z253Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z253Sum
namespace Z253Axis
open Z253Sum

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

end Z253Axis

namespace Z253Aux
open Z253Sum Z253Axis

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

end Z253Aux
namespace Z253Aux
open Z253Sum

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

end Z253Aux
namespace Z253AuxP
open Z253Sum Z253Axis Z253Aux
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
  apply Z253Aux.splitSafe mem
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
  Z253Aux.sound _ _ _ _ _ ps ok
end Z253AuxP
namespace Z253Aux
open Z253Sum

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

end Z253Aux
namespace Z253Aux
open Z253Sum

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

end Z253Aux
namespace Z253Aux
open Z253Sum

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
end Z253Aux

namespace Z253KPalette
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
end Z253KPalette

namespace Z253KPalette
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

end Z253KPalette

namespace Z253KPalette
open Z253Aux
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

end Z253KPalette
namespace Z253KPalette
open Z253Aux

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

end Z253KPalette
namespace Z253KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z253Axis.low (if f=0 then l else f)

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
end Z253KPalette
namespace Palette253
private abbrev u0 : Nat := 0x1ffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe
end Palette253
open Palette253
namespace Palette253
def rules : List Z253KPalette.Rule := [
  Z253KPalette.Rule.mk 0x800400 0x800400 0x902400,
  Z253KPalette.Rule.mk 0x800e40 0xc0194c 0x804100,
  Z253KPalette.Rule.mk 0x800006 0x80050a 0x808aa0,
  Z253KPalette.Rule.mk 0x801400 0x802802 0x893800,
  Z253KPalette.Rule.mk 0x800080 0x8003b0 0x810130,
  Z253KPalette.Rule.mk 0x800040 0x800040 0x8210c0,
  Z253KPalette.Rule.mk 0x800c0c 0x803004 0xb46000,
  Z253KPalette.Rule.mk 0x800008 0x800014 0x800014,
  Z253KPalette.Rule.mk 0x80044e 0x800e00 0x82020a,
  Z253KPalette.Rule.mk 0x8145ce 0x802aa2 0xc28800,
  Z253KPalette.Rule.mk 0x800018 0x800020 0x800036,
  Z253KPalette.Rule.mk 0x800200 0x814880 0x820a80,
  Z253KPalette.Rule.mk 0x824db6 0x81336e 0xf7f000,
  Z253KPalette.Rule.mk 0x802aaa 0x8155fa 0xdec000,
  Z253KPalette.Rule.mk 0x801184 0x800b0e 0xd00d80,
  Z253KPalette.Rule.mk 0x801176 0x808e4e 0xc3c300,
  Z253KPalette.Rule.mk 0x80163e 0x802a0a 0xd82000,
  Z253KPalette.Rule.mk 0x91377e 0x844eee 0xa2c000,
  Z253KPalette.Rule.mk 0x81f1fc 0x9ffb00 0xa00fe0,
  Z253KPalette.Rule.mk 0x8616fe 0x8169f6 0xffe000,
  Z253KPalette.Rule.mk 0x81e1fc 0x8e7100 0xd80ff8,
  Z253KPalette.Rule.mk 0x916dfe 0x8696fe 0xff0000,
  Z253KPalette.Rule.mk 0x8141d2 0xaaaaaa 0xdedffe,
  Z253KPalette.Rule.mk 0x802800 0x85cfee 0xd03ffc,
  Z253KPalette.Rule.mk 0x8a33fe 0x85cffe 0xfe0000]
end Palette253
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette253
open Z253KPalette
private theorem h4 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xffe000 0x800000 0x800000 := walk_sound (bits:=5) 18 _ _ _ _ 0x108a3450a0a1200852cd00351213c5c2c1a182868a0a0a160b1c166802c7058e00129c9120a3450a120542285051a285090482539224240e0581a48486922e01a484848058121c680d0e071a00d0e0d0e0034385c1a00343844326993464d32680e071a00d0e071a00343834380d0e005479607961e5807960a2c0078a0b051c0e2403c905240d121200 0 (by decide +kernel) 23
private theorem h5 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xfe0000 0x880000 0x800000 := walk_sound (bits:=5) 18 _ _ _ _ 0x20b8016071a1c1a2c2c18962458b2244b002340b86800892c0071a0f070e2c00d2404785c3806920224145828038d00687068001424868008165cb82cf01644912001a1c0f0d058e00a44d20924153cf04aa49e2550090680058b001801a1c122434512058028e0d00011e3628780870249006c50f09078285642b21203805a20160d8d0a140478d8a1c0e038b0010e2c1c00924d016058705801c583800 0 (by decide +kernel) 23
private theorem h3 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xfe0000 0x800000 0x800000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h8 : ¬Fits (Miss 23 rules) 23 0x6fffe0 0xff0000 0x900000 0x800008 := walk_sound (bits:=5) 15 _ _ _ _ 0x20202022b040812e042c90b24241c008580f0202161c080008b0012a0010e041e1e00808b003c08107960700e2a2c03c5870150001c3c1c0700392008349090040e3c3402058a8200321c483c2ca801152a002ca950170020 0 (by decide +kernel) 23
private theorem h9 : ¬Fits (Miss 23 rules) 23 0x6fffe0 0xf00000 0x990000 0x800008 := walk_sound (bits:=5) 15 _ _ _ _ 0x103a489162c9122c9120880116a805020f0058612242c50f0b164aa24580021c02009d0e0008020146081022c2cf00f1e043001600478301078f00012a0040953c0001488058a161601287002a0583c020b9700170916140340d0580b16162c0120490680480 0 (by decide +kernel) 23
private theorem h10 : ¬Fits (Miss 23 rules) 23 0x6fffe0 0xf00000 0x900000 0x880008 := walk_sound (bits:=5) 17 _ _ _ _ 0x8008b00045802c100804010200408916021704628f148c51e2804081162c051820408b0b05802004004174514513ca80008f1e0a8045923c0b1e5400400a951200f16142c92402c581e24002c5808171e06803ca81664f01000970b008b00011e00402008020100 0 (by decide +kernel) 23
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
private theorem h13 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xdd8000 0xa00000 0x800000 := walk_sound (bits:=5) 19 _ _ _ _ 0x92450a140500078581e5923c122c1603c01c02cf170248a01d2c7450701d141e00e0a0401678051e01c0b0307807038016078201601c5002001001638003c4898f121602cdaa0b0a8b02c480700381603698a4c50da6293140505014b070160b00e002490380700700 0 (by decide +kernel) 23
private theorem h14 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xd80000 0xaa0000 0x800000 := walk_sound (bits:=5) 19 _ _ _ _ 0x2e03c2e8470b921c017149bc1402170088611508a0a84542282814150c22a1141508a8450502828381c05c09e010b858041601608611508a0a0500b2e0e00f3c04080b0161878054f03171c01487008095400b001716003ed1b54d922e98a4c5131498a055a091411445222888a445028280f36a802c381287038241c50070072400b2a00 0 (by decide +kernel) 23
private theorem h15 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xd80000 0xa00000 0x880000 := walk_sound (bits:=5) 16 _ _ _ _ 0xe012a82d5160093c0125402e5c0022185505052a04f0702a78f01e3c0e5400b2184b0287801e2c005808550112780f00200454001708500781e0782cdaa5448883c880701b3ca8541102c0e00380e280800e0e00 0 (by decide +kernel) 23
private theorem h12 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xd80000 0xa00000 0x800000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h13
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
private theorem h17 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xcc0000 0xb40000 0x800000 := walk_sound (bits:=5) 18 _ _ _ _ 0x153404124921aa8008040201e5553ca9e09007aa0100492012004854024b010020047878021e786800808f1e54a8a815048300a953c5408028501502c048916091c120f00700 0 (by decide +kernel) 23
private theorem h18 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xbf4000 0x800000 := walk_sound (bits:=5) 16 _ _ _ _ 0xd1201a3c02c0150585c592785ae12006859a0068160121800682448046830172e002a68015502a6800f078014482a0a9a000b34034017001e4858580786000d0e0d016680b00f2c2c0d00680a802e00 0 (by decide +kernel) 23
private theorem h19 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xb40000 0x880000 := walk_sound (bits:=5) 19 _ _ _ _ 0x21502c2a03401121812486000d02402a12092c01248019a3c2c24011e180080041a3c0234485000a8b09002cb00f3cf3d51ea83cf547aa02400448909002a008b85910a8b8340116280162cb3c5803459a05403c0010000100 0 (by decide +kernel) 23
private theorem h16 : ¬Fits (Miss 23 rules) 23 0x7ffff0 0xc00000 0xb40000 0x800000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h17
  · intro e0 bit; exact h18
  · intro e0 e1 bit; exact h19
private theorem h21 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xcc0000 0xa00000 0x900000 := walk_sound (bits:=5) 18 _ _ _ _ 0x16249005804ae0780041e1e1e0200165802c058023c02c04a9e54f153ca9e0f3c79e1e78f3c00900f0043c0402020254907810058f0f00010f00058e010078105810585c162c008078e00c1200 0 (by decide +kernel) 23
private theorem h22 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xaa0000 0x900000 := walk_sound (bits:=5) 18 _ _ _ _ 0x1500085960891512b8017005c3e497247cb0058b004f822448088a3c00962c02000555001008f0c18f0c180001010b04860002162c0a95008080121e2e543c0101170202e00404010008080 0 (by decide +kernel) 23
private theorem h23 : ¬Fits (Miss 23 rules) 23 0x7fffe0 0xc00000 0xa00000 0x990000 := walk_sound (bits:=5) 18 _ _ _ _ 0xb0000600050c1890a183120a000201302c002a05800042a5400b0602c0049e4801e02a1e00971808b00f02d10c3c0080a04811e0000200200 0 (by decide +kernel) 23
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
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked0 : ¬Possible u0 0x2000000000000000000000000000000000004000000000000000000000000000 0x2000000000000000000000000000000000004000000000000000000000000000 0x2000000010000000000000000000800000004000000000000000000000000000 := Z253Aux.sound 44 _ _ _ _ [10,20,30,40,50,60,70,80,90,100,1,12,2,23] (by decide +kernel)
theorem ans0 : ¬Possible (outside 11 253) (spread 23 11 0x800400) (spread 23 11 0x800400) (spread 23 11 0x902400) := checked0
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked1 : ¬Possible u0 0x2000000000000000000000000000000002004008000000040000000000000000 0x2004000000000000000000000000001002000000010000040000000200400000 0x2000000000000000000000000400000000000000010000000000000000000000 := Z253Aux.sound 19 _ _ _ _ [7,14,21,28,35,1,12,10] (by decide +kernel)
theorem ans1 : ¬Possible (outside 11 253) (spread 23 11 0x800e40) (spread 23 11 0xc0194c) (spread 23 11 0x804100) := checked1
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked2 : ¬Possible u0 0x2000000000000000000000000000000000000000000000000000000000400800 0x2000000000000000000000000000000000004000010000000000000200000800 0x2000000000000000000000200000000002000008000020000080000000000000 := Z253Aux.sound 30 _ _ _ _ [2,4,6,8,10] (by decide +kernel)
theorem ans2 : ¬Possible (outside 11 253) (spread 23 11 0x800006) (spread 23 11 0x80050a) (spread 23 11 0x808aa0) := checked2
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked3 : ¬Possible u0 0x2000000000000000000000000000001000004000000000000000000000000000 0x2000000000000000000000000000800002000000000000000000000000000800 0x2000000000020000000100000000801002000000000000000000000000000000 := Z253Aux.sound 82 _ _ _ _ [1,2,3,4,5,12,10,23,21,34,32] (by decide +kernel)
theorem ans3 : ¬Possible (outside 11 253) (spread 23 11 0x801400) (spread 23 11 0x802802) (spread 23 11 0x893800) := checked3
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked4 : ¬Possible u0 0x2000000000000000000000000000000000000000000020000000000000000000 0x2000000000000000000000000000000000000008010020000080100000000000 0x2000000000000000000100000000000000000000010000000080100000000000 := Z253Aux.sound 22 _ _ _ _ [7,14,21,28,35] (by decide +kernel)
theorem ans4 : ¬Possible (outside 11 253) (spread 23 11 0x800080) (spread 23 11 0x8003b0) (spread 23 11 0x810130) := checked4
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked5 : ¬Possible u0 0x2000000000000000000000000000000000000000000000040000000000000000 0x2000000000000000000000000000000000000000000000040000000000000000 0x2000000000000000080000000000001000000000000020040000000000000000 := Z253Aux.sound 45 _ _ _ _ [6,12,18,24,30,36,42,48,54,60] (by decide +kernel)
theorem ans5 : ¬Possible (outside 11 253) (spread 23 11 0x800040) (spread 23 11 0x800040) (spread 23 11 0x8210c0) := checked5
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked6 : ¬Possible u0 0x2000000000000000000000000000000002004000000000000000000200400000 0x2000000000000000000000000000801000000000000000000000000000400000 0x2000008010000040000000000400800000000000000000000000000000000000 := Z253Aux.sound 42 _ _ _ _ [3,6,9,12,15,18,21,24,27,30] (by decide +kernel)
theorem ans6 : ¬Possible (outside 11 253) (spread 23 11 0x800c0c) (spread 23 11 0x803004) (spread 23 11 0xb46000) := checked6
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked7 : ¬Possible u0 0x2000000000000000000000000000000000000000000000000000000200000000 0x2000000000000000000000000000000000000000000000000000100000400000 0x2000000000000000000000000000000000000000000000000000100000400000 := Z253Aux.sound 53 _ _ _ _ [2,4,6,8,10] (by decide +kernel)
theorem ans7 : ¬Possible (outside 11 253) (spread 23 11 0x800008) (spread 23 11 0x800014) (spread 23 11 0x800014) := checked7
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked8 : ¬Possible u0 0x2000000000000000000000000000000000004000000000040000000200400800 0x2000000000000000000000000000000002004008000000000000000000000000 0x2000000000000000080000000000000000000008000000000000000200000800 := Z253Aux.sound 28 _ _ _ _ [3,6,9,12,15,18,21,24,27] (by decide +kernel)
theorem ans8 : ¬Possible (outside 11 253) (spread 23 11 0x80044e) (spread 23 11 0x800e00) (spread 23 11 0x82020a) := checked8
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked9 : ¬Possible u0 0x2000000000000000000100000400000000004000010020040000000200400800 0x2000000000000000000000000000800002000008000020000080000000000800 0x2004000000000000080000200000000002000000000000000000000000000000 := Z253Aux.sound 20 _ _ _ _ [7,14,21,28,35,42,49,56,63,70] (by decide +kernel)
theorem ans9 : ¬Possible (outside 11 253) (spread 23 11 0x8145ce) (spread 23 11 0x802aa2) (spread 23 11 0xc28800) := checked9
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked10 : ¬Possible u0 0x2000000000000000000000000000000000000000000000000000100200000000 0x2000000000000000000000000000000000000000000000000080000000000000 0x2000000000000000000000000000000000000000000000000080100000400800 := Z253Aux.sound 31 _ _ _ _ [2,4,6,8,10,12,14,16,18,20] (by decide +kernel)
theorem ans10 : ¬Possible (outside 11 253) (spread 23 11 0x800018) (spread 23 11 0x800020) (spread 23 11 0x800036) := checked10
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked11 : ¬Possible u0 0x2000000000000000000000000000000000000008000000000000000000000000 0x2000000000000000000100000400000002000000000020000000000000000000 0x2000000000000000080000000000000002000008000020000000000000000000 := Z253Aux.sound 34 _ _ _ _ [7,14,21,28,35,42,49,56,63,70] (by decide +kernel)
theorem ans11 : ¬Possible (outside 11 253) (spread 23 11 0x800200) (spread 23 11 0x814880) (spread 23 11 0x820a80) := checked11
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked12 : ¬Possible u0 0x2000000000000000080000000400000002004000010020000080100000400800 0x2000000000000000000100000000801000000008010000040080000200400800 0x2004008010000040080100200400801000000000000000000000000000000000 := Z253Aux.sound 25 _ _ _ _ [9,18,27,36,45] (by decide +kernel)
theorem ans12 : ¬Possible (outside 11 253) (spread 23 11 0x824db6) (spread 23 11 0x81336e) (spread 23 11 0xf7f000) := checked12
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked13 : ¬Possible u0 0x2000000000000000000000000000800002000008000020000080000200000800 0x2000000000000000000100000400001000004000010020040080100200000800 0x2004000010020040080000200400000000000000000000000000000000000000 := Z253Aux.sound 24 _ _ _ _ [7,14,21,28,35,42,49,56,63,70] (by decide +kernel)
theorem ans13 : ¬Possible (outside 11 253) (spread 23 11 0x802aaa) (spread 23 11 0x8155fa) (spread 23 11 0xdec000) := checked13
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked14 : ¬Possible u0 0x2000000000000000000000000000001000000000010020000000000000400000 0x2000000000000000000000000000000002000008010000000000000200400800 0x2004000010000000000000000000000002004000010020000000000000000000 := Z253Aux.sound 20 _ _ _ _ [4,8,12,16,20,24,28] (by decide +kernel)
theorem ans14 : ¬Possible (outside 11 253) (spread 23 11 0x801184) (spread 23 11 0x800b0e) (spread 23 11 0xd00d80) := checked14
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked15 : ¬Possible u0 0x2000000000000000000000000000001000000000010000040080100000400800 0x2000000000000000000000200000000002004008000000040000000200400800 0x2004000000000000080100200400000000000008010000000000000000000000 := Z253Aux.sound 18 _ _ _ _ [9,18,27,36,45] (by decide +kernel)
theorem ans15 : ¬Possible (outside 11 253) (spread 23 11 0x801176) (spread 23 11 0x808e4e) (spread 23 11 0xc3c300) := checked15
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked16 : ¬Possible u0 0x2000000000000000000000000000001000004008000000000080100200400800 0x2000000000000000000000000000800002000008000000000000000200000800 0x2004000010020000000000000000800000000000000000000000000000000000 := Z253Aux.sound 36 _ _ _ _ [3,6,9,12,15,18,21,24,27,30,1,10] (by decide +kernel)
theorem ans16 : ¬Possible (outside 11 253) (spread 23 11 0x80163e) (spread 23 11 0x802a0a) (spread 23 11 0xd82000) := checked16
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked17 : ¬Possible u0 0x2000000010000000000100000000801000004008010000040080100200400800 0x2000000000000040000000000400000002004008000020040080000200400800 0x2000008000000000080000200400000000000000000000000000000000000000 := Z253Aux.sound 22 _ _ _ _ [9,18,27,36,45,54,63,72,81,90] (by decide +kernel)
theorem ans17 : ¬Possible (outside 11 253) (spread 23 11 0x91377e) (spread 23 11 0x844eee) (spread 23 11 0xa2c000) := checked17
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked18 : ¬Possible u0 0x2000000000000000000100200400801000000000010020040080100200400000 0x2000000010020040080100200400801002000008010000000000000000000000 0x2000008000000000000000000000000002004008010020040080000000000000 := Z253Aux.sound 19 _ _ _ _ [5,10,15,20,25,30,35,40] (by decide +kernel)
theorem ans18 : ¬Possible (outside 11 253) (spread 23 11 0x81f1fc) (spread 23 11 0x9ffb00) (spread 23 11 0xa00fe0) := checked18
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked19 : ¬Possible u0 0x2000000000000040080000000000001000004008000020040080100200400800 0x2000000000000000000100000400800002000000010020040080100000400800 0x2004008010020040080100200400800000000000000000000000000000000000 := Z253Aux.sound 29 _ _ _ _ [7,14,21,28,35,42,49] (by decide +kernel)
theorem ans19 : ¬Possible (outside 11 253) (spread 23 11 0x8616fe) (spread 23 11 0x8169f6) (spread 23 11 0xffe000) := checked19
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked20 : ¬Possible u0 0x2000000000000000000100200400800000000000010020040080100200400000 0x2000000000020040080000000400801000000000010000000000000000000000 0x2004000010020000000000000000000002004008010020040080100200000000 := Z253Aux.sound 16 _ _ _ _ [7,14,21,28,35,42,49] (by decide +kernel)
theorem ans20 : ¬Possible (outside 11 253) (spread 23 11 0x81e1fc) (spread 23 11 0x8e7100) (spread 23 11 0xd80ff8) := checked20
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked21 : ¬Possible u0 0x2000000010000000000100000400800002004000010020040080100200400800 0x2000000000000040080000200000001000004008000020040080100200400800 0x2004008010020040080100000000000000000000000000000000000000000000 := Z253Aux.sound 25 _ _ _ _ [9,18,27,36,45,54,63,72,81,90] (by decide +kernel)
theorem ans21 : ¬Possible (outside 11 253) (spread 23 11 0x916dfe) (spread 23 11 0x8696fe) (spread 23 11 0xff0000) := checked21
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked22 : ¬Possible u0 0x2000000000000000000100000400000000000000010020040000100000000800 0x2000008000020000080000200000800002000008000020000080000200000800 0x2004000010020040080000200400001002004008010020040080100200400800 := Z253Aux.sound 13 _ _ _ _ [] (by decide +kernel)
theorem ans22 : ¬Possible (outside 11 253) (spread 23 11 0x8141d2) (spread 23 11 0xaaaaaa) (spread 23 11 0xdedffe) := checked22
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked23 : ¬Possible u0 0x2000000000000000000000000000800002000000000000000000000000000000 0x2000000000000040000100200400000002004008010020040080000200400800 0x2004000010000000000000000000801002004008010020040080100200400000 := Z253Aux.sound 19 _ _ _ _ [9,18,27,36,45,54,63,72,81,90] (by decide +kernel)
theorem ans23 : ¬Possible (outside 11 253) (spread 23 11 0x802800) (spread 23 11 0x85cfee) (spread 23 11 0xd03ffc) := checked23
end Palette253
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette253
open Z253Aux Z253KPalette
private theorem checked24 : ¬Possible u0 0x2000000000020000080000000000801000000008010020040080100200400800 0x2000000000000040000100200400000002004008010020040080100200400800 0x2004008010020040080000000000000000000000000000000000000000000000 := Z253Aux.sound 31 _ _ _ _ [9,18,27,36,45,54,63,72] (by decide +kernel)
theorem ans24 : ¬Possible (outside 11 253) (spread 23 11 0x8a33fe) (spread 23 11 0x85cffe) (spread 23 11 0xfe0000) := checked24
end Palette253
set_option maxRecDepth 40000
namespace Palette253
open Z253Aux Z253KPalette
def group0 : List Rule := [Rule.mk 0x800400 0x800400 0x902400,Rule.mk 0x800e40 0xc0194c 0x804100,Rule.mk 0x800006 0x80050a 0x808aa0,Rule.mk 0x801400 0x802802 0x893800,Rule.mk 0x800080 0x8003b0 0x810130,Rule.mk 0x800040 0x800040 0x8210c0,Rule.mk 0x800c0c 0x803004 0xb46000,Rule.mk 0x800008 0x800014 0x800014]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 11 253) (spread 23 11 r.a) (spread 23 11 r.b) (spread 23 11 r.c) := by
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
end Palette253
set_option maxRecDepth 40000
namespace Palette253
open Z253Aux Z253KPalette
def group8 : List Rule := [Rule.mk 0x80044e 0x800e00 0x82020a,Rule.mk 0x8145ce 0x802aa2 0xc28800,Rule.mk 0x800018 0x800020 0x800036,Rule.mk 0x800200 0x814880 0x820a80,Rule.mk 0x824db6 0x81336e 0xf7f000,Rule.mk 0x802aaa 0x8155fa 0xdec000,Rule.mk 0x801184 0x800b0e 0xd00d80,Rule.mk 0x801176 0x808e4e 0xc3c300]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 11 253) (spread 23 11 r.a) (spread 23 11 r.b) (spread 23 11 r.c) := by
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
end Palette253
set_option maxRecDepth 40000
namespace Palette253
open Z253Aux Z253KPalette
def group16 : List Rule := [Rule.mk 0x80163e 0x802a0a 0xd82000,Rule.mk 0x91377e 0x844eee 0xa2c000,Rule.mk 0x81f1fc 0x9ffb00 0xa00fe0,Rule.mk 0x8616fe 0x8169f6 0xffe000,Rule.mk 0x81e1fc 0x8e7100 0xd80ff8,Rule.mk 0x916dfe 0x8696fe 0xff0000,Rule.mk 0x8141d2 0xaaaaaa 0xdedffe,Rule.mk 0x802800 0x85cfee 0xd03ffc]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 11 253) (spread 23 11 r.a) (spread 23 11 r.b) (spread 23 11 r.c) := by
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
end Palette253
set_option maxRecDepth 40000
namespace Palette253
open Z253Aux Z253KPalette
def group24 : List Rule := [Rule.mk 0x8a33fe 0x85cffe 0xfe0000]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 11 253) (spread 23 11 r.a) (spread 23 11 r.b) (spread 23 11 r.c) := by
  simp only [group24,List.mem_cons,List.not_mem_nil,or_false] at h
  subst r; exact ans24
end Palette253
set_option maxRecDepth 40000
namespace Palette253
open Z253Aux Z253KPalette
theorem result : ¬TargetSums.Avoidable 253 3 := by
  apply reduce (q:=23) (d:=11) (lim:=253) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
end Palette253

theorem TargetSums.composite_253 : TargetSums.composite_253.Statement := Palette253.result
