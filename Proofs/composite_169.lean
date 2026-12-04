import TargetSums.Statements
namespace Z169Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z169Sum
namespace Z169Axis
open Z169Sum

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

end Z169Axis

namespace Z169Aux
open Z169Sum Z169Axis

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

end Z169Aux
namespace Z169Aux
open Z169Sum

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

end Z169Aux
namespace Z169AuxP
open Z169Sum Z169Axis Z169Aux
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
  apply Z169Aux.splitSafe mem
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
  Z169Aux.sound _ _ _ _ _ ps ok
end Z169AuxP
namespace Z169Aux
open Z169Sum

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

end Z169Aux
namespace Z169Aux
open Z169Sum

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

end Z169Aux
namespace Z169Aux
open Z169Sum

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
end Z169Aux

namespace Z169KPalette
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
end Z169KPalette

namespace Z169KPalette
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

end Z169KPalette

namespace Z169KPalette
open Z169Aux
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

end Z169KPalette
namespace Z169KPalette
open Z169Aux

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

end Z169KPalette
namespace Z169KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z169Axis.low (if f=0 then l else f)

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
end Z169KPalette
namespace Palette169
private abbrev u0 : Nat := 0x1ffefff7ffbffdffefff7ffbffdffefff7ffbffdffe
private abbrev u2 : Nat := 0x2001000800400000000000000000000000000000000
private abbrev u7 : Nat := 0x2001000000000200100080040000010008004002000
private abbrev u8 : Nat := 0x2000000000000000000000000020000000000000000
private abbrev u27 : Nat := 0x2000000000000000000080000000000008000000000
private abbrev u28 : Nat := 0x2000000000000200000000000000000000000000000
private abbrev u29 : Nat := 0x2000000800000000000000040020010008004002000
private abbrev u30 : Nat := 0x2000000000000200100000000000010000004000000
private abbrev u31 : Nat := 0x2000000000000000000000000000010000000000000
private abbrev u32 : Nat := 0x2000000000000200000080000020000008004002000
private abbrev u33 : Nat := 0x2001000000400200000000000000000000000000000
private abbrev u34 : Nat := 0x2000000800000000000000000000000000000000000
private abbrev u35 : Nat := 0x2000000000400000100000040020010008004002000
private abbrev u36 : Nat := 0x2000000000400200100000040020010008004002000
private abbrev u37 : Nat := 0x2001000000000000000000000000000000000000000
private abbrev u38 : Nat := 0x2000000800000200000080000020000008000002000
private abbrev u40 : Nat := 0x2000000000400200000000040000000000000000000
private abbrev u41 : Nat := 0x2001000000000000100080040000010008004002000
private abbrev u42 : Nat := 0x2000000800400000100000000000000000000000000
private abbrev u43 : Nat := 0x2000000000000000000080000000010000000000000
private abbrev u44 : Nat := 0x2000000000000000100000040000000008000002000
private abbrev u45 : Nat := 0x2000000000000000000000040020010000000000000
private abbrev u69 : Nat := 0x2000000000000000000000040000000000000000000
private abbrev u70 : Nat := 0x2000000000400000000000040000000008004000000
private abbrev u71 : Nat := 0x2001000000000000000080040000000000000000000
private abbrev u72 : Nat := 0x2000000000000000000000040000000000004000000
private abbrev u73 : Nat := 0x2000000800000000100000040000010000004002000
private abbrev u74 : Nat := 0x2000000000000000000080000000000000000000000
private abbrev u75 : Nat := 0x2000000000000000100080000000000000004000000
private abbrev u76 : Nat := 0x2000000000400000000000000000000000000000000
private abbrev u77 : Nat := 0x2000000000000000000000000000000008000000000
private abbrev u78 : Nat := 0x2000000000400000100000000020000000000000000
private abbrev u79 : Nat := 0x2000000000000200000000000000000008000002000
private abbrev u80 : Nat := 0x2000000000000000000000000020000008000000000
private abbrev u81 : Nat := 0x2000000000000000000080000020000008000002000
private abbrev u82 : Nat := 0x2000000800400000100000040020010008000002000
private abbrev u83 : Nat := 0x2000000000000000100000040000000000000002000
private abbrev u84 : Nat := 0x2000000000000200000000040020000008004002000
private abbrev u85 : Nat := 0x2001000800400000000000040020010008004000000
private abbrev u86 : Nat := 0x2000000800000000000080000020010008004002000
private abbrev u87 : Nat := 0x2001000000400200100000040020000000000000000
private abbrev u88 : Nat := 0x2000000000000200000000000000000008000000000
private abbrev u89 : Nat := 0x2001000000000000100080000000000000000000000
private abbrev u90 : Nat := 0x2000000800000200000080000000000000000000000
private abbrev u91 : Nat := 0x2000000000000200000000040020000000004002000
private abbrev u92 : Nat := 0x2001000800400200100080000000000000000000000
private abbrev u93 : Nat := 0x2001000000000000000080040020010008004002000
end Palette169
open Palette169
namespace Palette169
def rules : List Z169KPalette.Rule := [
  Z169KPalette.Rule.mk 0x2034 0x2040 0x2ff8,
  Z169KPalette.Rule.mk 0x2088 0x244c 0x2940,
  Z169KPalette.Rule.mk 0x210c 0x2640 0x3c7c,
  Z169KPalette.Rule.mk 0x3006 0x2222 0x245a,
  Z169KPalette.Rule.mk 0x2200 0x287e 0x37b0,
  Z169KPalette.Rule.mk 0x2040 0x2314 0x2c14,
  Z169KPalette.Rule.mk 0x2666 0x2816 0x30c0,
  Z169KPalette.Rule.mk 0x2060 0x2084 0x2bd0,
  Z169KPalette.Rule.mk 0x2146 0x28be 0x3760,
  Z169KPalette.Rule.mk 0x2010 0x2010 0x2044,
  Z169KPalette.Rule.mk 0x22ae 0x2956 0x3600,
  Z169KPalette.Rule.mk 0x2088 0x2576 0x3036,
  Z169KPalette.Rule.mk 0x2080 0x2184 0x244e,
  Z169KPalette.Rule.mk 0x266e 0x2800 0x31de,
  Z169KPalette.Rule.mk 0x2030 0x330c 0x2d68,
  Z169KPalette.Rule.mk 0x2400 0x287e 0x33de,
  Z169KPalette.Rule.mk 0x219c 0x246e 0x3c00,
  Z169KPalette.Rule.mk 0x2314 0x2d00 0x3078,
  Z169KPalette.Rule.mk 0x231c 0x2400 0x3c7e,
  Z169KPalette.Rule.mk 0x2090 0x2010 0x3018,
  Z169KPalette.Rule.mk 0x20a0 0x214a 0x3360,
  Z169KPalette.Rule.mk 0x2008 0x2008 0x2448,
  Z169KPalette.Rule.mk 0x2208 0x2526 0x3c7c,
  Z169KPalette.Rule.mk 0x2020 0x2020 0x2520,
  Z169KPalette.Rule.mk 0x2424 0x2840 0x334c,
  Z169KPalette.Rule.mk 0x2314 0x3600 0x283c,
  Z169KPalette.Rule.mk 0x2072 0x2080 0x27fc,
  Z169KPalette.Rule.mk 0x220a 0x2520 0x287e,
  Z169KPalette.Rule.mk 0x2028 0x2112 0x3760,
  Z169KPalette.Rule.mk 0x2048 0x20a4 0x29c0,
  Z169KPalette.Rule.mk 0x2004 0x214a 0x3058,
  Z169KPalette.Rule.mk 0x226e 0x2090 0x3de0,
  Z169KPalette.Rule.mk 0x244c 0x28aa 0x3180,
  Z169KPalette.Rule.mk 0x30c0 0x257e 0x2208,
  Z169KPalette.Rule.mk 0x25b4 0x2a80 0x3070,
  Z169KPalette.Rule.mk 0x2070 0x2104 0x2640,
  Z169KPalette.Rule.mk 0x20b8 0x277e 0x3c00,
  Z169KPalette.Rule.mk 0x20aa 0x2100 0x256e,
  Z169KPalette.Rule.mk 0x2050 0x220a 0x3690,
  Z169KPalette.Rule.mk 0x31de 0x2266 0x2d00,
  Z169KPalette.Rule.mk 0x2266 0x2184 0x2822,
  Z169KPalette.Rule.mk 0x2090 0x2246 0x3f80,
  Z169KPalette.Rule.mk 0x2a80 0x30f4 0x214a,
  Z169KPalette.Rule.mk 0x2200 0x2d7a 0x30fe,
  Z169KPalette.Rule.mk 0x22ae 0x2d7e 0x3000,
  Z169KPalette.Rule.mk 0x22aa 0x257e 0x3c00,
  Z169KPalette.Rule.mk 0x3180 0x226e 0x2db6,
  Z169KPalette.Rule.mk 0x2020 0x2d5e 0x33de,
  Z169KPalette.Rule.mk 0x2300 0x2494 0x2850,
  Z169KPalette.Rule.mk 0x2110 0x366c 0x2aaa,
  Z169KPalette.Rule.mk 0x20ac 0x2d7a 0x3300,
  Z169KPalette.Rule.mk 0x226e 0x25b6 0x3c00,
  Z169KPalette.Rule.mk 0x2002 0x2814 0x3046,
  Z169KPalette.Rule.mk 0x235e 0x24b6 0x3c00,
  Z169KPalette.Rule.mk 0x2070 0x239c 0x3f80,
  Z169KPalette.Rule.mk 0x2200 0x2956 0x36fe,
  Z169KPalette.Rule.mk 0x277e 0x2800 0x30fc,
  Z169KPalette.Rule.mk 0x277e 0x28be 0x3000,
  Z169KPalette.Rule.mk 0x2028 0x2044 0x3044,
  Z169KPalette.Rule.mk 0x257e 0x2aaa 0x3000,
  Z169KPalette.Rule.mk 0x22ae 0x257a 0x3c00,
  Z169KPalette.Rule.mk 0x2088 0x2142 0x3206,
  Z169KPalette.Rule.mk 0x247e 0x2800 0x33de,
  Z169KPalette.Rule.mk 0x2640 0x2952 0x30fe,
  Z169KPalette.Rule.mk 0x200c 0x2020 0x2c7c,
  Z169KPalette.Rule.mk 0x2156 0x2aaa 0x3600,
  Z169KPalette.Rule.mk 0x2070 0x2d00 0x33de,
  Z169KPalette.Rule.mk 0x20aa 0x2142 0x2180,
  Z169KPalette.Rule.mk 0x31de 0x2068 0x2082]
end Palette169
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette169
open Z169KPalette
private theorem h2 : ¬Fits (Miss 13 rules) 13 0x1ff8 0x3c00 0x2000 0x2000 := walk_sound (bits:=7) 12 _ _ _ _ 0x210b0589c94264a1ac4c2627099284c94132b0f2b62b158be04b5026e5a06713098bcb604dcb405f022f2b076062b0187e76042562b2384cf40a26053d026562b092562b1789c08b81789898582f2b00600c760ec0c76060ec1584e2402029a1d027a39098533684c13159aa683c4d000898a4725203c0 0 (by decide +kernel) 13
private theorem h4 : ¬Fits (Miss 13 rules) 13 0x1ff0 0x3600 0x2800 0x2000 := walk_sound (bits:=7) 11 _ _ _ _ 0x198984c662613098982af6157b1ec06134d3d691bc26a684934240902613692b09018c64837b41bd8f66326aaa680984c9a6b1235891349a0472b5115a8839291169056962b4b01c948e4a40329019480 0 (by decide +kernel) 13
private theorem h5 : ¬Fits (Miss 13 rules) 13 0x1ff0 0x3000 0x2d00 0x2000 := walk_sound (bits:=7) 10 _ _ _ _ 0x132705918261626131381646132b1302c838ac568117158ac2f8117158ac21ba8add4132b75087022b3d070867aae159eab810e5d51098d29e0700f098984c2676138700bc4cac3cd40021e0f1587826560200f0657b0e995ed021787604270209cac6413898582c428584d7c0 0 (by decide +kernel) 13
private theorem h6 : ¬Fits (Miss 13 rules) 13 0x1ff0 0x3000 0x2800 0x2400 := walk_sound (bits:=7) 11 _ _ _ _ 0x1ccac562f178344c56132b7101a2613098984c1313130980340c0613030344c8e26fe137f010464563220958ac348d9d4d2264702f451dc1c562b178bc860e2b1590d54aa2b550078983206132b3b020a0838ac560c958cc48662401cac0c25e4b7b1592dec56178ac4cc4dc62d26e0184a4c4261884e2b19098ac7d13158c44c7da47cd23e00 0 (by decide +kernel) 13
private theorem h3 : ¬Fits (Miss 13 rules) 13 0x1ff8 0x3000 0x2800 0x2000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h4
  · intro e0 bit; exact h5
  · intro e0 e1 bit; exact h6
private theorem h1 : ¬Fits (Miss 13 rules) 13 0x1ffc 0x3000 0x2000 0x2000 := by
  apply split (p:=2) (by decide)
  · intro bit; exact h2
  · intro e0 bit; exact h3
  · intro e0 e1 bit; exact (e1 rfl).elim
private theorem h0 : ¬Fits (Miss 13 rules) 13 0x1ffe 0x2000 0x2000 0x2000 := by
  apply split (p:=1) (by decide)
  · intro bit; exact h1
  · intro e0 bit; exact (e0 rfl).elim
  · intro e0 e1 bit; exact (e0 rfl).elim
theorem coverage (f : Nat → Fin 3) (no : ¬TargetSums.Represented 13 f) : ∃ r∈rules,Has 13 f r := covering h0 f no
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part0Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [7,14,21,28,35,42]
private def s0 : St := ⟨u0,0x2000000000000000000000000020010000004000000,u69,0x2000000800400200100080040020010008000000000⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000000020010000004000000 u69 0x2000000800400200100080040020010008000000000 := h0
end Chunk169Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked0 : ¬Possible u0 0x2000000000000000000000000020010000004000000 u69 0x2000000800400200100080040020010008000000000 := Chunk169Part0Cap3200.result
theorem ans0 : ¬Possible (outside 13 169) (spread 13 13 0x2034) (spread 13 13 0x2040) (spread 13 13 0x2ff8) := checked0
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part1Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30,33,36]
private def s0 : St := ⟨u0,u27,u70,0x2000000800000000100000040000000000000000000⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private def s4 : St := child s3 6 0
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 6 1
private theorem h5 : Dead s5 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 6 2
private theorem h6 : Dead s6 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u27 u70 0x2000000800000000100000040000000000000000000 := h0
end Chunk169Part1Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked1 : ¬Possible u0 u27 u70 0x2000000800000000100000040000000000000000000 := Chunk169Part1Cap3200.result
theorem ans1 : ¬Possible (outside 13 169) (spread 13 13 0x2088) (spread 13 13 0x244c) (spread 13 13 0x2940) := checked1
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part2Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24]
private def s0 : St := ⟨u0,0x2000000000000000100000000000000008004000000,u40,u85⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000100000000000000008004000000 u40 u85 := h0
end Chunk169Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked2 : ¬Possible u0 0x2000000000000000100000000000000008004000000 u40 u85 := Chunk169Part2Cap3200.result
theorem ans2 : ¬Possible (outside 13 169) (spread 13 13 0x210c) (spread 13 13 0x2640) (spread 13 13 0x3c7c) := checked2
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked3 : ¬Possible u0 0x2001000000000000000000000000000000004002000 0x2000000000000200000000000020000000000002000 0x2000000000400000000000040000010008000002000 := Z169Aux.sound 20 _ _ _ _ [2,4,6,8,10,12,1,14,27] (by decide +kernel)
theorem ans3 : ¬Possible (outside 13 169) (spread 13 13 0x3006) (spread 13 13 0x2222) (spread 13 13 0x245a) := checked3
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part4Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u28,u29,0x2001000000400200100080000020010000000000000⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u28 u29 0x2001000000400200100080000020010000000000000 := h0
end Chunk169Part4Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked4 : ¬Possible u0 u28 u29 0x2001000000400200100080000020010000000000000 := Chunk169Part4Cap3200.result
theorem ans4 : ¬Possible (outside 13 169) (spread 13 13 0x2200) (spread 13 13 0x287e) (spread 13 13 0x37b0) := checked4
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part5Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44,48]
private def s0 : St := ⟨u0,u69,u30,0x2000000800400000000000000000010000004000000⟩
private def s1 : St := child s0 4 0
private def s2 : St := child s1 8 0
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 8 1
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 8 2
private theorem h4 : Dead s4 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 4 1
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 4 2
private theorem h6 : Dead s6 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u69 u30 0x2000000800400000000000000000010000004000000 := h0
end Chunk169Part5Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked5 : ¬Possible u0 u69 u30 0x2000000800400000000000000000010000004000000 := Chunk169Part5Cap3200.result
theorem ans5 : ¬Possible (outside 13 169) (spread 13 13 0x2040) (spread 13 13 0x2314) (spread 13 13 0x2c14) := checked5
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part6Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18]
private def s0 : St := ⟨u0,0x2000000000400200000000040020000000004002000,0x2000000800000000000000000000010000004002000,u71⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000400200000000040020000000004002000 0x2000000800000000000000000000010000004002000 u71 := h0
end Chunk169Part6Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked6 : ¬Possible u0 0x2000000000400200000000040020000000004002000 0x2000000800000000000000000000010000004002000 u71 := Chunk169Part6Cap3200.result
theorem ans6 : ¬Possible (outside 13 169) (spread 13 13 0x2666) (spread 13 13 0x2816) (spread 13 13 0x30c0) := checked6
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part7Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,0x2000000000000000000000040020000000000000000,0x2000000000000000000080000000000000004000000,0x2000000800000200100080040000010000000000000⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000040020000000000000000 0x2000000000000000000080000000000000004000000 0x2000000800000200100080040000010000000000000 := h0
end Chunk169Part7Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked7 : ¬Possible u0 0x2000000000000000000000040020000000000000000 0x2000000000000000000080000000000000004000000 0x2000000800000200100080040000010000000000000 := Chunk169Part7Cap3200.result
theorem ans7 : ¬Possible (outside 13 169) (spread 13 13 0x2060) (spread 13 13 0x2084) (spread 13 13 0x2bd0) := checked7
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked8 : ¬Possible u0 0x2000000000000000100000040000000000004002000 u86 u87 := Z169Aux.sound 17 _ _ _ _ [5,10,15,20,25,30] (by decide +kernel)
theorem ans8 : ¬Possible (outside 13 169) (spread 13 13 0x2146) (spread 13 13 0x28be) (spread 13 13 0x3760) := checked8
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part9Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24]
private def s0 : St := ⟨u0,u31,u31,u72⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u31 u31 u72 := h0
end Chunk169Part9Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked9 : ¬Possible u0 u31 u31 u72 := Chunk169Part9Cap3200.result
theorem ans9 : ¬Possible (outside 13 169) (spread 13 13 0x2010) (spread 13 13 0x2010) (spread 13 13 0x2044) := checked9
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part10Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [6,12,18,24,30,36,1,14,2,27]
private def s0 : St := ⟨u0,u32,u73,u33⟩
private def s1 : St := child s0 6 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 6 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 6 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u32 u73 u33 := h0
end Chunk169Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked10 : ¬Possible u0 u32 u73 u33 := Chunk169Part10Cap3200.result
theorem ans10 : ¬Possible (outside 13 169) (spread 13 13 0x22ae) (spread 13 13 0x2956) (spread 13 13 0x3600) := checked10
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part11Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,1,14,12]
private def s0 : St := ⟨u0,u27,0x2000000000400000100000040020010000004002000,0x2001000000000000000000000020010000004002000⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u27 0x2000000000400000100000040020010000004002000 0x2001000000000000000000000020010000004002000 := h0
end Chunk169Part11Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked11 : ¬Possible u0 u27 0x2000000000400000100000040020010000004002000 0x2001000000000000000000000020010000004002000 := Chunk169Part11Cap3200.result
theorem ans11 : ¬Possible (outside 13 169) (spread 13 13 0x2088) (spread 13 13 0x2576) (spread 13 13 0x3036) := checked11
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part12Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [1,2,3,4,5,6,14,12,27,25]
private def s0 : St := ⟨u0,u74,u75,0x2000000000400000000000040000000008004002000⟩
private def s1 : St := child s0 1 0
private def s2 : St := child s1 2 0
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 2 1
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 2 2
private theorem h4 : Dead s4 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 1 1
private theorem h5 : Dead s5 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 1 2
private theorem h6 : Dead s6 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u74 u75 0x2000000000400000000000040000000008004002000 := h0
end Chunk169Part12Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked12 : ¬Possible u0 u74 u75 0x2000000000400000000000040000000008004002000 := Chunk169Part12Cap3200.result
theorem ans12 : ¬Possible (outside 13 169) (spread 13 13 0x2080) (spread 13 13 0x2184) (spread 13 13 0x244e) := checked12
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part13Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [6,12,18,24,30,36,42,48,54,60,66,72]
private def s0 : St := ⟨u0,0x2000000000400200000000040020000008004002000,u34,u41⟩
private def s1 : St := child s0 6 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 6 1
private def s3 : St := child s2 12 0
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 12 1
private theorem h4 : Dead s4 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 12 2
private theorem h5 : Dead s5 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 6 2
private theorem h6 : Dead s6 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 0x2000000000400200000000040020000008004002000 u34 u41 := h0
end Chunk169Part13Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked13 : ¬Possible u0 0x2000000000400200000000040020000008004002000 u34 u41 := Chunk169Part13Cap3200.result
theorem ans13 : ¬Possible (outside 13 169) (spread 13 13 0x266e) (spread 13 13 0x2800) (spread 13 13 0x31de) := checked13
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked14 : ¬Possible u0 0x2000000000000000000000000020010000000000000 0x2001000000000200100000000000000008004000000 0x2000000800400000100000040020000008000000000 := Z169Aux.sound 18 _ _ _ _ [5,10,15,20,25,30,1,14] (by decide +kernel)
theorem ans14 : ¬Possible (outside 13 169) (spread 13 13 0x2030) (spread 13 13 0x330c) (spread 13 13 0x2d68) := checked14
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part15Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [6,12,18,24,30,36,42,48,54,60,66,72]
private def s0 : St := ⟨u0,u76,u29,u7⟩
private def s1 : St := child s0 6 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 6 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 6 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u76 u29 u7 := h0
end Chunk169Part15Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked15 : ¬Possible u0 u76 u29 u7 := Chunk169Part15Cap3200.result
theorem ans15 : ¬Possible (outside 13 169) (spread 13 13 0x2400) (spread 13 13 0x287e) (spread 13 13 0x33de) := checked15
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part16Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84]
private def s0 : St := ⟨u0,0x2000000000000000100080000000010008004000000,0x2000000000400000000000040020000008004002000,u2⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000100080000000010008004000000 0x2000000000400000000000040020000008004002000 u2 := h0
end Chunk169Part16Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked16 : ¬Possible u0 0x2000000000000000100080000000010008004000000 0x2000000000400000000000040020000008004002000 u2 := Chunk169Part16Cap3200.result
theorem ans16 : ¬Possible (outside 13 169) (spread 13 13 0x219c) (spread 13 13 0x246e) (spread 13 13 0x3c00) := checked16
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part17Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36]
private def s0 : St := ⟨u0,u30,u42,0x2001000000000000000000040020010008000000000⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u30 u42 0x2001000000000000000000040020010008000000000 := h0
end Chunk169Part17Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked17 : ¬Possible u0 u30 u42 0x2001000000000000000000040020010008000000000 := Chunk169Part17Cap3200.result
theorem ans17 : ¬Possible (outside 13 169) (spread 13 13 0x2314) (spread 13 13 0x2d00) (spread 13 13 0x3078) := checked17
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part18Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [11,22,33,44,55,66,1,14,12,2,27]
private def s0 : St := ⟨u0,0x2000000000000200100000000000010008004000000,u76,0x2001000800400000000000040020010008004002000⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000200100000000000010008004000000 u76 0x2001000800400000000000040020010008004002000 := h0
end Chunk169Part18Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked18 : ¬Possible u0 0x2000000000000200100000000000010008004000000 u76 0x2001000800400000000000040020010008004002000 := Chunk169Part18Cap3200.result
theorem ans18 : ¬Possible (outside 13 169) (spread 13 13 0x231c) (spread 13 13 0x2400) (spread 13 13 0x3c7e) := checked18
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part19Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44,48]
private def s0 : St := ⟨u0,u43,u31,0x2001000000000000000000000000010008000000000⟩
private def s1 : St := child s0 4 0
private def s2 : St := child s1 8 0
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 8 1
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 8 2
private theorem h4 : Dead s4 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 4 1
private theorem h5 : Dead s5 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 4 2
private theorem h6 : Dead s6 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u43 u31 0x2001000000000000000000000000010008000000000 := h0
end Chunk169Part19Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked19 : ¬Possible u0 u43 u31 0x2001000000000000000000000000010008000000000 := Chunk169Part19Cap3200.result
theorem ans19 : ¬Possible (outside 13 169) (spread 13 13 0x2090) (spread 13 13 0x2010) (spread 13 13 0x3018) := checked19
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked20 : ¬Possible u0 0x2000000000000000000080000020000000000000000 u44 0x2001000000000200100000040020000000000000000 := Z169Aux.sound 20 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans20 : ¬Possible (outside 13 169) (spread 13 13 0x20a0) (spread 13 13 0x214a) (spread 13 13 0x3360) := checked20
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part21Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30,33,36,1,14]
private def s0 : St := ⟨u0,u77,u77,0x2000000000400000000000040000000008000000000⟩
private def s1 : St := child s0 3 0
private def s2 : St := child s1 6 0
private theorem h2 : Dead s2 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 6 1
private theorem h3 : Dead s3 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 6 2
private theorem h4 : Dead s4 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 3 2
private theorem h5 : Dead s5 := checked (fuel:=51) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 3 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u77 u77 0x2000000000400000000000040000000008000000000 := h0
end Chunk169Part21Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked21 : ¬Possible u0 u77 u77 0x2000000000400000000000040000000008000000000 := Chunk169Part21Cap3200.result
theorem ans21 : ¬Possible (outside 13 169) (spread 13 13 0x2008) (spread 13 13 0x2008) (spread 13 13 0x2448) := checked21
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked22 : ¬Possible u0 u88 0x2000000000400000100000000020000000004002000 u85 := Z169Aux.sound 16 _ _ _ _ [4,8,12,16,20,24] (by decide +kernel)
theorem ans22 : ¬Possible (outside 13 169) (spread 13 13 0x2208) (spread 13 13 0x2526) (spread 13 13 0x3c7c) := checked22
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part23Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u8,u8,u78⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 2
private theorem h2 : Dead s2 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun _ => h2
theorem result : ¬Possible u0 u8 u8 u78 := h0
end Chunk169Part23Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked23 : ¬Possible u0 u8 u8 u78 := Chunk169Part23Cap3200.result
theorem ans23 : ¬Possible (outside 13 169) (spread 13 13 0x2020) (spread 13 13 0x2020) (spread 13 13 0x2520) := checked23
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part24Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12]
private def s0 : St := ⟨u0,0x2000000000400000000000000020000000004000000,0x2000000800000000000000040000000000000000000,0x2001000000000200100000040000000008004000000⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000400000000000000020000000004000000 0x2000000800000000000000040000000000000000000 0x2001000000000200100000040000000008004000000 := h0
end Chunk169Part24Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked24 : ¬Possible u0 0x2000000000400000000000000020000000004000000 0x2000000800000000000000040000000000000000000 0x2001000000000200100000040000000008004000000 := Chunk169Part24Cap3200.result
theorem ans24 : ¬Possible (outside 13 169) (spread 13 13 0x2424) (spread 13 13 0x2840) (spread 13 13 0x334c) := checked24
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part25Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,u30,u33,0x2000000800000000000000000020010008004000000⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u30 u33 0x2000000800000000000000000020010008004000000 := h0
end Chunk169Part25Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked25 : ¬Possible u0 u30 u33 0x2000000800000000000000000020010008004000000 := Chunk169Part25Cap3200.result
theorem ans25 : ¬Possible (outside 13 169) (spread 13 13 0x2314) (spread 13 13 0x3600) (spread 13 13 0x283c) := checked25
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part26Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,0x2000000000000000000000040020010000000002000,u74,0x2000000000400200100080040020010008004000000⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000040020010000000002000 u74 0x2000000000400200100080040020010008004000000 := h0
end Chunk169Part26Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked26 : ¬Possible u0 0x2000000000000000000000040020010000000002000 u74 0x2000000000400200100080040020010008004000000 := Chunk169Part26Cap3200.result
theorem ans26 : ¬Possible (outside 13 169) (spread 13 13 0x2072) (spread 13 13 0x2080) (spread 13 13 0x27fc) := checked26
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part27Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u79,u78,u29⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u79 u78 u29 := h0
end Chunk169Part27Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked27 : ¬Possible u0 u79 u78 u29 := Chunk169Part27Cap3200.result
theorem ans27 : ¬Possible (outside 13 169) (spread 13 13 0x220a) (spread 13 13 0x2520) (spread 13 13 0x287e) := checked27
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part28Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [4,8,12,16,20,24]
private def s0 : St := ⟨u0,u80,0x2000000000000000100000000000010000000002000,u87⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u80 0x2000000000000000100000000000010000000002000 u87 := h0
end Chunk169Part28Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked28 : ¬Possible u0 u80 0x2000000000000000100000000000010000000002000 u87 := Chunk169Part28Cap3200.result
theorem ans28 : ¬Possible (outside 13 169) (spread 13 13 0x2028) (spread 13 13 0x2112) (spread 13 13 0x3760) := checked28
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part29Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12,2,27,25]
private def s0 : St := ⟨u0,0x2000000000000000000000040000000008000000000,0x2000000000000000000080000020000000004000000,0x2000000800000000100080040000000000000000000⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000040000000008000000000 0x2000000000000000000080000020000000004000000 0x2000000800000000100080040000000000000000000 := h0
end Chunk169Part29Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked29 : ¬Possible u0 0x2000000000000000000000040000000008000000000 0x2000000000000000000080000020000000004000000 0x2000000800000000100080040000000000000000000 := Chunk169Part29Cap3200.result
theorem ans29 : ¬Possible (outside 13 169) (spread 13 13 0x2048) (spread 13 13 0x20a4) (spread 13 13 0x29c0) := checked29
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part30Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,0x2000000000000000000000000000000000004000000,u44,0x2001000000000000000000040000010008000000000⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000000000000000004000000 u44 0x2001000000000000000000040000010008000000000 := h0
end Chunk169Part30Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked30 : ¬Possible u0 0x2000000000000000000000000000000000004000000 u44 0x2001000000000000000000040000010008000000000 := Chunk169Part30Cap3200.result
theorem ans30 : ¬Possible (outside 13 169) (spread 13 13 0x2004) (spread 13 13 0x214a) (spread 13 13 0x3058) := checked30
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked31 : ¬Possible u0 u84 u43 0x2001000800400000100080040020000000000000000 := Z169Aux.sound 23 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans31 : ¬Possible (outside 13 169) (spread 13 13 0x226e) (spread 13 13 0x2090) (spread 13 13 0x3de0) := checked31
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part32Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,1,14]
private def s0 : St := ⟨u0,u70,0x2000000800000000000080000020000008000002000,u89⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u70 0x2000000800000000000080000020000008000002000 u89 := h0
end Chunk169Part32Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked32 : ¬Possible u0 u70 0x2000000800000000000080000020000008000002000 u89 := Chunk169Part32Cap3200.result
theorem ans32 : ¬Possible (outside 13 169) (spread 13 13 0x244c) (spread 13 13 0x28aa) (spread 13 13 0x3180) := checked32
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part33Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27]
private def s0 : St := ⟨u0,u71,u35,u88⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u71 u35 u88 := h0
end Chunk169Part33Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked33 : ¬Possible u0 u71 u35 u88 := Chunk169Part33Cap3200.result
theorem ans33 : ¬Possible (outside 13 169) (spread 13 13 0x30c0) (spread 13 13 0x257e) (spread 13 13 0x2208) := checked33
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked34 : ¬Possible u0 0x2000000000400000100080000020010000004000000 u90 0x2001000000000000000000040020010000000000000 := Z169Aux.sound 21 _ _ _ _ [5,10,15,20,25,30,35,40,45,50,55,60] (by decide +kernel)
theorem ans34 : ¬Possible (outside 13 169) (spread 13 13 0x25b4) (spread 13 13 0x2a80) (spread 13 13 0x3070) := checked34
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part35Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22]
private def s0 : St := ⟨u0,u45,0x2000000000000000100000000000000000004000000,u40⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 2 2
private def s7 : St := child s6 4 0
private theorem h7 : Dead s7 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 4 1
private theorem h8 : Dead s8 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 4 2
private theorem h9 : Dead s9 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u45 0x2000000000000000100000000000000000004000000 u40 := h0
end Chunk169Part35Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked35 : ¬Possible u0 u45 0x2000000000000000100000000000000000004000000 u40 := Chunk169Part35Cap3200.result
theorem ans35 : ¬Possible (outside 13 169) (spread 13 13 0x2070) (spread 13 13 0x2104) (spread 13 13 0x2640) := checked35
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part36Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [10,20,30,40,50,60]
private def s0 : St := ⟨u0,0x2000000000000000000080000020010008000000000,u36,u2⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000080000020010008000000000 u36 u2 := h0
end Chunk169Part36Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked36 : ¬Possible u0 0x2000000000000000000080000020010008000000000 u36 u2 := Chunk169Part36Cap3200.result
theorem ans36 : ¬Possible (outside 13 169) (spread 13 13 0x20b8) (spread 13 13 0x277e) (spread 13 13 0x3c00) := checked36
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part37Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30,33,36]
private def s0 : St := ⟨u0,u81,0x2000000000000000100000000000000000000000000,0x2000000000400000100000040020000008004002000⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u81 0x2000000000000000100000000000000000000000000 0x2000000000400000100000040020000008004002000 := h0
end Chunk169Part37Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked37 : ¬Possible u0 u81 0x2000000000000000100000000000000000000000000 0x2000000000400000100000040020000008004002000 := Chunk169Part37Cap3200.result
theorem ans37 : ¬Possible (outside 13 169) (spread 13 13 0x20aa) (spread 13 13 0x2100) (spread 13 13 0x256e) := checked37
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part38Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30]
private def s0 : St := ⟨u0,0x2000000000000000000000040000010000000000000,u79,0x2001000000400200000080000000010000000000000⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000040000010000000000000 u79 0x2001000000400200000080000000010000000000000 := h0
end Chunk169Part38Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked38 : ¬Possible u0 0x2000000000000000000000040000010000000000000 u79 0x2001000000400200000080000000010000000000000 := Chunk169Part38Cap3200.result
theorem ans38 : ¬Possible (outside 13 169) (spread 13 13 0x2050) (spread 13 13 0x220a) (spread 13 13 0x3690) := checked38
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked39 : ¬Possible u0 u41 u91 u42 := Z169Aux.sound 24 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans39 : ¬Possible (outside 13 169) (spread 13 13 0x31de) (spread 13 13 0x2266) (spread 13 13 0x2d00) := checked39
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part40Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12]
private def s0 : St := ⟨u0,u91,u75,0x2000000800000000000000000020000000000002000⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u91 u75 0x2000000800000000000000000020000000000002000 := h0
end Chunk169Part40Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked40 : ¬Possible u0 u91 u75 0x2000000800000000000000000020000000000002000 := Chunk169Part40Cap3200.result
theorem ans40 : ¬Possible (outside 13 169) (spread 13 13 0x2266) (spread 13 13 0x2184) (spread 13 13 0x2822) := checked40
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part41Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [11,22,33,44,55,66]
private def s0 : St := ⟨u0,u43,0x2000000000000200000000040000000000004002000,u92⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u43 0x2000000000000200000000040000000000004002000 u92 := h0
end Chunk169Part41Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked41 : ¬Possible u0 u43 0x2000000000000200000000040000000000004002000 u92 := Chunk169Part41Cap3200.result
theorem ans41 : ¬Possible (outside 13 169) (spread 13 13 0x2090) (spread 13 13 0x2246) (spread 13 13 0x3f80) := checked41
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part42Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [7,14,21,28,35,42]
private def s0 : St := ⟨u0,u90,0x2001000000000000000080040020010000004000000,u44⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u90 0x2001000000000000000080040020010000004000000 u44 := h0
end Chunk169Part42Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked42 : ¬Possible u0 u90 0x2001000000000000000080040020010000004000000 u44 := Chunk169Part42Cap3200.result
theorem ans42 : ¬Possible (outside 13 169) (spread 13 13 0x2a80) (spread 13 13 0x30f4) (spread 13 13 0x214a) := checked42
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part43Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,u28,u82,u93⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u28 u82 u93 := h0
end Chunk169Part43Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked43 : ¬Possible u0 u28 u82 u93 := Chunk169Part43Cap3200.result
theorem ans43 : ¬Possible (outside 13 169) (spread 13 13 0x2200) (spread 13 13 0x2d7a) (spread 13 13 0x30fe) := checked43
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part44Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u32,0x2000000800400000100000040020010008004002000,u37⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private def s4 : St := child s3 10 0
private theorem h4 : Dead s4 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 10 1
private theorem h5 : Dead s5 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 10 2
private theorem h6 : Dead s6 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u32 0x2000000800400000100000040020010008004002000 u37 := h0
end Chunk169Part44Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked44 : ¬Possible u0 u32 0x2000000800400000100000040020010008004002000 u37 := Chunk169Part44Cap3200.result
theorem ans44 : ¬Possible (outside 13 169) (spread 13 13 0x22ae) (spread 13 13 0x2d7e) (spread 13 13 0x3000) := checked44
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part45Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [10,20,30,40,50,60]
private def s0 : St := ⟨u0,0x2000000000000200000080000020000008000002000,u35,u2⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000200000080000020000008000002000 u35 u2 := h0
end Chunk169Part45Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked45 : ¬Possible u0 0x2000000000000200000080000020000008000002000 u35 u2 := Chunk169Part45Cap3200.result
theorem ans45 : ¬Possible (outside 13 169) (spread 13 13 0x22aa) (spread 13 13 0x257e) (spread 13 13 0x3c00) := checked45
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked46 : ¬Possible u0 u89 u84 0x2000000800400000100080000020010000004002000 := Z169Aux.sound 22 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans46 : ¬Possible (outside 13 169) (spread 13 13 0x3180) (spread 13 13 0x226e) (spread 13 13 0x2db6) := checked46
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part47Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,1,14,12]
private def s0 : St := ⟨u0,u8,0x2000000800400000100000040000010008004002000,u7⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u8 0x2000000800400000100000040000010008004002000 u7 := h0
end Chunk169Part47Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked47 : ¬Possible u0 u8 0x2000000800400000100000040000010008004002000 u7 := Chunk169Part47Cap3200.result
theorem ans47 : ¬Possible (outside 13 169) (spread 13 13 0x2020) (spread 13 13 0x2d5e) (spread 13 13 0x33de) := checked47
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part48Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,0x2000000000000200100000000000000000000000000,0x2000000000400000000080000000010000004000000,0x2000000800000000000000040000010000000000000⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000200100000000000000000000000000 0x2000000000400000000080000000010000004000000 0x2000000800000000000000040000010000000000000 := h0
end Chunk169Part48Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked48 : ¬Possible u0 0x2000000000000200100000000000000000000000000 0x2000000000400000000080000000010000004000000 0x2000000800000000000000040000010000000000000 := Chunk169Part48Cap3200.result
theorem ans48 : ¬Possible (outside 13 169) (spread 13 13 0x2300) (spread 13 13 0x2494) (spread 13 13 0x2850) := checked48
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part49Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,0x2000000000000000100000000000010000000000000,0x2001000000400200000000040020000008004000000,u38⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000100000000000010000000000000 0x2001000000400200000000040020000008004000000 u38 := h0
end Chunk169Part49Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked49 : ¬Possible u0 0x2000000000000000100000000000010000000000000 0x2001000000400200000000040020000008004000000 u38 := Chunk169Part49Cap3200.result
theorem ans49 : ¬Possible (outside 13 169) (spread 13 13 0x2110) (spread 13 13 0x366c) (spread 13 13 0x2aaa) := checked49
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part50Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,0x2000000000000000000080000020000008004000000,u82,0x2001000000000200100000000000000000000000000⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000080000020000008004000000 u82 0x2001000000000200100000000000000000000000000 := h0
end Chunk169Part50Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked50 : ¬Possible u0 0x2000000000000000000080000020000008004000000 u82 0x2001000000000200100000000000000000000000000 := Chunk169Part50Cap3200.result
theorem ans50 : ¬Possible (outside 13 169) (spread 13 13 0x20ac) (spread 13 13 0x2d7a) (spread 13 13 0x3300) := checked50
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part51Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [8,16,24,32,40,48,1,14,12]
private def s0 : St := ⟨u0,u84,0x2000000000400000100080000020010000004002000,u2⟩
private def s1 : St := child s0 8 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 8 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 8 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u84 0x2000000000400000100080000020010000004002000 u2 := h0
end Chunk169Part51Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked51 : ¬Possible u0 u84 0x2000000000400000100080000020010000004002000 u2 := Chunk169Part51Cap3200.result
theorem ans51 : ¬Possible (outside 13 169) (spread 13 13 0x226e) (spread 13 13 0x25b6) (spread 13 13 0x3c00) := checked51
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part52Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12]
private def s0 : St := ⟨u0,0x2000000000000000000000000000000000000002000,0x2000000800000000000000000000010000004000000,0x2001000000000000000000040000000000004002000⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000000000000000000000000002000 0x2000000800000000000000000000010000004000000 0x2001000000000000000000040000000000004002000 := h0
end Chunk169Part52Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked52 : ¬Possible u0 0x2000000000000000000000000000000000000002000 0x2000000800000000000000000000010000004000000 0x2001000000000000000000040000000000004002000 := Chunk169Part52Cap3200.result
theorem ans52 : ¬Possible (outside 13 169) (spread 13 13 0x2002) (spread 13 13 0x2814) (spread 13 13 0x3046) := checked52
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part53Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54,1,14,12,2,25]
private def s0 : St := ⟨u0,0x2000000000000200100000040000010008004002000,0x2000000000400000000080000020010000004002000,u2⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000200100000040000010008004002000 0x2000000000400000000080000020010000004002000 u2 := h0
end Chunk169Part53Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked53 : ¬Possible u0 0x2000000000000200100000040000010008004002000 0x2000000000400000000080000020010000004002000 u2 := Chunk169Part53Cap3200.result
theorem ans53 : ¬Possible (outside 13 169) (spread 13 13 0x235e) (spread 13 13 0x24b6) (spread 13 13 0x3c00) := checked53
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked54 : ¬Possible u0 u45 0x2000000000000200100080000000010008004000000 u92 := Z169Aux.sound 21 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans54 : ¬Possible (outside 13 169) (spread 13 13 0x2070) (spread 13 13 0x239c) (spread 13 13 0x3f80) := checked54
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part55Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [9,18,27,36,45,54,1,14,12]
private def s0 : St := ⟨u0,u28,u73,0x2001000000400200000080040020010008004002000⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u28 u73 0x2001000000400200000080040020010008004002000 := h0
end Chunk169Part55Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked55 : ¬Possible u0 u28 u73 0x2001000000400200000080040020010008004002000 := Chunk169Part55Cap3200.result
theorem ans55 : ¬Possible (outside 13 169) (spread 13 13 0x2200) (spread 13 13 0x2956) (spread 13 13 0x36fe) := checked55
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part56Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [6,12,18,24,30,36,42,48,54,60,66,72]
private def s0 : St := ⟨u0,u36,u34,0x2001000000000000000080040020010008004000000⟩
private def s1 : St := child s0 6 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 6 1
private def s3 : St := child s2 12 0
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 12 1
private theorem h4 : Dead s4 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 12 2
private theorem h5 : Dead s5 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 6 2
private theorem h6 : Dead s6 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u36 u34 0x2001000000000000000080040020010008004000000 := h0
end Chunk169Part56Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked56 : ¬Possible u0 u36 u34 0x2001000000000000000080040020010008004000000 := Chunk169Part56Cap3200.result
theorem ans56 : ¬Possible (outside 13 169) (spread 13 13 0x277e) (spread 13 13 0x2800) (spread 13 13 0x30fc) := checked56
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part57Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u36,u86,u37⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private def s4 : St := child s3 10 0
private theorem h4 : Dead s4 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 10 1
private theorem h5 : Dead s5 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 10 2
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u36 u86 u37 := h0
end Chunk169Part57Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked57 : ¬Possible u0 u36 u86 u37 := Chunk169Part57Cap3200.result
theorem ans57 : ¬Possible (outside 13 169) (spread 13 13 0x277e) (spread 13 13 0x28be) (spread 13 13 0x3000) := checked57
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part58Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30]
private def s0 : St := ⟨u0,u80,u72,0x2001000000000000000000040000000000004000000⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u80 u72 0x2001000000000000000000040000000000004000000 := h0
end Chunk169Part58Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked58 : ¬Possible u0 u80 u72 0x2001000000000000000000040000000000004000000 := Chunk169Part58Cap3200.result
theorem ans58 : ¬Possible (outside 13 169) (spread 13 13 0x2028) (spread 13 13 0x2044) (spread 13 13 0x3044) := checked58
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part59Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u35,u38,u37⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private def s4 : St := child s3 10 0
private theorem h4 : Dead s4 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 10 1
private theorem h5 : Dead s5 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 10 2
private theorem h6 : Dead s6 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u35 u38 u37 := h0
end Chunk169Part59Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked59 : ¬Possible u0 u35 u38 u37 := Chunk169Part59Cap3200.result
theorem ans59 : ¬Possible (outside 13 169) (spread 13 13 0x257e) (spread 13 13 0x2aaa) (spread 13 13 0x3000) := checked59
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part60Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [10,20,30,40,50,60]
private def s0 : St := ⟨u0,u32,0x2000000000400000100000040020010008000002000,u2⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u32 0x2000000000400000100000040020010008000002000 u2 := h0
end Chunk169Part60Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked60 : ¬Possible u0 u32 0x2000000000400000100000040020010008000002000 u2 := Chunk169Part60Cap3200.result
theorem ans60 : ¬Possible (outside 13 169) (spread 13 13 0x22ae) (spread 13 13 0x257a) (spread 13 13 0x3c00) := checked60
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part61Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12]
private def s0 : St := ⟨u0,u27,u83,0x2001000000000200000000000000000000004002000⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u27 u83 0x2001000000000200000000000000000000004002000 := h0
end Chunk169Part61Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked61 : ¬Possible u0 u27 u83 0x2001000000000200000000000000000000004002000 := Chunk169Part61Cap3200.result
theorem ans61 : ¬Possible (outside 13 169) (spread 13 13 0x2088) (spread 13 13 0x2142) (spread 13 13 0x3206) := checked61
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part62Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [6,12,18,24,30,36,42,48,54,60,66,72]
private def s0 : St := ⟨u0,0x2000000000400000000000040020010008004002000,u34,u7⟩
private def s1 : St := child s0 6 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 6 1
private def s3 : St := child s2 12 0
private theorem h3 : Dead s3 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 12 1
private theorem h4 : Dead s4 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 12 2
private theorem h5 : Dead s5 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 6 2
private theorem h6 : Dead s6 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 0x2000000000400000000000040020010008004002000 u34 u7 := h0
end Chunk169Part62Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked62 : ¬Possible u0 0x2000000000400000000000040020010008004002000 u34 u7 := Chunk169Part62Cap3200.result
theorem ans62 : ¬Possible (outside 13 169) (spread 13 13 0x247e) (spread 13 13 0x2800) (spread 13 13 0x33de) := checked62
end Palette169
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked63 : ¬Possible u0 u40 0x2000000800000000100000040000010000000002000 u93 := Z169Aux.sound 17 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans63 : ¬Possible (outside 13 169) (spread 13 13 0x2640) (spread 13 13 0x2952) (spread 13 13 0x30fe) := checked63
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part64Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24]
private def s0 : St := ⟨u0,0x2000000000000000000000000000000008004000000,u8,0x2000000800400000000000040020010008004000000⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 0x2000000000000000000000000000000008004000000 u8 0x2000000800400000000000040020010008004000000 := h0
end Chunk169Part64Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked64 : ¬Possible u0 0x2000000000000000000000000000000008004000000 u8 0x2000000800400000000000040020010008004000000 := Chunk169Part64Cap3200.result
theorem ans64 : ¬Possible (outside 13 169) (spread 13 13 0x200c) (spread 13 13 0x2020) (spread 13 13 0x2c7c) := checked64
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part65Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [10,20,30,40,50,60,1,14,12,2,27]
private def s0 : St := ⟨u0,0x2000000000000000100000040000010000004002000,u38,u33⟩
private def s1 : St := child s0 10 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 10 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 10 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 0x2000000000000000100000040000010000004002000 u38 u33 := h0
end Chunk169Part65Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked65 : ¬Possible u0 0x2000000000000000100000040000010000004002000 u38 u33 := Chunk169Part65Cap3200.result
theorem ans65 : ¬Possible (outside 13 169) (spread 13 13 0x2156) (spread 13 13 0x2aaa) (spread 13 13 0x3600) := checked65
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part66Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [11,22,33,44,55,66,1,14,12,2,27]
private def s0 : St := ⟨u0,u45,u42,u7⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u45 u42 u7 := h0
end Chunk169Part66Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked66 : ¬Possible u0 u45 u42 u7 := Chunk169Part66Cap3200.result
theorem ans66 : ¬Possible (outside 13 169) (spread 13 13 0x2070) (spread 13 13 0x2d00) (spread 13 13 0x33de) := checked66
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part67Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u81,u83,0x2000000000000000100080000000000000000000000⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u81 u83 0x2000000000000000100080000000000000000000000 := h0
end Chunk169Part67Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked67 : ¬Possible u0 u81 u83 0x2000000000000000100080000000000000000000000 := Chunk169Part67Cap3200.result
theorem ans67 : ¬Possible (outside 13 169) (spread 13 13 0x20aa) (spread 13 13 0x2142) (spread 13 13 0x2180) := checked67
end Palette169
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk169Part68Cap3200
open Z169Aux Z169AuxP Z169Axis Z169Sum
private def ps : List Nat := [2,4,6,8,10,12,1,14,27]
private def s0 : St := ⟨u0,u41,0x2000000000000000000000040020000008000000000,0x2000000000000000000080000000000000000002000⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u41 0x2000000000000000000000040020000008000000000 0x2000000000000000000080000000000000000002000 := h0
end Chunk169Part68Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette169
open Z169Aux Z169KPalette
private theorem checked68 : ¬Possible u0 u41 0x2000000000000000000000040020000008000000000 0x2000000000000000000080000000000000000002000 := Chunk169Part68Cap3200.result
theorem ans68 : ¬Possible (outside 13 169) (spread 13 13 0x31de) (spread 13 13 0x2068) (spread 13 13 0x2082) := checked68
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group0 : List Rule := [Rule.mk 0x2034 0x2040 0x2ff8,Rule.mk 0x2088 0x244c 0x2940,Rule.mk 0x210c 0x2640 0x3c7c,Rule.mk 0x3006 0x2222 0x245a,Rule.mk 0x2200 0x287e 0x37b0,Rule.mk 0x2040 0x2314 0x2c14,Rule.mk 0x2666 0x2816 0x30c0,Rule.mk 0x2060 0x2084 0x2bd0]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group8 : List Rule := [Rule.mk 0x2146 0x28be 0x3760,Rule.mk 0x2010 0x2010 0x2044,Rule.mk 0x22ae 0x2956 0x3600,Rule.mk 0x2088 0x2576 0x3036,Rule.mk 0x2080 0x2184 0x244e,Rule.mk 0x266e 0x2800 0x31de,Rule.mk 0x2030 0x330c 0x2d68,Rule.mk 0x2400 0x287e 0x33de]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group16 : List Rule := [Rule.mk 0x219c 0x246e 0x3c00,Rule.mk 0x2314 0x2d00 0x3078,Rule.mk 0x231c 0x2400 0x3c7e,Rule.mk 0x2090 0x2010 0x3018,Rule.mk 0x20a0 0x214a 0x3360,Rule.mk 0x2008 0x2008 0x2448,Rule.mk 0x2208 0x2526 0x3c7c,Rule.mk 0x2020 0x2020 0x2520]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group24 : List Rule := [Rule.mk 0x2424 0x2840 0x334c,Rule.mk 0x2314 0x3600 0x283c,Rule.mk 0x2072 0x2080 0x27fc,Rule.mk 0x220a 0x2520 0x287e,Rule.mk 0x2028 0x2112 0x3760,Rule.mk 0x2048 0x20a4 0x29c0,Rule.mk 0x2004 0x214a 0x3058,Rule.mk 0x226e 0x2090 0x3de0]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group32 : List Rule := [Rule.mk 0x244c 0x28aa 0x3180,Rule.mk 0x30c0 0x257e 0x2208,Rule.mk 0x25b4 0x2a80 0x3070,Rule.mk 0x2070 0x2104 0x2640,Rule.mk 0x20b8 0x277e 0x3c00,Rule.mk 0x20aa 0x2100 0x256e,Rule.mk 0x2050 0x220a 0x3690,Rule.mk 0x31de 0x2266 0x2d00]
theorem group32_ok (r : Rule) (h : r ∈ group32) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group40 : List Rule := [Rule.mk 0x2266 0x2184 0x2822,Rule.mk 0x2090 0x2246 0x3f80,Rule.mk 0x2a80 0x30f4 0x214a,Rule.mk 0x2200 0x2d7a 0x30fe,Rule.mk 0x22ae 0x2d7e 0x3000,Rule.mk 0x22aa 0x257e 0x3c00,Rule.mk 0x3180 0x226e 0x2db6,Rule.mk 0x2020 0x2d5e 0x33de]
theorem group40_ok (r : Rule) (h : r ∈ group40) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group48 : List Rule := [Rule.mk 0x2300 0x2494 0x2850,Rule.mk 0x2110 0x366c 0x2aaa,Rule.mk 0x20ac 0x2d7a 0x3300,Rule.mk 0x226e 0x25b6 0x3c00,Rule.mk 0x2002 0x2814 0x3046,Rule.mk 0x235e 0x24b6 0x3c00,Rule.mk 0x2070 0x239c 0x3f80,Rule.mk 0x2200 0x2956 0x36fe]
theorem group48_ok (r : Rule) (h : r ∈ group48) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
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
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group56 : List Rule := [Rule.mk 0x277e 0x2800 0x30fc,Rule.mk 0x277e 0x28be 0x3000,Rule.mk 0x2028 0x2044 0x3044,Rule.mk 0x257e 0x2aaa 0x3000,Rule.mk 0x22ae 0x257a 0x3c00,Rule.mk 0x2088 0x2142 0x3206,Rule.mk 0x247e 0x2800 0x33de,Rule.mk 0x2640 0x2952 0x30fe]
theorem group56_ok (r : Rule) (h : r ∈ group56) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
  simp only [group56,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ans56
  · exact ans57
  · exact ans58
  · exact ans59
  · exact ans60
  · exact ans61
  · exact ans62
  · exact ans63
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
def group64 : List Rule := [Rule.mk 0x200c 0x2020 0x2c7c,Rule.mk 0x2156 0x2aaa 0x3600,Rule.mk 0x2070 0x2d00 0x33de,Rule.mk 0x20aa 0x2142 0x2180,Rule.mk 0x31de 0x2068 0x2082]
theorem group64_ok (r : Rule) (h : r ∈ group64) : ¬Possible (outside 13 169) (spread 13 13 r.a) (spread 13 13 r.b) (spread 13 13 r.c) := by
  simp only [group64,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ans64
  · exact ans65
  · exact ans66
  · exact ans67
  · exact ans68
end Palette169
set_option maxRecDepth 40000
namespace Palette169
open Z169Aux Z169KPalette
theorem result : ¬TargetSums.Avoidable 169 3 := by
  apply reduce (q:=13) (d:=13) (lim:=169) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24 ++ group32 ++ group40 ++ group48 ++ group56 ++ group64) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h|h|h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
  · exact group32_ok r h
  · exact group40_ok r h
  · exact group48_ok r h
  · exact group56_ok r h
  · exact group64_ok r h
end Palette169

theorem TargetSums.composite_169 : TargetSums.composite_169.Statement := Palette169.result
