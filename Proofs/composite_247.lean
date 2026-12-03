import TargetSums.Statements
namespace Z247Sum
def clear (left p : Nat) := left ^^^ (left &&& 2^p)
def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
abbrev next (m p : Nat) := m ||| (m >>> p)
def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
end Z247Sum
namespace Z247Axis
open Z247Sum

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

end Z247Axis

namespace Z247Aux
open Z247Sum Z247Axis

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

end Z247Aux
namespace Z247Aux
open Z247Sum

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

end Z247Aux
namespace Z247AuxP
open Z247Sum Z247Axis Z247Aux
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
  apply Z247Aux.splitSafe mem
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
  Z247Aux.sound _ _ _ _ _ ps ok
end Z247AuxP
namespace Z247Aux
open Z247Sum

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

end Z247Aux
namespace Z247Aux
open Z247Sum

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

end Z247Aux
namespace Z247Aux
open Z247Sum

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
end Z247Aux

namespace Z247KPalette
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
end Z247KPalette

namespace Z247KPalette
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

end Z247KPalette

namespace Z247KPalette
open Z247Aux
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

end Z247KPalette
namespace Z247KPalette
open Z247Aux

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

end Z247KPalette
namespace Z247KPalette
def fixedPoint (l a b c : Nat) :=
  let f := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
  Z247Axis.low (if f=0 then l else f)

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
end Z247KPalette
namespace Palette247
private abbrev u0 : Nat := 0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe
private abbrev u5 : Nat := 0x80040020010008004002000000000000000000000000000000000000000000
private abbrev u6 : Nat := 0x80040000010008000000000000000000000000000000000000000000000000
private abbrev u23 : Nat := 0x80000000000000000000000000000000200000000000000000000000000000
private abbrev u24 : Nat := 0x80000000000000000000000000000000200000000000020000000000000000
private abbrev u25 : Nat := 0x80000000000000000000000000000000000100000000020000000000000000
private abbrev u26 : Nat := 0x80000000000000000000000000000000000000000000000010000000000000
private abbrev u27 : Nat := 0x80000000000000000000000000800400000000000000000000000000000000
private abbrev u28 : Nat := 0x80000000000000000000000000000000000000080000000000000000000000
private abbrev u31 : Nat := 0x80040000010008004000001000800000000000000000000000000000000000
private abbrev u32 : Nat := 0x80000000000008000002000000800000200000080000020000008004002000
private abbrev u33 : Nat := 0x80040020010008004002001000000000000000000000000000000000000000
private abbrev u34 : Nat := 0x80000000000000004002001000000000200100080040000010008004002000
private abbrev u35 : Nat := 0x80000000000000004000001000000400000100080040020010008004002000
private abbrev u161 : Nat := 0x80000000000000000000000000000000200000000040000000000000000000
private abbrev u162 : Nat := 0x80000000000000000002000000000000000100000040000000000000000000
private abbrev u163 : Nat := 0x80000000000000000002001000000400200000000000000000000000000000
private abbrev u164 : Nat := 0x80000000000000000000000000000000000000000040000000000004000000
private abbrev u165 : Nat := 0x80000000000000000000000000000000000100000040020010000000000000
private abbrev u166 : Nat := 0x80000000000000000000001000000000000000000040000000000000000000
private abbrev u167 : Nat := 0x80000000000000000000000000000000200000000000000000000000002000
private abbrev u168 : Nat := 0x80000000000000000000000000000400000000000000000000000000000000
private abbrev u169 : Nat := 0x80040000000000000000000000800400200000000000020010000000000000
private abbrev u170 : Nat := 0x80040000000000000000000000000400200000000000000000000000000000
private abbrev u171 : Nat := 0x80040000000000000002001000000000000000000000000000000000000000
private abbrev u172 : Nat := 0x80000000010000000000000000800000200100000040000010008000002000
private abbrev u173 : Nat := 0x80000020000008000002000000000400000100000040000010008000002000
private abbrev u174 : Nat := 0x80000000000000004000000000800000000000000000000000000000000000
private abbrev u175 : Nat := 0x80000000000008000000001000000000200100000040020010008004002000
private abbrev u176 : Nat := 0x80000000010000000000000000800400000100080000000010000004002000
private abbrev u177 : Nat := 0x80000000000000000000000000000400000000000000020000000000000000
private abbrev u178 : Nat := 0x80000000000000000000000000800400200100080000000000000000000000
private abbrev u179 : Nat := 0x80000000000000000000000000000000000100000000000000000004000000
private abbrev u180 : Nat := 0x80000000000000000000000000800000000000000000000010000004000000
private abbrev u181 : Nat := 0x80000000000008000000000000000400000000000040000000008000000000
private abbrev u182 : Nat := 0x80000000000000000000000000800000000000000000000000000000000000
private abbrev u183 : Nat := 0x80000000010000000000001000000000200100000040020000008004002000
private abbrev u184 : Nat := 0x80040000000000004002000000800400200000000040020010008004002000
private abbrev u185 : Nat := 0x80000000000000000000000000000000000000000000020000000000002000
private abbrev u186 : Nat := 0x80000000000000004000000000000000000000000000000000000000002000
private abbrev u187 : Nat := 0x80040000000008000000000000000000000000000040020000000000000000
private abbrev u188 : Nat := 0x80000000000000000000000000000000000000000000020010000000000000
private abbrev u189 : Nat := 0x80000000000000000002000000000000200000000000020000008000002000
private abbrev u190 : Nat := 0x80000000000000004000000000000400000000080040020000000000002000
private abbrev u191 : Nat := 0x80000000000000000000000000000000000000000040000000000000000000
private abbrev u192 : Nat := 0x80000000000000000000000000000000000100000000000010000000000000
private abbrev u193 : Nat := 0x80000000000000000000000000000400000000000040000010000000000000
private abbrev u194 : Nat := 0x80000000000000000000000000000000000000000040000010000004000000
private abbrev u195 : Nat := 0x80000000000000000000000000000000000000080000000000008000002000
private abbrev u196 : Nat := 0x80000000000000000000000000000000000100080000000000000000000000
private abbrev u197 : Nat := 0x80000000000000000000001000000000000000000040000000008004000000
private abbrev u198 : Nat := 0x80000000010008004000001000800400000000080000000000000000000000
private abbrev u199 : Nat := 0x80000000000000000000000000000000200100000000000010000004000000
private abbrev u200 : Nat := 0x80000000000000000000000000800000200000000000020000000000002000
private abbrev u201 : Nat := 0x80040000000008000000001000000000200000000000000000000000000000
private abbrev u202 : Nat := 0x80000000000000004000000000000400000100000000020010008000002000
private abbrev u203 : Nat := 0x80000000000000000000000000000400000100000000000000008000000000
private abbrev u204 : Nat := 0x80000000000000000000001000000000200100000000000000000000000000
private abbrev u205 : Nat := 0x80000000010000000000000000800000000000000000000000008000002000
private abbrev u206 : Nat := 0x80000000000000000000000000000000000000080040000000000004000000
private abbrev u207 : Nat := 0x80000000000000000000000000000000000100080040000000000000000000
private abbrev u208 : Nat := 0x80000000000000000000000000000000200000000000000000000004000000
private abbrev u209 : Nat := 0x80000000010000000000000000000000000100000000000010000000002000
private abbrev u210 : Nat := 0x80040000000000000000000000000000200000080000000010000000000000
private abbrev u211 : Nat := 0x80000000000000004000001000000000000000080000000000000000000000
private abbrev u212 : Nat := 0x80000000000000000002000000000000000100000000020000008004002000
private abbrev u213 : Nat := 0x80000000010000000000000000800000000100000040000010008004002000
private abbrev u214 : Nat := 0x80000000010000000000001000000000200000000000000000000000000000
private abbrev u215 : Nat := 0x80000000000000000000001000800400000000000000020010000000000000
private abbrev u216 : Nat := 0x80000000000008000000000000000000000100080040020010008004002000
private abbrev u217 : Nat := 0x80000000000000000002001000000000000000000040020010008000000000
private abbrev u218 : Nat := 0x80000000000000004002000000000000200000000000000000000000000000
private abbrev u219 : Nat := 0x80000000010000000000000000000000000000080040020010008000000000
private abbrev u220 : Nat := 0x80000000000000000000000000000000200000000040000010008000002000
private abbrev u221 : Nat := 0x80000000000008004000000000000000000000000040020000000000000000
private abbrev u222 : Nat := 0x80000000010008000000001000000000200100000040020010008004002000
private abbrev u223 : Nat := 0x80040020010000000000001000800000000000000000000000000000000000
private abbrev u224 : Nat := 0x80000000000000000002000000000400000000080000020010008004002000
private abbrev u225 : Nat := 0x80000020000000004000001000000400000100080040020010008004002000
private abbrev u226 : Nat := 0x80000000000008004000001000000400000100080040020010008004002000
private abbrev u227 : Nat := 0x80000020000000000002000000800000200000080000020010008004002000
private abbrev u228 : Nat := 0x80000000000008000002001000000000200100000040020010008004002000
private abbrev u229 : Nat := 0x80000000010000004000000000800400000100080040020010008004002000
private abbrev u230 : Nat := 0x80040020010000000000000000000000000000000000000000000000000000
private abbrev u231 : Nat := 0x80000000000000000000000000000000000000000000000000000004002000
private abbrev u232 : Nat := 0x80000000000000000002000000000000000000080000000000008000002000
private abbrev u233 : Nat := 0x80000000000000004000001000000000000000080000000000008000000000
private abbrev u234 : Nat := 0x80000000000000000000000000000400000000000000000010008000000000
private abbrev u235 : Nat := 0x80000000010000000000000000000000000000000040000000008000000000
private abbrev u236 : Nat := 0x80000020000000000000000000000000000000000000000000008000000000
private abbrev u237 : Nat := 0x80000020000008000002000000800000200000080000020000008000002000
private abbrev u238 : Nat := 0x80000000000000000000000000800000000000000040000000000000000000
private abbrev u239 : Nat := 0x80000000000000000002000000000000200000000000000000008004000000
private abbrev u240 : Nat := 0x80000020000000000000000000000000000000000040020010008004000000
private abbrev u241 : Nat := 0x80000000000000000000000000800400000000080040020000008004000000
end Palette247
open Palette247
namespace Palette247
def rules : List Z247KPalette.Rule := [
  Z247KPalette.Rule.mk 0x80240 0x82140 0x83600,
  Z247KPalette.Rule.mk 0x80044 0x80170 0x81040,
  Z247KPalette.Rule.mk 0x80202 0x80400 0xc0e30,
  Z247KPalette.Rule.mk 0x80200 0x80200 0xc0600,
  Z247KPalette.Rule.mk 0xc3000 0x90b5a 0xaa55a,
  Z247KPalette.Rule.mk 0xa0420 0x9097e 0xcf39c,
  Z247KPalette.Rule.mk 0x84800 0x8937e 0x90d96,
  Z247KPalette.Rule.mk 0x80220 0x80420 0x80f80,
  Z247KPalette.Rule.mk 0x80104 0x80814 0x88448,
  Z247KPalette.Rule.mk 0x80800 0x9136e 0xc6e7e,
  Z247KPalette.Rule.mk 0x80022 0x84002 0xc8060,
  Z247KPalette.Rule.mk 0x80030 0x80120 0x80220,
  Z247KPalette.Rule.mk 0x8222a 0x844e2 0xdd800,
  Z247KPalette.Rule.mk 0x80040 0x80110 0x80450,
  Z247KPalette.Rule.mk 0x80010 0x80054 0x8008a,
  Z247KPalette.Rule.mk 0x80180 0x8104c 0x9dc80,
  Z247KPalette.Rule.mk 0x801d8 0x8305c 0xaf500,
  Z247KPalette.Rule.mk 0x90b52 0xf3c00 0x8857a,
  Z247KPalette.Rule.mk 0x80314 0x80c00 0x80c00,
  Z247KPalette.Rule.mk 0x855fa 0x8aaae 0xfe000,
  Z247KPalette.Rule.mk 0x80a22 0xc9200 0x8453a,
  Z247KPalette.Rule.mk 0x80508 0x81300 0x9080a,
  Z247KPalette.Rule.mk 0x800c4 0x801c0 0x80204,
  Z247KPalette.Rule.mk 0x80a82 0x8154a 0xdb600,
  Z247KPalette.Rule.mk 0x80010 0x90112 0xc0290,
  Z247KPalette.Rule.mk 0x80080 0x80080 0x85080,
  Z247KPalette.Rule.mk 0x8212e 0x9095e 0xff000,
  Z247KPalette.Rule.mk 0x91200 0x81c30 0x881fe,
  Z247KPalette.Rule.mk 0x83078 0x86200 0x900f8,
  Z247KPalette.Rule.mk 0x84cf6 0x8a33e 0xfe000,
  Z247KPalette.Rule.mk 0x81428 0x85180 0xb02f0,
  Z247KPalette.Rule.mk 0x8337e 0x8ccee 0xfe000,
  Z247KPalette.Rule.mk 0x82aaa 0x8155a 0xdec00,
  Z247KPalette.Rule.mk 0x80120 0x8025a 0x8c060,
  Z247KPalette.Rule.mk 0x873de 0xaa000 0xd8ffe,
  Z247KPalette.Rule.mk 0x875fe 0x88aee 0xfe000,
  Z247KPalette.Rule.mk 0xdd800 0x875fe 0xa0afa,
  Z247KPalette.Rule.mk 0x85ad6 0x825b6 0xffe00,
  Z247KPalette.Rule.mk 0x9937e 0xf1800 0x824be,
  Z247KPalette.Rule.mk 0x855fe 0x8aaaa 0xfe000,
  Z247KPalette.Rule.mk 0x8aaae 0xa55fe 0xd8000,
  Z247KPalette.Rule.mk 0x8d5fe 0xa2abe 0xd8000,
  Z247KPalette.Rule.mk 0x8b37e 0x94dfe 0xf0000,
  Z247KPalette.Rule.mk 0x865be 0xf0f00 0x9926c,
  Z247KPalette.Rule.mk 0x80006 0x8208a 0x85088,
  Z247KPalette.Rule.mk 0x80418 0x90048 0xa0008,
  Z247KPalette.Rule.mk 0x855fe 0xaaaaa 0xd8000,
  Z247KPalette.Rule.mk 0x80840 0x8220c 0xa007c,
  Z247KPalette.Rule.mk 0x8136e 0x90958 0xf0780,
  Z247KPalette.Rule.mk 0x8055e 0x845ec 0x8a22a,
  Z247KPalette.Rule.mk 0x852de 0x925b6 0xff000,
  Z247KPalette.Rule.mk 0x80cec 0x873de 0xfe000,
  Z247KPalette.Rule.mk 0x82a3a 0x8c5fe 0xfe000]
end Palette247
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Palette247
open Z247KPalette
private theorem h3 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xfe000 0x80000 0x80000 := walk_sound (bits:=6) 16 _ _ _ _ 0x8e540c0d9ca8181818a8b95223603c940765454553d3a7a70a8a8a8a8a9d95030315150f0cc3cbc001b483030303033f2a0606061e0a9111349517150781e06c6c031b003c10a100494094bc0746c129784a110501b22050146c028280128c8023201894644b190540a0a0d8f0129480a3612808661b1b0112e050503303e6c0a0a0066c0a3600 0 (by decide +kernel) 19
private theorem h6 : ¬Fits (Miss 19 rules) 19 0x6ffe0 0xff000 0x90000 0x80008 := walk_sound (bits:=6) 12 _ _ _ _ 0x6a0c0d9c181818d488f85d2805594a8a8a8ab2951515018181818185419878033506066a0c0c0c0c2a6a54545454563c03654b8b86c36360561e1580e47c0f1f007c7c0076c0a02828028280 0 (by decide +kernel) 19
private theorem h7 : ¬Fits (Miss 19 rules) 19 0x6ffe0 0xf0000 0x99000 0x80008 := walk_sound (bits:=6) 13 _ _ _ _ 0x3306662b970f570a0a09a144a2b971d08803031985a0cb4180e025073a340b850360a360b85089d007c19f06cb8317060303031f094882828880c4c401b2e7c3e0269d2d87476db300636012839b2600 0 (by decide +kernel) 19
private theorem h8 : ¬Fits (Miss 19 rules) 19 0x6ffe0 0xf0000 0x90000 0x88008 := walk_sound (bits:=6) 13 _ _ _ _ 0x330700e0d97172f0c46185e188c303316ad0606061b86046c4365c12911125222211119d0d85006440e180c881c300c0a6e18154b8b9696b09b2d36acac6efaf807128072504a0cc252e4a5c023224644251d110a08c891910c4140d8525362e006ab0d561b61020d80e0a6c6c7804434e98814b80880806360302973a3c036946cd8d81683832606d880 0 (by decide +kernel) 19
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
private theorem h11 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xdd800 0xa0000 0x80000 := walk_sound (bits:=6) 14 _ _ _ _ 0x92545ccc6617110d951b0502e0c951515330b888d82e05e195030302a02a078281e02a3254542e2233332a2e54332a74a8e80660a80a0a0280060c0106c185e1405e0a360080 0 (by decide +kernel) 19
private theorem h12 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xd8000 0xaa000 0x80000 := walk_sound (bits:=6) 15 _ _ _ _ 0x54b998b8d958a3a660d950a363605c19aed95db217153317173333292e525c2e06e5c02292e1980444082e04206450842088a97171b66745a740a801a50385a00208275041ce8663ed9d3a00366c0a0080 0 (by decide +kernel) 19
private theorem h13 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xd8000 0xa0000 0x88000 := walk_sound (bits:=6) 15 _ _ _ _ 0x1ccc0a654cc5c5ccc660317360a488178f1288801c6ce9b070a36546c85c54745c54cc1cccd9719adc65b8c2e2e0785206c3333361e0291e128a82200e360c1806410a071bc78cb8361428f00e820839d08928880a0280 0 (by decide +kernel) 19
private theorem h10 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xd8000 0xa0000 0x80000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h11
  · intro e0 bit; exact h12
  · intro e0 e1 bit; exact h13
private theorem h14 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xc0000 0xb4000 0x80000 := walk_sound (bits:=6) 13 _ _ _ _ 0x3838070703605de8bbd05acc3c01c32d0306cd8d86cd8d830a0614001c1c330701c0cc441c0e0d9b1b07360038ddf060d830701cccb81c5cd97070250cc3c4a07a5c3303336140d8746c280cc1c0b404020181830a005c1c03806c7b101c0700e00e00d9b0783619806c1b7038306c391060183910170703c1c0e19b115017170380f0701c094790c0726c723936360a830181e1e198f00c4541e0f46d48e9d07a00 0 (by decide +kernel) 19
private theorem h16 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xcc000 0xa0000 0x90000 := walk_sound (bits:=6) 14 _ _ _ _ 0x39985c0e9d315b070d974a0702b0b8b2e15ab36566c0b82d2eb456ac1959b0017070383817662e5ca9705cb952e02e19b12a171519b11100d9b08832206440e0666cb8b86c88b805d98ad48e8b85c330654e82e330654e800cc3117220360644b803c07458d958d85ab1b0159b2b3600 0 (by decide +kernel) 19
private theorem h17 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xc0000 0xaa000 0x90000 := walk_sound (bits:=6) 13 _ _ _ _ 0x38782e06609b60e3a089b11360491010e803060c366d586c6c0045cb88801c1c044256b32d8b973b6c0106c6d081000e665ccc397009b60e0d849b0100 0 (by decide +kernel) 19
private theorem h18 : ¬Fits (Miss 19 rules) 19 0x7ffe0 0xc0000 0xa0000 0x99000 := walk_sound (bits:=6) 14 _ _ _ _ 0x380d9f0032e2e062e3e36b60ed9f00c7c007070cc0d830e06cd801c1c1b330e0e007252e4c74c498b9301c0d9107018332e666c997001c0 0 (by decide +kernel) 19
private theorem h15 : ¬Fits (Miss 19 rules) 19 0x7fff0 0xc0000 0xa0000 0x90000 := by
  apply split (p:=4) (by decide)
  · intro bit; exact h16
  · intro e0 bit; exact h17
  · intro e0 e1 bit; exact h18
private theorem h9 : ¬Fits (Miss 19 rules) 19 0x7fff8 0xc0000 0xa0000 0x80000 := by
  apply split (p:=3) (by decide)
  · intro bit; exact h10
  · intro e0 bit; exact h14
  · intro e0 e1 bit; exact h15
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
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part0Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [7,14,21,28,35,42,1,12,2,27]
private def s0 : St := ⟨u0,u161,u162,u163⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u161 u162 u163 := h0
end Chunk247Part0Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked0 : ¬Possible u0 u161 u162 u163 := Chunk247Part0Cap3200.result
theorem ans0 : ¬Possible (outside 13 247) (spread 19 13 0x80240) (spread 19 13 0x82140) (spread 19 13 0x83600) := checked0
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part1Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [6,12,18,24,30,36,42,48,54,60,66,72]
private def s0 : St := ⟨u0,u164,u165,u166⟩
private def s1 : St := child s0 6 0
private theorem h1 : Dead s1 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 6 1
private def s3 : St := child s2 12 0
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 12 1
private theorem h4 : Dead s4 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 12 2
private theorem h5 : Dead s5 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 6 2
private def s7 : St := child s6 12 0
private theorem h7 : Dead s7 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 12 1
private theorem h8 : Dead s8 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 12 2
private theorem h9 : Dead s9 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u164 u165 u166 := h0
end Chunk247Part1Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked1 : ¬Possible u0 u164 u165 u166 := Chunk247Part1Cap3200.result
theorem ans1 : ¬Possible (outside 13 247) (spread 19 13 0x80044) (spread 19 13 0x80170) (spread 19 13 0x81040) := checked1
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part2Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,14,27,25]
private def s0 : St := ⟨u0,u167,u168,u169⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private def s3 : St := child s2 2 0
private theorem h3 : Dead s3 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 2 1
private theorem h4 : Dead s4 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 2 2
private theorem h5 : Dead s5 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 1 2
private theorem h6 : Dead s6 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u167 u168 u169 := h0
end Chunk247Part2Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked2 : ¬Possible u0 u167 u168 u169 := Chunk247Part2Cap3200.result
theorem ans2 : ¬Possible (outside 13 247) (spread 19 13 0x80202) (spread 19 13 0x80400) (spread 19 13 0xc0e30) := checked2
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part3Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81,90,99,108]
private def s0 : St := ⟨u0,u23,u23,u170⟩
private def s1 : St := child s0 9 0
private def s2 : St := child s1 18 0
private theorem h2 : Dead s2 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 18 1
private theorem h3 : Dead s3 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 18 2
private theorem h4 : Dead s4 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 9 2
private theorem h5 : Dead s5 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 9 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u23 u23 u170 := h0
end Chunk247Part3Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked3 : ¬Possible u0 u23 u23 u170 := Chunk247Part3Cap3200.result
theorem ans3 : ¬Possible (outside 13 247) (spread 19 13 0x80200) (spread 19 13 0x80200) (spread 19 13 0xc0600) := checked3
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part4Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [9,18,27,36,45,54,63,72,81,90,99,108]
private def s0 : St := ⟨u0,u171,u172,u173⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u171 u172 u173 := h0
end Chunk247Part4Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked4 : ¬Possible u0 u171 u172 u173 := Chunk247Part4Cap3200.result
theorem ans4 : ¬Possible (outside 13 247) (spread 19 13 0xc3000) (spread 19 13 0x90b5a) (spread 19 13 0xaa55a) := checked4
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked5 : ¬Possible u0 0x80000020000000000000000000000400000000000000020000000000000000 0x80000000010000000000000000800000000100000040020010008004002000 0x80040000000008004002001000000000200100080000000010008004000000 := Z247Aux.sound 20 _ _ _ _ [5,10,15,20,25,30,1,14] (by decide +kernel)
theorem ans5 : ¬Possible (outside 13 247) (spread 19 13 0xa0420) (spread 19 13 0x9097e) (spread 19 13 0xcf39c) := checked5
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part6Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [11,22,33,44,55,66]
private def s0 : St := ⟨u0,u174,u175,u176⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u174 u175 u176 := h0
end Chunk247Part6Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked6 : ¬Possible u0 u174 u175 u176 := Chunk247Part6Cap3200.result
theorem ans6 : ¬Possible (outside 13 247) (spread 19 13 0x84800) (spread 19 13 0x8937e) (spread 19 13 0x90d96) := checked6
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part7Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [9,18,27,36,45,54,1,14,12,2,25]
private def s0 : St := ⟨u0,u24,u177,u178⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u24 u177 u178 := h0
end Chunk247Part7Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked7 : ¬Possible u0 u24 u177 u178 := Chunk247Part7Cap3200.result
theorem ans7 : ¬Possible (outside 13 247) (spread 19 13 0x80220) (spread 19 13 0x80420) (spread 19 13 0x80f80) := checked7
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part8Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,u179,u180,u181⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 2 2
private def s4 : St := child s3 4 0
private theorem h4 : Dead s4 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 4 1
private theorem h5 : Dead s5 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 4 2
private theorem h6 : Dead s6 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u179 u180 u181 := h0
end Chunk247Part8Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked8 : ¬Possible u0 u179 u180 u181 := Chunk247Part8Cap3200.result
theorem ans8 : ¬Possible (outside 13 247) (spread 19 13 0x80104) (spread 19 13 0x80814) (spread 19 13 0x88448) := checked8
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part9Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [11,22,33,44,55,66]
private def s0 : St := ⟨u0,u182,u183,u184⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u182 u183 u184 := h0
end Chunk247Part9Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked9 : ¬Possible u0 u182 u183 u184 := Chunk247Part9Cap3200.result
theorem ans9 : ¬Possible (outside 13 247) (spread 19 13 0x80800) (spread 19 13 0x9136e) (spread 19 13 0xc6e7e) := checked9
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part10Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u185,u186,u187⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private def s4 : St := child s3 2 0
private theorem h4 : Dead s4 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s5 : St := child s3 2 1
private theorem h5 : Dead s5 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s6 : St := child s3 2 2
private theorem h6 : Dead s6 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u185 u186 u187 := h0
end Chunk247Part10Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked10 : ¬Possible u0 u185 u186 u187 := Chunk247Part10Cap3200.result
theorem ans10 : ¬Possible (outside 13 247) (spread 19 13 0x80022) (spread 19 13 0x84002) (spread 19 13 0xc8060) := checked10
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part11Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60,1,14]
private def s0 : St := ⟨u0,u188,u25,u24⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private def s3 : St := child s2 10 0
private theorem h3 : Dead s3 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 10 1
private theorem h4 : Dead s4 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 10 2
private theorem h5 : Dead s5 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 5 2
private def s7 : St := child s6 10 0
private theorem h7 : Dead s7 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 10 1
private theorem h8 : Dead s8 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 10 2
private theorem h9 : Dead s9 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h6 : Dead s6 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun _ => h9
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h6
theorem result : ¬Possible u0 u188 u25 u24 := h0
end Chunk247Part11Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked11 : ¬Possible u0 u188 u25 u24 := Chunk247Part11Cap3200.result
theorem ans11 : ¬Possible (outside 13 247) (spread 19 13 0x80030) (spread 19 13 0x80120) (spread 19 13 0x80220) := checked11
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part12Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [9,18,27,36,45,54]
private def s0 : St := ⟨u0,u189,u190,u31⟩
private def s1 : St := child s0 9 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 9 1
private theorem h2 : Dead s2 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 9 2
private theorem h3 : Dead s3 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u189 u190 u31 := h0
end Chunk247Part12Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked12 : ¬Possible u0 u189 u190 u31 := Chunk247Part12Cap3200.result
theorem ans12 : ¬Possible (outside 13 247) (spread 19 13 0x8222a) (spread 19 13 0x844e2) (spread 19 13 0xdd800) := checked12
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part13Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,u191,u192,u193⟩
private def s1 : St := child s0 2 0
private def s2 : St := child s1 4 0
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 4 1
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 4 2
private theorem h4 : Dead s4 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 2 1
private theorem h5 : Dead s5 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s6 : St := child s0 2 2
private theorem h6 : Dead s6 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h6
theorem result : ¬Possible u0 u191 u192 u193 := h0
end Chunk247Part13Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked13 : ¬Possible u0 u191 u192 u193 := Chunk247Part13Cap3200.result
theorem ans13 : ¬Possible (outside 13 247) (spread 19 13 0x80040) (spread 19 13 0x80110) (spread 19 13 0x80450) := checked13
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part14Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u26,u194,u195⟩
private def s1 : St := child s0 1 0
private def s2 : St := child s1 2 0
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 2 1
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 2 2
private theorem h4 : Dead s4 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 1 1
private def s6 : St := child s5 2 0
private theorem h6 : Dead s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 2 1
private theorem h7 : Dead s7 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s8 : St := child s5 2 2
private theorem h8 : Dead s8 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h5 : Dead s5 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun _ => h8
private def s9 : St := child s0 1 2
private theorem h9 : Dead s9 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h5
  · exact fun _ => h9
theorem result : ¬Possible u0 u26 u194 u195 := h0
end Chunk247Part14Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked14 : ¬Possible u0 u26 u194 u195 := Chunk247Part14Cap3200.result
theorem ans14 : ¬Possible (outside 13 247) (spread 19 13 0x80010) (spread 19 13 0x80054) (spread 19 13 0x8008a) := checked14
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part15Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [11,22,33,44,55,66,1,14,12,2,27]
private def s0 : St := ⟨u0,u196,u197,u198⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u196 u197 u198 := h0
end Chunk247Part15Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked15 : ¬Possible u0 u196 u197 u198 := Chunk247Part15Cap3200.result
theorem ans15 : ¬Possible (outside 13 247) (spread 19 13 0x80180) (spread 19 13 0x8104c) (spread 19 13 0x9dc80) := checked15
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked16 : ¬Possible u0 0x80000000000000000000000000000000000100080040000010008000000000 0x80000000000000000002001000000000000000000040000010008004000000 0x80000020000008004002001000000400000100000000000000000000000000 := Z247Aux.sound 29 _ _ _ _ [7,14,21,28,35,42,1,12] (by decide +kernel)
theorem ans16 : ¬Possible (outside 13 247) (spread 19 13 0x801d8) (spread 19 13 0x8305c) (spread 19 13 0xaf500) := checked16
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked17 : ¬Possible u0 0x80000000010000000000000000800000200100000040000010000000002000 0x80040020010000000002001000800400000000000000000000000000000000 0x80000000000008000000000000000400000100000040020010008000002000 := Z247Aux.sound 22 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans17 : ¬Possible (outside 13 247) (spread 19 13 0x90b52) (spread 19 13 0xf3c00) (spread 19 13 0x8857a) := checked17
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part18Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20,22]
private def s0 : St := ⟨u0,u199,u27,u27⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private theorem h0 : Dead s0 := by
  apply splitAt (p:=2) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 2 2 ≠ true)=true)) h)
theorem result : ¬Possible u0 u199 u27 u27 := h0
end Chunk247Part18Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked18 : ¬Possible u0 u199 u27 u27 := Chunk247Part18Cap3200.result
theorem ans18 : ¬Possible (outside 13 247) (spread 19 13 0x80314) (spread 19 13 0x80c00) (spread 19 13 0x80c00) := checked18
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked19 : ¬Possible u0 0x80000000000000004000001000000400000100080040020010008000002000 u32 u5 := Z247Aux.sound 31 _ _ _ _ [9,18,27,36,45,54,1,14] (by decide +kernel)
theorem ans19 : ¬Possible (outside 13 247) (spread 19 13 0x855fa) (spread 19 13 0x8aaae) (spread 19 13 0xfe000) := checked19
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part20Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [4,8,12,16,20,24,28,32,36,40,44,48]
private def s0 : St := ⟨u0,u200,u201,u202⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u200 u201 u202 := h0
end Chunk247Part20Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked20 : ¬Possible u0 u200 u201 u202 := Chunk247Part20Cap3200.result
theorem ans20 : ¬Possible (outside 13 247) (spread 19 13 0x80a22) (spread 19 13 0xc9200) (spread 19 13 0x8453a) := checked20
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part21Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u203,u204,u205⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u203 u204 u205 := h0
end Chunk247Part21Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked21 : ¬Possible u0 u203 u204 u205 := Chunk247Part21Cap3200.result
theorem ans21 : ¬Possible (outside 13 247) (spread 19 13 0x80508) (spread 19 13 0x81300) (spread 19 13 0x9080a) := checked21
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part22Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [2,4,6,8,10,12,14,16,18,20]
private def s0 : St := ⟨u0,u206,u207,u208⟩
private def s1 : St := child s0 2 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 2 1
private def s3 : St := child s2 4 0
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s4 : St := child s2 4 1
private theorem h4 : Dead s4 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s5 : St := child s2 4 2
private theorem h5 : Dead s5 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h2 : Dead s2 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h4
  · exact fun _ => h5
private def s6 : St := child s0 2 2
private def s7 : St := child s6 4 0
private theorem h7 : Dead s7 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 4 1
private theorem h8 : Dead s8 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s9 : St := child s6 4 2
private theorem h9 : Dead s9 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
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
theorem result : ¬Possible u0 u206 u207 u208 := h0
end Chunk247Part22Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked22 : ¬Possible u0 u206 u207 u208 := Chunk247Part22Cap3200.result
theorem ans22 : ¬Possible (outside 13 247) (spread 19 13 0x800c4) (spread 19 13 0x801c0) (spread 19 13 0x80204) := checked22
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked23 : ¬Possible u0 0x80000000000000000000000000800000200000080000000000000000002000 0x80000000000000000000001000000400000100000040000000008000002000 0x80040000010008000002001000000400200000000000000000000000000000 := Z247Aux.sound 20 _ _ _ _ [9,18,27,36,45,54,1,14,12] (by decide +kernel)
theorem ans23 : ¬Possible (outside 13 247) (spread 19 13 0x80a82) (spread 19 13 0x8154a) (spread 19 13 0xdb600) := checked23
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part24Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [4,8,12,16,20,24]
private def s0 : St := ⟨u0,u26,u209,u210⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u26 u209 u210 := h0
end Chunk247Part24Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked24 : ¬Possible u0 u26 u209 u210 := Chunk247Part24Cap3200.result
theorem ans24 : ¬Possible (outside 13 247) (spread 19 13 0x80010) (spread 19 13 0x90112) (spread 19 13 0xc0290) := checked24
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part25Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84]
private def s0 : St := ⟨u0,u28,u28,u211⟩
private def s1 : St := child s0 7 0
private def s2 : St := child s1 14 0
private theorem h2 : Dead s2 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s3 : St := child s1 14 1
private theorem h3 : Dead s3 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s4 : St := child s1 14 2
private theorem h4 : Dead s4 := checked (fuel:=47) (ps:=ps) (by decide +kernel)
private theorem h1 : Dead s1 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h3
  · exact fun _ => h4
private def s5 : St := child s0 7 2
private theorem h5 : Dead s5 := checked (fuel:=52) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 7 1 ≠ true)=true)) h)
  · exact fun _ => h5
theorem result : ¬Possible u0 u28 u28 u211 := h0
end Chunk247Part25Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked25 : ¬Possible u0 u28 u28 u211 := Chunk247Part25Cap3200.result
theorem ans25 : ¬Possible (outside 13 247) (spread 19 13 0x80080) (spread 19 13 0x80080) (spread 19 13 0x85080) := checked25
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part26Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [11,22,33,44,55,66,1,14]
private def s0 : St := ⟨u0,u212,u213,u33⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u212 u213 u33 := h0
end Chunk247Part26Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked26 : ¬Possible u0 u212 u213 u33 := Chunk247Part26Cap3200.result
theorem ans26 : ¬Possible (outside 13 247) (spread 19 13 0x8212e) (spread 19 13 0x9095e) (spread 19 13 0xff000) := checked26
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part27Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u214,u215,u216⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u214 u215 u216 := h0
end Chunk247Part27Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked27 : ¬Possible u0 u214 u215 u216 := Chunk247Part27Cap3200.result
theorem ans27 : ¬Possible (outside 13 247) (spread 19 13 0x91200) (spread 19 13 0x81c30) (spread 19 13 0x881fe) := checked27
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part28Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27]
private def s0 : St := ⟨u0,u217,u218,u219⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u217 u218 u219 := h0
end Chunk247Part28Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked28 : ¬Possible u0 u217 u218 u219 := Chunk247Part28Cap3200.result
theorem ans28 : ¬Possible (outside 13 247) (spread 19 13 0x83078) (spread 19 13 0x86200) (spread 19 13 0x900f8) := checked28
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked29 : ¬Possible u0 0x80000000000000004000000000800400000000080040020010000004002000 0x80000000000008000002000000000000200100000000020010008004002000 u5 := Z247Aux.sound 31 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans29 : ¬Possible (outside 13 247) (spread 19 13 0x84cf6) (spread 19 13 0x8a33e) (spread 19 13 0xfe000) := checked29
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked30 : ¬Possible u0 0x80000000000000000000001000000400000000000000020000008000000000 0x80000000000000004000001000000000000100080000000000000000000000 0x80000020010000000000000000000000200000080040020010000000000000 := Z247Aux.sound 19 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans30 : ¬Possible (outside 13 247) (spread 19 13 0x81428) (spread 19 13 0x85180) (spread 19 13 0xb02f0) := checked30
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked31 : ¬Possible u0 0x80000000000000000002001000000000200100000040020010008004002000 0x80000000000008004000000000800400000000080040020000008004002000 u5 := Z247Aux.sound 29 _ _ _ _ [11,22,33,44,55,66] (by decide +kernel)
theorem ans31 : ¬Possible (outside 13 247) (spread 19 13 0x8337e) (spread 19 13 0x8ccee) (spread 19 13 0xfe000) := checked31
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked32 : ¬Possible u0 0x80000000000000000002000000800000200000080000020000008000002000 0x80000000000000000000001000000400000100000040000010008000002000 0x80040000010008004002000000800400000000000000000000000000000000 := Z247Aux.sound 23 _ _ _ _ [7,14,21,28,35,42] (by decide +kernel)
theorem ans32 : ¬Possible (outside 13 247) (spread 19 13 0x82aaa) (spread 19 13 0x8155a) (spread 19 13 0xdec00) := checked32
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part33Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [4,8,12,16,20,24,1,14]
private def s0 : St := ⟨u0,u25,u220,u221⟩
private def s1 : St := child s0 4 0
private theorem h1 : Dead s1 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 4 1
private theorem h2 : Dead s2 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 4 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=4) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u25 u220 u221 := h0
end Chunk247Part33Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked33 : ¬Possible u0 u25 u220 u221 := Chunk247Part33Cap3200.result
theorem ans33 : ¬Possible (outside 13 247) (spread 19 13 0x80120) (spread 19 13 0x8025a) (spread 19 13 0x8c060) := checked33
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked34 : ¬Possible u0 u34 0x80000020000008000002000000000000000000000000000000000000000000 0x80040000010008000000000000800400200100080040020010008004002000 := Z247Aux.sound 23 _ _ _ _ [11,22,33,44,55,66,1,14] (by decide +kernel)
theorem ans34 : ¬Possible (outside 13 247) (spread 19 13 0x873de) (spread 19 13 0xaa000) (spread 19 13 0xd8ffe) := checked34
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked35 : ¬Possible u0 0x80000000000000004002001000000400000100080040020010008004002000 0x80000000000008000000000000800000200000080040020000008004002000 u5 := Z247Aux.sound 28 _ _ _ _ [11,22,33,44,55,66,1,14,12] (by decide +kernel)
theorem ans35 : ¬Possible (outside 13 247) (spread 19 13 0x875fe) (spread 19 13 0x88aee) (spread 19 13 0xfe000) := checked35
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked36 : ¬Possible u0 u31 0x80000000000000004002001000000400000100080040020010008004002000 0x80000020000000000000000000800000200000080040020010008000002000 := Z247Aux.sound 25 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans36 : ¬Possible (outside 13 247) (spread 19 13 0xdd800) (spread 19 13 0x875fe) (spread 19 13 0xa0afa) := checked36
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked37 : ¬Possible u0 0x80000000000000004000001000800000200000080040000010000004002000 0x80000000000000000002000000000400000100080000020010000004002000 0x80040020010008004002001000800400200000000000000000000000000000 := Z247Aux.sound 21 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans37 : ¬Possible (outside 13 247) (spread 19 13 0x85ad6) (spread 19 13 0x825b6) (spread 19 13 0xffe00) := checked37
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part38Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60]
private def s0 : St := ⟨u0,u222,u223,u224⟩
private def s1 : St := child s0 5 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 5 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 5 2
private theorem h3 : Dead s3 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u222 u223 u224 := h0
end Chunk247Part38Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked38 : ¬Possible u0 u222 u223 u224 := Chunk247Part38Cap3200.result
theorem ans38 : ¬Possible (outside 13 247) (spread 19 13 0x9937e) (spread 19 13 0xf1800) (spread 19 13 0x824be) := checked38
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked39 : ¬Possible u0 u35 0x80000000000008000002000000800000200000080000020000008000002000 u5 := Z247Aux.sound 31 _ _ _ _ [9,18,27,36,45,54,1,14] (by decide +kernel)
theorem ans39 : ¬Possible (outside 13 247) (spread 19 13 0x855fe) (spread 19 13 0x8aaaa) (spread 19 13 0xfe000) := checked39
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part40Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [11,22,33,44,55,66,1,14,12,2,27]
private def s0 : St := ⟨u0,u32,u225,u6⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u32 u225 u6 := h0
end Chunk247Part40Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked40 : ¬Possible u0 u32 u225 u6 := Chunk247Part40Cap3200.result
theorem ans40 : ¬Possible (outside 13 247) (spread 19 13 0x8aaae) (spread 19 13 0xa55fe) (spread 19 13 0xd8000) := checked40
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part41Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [11,22,33,44,55,66,77,88,99,110,121,132,1,14,12,2,27]
private def s0 : St := ⟨u0,u226,u227,u6⟩
private def s1 : St := child s0 11 0
private theorem h1 : Dead s1 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 11 1
private theorem h2 : Dead s2 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 11 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=11) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u226 u227 u6 := h0
end Chunk247Part41Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked41 : ¬Possible u0 u226 u227 u6 := Chunk247Part41Cap3200.result
theorem ans41 : ¬Possible (outside 13 247) (spread 19 13 0x8d5fe) (spread 19 13 0xa2abe) (spread 19 13 0xd8000) := checked41
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part42Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [8,16,24,32,40,48,56,64,72]
private def s0 : St := ⟨u0,u228,u229,u230⟩
private def s1 : St := child s0 8 0
private theorem h1 : Dead s1 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 8 1
private theorem h2 : Dead s2 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 8 2
private theorem h3 : Dead s3 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=8) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u228 u229 u230 := h0
end Chunk247Part42Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked42 : ¬Possible u0 u228 u229 u230 := Chunk247Part42Cap3200.result
theorem ans42 : ¬Possible (outside 13 247) (spread 19 13 0x8b37e) (spread 19 13 0x94dfe) (spread 19 13 0xf0000) := checked42
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked43 : ¬Possible u0 0x80000000000000004002000000000400000100080000020010008004002000 0x80040020010000000000000000800400200100000000000000000000000000 0x80000000010008000000001000000000200000000040020000008004000000 := Z247Aux.sound 16 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans43 : ¬Possible (outside 13 247) (spread 19 13 0x865be) (spread 19 13 0xf0f00) (spread 19 13 0x9926c) := checked43
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part44Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := []
private def s0 : St := ⟨u0,u231,u232,u233⟩
private def s1 : St := child s0 1 0
private theorem h1 : Dead s1 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 1 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 1 2
private theorem h3 : Dead s3 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=1) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u231 u232 u233 := h0
end Chunk247Part44Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked44 : ¬Possible u0 u231 u232 u233 := Chunk247Part44Cap3200.result
theorem ans44 : ¬Possible (outside 13 247) (spread 19 13 0x80006) (spread 19 13 0x8208a) (spread 19 13 0x85088) := checked44
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part45Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30]
private def s0 : St := ⟨u0,u234,u235,u236⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u234 u235 u236 := h0
end Chunk247Part45Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked45 : ¬Possible u0 u234 u235 u236 := Chunk247Part45Cap3200.result
theorem ans45 : ¬Possible (outside 13 247) (spread 19 13 0x80418) (spread 19 13 0x90048) (spread 19 13 0xa0008) := checked45
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part46Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84]
private def s0 : St := ⟨u0,u35,u237,u6⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u35 u237 u6 := h0
end Chunk247Part46Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked46 : ¬Possible u0 u35 u237 u6 := Chunk247Part46Cap3200.result
theorem ans46 : ¬Possible (outside 13 247) (spread 19 13 0x855fe) (spread 19 13 0xaaaaa) (spread 19 13 0xd8000) := checked46
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part47Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [3,6,9,12,15,18,21,24,27]
private def s0 : St := ⟨u0,u238,u239,u240⟩
private def s1 : St := child s0 3 0
private theorem h1 : Dead s1 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 3 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 3 2
private theorem h3 : Dead s3 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u238 u239 u240 := h0
end Chunk247Part47Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked47 : ¬Possible u0 u238 u239 u240 := Chunk247Part47Cap3200.result
theorem ans47 : ¬Possible (outside 13 247) (spread 19 13 0x80840) (spread 19 13 0x8220c) (spread 19 13 0xa007c) := checked47
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked48 : ¬Possible u0 0x80000000000000000000001000000000200100000040020000008004002000 0x80000000010000000000000000800000000100000040000010008000000000 0x80040020010000000000000000000400200100080000000000000000000000 := Z247Aux.sound 18 _ _ _ _ [9,18,27,36,45,54] (by decide +kernel)
theorem ans48 : ¬Possible (outside 13 247) (spread 19 13 0x8136e) (spread 19 13 0x90958) (spread 19 13 0xf0780) := checked48
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked49 : ¬Possible u0 0x80000000000000000000000000000400000100000040000010008004002000 0x80000000000000004000000000000400000100080040020000008004000000 0x80000000000008000002000000000000200000000000020000008000002000 := Z247Aux.sound 16 _ _ _ _ [3,6,9,12,15,18] (by decide +kernel)
theorem ans49 : ¬Possible (outside 13 247) (spread 19 13 0x8055e) (spread 19 13 0x845ec) (spread 19 13 0x8a22a) := checked49
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked50 : ¬Possible u0 0x80000000000000004000001000000000200000080040000010008004002000 0x80000000010000000002000000000400000100080000020010000004002000 u33 := Z247Aux.sound 28 _ _ _ _ [7,14,21,28,35,42,49,56] (by decide +kernel)
theorem ans50 : ¬Possible (outside 13 247) (spread 19 13 0x852de) (spread 19 13 0x925b6) (spread 19 13 0xff000) := checked50
end Palette247
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Chunk247Part51Cap3200
open Z247Aux Z247AuxP Z247Axis Z247Sum
private def ps : List Nat := [7,14,21,28,35,42,49,56,63]
private def s0 : St := ⟨u0,u241,u34,u5⟩
private def s1 : St := child s0 7 0
private theorem h1 : Dead s1 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s2 : St := child s0 7 1
private theorem h2 : Dead s2 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s3 : St := child s0 7 2
private theorem h3 : Dead s3 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h0 : Dead s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun _ => h2
  · exact fun _ => h3
theorem result : ¬Possible u0 u241 u34 u5 := h0
end Chunk247Part51Cap3200
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked51 : ¬Possible u0 u241 u34 u5 := Chunk247Part51Cap3200.result
theorem ans51 : ¬Possible (outside 13 247) (spread 19 13 0x80cec) (spread 19 13 0x873de) (spread 19 13 0xfe000) := checked51
end Palette247
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Palette247
open Z247Aux Z247KPalette
private theorem checked52 : ¬Possible u0 0x80000000000000000002000000800000200000000000020010008000002000 0x80000000000008004000000000000400000100080040020010008004002000 u5 := Z247Aux.sound 28 _ _ _ _ [11,22,33,44,55,66,1,14,12] (by decide +kernel)
theorem ans52 : ¬Possible (outside 13 247) (spread 19 13 0x82a3a) (spread 19 13 0x8c5fe) (spread 19 13 0xfe000) := checked52
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group0 : List Rule := [Rule.mk 0x80240 0x82140 0x83600,Rule.mk 0x80044 0x80170 0x81040,Rule.mk 0x80202 0x80400 0xc0e30,Rule.mk 0x80200 0x80200 0xc0600,Rule.mk 0xc3000 0x90b5a 0xaa55a,Rule.mk 0xa0420 0x9097e 0xcf39c,Rule.mk 0x84800 0x8937e 0x90d96,Rule.mk 0x80220 0x80420 0x80f80]
theorem group0_ok (r : Rule) (h : r ∈ group0) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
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
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group8 : List Rule := [Rule.mk 0x80104 0x80814 0x88448,Rule.mk 0x80800 0x9136e 0xc6e7e,Rule.mk 0x80022 0x84002 0xc8060,Rule.mk 0x80030 0x80120 0x80220,Rule.mk 0x8222a 0x844e2 0xdd800,Rule.mk 0x80040 0x80110 0x80450,Rule.mk 0x80010 0x80054 0x8008a,Rule.mk 0x80180 0x8104c 0x9dc80]
theorem group8_ok (r : Rule) (h : r ∈ group8) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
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
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group16 : List Rule := [Rule.mk 0x801d8 0x8305c 0xaf500,Rule.mk 0x90b52 0xf3c00 0x8857a,Rule.mk 0x80314 0x80c00 0x80c00,Rule.mk 0x855fa 0x8aaae 0xfe000,Rule.mk 0x80a22 0xc9200 0x8453a,Rule.mk 0x80508 0x81300 0x9080a,Rule.mk 0x800c4 0x801c0 0x80204,Rule.mk 0x80a82 0x8154a 0xdb600]
theorem group16_ok (r : Rule) (h : r ∈ group16) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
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
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group24 : List Rule := [Rule.mk 0x80010 0x90112 0xc0290,Rule.mk 0x80080 0x80080 0x85080,Rule.mk 0x8212e 0x9095e 0xff000,Rule.mk 0x91200 0x81c30 0x881fe,Rule.mk 0x83078 0x86200 0x900f8,Rule.mk 0x84cf6 0x8a33e 0xfe000,Rule.mk 0x81428 0x85180 0xb02f0,Rule.mk 0x8337e 0x8ccee 0xfe000]
theorem group24_ok (r : Rule) (h : r ∈ group24) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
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
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group32 : List Rule := [Rule.mk 0x82aaa 0x8155a 0xdec00,Rule.mk 0x80120 0x8025a 0x8c060,Rule.mk 0x873de 0xaa000 0xd8ffe,Rule.mk 0x875fe 0x88aee 0xfe000,Rule.mk 0xdd800 0x875fe 0xa0afa,Rule.mk 0x85ad6 0x825b6 0xffe00,Rule.mk 0x9937e 0xf1800 0x824be,Rule.mk 0x855fe 0x8aaaa 0xfe000]
theorem group32_ok (r : Rule) (h : r ∈ group32) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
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
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group40 : List Rule := [Rule.mk 0x8aaae 0xa55fe 0xd8000,Rule.mk 0x8d5fe 0xa2abe 0xd8000,Rule.mk 0x8b37e 0x94dfe 0xf0000,Rule.mk 0x865be 0xf0f00 0x9926c,Rule.mk 0x80006 0x8208a 0x85088,Rule.mk 0x80418 0x90048 0xa0008,Rule.mk 0x855fe 0xaaaaa 0xd8000,Rule.mk 0x80840 0x8220c 0xa007c]
theorem group40_ok (r : Rule) (h : r ∈ group40) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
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
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
def group48 : List Rule := [Rule.mk 0x8136e 0x90958 0xf0780,Rule.mk 0x8055e 0x845ec 0x8a22a,Rule.mk 0x852de 0x925b6 0xff000,Rule.mk 0x80cec 0x873de 0xfe000,Rule.mk 0x82a3a 0x8c5fe 0xfe000]
theorem group48_ok (r : Rule) (h : r ∈ group48) : ¬Possible (outside 13 247) (spread 19 13 r.a) (spread 19 13 r.b) (spread 19 13 r.c) := by
  simp only [group48,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ans48
  · exact ans49
  · exact ans50
  · exact ans51
  · exact ans52
end Palette247
set_option maxRecDepth 40000
namespace Palette247
open Z247Aux Z247KPalette
theorem result : ¬TargetSums.Avoidable 247 3 := by
  apply reduce (q:=19) (d:=13) (lim:=247) (by decide) coverage
  intro r hr
  change r ∈ (group0 ++ group8 ++ group16 ++ group24 ++ group32 ++ group40 ++ group48) at hr
  simp only [List.mem_append, or_assoc] at hr
  rcases hr with h|h|h|h|h|h|h
  · exact group0_ok r h
  · exact group8_ok r h
  · exact group16_ok r h
  · exact group24_ok r h
  · exact group32_ok r h
  · exact group40_ok r h
  · exact group48_ok r h
end Palette247

theorem TargetSums.composite_247 : TargetSums.composite_247.Statement := Palette247.result
