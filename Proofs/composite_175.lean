import TargetSums.Statements

namespace KS175
abbrev Mask := Nat

def clear (left p : Nat) := left ^^^ (left &&& 2^p)

private theorem clear_at (left p i : Nat) :
    (clear left p).testBit i = (left.testBit i && decide (i ≠ p)) := by
  simp only [clear, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases same : i = p <;> simp_all <;> cases left.testBit i <;> simp_all <;> omega

def Supply (n : Nat) (f : Nat → Fin 3) (k : Fin 3) (left mask : Nat) : Prop :=
  ∀ s, mask.testBit s = true → ∃ xs : List Nat,
    xs.Nodup ∧ xs.sum+s=n ∧ ∀ v ∈ xs, 0<v ∧ v<n ∧ f v=k ∧ left.testBit v=false

def Fits (n left a b c : Nat) : Prop :=
  (∀ x, left.testBit x=true → 0<x ∧ x<n) ∧
  ∃ (f : Nat → Fin 3) (i j k : Fin 3), (∀ z, z=i ∨ z=j ∨ z=k) ∧
    ¬TargetSums.Represented n f ∧ Supply n f i left a ∧ Supply n f j left b ∧ Supply n f k left c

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

theorem conflict {n left a b c : Nat} (dead : left &&& a &&& b &&& c ≠ 0) : ¬Fits n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,ha,hb,hc⟩
  obtain ⟨p,hp⟩ := Nat.exists_testBit_of_ne_zero dead
  simp only [Nat.testBit_and,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hl,aa⟩,bb⟩,cc⟩ := hp
  obtain ⟨pos,lt⟩:=bounds p hl
  rcases all (f p) with first | second | third
  · exact no (deny ha hl pos lt first aa)
  · exact no (deny hb hl pos lt second bb)
  · exact no (deny hc hl pos lt third cc)

theorem branch {n left a b c p} (mem : left.testBit p=true)
    (h₁ : a.testBit p=false → ¬Fits n (clear left p) (a ||| (a >>> p)) b c)
    (h₂ : b.testBit p=false → ¬Fits n (clear left p) a (b ||| (b >>> p)) c)
    (h₃ : c.testBit p=false → ¬Fits n (clear left p) a b (c ||| (c >>> p))) :
    ¬Fits n left a b c := by
  rintro ⟨bounds,f,i,j,k,all,no,ha,hb,hc⟩
  obtain ⟨pos,lt⟩:=bounds p mem
  have smaller : ∀ x, (clear left p).testBit x=true → 0<x ∧ x<n := by
    intro x hx; rw [clear_at,Bool.and_eq_true] at hx; exact bounds x hx.1
  rcases all (f p) with first | second | third
  · cases e : a.testBit p with
    | true => exact no (deny ha mem pos lt first e)
    | false => exact h₁ e ⟨smaller,f,i,j,k,all,no,update ha mem pos lt first,idle hb p,idle hc p⟩
  · cases e : b.testBit p with
    | true => exact no (deny hb mem pos lt second e)
    | false => exact h₂ e ⟨smaller,f,i,j,k,all,no,idle ha p,update hb mem pos lt second,idle hc p⟩
  · cases e : c.testBit p with
    | true => exact no (deny hc mem pos lt third e)
    | false => exact h₃ e ⟨smaller,f,i,j,k,all,no,idle ha p,idle hb p,update hc mem pos lt third⟩

def domain (n : Nat) := (2^n-1) >>> 1 <<< 1
theorem initial {n} (closed : ¬Fits n (domain n) (2^n) (2^n) (2^n)) : ¬TargetSums.Avoidable n 3 := by
  rintro ⟨f,no⟩
  have supply (color : Fin 3) : Supply n f color (domain n) (2^n) := by
    intro x hx
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hx
    exact ⟨[],by simp,by simp_all,by simp⟩
  apply closed
  refine ⟨?_,f,0,1,2,by decide,no,supply 0,supply 1,supply 2⟩
  intro x h
  simp only [domain,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  omega
end KS175

namespace KS175

private theorem swapAB {n l a b c} : Fits n l a b c → Fits n l b a c := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,j,i,k,fun z => by rcases all z with h|h|h <;> simp_all,no,sb,sa,sc⟩
private theorem swapAC {n l a b c} : Fits n l a b c → Fits n l c b a := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,k,j,i,fun z => by rcases all z with h|h|h <;> simp_all,no,sc,sb,sa⟩
private theorem swapBC {n l a b c} : Fits n l a b c → Fits n l a c b := by
  rintro ⟨bounds,f,i,j,k,all,no,sa,sb,sc⟩
  exact ⟨bounds,f,i,k,j,fun z => by rcases all z with h|h|h <;> simp_all,no,sa,sc,sb⟩

abbrev next (m p : Nat) := m ||| (m >>> p)
def pick (left a b c : Nat) : Nat :=
  let pair := left &&& ((a &&& b) ||| (b &&& c) ||| (a &&& c))
  let one := left &&& (a ||| b ||| c)
  let mask := if pair != 0 then pair else if one != 0 then one else left
  (mask ^^^ (mask-1)).log2

theorem split {n left a b c p} (mem : left.testBit p=true)
    (one : a.testBit p=false → ¬Fits n (clear left p) (next a p) b c)
    (two : b≠a → b.testBit p=false → ¬Fits n (clear left p) a (next b p) c)
    (three : c≠a → c≠b → c.testBit p=false → ¬Fits n (clear left p) a b (next c p)) :
    ¬Fits n left a b c := by
  have second : b.testBit p=false → ¬Fits n (clear left p) a (next b p) c := by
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

end KS175

namespace KS175

def forced (l a b c : Nat) := l &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))
def readPoint (mask tape : Nat) :=
  if mask=0 then (tape % 128, tape >>> 7) else ((mask ^^^ (mask-1)).log2, tape)

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0,_,_,_,_,_ => none
  | depth+1,left,a,b,c,tape =>
    if left &&& a &&& b &&& c != 0 then some tape else
    let slot := readPoint (forced left a b c) tape
    let p := slot.1
    let l := clear left p
    if left.testBit p then
      (if a.testBit p then some slot.2 else walk depth l (next a p) b c slot.2).bind fun u =>
        (if b==a || b.testBit p then some u else walk depth l a (next b p) c u).bind fun v =>
          if c==a || c==b || c.testBit p then some v else walk depth l a b (next c p) v
    else none

private theorem bind_ok {w : Option Nat} {f : Nat → Option Nat} {z}
    (h : w.bind f = some z) : ∃ v, w=some v ∧ f v=some z := by
  cases w with
  | none => contradiction
  | some v => exact ⟨v,rfl,h⟩

theorem walk_sound (depth l a b c tape out : Nat)
    (ok : walk depth l a b c tape=some out) (n : Nat) : ¬Fits n l a b c := by
  induction depth generalizing l a b c tape out with
  | zero => contradiction
  | succ d ih =>
    simp only [walk] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    split at ok
    · obtain ⟨u,au,rest⟩ := bind_ok ok
      obtain ⟨v,bv,cv⟩ := bind_ok rest
      apply split ‹Nat.testBit _ _ = true›
      · intro e
        apply ih
        simpa only [e,Bool.false_eq_true,ite_false] using au
      · intro neq e
        apply ih
        simpa [neq,e] using bv
      · intro neq other e
        apply ih
        simpa [neq,other,e] using cv
    · contradiction
end KS175

namespace KA175
open KS175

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

theorem sound (fuel l a b c : Nat) (ps : List Nat) (ok : closes fuel l a b c ps=true) (n : Nat) : ¬Fits n l a b c := by
  induction fuel generalizing l a b c ps with
  | zero => contradiction
  | succ fuel ih =>
    simp only [closes] at ok
    split at ok
    · apply conflict; intro e; simp [e] at *
    · cases slot : nextSlot l a b c ps with
      | mk p rest =>
        simp only [slot,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨hp,aa⟩,bb⟩,cc⟩ := ok
        apply KS175.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA175

namespace KA175

def priority (n style : Nat) : List Nat :=
  let q := style % 100
  let m := n / q
  let mode := style / 100 - 2
  let last := if mode % 2 = 0 then q / 2 else q - 1
  let base := (List.range last).map (fun i => (i+1)*m)
  base ++ (List.range (n-1)).flatMap (fun j =>
    let i := j+1
    if mode / 2 = 0 then [i,i*m-1,i*m+1]
    else if mode / 2 = 1 then [i,i*q,i*m-1,i*m+1]
    else [i*q,i,i*q+1])

def verified (n style : Nat) := run n (priority n style)

theorem verified_sound {n style : Nat} (h : verified n style = true) : ¬TargetSums.Avoidable n 3 :=
  run_sound n _ h

end KA175
namespace KP175
open KS175 KA175
structure St where
  left : Nat
  a : Nat
  b : Nat
  c : Nat

def start (n : Nat) : St := ⟨domain n,2^n,2^n,2^n⟩
def Dead (n : Nat) (s : St) := ¬Fits n s.left s.a s.b s.c
def child (s : St) (p col : Nat) : St :=
  let l := clear s.left p
  if col=0 then ⟨l,next s.a p,s.b,s.c⟩ else if col=1 then ⟨l,s.a,next s.b p,s.c⟩ else ⟨l,s.a,s.b,next s.c p⟩
def allowed (s : St) (p col : Nat) : Bool :=
  if col=0 then !s.a.testBit p else if col=1 then s.b != s.a && !s.b.testBit p
  else s.c != s.a && s.c != s.b && !s.c.testBit p

theorem splitAt {n p : Nat} {s : St} (mem : s.left.testBit p=true)
    (h0 : allowed s p 0=true → Dead n (child s p 0))
    (h1 : allowed s p 1=true → Dead n (child s p 1))
    (h2 : allowed s p 2=true → Dead n (child s p 2)) : Dead n s := by
  apply KS175.split mem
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

theorem forced_sound {n} (fuel : Nat) (s : St) (h : Dead n (walkForced fuel s)) : Dead n s := by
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

theorem checked {n fuel : Nat} {s : St} {ps : List Nat}
    (ok : closes fuel s.left s.a s.b s.c ps = true) : Dead n s :=
  sound _ _ _ _ _ ps ok n
end KP175
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite175
open KP175 KA175
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,36,1,34,70,71,2,69,105,106,3,104,140,141,4,139,174,6,7,8,9,11]
private def s0 : St := start 175
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private def s3 : St := child s2 15 0
private def s4 : St := child s3 20 0
private def s5 : St := child s4 25 0
private def s6 : St := child s5 30 0
private def s7 : St := child s6 35 0
private theorem h7 : Dead 175 s7 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s8 : St := child s6 35 1
private def b8 : St := walkForced 1 s8
private def s9 : St := child b8 40 0
private def s10 : St := child s9 45 1
private theorem h10 : Dead 175 s10 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s11 : St := child s9 45 2
private theorem h11 : Dead 175 s11 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead 175 s9 := by
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s9 45 0 ≠ true)=true)) h)
  · exact fun _ => h10
  · exact fun _ => h11
private def s12 : St := child b8 40 1
private def b12 : St := walkForced 3 s12
private def s13 : St := child b12 45 0
private theorem h13 : Dead 175 s13 := checked (fuel:=6) (ps:=ps) (by decide +kernel)
private def s14 : St := child b12 45 1
private theorem h14 : Dead 175 s14 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s15 : St := child b12 45 2
private theorem h15 : Dead 175 s15 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h12 : Dead 175 s12 := by
  apply forced_sound 3
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
private def s16 : St := child b8 40 2
private def b16 : St := walkForced 1 s16
private def s17 : St := child b16 45 0
private theorem h17 : Dead 175 s17 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s18 : St := child b16 45 1
private theorem h18 : Dead 175 s18 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s19 : St := child b16 45 2
private theorem h19 : Dead 175 s19 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h16 : Dead 175 s16 := by
  apply forced_sound 1
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h18
  · exact fun _ => h19
private theorem h8 : Dead 175 s8 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h9
  · exact fun _ => h12
  · exact fun _ => h16
private theorem h6 : Dead 175 s6 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h8
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 35 2 ≠ true)=true)) h)
private def s20 : St := child s5 30 1
private def b20 : St := walkForced 1 s20
private def s21 : St := child b20 35 0
private def s22 : St := child s21 40 0
private theorem h22 : Dead 175 s22 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s23 : St := child s21 40 1
private theorem h23 : Dead 175 s23 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s24 : St := child s21 40 2
private theorem h24 : Dead 175 s24 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h21 : Dead 175 s21 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h23
  · exact fun _ => h24
private def s25 : St := child b20 35 1
private theorem h25 : Dead 175 s25 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s26 : St := child b20 35 2
private def b26 : St := walkForced 1 s26
private def s27 : St := child b26 40 0
private theorem h27 : Dead 175 s27 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s28 : St := child b26 40 1
private theorem h28 : Dead 175 s28 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s29 : St := child b26 40 2
private theorem h29 : Dead 175 s29 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h26 : Dead 175 s26 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h28
  · exact fun _ => h29
private theorem h20 : Dead 175 s20 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h25
  · exact fun _ => h26
private theorem h5 : Dead 175 s5 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h20
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 30 2 ≠ true)=true)) h)
private def s30 : St := child s4 25 1
private def b30 : St := walkForced 1 s30
private def s31 : St := child b30 30 0
private def s32 : St := child s31 35 0
private def s33 : St := child s32 40 0
private def s34 : St := child s33 45 1
private theorem h34 : Dead 175 s34 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s35 : St := child s33 45 2
private theorem h35 : Dead 175 s35 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h33 : Dead 175 s33 := by
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s33 45 0 ≠ true)=true)) h)
  · exact fun _ => h34
  · exact fun _ => h35
private def s36 : St := child s32 40 1
private theorem h36 : Dead 175 s36 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s37 : St := child s32 40 2
private theorem h37 : Dead 175 s37 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h32 : Dead 175 s32 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h36
  · exact fun _ => h37
private def s38 : St := child s31 35 1
private def b38 : St := walkForced 2 s38
private def s39 : St := child b38 40 0
private def b39 : St := walkForced 9 s39
private def s40 : St := child b39 45 0
private theorem h40 : Dead 175 s40 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s41 : St := child b39 45 2
private theorem h41 : Dead 175 s41 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h39 : Dead 175 s39 := by
  apply forced_sound 9
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h40
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b39 45 1 ≠ true)=true)) h)
  · exact fun _ => h41
private def s42 : St := child b38 40 1
private theorem h42 : Dead 175 s42 := checked (fuel:=9) (ps:=ps) (by decide +kernel)
private def s43 : St := child b38 40 2
private theorem h43 : Dead 175 s43 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h38 : Dead 175 s38 := by
  apply forced_sound 2
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h39
  · exact fun _ => h42
  · exact fun _ => h43
private def s44 : St := child s31 35 2
private def b44 : St := walkForced 1 s44
private def s45 : St := child b44 40 0
private def s46 : St := child s45 45 0
private theorem h46 : Dead 175 s46 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s47 : St := child s45 45 1
private theorem h47 : Dead 175 s47 := checked (fuel:=5) (ps:=ps) (by decide +kernel)
private def s48 : St := child s45 45 2
private theorem h48 : Dead 175 s48 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h45 : Dead 175 s45 := by
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun _ => h46
  · exact fun _ => h47
  · exact fun _ => h48
private def s49 : St := child b44 40 1
private theorem h49 : Dead 175 s49 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s50 : St := child b44 40 2
private theorem h50 : Dead 175 s50 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h44 : Dead 175 s44 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h45
  · exact fun _ => h49
  · exact fun _ => h50
private theorem h31 : Dead 175 s31 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h38
  · exact fun _ => h44
private def s51 : St := child b30 30 1
private theorem h51 : Dead 175 s51 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s52 : St := child b30 30 2
private theorem h52 : Dead 175 s52 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h30 : Dead 175 s30 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h31
  · exact fun _ => h51
  · exact fun _ => h52
private theorem h4 : Dead 175 s4 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h30
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 25 2 ≠ true)=true)) h)
private def s53 : St := child s3 20 1
private def b53 : St := walkForced 1 s53
private def s54 : St := child b53 25 0
private def s55 : St := child s54 30 0
private def s56 : St := child s55 35 0
private def s57 : St := child s56 40 0
private theorem h57 : Dead 175 s57 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s58 : St := child s56 40 1
private theorem h58 : Dead 175 s58 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s59 : St := child s56 40 2
private theorem h59 : Dead 175 s59 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h56 : Dead 175 s56 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h57
  · exact fun _ => h58
  · exact fun _ => h59
private def s60 : St := child s55 35 1
private theorem h60 : Dead 175 s60 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s61 : St := child s55 35 2
private theorem h61 : Dead 175 s61 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h55 : Dead 175 s55 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h56
  · exact fun _ => h60
  · exact fun _ => h61
private def s62 : St := child s54 30 1
private def b62 : St := walkForced 2 s62
private def s63 : St := child b62 35 0
private def s64 : St := child s63 40 0
private theorem h64 : Dead 175 s64 := checked (fuel:=8) (ps:=ps) (by decide +kernel)
private def s65 : St := child s63 40 1
private theorem h65 : Dead 175 s65 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s66 : St := child s63 40 2
private theorem h66 : Dead 175 s66 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h63 : Dead 175 s63 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h64
  · exact fun _ => h65
  · exact fun _ => h66
private def s67 : St := child b62 35 1
private theorem h67 : Dead 175 s67 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s68 : St := child b62 35 2
private theorem h68 : Dead 175 s68 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private theorem h62 : Dead 175 s62 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h63
  · exact fun _ => h67
  · exact fun _ => h68
private def s69 : St := child s54 30 2
private def b69 : St := walkForced 1 s69
private def s70 : St := child b69 35 0
private def s71 : St := child s70 40 0
private theorem h71 : Dead 175 s71 := checked (fuel:=8) (ps:=ps) (by decide +kernel)
private def s72 : St := child s70 40 1
private theorem h72 : Dead 175 s72 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s73 : St := child s70 40 2
private theorem h73 : Dead 175 s73 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h70 : Dead 175 s70 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h71
  · exact fun _ => h72
  · exact fun _ => h73
private def s74 : St := child b69 35 1
private theorem h74 : Dead 175 s74 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s75 : St := child b69 35 2
private theorem h75 : Dead 175 s75 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h69 : Dead 175 s69 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h70
  · exact fun _ => h74
  · exact fun _ => h75
private theorem h54 : Dead 175 s54 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h55
  · exact fun _ => h62
  · exact fun _ => h69
private def s76 : St := child b53 25 1
private theorem h76 : Dead 175 s76 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s77 : St := child b53 25 2
private def b77 : St := walkForced 1 s77
private def s78 : St := child b77 30 0
private theorem h78 : Dead 175 s78 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s79 : St := child b77 30 1
private theorem h79 : Dead 175 s79 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s80 : St := child b77 30 2
private theorem h80 : Dead 175 s80 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h77 : Dead 175 s77 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h78
  · exact fun _ => h79
  · exact fun _ => h80
private theorem h53 : Dead 175 s53 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h54
  · exact fun _ => h76
  · exact fun _ => h77
private theorem h3 : Dead 175 s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h53
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 20 2 ≠ true)=true)) h)
private def s81 : St := child s2 15 1
private def b81 : St := walkForced 1 s81
private def s82 : St := child b81 20 0
private def s83 : St := child s82 25 0
private def s84 : St := child s83 30 0
private theorem h84 : Dead 175 s84 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s85 : St := child s83 30 1
private theorem h85 : Dead 175 s85 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s86 : St := child s83 30 2
private theorem h86 : Dead 175 s86 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h83 : Dead 175 s83 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h84
  · exact fun _ => h85
  · exact fun _ => h86
private def s87 : St := child s82 25 1
private theorem h87 : Dead 175 s87 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s88 : St := child s82 25 2
private def b88 : St := walkForced 1 s88
private def s89 : St := child b88 30 0
private theorem h89 : Dead 175 s89 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s90 : St := child b88 30 1
private theorem h90 : Dead 175 s90 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s91 : St := child b88 30 2
private theorem h91 : Dead 175 s91 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h88 : Dead 175 s88 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h89
  · exact fun _ => h90
  · exact fun _ => h91
private theorem h82 : Dead 175 s82 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h87
  · exact fun _ => h88
private def s92 : St := child b81 20 1
private def s93 : St := child s92 25 0
private theorem h93 : Dead 175 s93 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s94 : St := child s92 25 1
private theorem h94 : Dead 175 s94 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s95 : St := child s92 25 2
private theorem h95 : Dead 175 s95 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h92 : Dead 175 s92 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h93
  · exact fun _ => h94
  · exact fun _ => h95
private def s96 : St := child b81 20 2
private def s97 : St := child s96 25 0
private theorem h97 : Dead 175 s97 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s98 : St := child s96 25 1
private theorem h98 : Dead 175 s98 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s99 : St := child s96 25 2
private theorem h99 : Dead 175 s99 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h96 : Dead 175 s96 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h97
  · exact fun _ => h98
  · exact fun _ => h99
private theorem h81 : Dead 175 s81 := by
  apply forced_sound 1
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h92
  · exact fun _ => h96
private theorem h2 : Dead 175 s2 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h81
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 15 2 ≠ true)=true)) h)
private def s100 : St := child s1 10 1
private def s101 : St := child s100 15 0
private def s102 : St := child s101 20 0
private def s103 : St := child s102 25 0
private def s104 : St := child s103 30 0
private theorem h104 : Dead 175 s104 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s105 : St := child s103 30 1
private def b105 : St := walkForced 2 s105
private def s106 : St := child b105 35 0
private theorem h106 : Dead 175 s106 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s107 : St := child b105 35 1
private theorem h107 : Dead 175 s107 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private def s108 : St := child b105 35 2
private theorem h108 : Dead 175 s108 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h105 : Dead 175 s105 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h106
  · exact fun _ => h107
  · exact fun _ => h108
private def s109 : St := child s103 30 2
private def b109 : St := walkForced 1 s109
private def s110 : St := child b109 35 0
private def s111 : St := child s110 40 0
private theorem h111 : Dead 175 s111 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s112 : St := child s110 40 1
private theorem h112 : Dead 175 s112 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s113 : St := child s110 40 2
private theorem h113 : Dead 175 s113 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h110 : Dead 175 s110 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h111
  · exact fun _ => h112
  · exact fun _ => h113
private def s114 : St := child b109 35 1
private theorem h114 : Dead 175 s114 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s115 : St := child b109 35 2
private theorem h115 : Dead 175 s115 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private theorem h109 : Dead 175 s109 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h110
  · exact fun _ => h114
  · exact fun _ => h115
private theorem h103 : Dead 175 s103 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h104
  · exact fun _ => h105
  · exact fun _ => h109
private def s116 : St := child s102 25 1
private theorem h116 : Dead 175 s116 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s117 : St := child s102 25 2
private theorem h117 : Dead 175 s117 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h102 : Dead 175 s102 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h103
  · exact fun _ => h116
  · exact fun _ => h117
private def s118 : St := child s101 20 1
private def b118 : St := walkForced 1 s118
private def s119 : St := child b118 25 0
private def b119 : St := walkForced 1 s119
private def s120 : St := child b119 30 0
private def s121 : St := child s120 35 0
private def s122 : St := child s121 40 0
private theorem h122 : Dead 175 s122 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s123 : St := child s121 40 1
private theorem h123 : Dead 175 s123 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s124 : St := child s121 40 2
private theorem h124 : Dead 175 s124 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h121 : Dead 175 s121 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h122
  · exact fun _ => h123
  · exact fun _ => h124
private def s125 : St := child s120 35 1
private theorem h125 : Dead 175 s125 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s126 : St := child s120 35 2
private theorem h126 : Dead 175 s126 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h120 : Dead 175 s120 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h121
  · exact fun _ => h125
  · exact fun _ => h126
private def s127 : St := child b119 30 1
private def b127 : St := walkForced 1 s127
private def s128 : St := child b127 35 0
private def b128 : St := walkForced 2 s128
private def s129 : St := child b128 40 0
private theorem h129 : Dead 175 s129 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s130 : St := child b128 40 1
private theorem h130 : Dead 175 s130 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h128 : Dead 175 s128 := by
  apply forced_sound 2
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h129
  · exact fun _ => h130
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b128 40 2 ≠ true)=true)) h)
private def s131 : St := child b127 35 1
private theorem h131 : Dead 175 s131 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s132 : St := child b127 35 2
private theorem h132 : Dead 175 s132 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h127 : Dead 175 s127 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h128
  · exact fun _ => h131
  · exact fun _ => h132
private theorem h119 : Dead 175 s119 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h120
  · exact fun _ => h127
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b119 30 2 ≠ true)=true)) h)
private def s133 : St := child b118 25 1
private theorem h133 : Dead 175 s133 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s134 : St := child b118 25 2
private theorem h134 : Dead 175 s134 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h118 : Dead 175 s118 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h133
  · exact fun _ => h134
private def s135 : St := child s101 20 2
private def b135 : St := walkForced 1 s135
private def s136 : St := child b135 25 0
private def s137 : St := child s136 30 0
private def s138 : St := child s137 35 0
private theorem h138 : Dead 175 s138 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s139 : St := child s137 35 1
private theorem h139 : Dead 175 s139 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private def s140 : St := child s137 35 2
private theorem h140 : Dead 175 s140 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h137 : Dead 175 s137 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h138
  · exact fun _ => h139
  · exact fun _ => h140
private def s141 : St := child s136 30 1
private def b141 : St := walkForced 2 s141
private def s142 : St := child b141 35 0
private def s143 : St := child s142 40 0
private theorem h143 : Dead 175 s143 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s144 : St := child s142 40 1
private theorem h144 : Dead 175 s144 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h142 : Dead 175 s142 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h143
  · exact fun _ => h144
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s142 40 2 ≠ true)=true)) h)
private def s145 : St := child b141 35 1
private theorem h145 : Dead 175 s145 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s146 : St := child b141 35 2
private theorem h146 : Dead 175 s146 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h141 : Dead 175 s141 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h142
  · exact fun _ => h145
  · exact fun _ => h146
private def s147 : St := child s136 30 2
private def b147 : St := walkForced 1 s147
private def s148 : St := child b147 35 0
private theorem h148 : Dead 175 s148 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s149 : St := child b147 35 1
private theorem h149 : Dead 175 s149 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s150 : St := child b147 35 2
private theorem h150 : Dead 175 s150 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h147 : Dead 175 s147 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h148
  · exact fun _ => h149
  · exact fun _ => h150
private theorem h136 : Dead 175 s136 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h137
  · exact fun _ => h141
  · exact fun _ => h147
private def s151 : St := child b135 25 1
private theorem h151 : Dead 175 s151 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s152 : St := child b135 25 2
private theorem h152 : Dead 175 s152 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h135 : Dead 175 s135 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h136
  · exact fun _ => h151
  · exact fun _ => h152
private theorem h101 : Dead 175 s101 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h102
  · exact fun _ => h118
  · exact fun _ => h135
private def s153 : St := child s100 15 1
private def s154 : St := child s153 20 0
private theorem h154 : Dead 175 s154 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s155 : St := child s153 20 1
private def s156 : St := child s155 25 0
private theorem h156 : Dead 175 s156 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s157 : St := child s155 25 1
private def s158 : St := child s157 30 0
private theorem h158 : Dead 175 s158 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s159 : St := child s157 30 1
private theorem h159 : Dead 175 s159 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s160 : St := child s157 30 2
private theorem h160 : Dead 175 s160 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private theorem h157 : Dead 175 s157 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h158
  · exact fun _ => h159
  · exact fun _ => h160
private def s161 : St := child s155 25 2
private theorem h161 : Dead 175 s161 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h155 : Dead 175 s155 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h156
  · exact fun _ => h157
  · exact fun _ => h161
private def s162 : St := child s153 20 2
private def s163 : St := child s162 25 0
private theorem h163 : Dead 175 s163 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s164 : St := child s162 25 1
private theorem h164 : Dead 175 s164 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s165 : St := child s162 25 2
private theorem h165 : Dead 175 s165 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h162 : Dead 175 s162 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h163
  · exact fun _ => h164
  · exact fun _ => h165
private theorem h153 : Dead 175 s153 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h154
  · exact fun _ => h155
  · exact fun _ => h162
private def s166 : St := child s100 15 2
private def s167 : St := child s166 20 0
private def s168 : St := child s167 25 0
private theorem h168 : Dead 175 s168 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s169 : St := child s167 25 1
private theorem h169 : Dead 175 s169 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s170 : St := child s167 25 2
private theorem h170 : Dead 175 s170 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h167 : Dead 175 s167 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h168
  · exact fun _ => h169
  · exact fun _ => h170
private def s171 : St := child s166 20 1
private def s172 : St := child s171 25 0
private theorem h172 : Dead 175 s172 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s173 : St := child s171 25 1
private theorem h173 : Dead 175 s173 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s174 : St := child s171 25 2
private theorem h174 : Dead 175 s174 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h171 : Dead 175 s171 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h172
  · exact fun _ => h173
  · exact fun _ => h174
private def s175 : St := child s166 20 2
private theorem h175 : Dead 175 s175 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h166 : Dead 175 s166 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h167
  · exact fun _ => h171
  · exact fun _ => h175
private theorem h100 : Dead 175 s100 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h101
  · exact fun _ => h153
  · exact fun _ => h166
private theorem h1 : Dead 175 s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h100
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 10 2 ≠ true)=true)) h)
private theorem h0 : Dead 175 s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 175 3 := KS175.initial h0
end Composite175

theorem TargetSums.composite_175 : TargetSums.composite_175.Statement := Composite175.result
