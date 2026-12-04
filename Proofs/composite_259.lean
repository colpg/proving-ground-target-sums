import TargetSums.Statements

namespace KS259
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
end KS259

namespace KS259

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

end KS259

namespace KS259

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
end KS259

namespace KA259
open KS259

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
        apply KS259.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA259

namespace KA259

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

end KA259
namespace KP259
open KS259 KA259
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
  apply KS259.split mem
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
end KP259
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite259
open KP259 KA259
private def ps : List Nat := [7,14,21,28,35,42,49,56,63,70,77,84,1,6,8,2,12,16,4,3,18,24,32,5,30,40,10,36,48,64,9,54]
private def s0 : St := start 259
private def s1 : St := child s0 7 0
private def s2 : St := child s1 14 0
private def s3 : St := child s2 21 0
private def s4 : St := child s3 28 0
private def s5 : St := child s4 35 0
private def s6 : St := child s5 42 0
private def s7 : St := child s6 49 0
private def s8 : St := child s7 56 0
private def s9 : St := child s8 63 1
private def b9 : St := walkForced 1 s9
private def s10 : St := child b9 70 1
private def b10 : St := walkForced 3 s10
private def s11 : St := child b10 77 1
private theorem h11 : Dead 259 s11 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s12 : St := child b10 77 2
private theorem h12 : Dead 259 s12 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private theorem h10 : Dead 259 s10 := by
  apply forced_sound 3
  apply splitAt (p:=77) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b10 77 0 ≠ true)=true)) h)
  · exact fun _ => h11
  · exact fun _ => h12
private def s13 : St := child b9 70 2
private theorem h13 : Dead 259 s13 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h9 : Dead 259 s9 := by
  apply forced_sound 1
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b9 70 0 ≠ true)=true)) h)
  · exact fun _ => h10
  · exact fun _ => h13
private theorem h8 : Dead 259 s8 := by
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s8 63 0 ≠ true)=true)) h)
  · exact fun _ => h9
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s8 63 2 ≠ true)=true)) h)
private def s14 : St := child s7 56 1
private theorem h14 : Dead 259 s14 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h7 : Dead 259 s7 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h8
  · exact fun _ => h14
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s7 56 2 ≠ true)=true)) h)
private def s15 : St := child s6 49 1
private def b15 : St := walkForced 1 s15
private def s16 : St := child b15 56 0
private theorem h16 : Dead 259 s16 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s17 : St := child b15 56 1
private def b17 : St := walkForced 2 s17
private def s18 : St := child b17 63 0
private theorem h18 : Dead 259 s18 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private def s19 : St := child b17 63 1
private theorem h19 : Dead 259 s19 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s20 : St := child b17 63 2
private def b20 : St := walkForced 1 s20
private def s21 : St := child b20 70 0
private theorem h21 : Dead 259 s21 := checked (fuel:=7) (ps:=ps) (by decide +kernel)
private def s22 : St := child b20 70 1
private theorem h22 : Dead 259 s22 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s23 : St := child b20 70 2
private theorem h23 : Dead 259 s23 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private theorem h20 : Dead 259 s20 := by
  apply forced_sound 1
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
private theorem h17 : Dead 259 s17 := by
  apply forced_sound 2
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h18
  · exact fun _ => h19
  · exact fun _ => h20
private def s24 : St := child b15 56 2
private theorem h24 : Dead 259 s24 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h15 : Dead 259 s15 := by
  apply forced_sound 1
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h17
  · exact fun _ => h24
private theorem h6 : Dead 259 s6 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h15
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 49 2 ≠ true)=true)) h)
private def s25 : St := child s5 42 1
private def b25 : St := walkForced 1 s25
private def s26 : St := child b25 49 0
private def s27 : St := child s26 56 0
private theorem h27 : Dead 259 s27 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s28 : St := child s26 56 1
private def b28 : St := walkForced 2 s28
private def s29 : St := child b28 63 0
private def b29 : St := walkForced 7 s29
private def s30 : St := child b29 70 1
private theorem h30 : Dead 259 s30 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s31 : St := child b29 70 2
private theorem h31 : Dead 259 s31 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h29 : Dead 259 s29 := by
  apply forced_sound 7
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b29 70 0 ≠ true)=true)) h)
  · exact fun _ => h30
  · exact fun _ => h31
private def s32 : St := child b28 63 1
private theorem h32 : Dead 259 s32 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private def s33 : St := child b28 63 2
private theorem h33 : Dead 259 s33 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h28 : Dead 259 s28 := by
  apply forced_sound 2
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h29
  · exact fun _ => h32
  · exact fun _ => h33
private def s34 : St := child s26 56 2
private theorem h34 : Dead 259 s34 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private theorem h26 : Dead 259 s26 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h27
  · exact fun _ => h28
  · exact fun _ => h34
private def s35 : St := child b25 49 1
private def b35 : St := walkForced 2 s35
private def s36 : St := child b35 56 0
private theorem h36 : Dead 259 s36 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s37 : St := child b35 56 1
private theorem h37 : Dead 259 s37 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private def s38 : St := child b35 56 2
private theorem h38 : Dead 259 s38 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h35 : Dead 259 s35 := by
  apply forced_sound 2
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h36
  · exact fun _ => h37
  · exact fun _ => h38
private def s39 : St := child b25 49 2
private theorem h39 : Dead 259 s39 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h25 : Dead 259 s25 := by
  apply forced_sound 1
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h26
  · exact fun _ => h35
  · exact fun _ => h39
private theorem h5 : Dead 259 s5 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h25
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 42 2 ≠ true)=true)) h)
private def s40 : St := child s4 35 1
private def b40 : St := walkForced 1 s40
private def s41 : St := child b40 42 0
private def s42 : St := child s41 49 0
private def s43 : St := child s42 56 0
private def s44 : St := child s43 63 1
private def b44 : St := walkForced 7 s44
private def s45 : St := child b44 70 1
private theorem h45 : Dead 259 s45 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s46 : St := child b44 70 2
private theorem h46 : Dead 259 s46 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private theorem h44 : Dead 259 s44 := by
  apply forced_sound 7
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b44 70 0 ≠ true)=true)) h)
  · exact fun _ => h45
  · exact fun _ => h46
private def s47 : St := child s43 63 2
private def b47 : St := walkForced 1 s47
private def s48 : St := child b47 70 1
private theorem h48 : Dead 259 s48 := checked (fuel:=7) (ps:=ps) (by decide +kernel)
private def s49 : St := child b47 70 2
private def b49 : St := walkForced 7 s49
private def s50 : St := child b49 77 1
private theorem h50 : Dead 259 s50 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s51 : St := child b49 77 2
private theorem h51 : Dead 259 s51 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private theorem h49 : Dead 259 s49 := by
  apply forced_sound 7
  apply splitAt (p:=77) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b49 77 0 ≠ true)=true)) h)
  · exact fun _ => h50
  · exact fun _ => h51
private theorem h47 : Dead 259 s47 := by
  apply forced_sound 1
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b47 70 0 ≠ true)=true)) h)
  · exact fun _ => h48
  · exact fun _ => h49
private theorem h43 : Dead 259 s43 := by
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s43 63 0 ≠ true)=true)) h)
  · exact fun _ => h44
  · exact fun _ => h47
private def s52 : St := child s42 56 1
private theorem h52 : Dead 259 s52 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s53 : St := child s42 56 2
private theorem h53 : Dead 259 s53 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h42 : Dead 259 s42 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h43
  · exact fun _ => h52
  · exact fun _ => h53
private def s54 : St := child s41 49 1
private theorem h54 : Dead 259 s54 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s55 : St := child s41 49 2
private theorem h55 : Dead 259 s55 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h41 : Dead 259 s41 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h54
  · exact fun _ => h55
private def s56 : St := child b40 42 1
private theorem h56 : Dead 259 s56 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s57 : St := child b40 42 2
private theorem h57 : Dead 259 s57 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private theorem h40 : Dead 259 s40 := by
  apply forced_sound 1
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h41
  · exact fun _ => h56
  · exact fun _ => h57
private theorem h4 : Dead 259 s4 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h40
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 35 2 ≠ true)=true)) h)
private def s58 : St := child s3 28 1
private def b58 : St := walkForced 1 s58
private def s59 : St := child b58 35 0
private def s60 : St := child s59 42 0
private def s61 : St := child s60 49 0
private def s62 : St := child s61 56 0
private theorem h62 : Dead 259 s62 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s63 : St := child s61 56 1
private def b63 : St := walkForced 2 s63
private def s64 : St := child b63 63 0
private theorem h64 : Dead 259 s64 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s65 : St := child b63 63 1
private theorem h65 : Dead 259 s65 := checked (fuel:=9) (ps:=ps) (by decide +kernel)
private def s66 : St := child b63 63 2
private theorem h66 : Dead 259 s66 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h63 : Dead 259 s63 := by
  apply forced_sound 2
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h64
  · exact fun _ => h65
  · exact fun _ => h66
private def s67 : St := child s61 56 2
private def b67 : St := walkForced 1 s67
private def s68 : St := child b67 63 0
private theorem h68 : Dead 259 s68 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s69 : St := child b67 63 1
private theorem h69 : Dead 259 s69 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s70 : St := child b67 63 2
private theorem h70 : Dead 259 s70 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h67 : Dead 259 s67 := by
  apply forced_sound 1
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h68
  · exact fun _ => h69
  · exact fun _ => h70
private theorem h61 : Dead 259 s61 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h62
  · exact fun _ => h63
  · exact fun _ => h67
private def s71 : St := child s60 49 1
private theorem h71 : Dead 259 s71 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s72 : St := child s60 49 2
private theorem h72 : Dead 259 s72 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h60 : Dead 259 s60 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h61
  · exact fun _ => h71
  · exact fun _ => h72
private def s73 : St := child s59 42 1
private def b73 : St := walkForced 2 s73
private def s74 : St := child b73 49 0
private def s75 : St := child s74 56 0
private theorem h75 : Dead 259 s75 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s76 : St := child s74 56 1
private theorem h76 : Dead 259 s76 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s77 : St := child s74 56 2
private theorem h77 : Dead 259 s77 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private theorem h74 : Dead 259 s74 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h75
  · exact fun _ => h76
  · exact fun _ => h77
private def s78 : St := child b73 49 1
private theorem h78 : Dead 259 s78 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s79 : St := child b73 49 2
private theorem h79 : Dead 259 s79 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private theorem h73 : Dead 259 s73 := by
  apply forced_sound 2
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h74
  · exact fun _ => h78
  · exact fun _ => h79
private def s80 : St := child s59 42 2
private def b80 : St := walkForced 1 s80
private def s81 : St := child b80 49 0
private def s82 : St := child s81 56 0
private theorem h82 : Dead 259 s82 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s83 : St := child s81 56 1
private theorem h83 : Dead 259 s83 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private def s84 : St := child s81 56 2
private theorem h84 : Dead 259 s84 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private theorem h81 : Dead 259 s81 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h83
  · exact fun _ => h84
private def s85 : St := child b80 49 1
private theorem h85 : Dead 259 s85 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s86 : St := child b80 49 2
private theorem h86 : Dead 259 s86 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h80 : Dead 259 s80 := by
  apply forced_sound 1
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h81
  · exact fun _ => h85
  · exact fun _ => h86
private theorem h59 : Dead 259 s59 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h73
  · exact fun _ => h80
private def s87 : St := child b58 35 1
private theorem h87 : Dead 259 s87 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s88 : St := child b58 35 2
private theorem h88 : Dead 259 s88 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h58 : Dead 259 s58 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h87
  · exact fun _ => h88
private theorem h3 : Dead 259 s3 := by
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h58
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 28 2 ≠ true)=true)) h)
private def s89 : St := child s2 21 1
private def b89 : St := walkForced 1 s89
private def s90 : St := child b89 28 0
private def s91 : St := child s90 35 0
private theorem h91 : Dead 259 s91 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s92 : St := child s90 35 1
private theorem h92 : Dead 259 s92 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s93 : St := child s90 35 2
private theorem h93 : Dead 259 s93 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h90 : Dead 259 s90 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h91
  · exact fun _ => h92
  · exact fun _ => h93
private def s94 : St := child b89 28 1
private def s95 : St := child s94 35 0
private theorem h95 : Dead 259 s95 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s96 : St := child s94 35 1
private theorem h96 : Dead 259 s96 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s97 : St := child s94 35 2
private theorem h97 : Dead 259 s97 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h94 : Dead 259 s94 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h95
  · exact fun _ => h96
  · exact fun _ => h97
private def s98 : St := child b89 28 2
private def s99 : St := child s98 35 0
private theorem h99 : Dead 259 s99 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s100 : St := child s98 35 1
private theorem h100 : Dead 259 s100 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s101 : St := child s98 35 2
private theorem h101 : Dead 259 s101 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h98 : Dead 259 s98 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h99
  · exact fun _ => h100
  · exact fun _ => h101
private theorem h89 : Dead 259 s89 := by
  apply forced_sound 1
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h90
  · exact fun _ => h94
  · exact fun _ => h98
private theorem h2 : Dead 259 s2 := by
  apply splitAt (p:=21) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h89
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 21 2 ≠ true)=true)) h)
private def s102 : St := child s1 14 1
private def s103 : St := child s102 21 0
private def s104 : St := child s103 28 0
private def s105 : St := child s104 35 0
private def s106 : St := child s105 42 0
private def s107 : St := child s106 49 0
private def s108 : St := child s107 56 0
private theorem h108 : Dead 259 s108 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s109 : St := child s107 56 1
private theorem h109 : Dead 259 s109 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s110 : St := child s107 56 2
private theorem h110 : Dead 259 s110 := checked (fuel:=42) (ps:=ps) (by decide +kernel)
private theorem h107 : Dead 259 s107 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h108
  · exact fun _ => h109
  · exact fun _ => h110
private def s111 : St := child s106 49 1
private theorem h111 : Dead 259 s111 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s112 : St := child s106 49 2
private theorem h112 : Dead 259 s112 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h106 : Dead 259 s106 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h107
  · exact fun _ => h111
  · exact fun _ => h112
private def s113 : St := child s105 42 1
private def b113 : St := walkForced 2 s113
private def s114 : St := child b113 49 0
private def s115 : St := child s114 56 0
private theorem h115 : Dead 259 s115 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private def s116 : St := child s114 56 1
private def b116 : St := walkForced 3 s116
private def s117 : St := child b116 63 0
private def b117 : St := walkForced 12 s117
private def s118 : St := child b117 70 0
private theorem h118 : Dead 259 s118 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s119 : St := child b117 70 1
private theorem h119 : Dead 259 s119 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private theorem h117 : Dead 259 s117 := by
  apply forced_sound 12
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h118
  · exact fun _ => h119
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b117 70 2 ≠ true)=true)) h)
private def s120 : St := child b116 63 1
private theorem h120 : Dead 259 s120 := checked (fuel:=4) (ps:=ps) (by decide +kernel)
private def s121 : St := child b116 63 2
private theorem h121 : Dead 259 s121 := checked (fuel:=8) (ps:=ps) (by decide +kernel)
private theorem h116 : Dead 259 s116 := by
  apply forced_sound 3
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h117
  · exact fun _ => h120
  · exact fun _ => h121
private theorem h114 : Dead 259 s114 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h115
  · exact fun _ => h116
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s114 56 2 ≠ true)=true)) h)
private def s122 : St := child b113 49 1
private theorem h122 : Dead 259 s122 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private def s123 : St := child b113 49 2
private theorem h123 : Dead 259 s123 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h113 : Dead 259 s113 := by
  apply forced_sound 2
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h114
  · exact fun _ => h122
  · exact fun _ => h123
private def s124 : St := child s105 42 2
private def b124 : St := walkForced 1 s124
private def s125 : St := child b124 49 0
private def s126 : St := child s125 56 0
private theorem h126 : Dead 259 s126 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s127 : St := child s125 56 1
private def b127 : St := walkForced 2 s127
private def s128 : St := child b127 63 0
private def s129 : St := child s128 70 0
private theorem h129 : Dead 259 s129 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s130 : St := child s128 70 1
private theorem h130 : Dead 259 s130 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private theorem h128 : Dead 259 s128 := by
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h129
  · exact fun _ => h130
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s128 70 2 ≠ true)=true)) h)
private def s131 : St := child b127 63 1
private theorem h131 : Dead 259 s131 := checked (fuel:=6) (ps:=ps) (by decide +kernel)
private def s132 : St := child b127 63 2
private theorem h132 : Dead 259 s132 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h127 : Dead 259 s127 := by
  apply forced_sound 2
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h128
  · exact fun _ => h131
  · exact fun _ => h132
private def s133 : St := child s125 56 2
private theorem h133 : Dead 259 s133 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private theorem h125 : Dead 259 s125 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h126
  · exact fun _ => h127
  · exact fun _ => h133
private def s134 : St := child b124 49 1
private theorem h134 : Dead 259 s134 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s135 : St := child b124 49 2
private theorem h135 : Dead 259 s135 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h124 : Dead 259 s124 := by
  apply forced_sound 1
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h125
  · exact fun _ => h134
  · exact fun _ => h135
private theorem h105 : Dead 259 s105 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h106
  · exact fun _ => h113
  · exact fun _ => h124
private def s136 : St := child s104 35 1
private theorem h136 : Dead 259 s136 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s137 : St := child s104 35 2
private theorem h137 : Dead 259 s137 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h104 : Dead 259 s104 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h105
  · exact fun _ => h136
  · exact fun _ => h137
private def s138 : St := child s103 28 1
private def b138 : St := walkForced 1 s138
private def s139 : St := child b138 35 0
private def b139 : St := walkForced 1 s139
private def s140 : St := child b139 42 0
private def s141 : St := child s140 49 0
private def s142 : St := child s141 56 0
private theorem h142 : Dead 259 s142 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s143 : St := child s141 56 1
private theorem h143 : Dead 259 s143 := checked (fuel:=45) (ps:=ps) (by decide +kernel)
private def s144 : St := child s141 56 2
private theorem h144 : Dead 259 s144 := checked (fuel:=46) (ps:=ps) (by decide +kernel)
private theorem h141 : Dead 259 s141 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h142
  · exact fun _ => h143
  · exact fun _ => h144
private def s145 : St := child s140 49 1
private theorem h145 : Dead 259 s145 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s146 : St := child s140 49 2
private theorem h146 : Dead 259 s146 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h140 : Dead 259 s140 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h141
  · exact fun _ => h145
  · exact fun _ => h146
private def s147 : St := child b139 42 1
private def b147 : St := walkForced 1 s147
private def s148 : St := child b147 49 0
private def b148 : St := walkForced 2 s148
private def s149 : St := child b148 56 0
private theorem h149 : Dead 259 s149 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s150 : St := child b148 56 1
private def b150 : St := walkForced 1 s150
private def s151 : St := child b150 63 0
private def b151 : St := walkForced 11 s151
private def s152 : St := child b151 70 0
private theorem h152 : Dead 259 s152 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private def s153 : St := child b151 70 1
private def s154 : St := child s153 77 0
private theorem h154 : Dead 259 s154 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s155 : St := child s153 77 2
private theorem h155 : Dead 259 s155 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private theorem h153 : Dead 259 s153 := by
  apply splitAt (p:=77) (by decide +kernel)
  · exact fun _ => h154
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s153 77 1 ≠ true)=true)) h)
  · exact fun _ => h155
private theorem h151 : Dead 259 s151 := by
  apply forced_sound 11
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h152
  · exact fun _ => h153
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b151 70 2 ≠ true)=true)) h)
private def s156 : St := child b150 63 1
private theorem h156 : Dead 259 s156 := checked (fuel:=3) (ps:=ps) (by decide +kernel)
private def s157 : St := child b150 63 2
private theorem h157 : Dead 259 s157 := checked (fuel:=8) (ps:=ps) (by decide +kernel)
private theorem h150 : Dead 259 s150 := by
  apply forced_sound 1
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h151
  · exact fun _ => h156
  · exact fun _ => h157
private theorem h148 : Dead 259 s148 := by
  apply forced_sound 2
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h149
  · exact fun _ => h150
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b148 56 2 ≠ true)=true)) h)
private def s158 : St := child b147 49 1
private theorem h158 : Dead 259 s158 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s159 : St := child b147 49 2
private theorem h159 : Dead 259 s159 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h147 : Dead 259 s147 := by
  apply forced_sound 1
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h148
  · exact fun _ => h158
  · exact fun _ => h159
private theorem h139 : Dead 259 s139 := by
  apply forced_sound 1
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h140
  · exact fun _ => h147
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b139 42 2 ≠ true)=true)) h)
private def s160 : St := child b138 35 1
private theorem h160 : Dead 259 s160 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s161 : St := child b138 35 2
private theorem h161 : Dead 259 s161 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h138 : Dead 259 s138 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h139
  · exact fun _ => h160
  · exact fun _ => h161
private def s162 : St := child s103 28 2
private def b162 : St := walkForced 1 s162
private def s163 : St := child b162 35 0
private def s164 : St := child s163 42 0
private def s165 : St := child s164 49 0
private def s166 : St := child s165 56 0
private theorem h166 : Dead 259 s166 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private def s167 : St := child s165 56 1
private theorem h167 : Dead 259 s167 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private def s168 : St := child s165 56 2
private theorem h168 : Dead 259 s168 := checked (fuel:=44) (ps:=ps) (by decide +kernel)
private theorem h165 : Dead 259 s165 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h166
  · exact fun _ => h167
  · exact fun _ => h168
private def s169 : St := child s164 49 1
private theorem h169 : Dead 259 s169 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s170 : St := child s164 49 2
private theorem h170 : Dead 259 s170 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h164 : Dead 259 s164 := by
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h165
  · exact fun _ => h169
  · exact fun _ => h170
private def s171 : St := child s163 42 1
private def b171 : St := walkForced 2 s171
private def s172 : St := child b171 49 0
private def s173 : St := child s172 56 0
private theorem h173 : Dead 259 s173 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s174 : St := child s172 56 1
private def b174 : St := walkForced 2 s174
private def s175 : St := child b174 63 0
private def b175 : St := walkForced 12 s175
private def s176 : St := child b175 70 0
private theorem h176 : Dead 259 s176 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s177 : St := child b175 70 1
private theorem h177 : Dead 259 s177 := checked (fuel:=49) (ps:=ps) (by decide +kernel)
private theorem h175 : Dead 259 s175 := by
  apply forced_sound 12
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h176
  · exact fun _ => h177
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b175 70 2 ≠ true)=true)) h)
private def s178 : St := child b174 63 1
private theorem h178 : Dead 259 s178 := checked (fuel:=4) (ps:=ps) (by decide +kernel)
private def s179 : St := child b174 63 2
private theorem h179 : Dead 259 s179 := checked (fuel:=9) (ps:=ps) (by decide +kernel)
private theorem h174 : Dead 259 s174 := by
  apply forced_sound 2
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h175
  · exact fun _ => h178
  · exact fun _ => h179
private theorem h172 : Dead 259 s172 := by
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h173
  · exact fun _ => h174
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s172 56 2 ≠ true)=true)) h)
private def s180 : St := child b171 49 1
private theorem h180 : Dead 259 s180 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private def s181 : St := child b171 49 2
private theorem h181 : Dead 259 s181 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private theorem h171 : Dead 259 s171 := by
  apply forced_sound 2
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h172
  · exact fun _ => h180
  · exact fun _ => h181
private def s182 : St := child s163 42 2
private def b182 : St := walkForced 1 s182
private def s183 : St := child b182 49 0
private def b183 : St := walkForced 1 s183
private def s184 : St := child b183 56 0
private theorem h184 : Dead 259 s184 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s185 : St := child b183 56 2
private def b185 : St := walkForced 2 s185
private def s186 : St := child b185 63 0
private def b186 : St := walkForced 12 s186
private def s187 : St := child b186 70 0
private theorem h187 : Dead 259 s187 := checked (fuel:=27) (ps:=ps) (by decide +kernel)
private def s188 : St := child b186 70 2
private def s189 : St := child s188 77 0
private theorem h189 : Dead 259 s189 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private def s190 : St := child s188 77 1
private theorem h190 : Dead 259 s190 := checked (fuel:=48) (ps:=ps) (by decide +kernel)
private theorem h188 : Dead 259 s188 := by
  apply splitAt (p:=77) (by decide +kernel)
  · exact fun _ => h189
  · exact fun _ => h190
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s188 77 2 ≠ true)=true)) h)
private theorem h186 : Dead 259 s186 := by
  apply forced_sound 12
  apply splitAt (p:=70) (by decide +kernel)
  · exact fun _ => h187
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b186 70 1 ≠ true)=true)) h)
  · exact fun _ => h188
private def s191 : St := child b185 63 1
private theorem h191 : Dead 259 s191 := checked (fuel:=8) (ps:=ps) (by decide +kernel)
private def s192 : St := child b185 63 2
private theorem h192 : Dead 259 s192 := checked (fuel:=5) (ps:=ps) (by decide +kernel)
private theorem h185 : Dead 259 s185 := by
  apply forced_sound 2
  apply splitAt (p:=63) (by decide +kernel)
  · exact fun _ => h186
  · exact fun _ => h191
  · exact fun _ => h192
private theorem h183 : Dead 259 s183 := by
  apply forced_sound 1
  apply splitAt (p:=56) (by decide +kernel)
  · exact fun _ => h184
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b183 56 1 ≠ true)=true)) h)
  · exact fun _ => h185
private def s193 : St := child b182 49 1
private theorem h193 : Dead 259 s193 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s194 : St := child b182 49 2
private theorem h194 : Dead 259 s194 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h182 : Dead 259 s182 := by
  apply forced_sound 1
  apply splitAt (p:=49) (by decide +kernel)
  · exact fun _ => h183
  · exact fun _ => h193
  · exact fun _ => h194
private theorem h163 : Dead 259 s163 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h164
  · exact fun _ => h171
  · exact fun _ => h182
private def s195 : St := child b162 35 1
private theorem h195 : Dead 259 s195 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s196 : St := child b162 35 2
private theorem h196 : Dead 259 s196 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h162 : Dead 259 s162 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h163
  · exact fun _ => h195
  · exact fun _ => h196
private theorem h103 : Dead 259 s103 := by
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h104
  · exact fun _ => h138
  · exact fun _ => h162
private def s197 : St := child s102 21 1
private def s198 : St := child s197 28 0
private def b198 : St := walkForced 1 s198
private def s199 : St := child b198 35 0
private theorem h199 : Dead 259 s199 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s200 : St := child b198 35 1
private theorem h200 : Dead 259 s200 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h198 : Dead 259 s198 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h199
  · exact fun _ => h200
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b198 35 2 ≠ true)=true)) h)
private def s201 : St := child s197 28 1
private def s202 : St := child s201 35 0
private theorem h202 : Dead 259 s202 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s203 : St := child s201 35 1
private def s204 : St := child s203 42 0
private theorem h204 : Dead 259 s204 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s205 : St := child s203 42 1
private theorem h205 : Dead 259 s205 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s206 : St := child s203 42 2
private theorem h206 : Dead 259 s206 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h203 : Dead 259 s203 := by
  apply splitAt (p:=42) (by decide +kernel)
  · exact fun _ => h204
  · exact fun _ => h205
  · exact fun _ => h206
private def s207 : St := child s201 35 2
private theorem h207 : Dead 259 s207 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h201 : Dead 259 s201 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h202
  · exact fun _ => h203
  · exact fun _ => h207
private def s208 : St := child s197 28 2
private def s209 : St := child s208 35 0
private theorem h209 : Dead 259 s209 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s210 : St := child s208 35 1
private theorem h210 : Dead 259 s210 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s211 : St := child s208 35 2
private theorem h211 : Dead 259 s211 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h208 : Dead 259 s208 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h209
  · exact fun _ => h210
  · exact fun _ => h211
private theorem h197 : Dead 259 s197 := by
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h198
  · exact fun _ => h201
  · exact fun _ => h208
private def s212 : St := child s102 21 2
private def s213 : St := child s212 28 0
private def s214 : St := child s213 35 0
private theorem h214 : Dead 259 s214 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s215 : St := child s213 35 1
private theorem h215 : Dead 259 s215 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s216 : St := child s213 35 2
private theorem h216 : Dead 259 s216 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h213 : Dead 259 s213 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h214
  · exact fun _ => h215
  · exact fun _ => h216
private def s217 : St := child s212 28 1
private def s218 : St := child s217 35 0
private theorem h218 : Dead 259 s218 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s219 : St := child s217 35 1
private theorem h219 : Dead 259 s219 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s220 : St := child s217 35 2
private theorem h220 : Dead 259 s220 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h217 : Dead 259 s217 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h218
  · exact fun _ => h219
  · exact fun _ => h220
private def s221 : St := child s212 28 2
private def s222 : St := child s221 35 0
private theorem h222 : Dead 259 s222 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s223 : St := child s221 35 1
private theorem h223 : Dead 259 s223 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s224 : St := child s221 35 2
private theorem h224 : Dead 259 s224 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h221 : Dead 259 s221 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h222
  · exact fun _ => h223
  · exact fun _ => h224
private theorem h212 : Dead 259 s212 := by
  apply splitAt (p:=28) (by decide +kernel)
  · exact fun _ => h213
  · exact fun _ => h217
  · exact fun _ => h221
private theorem h102 : Dead 259 s102 := by
  apply splitAt (p:=21) (by decide +kernel)
  · exact fun _ => h103
  · exact fun _ => h197
  · exact fun _ => h212
private theorem h1 : Dead 259 s1 := by
  apply splitAt (p:=14) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h102
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 14 2 ≠ true)=true)) h)
private theorem h0 : Dead 259 s0 := by
  apply splitAt (p:=7) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 7 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 7 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 259 3 := KS259.initial h0
end Composite259

theorem TargetSums.composite_259 : TargetSums.composite_259.Statement := Composite259.result
