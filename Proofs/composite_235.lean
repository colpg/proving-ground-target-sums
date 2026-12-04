import TargetSums.Statements

namespace KS235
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
end KS235

namespace KS235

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

end KS235

namespace KS235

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
end KS235

namespace KA235
open KS235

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
        apply KS235.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA235

namespace KA235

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

end KA235
namespace KP235
open KS235 KA235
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
  apply KS235.split mem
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
end KP235
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite235
open KP235 KA235
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,85,90,95,100,105,110,115,1,4,6,2,9,11,3,14,16]
private def s0 : St := start 235
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private def s3 : St := child s2 15 0
private def s4 : St := child s3 20 0
private def s5 : St := child s4 25 0
private def s6 : St := child s5 30 0
private theorem h6 : Dead 235 s6 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 30 1
private def b7 : St := walkForced 1 s7
private def s8 : St := child b7 35 0
private theorem h8 : Dead 235 s8 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s9 : St := child b7 35 1
private theorem h9 : Dead 235 s9 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s10 : St := child b7 35 2
private theorem h10 : Dead 235 s10 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h7 : Dead 235 s7 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h8
  · exact fun _ => h9
  · exact fun _ => h10
private theorem h5 : Dead 235 s5 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 30 2 ≠ true)=true)) h)
private def s11 : St := child s4 25 1
private def b11 : St := walkForced 1 s11
private def s12 : St := child b11 30 0
private def s13 : St := child s12 35 0
private theorem h13 : Dead 235 s13 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s14 : St := child s12 35 1
private theorem h14 : Dead 235 s14 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s15 : St := child s12 35 2
private theorem h15 : Dead 235 s15 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h12 : Dead 235 s12 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h13
  · exact fun _ => h14
  · exact fun _ => h15
private def s16 : St := child b11 30 1
private theorem h16 : Dead 235 s16 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s17 : St := child b11 30 2
private theorem h17 : Dead 235 s17 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private theorem h11 : Dead 235 s11 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h12
  · exact fun _ => h16
  · exact fun _ => h17
private theorem h4 : Dead 235 s4 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h11
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 25 2 ≠ true)=true)) h)
private def s18 : St := child s3 20 1
private def b18 : St := walkForced 1 s18
private def s19 : St := child b18 25 0
private def s20 : St := child s19 30 0
private theorem h20 : Dead 235 s20 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s21 : St := child s19 30 1
private theorem h21 : Dead 235 s21 := checked (fuel:=26) (ps:=ps) (by decide +kernel)
private def s22 : St := child s19 30 2
private theorem h22 : Dead 235 s22 := checked (fuel:=25) (ps:=ps) (by decide +kernel)
private theorem h19 : Dead 235 s19 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h20
  · exact fun _ => h21
  · exact fun _ => h22
private def s23 : St := child b18 25 1
private def b23 : St := walkForced 1 s23
private def s24 : St := child b23 30 0
private theorem h24 : Dead 235 s24 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s25 : St := child b23 30 1
private theorem h25 : Dead 235 s25 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s26 : St := child b23 30 2
private theorem h26 : Dead 235 s26 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h23 : Dead 235 s23 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h24
  · exact fun _ => h25
  · exact fun _ => h26
private def s27 : St := child b18 25 2
private def b27 : St := walkForced 1 s27
private def s28 : St := child b27 30 0
private theorem h28 : Dead 235 s28 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s29 : St := child b27 30 1
private theorem h29 : Dead 235 s29 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s30 : St := child b27 30 2
private theorem h30 : Dead 235 s30 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h27 : Dead 235 s27 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
private theorem h18 : Dead 235 s18 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h19
  · exact fun _ => h23
  · exact fun _ => h27
private theorem h3 : Dead 235 s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h18
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 20 2 ≠ true)=true)) h)
private def s31 : St := child s2 15 1
private def b31 : St := walkForced 1 s31
private def s32 : St := child b31 20 0
private def s33 : St := child s32 25 0
private def s34 : St := child s33 30 0
private theorem h34 : Dead 235 s34 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s35 : St := child s33 30 1
private theorem h35 : Dead 235 s35 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s36 : St := child s33 30 2
private theorem h36 : Dead 235 s36 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h33 : Dead 235 s33 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h34
  · exact fun _ => h35
  · exact fun _ => h36
private def s37 : St := child s32 25 1
private def b37 : St := walkForced 1 s37
private def s38 : St := child b37 30 0
private theorem h38 : Dead 235 s38 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s39 : St := child b37 30 1
private theorem h39 : Dead 235 s39 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s40 : St := child b37 30 2
private theorem h40 : Dead 235 s40 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h37 : Dead 235 s37 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h38
  · exact fun _ => h39
  · exact fun _ => h40
private def s41 : St := child s32 25 2
private def b41 : St := walkForced 1 s41
private def s42 : St := child b41 30 0
private theorem h42 : Dead 235 s42 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s43 : St := child b41 30 1
private theorem h43 : Dead 235 s43 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s44 : St := child b41 30 2
private theorem h44 : Dead 235 s44 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h41 : Dead 235 s41 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h43
  · exact fun _ => h44
private theorem h32 : Dead 235 s32 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h37
  · exact fun _ => h41
private def s45 : St := child b31 20 1
private def s46 : St := child s45 25 0
private def b46 : St := walkForced 1 s46
private def s47 : St := child b46 30 0
private theorem h47 : Dead 235 s47 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s48 : St := child b46 30 1
private theorem h48 : Dead 235 s48 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s49 : St := child b46 30 2
private theorem h49 : Dead 235 s49 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h46 : Dead 235 s46 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h48
  · exact fun _ => h49
private def s50 : St := child s45 25 1
private def s51 : St := child s50 30 0
private theorem h51 : Dead 235 s51 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s52 : St := child s50 30 1
private theorem h52 : Dead 235 s52 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s53 : St := child s50 30 2
private theorem h53 : Dead 235 s53 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h50 : Dead 235 s50 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h53
private def s54 : St := child s45 25 2
private def s55 : St := child s54 30 0
private theorem h55 : Dead 235 s55 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s56 : St := child s54 30 1
private theorem h56 : Dead 235 s56 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s57 : St := child s54 30 2
private theorem h57 : Dead 235 s57 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h54 : Dead 235 s54 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h55
  · exact fun _ => h56
  · exact fun _ => h57
private theorem h45 : Dead 235 s45 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h46
  · exact fun _ => h50
  · exact fun _ => h54
private def s58 : St := child b31 20 2
private def s59 : St := child s58 25 0
private def s60 : St := child s59 30 0
private theorem h60 : Dead 235 s60 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s61 : St := child s59 30 1
private theorem h61 : Dead 235 s61 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s62 : St := child s59 30 2
private theorem h62 : Dead 235 s62 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h59 : Dead 235 s59 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h61
  · exact fun _ => h62
private def s63 : St := child s58 25 1
private def s64 : St := child s63 30 0
private theorem h64 : Dead 235 s64 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s65 : St := child s63 30 1
private theorem h65 : Dead 235 s65 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s66 : St := child s63 30 2
private theorem h66 : Dead 235 s66 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h63 : Dead 235 s63 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h64
  · exact fun _ => h65
  · exact fun _ => h66
private def s67 : St := child s58 25 2
private theorem h67 : Dead 235 s67 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h58 : Dead 235 s58 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h63
  · exact fun _ => h67
private theorem h31 : Dead 235 s31 := by
  apply forced_sound 1
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h45
  · exact fun _ => h58
private theorem h2 : Dead 235 s2 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 15 2 ≠ true)=true)) h)
private def s68 : St := child s1 10 1
private def s69 : St := child s68 15 0
private def s70 : St := child s69 20 0
private def s71 : St := child s70 25 0
private def s72 : St := child s71 30 0
private theorem h72 : Dead 235 s72 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s73 : St := child s71 30 1
private theorem h73 : Dead 235 s73 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s74 : St := child s71 30 2
private theorem h74 : Dead 235 s74 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private theorem h71 : Dead 235 s71 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h72
  · exact fun _ => h73
  · exact fun _ => h74
private def s75 : St := child s70 25 1
private theorem h75 : Dead 235 s75 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s76 : St := child s70 25 2
private def b76 : St := walkForced 1 s76
private def s77 : St := child b76 30 0
private theorem h77 : Dead 235 s77 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s78 : St := child b76 30 1
private theorem h78 : Dead 235 s78 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s79 : St := child b76 30 2
private theorem h79 : Dead 235 s79 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h76 : Dead 235 s76 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h77
  · exact fun _ => h78
  · exact fun _ => h79
private theorem h70 : Dead 235 s70 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h71
  · exact fun _ => h75
  · exact fun _ => h76
private def s80 : St := child s69 20 1
private def b80 : St := walkForced 1 s80
private def s81 : St := child b80 25 0
private def b81 : St := walkForced 1 s81
private def s82 : St := child b81 30 0
private theorem h82 : Dead 235 s82 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s83 : St := child b81 30 1
private theorem h83 : Dead 235 s83 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h81 : Dead 235 s81 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h83
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b81 30 2 ≠ true)=true)) h)
private def s84 : St := child b80 25 1
private def s85 : St := child s84 30 0
private theorem h85 : Dead 235 s85 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s86 : St := child s84 30 1
private theorem h86 : Dead 235 s86 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s87 : St := child s84 30 2
private theorem h87 : Dead 235 s87 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h84 : Dead 235 s84 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h85
  · exact fun _ => h86
  · exact fun _ => h87
private def s88 : St := child b80 25 2
private def s89 : St := child s88 30 0
private theorem h89 : Dead 235 s89 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s90 : St := child s88 30 1
private theorem h90 : Dead 235 s90 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s91 : St := child s88 30 2
private theorem h91 : Dead 235 s91 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h88 : Dead 235 s88 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h89
  · exact fun _ => h90
  · exact fun _ => h91
private theorem h80 : Dead 235 s80 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h81
  · exact fun _ => h84
  · exact fun _ => h88
private def s92 : St := child s69 20 2
private def b92 : St := walkForced 1 s92
private def s93 : St := child b92 25 0
private def s94 : St := child s93 30 0
private theorem h94 : Dead 235 s94 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s95 : St := child s93 30 1
private theorem h95 : Dead 235 s95 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s96 : St := child s93 30 2
private theorem h96 : Dead 235 s96 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h93 : Dead 235 s93 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h94
  · exact fun _ => h95
  · exact fun _ => h96
private def s97 : St := child b92 25 1
private def s98 : St := child s97 30 0
private theorem h98 : Dead 235 s98 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s99 : St := child s97 30 1
private theorem h99 : Dead 235 s99 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s100 : St := child s97 30 2
private theorem h100 : Dead 235 s100 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h97 : Dead 235 s97 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h98
  · exact fun _ => h99
  · exact fun _ => h100
private def s101 : St := child b92 25 2
private theorem h101 : Dead 235 s101 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h92 : Dead 235 s92 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h93
  · exact fun _ => h97
  · exact fun _ => h101
private theorem h69 : Dead 235 s69 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h70
  · exact fun _ => h80
  · exact fun _ => h92
private def s102 : St := child s68 15 1
private def s103 : St := child s102 20 0
private def b103 : St := walkForced 1 s103
private def s104 : St := child b103 25 0
private def s105 : St := child s104 30 0
private theorem h105 : Dead 235 s105 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s106 : St := child s104 30 1
private theorem h106 : Dead 235 s106 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s107 : St := child s104 30 2
private theorem h107 : Dead 235 s107 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h104 : Dead 235 s104 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h105
  · exact fun _ => h106
  · exact fun _ => h107
private def s108 : St := child b103 25 1
private def s109 : St := child s108 30 0
private theorem h109 : Dead 235 s109 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s110 : St := child s108 30 1
private theorem h110 : Dead 235 s110 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s111 : St := child s108 30 2
private theorem h111 : Dead 235 s111 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h108 : Dead 235 s108 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h109
  · exact fun _ => h110
  · exact fun _ => h111
private theorem h103 : Dead 235 s103 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h104
  · exact fun _ => h108
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b103 25 2 ≠ true)=true)) h)
private def s112 : St := child s102 20 1
private def s113 : St := child s112 25 0
private theorem h113 : Dead 235 s113 := checked (fuel:=23) (ps:=ps) (by decide +kernel)
private def s114 : St := child s112 25 1
private def s115 : St := child s114 30 0
private theorem h115 : Dead 235 s115 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s116 : St := child s114 30 1
private theorem h116 : Dead 235 s116 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s117 : St := child s114 30 2
private theorem h117 : Dead 235 s117 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h114 : Dead 235 s114 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h115
  · exact fun _ => h116
  · exact fun _ => h117
private def s118 : St := child s112 25 2
private def b118 : St := walkForced 1 s118
private def s119 : St := child b118 30 0
private theorem h119 : Dead 235 s119 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s120 : St := child b118 30 1
private theorem h120 : Dead 235 s120 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s121 : St := child b118 30 2
private theorem h121 : Dead 235 s121 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h118 : Dead 235 s118 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h119
  · exact fun _ => h120
  · exact fun _ => h121
private theorem h112 : Dead 235 s112 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h113
  · exact fun _ => h114
  · exact fun _ => h118
private def s122 : St := child s102 20 2
private def s123 : St := child s122 25 0
private def b123 : St := walkForced 1 s123
private def s124 : St := child b123 30 0
private theorem h124 : Dead 235 s124 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s125 : St := child b123 30 1
private theorem h125 : Dead 235 s125 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s126 : St := child b123 30 2
private theorem h126 : Dead 235 s126 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h123 : Dead 235 s123 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h124
  · exact fun _ => h125
  · exact fun _ => h126
private def s127 : St := child s122 25 1
private def s128 : St := child s127 30 0
private theorem h128 : Dead 235 s128 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s129 : St := child s127 30 1
private theorem h129 : Dead 235 s129 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s130 : St := child s127 30 2
private theorem h130 : Dead 235 s130 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h127 : Dead 235 s127 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h128
  · exact fun _ => h129
  · exact fun _ => h130
private def s131 : St := child s122 25 2
private theorem h131 : Dead 235 s131 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h122 : Dead 235 s122 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h123
  · exact fun _ => h127
  · exact fun _ => h131
private theorem h102 : Dead 235 s102 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h103
  · exact fun _ => h112
  · exact fun _ => h122
private def s132 : St := child s68 15 2
private def s133 : St := child s132 20 0
private def s134 : St := child s133 25 0
private theorem h134 : Dead 235 s134 := checked (fuel:=22) (ps:=ps) (by decide +kernel)
private def s135 : St := child s133 25 1
private def b135 : St := walkForced 1 s135
private def s136 : St := child b135 30 0
private theorem h136 : Dead 235 s136 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s137 : St := child b135 30 1
private theorem h137 : Dead 235 s137 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s138 : St := child b135 30 2
private theorem h138 : Dead 235 s138 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h135 : Dead 235 s135 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h136
  · exact fun _ => h137
  · exact fun _ => h138
private def s139 : St := child s133 25 2
private theorem h139 : Dead 235 s139 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h133 : Dead 235 s133 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h134
  · exact fun _ => h135
  · exact fun _ => h139
private def s140 : St := child s132 20 1
private def s141 : St := child s140 25 0
private theorem h141 : Dead 235 s141 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s142 : St := child s140 25 1
private theorem h142 : Dead 235 s142 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s143 : St := child s140 25 2
private theorem h143 : Dead 235 s143 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h140 : Dead 235 s140 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h141
  · exact fun _ => h142
  · exact fun _ => h143
private def s144 : St := child s132 20 2
private def s145 : St := child s144 25 0
private def s146 : St := child s145 30 0
private theorem h146 : Dead 235 s146 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s147 : St := child s145 30 1
private theorem h147 : Dead 235 s147 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s148 : St := child s145 30 2
private theorem h148 : Dead 235 s148 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h145 : Dead 235 s145 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h146
  · exact fun _ => h147
  · exact fun _ => h148
private def s149 : St := child s144 25 1
private theorem h149 : Dead 235 s149 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s150 : St := child s144 25 2
private theorem h150 : Dead 235 s150 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h144 : Dead 235 s144 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h145
  · exact fun _ => h149
  · exact fun _ => h150
private theorem h132 : Dead 235 s132 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h133
  · exact fun _ => h140
  · exact fun _ => h144
private theorem h68 : Dead 235 s68 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h69
  · exact fun _ => h102
  · exact fun _ => h132
private theorem h1 : Dead 235 s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h68
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 10 2 ≠ true)=true)) h)
private theorem h0 : Dead 235 s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 235 3 := KS235.initial h0
end Composite235

theorem TargetSums.composite_235 : TargetSums.composite_235.Statement := Composite235.result
