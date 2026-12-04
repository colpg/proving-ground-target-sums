import TargetSums.Statements

namespace KS215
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
end KS215

namespace KS215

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

end KS215

namespace KS215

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
end KS215

namespace KA215
open KS215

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
        apply KS215.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA215

namespace KA215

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

end KA215
namespace KP215
open KS215 KA215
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
  apply KS215.split mem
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
end KP215
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite215
open KP215 KA215
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60,65,70,1,4,6,2,8,12,3,18,16,24,36,7,28,42,14,32,48,9]
private def s0 : St := start 215
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private def s3 : St := child s2 15 0
private def s4 : St := child s3 20 0
private def s5 : St := child s4 25 0
private def s6 : St := child s5 30 0
private theorem h6 : Dead 215 s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 30 1
private def b7 : St := walkForced 1 s7
private def s8 : St := child b7 35 0
private theorem h8 : Dead 215 s8 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s9 : St := child b7 35 1
private theorem h9 : Dead 215 s9 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s10 : St := child b7 35 2
private theorem h10 : Dead 215 s10 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h7 : Dead 215 s7 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h8
  · exact fun _ => h9
  · exact fun _ => h10
private theorem h5 : Dead 215 s5 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 30 2 ≠ true)=true)) h)
private def s11 : St := child s4 25 1
private def b11 : St := walkForced 1 s11
private def s12 : St := child b11 30 0
private theorem h12 : Dead 215 s12 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s13 : St := child b11 30 1
private theorem h13 : Dead 215 s13 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s14 : St := child b11 30 2
private theorem h14 : Dead 215 s14 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h11 : Dead 215 s11 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ => h14
private theorem h4 : Dead 215 s4 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h11
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 25 2 ≠ true)=true)) h)
private def s15 : St := child s3 20 1
private def b15 : St := walkForced 1 s15
private def s16 : St := child b15 25 0
private def s17 : St := child s16 30 0
private theorem h17 : Dead 215 s17 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s18 : St := child s16 30 1
private theorem h18 : Dead 215 s18 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s19 : St := child s16 30 2
private def b19 : St := walkForced 1 s19
private def s20 : St := child b19 35 0
private theorem h20 : Dead 215 s20 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s21 : St := child b19 35 1
private theorem h21 : Dead 215 s21 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s22 : St := child b19 35 2
private theorem h22 : Dead 215 s22 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h19 : Dead 215 s19 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h20
  · exact fun _ => h21
  · exact fun _ => h22
private theorem h16 : Dead 215 s16 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h18
  · exact fun _ => h19
private def s23 : St := child b15 25 1
private def b23 : St := walkForced 1 s23
private def s24 : St := child b23 30 0
private theorem h24 : Dead 215 s24 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s25 : St := child b23 30 1
private theorem h25 : Dead 215 s25 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s26 : St := child b23 30 2
private theorem h26 : Dead 215 s26 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h23 : Dead 215 s23 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h24
  · exact fun _ => h25
  · exact fun _ => h26
private def s27 : St := child b15 25 2
private def b27 : St := walkForced 1 s27
private def s28 : St := child b27 30 0
private theorem h28 : Dead 215 s28 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s29 : St := child b27 30 1
private theorem h29 : Dead 215 s29 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s30 : St := child b27 30 2
private theorem h30 : Dead 215 s30 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h27 : Dead 215 s27 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h28
  · exact fun _ => h29
  · exact fun _ => h30
private theorem h15 : Dead 215 s15 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h23
  · exact fun _ => h27
private theorem h3 : Dead 215 s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h15
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 20 2 ≠ true)=true)) h)
private def s31 : St := child s2 15 1
private def b31 : St := walkForced 1 s31
private def s32 : St := child b31 20 0
private def s33 : St := child s32 25 0
private def s34 : St := child s33 30 0
private theorem h34 : Dead 215 s34 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s35 : St := child s33 30 1
private theorem h35 : Dead 215 s35 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s36 : St := child s33 30 2
private theorem h36 : Dead 215 s36 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h33 : Dead 215 s33 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h34
  · exact fun _ => h35
  · exact fun _ => h36
private def s37 : St := child s32 25 1
private def b37 : St := walkForced 1 s37
private def s38 : St := child b37 30 0
private theorem h38 : Dead 215 s38 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s39 : St := child b37 30 1
private theorem h39 : Dead 215 s39 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s40 : St := child b37 30 2
private theorem h40 : Dead 215 s40 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h37 : Dead 215 s37 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h38
  · exact fun _ => h39
  · exact fun _ => h40
private def s41 : St := child s32 25 2
private def b41 : St := walkForced 1 s41
private def s42 : St := child b41 30 0
private theorem h42 : Dead 215 s42 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s43 : St := child b41 30 1
private theorem h43 : Dead 215 s43 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s44 : St := child b41 30 2
private theorem h44 : Dead 215 s44 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h41 : Dead 215 s41 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h42
  · exact fun _ => h43
  · exact fun _ => h44
private theorem h32 : Dead 215 s32 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h33
  · exact fun _ => h37
  · exact fun _ => h41
private def s45 : St := child b31 20 1
private def s46 : St := child s45 25 0
private theorem h46 : Dead 215 s46 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s47 : St := child s45 25 1
private theorem h47 : Dead 215 s47 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s48 : St := child s45 25 2
private theorem h48 : Dead 215 s48 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h45 : Dead 215 s45 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h46
  · exact fun _ => h47
  · exact fun _ => h48
private def s49 : St := child b31 20 2
private def s50 : St := child s49 25 0
private def s51 : St := child s50 30 0
private theorem h51 : Dead 215 s51 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s52 : St := child s50 30 1
private theorem h52 : Dead 215 s52 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s53 : St := child s50 30 2
private theorem h53 : Dead 215 s53 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h50 : Dead 215 s50 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h51
  · exact fun _ => h52
  · exact fun _ => h53
private def s54 : St := child s49 25 1
private theorem h54 : Dead 215 s54 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s55 : St := child s49 25 2
private theorem h55 : Dead 215 s55 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h49 : Dead 215 s49 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h50
  · exact fun _ => h54
  · exact fun _ => h55
private theorem h31 : Dead 215 s31 := by
  apply forced_sound 1
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h32
  · exact fun _ => h45
  · exact fun _ => h49
private theorem h2 : Dead 215 s2 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h31
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 15 2 ≠ true)=true)) h)
private def s56 : St := child s1 10 1
private def s57 : St := child s56 15 0
private def s58 : St := child s57 20 0
private def s59 : St := child s58 25 0
private def s60 : St := child s59 30 0
private theorem h60 : Dead 215 s60 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s61 : St := child s59 30 1
private theorem h61 : Dead 215 s61 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s62 : St := child s59 30 2
private theorem h62 : Dead 215 s62 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h59 : Dead 215 s59 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h60
  · exact fun _ => h61
  · exact fun _ => h62
private def s63 : St := child s58 25 1
private theorem h63 : Dead 215 s63 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s64 : St := child s58 25 2
private def b64 : St := walkForced 1 s64
private def s65 : St := child b64 30 0
private theorem h65 : Dead 215 s65 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s66 : St := child b64 30 1
private theorem h66 : Dead 215 s66 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s67 : St := child b64 30 2
private theorem h67 : Dead 215 s67 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h64 : Dead 215 s64 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h65
  · exact fun _ => h66
  · exact fun _ => h67
private theorem h58 : Dead 215 s58 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h59
  · exact fun _ => h63
  · exact fun _ => h64
private def s68 : St := child s57 20 1
private def b68 : St := walkForced 1 s68
private def s69 : St := child b68 25 0
private def b69 : St := walkForced 1 s69
private def s70 : St := child b69 30 0
private theorem h70 : Dead 215 s70 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s71 : St := child b69 30 1
private theorem h71 : Dead 215 s71 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private theorem h69 : Dead 215 s69 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h70
  · exact fun _ => h71
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b69 30 2 ≠ true)=true)) h)
private def s72 : St := child b68 25 1
private theorem h72 : Dead 215 s72 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s73 : St := child b68 25 2
private theorem h73 : Dead 215 s73 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h68 : Dead 215 s68 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h69
  · exact fun _ => h72
  · exact fun _ => h73
private def s74 : St := child s57 20 2
private def b74 : St := walkForced 1 s74
private def s75 : St := child b74 25 0
private def s76 : St := child s75 30 0
private theorem h76 : Dead 215 s76 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s77 : St := child s75 30 1
private theorem h77 : Dead 215 s77 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private def s78 : St := child s75 30 2
private theorem h78 : Dead 215 s78 := checked (fuel:=41) (ps:=ps) (by decide +kernel)
private theorem h75 : Dead 215 s75 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h76
  · exact fun _ => h77
  · exact fun _ => h78
private def s79 : St := child b74 25 1
private theorem h79 : Dead 215 s79 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s80 : St := child b74 25 2
private theorem h80 : Dead 215 s80 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h74 : Dead 215 s74 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h75
  · exact fun _ => h79
  · exact fun _ => h80
private theorem h57 : Dead 215 s57 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h58
  · exact fun _ => h68
  · exact fun _ => h74
private def s81 : St := child s56 15 1
private def s82 : St := child s81 20 0
private def b82 : St := walkForced 1 s82
private def s83 : St := child b82 25 0
private theorem h83 : Dead 215 s83 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s84 : St := child b82 25 1
private theorem h84 : Dead 215 s84 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h82 : Dead 215 s82 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b82 25 2 ≠ true)=true)) h)
private def s85 : St := child s81 20 1
private def s86 : St := child s85 25 0
private theorem h86 : Dead 215 s86 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s87 : St := child s85 25 1
private theorem h87 : Dead 215 s87 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s88 : St := child s85 25 2
private theorem h88 : Dead 215 s88 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h85 : Dead 215 s85 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h86
  · exact fun _ => h87
  · exact fun _ => h88
private def s89 : St := child s81 20 2
private def s90 : St := child s89 25 0
private theorem h90 : Dead 215 s90 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s91 : St := child s89 25 1
private theorem h91 : Dead 215 s91 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s92 : St := child s89 25 2
private theorem h92 : Dead 215 s92 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h89 : Dead 215 s89 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h90
  · exact fun _ => h91
  · exact fun _ => h92
private theorem h81 : Dead 215 s81 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h85
  · exact fun _ => h89
private def s93 : St := child s56 15 2
private def s94 : St := child s93 20 0
private def s95 : St := child s94 25 0
private theorem h95 : Dead 215 s95 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s96 : St := child s94 25 1
private theorem h96 : Dead 215 s96 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s97 : St := child s94 25 2
private theorem h97 : Dead 215 s97 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h94 : Dead 215 s94 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h95
  · exact fun _ => h96
  · exact fun _ => h97
private def s98 : St := child s93 20 1
private def s99 : St := child s98 25 0
private theorem h99 : Dead 215 s99 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s100 : St := child s98 25 1
private theorem h100 : Dead 215 s100 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s101 : St := child s98 25 2
private theorem h101 : Dead 215 s101 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h98 : Dead 215 s98 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h99
  · exact fun _ => h100
  · exact fun _ => h101
private def s102 : St := child s93 20 2
private def s103 : St := child s102 25 0
private theorem h103 : Dead 215 s103 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s104 : St := child s102 25 1
private theorem h104 : Dead 215 s104 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s105 : St := child s102 25 2
private theorem h105 : Dead 215 s105 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h102 : Dead 215 s102 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h103
  · exact fun _ => h104
  · exact fun _ => h105
private theorem h93 : Dead 215 s93 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h94
  · exact fun _ => h98
  · exact fun _ => h102
private theorem h56 : Dead 215 s56 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h57
  · exact fun _ => h81
  · exact fun _ => h93
private theorem h1 : Dead 215 s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h56
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 10 2 ≠ true)=true)) h)
private theorem h0 : Dead 215 s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 215 3 := KS215.initial h0
end Composite215

theorem TargetSums.composite_215 : TargetSums.composite_215.Statement := Composite215.result
