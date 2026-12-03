import TargetSums.Statements

namespace KS129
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
end KS129

namespace KS129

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

end KS129

namespace KS129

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
end KS129

namespace KA129
open KS129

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
        apply KS129.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA129

namespace KA129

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

end KA129
namespace KP129
open KS129 KA129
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
  apply KS129.split mem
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
end KP129
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite129
open KP129 KA129
private def ps : List Nat := [3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63,43,44,1,86,87,2,85,128,4,5,7]
private def s0 : St := start 129
private def s1 : St := child s0 3 0
private def s2 : St := child s1 6 0
private def s3 : St := child s2 9 0
private def s4 : St := child s3 12 0
private def s5 : St := child s4 15 0
private def s6 : St := child s5 18 0
private theorem h6 : Dead 129 s6 := checked (fuel:=24) (ps:=ps) (by decide +kernel)
private def s7 : St := child s5 18 1
private def b7 : St := walkForced 1 s7
private def s8 : St := child b7 21 0
private theorem h8 : Dead 129 s8 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s9 : St := child b7 21 1
private theorem h9 : Dead 129 s9 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s10 : St := child b7 21 2
private theorem h10 : Dead 129 s10 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h7 : Dead 129 s7 := by
  apply forced_sound 1
  apply splitAt (p:=21) (by decide +kernel)
  · exact fun _ => h8
  · exact fun _ => h9
  · exact fun _ => h10
private theorem h5 : Dead 129 s5 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h7
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 18 2 ≠ true)=true)) h)
private def s11 : St := child s4 15 1
private def b11 : St := walkForced 1 s11
private def s12 : St := child b11 18 0
private theorem h12 : Dead 129 s12 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s13 : St := child b11 18 1
private theorem h13 : Dead 129 s13 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s14 : St := child b11 18 2
private theorem h14 : Dead 129 s14 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h11 : Dead 129 s11 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ => h14
private theorem h4 : Dead 129 s4 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h11
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 15 2 ≠ true)=true)) h)
private def s15 : St := child s3 12 1
private def b15 : St := walkForced 1 s15
private def s16 : St := child b15 15 0
private def s17 : St := child s16 18 0
private theorem h17 : Dead 129 s17 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s18 : St := child s16 18 1
private theorem h18 : Dead 129 s18 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s19 : St := child s16 18 2
private theorem h19 : Dead 129 s19 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h16 : Dead 129 s16 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h17
  · exact fun _ => h18
  · exact fun _ => h19
private def s20 : St := child b15 15 1
private def b20 : St := walkForced 1 s20
private def s21 : St := child b20 18 0
private theorem h21 : Dead 129 s21 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s22 : St := child b20 18 1
private theorem h22 : Dead 129 s22 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s23 : St := child b20 18 2
private theorem h23 : Dead 129 s23 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h20 : Dead 129 s20 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h21
  · exact fun _ => h22
  · exact fun _ => h23
private def s24 : St := child b15 15 2
private def b24 : St := walkForced 1 s24
private def s25 : St := child b24 18 0
private theorem h25 : Dead 129 s25 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s26 : St := child b24 18 1
private theorem h26 : Dead 129 s26 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s27 : St := child b24 18 2
private theorem h27 : Dead 129 s27 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h24 : Dead 129 s24 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h25
  · exact fun _ => h26
  · exact fun _ => h27
private theorem h15 : Dead 129 s15 := by
  apply forced_sound 1
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h20
  · exact fun _ => h24
private theorem h3 : Dead 129 s3 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h15
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 12 2 ≠ true)=true)) h)
private def s28 : St := child s2 9 1
private def b28 : St := walkForced 1 s28
private def s29 : St := child b28 12 0
private def s30 : St := child s29 15 0
private def s31 : St := child s30 18 0
private theorem h31 : Dead 129 s31 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s32 : St := child s30 18 1
private theorem h32 : Dead 129 s32 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s33 : St := child s30 18 2
private theorem h33 : Dead 129 s33 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h30 : Dead 129 s30 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h31
  · exact fun _ => h32
  · exact fun _ => h33
private def s34 : St := child s29 15 1
private def b34 : St := walkForced 1 s34
private def s35 : St := child b34 18 0
private theorem h35 : Dead 129 s35 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s36 : St := child b34 18 1
private theorem h36 : Dead 129 s36 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s37 : St := child b34 18 2
private theorem h37 : Dead 129 s37 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h34 : Dead 129 s34 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h36
  · exact fun _ => h37
private def s38 : St := child s29 15 2
private def b38 : St := walkForced 1 s38
private def s39 : St := child b38 18 0
private theorem h39 : Dead 129 s39 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s40 : St := child b38 18 1
private theorem h40 : Dead 129 s40 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s41 : St := child b38 18 2
private theorem h41 : Dead 129 s41 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h38 : Dead 129 s38 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h39
  · exact fun _ => h40
  · exact fun _ => h41
private theorem h29 : Dead 129 s29 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h30
  · exact fun _ => h34
  · exact fun _ => h38
private def s42 : St := child b28 12 1
private def s43 : St := child s42 15 0
private theorem h43 : Dead 129 s43 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s44 : St := child s42 15 1
private theorem h44 : Dead 129 s44 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s45 : St := child s42 15 2
private theorem h45 : Dead 129 s45 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h42 : Dead 129 s42 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h43
  · exact fun _ => h44
  · exact fun _ => h45
private def s46 : St := child b28 12 2
private def s47 : St := child s46 15 0
private def s48 : St := child s47 18 0
private theorem h48 : Dead 129 s48 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s49 : St := child s47 18 1
private theorem h49 : Dead 129 s49 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s50 : St := child s47 18 2
private theorem h50 : Dead 129 s50 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h47 : Dead 129 s47 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h48
  · exact fun _ => h49
  · exact fun _ => h50
private def s51 : St := child s46 15 1
private theorem h51 : Dead 129 s51 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s52 : St := child s46 15 2
private theorem h52 : Dead 129 s52 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h46 : Dead 129 s46 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h51
  · exact fun _ => h52
private theorem h28 : Dead 129 s28 := by
  apply forced_sound 1
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h29
  · exact fun _ => h42
  · exact fun _ => h46
private theorem h2 : Dead 129 s2 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h28
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 9 2 ≠ true)=true)) h)
private def s53 : St := child s1 6 1
private def s54 : St := child s53 9 0
private def s55 : St := child s54 12 0
private def s56 : St := child s55 15 0
private def s57 : St := child s56 18 0
private theorem h57 : Dead 129 s57 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s58 : St := child s56 18 1
private theorem h58 : Dead 129 s58 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s59 : St := child s56 18 2
private theorem h59 : Dead 129 s59 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h56 : Dead 129 s56 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h57
  · exact fun _ => h58
  · exact fun _ => h59
private def s60 : St := child s55 15 1
private theorem h60 : Dead 129 s60 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s61 : St := child s55 15 2
private def b61 : St := walkForced 1 s61
private def s62 : St := child b61 18 0
private theorem h62 : Dead 129 s62 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s63 : St := child b61 18 1
private theorem h63 : Dead 129 s63 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s64 : St := child b61 18 2
private theorem h64 : Dead 129 s64 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h61 : Dead 129 s61 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h62
  · exact fun _ => h63
  · exact fun _ => h64
private theorem h55 : Dead 129 s55 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h56
  · exact fun _ => h60
  · exact fun _ => h61
private def s65 : St := child s54 12 1
private def b65 : St := walkForced 1 s65
private def s66 : St := child b65 15 0
private def b66 : St := walkForced 1 s66
private def s67 : St := child b66 18 0
private theorem h67 : Dead 129 s67 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private def s68 : St := child b66 18 1
private theorem h68 : Dead 129 s68 := checked (fuel:=35) (ps:=ps) (by decide +kernel)
private theorem h66 : Dead 129 s66 := by
  apply forced_sound 1
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h68
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b66 18 2 ≠ true)=true)) h)
private def s69 : St := child b65 15 1
private theorem h69 : Dead 129 s69 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s70 : St := child b65 15 2
private theorem h70 : Dead 129 s70 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h65 : Dead 129 s65 := by
  apply forced_sound 1
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h66
  · exact fun _ => h69
  · exact fun _ => h70
private def s71 : St := child s54 12 2
private def b71 : St := walkForced 1 s71
private def s72 : St := child b71 15 0
private def s73 : St := child s72 18 0
private theorem h73 : Dead 129 s73 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s74 : St := child s72 18 1
private theorem h74 : Dead 129 s74 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private def s75 : St := child s72 18 2
private theorem h75 : Dead 129 s75 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h72 : Dead 129 s72 := by
  apply splitAt (p:=18) (by decide +kernel)
  · exact fun _ => h73
  · exact fun _ => h74
  · exact fun _ => h75
private def s76 : St := child b71 15 1
private theorem h76 : Dead 129 s76 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s77 : St := child b71 15 2
private theorem h77 : Dead 129 s77 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h71 : Dead 129 s71 := by
  apply forced_sound 1
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h72
  · exact fun _ => h76
  · exact fun _ => h77
private theorem h54 : Dead 129 s54 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h55
  · exact fun _ => h65
  · exact fun _ => h71
private def s78 : St := child s53 9 1
private def s79 : St := child s78 12 0
private def b79 : St := walkForced 1 s79
private def s80 : St := child b79 15 0
private theorem h80 : Dead 129 s80 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s81 : St := child b79 15 1
private theorem h81 : Dead 129 s81 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h79 : Dead 129 s79 := by
  apply forced_sound 1
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h80
  · exact fun _ => h81
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b79 15 2 ≠ true)=true)) h)
private def s82 : St := child s78 12 1
private def s83 : St := child s82 15 0
private theorem h83 : Dead 129 s83 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s84 : St := child s82 15 1
private theorem h84 : Dead 129 s84 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private def s85 : St := child s82 15 2
private theorem h85 : Dead 129 s85 := checked (fuel:=21) (ps:=ps) (by decide +kernel)
private theorem h82 : Dead 129 s82 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h84
  · exact fun _ => h85
private def s86 : St := child s78 12 2
private def s87 : St := child s86 15 0
private theorem h87 : Dead 129 s87 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s88 : St := child s86 15 1
private theorem h88 : Dead 129 s88 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s89 : St := child s86 15 2
private theorem h89 : Dead 129 s89 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h86 : Dead 129 s86 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h87
  · exact fun _ => h88
  · exact fun _ => h89
private theorem h78 : Dead 129 s78 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h79
  · exact fun _ => h82
  · exact fun _ => h86
private def s90 : St := child s53 9 2
private def s91 : St := child s90 12 0
private def s92 : St := child s91 15 0
private theorem h92 : Dead 129 s92 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s93 : St := child s91 15 1
private theorem h93 : Dead 129 s93 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s94 : St := child s91 15 2
private theorem h94 : Dead 129 s94 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h91 : Dead 129 s91 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h92
  · exact fun _ => h93
  · exact fun _ => h94
private def s95 : St := child s90 12 1
private def s96 : St := child s95 15 0
private theorem h96 : Dead 129 s96 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private def s97 : St := child s95 15 1
private theorem h97 : Dead 129 s97 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s98 : St := child s95 15 2
private theorem h98 : Dead 129 s98 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h95 : Dead 129 s95 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h96
  · exact fun _ => h97
  · exact fun _ => h98
private def s99 : St := child s90 12 2
private def s100 : St := child s99 15 0
private theorem h100 : Dead 129 s100 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s101 : St := child s99 15 1
private theorem h101 : Dead 129 s101 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s102 : St := child s99 15 2
private theorem h102 : Dead 129 s102 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h99 : Dead 129 s99 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h100
  · exact fun _ => h101
  · exact fun _ => h102
private theorem h90 : Dead 129 s90 := by
  apply splitAt (p:=12) (by decide +kernel)
  · exact fun _ => h91
  · exact fun _ => h95
  · exact fun _ => h99
private theorem h53 : Dead 129 s53 := by
  apply splitAt (p:=9) (by decide +kernel)
  · exact fun _ => h54
  · exact fun _ => h78
  · exact fun _ => h90
private theorem h1 : Dead 129 s1 := by
  apply splitAt (p:=6) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h53
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 6 2 ≠ true)=true)) h)
private theorem h0 : Dead 129 s0 := by
  apply splitAt (p:=3) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 3 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 3 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 129 3 := KS129.initial h0
end Composite129

theorem TargetSums.composite_129 : TargetSums.composite_129.Statement := Composite129.result
