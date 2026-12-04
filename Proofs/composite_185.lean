import TargetSums.Statements

namespace KS185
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
end KS185

namespace KS185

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

end KS185

namespace KS185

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
end KS185

namespace KA185
open KS185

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
        apply KS185.split hp
        · intro e; apply ih; simpa [e] using aa
        · intro ne e; apply ih; simpa [ne,e] using bb
        · intro ne ne' e; apply ih; simpa [ne,ne',e] using cc

def run (n : Nat) (ps : List Nat) := closes (n+1) (domain n) (2^n) (2^n) (2^n) ps

theorem run_sound (n : Nat) (ps : List Nat) (ok : run n ps = true) : ¬TargetSums.Avoidable n 3 :=
  initial (sound _ _ _ _ _ ps ok n)
end KA185

namespace KA185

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

end KA185
namespace KP185
open KS185 KA185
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
  apply KS185.split mem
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
end KP185
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Composite185
open KP185 KA185
private def ps : List Nat := [5,10,15,20,25,30,35,40,45,50,55,60,1,4,6,2,8,12,3,18,16,24,36,7,28,42,14,32,48,9,54,11]
private def s0 : St := start 185
private def s1 : St := child s0 5 0
private def s2 : St := child s1 10 0
private def s3 : St := child s2 15 0
private def s4 : St := child s3 20 0
private def s5 : St := child s4 25 0
private def s6 : St := child s5 30 0
private def s7 : St := child s6 35 0
private def s8 : St := child s7 40 0
private theorem h8 : Dead 185 s8 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s9 : St := child s7 40 1
private theorem h9 : Dead 185 s9 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h7 : Dead 185 s7 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h8
  · exact fun _ => h9
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s7 40 2 ≠ true)=true)) h)
private def s10 : St := child s6 35 1
private def b10 : St := walkForced 1 s10
private def s11 : St := child b10 40 0
private theorem h11 : Dead 185 s11 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s12 : St := child b10 40 1
private theorem h12 : Dead 185 s12 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s13 : St := child b10 40 2
private theorem h13 : Dead 185 s13 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h10 : Dead 185 s10 := by
  apply forced_sound 1
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h11
  · exact fun _ => h12
  · exact fun _ => h13
private theorem h6 : Dead 185 s6 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h7
  · exact fun _ => h10
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s6 35 2 ≠ true)=true)) h)
private def s14 : St := child s5 30 1
private def b14 : St := walkForced 1 s14
private def s15 : St := child b14 35 0
private def s16 : St := child s15 40 0
private theorem h16 : Dead 185 s16 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s17 : St := child s15 40 1
private theorem h17 : Dead 185 s17 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s18 : St := child s15 40 2
private theorem h18 : Dead 185 s18 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h15 : Dead 185 s15 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h16
  · exact fun _ => h17
  · exact fun _ => h18
private def s19 : St := child b14 35 1
private theorem h19 : Dead 185 s19 := checked (fuel:=37) (ps:=ps) (by decide +kernel)
private def s20 : St := child b14 35 2
private theorem h20 : Dead 185 s20 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h14 : Dead 185 s14 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h15
  · exact fun _ => h19
  · exact fun _ => h20
private theorem h5 : Dead 185 s5 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h6
  · exact fun _ => h14
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s5 30 2 ≠ true)=true)) h)
private def s21 : St := child s4 25 1
private def b21 : St := walkForced 1 s21
private def s22 : St := child b21 30 0
private def s23 : St := child s22 35 0
private def s24 : St := child s23 40 0
private def s25 : St := child s24 45 1
private theorem h25 : Dead 185 s25 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private def s26 : St := child s24 45 2
private theorem h26 : Dead 185 s26 := checked (fuel:=30) (ps:=ps) (by decide +kernel)
private theorem h24 : Dead 185 s24 := by
  apply splitAt (p:=45) (by decide +kernel)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s24 45 0 ≠ true)=true)) h)
  · exact fun _ => h25
  · exact fun _ => h26
private def s27 : St := child s23 40 1
private theorem h27 : Dead 185 s27 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s28 : St := child s23 40 2
private theorem h28 : Dead 185 s28 := checked (fuel:=28) (ps:=ps) (by decide +kernel)
private theorem h23 : Dead 185 s23 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h24
  · exact fun _ => h27
  · exact fun _ => h28
private def s29 : St := child s22 35 1
private theorem h29 : Dead 185 s29 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s30 : St := child s22 35 2
private theorem h30 : Dead 185 s30 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h22 : Dead 185 s22 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h23
  · exact fun _ => h29
  · exact fun _ => h30
private def s31 : St := child b21 30 1
private theorem h31 : Dead 185 s31 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s32 : St := child b21 30 2
private theorem h32 : Dead 185 s32 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h21 : Dead 185 s21 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h22
  · exact fun _ => h31
  · exact fun _ => h32
private theorem h4 : Dead 185 s4 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h5
  · exact fun _ => h21
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s4 25 2 ≠ true)=true)) h)
private def s33 : St := child s3 20 1
private def b33 : St := walkForced 1 s33
private def s34 : St := child b33 25 0
private def s35 : St := child s34 30 0
private def s36 : St := child s35 35 0
private def s37 : St := child s36 40 0
private theorem h37 : Dead 185 s37 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s38 : St := child s36 40 1
private theorem h38 : Dead 185 s38 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s39 : St := child s36 40 2
private theorem h39 : Dead 185 s39 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private theorem h36 : Dead 185 s36 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h37
  · exact fun _ => h38
  · exact fun _ => h39
private def s40 : St := child s35 35 1
private theorem h40 : Dead 185 s40 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s41 : St := child s35 35 2
private theorem h41 : Dead 185 s41 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h35 : Dead 185 s35 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h36
  · exact fun _ => h40
  · exact fun _ => h41
private def s42 : St := child s34 30 1
private def b42 : St := walkForced 2 s42
private def s43 : St := child b42 35 0
private theorem h43 : Dead 185 s43 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s44 : St := child b42 35 1
private theorem h44 : Dead 185 s44 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private def s45 : St := child b42 35 2
private theorem h45 : Dead 185 s45 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private theorem h42 : Dead 185 s42 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h43
  · exact fun _ => h44
  · exact fun _ => h45
private def s46 : St := child s34 30 2
private def b46 : St := walkForced 1 s46
private def s47 : St := child b46 35 0
private theorem h47 : Dead 185 s47 := checked (fuel:=40) (ps:=ps) (by decide +kernel)
private def s48 : St := child b46 35 1
private theorem h48 : Dead 185 s48 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s49 : St := child b46 35 2
private theorem h49 : Dead 185 s49 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h46 : Dead 185 s46 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h47
  · exact fun _ => h48
  · exact fun _ => h49
private theorem h34 : Dead 185 s34 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h35
  · exact fun _ => h42
  · exact fun _ => h46
private def s50 : St := child b33 25 1
private theorem h50 : Dead 185 s50 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s51 : St := child b33 25 2
private theorem h51 : Dead 185 s51 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h33 : Dead 185 s33 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h34
  · exact fun _ => h50
  · exact fun _ => h51
private theorem h3 : Dead 185 s3 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h4
  · exact fun _ => h33
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s3 20 2 ≠ true)=true)) h)
private def s52 : St := child s2 15 1
private def b52 : St := walkForced 1 s52
private def s53 : St := child b52 20 0
private def s54 : St := child s53 25 0
private theorem h54 : Dead 185 s54 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s55 : St := child s53 25 1
private theorem h55 : Dead 185 s55 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s56 : St := child s53 25 2
private theorem h56 : Dead 185 s56 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private theorem h53 : Dead 185 s53 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h54
  · exact fun _ => h55
  · exact fun _ => h56
private def s57 : St := child b52 20 1
private def s58 : St := child s57 25 0
private theorem h58 : Dead 185 s58 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s59 : St := child s57 25 1
private theorem h59 : Dead 185 s59 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s60 : St := child s57 25 2
private theorem h60 : Dead 185 s60 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h57 : Dead 185 s57 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h58
  · exact fun _ => h59
  · exact fun _ => h60
private def s61 : St := child b52 20 2
private def s62 : St := child s61 25 0
private theorem h62 : Dead 185 s62 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s63 : St := child s61 25 1
private theorem h63 : Dead 185 s63 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s64 : St := child s61 25 2
private theorem h64 : Dead 185 s64 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h61 : Dead 185 s61 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h62
  · exact fun _ => h63
  · exact fun _ => h64
private theorem h52 : Dead 185 s52 := by
  apply forced_sound 1
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h53
  · exact fun _ => h57
  · exact fun _ => h61
private theorem h2 : Dead 185 s2 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h3
  · exact fun _ => h52
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s2 15 2 ≠ true)=true)) h)
private def s65 : St := child s1 10 1
private def s66 : St := child s65 15 0
private def s67 : St := child s66 20 0
private def s68 : St := child s67 25 0
private def s69 : St := child s68 30 0
private theorem h69 : Dead 185 s69 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s70 : St := child s68 30 1
private theorem h70 : Dead 185 s70 := checked (fuel:=43) (ps:=ps) (by decide +kernel)
private def s71 : St := child s68 30 2
private def b71 : St := walkForced 1 s71
private def s72 : St := child b71 35 0
private def s73 : St := child s72 40 0
private theorem h73 : Dead 185 s73 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s74 : St := child s72 40 1
private theorem h74 : Dead 185 s74 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s75 : St := child s72 40 2
private theorem h75 : Dead 185 s75 := checked (fuel:=39) (ps:=ps) (by decide +kernel)
private theorem h72 : Dead 185 s72 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h73
  · exact fun _ => h74
  · exact fun _ => h75
private def s76 : St := child b71 35 1
private theorem h76 : Dead 185 s76 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private def s77 : St := child b71 35 2
private theorem h77 : Dead 185 s77 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h71 : Dead 185 s71 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h72
  · exact fun _ => h76
  · exact fun _ => h77
private theorem h68 : Dead 185 s68 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h69
  · exact fun _ => h70
  · exact fun _ => h71
private def s78 : St := child s67 25 1
private theorem h78 : Dead 185 s78 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private def s79 : St := child s67 25 2
private theorem h79 : Dead 185 s79 := checked (fuel:=20) (ps:=ps) (by decide +kernel)
private theorem h67 : Dead 185 s67 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h68
  · exact fun _ => h78
  · exact fun _ => h79
private def s80 : St := child s66 20 1
private def b80 : St := walkForced 1 s80
private def s81 : St := child b80 25 0
private def b81 : St := walkForced 1 s81
private def s82 : St := child b81 30 0
private def s83 : St := child s82 35 0
private def s84 : St := child s83 40 0
private theorem h84 : Dead 185 s84 := checked (fuel:=29) (ps:=ps) (by decide +kernel)
private def s85 : St := child s83 40 1
private theorem h85 : Dead 185 s85 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private def s86 : St := child s83 40 2
private theorem h86 : Dead 185 s86 := checked (fuel:=32) (ps:=ps) (by decide +kernel)
private theorem h83 : Dead 185 s83 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h84
  · exact fun _ => h85
  · exact fun _ => h86
private def s87 : St := child s82 35 1
private theorem h87 : Dead 185 s87 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s88 : St := child s82 35 2
private theorem h88 : Dead 185 s88 := checked (fuel:=15) (ps:=ps) (by decide +kernel)
private theorem h82 : Dead 185 s82 := by
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h83
  · exact fun _ => h87
  · exact fun _ => h88
private def s89 : St := child b81 30 1
private def b89 : St := walkForced 1 s89
private def s90 : St := child b89 35 0
private theorem h90 : Dead 185 s90 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s91 : St := child b89 35 1
private theorem h91 : Dead 185 s91 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private def s92 : St := child b89 35 2
private theorem h92 : Dead 185 s92 := checked (fuel:=12) (ps:=ps) (by decide +kernel)
private theorem h89 : Dead 185 s89 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h90
  · exact fun _ => h91
  · exact fun _ => h92
private theorem h81 : Dead 185 s81 := by
  apply forced_sound 1
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h82
  · exact fun _ => h89
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b81 30 2 ≠ true)=true)) h)
private def s93 : St := child b80 25 1
private theorem h93 : Dead 185 s93 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s94 : St := child b80 25 2
private theorem h94 : Dead 185 s94 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h80 : Dead 185 s80 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h81
  · exact fun _ => h93
  · exact fun _ => h94
private def s95 : St := child s66 20 2
private def b95 : St := walkForced 1 s95
private def s96 : St := child b95 25 0
private def s97 : St := child s96 30 0
private theorem h97 : Dead 185 s97 := checked (fuel:=34) (ps:=ps) (by decide +kernel)
private def s98 : St := child s96 30 1
private def b98 : St := walkForced 2 s98
private def s99 : St := child b98 35 0
private def s100 : St := child s99 40 0
private theorem h100 : Dead 185 s100 := checked (fuel:=31) (ps:=ps) (by decide +kernel)
private def s101 : St := child s99 40 1
private theorem h101 : Dead 185 s101 := checked (fuel:=36) (ps:=ps) (by decide +kernel)
private theorem h99 : Dead 185 s99 := by
  apply splitAt (p:=40) (by decide +kernel)
  · exact fun _ => h100
  · exact fun _ => h101
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s99 40 2 ≠ true)=true)) h)
private def s102 : St := child b98 35 1
private theorem h102 : Dead 185 s102 := checked (fuel:=11) (ps:=ps) (by decide +kernel)
private def s103 : St := child b98 35 2
private theorem h103 : Dead 185 s103 := checked (fuel:=10) (ps:=ps) (by decide +kernel)
private theorem h98 : Dead 185 s98 := by
  apply forced_sound 2
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h99
  · exact fun _ => h102
  · exact fun _ => h103
private def s104 : St := child s96 30 2
private def b104 : St := walkForced 1 s104
private def s105 : St := child b104 35 0
private theorem h105 : Dead 185 s105 := checked (fuel:=38) (ps:=ps) (by decide +kernel)
private def s106 : St := child b104 35 1
private theorem h106 : Dead 185 s106 := checked (fuel:=14) (ps:=ps) (by decide +kernel)
private def s107 : St := child b104 35 2
private theorem h107 : Dead 185 s107 := checked (fuel:=13) (ps:=ps) (by decide +kernel)
private theorem h104 : Dead 185 s104 := by
  apply forced_sound 1
  apply splitAt (p:=35) (by decide +kernel)
  · exact fun _ => h105
  · exact fun _ => h106
  · exact fun _ => h107
private theorem h96 : Dead 185 s96 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h97
  · exact fun _ => h98
  · exact fun _ => h104
private def s108 : St := child b95 25 1
private theorem h108 : Dead 185 s108 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s109 : St := child b95 25 2
private theorem h109 : Dead 185 s109 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h95 : Dead 185 s95 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h96
  · exact fun _ => h108
  · exact fun _ => h109
private theorem h66 : Dead 185 s66 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h67
  · exact fun _ => h80
  · exact fun _ => h95
private def s110 : St := child s65 15 1
private def s111 : St := child s110 20 0
private def b111 : St := walkForced 1 s111
private def s112 : St := child b111 25 0
private theorem h112 : Dead 185 s112 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s113 : St := child b111 25 1
private theorem h113 : Dead 185 s113 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h111 : Dead 185 s111 := by
  apply forced_sound 1
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h112
  · exact fun _ => h113
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed b111 25 2 ≠ true)=true)) h)
private def s114 : St := child s110 20 1
private def s115 : St := child s114 25 0
private theorem h115 : Dead 185 s115 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s116 : St := child s114 25 1
private def s117 : St := child s116 30 0
private theorem h117 : Dead 185 s117 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s118 : St := child s116 30 1
private theorem h118 : Dead 185 s118 := checked (fuel:=33) (ps:=ps) (by decide +kernel)
private def s119 : St := child s116 30 2
private theorem h119 : Dead 185 s119 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h116 : Dead 185 s116 := by
  apply splitAt (p:=30) (by decide +kernel)
  · exact fun _ => h117
  · exact fun _ => h118
  · exact fun _ => h119
private def s120 : St := child s114 25 2
private theorem h120 : Dead 185 s120 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h114 : Dead 185 s114 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h115
  · exact fun _ => h116
  · exact fun _ => h120
private def s121 : St := child s110 20 2
private def s122 : St := child s121 25 0
private theorem h122 : Dead 185 s122 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s123 : St := child s121 25 1
private theorem h123 : Dead 185 s123 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s124 : St := child s121 25 2
private theorem h124 : Dead 185 s124 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private theorem h121 : Dead 185 s121 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h122
  · exact fun _ => h123
  · exact fun _ => h124
private theorem h110 : Dead 185 s110 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h111
  · exact fun _ => h114
  · exact fun _ => h121
private def s125 : St := child s65 15 2
private def s126 : St := child s125 20 0
private def s127 : St := child s126 25 0
private theorem h127 : Dead 185 s127 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s128 : St := child s126 25 1
private theorem h128 : Dead 185 s128 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s129 : St := child s126 25 2
private theorem h129 : Dead 185 s129 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h126 : Dead 185 s126 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h127
  · exact fun _ => h128
  · exact fun _ => h129
private def s130 : St := child s125 20 1
private def s131 : St := child s130 25 0
private theorem h131 : Dead 185 s131 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s132 : St := child s130 25 1
private theorem h132 : Dead 185 s132 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private def s133 : St := child s130 25 2
private theorem h133 : Dead 185 s133 := checked (fuel:=16) (ps:=ps) (by decide +kernel)
private theorem h130 : Dead 185 s130 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h131
  · exact fun _ => h132
  · exact fun _ => h133
private def s134 : St := child s125 20 2
private def s135 : St := child s134 25 0
private theorem h135 : Dead 185 s135 := checked (fuel:=18) (ps:=ps) (by decide +kernel)
private def s136 : St := child s134 25 1
private theorem h136 : Dead 185 s136 := checked (fuel:=17) (ps:=ps) (by decide +kernel)
private def s137 : St := child s134 25 2
private theorem h137 : Dead 185 s137 := checked (fuel:=19) (ps:=ps) (by decide +kernel)
private theorem h134 : Dead 185 s134 := by
  apply splitAt (p:=25) (by decide +kernel)
  · exact fun _ => h135
  · exact fun _ => h136
  · exact fun _ => h137
private theorem h125 : Dead 185 s125 := by
  apply splitAt (p:=20) (by decide +kernel)
  · exact fun _ => h126
  · exact fun _ => h130
  · exact fun _ => h134
private theorem h65 : Dead 185 s65 := by
  apply splitAt (p:=15) (by decide +kernel)
  · exact fun _ => h66
  · exact fun _ => h110
  · exact fun _ => h125
private theorem h1 : Dead 185 s1 := by
  apply splitAt (p:=10) (by decide +kernel)
  · exact fun _ => h2
  · exact fun _ => h65
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s1 10 2 ≠ true)=true)) h)
private theorem h0 : Dead 185 s0 := by
  apply splitAt (p:=5) (by decide +kernel)
  · exact fun _ => h1
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 1 ≠ true)=true)) h)
  · exact fun h => False.elim ((of_decide_eq_true (by decide +kernel : decide (allowed s0 5 2 ≠ true)=true)) h)
theorem result : ¬TargetSums.Avoidable 185 3 := KS185.initial h0
end Composite185

theorem TargetSums.composite_185 : TargetSums.composite_185.Statement := Composite185.result
