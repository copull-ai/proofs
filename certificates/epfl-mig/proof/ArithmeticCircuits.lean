set_option genInjectivity false
-- SPDX-License-Identifier: MIT
-- Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs

namespace Columns

theorem distribute (x y z : Nat) : (x+y)*z=x*z+y*z := by
  rw [Nat.mul_comm (x+y), Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

theorem times (x y z : Nat) : x*y*z=x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, ih, Nat.mul_succ y, Nat.mul_add]

theorem exchange (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← times, Nat.mul_comm x y, times]

theorem quad (x y z w : Nat) : x+y+(z+w)=x+z+(y+w) := by
  rw [← Nat.add_assoc, Nat.add_right_comm x y z, Nat.add_assoc]

theorem assocP (x y z : Nat) : x^(y+z) = x^y * x^z := by
  induction z with
  | zero => exact (Nat.mul_one _).symm
  | succ z ih => rw [← Nat.add_assoc, Nat.pow_succ, ih, Nat.pow_succ x z, times]

theorem cancelTail {a b : Nat} (c : Nat) (h : a+c = b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

def Same (m a b : Nat) : Prop := ∃ u v : Nat, a+m*u=b+m*v

theorem sameRefl (m a : Nat) : Same m a a := ⟨0,0,rfl⟩

theorem sameChain {m a b c : Nat} (h : Same m a b) (t : Same m b c) : Same m a c := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨x,y,f⟩ := t
  refine ⟨u+x,y+v,?_⟩
  rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, e, Nat.add_right_comm, f, Nat.add_assoc]

theorem sameAdd {m a b c d : Nat} (p : Same m a b) (q : Same m c d) :
    Same m (a+c) (b+d) := by
  obtain ⟨u,v,e⟩ := p
  obtain ⟨x,y,f⟩ := q
  exact ⟨u+x,v+y,by rw [Nat.mul_add, Nat.mul_add, quad, e, f, quad]⟩

theorem sameCancel {m a b : Nat} (d : Nat) (p : Same m (a+d) (b+d)) : Same m a b := by
  obtain ⟨u,v,e⟩ := p
  rw [Nat.add_right_comm a, Nat.add_right_comm b] at e
  exact ⟨u,v,cancelTail d e⟩

theorem digitLeft {a b m i j : Nat} (h : a < m) (e : a+m*i=b+m*j) : j ≤ i := by
  cases Nat.lt_or_ge i j with
  | inr z => exact z
  | inl z =>
    have t : a+m*i < m*i.succ := by
      rw [Nat.add_comm a, Nat.mul_succ]
      exact Nat.add_lt_add_left h _
    have w := Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left m z)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ b) (e ▸ w : b+m*j < m*j))

theorem sameRange {a b m : Nat} (ha : a < m) (hb : b < m) (p : Same m a b) : a=b := by
  obtain ⟨i,j,e⟩ := p
  have t := Nat.le_antisymm (digitLeft hb e.symm) (digitLeft ha e)
  rw [t] at e
  exact cancelTail _ e

def bit (x : Bool) : Nat := bif x then 1 else 0

def maj (a b c : Bool) : Bool := (a && b) || (b && c) || (c && a)

def parity (a b c : Bool) : Bool := maj (!(maj a b c)) (maj a b (!c)) c

theorem share (a b : Bool) : bit (maj false a b) = bit a * bit b := by
  cases a <;> cases b <;> rfl

theorem fullWeight (a b c : Bool) :
    bit a + bit b + bit c = bit (parity a b c) + 2 * bit (maj a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem halfWeight (a b : Bool) :
    bit a + bit (maj false a b) = bit (maj false a (!b)) + 2 * bit (maj false a b) := by
  cases a <;> cases b <;> rfl

def pin (k : Nat) (x : Bool) := 2^k * bit x

theorem mergeColumn (k : Nat) (a b c : Bool) :
    pin k a + pin k b + pin k c =
    pin k (parity a b c) + pin (k+1) (maj a b c) := by
  unfold pin
  rw [← Nat.mul_add, ← Nat.mul_add, fullWeight, Nat.mul_add, Nat.pow_succ, times]

theorem splitColumn (k : Nat) (a b : Bool) :
    pin k a + pin k (maj false a b) =
    pin k (maj false a (!b)) + pin (k+1) (maj false a b) := by
  unfold pin
  rw [← Nat.mul_add, halfWeight, Nat.mul_add, Nat.pow_succ, times]

theorem expandPair (a b c d B : Nat) :
    (a+B*c)*(b+B*d) = a*b+B*(a*d+c*b)+B^2*(c*d) := by
  rw [distribute, Nat.mul_add a, Nat.mul_add (B*c), exchange a B, times B c b,
    times B c (B*d), exchange c B d, ← times B B, ← Nat.add_assoc,
    Nat.add_assoc (a*b), ← Nat.mul_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem threeProducts (a b c d B : Nat) :
    (a+B*c)*(b+B*d) + B*(a*b+c*d) =
    a*b + B*((a+c)*(b+d)) + B^2*(c*d) := by
  have mid : (a+c)*(b+d) = (a*d+c*b)+(a*b+c*d) := by
    rw [distribute, Nat.mul_add, Nat.mul_add, Nat.add_comm (a*b), quad]
  rw [expandPair, Nat.add_right_comm, Nat.add_assoc (a*b), ← Nat.mul_add, mid]

theorem limitProduct {A D n : Nat} (ha : A < 2^n) (hd : D < 2^n) :
    A*D < 2^(2*n) := by
  rw [Nat.two_mul, assocP]
  exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hd) (Nat.pow_pos (by decide))

theorem splitExact (a b c d B n y : Nat)
    (ha : a+B*c < 2^n) (hb : b+B*d < 2^n) (hy : y < 2^(2*n))
    (p : Same (2^(2*n)) (y+B*(a*b+c*d)) (a*b+B*((a+c)*(b+d))+B^2*(c*d))) :
    y=(a+B*c)*(b+B*d) := by
  rw [← threeProducts] at p
  exact sameRange hy (limitProduct ha hb) (sameCancel _ p)

theorem splitBits (a b c d k n y : Nat)
    (ha : a+2^k*c < 2^n) (hb : b+2^k*d < 2^n) (hy : y < 2^(2*n))
    (p : Same (2^(2*n)) (y+2^k*(a*b+c*d)) (a*b+2^k*((a+c)*(b+d))+(2^k)^2*(c*d))) :
    y=(a+2^k*c)*(b+2^k*d) :=
  splitExact a b c d (2^k) n y ha hb hy p

theorem correction {lo hi lo' hi' L H B base y c m : Nat}
    (l : lo'+lo+1=L) (h : hi'+hi+1=H)
    (k : Same m (c+B*(L+H)) (B*2))
    (e : Same m y (base+(B*(lo'+hi')+c))) :
    Same m (y+B*(lo+hi)) base := by
  have sum : lo'+hi'+(lo+hi)+2=L+H := by
    rw [← h, ← l, quad _ 1, quad lo', Nat.add_assoc, Nat.add_assoc]
  have s := sameAdd e (sameRefl m (B*(lo+hi)))
  rw [Nat.add_assoc base, Nat.add_right_comm (B*(lo'+hi')), ← Nat.mul_add] at s
  apply sameCancel (B*2)
  have f := sameAdd s (sameRefl m (B*2))
  rw [Nat.add_assoc base, Nat.add_right_comm _ c, ← Nat.mul_add, sum, Nat.add_comm _ c] at f
  exact sameChain f (sameAdd (sameRefl _ _) k)

def digits : List Bool → Nat
  | [] => 0
  | x :: xs => bit x + 2 * digits xs

theorem complement (x : List Bool) :
    digits (x.map Bool.not) + digits x + 1 = 2^x.length := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    change bit (!a) + 2*digits (t.map Bool.not) + (bit a + 2*digits t) + 1 = 2^(t.length+1)
    have v : bit (!a) + bit a = 1 := by cases a <;> rfl
    rw [quad,v,← Nat.mul_add,Nat.add_comm 1,Nat.add_assoc,
      Nat.pow_succ,Nat.mul_comm _ 2,← ih,Nat.mul_succ]

theorem returnPart {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem belowRadix {a b r d : Nat} (x : a<b) (y : r<d) :
    d*a+r<d*b := by
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left d (Nat.succ_le_of_lt x))
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left y _

theorem digitBound (x : Bool) : bit x < 2 := by cases x <;> decide

theorem wordBound (x : List Bool) : digits x < 2^x.length := by
  induction x with
  | nil => exact Nat.lt_succ_self 0
  | cons a t ih =>
    change bit a + 2 * digits t < 2^(t.length+1)
    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm _ 2]
    exact belowRadix ih (digitBound a)

def peel (w d : Nat) (s : Bool) := bif s then w-d else w

def divide (d : Nat) : List Bool → Nat × Nat
  | [] => (0,0)
  | x :: t =>
    let p := divide d t
    let w := 2*p.2 + bit x
    let s := decide (d ≤ w)
    (2*p.1 + bit s, peel w d s)

theorem restoreBit (x y z s : Bool) :
    maj x (maj false s (!(maj x y z))) (maj true (!s) (maj (!x) y z)) =
    (bif s then parity x y z else x) := by
  cases x <;> cases y <;> cases z <;> cases s <;> rfl

theorem reducedDigit {d w : Nat} (s : Bool) (a : s = decide (d ≤ w)) :
    w = bit s * d + peel w d s := by
  cases s with
  | false =>
    change w=0*d+w
    rw [Nat.zero_mul, Nat.zero_add]
  | true =>
    have h := of_decide_eq_true a.symm
    change w=1*d+(w-d)
    rw [Nat.one_mul, Nat.add_comm, returnPart h]

theorem reducedRange {d w : Nat} (h : w < d+d) :
    peel w d (decide (d ≤ w)) < d := by
  cases Nat.lt_or_ge w d with
  | inl l => rw [decide_eq_false (Nat.not_le.mpr l)]; exact l
  | inr e =>
    rw [decide_eq_true e]
    apply Nat.lt_of_add_lt_add_right (n:=d)
    change w-d+d < d+d
    rw [returnPart e]
    exact h

theorem clearedHigh {w d b : Nat} (a : d ≤ w) (h : w < d+d) (l : w < b+b) :
    w-d < b := by
  cases Nat.le_total d b with
  | inl e =>
    have r := reducedRange h
    rw [decide_eq_true a] at r
    exact Nat.lt_of_lt_of_le r e
  | inr e =>
    apply Nat.lt_of_add_lt_add_right (n:=d)
    rw [returnPart a]
    exact Nat.lt_of_lt_of_le l (Nat.add_le_add_left e b)

theorem divider (d : Nat) (t : List Bool) :
    digits t = (divide d t).1*d + (divide d t).2 ∧
    (0 < d → (divide d t).2 < d) := by
  induction t with
  | nil =>
    change 0=0*d+0 ∧ (0<d → 0<d)
    exact ⟨by rw [Nat.zero_mul],fun h => h⟩
  | cons x t ih =>
    let q := (divide d t).1
    let r := (divide d t).2
    let w := 2*r+bit x
    let s := decide (d ≤ w)
    change bit x + 2*digits t=(2*q+bit s)*d+peel w d s ∧ (0<d → peel w d s < d)
    constructor
    · have e : digits t = q*d+r := ih.1
      rw [e,Nat.mul_add,Nat.add_comm (bit x),Nat.add_assoc]
      change 2*(q*d)+w=_
      rw [distribute, times 2 q, Nat.add_assoc, ← reducedDigit s (d:=d) (w:=w) rfl]
    · intro hd
      apply reducedRange
      rw [← Nat.two_mul]
      exact belowRadix (ih.2 hd) (digitBound x)

theorem divideZero (t : List Bool) :
    (divide 0 t).1+1=2^t.length ∧ (divide 0 t).2=digits t := by
  have b := (divider 0 t).1
  rw [Nat.mul_zero, Nat.zero_add] at b
  refine ⟨?_,b.symm⟩
  induction t with
  | nil => rfl
  | cons a t ih =>
    change 2*(divide 0 t).1+bit (decide (0 ≤ 2*(divide 0 t).2+bit a))+1=2^(t.length+1)
    rw [decide_eq_true (Nat.zero_le _), Nat.add_assoc, Nat.pow_succ, Nat.mul_comm _ 2]
    have u := (divider 0 t).1
    rw [Nat.mul_zero, Nat.zero_add] at u
    rw [← ih u, Nat.mul_succ]
    rfl

def Rooted (x q r : Nat) : Prop := x = q*q+r ∧ r<2*q+1

theorem squareNext (q : Nat) : (q+1)*(q+1) = q*q+(2*q+1) := by
  rw [distribute, Nat.mul_succ, Nat.one_mul, Nat.add_assoc, Nat.two_mul, Nat.add_assoc]

theorem squareTwice (q : Nat) : (2*q)*(2*q) = 4*(q*q) := by
  rw [times, exchange q 2, ← times]

theorem rootStep {x q r d : Nat} (h : Rooted x q r) (hd : d<4)
    {s : Bool} (flag : s = decide (4*q+1 ≤ 4*r+d)) :
    Rooted (4*x+d) (2*q+bit s) (peel (4*r+d) (4*q+1) s) := by
  have v : 4*x+d = (2*q)*(2*q)+(4*r+d) := by
    rw [h.1,Nat.mul_add,Nat.add_assoc,squareTwice]
  have u : 2*(2*q) = 4*q := by rw [← times]
  cases s with
  | false =>
    change 4*x+d=(2*q)*(2*q)+(4*r+d) ∧ 4*r+d<2*(2*q)+1
    rw [u]
    exact ⟨v,Nat.lt_of_not_ge (of_decide_eq_false flag.symm)⟩
  | true =>
    have l := of_decide_eq_true flag.symm
    change 4*x+d = (2*q+1)*(2*q+1)+(4*r+d-(4*q+1)) ∧ 4*r+d-(4*q+1)<2*(2*q+1)+1
    constructor
    · rw [squareNext, u, Nat.add_assoc, Nat.add_comm (4*q+1), returnPart l]
      exact v
    · apply Nat.lt_of_add_lt_add_right (n:=4*q+1)
      rw [returnPart l]
      have e : 2*(2*q+1)+1+(4*q+1) = 4*(2*q+1) := by
        have z : 4*q+(1+1) = 2*(2*q+1) := by rw [Nat.mul_succ 2, u]
        rw [quad, Nat.add_assoc, z, ← Nat.two_mul, ← times]
      rw [e]
      exact belowRadix h.2 hd

theorem bracket {x q r : Nat} (h : Rooted x q r) :
    q*q ≤ x ∧ x < (q+1)*(q+1) := by
  rw [h.1,squareNext]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩

def digitPair (a : Bool × Bool) : Nat := bit a.1 + 2 * bit a.2

theorem pairSmall (a : Bool × Bool) : digitPair a < 4 := by
  cases a with
  | mk x y => cases x <;> cases y <;> decide

def radixFour : List (Bool × Bool) → Nat
  | [] => 0
  | x :: t => 4 * radixFour t + digitPair x

def leftWord (t : List (Bool × Bool)) := t.map Prod.fst

def rightWord (t : List (Bool × Bool)) := t.map Prod.snd

def ripple : List (Bool × Bool) → Bool → List Bool × Bool
  | [], c => ([],c)
  | p :: t, c =>
    let r := ripple t (maj p.1 p.2 c)
    (parity p.1 p.2 c :: r.1, r.2)

theorem rowLength (t : List (Bool × Bool)) (c : Bool) :
    (ripple t c).1.length = t.length := by
  induction t generalizing c with
  | nil => rfl
  | cons p t ih => exact congrArg Nat.succ (ih (maj p.1 p.2 c))

theorem leftLength (t : List (Bool × Bool)) : (leftWord t).length=t.length := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem rightLength (t : List (Bool × Bool)) : (rightWord t).length=t.length := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem rowCalc (a b c : Bool) (x y z h : Nat)
    (e : x+y+bit (maj a b c)=z+h) :
    bit a+2*x+(bit b+2*y)+bit c = bit (parity a b c)+2*z+2*h := by
  rw [quad, Nat.add_right_comm, fullWeight, Nat.add_assoc, ← Nat.mul_add 2 x,
    ← Nat.mul_add, Nat.add_comm (bit (maj a b c)), e, Nat.mul_add, Nat.add_assoc]

theorem rippleTotal (t : List (Bool × Bool)) (c : Bool) :
    digits (leftWord t)+digits (rightWord t)+bit c =
    digits (ripple t c).1 + 2^t.length * bit (ripple t c).2 := by
  induction t generalizing c with
  | nil =>
    change 0+0+bit c=0+1*bit c
    rw [Nat.one_mul]
  | cons p t ih =>
    let r := ripple t (maj p.1 p.2 c)
    change bit p.1+2*digits (leftWord t)+(bit p.2+2*digits (rightWord t))+bit c =
      bit (parity p.1 p.2 c)+2*digits r.1+2^(t.length+1)*bit r.2
    rw [Nat.pow_succ,Nat.mul_comm _ 2,times 2]
    exact rowCalc _ _ _ _ _ _ _ (ih _)

def masked (x y z s : Bool) : Bool :=
  maj x (maj false s (!(maj x y z))) (maj true (!s) (maj (!x) y z))

def restore (s : Bool) : List (Bool × Bool) → Bool → List Bool
  | [], _ => []
  | p :: t, c => masked p.1 p.2 c s :: restore s t (maj p.1 p.2 c)

theorem restored (t : List (Bool × Bool)) (c s : Bool) :
    restore s t c = (bif s then (ripple t c).1 else leftWord t) := by
  induction t generalizing c with
  | nil => cases s <;> rfl
  | cons p t ih =>
    change masked p.1 p.2 c s :: restore s t (maj p.1 p.2 c) = _
    rw [ih, show masked p.1 p.2 c s = (bif s then parity p.1 p.2 c else p.1) from restoreBit _ _ _ _]
    cases s <;> rfl

theorem difference {w d b v : Nat} {s : Bool}
    (l : v < b) (h : w+b=v+b*bit s+d) :
    s=decide (d ≤ w) ∧ (s=true → v=w-d) := by
  cases s with
  | false =>
    change w+b=v+b*0+d at h
    rw [Nat.mul_zero,Nat.add_zero] at h
    have e := Nat.add_lt_add_right l d
    rw [← h, Nat.add_comm b d] at e
    have r := Nat.lt_of_add_lt_add_right e
    exact ⟨(decide_eq_false (Nat.not_le.mpr r)).symm,fun f => nomatch f⟩
  | true =>
    change w+b=v+b*1+d at h
    rw [Nat.mul_one,Nat.add_right_comm v] at h
    have e := cancelTail b h
    have z : d ≤ w := e.symm ▸ Nat.le_add_left _ _
    exact ⟨(decide_eq_true z).symm,fun _ => cancelTail d (e.symm.trans (returnPart z).symm)⟩

theorem subtractRow (t : List (Bool × Bool)) :
    let w := digits (leftWord t)
    let d := digits ((rightWord t).map Bool.not)
    let r := ripple t true
    r.2 = decide (d ≤ w) ∧ (r.2=true → digits r.1=w-d) := by
  have v := rippleTotal t true
  have a := complement (rightWord t)
  rw [rightLength, Nat.add_comm (digits _)] at a
  apply difference (b:=2^t.length) (by rw [← rowLength t true]; exact wordBound _)
  rw [← v, ← a]
  change _ = _ + 1 + _
  rw [Nat.add_right_comm (digits (rightWord t)), Nat.add_assoc (digits (leftWord _)) (digits (rightWord _)),
    Nat.add_assoc, Nat.add_assoc (digits (leftWord t)) (digits (rightWord t)+1), Nat.add_assoc]

def gateRow (x : Bool) (t : List Bool) := t.map (maj false x)

theorem gateTotal (x : Bool) (t : List Bool) :
    digits (gateRow x t) = bit x * digits t := by
  induction t with
  | nil => rfl
  | cons y ys ih =>
    change bit (maj false x y) + 2 * digits (gateRow x ys) =
      bit x * (bit y + 2 * digits ys)
    rw [share, ih, Nat.mul_add, exchange 2]

def rectangle : List Bool → List Bool → Nat
  | [], _ => 0
  | a :: x, y => digits (gateRow a y) + 2 * rectangle x y

theorem rectangleTotal (x y : List Bool) :
    rectangle x y = digits x * digits y := by
  induction x with
  | nil => exact (Nat.zero_mul _).symm
  | cons a t ih =>
    change digits (gateRow a y) + 2 * rectangle t y =
      (bit a + 2 * digits t) * digits y
    rw [gateTotal, ih, distribute, times]

def triangle : List Bool → Nat
  | [] => 0
  | a :: t => bit a + 4 * (digits (gateRow a t) + triangle t)

theorem triangleTotal (x : List Bool) :
    triangle x = digits x * digits x := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    have u : bit a * bit a = bit a := by cases a <;> rfl
    change bit a + 4 * (digits (gateRow a t) + triangle t) =
      (bit a + 2 * digits t) * (bit a + 2 * digits t)
    rw [gateTotal, ih, expandPair, u, Nat.mul_comm (digits t) (bit a),
        ← Nat.two_mul, ← times 2 2, Nat.mul_add, Nat.add_assoc]

theorem splitWired (a b c d k n : Nat) (lo hi out : List Bool)
    (adjust : Nat) (ha : a+2^k*c < 2^n) (hb : b+2^k*d < 2^n)
    (width : out.length = 2*n)
    (low : digits lo = a*b) (high : digits hi = c*d)
    (offset : Same (2^(2*n)) (adjust+2^k*(2^lo.length+2^hi.length)) (2^k*2))
    (rows : Same (2^(2*n)) (digits out)
      (a*b+2^k*((a+c)*(b+d))+(2^k)^2*(c*d)+
        (2^k*(digits (lo.map Bool.not)+digits (hi.map Bool.not))+adjust))) :
    digits out = (a+2^k*c)*(b+2^k*d) := by
  have bound := wordBound out
  rw [width] at bound
  have eq := correction (complement lo) (complement hi) offset rows
  rw [low,high] at eq
  exact splitBits _ _ _ _ _ _ _ ha hb bound eq

theorem clipTest {n v w d : Nat} (hi : Nat) (hw : w<n) (e : d=v+n*hi)
    {c : Bool} (flag : c=decide (v ≤ w)) :
    maj c (!(decide (0<hi))) false = decide (d ≤ w) := by
  cases hi with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at e
    rw [e, ← flag]
    cases c <;> rfl
  | succ h =>
    have u : n ≤ v+n*h.succ := by
      rw [Nat.mul_succ]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have p : w<d := by rw [e]; exact Nat.lt_of_lt_of_le hw u
    rw [decide_eq_true (Nat.zero_lt_succ h),decide_eq_false (Nat.not_le.mpr p)]
    cases c <;> rfl

theorem selected (t : List (Bool × Bool)) (s : Bool)
    (ok : s = decide (digits ((rightWord t).map Bool.not) ≤ digits (leftWord t))) :
    digits (restore s t true) =
      peel (digits (leftWord t)) (digits ((rightWord t).map Bool.not)) s := by
  rw [restored]
  cases s with
  | false => rfl
  | true => exact (subtractRow t).2 ((subtractRow t).1.trans ok.symm)

theorem restoreRow (t : List (Bool × Bool)) (d hi : Nat)
    (e : d = digits ((rightWord t).map Bool.not) + 2^t.length*hi) :
    let w := digits (leftWord t)
    let s := maj (ripple t true).2 (!(decide (0<hi))) false
    s = decide (d ≤ w) ∧ digits (restore s t true) = peel w d s := by
  have hw := wordBound (leftWord t)
  rw [leftLength] at hw
  have b := clipTest hi hw e (subtractRow t).1
  refine ⟨b,?_⟩
  cases hi with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at e
    rw [e] at b
    subst d
    exact selected _ _ b
  | succ i =>
    have z : maj (ripple t true).2 (!(decide (0<i.succ))) false = false := by
      rw [decide_eq_true (Nat.zero_lt_succ i)]
      cases (ripple t true).2 <;> rfl
    rw [z, restored]
    rfl

theorem topRestore (b d w : Nat) (hw : w<b+b) (hw' : 0<d → w<d+d) :
    let s := decide (d ≤ w)
    maj (decide (b ≤ w)) (!s) (decide (d=0)) = decide (b ≤ peel w d s) := by
  cases Nat.eq_zero_or_pos d with
  | inl z =>
    subst d
    dsimp only
    rw [decide_eq_true (Nat.zero_le w)]
    change maj (decide (b ≤ w)) false true = decide (b ≤ w)
    cases decide (b ≤ w) <;> rfl
  | inr h =>
    have t : ¬d=0 := fun p => Nat.not_lt_of_ge (Nat.le_of_eq p) h
    dsimp only
    rw [decide_eq_false t]
    cases Nat.lt_or_ge w d with
    | inl e =>
      rw [decide_eq_false (Nat.not_le.mpr e)]
      change maj (decide (b ≤ w)) true false = decide (b ≤ w)
      cases decide (b ≤ w) <;> rfl
    | inr e =>
      rw [decide_eq_true e,show peel w d true = w-d from rfl,decide_eq_false (Nat.not_le.mpr (clearedHigh e (hw' h) hw))]
      cases decide (b ≤ w) <;> rfl

def capPair (z : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => [(z,true)]
  | a :: t => a :: capPair z t

theorem capLeft (t : List (Bool × Bool)) (z : Bool) :
    digits (leftWord (capPair z t)) = digits (leftWord t) + 2^t.length * bit z := by
  induction t with
  | nil =>
    change bit z + 2*0 = 0 + 1 * bit z
    rw [Nat.one_mul, Nat.zero_add]; rfl
  | cons a t ih =>
    change bit a.1 + 2 * digits (leftWord (capPair z t)) =
      bit a.1 + 2 * digits (leftWord t) + 2^(t.length+1) * bit z
    rw [ih, Nat.mul_add, Nat.add_assoc, Nat.pow_succ, Nat.mul_comm _ 2, times]

theorem capRight (t : List (Bool × Bool)) (z : Bool) :
    digits ((rightWord (capPair z t)).map Bool.not) = digits ((rightWord t).map Bool.not) := by
  induction t with
  | nil => rfl
  | cons a t ih => exact congrArg (fun x => bit (!a.2) + 2*x) ih

theorem capCarry (t : List (Bool × Bool)) (z c : Bool) :
    (ripple (capPair z t) c).2 = maj z (ripple t c).2 true := by
  induction t generalizing c with
  | nil => cases z <;> cases c <;> rfl
  | cons a t ih => exact ih (maj a.1 a.2 c)

def trial (lo hi z : Bool) (t : List (Bool × Bool)) :=
  (lo,false) :: (hi,true) :: capPair z t

theorem trialRight (lo hi z : Bool) (t : List (Bool × Bool)) :
    digits ((rightWord (trial lo hi z t)).map Bool.not) =
    4*digits ((rightWord t).map Bool.not)+1 := by
  change 1 + 2 * (0 + 2 * digits ((rightWord (capPair z t)).map Bool.not)) = _
  rw [capRight, Nat.zero_add, ← times, Nat.add_comm]

theorem trialLeft (lo hi z : Bool) (t : List (Bool × Bool)) :
    digits (leftWord (trial lo hi z t)) =
    4*(digits (leftWord t)+2^t.length * bit z)+digitPair (lo,hi) := by
  change bit lo + 2 * (bit hi + 2 * digits (leftWord (capPair z t))) =
    4*_ + (bit lo + 2 * bit hi)
  rw [capLeft, Nat.mul_add, ← Nat.add_assoc, ← times, Nat.add_comm]

def trigger (lo hi z : Bool) (t : List (Bool × Bool)) :=
  maj z (ripple t (maj lo hi true)).2 true

theorem trialCarry (lo hi z : Bool) (t : List (Bool × Bool)) :
    (ripple (trial lo hi z t) true).2 = trigger lo hi z t := by
  change (ripple (capPair z t) (maj hi true (maj lo false true))).2 = _
  rw [capCarry, show maj hi true (maj lo false true) = maj lo hi true by
    cases lo <;> cases hi <;> rfl]
  rfl

theorem triggerTest (lo hi z : Bool) (t : List (Bool × Bool)) :
    trigger lo hi z t = decide (4 * digits ((rightWord t).map Bool.not) + 1 ≤
      4 * (digits (leftWord t) + 2^t.length * bit z) + digitPair (lo,hi)) := by
  have e := (subtractRow (trial lo hi z t)).1
  rw [trialLeft, trialRight, trialCarry] at e
  exact e

theorem capPeel (t : List (Bool × Bool)) (s c z : Bool) :
    digits (restore s (capPair z t) c) =
    digits (restore s t c) + 2^t.length * bit (masked z true (ripple t c).2 s) := by
  induction t generalizing c with
  | nil =>
    change bit (masked z true c s) + 2*0 = 0 + 1 * bit (masked z true c s)
    rw [Nat.one_mul, Nat.zero_add]; rfl
  | cons a t ih =>
    change bit (masked a.1 a.2 c s) + 2 * digits (restore s (capPair z t) (maj a.1 a.2 c)) =
      bit (masked a.1 a.2 c s) + 2 * digits (restore s t (maj a.1 a.2 c)) +
      2^(t.length+1) * bit (masked z true (ripple t (maj a.1 a.2 c)).2 s)
    rw [ih, Nat.mul_add, Nat.add_assoc, Nat.pow_succ, Nat.mul_comm _ 2, times]

def lowCell (lo s : Bool) := maj (maj s (!lo) false) (maj (!s) lo false) true

def highCell (lo hi s : Bool) := parity hi (maj s (!lo) false) false

def bodyRow (lo hi s : Bool) (t : List (Bool × Bool)) :=
  lowCell lo s :: highCell lo hi s :: restore s t (maj lo hi true)

theorem lowPair (lo hi s : Bool) (x : Nat) :
    bit (masked lo false true s) + 2 * (bit (masked hi true (maj lo false true) s) + 2*x) =
    bit (lowCell lo s) + 2 * (bit (highCell lo hi s) + 2*x) := by
  cases lo <;> cases hi <;> cases s <;> rfl

theorem rowExtra (lo hi z s : Bool) (t : List (Bool × Bool)) :
    ∃ b, digits (restore s (trial lo hi z t) true) =
      digits (bodyRow lo hi s t) + (4 * 2^t.length) * b := by
  refine ⟨bit (masked z true (ripple t (maj lo hi true)).2 s),?_⟩
  change bit (masked lo false true s) + 2 * (bit (masked hi true (maj lo false true) s) +
    2 * digits (restore s (capPair z t) (maj hi true (maj lo false true)))) =
    bit (lowCell lo s) + 2 * (bit (highCell lo hi s) + 2 * digits (restore s t (maj lo hi true))) + _
  rw [lowPair,show maj hi true (maj lo false true) = maj lo hi true by
    cases lo <;> cases hi <;> rfl, capPeel, Nat.mul_add, Nat.add_assoc, Nat.mul_add 2 (bit _), Nat.mul_add,
    times 4, show 4=2*2 from rfl, times 2 2, Nat.mul_add 2 (2 * _), Nat.add_assoc (2 * bit _)]

theorem rootTrial (lo hi z : Bool) (t : List (Bool × Bool)) (x : Nat)
    (h : Rooted x (digits ((rightWord t).map Bool.not))
      (digits (leftWord t)+2^t.length*bit z)) :
    let s := trigger lo hi z t
    Rooted (4*x+digitPair (lo,hi)) (2*digits ((rightWord t).map Bool.not)+bit s)
      (digits (bodyRow lo hi s t)) := by
  let s := trigger lo hi z t
  let q := digits ((rightWord t).map Bool.not)
  have f := triggerTest lo hi z t
  have b := rootStep h (pairSmall (lo,hi)) f
  have w := selected (trial lo hi z t) s
  rw [trialLeft, trialRight] at w
  rw [← w f] at b
  obtain ⟨v,e⟩ := rowExtra lo hi z s t
  have u : q < 2^t.length := by
    have e := complement (rightWord t)
    rw [rightLength] at e
    rw [← e]
    exact Nat.lt_succ_of_le (Nat.le_add_right q _)
  have hq : 2*q+bit s < 2*2^t.length := belowRadix u (digitBound s)
  have hx : digits (restore s (trial lo hi z t) true) < 4*2^t.length := by
    have r := belowRadix hq (show 1<2 from Nat.lt_succ_self 1)
    rw [← times] at r
    exact Nat.lt_trans b.2 r
  have g : digits (restore s (trial lo hi z t) true) = digits (bodyRow lo hi s t) := by
    cases v with
    | zero => rw [e,Nat.mul_zero,Nat.add_zero]
    | succ k =>
      rw [e,Nat.mul_succ,← Nat.add_assoc] at hx
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ _) hx)
  rw [g] at b
  exact b

def pairDiv : List Bool → List Bool → List (Bool × Bool) × List Bool
  | [], d => ([], d)
  | a :: t, d =>
    let b := pairDiv t d.tail
    ((a, !(d.headD false)) :: b.1, b.2)

theorem leftDiv (x d : List Bool) : leftWord (pairDiv x d).1 = x := by
  induction x generalizing d with
  | nil => rfl
  | cons a t ih =>
    change a :: leftWord (pairDiv t d.tail).1 = a :: t
    rw [ih]

theorem rightDiv (x d : List Bool) :
    digits d = digits ((rightWord (pairDiv x d).1).map Bool.not) +
      2^(pairDiv x d).1.length * digits (pairDiv x d).2 := by
  induction x generalizing d with
  | nil =>
    change digits d = 0 + 1 * digits d
    rw [Nat.one_mul,Nat.zero_add]
  | cons a t ih =>
    let q := pairDiv t d.tail
    have e : digits d = bit (!(!(d.headD false))) + 2 * digits d.tail := by
      cases d with
      | nil => rfl
      | cons b l => cases b <;> rfl
    change digits d = bit (!(!(d.headD false))) + 2 * digits ((rightWord q.1).map Bool.not) +
      2^(q.1.length+1) * digits q.2
    rw [e, ih, Nat.mul_add, Nat.add_assoc, Nat.pow_succ,Nat.mul_comm _ 2,times 2]

def anyHigh : List Bool → Bool
  | [] => false
  | a :: t => maj a (anyHigh t) true

theorem anyHighTest (x : List Bool) : anyHigh x = decide (0 < digits x) := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    change maj a (anyHigh t) true = decide (0 < bit a + 2 * digits t)
    rw [ih]
    cases a with
    | true =>
      rw [decide_eq_true (Nat.lt_of_lt_of_le (show 0<bit true from Nat.lt_succ_self 0)
        (Nat.le_add_right _ _))]
      cases decide (0 < digits t) <;> rfl
    | false =>
      cases digits t with
      | zero => rfl
      | succ n =>
        rw [decide_eq_true (Nat.zero_lt_succ n),Nat.mul_succ,
          decide_eq_true (show 0<bit false+(2*n+2) from Nat.zero_lt_succ _)]
        rfl

def divLane (d x : List Bool) : Bool × List Bool :=
  let p := pairDiv x d
  let s := maj (ripple p.1 true).2 (!(anyHigh p.2)) false
  (s, restore s p.1 true)

theorem divLaneValue (d x : List Bool) :
    (divLane d x).1 = decide (digits d ≤ digits x) ∧
    digits (divLane d x).2 = peel (digits x) (digits d) (divLane d x).1 := by
  have h := restoreRow (pairDiv x d).1 (digits d) (digits (pairDiv x d).2) (rightDiv x d)
  dsimp only at h
  rw [leftDiv, ← anyHighTest] at h
  exact h

def longRow (d : List Bool) : List Bool → List Bool × List Bool
  | [] => ([],[])
  | a :: t =>
    let p := longRow d t
    let r := divLane d (a :: p.2)
    (r.1 :: p.1, r.2)

theorem longRowValue (d x : List Bool) :
    digits (longRow d x).1 = (divide (digits d) x).1 ∧
    digits (longRow d x).2 = (divide (digits d) x).2 := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    let w := 2 * (divide (digits d) t).2 + bit a
    let v := divLane d (a :: (longRow d t).2)
    have e : digits (a :: (longRow d t).2) = w := by
      change bit a + 2 * digits (longRow d t).2 = _
      rw [ih.2,Nat.add_comm]
    have b := divLaneValue d (a :: (longRow d t).2)
    rw [e] at b
    change bit v.1 + 2 * digits (longRow d t).1 =
      2 * (divide (digits d) t).1 + bit (decide (digits d ≤ w)) ∧
      digits v.2 = peel w (digits d) (decide (digits d ≤ w))
    rw [ih.1,Nat.add_comm (bit _),← b.1]
    exact ⟨rfl,b.2⟩

theorem divideWords (d x : List Bool) :
    digits x = digits (longRow d x).1 * digits d + digits (longRow d x).2 ∧
    (0 < digits d → digits (longRow d x).2 < digits d) ∧
    (digits d = 0 → digits (longRow d x).1 + 1 = 2^x.length ∧
      digits (longRow d x).2 = digits x) := by
  have v := longRowValue d x
  rw [v.1,v.2]
  have e := divider (digits d) x
  refine ⟨e.1,e.2,?_⟩
  intro z
  rw [z]
  exact divideZero x

def pairRad : List Bool → List Bool → List (Bool × Bool) × Bool
  | [], r => ([], r.headD false)
  | b :: t, r =>
    let p := pairRad t r.tail
    ((r.headD false, !b) :: p.1, p.2)

theorem radWidth (q r : List Bool) :
    (pairRad q r).1.length = q.length := by
  induction q generalizing r with
  | nil => rfl
  | cons a t ih => exact congrArg Nat.succ (ih r.tail)

theorem radRight (q r : List Bool) :
    (rightWord (pairRad q r).1).map Bool.not = q := by
  induction q generalizing r with
  | nil => rfl
  | cons a t ih =>
    change (!(!a)) :: (rightWord (pairRad t r.tail).1).map Bool.not = a :: t
    rw [ih]
    cases a <;> rfl

theorem radLeft (q r : List Bool) (n : r.length = q.length + 1) :
    digits (leftWord (pairRad q r).1) +
      2^(pairRad q r).1.length * bit (pairRad q r).2 = digits r := by
  induction q generalizing r with
  | nil =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion (show 0=1 from n))
    | cons a t =>
      cases t with
      | nil =>
        change 0+1*bit a=bit a+2*0
        rw [Nat.one_mul,Nat.zero_add]; rfl
      | cons b l => exact False.elim (Nat.noConfusion (show l.length+1=0 from Nat.succ.inj n))
  | cons a t ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion (show 0=t.length+2 from n))
    | cons b l =>
      let p := pairRad t l
      change bit b + 2 * digits (leftWord p.1) +
        2^(p.1.length+1) * bit p.2 = bit b + 2 * digits l
      rw [← ih l (Nat.succ.inj n), Nat.mul_add, Nat.add_assoc, Nat.pow_succ,
        Nat.mul_comm _ 2,times 2]

def rootLanes : List (Bool × Bool) → List Bool × List Bool
  | [] => ([],[false])
  | a :: t =>
    let v := rootLanes t
    let p := pairRad v.1 v.2
    let b := trigger a.1 a.2 p.2 p.1
    (b :: v.1, bodyRow a.1 a.2 b p.1)

theorem restoreWidth (t : List (Bool × Bool)) (s c : Bool) :
    (restore s t c).length = t.length := by
  rw [restored]
  cases s with
  | false => exact leftLength _
  | true => exact rowLength _ _

theorem laneWidth (t : List (Bool × Bool)) :
    (rootLanes t).2.length = (rootLanes t).1.length+1 := by
  cases t with
  | nil => rfl
  | cons a t =>
    let v := rootLanes t
    let p := pairRad v.1 v.2
    let b := trigger a.1 a.2 p.2 p.1
    change (restore b p.1 (maj a.1 a.2 true)).length + 2 = v.1.length+2
    rw [restoreWidth,radWidth]

theorem laneValue (t : List (Bool × Bool)) :
    Rooted (radixFour t) (digits (rootLanes t).1) (digits (rootLanes t).2) := by
  induction t with
  | nil => exact ⟨rfl,Nat.lt_succ_self 0⟩
  | cons a t ih =>
    let v := rootLanes t
    let p := pairRad v.1 v.2
    let b := trigger a.1 a.2 p.2 p.1
    have r := rootTrial a.1 a.2 p.2 p.1 (radixFour t)
    dsimp only at r
    rw [radRight,radLeft _ _ (laneWidth t)] at r
    change Rooted (4*radixFour t+digitPair a)
      (bit b + 2 * digits v.1) (digits (bodyRow a.1 a.2 b p.1))
    rw [Nat.add_comm (bit _)]
    exact r ih

theorem rootWords (t : List (Bool × Bool)) :
    digits (rootLanes t).1 * digits (rootLanes t).1 ≤ radixFour t ∧
    radixFour t < (digits (rootLanes t).1+1)*(digits (rootLanes t).1+1) :=
  bracket (laneValue t)

theorem distanceWords (x y : List Bool) (t s : List (Bool × Bool))
    (a : digits (leftWord t) = triangle x)
    (b : digits (rightWord t) = triangle y)
    (w : radixFour s = digits (ripple t false).1) :
    digits x * digits x + digits y * digits y =
        radixFour s + 2^t.length * bit (ripple t false).2 ∧
    radixFour s < 2^t.length ∧
    digits (rootLanes s).1 * digits (rootLanes s).1 ≤ radixFour s ∧
    radixFour s < (digits (rootLanes s).1+1)*(digits (rootLanes s).1+1) := by
  refine ⟨?_,?_,rootWords s⟩
  · have eq := rippleTotal t false
    rw [a,b,triangleTotal,triangleTotal,← w] at eq
    exact eq
  · have h := wordBound (ripple t false).1
    rw [rowLength,← w] at h
    exact h

end Columns
namespace Circuit

abbrev Bits := List Bool
abbrev Frame (α : Type) := Nat → α

structure Cell where
  pin : Nat
  low : Nat
  high : Nat

structure Net where
  cells : List Cell
  outputs : List Nat

def put {α : Type} (w : Frame α) (k : Nat) (b : α) : Frame α :=
  fun i => if i = k then b else w i

def extend {α : Type} (mux : α → α → α → α) :
    List Cell → Nat → Frame α → Frame α
  | [], _, w => w
  | c :: cs, k, w =>
    extend mux cs (k+1) (put w k (mux (w c.pin) (w c.low) (w c.high)))

def start {α : Type} (z : α) : List α → Frame α
  | [], _ => z
  | b :: _, 0 => b
  | _ :: bs, i+1 => start z bs i

def gather {α : Type} (w : Frame α) : List Nat → List α
  | [] => []
  | i :: is => w i :: gather w is

def select (p lo hi : Bool) : Bool := bif p then hi else lo

def eval (g : Net) (xs : Bits) : Bits :=
  gather (extend select g.cells (xs.length+2) (start false (false::true::xs))) g.outputs

def agree (x y : Bool) : Bool := bif x then y else !y

def equalBits : Bits → Bits → Bool
  | [] => fun ys => match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs => fun ys => match ys with
    | [] => false
    | y :: tail => agree x y && equalBits xs tail

def together (f : Bool → Bool) : Bool := f false && f true

def every : Nat → (Bits → Bool) → Bool
  | 0, f => f []
  | n+1, f => together fun b => every n (fun xs => f (b :: xs))

def exhaustive (n : Nat) (g h : Net) : Bool :=
  every n fun xs => equalBits (eval g xs) (eval h xs)

end Circuit
namespace Circuit

theorem atBit {f : Bool → Bool} (h : together f = true) (b : Bool) : f b = true := by
  unfold together at h
  cases e : f false
  · rw [e] at h
    cases h
  · rw [e] at h
    cases b
    · exact e
    · exact h

theorem ofAgreement {x y : Bool} (t : agree x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases t

theorem ofBits {x y : Bits} (t : equalBits x y = true) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => cases t
  | cons a xs ih =>
    cases y with
    | nil => cases t
    | cons b ys =>
      change (agree a b && equalBits xs ys) = true at t
      cases h : agree a b with
      | false => rw [h] at t; cases t
      | true =>
        rw [h] at t
        rw [ofAgreement h, ih t]

theorem testAt {n : Nat} {f : Bits → Bool} (pass : every n f = true)
    (xs : Bits) (len : xs.length = n) : f xs = true := by
  induction xs generalizing n f with
  | nil => cases len; exact pass
  | cons a xs ih =>
    cases len
    exact ih (atBit pass a) rfl

theorem allInputs {n : Nat} {g h : Net} (pass : exhaustive n g h = true)
    (xs : Bits) (len : xs.length = n) : eval g xs = eval h xs :=
  ofBits (testAt pass xs len)

end Circuit
namespace Circuit

def pack {α : Type} (mux : α → α → α → α) (z u : α) (g : Net) (xs : List α) : List α :=
  gather (extend mux g.cells (xs.length+2) (start z (z::u::xs))) g.outputs

variable {α : Type} {pick : α → Bool}

theorem putAt {a : Frame α} {b : Frame Bool} (k : Nat) (x : α) (y : Bool)
    (old : ∀ i, pick (a i) = b i) (one : pick x = y) (i : Nat) :
    pick (put a k x i) = put b k y i := by
  unfold put
  by_cases e : i = k
  · rw [ite_eq_left e, ite_eq_left e]; exact one
  · rw [ite_eq_right e, ite_eq_right e]; exact old i

theorem extendAt {mux : α → α → α → α}
    (law : ∀ p x y, pick (mux p x y) = select (pick p) (pick x) (pick y))
    (cs : List Cell) (k : Nat) (a : Frame α) (b : Frame Bool)
    (old : ∀ i, pick (a i) = b i) (i : Nat) :
    pick (extend mux cs k a i) = extend select cs k b i := by
  induction cs generalizing k a b with
  | nil => exact old i
  | cons c cs ih =>
    rw [extend, extend]
    apply ih
    apply putAt _ _ _ old
    rw [law, old, old, old]

theorem startAt (z : α) (hz : pick z = false) (xs : List α) (i : Nat) :
    pick (start z xs i) = start false (xs.map pick) i := by
  induction xs generalizing i with
  | nil => exact hz
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem gatherAt (a : Frame α) (b : Frame Bool)
    (rel : ∀ i, pick (a i) = b i) (ids : List Nat) :
    (gather a ids).map pick = gather b ids := by
  induction ids with
  | nil => rfl
  | cons i is ih => rw [gather,gather,List.map_cons,rel,ih]

theorem mappedLength (f : α → Bool) (xs : List α) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs h => exact congrArg Nat.succ h

theorem packAt {z u : α} {mux : α → α → α → α}
    (hz : pick z = false) (hu : pick u = true)
    (law : ∀ p x y, pick (mux p x y) = select (pick p) (pick x) (pick y))
    (g : Net) (xs : List α) :
    (pack mux z u g xs).map pick = eval g (xs.map pick) := by
  unfold eval pack
  rw [mappedLength]
  apply gatherAt
  apply extendAt law
  intro i
  rw [startAt z hz,List.map_cons,List.map_cons,hz,hu]

abbrev Block (n : Nat) := Fin n → Bool

def muxBlock {n : Nat} (p x y : Block n) : Block n :=
  fun i => (x i ^^ (p i && (x i ^^ y i)))

def parallel {n : Nat} (g : Net) (xs : List (Block n)) : List (Block n) :=
  pack muxBlock (fun _ => false) (fun _ => true) g xs

theorem atLane {n : Nat} (i : Fin n) (g : Net) (xs : List (Block n)) :
    (parallel g xs).map (fun x => x i) = eval g (xs.map fun x => x i) := by
  unfold parallel
  apply packAt rfl rfl
  intro p x y
  change (x i ^^ (p i && (x i ^^ y i))) = select (p i) (x i) (y i)
  cases p i <;> cases x i <;> cases y i <;> rfl

theorem covered {n : Nat} {g h : Net} (batches : List (List (Block 64)))
    (coverage : ∀ xs : Bits, xs.length = n →
      ∃ ys ∈ batches, ∃ i : Fin 64, ys.map (fun x => x i) = xs)
    (check : ∀ ys ∈ batches, parallel g ys = parallel h ys)
    (xs : Bits) (len : xs.length = n) : eval g xs = eval h xs := by
  obtain ⟨ys,hy,i,e⟩ := coverage xs len
  rw [← e, ← atLane, ← atLane, check ys hy]
end Circuit
namespace CheckedRup
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Formula := List Clause
abbrev Model := Nat → Bool

inductive Op where
  | learn (idx : Nat) (clause : Clause) (hints : List Nat)
  | erase (idx : Nat) (ids : List Nat)

inductive Tree (α : Type) where
  | tip
  | fork (root : Option α) (lhs rhs : Tree α)

abbrev Map (α : Type) := Tree (Nat × α)
abbrev Database := Map Clause
abbrev Trail := Map Bool

def lit (v : Model) (a : Lit) : Bool := v a.1 == a.2

def sat (v : Model) : Clause → Bool
  | [] => false
  | a::xs => lit v a || sat v xs

def allSat (v : Model) : Formula → Bool
  | [] => true
  | c::xs => sat v c && allSat v xs

def Unsat (f : Formula) : Prop := ∀ v, allSat v f = false

def pairGood {α : Type} (P : Nat → α → Prop) : Option (Nat × α) → Prop
  | none => True
  | some a => P a.1 a.2

def holds {α : Type} (P : Nat → α → Prop) : Map α → Prop
  | .tip => True
  | .fork a l r => pairGood P a ∧ holds P l ∧ holds P r

def Realizes (v : Model) (t : Trail) : Prop := holds (fun k b => v k = b) t
def Entails (v : Model) (d : Database) : Prop := holds (fun _ c => sat v c = true) d

end CheckedRup


namespace CheckedRup
section
variable {α : Type}

def root : Tree α → Option α
  | .tip => none
  | .fork a _ _ => a

def left : Tree α → Tree α
  | .tip => .tip
  | .fork _ l _ => l

def right : Tree α → Tree α
  | .tip => .tip
  | .fork _ _ r => r

def walk (t : Tree α) : List Bool → Option α
  | [] => root t
  | b::bs => walk (if b then right t else left t) bs

def plant (t : Tree α) (a : Option α) : List Bool → Tree α
  | [] => .fork a (left t) (right t)
  | b::bs =>
    if b then .fork (root t) (left t) (plant (right t) a bs)
    else .fork (root t) (plant (left t) a bs) (right t)

def route (n : Nat) : Nat → List Bool
  | 0 => []
  | i+1 => if n == 0 then [] else (n % 2 == 1) :: route (n / 2) i

/-- Each slot remembers the full identifier, including bits outside the path. -/
def fetch (t : Map α) (n : Nat) : Option α :=
  match walk t (route n 32) with
  | none => none
  | some a => if a.1 = n then some a.2 else none

def write (t : Map α) (n : Nat) (a : α) : Map α :=
  plant t (some (n,a)) (route n 32)

def drop (t : Map α) (n : Nat) : Map α :=
  plant t none (route n 32)

theorem branches {P : Nat → α → Prop} {t : Map α} (g : holds P t) :
    pairGood P (root t) ∧ holds P (left t) ∧ holds P (right t) := by
  cases t with
  | tip => exact ⟨trivial,trivial,trivial⟩
  | fork v a b => exact g

theorem walk_good {P : Nat → α → Prop} {t : Map α} (g : holds P t)
    (p : List Bool) : pairGood P (walk t p) := by
  induction p generalizing t with
  | nil => exact (branches g).1
  | cons b bs ih =>
    rw [walk]
    apply ih
    cases b
    · exact (branches g).2.1
    · exact (branches g).2.2

theorem plant_good {P : Nat → α → Prop} {t : Map α} {v : Option (Nat × α)}
    (g : holds P t) (a : pairGood P v) (p : List Bool) : holds P (plant t v p) := by
  induction p generalizing t with
  | nil => exact ⟨a,(branches g).2⟩
  | cons b bs ih =>
    have u := branches g
    cases b
    · exact ⟨u.1,ih u.2.1,u.2.2⟩
    · exact ⟨u.1,u.2.1,ih u.2.2⟩

theorem fetch_good {P : Nat → α → Prop} {t : Map α} {k : Nat} {v : α}
    (g : holds P t) (ok : fetch t k = some v) : P k v := by
  have item := walk_good g (route k 32)
  unfold fetch at ok
  cases e : walk t (route k 32) with
  | none => rw [e] at ok; cases ok
  | some x =>
    rw [e] at ok item
    change (if x.1 = k then some x.2 else none) = some v at ok
    split at ok
    · rename_i h
      rw [← h, ← Option.some.inj ok]
      exact item
    · cases ok

theorem write_good {P : Nat → α → Prop} {t : Map α} {k : Nat} {v : α}
    (g : holds P t) (ok : P k v) : holds P (write t k v) :=
  plant_good (v := some (k,v)) g ok (route k 32)

theorem drop_good {P : Nat → α → Prop} {t : Map α} (g : holds P t) (k : Nat) :
    holds P (drop t k) := plant_good (v := none) g trivial (route k 32)
end
end CheckedRup


namespace CheckedRup
section
theorem true_and {b c : Bool} (h : (b && c) = true) : b = true ∧ c = true := by
  cases b <;> cases c <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem false_or {b c : Bool} (h : (b || c) = false) : b = false ∧ c = false := by
  cases b <;> cases c <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem true_or {b c : Bool} (h : (b || c) = true) : b = true ∨ c = true := by
  cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

theorem lit_true {v : Model} {p : Lit} (h : lit v p = true) : v p.1 = p.2 := by
  unfold lit at h
  exact eq_of_beq h

theorem eq_flip {b c : Bool} (h : (b == c) = false) : b = (!c) := by
  cases b <;> cases c <;> first | rfl | cases h

def falsify (t : Trail) : Clause → Trail
  | [] => t
  | a::c => falsify (write t a.1 (!a.2)) c

theorem falsify_sound {t : Trail} {v : Model} (ht : Realizes v t) {c : Clause}
    (h : sat v c = false) : Realizes v (falsify t c) := by
  induction c generalizing t with
  | nil => exact ht
  | cons a xs ih =>
    have e := false_or (b := lit v a) (c := sat v xs) h
    exact ih (t := write t a.1 (!a.2)) (write_good ht (eq_flip e.1)) e.2

def pending (v : Model) : Option Lit → Bool
  | none => false
  | some a => lit v a

/-- Nothing means this clause is unusable as a hint. A successful scan returns
    either the sole unassigned literal, or no literal when the clause conflicts. -/
def updatePending (p : Option Lit) (a : Lit) : Option Bool → Option (Option Lit)
  | some b => if b == a.2 then none else some p
  | none =>
    match p with
    | none => some (some a)
    | some z => if z = a then some (some z) else none

def scan (t : Trail) (p : Option Lit) : Clause → Option (Option Lit)
  | [] => some p
  | a::xs =>
    match updatePending p a (fetch t a.1) with
    | none => none
    | some z => scan t z xs

theorem pending_sound {v : Model} {t : Trail} (ht : Realizes v t)
    {p q : Option Lit} {a : Lit} (ok : updatePending p a (fetch t a.1) = some q)
    (yes : pending v p = true ∨ lit v a = true) : pending v q = true := by
  cases e : fetch t a.1 with
  | none =>
    rw [e] at ok
    cases p with
    | none =>
      have u : some a = q := Option.some.inj ok
      rw [←u]
      cases yes with
      | inl h => cases h
      | inr h => exact h
    | some z =>
      change (if z = a then some (some z) else none) = some q at ok
      split at ok
      · rename_i h
        subst z
        rw [← Option.some.inj ok]
        exact yes.elim (fun x => x) (fun x => x)
      · cases ok
  | some b =>
    rw [e] at ok
    change (if b == a.2 then none else some p) = some q at ok
    split at ok
    · cases ok
    · rename_i h
      rw [← Option.some.inj ok]
      cases yes with
      | inl he => exact he
      | inr u =>
        have va : v a.1 = b := fetch_good ht e
        exact False.elim (h (beq_iff_eq.mpr (va.symm.trans (lit_true u))))

theorem scan_sound {v : Model} {t : Trail} (ht : Realizes v t)
    {p q : Option Lit} {c : Clause} (ok : scan t p c = some q)
    (yes : pending v p = true ∨ sat v c = true) : pending v q = true := by
  induction c generalizing p with
  | nil =>
    have h : p = q := Option.some.inj ok
    rw [← h]
    cases yes with
    | inl a => exact a
    | inr b => cases b
  | cons a xs ih =>
    change (match updatePending p a (fetch t a.1) with
      | none => none
      | some z => scan t z xs) = some q at ok
    cases e : updatePending p a (fetch t a.1) with
    | none => rw [e] at ok; cases ok
    | some z =>
      rw [e] at ok
      apply ih (p := z) ok
      cases yes with
      | inl h => exact Or.inl (pending_sound ht e (.inl h))
      | inr h =>
        rw [sat] at h
        cases true_or h with
        | inl x => exact Or.inl (pending_sound ht e (.inr x))
        | inr x => exact Or.inr x

theorem first_scan {v : Model} {t : Trail} (ht : Realizes v t) {c : Clause}
    (yes : sat v c = true) {q : Option Lit} (ok : scan t none c = some q) :
    pending v q = true := scan_sound ht ok (.inr yes)
end
end CheckedRup


namespace CheckedRup
section
def advise (d : Database) (t : Trail) (i : Nat) : Option (Option Lit) :=
  match fetch d i with
  | none => none
  | some c => scan t none c

theorem advice_sound {v : Model} {t : Trail} {d : Database} {i : Nat} {q : Option Lit}
    (hd : Entails v d) (ht : Realizes v t) (ok : advise d t i = some q) :
    pending v q = true := by
  unfold advise at ok
  cases h : fetch d i with
  | none => rw [h] at ok; cases ok
  | some c =>
    rw [h] at ok
    exact first_scan ht (fetch_good hd h) ok

def assignLit (t : Trail) (p : Lit) : Trail := write t p.1 p.2

theorem assign_sound {v : Model} {t : Trail} {p : Lit}
    (ht : Realizes v t) (ok : pending v (some p) = true) :
    Realizes v (assignLit t p) := write_good (k := p.1) (v := p.2) ht (lit_true ok)

/-- A positive hint must force a literal or, at the end of the chain, conflict. -/
def propagate (d : Database) (t : Trail) : List Nat → Bool
  | [] => false
  | i::hs =>
    match advise d t i with
    | none => false
    | some q =>
      match q with
      | none => hs.isEmpty
      | some p => propagate d (assignLit t p) hs

theorem propagation_conflict {v : Model} {t : Trail} {d : Database} {hs : List Nat}
    (hd : Entails v d) (ht : Realizes v t) (ok : propagate d t hs = true) : False := by
  induction hs generalizing t with
  | nil => cases ok
  | cons i hs ih =>
    change (match advise d t i with
      | none => false
      | some q =>
        match q with
        | none => hs.isEmpty
        | some p => propagate d (assignLit t p) hs) = true at ok
    cases e : advise d t i with
    | none => rw [e] at ok; cases ok
    | some q =>
      have y := advice_sound hd ht e
      rw [e] at ok
      cases q with
      | none => cases y
      | some p => exact ih (assign_sound ht y) ok

def rup (d : Database) (c : Clause) (hs : List Nat) : Bool :=
  propagate d (falsify .tip c) hs

theorem rup_sound {v : Model} {d : Database} {c : Clause} {hs : List Nat}
    (hd : Entails v d) (ok : rup d c hs = true) : sat v c = true := by
  cases h : sat v c with
  | true => rfl
  | false =>
    have g : Realizes v .tip := trivial
    exact False.elim (propagation_conflict (hs := hs) hd (falsify_sound g h) ok)

def load (d : Database) (next : Nat) : Formula → Database
  | [] => d
  | a::xs => load (write d next a) (next+1) xs

theorem load_sound {v : Model} {d : Database} {f : Formula}
    (hd : Entails v d) (hf : allSat v f = true) (next : Nat) :
    Entails v (load d next f) := by
  induction f generalizing d next with
  | nil => exact hd
  | cons a xs ih =>
    rw [allSat] at hf
    have e := true_and hf
    exact ih (d := write d next a) (write_good hd e.1) e.2 (next+1)

def purge (d : Database) : List Nat → Option Database
  | [] => some d
  | i::ids =>
    match fetch d i with
    | none => none
    | some _ => purge (drop d i) ids

theorem purge_sound {v : Model} {d next : Database} {ids : List Nat}
    (hd : Entails v d) (ok : purge d ids = some next) : Entails v next := by
  induction ids generalizing d with
  | nil =>
    have e : d = next := Option.some.inj ok
    rw [←e]
    exact hd
  | cons i ids ih =>
    change (match fetch d i with
      | none => none
      | some _ => purge (drop d i) ids) = some next at ok
    cases h : fetch d i with
    | none => rw [h] at ok; cases ok
    | some c =>
      rw [h] at ok
      exact ih (drop_good hd i) ok
end
end CheckedRup


namespace CheckedRup
section
inductive Outcome where
  | bad
  | closed
  | more (d : Database) (idx : Nat)

def admissible (v : Model) : Outcome → Prop
  | .bad => True
  | .closed => False
  | .more d _ => Entails v d

def advance (d : Database) (last : Nat) : Op → Outcome
  | .learn i c hs =>
    if (last < i) then
      if rup d c hs then
        if c.isEmpty then .closed else .more (write d i c) i
      else .bad
    else .bad
  | .erase i ids =>
    if i = last then
      if ids.isEmpty then .bad
      else
        match purge d ids with
        | none => .bad
        | some y => .more y last
    else .bad

theorem advance_sound {v : Model} {d : Database} (hd : Entails v d)
    (last : Nat) (op : Op) : admissible v (advance d last op) := by
  cases op with
  | learn i c hs =>
    rw [advance]
    split
    · split
      · rename_i h
        have live := rup_sound hd h
        split
        · rename_i empty
          cases c with
          | nil => cases live
          | cons a xs => cases empty
        · exact write_good (k := i) hd live
      · exact trivial
    · exact trivial
  | erase i ids =>
    rw [advance]
    split
    · split
      · exact trivial
      · cases h : purge d ids with
        | none => exact trivial
        | some y => exact purge_sound hd h
    · exact trivial

def replay (d : Database) (last : Nat) : List Op → Bool
  | [] => false
  | op::xs =>
    match advance d last op with
    | .bad => false
    | .closed => xs.isEmpty
    | .more next idx => replay next idx xs

theorem replay_conflict {v : Model} {d : Database} {steps : List Op} {last : Nat}
    (hd : Entails v d) (ok : replay d last steps = true) : False := by
  induction steps generalizing d last with
  | nil => cases ok
  | cons op xs ih =>
    have u := advance_sound hd last op
    change (match advance d last op with
      | .bad => false
      | .closed => xs.isEmpty
      | .more next idx => replay next idx xs) = true at ok
    cases h : advance d last op with
    | bad => rw [h] at ok; cases ok
    | closed => rw [h] at u; exact u
    | more y i =>
      rw [h] at u ok
      exact ih (d := y) (last := i) u ok

def hasEmpty : Formula → Bool
  | [] => false
  | c::xs => c.isEmpty || hasEmpty xs

theorem sat_nonempty {v : Model} {f : Formula} (h : allSat v f = true) :
    hasEmpty f = false := by
  induction f with
  | nil => rfl
  | cons c xs ih =>
    rw [allSat] at h
    have e := true_and h
    cases c with
    | nil =>
      have t := e.1
      cases t
    | cons a z => exact ih e.2

def refutes (f : Formula) (steps : List Op) : Bool :=
  if hasEmpty f then steps.isEmpty else replay (load .tip 1 f) f.length steps

/-- Only an existing empty input clause or a fully justified final conflict can close a trace. -/
theorem refutes_sound (f : Formula) (steps : List Op) (ok : refutes f steps = true) :
    Unsat f := by
  intro v
  cases h : allSat v f with
  | false => rfl
  | true =>
    have hd : Entails v .tip := trivial
    unfold refutes at ok
    rw [sat_nonempty h] at ok
    exact False.elim (replay_conflict (steps := steps) (last := f.length) (load_sound hd h 1) ok)
end
end CheckedRup
namespace Circuit
open CheckedRup

def safe (k : Nat) (c : Cell) : Prop := c.pin < k ∧ c.low < k ∧ c.high < k

def ordered : Nat → List Cell → Prop
  | _, [] => True
  | k, c :: cs => safe k c ∧ ordered (k+1) cs

def clauses (k : Nat) (c : Cell) : Formula :=
  [[(c.pin,true), (c.low,false), (k,true)],
   [(c.pin,true), (c.low,true), (k,false)],
   [(c.pin,false), (c.high,false), (k,true)],
   [(c.pin,false), (c.high,true), (k,false)]]

theorem localRows {w : Model} {c : Cell} {k : Nat}
    (h : w k = select (w c.pin) (w c.low) (w c.high)) :
    allSat w (clauses k c) = true := by
  unfold clauses
  change (((w c.pin == true) || ((w c.low == false) || ((w k == true) || false))) &&
       (((w c.pin == true) || ((w c.low == true) || ((w k == false) || false))) &&
       (((w c.pin == false) || ((w c.high == false) || ((w k == true) || false))) &&
       (((w c.pin == false) || ((w c.high == true) || ((w k == false) || false))) && true)))) = true
  rw [h]
  cases w c.pin <;> cases w c.low <;> cases w c.high <;> rfl

theorem before (cs : List Cell) (k : Nat) (w : Model) (i : Nat)
    (lt : i < k) : extend select cs k w i = w i := by
  induction cs generalizing k w with
  | nil => rfl
  | cons c cs ih =>
    rw [extend,ih _ _ (Nat.le.step lt)]
    exact ite_eq_right (Nat.ne_of_lt lt)

theorem atHead (c : Cell) (cs : List Cell) (k : Nat) (w : Model) :
    extend select (c::cs) k w k = select (w c.pin) (w c.low) (w c.high) := by
  rw [extend,before _ _ _ _ Nat.le.refl]
  exact ite_eq_left rfl

def encode : Nat → List Cell → Formula
  | _, [] => []
  | k, c :: cs => clauses k c ++ encode (k+1) cs

theorem joinRows {w : Model} {a b : Formula}
    (ha : allSat w a = true) (hb : allSat w b = true) :
    allSat w (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons c cs ih =>
    rw [allSat] at ha
    cases t : sat w c with
    | false => rw [t] at ha; cases ha
    | true =>
      rw [t] at ha
      change (sat w c && allSat w (cs ++ b)) = true
      rw [t,ih ha];rfl

theorem wired (cs : List Cell) (k : Nat) (w : Model) (ok : ordered k cs) :
    allSat (extend select cs k w) (encode k cs) = true := by
  induction cs generalizing k w with
  | nil => rfl
  | cons c cs ih =>
    rw [encode]
    apply joinRows
    · apply localRows
      rw [atHead, before _ _ _ _ ok.1.1, before _ _ _ _ ok.1.2.1, before _ _ _ _ ok.1.2.2]
    · rw [extend]; exact ih _ _ ok.2

end Circuit
namespace Circuit
open CheckedRup

def someHigh : List Nat → Clause
  | [] => []
  | i :: is => (i,true) :: someHigh is

def blank : Bits → Bool
  | [] => true
  | b :: bs => bif b then false else blank bs

theorem noneHigh {w : Model} (ids : List Nat) (zero : sat w (someHigh ids) = false) :
    blank (gather w ids) = true := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    change ((w i == true) || sat w (someHigh is)) = false at zero
    rw [gather,blank]
    cases t : w i with
    | false => rw [t] at zero; exact ih zero
    | true => rw [t] at zero; cases zero

def problem (k : Nat) (g : Net) : Formula :=
  [(0,false)] :: [(1,true)] :: someHigh g.outputs :: encode k g.cells

theorem rejected {n : Nat} {g : Net} {proof : List Op}
    (sorted : Circuit.ordered (n+2) g.cells)
    (pass : refutes (problem (n+2) g) proof = true)
    (xs : Bits) (len : xs.length = n) :
    blank (eval g xs) = true := by
  cases len
  let w := start false (false::true::xs)
  let v := extend select g.cells (xs.length+2) w
  have one : v 1 = true := before _ _ _ _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
  have zero : v 0 = false := before _ _ _ _ (Nat.succ_le_succ (Nat.zero_le _))
  have hd : allSat v (encode (xs.length+2) g.cells) = true := wired g.cells _ w sorted
  have h := refutes_sound _ _ pass v
  apply noneHigh
  change (((v 0 == false) || false) && (((v 1 == true) || false) &&
     (sat v (someHigh g.outputs) && allSat v (encode (xs.length+2) g.cells)))) = false at h
  rw [zero,one,hd] at h
  cases t : sat v (someHigh g.outputs) with
  | false => rfl
  | true => rw [t] at h; cases h
end Circuit
namespace Circuit
open CheckedRup
abbrev Pairs := List (Nat × Nat)

def next : Nat → List Cell → Nat
  | k, [] => k
  | k, _ :: cs => next (k+1) cs

def compareCells : Nat → Pairs → List Cell
  | _, [] => []
  | k, (a,b) :: ps => ⟨b,1,0⟩ :: ⟨a,b,k⟩ :: compareCells (k+2) ps

def flags : Nat → Pairs → List Nat
  | _, [] => []
  | k, _ :: ps => (k+1) :: flags (k+2) ps

def inside (k : Nat) : Pairs → Prop
  | [] => True
  | (a,b) :: ps => a < k ∧ b < k ∧ inside k ps

theorem liftInside {k : Nat} {ps : Pairs} (h : inside k ps) : inside (k+1) ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases p
    exact ⟨Nat.le.step h.1,Nat.le.step h.2.1,ih h.2.2⟩

theorem after (ts cs : List Cell) (k : Nat) (w : Model) :
    extend select (cs ++ ts) k w = extend select ts (next k cs) (extend select cs k w) := by
  induction cs generalizing k w with
  | nil => rfl
  | cons _ cs ih => exact ih _ _

theorem oldPins {k : Nat} {w : Model} {ps : Pairs}
    (h : inside k ps) (d : Nat × Nat → Nat)
    (which : ∀ p : Nat × Nat, d p = p.1 ∨ d p = p.2)
    (u : Model) (old : ∀ i, i < k → u i = w i) :
    gather u (ps.map d) = gather w (ps.map d) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk a b =>
      have lt : d (a,b) < k := by
        cases which (a,b) with
        | inl e => rw [e];exact h.1
        | inr e => rw [e];exact h.2.1
      rw [List.map_cons,gather,gather,old _ lt,ih h.2.2]

theorem agreePair {x y : Bool} (h : select x y (select y true false) = false) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

theorem testPairs (k : Nat) (ps : Pairs) (w : Model) (one : w 1 = true) (zero : w 0 = false)
    (hk : 1 < k) (valid : inside k ps)
    (pass : blank (gather (extend select (compareCells k ps) k w) (flags k ps)) = true) :
    gather w (ps.map Prod.fst) = gather w (ps.map Prod.snd) := by
  induction ps generalizing k w with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk a b =>
      let v := put w k (select (w b) (w 1) (w 0))
      let u := put v (k+1) (select (v a) (v b) (v k))
      have old (i : Nat) (t : i < k) : v i = w i := ite_eq_right (Nat.ne_of_lt t)
      have saved (i : Nat) (t : i < k) : u i = w i := by
        unfold u put
        rw [ite_eq_right (Nat.ne_of_lt (Nat.le.step t))]
        exact old _ t
      have eq : v k = select (w b) (w 1) (w 0) := ite_eq_left rfl
      have keep : u (k+1) = select (v a) (v b) (v k) := ite_eq_left rfl
      change blank (gather (extend select (compareCells (k+2) ps) (k+2) u)
        ((k+1)::flags (k+2) ps)) = true at pass
      rw [gather,blank,before _ _ _ _ Nat.le.refl,keep,eq,old _ valid.1,
          old _ valid.2.1,one,zero] at pass
      cases c : select (w a) (w b) (select (w b) true false) with
      | true => rw [c] at pass;cases pass
      | false =>
        rw [c] at pass
        have h : w a = w b := agreePair c
        have hzero : 0 < k := Nat.le_trans (Nat.le.step Nat.le.refl) hk
        have t := ih (k+2) u ((saved 1 hk).trans one) ((saved 0 hzero).trans zero)
          (Nat.le.step (Nat.le.step hk)) (liftInside (liftInside valid.2.2)) pass
        rw [oldPins valid.2.2 Prod.fst (fun _ => Or.inl rfl) u saved,
            oldPins valid.2.2 Prod.snd (fun _ => Or.inr rfl) u saved] at t
        rw [List.map_cons,List.map_cons,gather,gather,t]
        exact congrArg (fun x => x :: gather w (ps.map Prod.snd)) h
end Circuit
namespace Circuit
open CheckedRup

def comparison (k : Nat) (cs : List Cell) (ps : Pairs) : Net :=
  ⟨cs ++ compareCells (next k cs) ps, flags (next k cs) ps⟩

theorem nextAbove (cs : List Cell) (k : Nat) (lo : 1 < k) : 1 < next k cs := by
  induction cs generalizing k with
  | nil => exact lo
  | cons _ cs ih => exact ih _ (Nat.le.step lo)

theorem sameOutputs {n : Nat} {cs : List Cell} {ps : Pairs} {proof : List Op}
    (order : Circuit.ordered (n+2) (comparison (n+2) cs ps).cells)
    (bounds : inside (next (n+2) cs) ps)
    (pass : refutes (problem (n+2) (comparison (n+2) cs ps)) proof = true)
    (xs : Bits) (len : xs.length = n) :
    eval ⟨cs,ps.map Prod.fst⟩ xs = eval ⟨cs,ps.map Prod.snd⟩ xs := by
  cases len
  have t := rejected order pass xs rfl
  let k := xs.length+2
  let w := start false (false::true::xs)
  let v := extend select cs k w
  have lo : 1 < k := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have one : v 1 = true := before cs k w 1 lo
  have zero : v 0 = false := before cs k w 0 (Nat.succ_le_succ (Nat.zero_le _))
  change blank (gather (extend select (cs ++ compareCells (next k cs) ps) k w)
    (flags (next k cs) ps)) = true at t
  rw [after] at t
  exact testPairs _ ps v one zero (nextAbove cs k lo) bounds t

end Circuit
namespace Circuit

def signal (x : UInt64) : Bool := bif decide (x < 1) then false else true

def switchWord (p lo hi : UInt64) : UInt64 :=
  bif decide (p < 1) then lo else hi

def inverseWord (x : UInt64) : UInt64 := switchWord x 1 0

def bothWords (x y : UInt64) : UInt64 := switchWord x 0 y

def eitherWord (x y : UInt64) : UInt64 := switchWord x y 1

def voteWord (x y z : UInt64) : UInt64 := switchWord x (bothWords y z) (eitherWord y z)

theorem switchSpec (p x y : UInt64) :
    signal (switchWord p x y) = select (signal p) (signal x) (signal y) := by
  unfold switchWord signal
  cases (decide (p < 1)) <;> rfl

theorem wordVote (x y z : UInt64) :
    signal (inverseWord (voteWord x y z)) =
    !((signal x && signal y) || (signal y && signal z) || (signal z && signal x)) := by
  unfold inverseWord voteWord bothWords eitherWord
  rw [switchSpec, switchSpec, switchSpec, switchSpec]
  cases signal x <;> cases signal y <;> cases signal z <;> rfl

theorem wordCircuit (g : Net) (xs : List UInt64) :
    (pack switchWord 0 1 g xs).map signal = eval g (xs.map signal) :=
  packAt (pick := signal) rfl rfl switchSpec g xs

end Circuit
