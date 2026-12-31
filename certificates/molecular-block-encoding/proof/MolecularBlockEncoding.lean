set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi

/- Number-sector block encoding with measured workspace

   The system has occupations q3 q2 q1 q0, with q0 the low bit.
   The H2 example is an integer model in units of 3/128 Hartree.
   Its fifteen input terms are data. The reduction and the minimum
   coefficient norm on the two-electron sector are conclusions.

   For the general circuit, n counts address bits, r temporary ANDs
   and k system bits. A branch is indexed by the compute order. Its
   actual work measurements are in reverse order. The only postselection
   in the signal theorem is the zero address after the second Walsh layer.

   M1 and M3 give the operator laws. M2 and skipCriterion characterize
   indispensable corrections. M4, M5, M6 and M7 connect the exact
   numerator arithmetic to checked streams of seven unsigned words.
   molecularAction, dualOptimal and molecularColumns specialize the
   result to the molecule. The final sections expose the pulse identities,
   the two scalar reads and the exact energy equations.
-/
-- A normalized Hadamard has numerator (x+y,x-y) and denominator sqrt(2).
-- All statements below clear the common denominator before comparison.

namespace Molecular

-- The two high literals address an AND. The low bit routes a pair of
-- nine-bit records. Bit 9 reports an uncancelled minus sign. Code 1024
-- rejects any malformed input, including a bad unselected record.
def routeWord (a b l m c u v : UInt64) : UInt64 :=
  if a < 2 then
    if b < 2 then
      if l < 2 then
        if m < 2 then
          if c < 2 then
            if u < 512 then
              if v < 512 then
                (if l < 1 then u else v) + 512 * (a * b * (m + c - 2 * m * c))
              else 1024
            else 1024
          else 1024
        else 1024
      else 1024
    else 1024
  else 1024

end Molecular

/- Eighth roots and their integral coefficients, after QuantumKernels. -/

namespace Molecular

-- Signed arithmetic by cancelling a common successor on both sides.
-- The two summands of a difference need not already be reduced.
abbrev bal := Int.subNatNat

private theorem shrink (a b : Nat) : bal (a + 1) (b + 1) = bal a b := by
  unfold bal Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

private theorem positive (a : Nat) : bal a 0 = Int.ofNat a := by
  unfold bal Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem express (x : Int) : ∃ a b, x = bal a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (positive a).symm⟩
  | negSucc b => exact ⟨0, b+1, rfl⟩

private theorem intComm (x y : Int) : x + y = y + x := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (Nat.add_comm a b)
    | negSucc b => rfl
  | negSucc a =>
    cases y with
    | ofNat b => rfl
    | negSucc b => exact congrArg (fun n => Int.negSucc (n+1)) (Nat.add_comm a b)

private theorem plusPositive (a b c : Nat) :
    bal a b + Int.ofNat c = bal (a+c) b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [positive, positive]; exact congrArg Int.ofNat (Nat.zero_add c)
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rw [positive, positive]; rfl
    | succ b => rw [shrink, Nat.succ_add, shrink, ih]

private theorem intSum (a b c d : Nat) :
    bal a b + bal c d = bal (a+c) (b+d) := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero => exact Int.add_zero _
    | succ d =>
      induction a generalizing b with
      | zero =>
        cases b with
        | zero => rw [intComm, Nat.zero_add (d+1)]; exact Int.add_zero _
        | succ b =>
          rw [Nat.succ_add]
          rfl
      | succ a ih =>
        cases b with
        | zero => rw [Nat.zero_add, positive]; rfl
        | succ b =>
          rw [shrink, Nat.succ_add b (d+1)]
          exact (ih b).trans (shrink _ _).symm
  | succ c ih =>
    cases d with
    | zero => rw [positive, plusPositive]; rfl
    | succ d => rw [shrink, Nat.add_succ, Nat.add_succ, shrink, ih]

private theorem intAssoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a,b,rfl⟩ := express x
  obtain ⟨c,d,rfl⟩ := express y
  obtain ⟨e,f,rfl⟩ := express z
  rw [intSum, intSum, intSum, intSum, Nat.add_assoc, Nat.add_assoc]

private theorem intCancel (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact Int.subNatNat_self (n+1)
  | negSucc n => exact Int.subNatNat_self (n+1)

private theorem intProductComm (x y : Int) : x * y = y * x := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b => exact congrArg Int.negOfNat (Nat.mul_comm a (b+1))
  | negSucc a =>
    cases y with
    | ofNat b => exact congrArg Int.negOfNat (Nat.mul_comm (a+1) b)
    | negSucc b => exact congrArg Int.ofNat (Nat.mul_comm (a+1) (b+1))

private theorem common (a b n : Nat) : bal (a+n) (b+n) = bal a b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (shrink _ _).trans ih

private theorem productPositive (n a b : Nat) : Int.ofNat n * bal a b = bal (n*a) (n*b) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero]
    cases b with
    | zero => rfl
    | succ b =>
      change Int.negOfNat (n * (b+1)) = bal 0 (n * (b+1))
      cases n * (b+1) <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [Nat.mul_zero, positive, positive]; rfl
    | succ b => rw [shrink, Nat.mul_succ, Nat.mul_succ, common, ih]

private theorem productNegative (n a b : Nat) :
    Int.negSucc n * bal a b = bal ((n+1)*b) ((n+1)*a) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero, positive]
    cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero, positive]
      change Int.negOfNat ((n+1) * (a+1)) = bal 0 ((n+1) * (a+1))
      cases (n+1) * (a+1) <;> rfl
    | succ b => rw [shrink, Nat.mul_succ, Nat.mul_succ, common, ih]

private theorem intDistrib (x y z : Int) : x * (y + z) = x*y + x*z := by
  obtain ⟨a,b,rfl⟩ := express y
  obtain ⟨c,d,rfl⟩ := express z
  rw [intSum]
  cases x with
  | ofNat n =>
    rw [productPositive, productPositive, productPositive, intSum, Nat.mul_add, Nat.mul_add]
  | negSucc n =>
    rw [productNegative, productNegative, productNegative, intSum, Nat.mul_add, Nat.mul_add]

end Molecular

/- Rotations, pairings and the four integer coefficients -/

namespace Molecular

class Sums (A : Type) [Zero A] [Add A] [Neg A] : Prop where
  assoc (x y z : A) : x + y + z = x + (y + z)
  comm (x y : A) : x + y = y + x
  right (x : A) : x + 0 = x
  cancel (x : A) : x + -x = 0

instance : Sums Int := ⟨intAssoc, intComm, Int.add_zero, intCancel⟩

open Sums

section Sums

variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

private theorem left (x : A) : 0 + x = x := (comm 0 x).trans (right x)

private theorem interchange (a b c d : A) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]

private theorem recover (x y : A) : x + y + -y = x := by rw [assoc, cancel, right]

private theorem inverseUnique (x y : A) (h : x + y = 0) : y = -x := by
  rw [← recover y x, comm y x, h, left]

private theorem opposite (x : A) : - -x = x :=
  (inverseUnique _ _ ((comm (-x) x).trans (cancel x))).symm

private theorem flipSum (x y : A) : -(x + y) = -x + -y :=
  (inverseUnique _ _ (by rw [interchange x y (-x) (-y), cancel, cancel, right])).symm

private theorem mapOpposite {B : Type} [Zero B] [Add B] [Neg B] [Sums B]
    (f : A → B) (add : ∀ a b, f (a + b) = f a + f b) (x : A) : f (-x) = -f x := by
  have hz : f 0 = 0 := by
    have d := add 0 0
    rw [right] at d
    exact (recover (f 0) (f 0)).symm.trans ((congrArg (fun y => y + -f 0) d.symm).trans (cancel _))
  apply inverseUnique
  rw [← add, cancel, hz]

end Sums

-- Multiplication by a primitive eighth root on the numerator module.
class Rotation (A : Type) [Add A] [Neg A] where
  turn : A → A
  distribute (x y : A) : turn (x + y) = turn x + turn y
  fourth (x : A) : turn (turn (turn (turn x))) = -x

open Rotation

section Rotation

variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def back (x : A) := -turn (turn (turn x))

def radical (x : A) := turn x + back x

private theorem turnNegative (x : A) : turn (-x) = -turn x :=
  mapOpposite turn distribute x

private theorem forwardBack (x : A) : turn (back x) = x := by
  rw [back, turnNegative, fourth, opposite]

private theorem backForward (x : A) : back (turn x) = x := by
  rw [back, fourth, opposite]

private theorem backSum (x y : A) : back (x + y) = back x + back y := by
  unfold back
  rw [distribute, distribute, distribute, flipSum]

private theorem radicalSquare (x : A) : radical (radical x) = x + x := by
  have b : back (back x) = -turn (turn x) := by
    change -turn (turn (turn (back x))) = _
    rw [forwardBack]
  unfold radical
  rw [distribute, backSum, forwardBack, backForward, b, comm x (-_), interchange, cancel, left]

end Rotation

-- A correlation can take values in a different additive group.
structure Form (A B : Type) [Add A] [Neg A] [Rotation A] [Add B] where
  pair : A → A → B
  first (x y z : A) : pair (x+y) z = pair x z + pair y z
  second (x y z : A) : pair x (y+z) = pair x y + pair x z
  spin (x y : A) : pair (turn x) (turn y) = pair x y

section Form

variable {A B : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]
  [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem shiftRoot (a b : A) : f.pair (radical a) b = f.pair a (radical b) := by
  rw [radical, radical, f.first, f.second, comm,
      ← f.spin (back a) b, forwardBack, ← f.spin a (back b), forwardBack]

private theorem weightRoot (x y : A) :
    f.pair (radical x) (radical y) = f.pair x y + f.pair x y := by
  rw [shiftRoot, radicalSquare, f.second]

private theorem weightNeg (x y : A) : f.pair (-x) y = -f.pair x y :=
  mapOpposite (fun a => f.pair a y) (fun a b => f.first a b y) x

private theorem weightMinus (x y : A) : f.pair (-x) (-y) = f.pair x y := by
  rw [weightNeg, mapOpposite (f.pair x) (f.second x), opposite]

private theorem butterfly (a b c d : A) :
    f.pair (a+b) (c+d) + f.pair (a + -b) (c + -d) =
      (f.pair a c + f.pair b d) + (f.pair a c + f.pair b d) := by
  rw [f.first, f.first, f.second, f.second, f.second, f.second,
    weightMinus, weightNeg, mapOpposite (f.pair a) (f.second a)]
  rw [interchange (f.pair a c + _), interchange (f.pair a c),
    interchange (f.pair b c), cancel, cancel, right, left, interchange]

end Form
end Molecular

namespace Molecular
open Rotation Sums

-- Numerators in Z[w], coefficient of 1 first. The shared denominator
-- exponent is held once per vector. No quotient type is required.
structure Four where
  a : Int
  b : Int
  c : Int
  d : Int

namespace Four

instance : Zero Four := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Four := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Four := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩⟩
instance : Neg Four := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

private theorem components {x y : Four} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x
  cases y
  dsimp only at a b c d
  rw [a,b,c,d]

instance : Sums Four where
  assoc _ _ _ := components (intAssoc _ _ _) (intAssoc _ _ _) (intAssoc _ _ _) (intAssoc _ _ _)
  comm _ _ := components (intComm _ _) (intComm _ _) (intComm _ _) (intComm _ _)
  right _ := components (Int.add_zero _) (Int.add_zero _) (Int.add_zero _) (Int.add_zero _)
  cancel _ := components (intCancel _) (intCancel _) (intCancel _) (intCancel _)

instance : Rotation Four where
  turn x := ⟨-x.d, x.a, x.b, x.c⟩
  distribute x y := components (flipSum x.d y.d) rfl rfl rfl
  fourth _ := rfl

def dot (x y : Four) : Int :=
  x.a*y.a + x.b*y.b + (x.c*y.c + x.d*y.d)

private theorem dotComm (x y : Four) : dot x y = dot y x := by
  unfold dot
  rw [intProductComm x.a, intProductComm x.b, intProductComm x.c, intProductComm x.d]

private theorem dotSum (x y z : Four) : dot x (y+z) = dot x y + dot x z := by
  change x.a * (y.a+z.a) + x.b * (y.b+z.b) +
    (x.c * (y.c+z.c) + x.d * (y.d+z.d)) = _
  rw [intDistrib, intDistrib, intDistrib, intDistrib, interchange (x.a*y.a),
    interchange (x.c*y.c), interchange (x.a*y.a + _)]
  rfl

private theorem dotTurn (x y : Four) : dot (turn x) (turn y) = dot x y := by
  have neg (a b : Int) : (-a)*(-b) = a*b := by
    have h (u v : Int) : u * (-v) = -(u*v) :=
      mapOpposite (fun z => u*z) (intDistrib u) v
    rw [h, intProductComm, h, opposite, intProductComm]
  change (-x.d)*(-y.d) + x.a*y.a + (x.b*y.b + x.c*y.c) = _
  rw [neg, comm (x.d*y.d), interchange, comm (x.d*y.d)]
  rfl

-- The j-th coefficient of conjugate(x) times y is the ordinary
-- integer dot product of w^j x and y. A turn is a signed permutation.
def gram (x y : Four) : Four :=
  ⟨dot x y, dot (turn x) y, dot (turn (turn x)) y, dot (turn (turn (turn x))) y⟩

def exactForm : Form Four Four where
  pair := gram
  first x y z := by
    have h (u v : Four) : dot (u+v) z = dot u z + dot v z := by
      rw [dotComm, dotSum, dotComm z, dotComm z]
    unfold gram
    rw [distribute, distribute, distribute, h, h, h, h]
    rfl
  second _ _ _ := components (dotSum _ _ _) (dotSum _ _ _) (dotSum _ _ _) (dotSum _ _ _)
  spin _ _ := components (dotTurn _ _) (dotTurn _ _) (dotTurn _ _) (dotTurn _ _)

def star (x : Four) : Four := ⟨x.a, -x.d, -x.c, -x.b⟩
def product (x y : Four) := gram (star x) y

private theorem conjugateProduct (x y : Four) : product (star x) y = exactForm.pair x y := by
  have e : star (star x) = x := components rfl (opposite x.b) (opposite x.c) (opposite x.d)
  exact congrArg (fun z => gram z y) e

end Four
end Molecular

namespace Molecular

def bit (a : Bool) : UInt64 := bif a then 1 else 0

def sense (x : UInt64) := if x < 1 then false else true

def residual (a b m c : Bool) := (a && b) && (m ^^ c)

def legal (a b l m c u v : UInt64) : Prop :=
  a < 2 ∧ b < 2 ∧ l < 2 ∧ m < 2 ∧ c < 2 ∧ u < 512 ∧ v < 512

private theorem smallBit (x : Bool) : bit x < 2 := by cases x <;> decide

private theorem asBit (x : UInt64) (h : x < 2) : x = bit (sense x) := by
  have k : x.toNat < 2 := h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with e | e
  · have eq : x = 1 := UInt64.toNat_inj.mp e
    rw [eq]; rfl
  · have eq : x = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e))
    rw [eq]; rfl

private theorem controlSign (a b m c : Bool) :
    512 * (bit a * bit b * (bit m + bit c - 2 * bit m * bit c)) =
      (bif residual a b m c then (512 : UInt64) else 0) := by
  cases a <;> cases b <;> cases m <;> cases c <;> rfl

private theorem readSmall (k : Nat) (bound : k < 2 ^ 64) : k % 2 ^ 64 = k := by
  cases k with
  | zero => rfl
  | succ k =>
    change (if 2 ^ 64 ≤ k + 1 then Nat.modCore (k + 1) (2 ^ 64) else k + 1) = k + 1
    split
    · exact False.elim (Nat.not_le_of_gt bound (by assumption))
    · rfl

private theorem packedTag (x : UInt64) (h : x < 512) (s : Bool) :
    (x + (bif s then 512 else 0)).toNat =
      x.toNat + (bif s then 512 else 0) ∧ x.toNat + (bif s then 512 else 0) < 1024 := by
  have bound : x.toNat < 512 := h
  have le : x.toNat + 512 < 1024 := Nat.add_lt_add_right bound 512
  rw [UInt64.toNat_add]
  cases s
  · exact ⟨readSmall _ (Nat.lt_trans bound (by decide)), Nat.lt_trans bound (by decide)⟩
  · exact ⟨readSmall _ (Nat.lt_trans le (by decide)), le⟩

private theorem guardedWord (a b l m c u v : UInt64) :
    legal a b l m c u v ∨ routeWord a b l m c u v = 1024 := by
  unfold routeWord
  split
  · split
    · split
      · split
        · split
          · split
            · split
              · exact Or.inl ⟨by assumption,by assumption,by assumption,by assumption,
                  by assumption,by assumption,by assumption⟩
              · exact Or.inr rfl
            · exact Or.inr rfl
          · exact Or.inr rfl
        · exact Or.inr rfl
      · exact Or.inr rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

-- The bit formula is used even for a missing correction. The rejected
-- input never aliases a row with a residual phase.
private theorem routeArithmetic (a b l m c : Bool) (u v : UInt64) (hu : u < 512) (hv : v < 512) :
    (routeWord (bit a) (bit b) (bit l) (bit m) (bit c) u v =
      (bif l then v else u) + 512 * (bit a * bit b * (bit m + bit c - 2 * bit m * bit c))) ∧
    (routeWord (bit a) (bit b) (bit l) (bit m) (bit c) u v).toNat =
      (bif l then v else u).toNat + (bif residual a b m c then 512 else 0) ∧
    (routeWord (bit a) (bit b) (bit l) (bit m) (bit c) u v).toNat < 1024 := by
  have sel : (if bit l < 1 then u else v) = (bif l then v else u) := by cases l <;> rfl
  have cap : (bif l then v else u) < 512 := by cases l <;> assumption
  unfold routeWord
  rw [ite_eq_left (smallBit a), ite_eq_left (smallBit b), ite_eq_left (smallBit l),
    ite_eq_left (smallBit m), ite_eq_left (smallBit c), ite_eq_left hu, ite_eq_left hv, sel]
  refine ⟨rfl,?_⟩
  rw [controlSign]
  have p := packedTag _ cap (residual a b m c)
  exact ⟨p.1, p.1.symm ▸ p.2⟩

private theorem allWords (a b l m c u v : UInt64) :
    (legal a b l m c u v ↔ (routeWord a b l m c u v).toNat < 1024) ∧
    (routeWord a b l m c u v = 1024 ↔ ¬legal a b l m c u v) ∧
    (legal a b l m c u v →
      (routeWord a b l m c u v).toNat =
        (bif sense l then v else u).toNat +
          (bif residual (sense a) (sense b) (sense m) (sense c) then 512 else 0)) := by
  have convert (h : legal a b l m c u v) :
      routeWord a b l m c u v =
        routeWord (bit (sense a)) (bit (sense b)) (bit (sense l))
          (bit (sense m)) (bit (sense c)) u v := by
    obtain ⟨ha,hb,hl,hm,hc,_,_⟩ := h
    rw [← asBit a ha, ← asBit b hb, ← asBit l hl, ← asBit m hm, ← asBit c hc]
  have good (h : legal a b l m c u v) := (routeArithmetic (sense a) (sense b)
    (sense l) (sense m) (sense c) u v h.2.2.2.2.2.1 h.2.2.2.2.2.2).2
  have below (h : legal a b l m c u v) : (routeWord a b l m c u v).toNat < 1024 := by
    rw [convert h]
    exact (good h).2
  have disjoint (h : routeWord a b l m c u v = 1024)
      (bnd : (routeWord a b l m c u v).toNat < 1024) : False := by
    rw [h] at bnd
    exact Nat.lt_irrefl 1024 bnd
  have gate := guardedWord a b l m c u v
  refine ⟨⟨below,fun t => gate.elim id fun e => False.elim (disjoint e t)⟩,
    ⟨fun e h => disjoint e (below h),fun bad => gate.elim (fun h => False.elim (bad h)) id⟩,?_⟩
  intro h
  rw [convert h]
  exact (good h).1

end Molecular

/- Sums on bit strings. The leftmost bit has the highest place value. -/
namespace Molecular
open Sums Rotation

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def vacuum : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false,vacuum n)

def xorBits : (n : Nat) → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, (a,x), (b,y) => (a ^^ b,xorBits n x y)

def particles : (n : Nat) → Bits n → Nat
  | 0, _ => 0
  | n+1, (a,x) => bif a then particles n x + 1 else particles n x

def level {A : Type} [Zero A] (x : A) : (n : Nat) → Bits n → A
  | 0, _ => x
  | n+1, (a,q) => bif a then 0 else level x n q

def total {A : Type} [Add A] : (n : Nat) → (Bits n → A) → A
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

def gain {A : Type} [Add A] : Nat → A → A
  | 0, x => x
  | n+1, x => gain n x + gain n x

def sign {A : Type} [Neg A] (b : Bool) (x : A) := bif b then -x else x

private theorem flipBack (n : Nat) (x y : Bits n) : xorBits n x (xorBits n x y) = y := by
  induction n with
  | zero => cases y; rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    have e : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
    exact Prod.ext e (ih x y)

private theorem flipVacuum (n : Nat) (x : Bits n) : xorBits n (vacuum n) x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    exact Prod.ext (by cases a <;> rfl) (ih x)

section
variable {A : Type} [Add A]

private theorem totalEq (n : Nat) {f g : Bits n → A} (h : ∀ i, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [total, total, ih (f := fun i => f (false,i)) (g := fun i => g (false,i))
      (fun i => h (false,i)), ih (f := fun i => f (true,i)) (g := fun i => g (true,i))
      (fun i => h (true,i))]

private theorem uniform (n : Nat) (x : A) : total n (fun _ => x) = gain n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun y => y+y) ih

private theorem totalMap {B : Type} [Add B] (n : Nat) (f : Bits n → A)
    (g : A → B) (law : ∀ x y, g (x+y) = g x + g y) :
    total n (fun i => g (f i)) = g (total n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, law, ih (fun i => f (false,i)), ih (fun i => f (true,i))]

variable [Zero A] [Neg A] [Sums A]

private theorem negZero : -(0 : A) = 0 := (inverseUnique 0 0 (right _)).symm

private theorem signTwice (a b : Bool) (v : A) : sign a (sign b v) = sign (a ^^ b) v := by
  cases a <;> cases b <;> first | rfl | exact opposite _

private theorem signAdd (b : Bool) (u v : A) : sign b (u+v) = sign b u + sign b v := by
  cases b
  · rfl
  · exact flipSum u v

private theorem zeroSum (n : Nat) : total n (fun _ => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, right]

private theorem totalAdd (n : Nat) (f g : Bits n → A) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, total, ih (fun i => f (false,i)) (fun i => g (false,i)),
      ih (fun i => f (true,i)) (fun i => g (true,i)), interchange]

private theorem totalSwap (n k : Nat) (f : Bits n → Bits k → A) :
    total n (fun x => total k (f x)) = total k (fun y => total n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun x => f (false,x)), ih (fun x => f (true,x)), ← totalAdd]
    rfl

private theorem totalXor (n : Nat) (x : Bits n) (f : Bits n → A) :
    total n (fun j => f (xorBits n x j)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    rw [total, total]
    change total n (fun j => f (a ^^ false,xorBits n x j)) +
      total n (fun j => f (a ^^ true,xorBits n x j)) = _
    rw [ih x (fun j => f (a ^^ false,j)), ih x (fun j => f (a ^^ true,j))]
    cases a
    · rfl
    · exact comm _ _

end

-- Raw Walsh transform. Each recursion contributes exactly one Hadamard.
def walsh {A : Type} [Add A] [Neg A] : (n : Nat) → (Bits n → A) → Bits n → A
  | 0, f, _ => f ()
  | n+1, f, (b,y) => walsh n (fun x => f (false,x)) y +
      sign b (walsh n (fun x => f (true,x)) y)

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

private theorem walshZero (n : Nat) (j : Bits n) : walsh n (fun _ => (0 : A)) j = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,y⟩ := j
    rw [walsh, ih]
    cases b
    · exact right _
    · exact cancel _

private theorem prepare (n : Nat) (x : A) (j : Bits n) :
    walsh n (level x n) j = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,y⟩ := j
    change walsh n (level x n) y + sign b (walsh n (fun _ => 0) y) = x
    rw [ih, walshZero]
    cases b
    · exact right _
    · exact (congrArg (fun z => x + z) negZero).trans (right _)

omit [Zero A] [Sums A] in
private theorem project (n : Nat) (f : Bits n → A) : walsh n f (vacuum n) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vacuum, walsh, ih, ih]
    rfl

end
end Molecular

namespace Molecular
open Sums Rotation

section
variable {A B : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]
  [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

def overlap (n : Nat) (u v : Bits n → A) :=
  total n (fun i => f.pair (u i) (v i))

private theorem splitGram (n : Nat) (a b c d : Bits n → A) :
    overlap f n (fun i => a i + b i) (fun i => c i + d i) +
      overlap f n (fun i => a i + -b i) (fun i => c i + -d i) =
    let s := overlap f n a c + overlap f n b d
    s + s := by
  dsimp only [overlap]
  rw [← totalAdd, ← totalAdd n (fun i => f.pair (a i) (c i)), ← totalAdd]
  exact totalEq n (fun i => butterfly f (a i) (b i) (c i) (d i))

private theorem crossGram (a b c d : A) :
    f.pair (a+b) c + f.pair (a + -b) d =
    f.pair a (c+d) + f.pair b (c + -d) := by
  rw [f.first, f.first, f.second, f.second, weightNeg, mapOpposite (f.pair b) (f.second b), interchange]

private theorem splitAdjoint (n : Nat) (a b c d : Bits n → A) :
    overlap f n (fun i => a i + b i) c + overlap f n (fun i => a i + -b i) d =
    overlap f n a (fun i => c i + d i) + overlap f n b (fun i => c i + -d i) := by
  unfold overlap
  rw [← totalAdd, ← totalAdd]
  exact totalEq n (fun i => crossGram f (a i) (b i) (c i) (d i))

private theorem gainAdd {D : Type} [Zero D] [Add D] [Neg D] [Sums D] (n : Nat) (x y : D) :
    gain n (x+y) = gain n x + gain n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gain, ih, interchange]; rfl

omit [Rotation A] in
private theorem walshAdd (n : Nat) (x y : Bits n → A) (j : Bits n) :
    walsh n (fun i => x i + y i) j = walsh n x j + walsh n y j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,j⟩ := j
    rw [walsh, walsh, walsh, ih (fun i => x (false,i)) (fun i => y (false,i)),
      ih (fun i => x (true,i)) (fun i => y (true,i)), signAdd, interchange]

omit [Rotation A] in
private theorem walshNeg (n : Nat) (x : Bits n → A) (j : Bits n) :
    walsh n (fun i => -x i) j = -walsh n x j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,j⟩ := j
    rw [walsh, walsh, ih (fun i => x (false,i)), ih (fun i => x (true,i)), flipSum]
    cases b <;> rfl

omit [Zero A] [Sums A] [Zero B] [Neg B] [Sums B] in
private theorem overlapEq (n : Nat) (x : Bits n → A) {y z : Bits n → A} (h : ∀ i, y i = z i) :
    overlap f n x y = overlap f n x z := totalEq _ (fun i => congrArg (f.pair (x i)) (h i))

-- The raw transform is self-adjoint and has Gram matrix 2^n I.
private theorem walshLaws (n : Nat) (x y : Bits n → A) :
    overlap f n (walsh n x) y = overlap f n x (walsh n y) ∧
    overlap f n (walsh n x) (walsh n y) = gain n (overlap f n x y) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let a := fun i : Bits n => x (false,i)
    let b := fun i : Bits n => x (true,i)
    let c := fun i : Bits n => y (false,i)
    let d := fun i : Bits n => y (true,i)
    constructor
    · have h := splitAdjoint f n (walsh n a) (walsh n b) c d
      rw [(ih a _).1, (ih b _).1] at h
      have e := overlapEq f n a (walshAdd n c d)
      have e' := overlapEq f n b (y := walsh n (fun i => c i + -d i))
        (z := fun i => walsh n c i + -walsh n d i) (fun i => by
          rw [walshAdd n c (fun j => -d j), walshNeg])
      rw [e,e'] at h
      exact h
    · have h := splitGram f n (walsh n a) (walsh n b) (walsh n c) (walsh n d)
      dsimp only at h
      rw [(ih a c).2, (ih b d).2, ← gainAdd] at h
      exact h

end
end Molecular

/- SELECT on any number of system bits. A Y contributes i X Z. -/
namespace Molecular
open Sums Rotation

structure Row (k : Nat) where
  x : Bits k
  z : Bits k
  negative : Bool

-- Little-endian pair of bits for the exponent of i.
def advance (b : Bool) (p : Bool × Bool) :=
  (b ^^ p.1, p.2 ^^ (p.1 && b))

def yPhase : (k : Nat) → Bits k → Bits k → Bool × Bool
  | 0, _, _ => (false,false)
  | k+1, (a,x), (b,z) => advance (a && b) (yPhase k x z)

-- The low bit also computes the mod-two dot product. This same
-- quantity supplies the sign in the Walsh and affine identities.
private theorem parityStep (n : Nat) (a b : Bool) (x y : Bits n) :
    (yPhase (n+1) (a,x) (b,y)).1 = ((a && b) ^^ (yPhase n x y).1) := rfl

def factor {k : Nat} (p : Row k) (t : Bits k) : Bool × Bool :=
  let u := yPhase k p.x p.z
  (u.1, p.negative ^^ u.2 ^^ (yPhase k p.z t).1)

section
variable {A : Type} [Add A] [Neg A] [Rotation A]
  {n k : Nat}

def phase (e : Bool × Bool) (x : A) :=
  sign e.2 (bif e.1 then turn (turn x) else x)

-- Pull back the output address to the input before reading the Z parity.
def pauli (p : Row k) (x : Bits k → A) (q : Bits k) :=
  let t := xorBits k p.x q
  phase (factor p t) (x t)

def prep (n k : Nat) (x : Bits n → Bits k → A) (a : Bits n) (q : Bits k) :=
  walsh n (fun b => x b q) a

def select (p : Bits n → Row k) (x : Bits n → Bits k → A) (a : Bits n) :=
  pauli (p a) (x a)

def encode (p : Bits n → Row k) (x : Bits n → Bits k → A) :=
  prep n k (select p (prep n k x))

def signal (p : Bits n → Row k) (x : Bits k → A) (q : Bits k) :=
  total n (fun a => pauli (p a) x q)

def inject [Zero A] (n : Nat) (x : Bits k → A) (a : Bits n) (q : Bits k) :=
  level (x q) n a

variable [Zero A] [Sums A]

private theorem topBlock (p : Bits n → Row k) (x : Bits k → A) (q : Bits k) :
    encode p (inject n x) (vacuum n) q = signal p x q := by
  unfold encode prep
  rw [project]
  apply totalEq
  intro i
  unfold select pauli
  exact congrArg (phase _) (prepare n (x _) i)

omit [Zero A] [Sums A] in
private theorem signalEq {p s : Bits n → Row k} (same : ∀ i, p i = s i) (x : Bits k → A) (q : Bits k) :
    signal p x q = signal s x q := totalEq _ (fun i => congrArg (fun r => pauli r x q) (same i))

variable {B : Type} [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem phaseGram (e : Bool × Bool) (x y : A) : f.pair (phase e x) (phase e y) = f.pair x y := by
  obtain ⟨i,s⟩ := e
  have pos (u v : A) : f.pair (sign s u) (sign s v) = f.pair u v := by
    cases s
    · rfl
    · exact weightMinus f u v
  unfold phase
  rw [pos]
  cases i
  · rfl
  · exact (f.spin _ _).trans (f.spin x y)

private theorem rowGram (p : Row k) (x y : Bits k → A) :
    overlap f k (pauli p x) (pauli p y) = overlap f k x y := by
  refine Eq.trans ?_ (totalXor k p.x (fun i => f.pair (x i) (y i)))
  exact totalEq k (fun i => phaseGram f (factor p (xorBits k p.x i)) _ _)

def gram (n k : Nat) (x y : Bits n → Bits k → A) :=
  total n (fun i => overlap f k (x i) (y i))

omit [Zero A] [Sums A] in
private theorem transposeGram (n k : Nat) (x y : Bits n → Bits k → A) :
    gram f n k x y = total k (fun q => overlap f n (fun i => x i q) (fun i => y i q)) :=
  totalSwap n k (fun i q => f.pair (x i q) (y i q))

private theorem prepGram (n k : Nat) (x y : Bits n → Bits k → A) :
    gram f n k (prep n k x) (prep n k y) = gain n (gram f n k x y) := by
  rw [transposeGram, transposeGram f n k x y, ← totalMap k _ (gain n) (gainAdd n)]
  exact totalEq k (fun q => (walshLaws f n (fun i => x i q) (fun i => y i q)).2)

private theorem selectGram (p : Bits n → Row k) (x y : Bits n → Bits k → A) :
    gram f n k (select p x) (select p y) = gram f n k x y :=
  totalEq n (fun i => rowGram f (p i) (x i) (y i))

-- No hypothesis about the occupation of a selected intermediate state.
private theorem unitaryBlock (p : Bits n → Row k) (x y : Bits n → Bits k → A) :
    gram f n k (encode p x) (encode p y) = gain n (gain n (gram f n k x y)) := by
  unfold encode
  rw [prepGram, selectGram, prepGram]

end
end Molecular

/- A temporary AND. For fixed control labels a,b these gates operate on
   the two amplitudes of the work wire. The labels are never measured. -/
namespace Molecular
open Rotation Sums

inductive Op where
  | h | t | td | s
  | cx (control : Bool)
  | cz (a b : Bool)

def core (a b : Bool) : List Op :=
  [.t,.cx b,.td,.cx a,.t,.cx b,.td,.cx a]

def load (a b : Bool) : List Op :=
  [.h,.t,.cx b,.td,.cx a,.t,.cx b,.td,.cx a,.h,.s]

def feed (a b c r : Bool) : List Op :=
  let reset := bif r then [Op.cx true] else []
  bif c then Op.cz a b :: reset else reset

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Rotation A]

def op : Op → A × A → A × A
  | .h, u => (u.1+u.2, u.1 + -u.2)
  | .t, u => (u.1, turn u.2)
  | .td, u => (u.1, back u.2)
  | .s, u => (u.1, turn (turn u.2))
  | .cx c, u => bif c then (u.2,u.1) else u
  | .cz a b, u => (sign (a && b) u.1, sign (a && b) u.2)

def run : List Op → A × A → A × A
  | [], u => u
  | g :: gs, u => run gs (op g u)

def place (b : Bool) (x : A) : A × A := bif b then (0,x) else (x,0)

def atWire (m : Bool) (u : A × A) := bif m then u.2 else u.1

def measure (m : Bool) (u : A × A) := place m (atWire m (op .h u))

def scrub (a b m c r : Bool) (x : A) :=
  run (feed a b c r) (measure m (run (load a b) (x,0)))

variable [Sums A]

private theorem backTwice (x : A) : back (back x) = -turn (turn x) := by
  change -turn (turn (turn (back x))) = _
  rw [forwardBack]

private theorem rootZero : turn (0 : A) = 0 := by
  have h := distribute (0 : A) 0
  rw [right] at h
  exact (recover _ (turn (0 : A))).symm.trans
    ((congrArg (fun y => y + -turn (0 : A)) h.symm).trans (cancel _))

private theorem middle (a b : Bool) (x y : A) : run (core a b) (x,y) =
    bif a && b then (-turn (turn x),turn (turn y)) else (x,y) := by
  cases a <;> cases b <;> dsimp only [core, run, op, cond, Bool.and]
  · rw [backForward,backForward]
  · rw [forwardBack,backForward]
  · rw [backForward,backForward]
  · rw [backTwice]

private theorem loaded (a b : Bool) (x : A) :
    run (load a b) (x,0) = place (a && b) (x+x) := by
  change op .s (op .h (run (core a b) (x + 0,x + -0))) = _
  rw [right, negZero, right, middle]
  cases a && b
  · change (x+x, turn (turn (x + -x))) = (x+x,0)
    rw [cancel,rootZero,rootZero]
  · change (-turn (turn x) + turn (turn x),
      turn (turn (-turn (turn x) + -turn (turn x)))) = (0,x+x)
    rw [comm, cancel, distribute, distribute, turnNegative, turnNegative, fourth, opposite]

private theorem interference (m d : Bool) (x : A) :
    measure m (place d x) = place m (sign (d && m) x) := by
  cases m <;> cases d <;> dsimp only [measure, place, atWire, op, sign, Bool.and, cond]
  · rw [right]
  · rw [left]
  · rw [negZero, right]
  · rw [left]

private theorem corrected (a b c r m : Bool) (x : A) :
    run (feed a b c r) (place m x) =
      place (m ^^ r) (sign ((a && b) && c) x) := by
  have ns : sign (a && b) (0 : A) = 0 := by
    cases a && b
    · rfl
    · exact negZero
  have h : ((a && b) && false) = false := by cases a && b <;> rfl
  have e : ((a && b) && true) = (a && b) := by cases a && b <;> rfl
  cases c <;> cases r <;> cases m <;>
    dsimp only [feed, run, op, place, cond] <;>
    first | rw [h]; rfl | rw [ns,e] <;> rfl

private theorem scrubLaw (a b m c r : Bool) (x : A) :
    scrub a b m c r x = place (m ^^ r) (sign (residual a b m c) (x+x)) := by
  have e : (((a && b) && c) ^^ ((a && b) && m)) = residual a b m c := by
    unfold residual
    cases a && b <;> cases c <;> cases m <;> rfl
  rw [scrub, loaded, interference, corrected, signTwice, e]

private theorem scrubClean (a b m : Bool) (x : A) : scrub a b m m m x = (x+x,0) := by
  have off : residual a b m m = false := by
    unfold residual
    cases a && b <;> cases m <;> rfl
  rw [scrubLaw, off]
  cases m <;> rfl

end
end Molecular

/- Compute into clean wires, use their actual labels for SELECT, then
   measure in reverse order. No branch amplitudes are added together. -/
namespace Molecular
open Rotation Sums

def conjunction : (r : Nat) → Bits r → Bits r → Bits r
  | 0, _, _ => ()
  | r+1, (a,u), (b,v) => (a && b,conjunction r u v)

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

omit [Add A] [Neg A] [Sums A] in
private theorem levelZero (r : Nat) (w : Bits r) : level (0 : A) r w = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · exact ih w
    · rfl

private theorem levelAdd (r : Nat) (w : Bits r) (x y : A) :
    level (x+y) r w = level x r w + level y r w := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · exact ih w
    · exact (right (0 : A)).symm

private theorem gainZero (r : Nat) : gain r (0 : A) = 0 :=
  (uniform r _).symm.trans (zeroSum r)

private theorem walshMap (n : Nat) (f : Bits n → A) (t : A → A)
    (law : ∀ u v, t (u+v) = t u + t v) (a : Bits n) :
    walsh n (fun i => t (f i)) a = t (walsh n f a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    rw [walsh, walsh, ih (fun i => f (false,i)), ih (fun i => f (true,i)), law]
    cases b
    · rfl
    · exact congrArg (fun y => t (walsh n (fun i => f (false,i)) a) + y) (mapOpposite t law _).symm

variable [Rotation A] {k : Nat}

private theorem phaseAdd (e : Bool × Bool) (x y : A) :
    phase e (x+y) = phase e x + phase e y := by
  unfold phase
  cases e.1
  · exact signAdd e.2 x y
  · change sign _ (turn (turn (x+y))) = _
    rw [distribute, distribute, signAdd]
    rfl

private theorem phaseZero (e : Bool × Bool) : phase e (0 : A) = 0 := by
  have h := phaseAdd e (0 : A) 0
  rw [right] at h
  exact (recover _ (phase e (0 : A))).symm.trans
    ((congrArg (fun y => y + -phase e (0 : A)) h.symm).trans (cancel _))

def visit : (r : Nat) → Bits r → Bits r → Bits r →
    (Bits r → Row k) → (Bits k → A) → Bits r → Bits k → A
  | 0, _, _, _, p, x, _, q => pauli (p ()) x q
  | r+1, (a,u), (b,v), (m,ms), p, x, (w,ws), q =>
    let child := fun t => visit r u v ms (fun i => p (t,i))
      (fun j => atWire t (run (load a b) (x j,0))) ws q
    atWire w (run (feed a b m m) (measure m (child false,child true)))

private theorem propagated (d t : Bool) (p : Bool → Row k) (x : Bits k → A)
    (q : Bits k) (r : Nat) (w : Bits r) :
    level (gain r (pauli (p t) (fun j => atWire t (place d (x j + x j))) q)) r w =
    atWire t (place d (level (gain (r+1) (pauli (p d) x q)) r w)) := by
  have active (p : Row k) : pauli p (fun j => x j + x j) q = pauli p x q + pauli p x q :=
    phaseAdd _ _ _
  have silent (p : Row k) : pauli p (fun _ => (0 : A)) q = 0 := phaseZero _
  cases d <;> cases t <;> dsimp only [place,atWire,cond]
  · rw [active, gainAdd]; rfl
  · rw [silent, gainZero, levelZero]
  · rw [silent, gainZero, levelZero]
  · rw [active, gainAdd]; rfl

private theorem oneErase (a b m : Bool) (x : A) :
    run (feed a b m m) (measure m (place (a && b) x)) = (x,0) := by
  rw [interference, corrected, signTwice]
  have zero (u : Bool) : (u ^^ u) = false := by cases u <;> rfl
  rw [zero,zero]; rfl

private theorem visitLaw (r : Nat) (u v ms : Bits r) (p : Bits r → Row k) (x : Bits k → A)
    (ws : Bits r) (q : Bits k) :
    visit r u v ms p x ws q =
      level (gain r (pauli (p (conjunction r u v)) x q)) r ws := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,v⟩ := v
    obtain ⟨m,ms⟩ := ms
    obtain ⟨w,ws⟩ := ws
    let row := fun t => p (t,conjunction r u v)
    let result := level (gain (r+1) (pauli (row (a && b)) x q)) r ws
    let child := fun t => visit r u v ms (fun i => p (t,i))
      (fun j => atWire t (run (load a b) (x j,0))) ws q
    have pair (t : Bool) : child t = atWire t (place (a && b) result) := by
      unfold child
      rw [ih]
      unfold pauli
      dsimp only
      rw [loaded]
      exact propagated (a && b) t row x q r ws
    have joined : (child false,child true) = place (a && b) result :=
      Prod.ext (pair false) (pair true)
    change atWire w (run (feed a b m m) (measure m (child false,child true))) = _
    rw [joined,oneErase]
    cases w <;> rfl

end
end Molecular

namespace Molecular
open Sums

structure Schedule (n r k : Nat) where
  first : Bits n → Bits r
  second : Bits n → Bits r
  table : Bits n → Bits r → Row k

section
variable {n r k : Nat} (s : Schedule n r k)

def resolved (i : Bits n) := s.table i (conjunction r (s.first i) (s.second i))

variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def branch (m : Bits r) (x : Bits n → Bits k → A) (w : Bits r) (a : Bits n) (q : Bits k) :=
  walsh n (fun i => visit r (s.first i) (s.second i) m (s.table i) (prep n k x i) w q) a

omit [Zero A] [Sums A] [Rotation A] in
private theorem walshEq (n : Nat) {g h : Bits n → A} (e : ∀ i, g i = h i) (a : Bits n) :
    walsh n g a = walsh n h a := by
  induction n with
  | zero => exact e ()
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    rw [walsh, walsh, ih (g := fun j => g (false,j)) (h := fun j => h (false,j))
      (fun j => e (false,j)), ih (g := fun j => g (true,j)) (h := fun j => h (true,j))
      (fun j => e (true,j))]

-- Three Hadamards per AND, including the measurement. Each individual
-- numerator carries the factor 2^r, hence each normalized branch has
-- the same action times 1 / sqrt(2)^r.
private theorem branchExact (m : Bits r) (x : Bits n → Bits k → A) (w : Bits r) (a : Bits n) (q : Bits k) :
    branch s m x w a q = level (gain r (encode (resolved s) x a q)) r w := by
  let t := fun z : A => level (gain r z) r w
  have add (u v : A) : t (u+v) = t u + t v := by
    unfold t
    rw [gainAdd, levelAdd]
  refine Eq.trans ?_ (walshMap n (fun i => select (resolved s) (prep n k x) i q) t add a)
  exact walshEq n (fun i => visitLaw r (s.first i) (s.second i) m (s.table i) (prep n k x i) w q) a

variable {B : Type} [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem cleanGram (r : Nat) (x y : A) :
    overlap f r (level x r) (level y r) = f.pair x y := by
  have z : f.pair 0 0 = 0 := by
    have d := f.first 0 0 0
    rw [right] at d
    exact (recover _ (f.pair 0 0)).symm.trans
      ((congrArg (fun y => y + -f.pair 0 0) d.symm).trans (cancel _))
  induction r with
  | zero => rfl
  | succ r ih =>
    change overlap f r (level x r) (level y r) + total r (fun _ => f.pair 0 0) = _
    rw [ih,z,zeroSum,right]

omit [Zero A] [Sums A] [Zero B] [Neg B] [Sums B] in
private theorem gainGram (r : Nat) (x y : A) :
    f.pair (gain r x) (gain r y) = gain r (gain r (f.pair x y)) := by
  have leftGain (a b : A) : f.pair (gain r a) b = gain r (f.pair a b) := by
    rw [← uniform, ← uniform, totalMap r (fun _ => a) (fun u => f.pair u b)
      (fun u v => f.first u v b)]
  have rightGain (a b : A) : f.pair a (gain r b) = gain r (f.pair a b) := by
    rw [← uniform, ← uniform, totalMap r (fun _ => b) (f.pair a) (f.second a)]
  rw [leftGain,rightGain]

def workGram (n r k : Nat) (x y : Bits r → Bits n → Bits k → A) :=
  total n (fun a => total k (fun q => overlap f r (fun w => x w a q) (fun w => y w a q)))

private theorem branchGram (m : Bits r) (x y : Bits n → Bits k → A) :
    workGram f n r k (branch s m x) (branch s m y) =
      gain r (gain r (gain n (gain n (gram f n k x y)))) := by
  rw [← unitaryBlock f (resolved s)]
  unfold workGram gram overlap
  rw [← totalMap n _ (gain r) (gainAdd r), ← totalMap n _ (gain r) (gainAdd r)]
  apply totalEq
  intro i
  rw [← totalMap k _ (gain r) (gainAdd r), ← totalMap k _ (gain r) (gainAdd r)]
  apply totalEq
  intro j
  rw [← gainGram, ← cleanGram f r]
  apply totalEq
  intro w
  dsimp only
  rw [branchExact, branchExact]

private theorem complete (x y : Bits n → Bits k → A) :
    total r (fun m => workGram f n r k (branch s m x) (branch s m y)) =
      gain r (gain r (gain r (gain n (gain n (gram f n k x y))))) := by
  rw [← uniform r]
  exact totalEq r (fun m => branchGram s f m x y)

end
end Molecular

/- Integer weights act by repeated addition. This does not require
   division, an order, a norm or a preferred scalar field. -/
namespace Molecular
open Sums

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

def copies : Nat → A → A
  | 0, _ => 0
  | n+1, x => copies n x + x

def scale : Int → A → A
  | .ofNat n, x => copies n x
  | .negSucc n, x => -copies (n+1) x

private theorem copiesAdd (a b : Nat) (x : A) :
    copies (a+b) x = copies a x + copies b x := by
  induction b with
  | zero => exact (right _).symm
  | succ b ih =>
    change copies (a+b) x + x = copies a x + (copies b x + x)
    rw [ih,assoc]

private theorem scaleBal (a b : Nat) (x : A) :
    scale (bal a b) x = copies a x + -copies b x := by
  induction a generalizing b with
  | zero =>
    rw [copies,left]
    cases b
    · exact negZero.symm
    · rfl
  | succ a ih =>
    cases b with
    | zero =>
      rw [positive]
      change copies (a+1) x = copies (a+1) x + -(0 : A)
      rw [negZero, right]
    | succ b =>
      rw [shrink,ih]
      change _ = copies a x + x + -(copies b x + x)
      rw [flipSum,interchange (copies a x) x,cancel,right]

private theorem scaleAdd (u v : Int) (x : A) : scale (u+v) x = scale u x + scale v x := by
  obtain ⟨a,b,rfl⟩ := express u
  obtain ⟨c,d,rfl⟩ := express v
  rw [intSum, scaleBal, scaleBal, scaleBal, copiesAdd, copiesAdd, flipSum, interchange]

private theorem scaleNeg (u : Int) (x : A) : scale (-u) x = -scale u x :=
  mapOpposite (fun a => scale a x) (fun a b => scaleAdd a b x) u

private theorem scaleZero (u : Int) : scale u (0 : A) = 0 := by
  have z (n : Nat) : copies n (0 : A) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [copies, ih, right]
  cases u with
  | ofNat n => exact z n
  | negSucc n => rw [scale,z,negZero]

private theorem scaleOne (x : A) : scale 1 x = x := left _

private theorem scaleProduct (u v : Int) (x : A) :
    scale (u*v) x = scale u (scale v x) := by
  have h (n : Nat) : scale (v * Int.ofNat n) x = copies n (scale v x) := by
    induction n with
    | zero =>
      have e : v * Int.ofNat 0 = 0 := by cases v <;> rfl
      rw [e]; rfl
    | succ n ih =>
      have e : v * 1 = v := by
        cases v with
        | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
        | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))
      change scale (v * (Int.ofNat n + 1)) x = _
      rw [intDistrib, e, scaleAdd, ih]; rfl
  rw [intProductComm]
  cases u with
  | ofNat n => exact h n
  | negSucc n =>
    change scale (v * -Int.ofNat (n+1)) x = _
    rw [mapOpposite (fun a => v*a) (intDistrib v), scaleNeg, h]; rfl

def sector {k : Nat} (n : Nat) (x : Bits k → A) : Prop :=
  ∀ q, copies (particles k q) (x q) = copies n (x q)

def shift {k : Nat} (n : Nat) (slope : Int → Int) (q : Bits k) : Int :=
  let d := bal (particles k q) n
  slope d * d

def centered {k : Nat} (n : Nat) (slope : Int → Int)
    (h : (Bits k → A) → Bits k → A) (x : Bits k → A) (q : Bits k) :=
  h x q + -scale (shift n slope q) (x q)

private theorem centeredOn {k : Nat} (n : Nat) (slope : Int → Int)
    (h : (Bits k → A) → Bits k → A) (x : Bits k → A) (atN : sector n x) (q : Bits k) :
    centered n slope h x q = h x q := by
  unfold centered shift
  dsimp only
  rw [scaleProduct,scaleBal,atN,cancel,scaleZero,negZero,right]

variable [Rotation A]

-- A fit on the full space is equivalent to a projected identity there.
-- The two operators then agree on every vector in the specified sector.
theorem sectorProjection {n r k : Nat} (s : Schedule n r k) (p : Nat) (slope : Int → Int)
    (h : (Bits k → A) → Bits k → A) :
    (∀ x q, signal (resolved s) x q = centered p slope h x q) ↔
    (∀ x q, encode (resolved s) (inject n x) (vacuum n) q = centered p slope h x q) ∧
    (∀ x, sector p x → ∀ m w q, branch s m (inject n x) w (vacuum n) q =
      level (gain r (h x q)) r w) := by
  constructor
  · intro fit
    constructor
    · intro x q
      rw [topBlock, fit]
    · intro x atN m w q
      rw [branchExact, topBlock, fit, centeredOn _ _ _ _ atN]
  · intro e x q
    exact (topBlock _ _ _).symm.trans (e.1 x q)

end
end Molecular

/- A controlled exchange. The control wires contribute T on b, T on a
   and the conjugate T on a XOR b. They commute with the target Hadamard. -/
namespace Molecular
open Sums Rotation

def ccx (a b t : Bool) := (a && b) ^^ t

def fredkin (l u v : Bool) :=
  let v' := u ^^ v
  let u' := ccx l v' u
  (u',u' ^^ v')

private theorem exchanged (l u v : Bool) :
    fredkin l u v = bif l then (v,u) else (u,v) := by
  cases l <;> cases u <;> cases v <;> rfl

private theorem restored (l u v : Bool) :
    fredkin l (fredkin l u v).1 (fredkin l u v).2 = (u,v) := by
  rw [exchanged, exchanged]
  cases l <;> rfl

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def onControl (a b : Bool) (x : A) :=
  let u := bif b then turn x else x
  let v := bif a then turn u else u
  bif a ^^ b then back v else v

def toffoliCore (a b : Bool) (x y : A) :=
  let u := run [.cx b,.td,.cx a,.t,.cx b,.td,.cx a,.t] (x,y)
  (onControl a b u.1,onControl a b u.2)

def toffoli (a b : Bool) (x y : A) :=
  let u := op .h (x,y)
  op .h (toffoliCore a b u.1 u.2)

private theorem ccPhase (a b : Bool) (x y : A) :
    toffoliCore a b x y = (x,sign (a && b) y) := by
  cases a <;> cases b <;>
    dsimp only [toffoliCore,onControl,run,op,cond,Bool.and,Bool.xor,sign]
  · rw [forwardBack, forwardBack]; rfl
  · rw [forwardBack, forwardBack, backForward, backForward]; rfl
  · rw [forwardBack, forwardBack, backForward, backForward]; rfl
  · rw [forwardBack, forwardBack, fourth]; rfl

private theorem doubleHadamard (x y : A) :
    op .h (x+y,x + -y) = (x+x,y+y) := by
  change (x+y+(x + -y),x+y + -(x + -y)) = _
  rw [interchange, cancel, right, flipSum, opposite, interchange, cancel, left]

private theorem ccAction (a b : Bool) (x y : A) :
    toffoli a b x y = bif a && b then (y+y,x+x) else (x+x,y+y) := by
  change op .h (toffoliCore a b (x+y) (x + -y)) = _
  rw [ccPhase]
  cases a && b
  · exact doubleHadamard x y
  · change op .h (x+y,-(x + -y)) = (y+y,x+x)
    rw [flipSum,opposite,comm x y, comm (-x) y,doubleHadamard]

-- The factor 2 clears precisely the two Hadamard denominators of CCX.
theorem controlledExchange (a b l u v t : Bool) (x y : A) :
    atWire t (toffoli a b x y) = atWire (ccx a b t) (x+x,y+y) ∧
    fredkin l u v = (ccx l (u ^^ v) u,ccx l (u ^^ v) u ^^ (u ^^ v)) ∧
    fredkin l (fredkin l u v).1 (fredkin l u v).2 = (u,v) := by
  refine ⟨?_,rfl,restored l u v⟩
  rw [ccAction]
  unfold ccx
  cases a && b <;> cases t <;> rfl
end
end Molecular

/- An eight-record bank. The high address visits 11, 01, 00, 10 with
   one flag and two writable records. All additions here are XOR. -/
namespace Molecular

def flag01 (b w : Bool) := w ^^ b
def flag00 (a b w : Bool) := (!flag01 b w) ^^ a
def flag10 (a b w : Bool) := (!flag00 a b w) ^^ b

private theorem flagCycle (a b w : Bool) :
    (flag10 a b w ^^ a) = w ∧
    ((!((!(w ^^ a)) ^^ b)) ^^ a ^^ b) = w := by
  cases a <;> cases b <;> cases w <;> exact ⟨rfl,rfl⟩

abbrev Records (n : Nat) := Bits n × Bits n
abbrev Bank (n : Nat) := Bool → Bool → Records n

def empty (n : Nat) : Records n := (vacuum n, vacuum n)

def swapBlock : (n : Nat) → Bool → Records n → Records n
  | 0, _, p => p
  | n+1, l, ((u,x),(v,y)) =>
    let head := fredkin l u v
    let tail := swapBlock n l (x,y)
    ((head.1,tail.1),(head.2,tail.2))

section
variable {n : Nat}

private theorem swapBlockLaw (l : Bool) (p : Records n) :
    swapBlock n l p = bif l then (p.2,p.1) else p := by
  induction n with
  | zero =>
    obtain ⟨⟨⟩,⟨⟩⟩ := p
    cases l <;> rfl
  | succ n ih =>
    obtain ⟨⟨u,x⟩,⟨v,y⟩⟩ := p
    rw [swapBlock]
    dsimp only
    rw [exchanged,ih]
    cases l <;> rfl

private theorem swapTwice (l : Bool) (p : Records n) :
    swapBlock n l (swapBlock n l p) = p := by
  rw [swapBlockLaw,swapBlockLaw]
  cases l <;> rfl

def put (g : Bool) (t p : Records n) : Records n :=
  bif g then (xorBits n t.1 p.1,xorBits n t.2 p.2) else p

private theorem putTwice (g : Bool) (t p : Records n) : put g t (put g t p) = p := by
  cases g
  · rfl
  · exact Prod.ext (flipBack n _ _) (flipBack n _ _)

private theorem putEmpty (t : Records n) : put true t (empty n) = t := by
  have e (x : Bits n) : xorBits n x (vacuum n) = x := by
    clear t
    induction n with
    | zero => cases x; rfl
    | succ n ih =>
      obtain ⟨u,x⟩ := x
      exact Prod.ext (by cases u <;> rfl) (ih x)
  exact Prod.ext (e t.1) (e t.2)

variable (d : Bank n) (a b : Bool)

def forward (w : Bool) (p : Records n) :=
  put (flag10 a b w) (d true false)
    (put (flag00 a b w) (d false false)
      (put (flag01 b w) (d false true) (put w (d true true) p)))

def reverseWalk (w : Bool) (p : Records n) :=
  put w (d true true)
    (put (flag01 b w) (d false true)
      (put (flag00 a b w) (d false false) (put (flag10 a b w) (d true false) p)))

private theorem returnWalk (w : Bool) (p : Records n) :
    reverseWalk d a b w (forward d a b w p) = p := by
  unfold reverseWalk forward
  rw [putTwice,putTwice,putTwice,putTwice]

private theorem fetched : forward d a b (a && b) (empty n) = d a b := by
  cases a <;> cases b <;> exact putEmpty _

def route (l w undo : Bool) (x : Bits n) :=
  let p := swapBlock n l (forward d a b w (empty n))
  (xorBits n p.1 x, reverseWalk d a b w (bif undo then swapBlock n l p else p))

def lookup (l : Bool) := bif l then (d a b).2 else (d a b).1

-- The second output contains all routing wires, not just the visible target.
private theorem selectSwap (l : Bool) (x : Bits n) :
    route d a b l (a && b) true x = (xorBits n (lookup d a b l) x, empty n) := by
  unfold route
  dsimp only [cond]
  rw [swapTwice,returnWalk,fetched,swapBlockLaw]
  cases l <;> rfl

theorem skipCriterion (l : Bool) (x : Bits n) :
    route d a b l (a && b) false x = route d a b l (a && b) true x ↔
      (l = false ∨ (d a b).1 = (d a b).2) := by
  have inject (w : Bool) (p : Records n) :
      forward d a b w (reverseWalk d a b w p) = p := by
    unfold forward reverseWalk
    rw [putTwice,putTwice,putTwice,putTwice]
  unfold route
  dsimp only [cond]
  rw [swapTwice,fetched,swapBlockLaw]
  constructor
  · intro h
    have e := congrArg (fun y => (forward d a b (a && b) y.2).2) h
    dsimp only at e
    rw [inject,inject] at e
    cases l
    · exact Or.inl rfl
    · exact Or.inr e
  · intro h
    cases l
    · rfl
    · have eq : ((d a b).2,(d a b).1) = d a b :=
        Prod.ext (h.elim (fun h => nomatch h) Eq.symm) (h.elim (fun h => nomatch h) id)
      dsimp only [cond]
      rw [eq]

end

def gates : Bank 1 := fun a b => ((a && b,()),(a || b,()))

theorem lostRecord (x : Bits 1) :
    route gates false true true false false x =
      (xorBits 1 (true,()) x, ((true,()),(true,()))) ∧
    route gates false true true false false x ≠ route gates false true true false true x :=
  ⟨rfl, fun e => ((skipCriterion _ _ _ _ _).mp e).elim (fun h => nomatch h)
    (fun h => Bool.noConfusion (congrArg Prod.fst h))⟩

end Molecular

namespace Molecular
open Rotation Sums

-- Simultaneous zero-relative-phase and clean-work criterion. Checking
-- the hit controls on just one nonzero vector already forces both bits.
private theorem hitTest (m c r : Bool) (h : scrub true true m c r (1 : Four) = (1+1,0)) :
    c = m ∧ r = m := by
  have e := congrArg (fun z => z.1.a) h
  rw [scrubLaw] at e
  cases m <;> cases c <;> cases r <;>
    first | exact ⟨rfl,rfl⟩ | exact False.elim ((by decide : (0 : Int) ≠ 2) e)
          | exact False.elim ((by decide : (-2 : Int) ≠ 2) e)

theorem feedbackIff (m c r : Bool) :
    (∀ a b (x : Four), scrub a b m c r x = (x+x,0)) ↔ c = m ∧ r = m := by
  constructor
  · intro h
    exact hitTest m c r (h true true 1)
  · rintro ⟨rfl,rfl⟩ a b x
    exact scrubClean a b _ x

-- On the two coherent slices 00 and 11, dropping the CZ for outcome 1
-- changes (2,2) to (2,-2) even though the work wire returns to zero.
theorem missingPhase :
    scrub false false true false true (1 : Four) = (1+1,0) ∧
    scrub true true true false true (1 : Four) = (-(1+1),0) ∧
    (scrub true true true false true (1 : Four)).1 +
      (scrub false false true false true (1 : Four)).1 = 0 ∧
    (scrub true true true true true (1 : Four)).1 +
      (scrub false false true true true (1 : Four)).1 ≠ 0 := by
  rw [scrubLaw,scrubLaw,scrubClean,scrubClean]
  exact ⟨rfl,rfl,rfl,fun e => (by decide : (4 : Int) ≠ 0) (congrArg Four.a e)⟩

private theorem quiet (n : Nat) (w : Bits n) (dirty : w ≠ vacuum n)
    {A : Type} [Zero A] (x : A) : level x n w = 0 := by
  induction n with
  | zero => cases w; exact False.elim (dirty rfl)
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · exact ih w (fun e => dirty (congrArg (Prod.mk false) e))
    · rfl

private theorem clean (n : Nat) {A : Type} [Zero A] (x : A) : level x n (vacuum n) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

section
variable {n : Nat} (d : Bank n) (a b l : Bool)

-- Physical lookup in a fixed address slice. The single work wire is
-- computed before the forward walk and consumed after its inverse.
def bankRow (w : Bits 1) : Row n :=
  ⟨(route d a b l w.1 true (vacuum n)).1, vacuum n,false⟩

private theorem xorTarget {A : Type} [Add A] [Neg A] [Rotation A] (x : Bits n → A) (q : Bits n) :
    pauli (bankRow d a b l (a && b,())) x q = x (xorBits n (lookup d a b l) q) := by
  have zeroZ (k : Nat) (u v : Bits k) :
      yPhase k u (vacuum k) = (false,false) ∧ (yPhase k (vacuum k) v).1 = false := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨c,u⟩ := u
      obtain ⟨f,v⟩ := v
      obtain ⟨h,e⟩ := ih u v
      rw [vacuum, yPhase, parityStep, h,e]
      cases c <;> exact ⟨rfl,rfl⟩
  have rev (z : Bits n) : xorBits n z (vacuum n) = z :=
    congrArg Prod.fst (putEmpty (z,vacuum n))
  unfold pauli bankRow
  dsimp only
  rw [selectSwap]
  dsimp only [phase,factor]
  rw [rev,(zeroZ n _ q).1,(zeroZ n (vacuum n) _).2]
  rfl

theorem dynamicLookup {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]
    (x : Bits n → A) (q t : Bits n) (m w : Bool) :
    route d a b l (a && b) true t = (xorBits n (lookup d a b l) t, empty n) ∧
    visit 1 (a,()) (b,()) (m,()) (bankRow d a b l) x (w,()) q =
      level (gain 1 (x (xorBits n (lookup d a b l) q))) 1 (w,()) ∧
    visit 1 (a,()) (b,()) (m,()) (bankRow d a b l) x (true,()) q = 0 ∧
    visit 1 (a,()) (b,()) (m,()) (bankRow d a b l) x (false,()) q =
      x (xorBits n (lookup d a b l) q) + x (xorBits n (lookup d a b l) q) := by
  have law (j : Bool) := visitLaw 1 (a,()) (b,()) (m,()) (bankRow d a b l) x (j,()) q
  refine ⟨selectSwap d a b l t,?_,law true,?_⟩
  · exact (law w).trans (congrArg (fun z => level (gain 1 z) 1 (w,())) (xorTarget d a b l x q))
  · exact (law false).trans (congrArg (gain 1) (xorTarget d a b l x q))

end
end Molecular

/- Relative phases on a dirty target. The two surrounding operations
   are actual reverse gate lists. The inner operation may depend on the
   routed bit and may include another corrected sandwich. -/
namespace Molecular
open Rotation Sums

def reverseCore (a b : Bool) : List Op :=
  [.cx a,.t,.cx b,.td,.cx a,.t,.cx b,.td]

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def quarter (x : A) := turn (turn x)

def unload (a b : Bool) (x y : A) :=
  op .h (run (reverseCore a b) (op .h (x,back (back y))))

omit [Zero A] [Sums A] in
private theorem quarterAdd (x y : A) : quarter (x+y) = quarter x + quarter y := by
  unfold quarter
  rw [distribute,distribute]

private theorem quarterNeg (x : A) : quarter (-x) = -quarter x :=
  mapOpposite quarter quarterAdd x

private theorem reverseMiddle (a b : Bool) (x y : A) : run (reverseCore a b) (x,y) =
    bif a && b then (quarter x,-quarter y) else (x,y) := by
  cases a <;> cases b <;> dsimp only [reverseCore,run,op,cond,Bool.and]
  · rw [backForward,backForward]
  · rw [backForward,forwardBack]
  · rw [backForward,backForward]
  · rw [backTwice]; rfl

private theorem crossed (x y : A) : op .h (quarter (x+y),-quarter (x + -y)) =
    (quarter (y+y),quarter (x+x)) := by
  rw [quarterAdd, quarterAdd, quarterNeg,flipSum,opposite,comm (-quarter x) (quarter y),
    comm (quarter x) (quarter y), doubleHadamard,quarterAdd,quarterAdd]

private theorem anyLoad (a b : Bool) (x y : A) :
    run (load a b) (x,y) =
      bif a && b then (-quarter (y+y),x+x) else (x+x,quarter (y+y)) := by
  change op .s (op .h (run (core a b) (x+y,x + -y))) = _
  rw [middle]
  cases a && b <;> dsimp only [cond]
  · rw [doubleHadamard]; rfl
  · have e := crossed (-x) (-y)
    rw [← flipSum, ← flipSum, quarterNeg, quarterNeg,opposite,
      ← flipSum, ← flipSum,quarterNeg,quarterNeg] at e
    change op .s (op .h (-quarter (x+y),quarter (x + -y))) = _
    rw [e]
    change (-quarter (y+y),quarter (-quarter (x+x))) = _
    rw [quarterNeg, show quarter (quarter (x+x)) = -(x+x) from fourth _,opposite]

private theorem anyUnload (a b : Bool) (x y : A) :
    unload a b x y =
      bif a && b then (y+y,quarter (x+x)) else (x+x,-quarter (y+y)) := by
  unfold unload
  rw [backTwice]
  change op .h (run (reverseCore a b) (x + -quarter y,x + - -quarter y)) = _
  rw [reverseMiddle]
  cases a && b <;> dsimp only [cond]
  · rw [doubleHadamard, ← flipSum, ← quarterAdd]
  · rw [crossed, ← flipSum, ← quarterAdd, quarterNeg,
      show quarter (quarter (y+y)) = -(y+y) from fourth _, opposite]

def sandwich (a b : Bool) (f : Bool → A → A) (x y : A) :=
  let p := run (load a b) (x,y)
  unload a b (f false p.1) (f true p.2)

theorem relativePair (a b : Bool) (f : Bool → A → A)
    (linear : ∀ t u v, f t (u+v) = f t u + f t v)
    (spin : ∀ t u, f t (quarter u) = quarter (f t u)) (x y : A) :
    sandwich a b f x y = (gain 2 (f (ccx a b false) x), gain 2 (f (ccx a b true) y)) := by
  have inv (u : A) : quarter (quarter u) = -u := fourth _
  unfold sandwich
  rw [anyLoad, anyUnload]
  unfold ccx
  cases a && b
  · dsimp only [cond]
    rw [spin, ← quarterAdd,inv,opposite,linear,linear]
    rfl
  · dsimp only [cond]
    rw [mapOpposite (f false) (linear false),spin, ← flipSum, ← quarterAdd, quarterNeg,inv,
      opposite,linear,linear]
    rfl

-- The old CCX / CZ / CCX / CZ with arbitrary initial target t has
-- precisely the phase of a seven-T, Hadamard-free controlled Z.
theorem controlledPhase (a b t : Bool) (x y : A) :
    toffoliCore a b x y = (x,sign (a && b) y) ∧
    atWire t (toffoliCore a b x y) = sign ((a && b) && t) (atWire t (x,y)) ∧
    sign (ccx a b t) (sign t y) = (toffoliCore a b x y).2 := by
  rw [ccPhase,signTwice]
  unfold ccx
  cases a && b <;> cases t <;> exact ⟨rfl,rfl,rfl⟩

end
end Molecular

/- Four spin orbitals. Bit zero, printed on the right, is least significant.
   A double excitation flips all four bits. Y factors come in adjacent pairs.
   At this point we work on the entire sixteen-dimensional space. -/
namespace Molecular
open Sums

abbrev Spin := Bits 4

def spin (d c b a : Bool) : Spin := (d,c,b,a,())

def full : Spin := spin true true true true

def other (q : Spin) := xorBits 4 full q

inductive Orbit where
  | stay (z : Spin) (negative : Bool)
  | jump (high low : Bool)

open Orbit

def describe : Orbit → Row 4
  | .stay z s => ⟨vacuum 4,z,s⟩
  | .jump h l => ⟨full,spin h h l l,false⟩

structure Bands where
  diagonal : Int
  reverse : Int

instance : Add Bands := ⟨fun u v =>
  ⟨u.diagonal + v.diagonal,u.reverse + v.reverse⟩⟩

def times (n : Int) (b : Bands) : Bands := ⟨n*b.diagonal,n*b.reverse⟩

def bands (q : Spin) : Orbit → Bands
  | .stay z s => ⟨sign (s ^^ (yPhase 4 z q).1) 1,0⟩
  | .jump h l => ⟨0,sign ((h ^^ l) ^^ (yPhase 4 (spin h h l l) (other q)).1) 1⟩

-- All coefficients are integers in units of 3/128 Hartree. The sign
-- belongs to the row, so each list weight is a natural number.
abbrev Model := List (Nat × Orbit)

def spectrum (q : Spin) : Model → Bands
  | [] => ⟨0,0⟩
  | (n,p) :: ps => times (Int.ofNat n) (bands q p) + spectrum q ps

def mass : Model → Nat
  | [] => 0
  | (n,_) :: ps => n + mass ps

def flips : Model :=
  [(2,jump false false),(2,jump false true),(2,jump true false),(2,jump true true)]

def original : Model :=
  (4,stay (vacuum 4) true) ::
  (7,stay (spin false false false true) false) ::
  (7,stay (spin false true false false) false) ::
  (10,stay (spin false false true false) true) ::
  (10,stay (spin true false false false) true) ::
  (5,stay (spin false false true true) false) ::
  (5,stay (spin true true false false) false) ::
  (7,stay (spin false true false true) false) ::
  (7,stay (spin true false false true) false) ::
  (7,stay (spin false true true false) false) ::
  (7,stay (spin true false true false) false) :: flips

def reduced : Model :=
  (18,stay (vacuum 4) true) ::
  (17,stay (spin false false false true) false) ::
  (17,stay (spin false true false false) false) ::
  (2,stay (spin false false true true) true) ::
  (2,stay (spin true true false false) true) :: flips

def slopeH (d : Int) := 14 * d + 20

private theorem onSpin (P : Spin → Prop)
    (test : ∀ d c b a, P (spin d c b a)) (q : Spin) : P q := by
  obtain ⟨d,c,b,a,⟨⟩⟩ := q
  exact test d c b a

private theorem shiftBands (q : Spin) :
    spectrum q reduced = spectrum q original + ⟨-shift 2 slopeH q,0⟩ := by
  refine onSpin (fun q => spectrum q reduced = spectrum q original + ⟨-shift 2 slopeH q,0⟩) ?_ q
  intro d c b a
  cases d <;> cases c <;> cases b <;> cases a <;> rfl

private theorem zOnly (k : Nat) (z : Bits k) : yPhase k (vacuum k) z = (false,false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,z⟩ := z
    rw [vacuum, yPhase, ih]
    rfl

private theorem twoPairs (h l : Bool) : yPhase 4 full (spin h h l l) = (false,h ^^ l) := by
  cases h <;> cases l <;> rfl

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

def evaluate (x : Spin → A) (q : Spin) (b : Bands) :=
  scale b.diagonal (x q) + scale b.reverse (x (other q))

def hamiltonian (model : Model) (x : Spin → A) (q : Spin) :=
  evaluate x q (spectrum q model)

private theorem evaluateAdd (x : Spin → A) (q : Spin) (a b : Bands) :
    evaluate x q (a+b) = evaluate x q a + evaluate x q b := by
  change scale (a.diagonal + b.diagonal) (x q) +
    scale (a.reverse + b.reverse) (x (other q)) = _
  rw [scaleAdd,scaleAdd,interchange]
  rfl

private theorem reduction (x : Spin → A) (q : Spin) :
    hamiltonian reduced x q = centered 2 slopeH (hamiltonian original) x q := by
  unfold centered hamiltonian
  rw [shiftBands, evaluateAdd]
  change _ + (scale (-shift 2 slopeH q) (x q) + 0) = _
  rw [right,scaleNeg]

private theorem evaluateTimes (x : Spin → A) (q : Spin) (b : Bands) (n : Nat) :
    evaluate x q (times (Int.ofNat n) b) = copies n (evaluate x q b) := by
  dsimp only [times,evaluate]
  rw [scaleProduct,scaleProduct]
  change copies n _ + copies n _ = _
  induction n with
  | zero => exact right _
  | succ n ih => rw [copies,copies,copies,interchange,ih]

private theorem signedUnit (b : Bool) (x : A) : scale (sign b 1) x = sign b x := by
  cases b
  · exact scaleOne x
  · exact (scaleNeg 1 x).trans (congrArg Neg.neg (scaleOne x))

variable [Rotation A]

private theorem action (p : Orbit) (x : Spin → A) (q : Spin) :
    pauli (describe p) x q = evaluate x q (bands q p) := by
  cases p with
  | stay z s =>
    dsimp only [pauli,describe,phase,factor,bands,evaluate]
    rw [flipVacuum,zOnly,signedUnit,show (s ^^ false) = s from by cases s <;> rfl]
    exact (right _).symm
  | jump h l =>
    dsimp only [pauli,describe,phase,factor,bands,evaluate]
    rw [twoPairs,signedUnit,show (false ^^ (h ^^ l)) = (h ^^ l) from by
      cases h <;> cases l <;> rfl]
    exact (left _).symm

def pauliSum (x : Spin → A) (q : Spin) : Model → A
  | [] => 0
  | (n,p) :: ps => copies n (pauli (describe p) x q) + pauliSum x q ps

private theorem modelAction (s : Model) (x : Spin → A) (q : Spin) :
    pauliSum x q s = hamiltonian s x q := by
  unfold hamiltonian
  induction s with
  | nil => exact (right _).symm
  | cons u s ih =>
    obtain ⟨n,p⟩ := u
    rw [pauliSum,spectrum,evaluateAdd,ih,action]
    rw [evaluateTimes]

end
end Molecular

/- SELECT before the two erasures. The high work bits C and W are
   explicit inputs to the network. The exception at 50/51 uses a
   controlled exchange on system bits 0 and 2. -/
namespace Molecular
open Orbit Sums

abbrev Address := Bits 6

def address (e d a b l k : Bool) : Address := (e,d,a,b,l,k,())

def bits2 (x y : Bool) : Bits 2 := (x,y,())

def firstZ := stay (spin false false false true) false
def thirdZ := stay (spin false true false false) false
def offsetRow := stay (vacuum 4) true

def upper (e d : Bool) :=
  bif e then (bif d then offsetRow else thirdZ)
  else (bif d then firstZ else offsetRow)

def tailPair (a b k : Bool) : Orbit × Orbit :=
  bif a then (jump b false,jump b true)
  else bif b then (stay (spin false false true true) true, stay (spin true true false false) true)
  else (offsetRow,bif k then thirdZ else firstZ)

def pairAt (e d a b k : Bool) :=
  bif e && d then tailPair a b k else (upper e d,upper e d)

def coins (i : Address) :=
  let (e,d,a,b,l,k,_) := i
  let p := pairAt e d a b k
  bif l then p.2 else p.1

-- The raw mask denotes (-1)^(s+z.t), before an optional complement.
structure Mask where
  z : Spin
  s : Bool

def join (f g : Mask) : Mask := ⟨xorBits 4 f.z g.z,f.s ^^ g.s⟩

def initial (e d C : Bool) : Mask :=
  ⟨spin false (e ^^ C) false (d ^^ C),(!e) ^^ d⟩

def pairMask (lo hi : Bool) : Mask := ⟨spin hi hi lo lo,false⟩

def singled (enable k : Bool) : Mask :=
  ⟨spin false (enable && k) false (enable && !k),enable⟩

def terminal (enable b l : Bool) : Mask :=
  ⟨vacuum 4,enable && (!(b ^^ l))⟩

def network (i : Address) (wires : Bits 2) : Mask :=
  let (e,d,a,b,l,k,_) := i
  let (C,w,_) := wires
  let lo := C && (fredkin l (flag01 b w) a).1
  let hi := C && (fredkin l w b).1
  let one := C && (l && flag00 a b w)
  join (join (initial e d C) (pairMask lo hi))
    (join (singled one k) (terminal (C && a) b l))

def circuitRow (i : Address) (wires : Bits 2) : Row 4 :=
  let raw := network i wires
  let x := bif wires.1 && i.2.2.1 then full else vacuum 4
  ⟨x,raw.z, raw.s ^^ (yPhase 4 x raw.z).2⟩

def molecule : Schedule 6 2 4 where
  first i := bits2 i.1 i.2.2.1
  second i := bits2 i.2.1 i.2.2.2.1
  table := circuitRow

private theorem rowLaw (i : Address) : resolved molecule i = describe (coins i) := by
  obtain ⟨e,d,a,b,l,k,⟨⟩⟩ := i
  cases e <;> cases d <;> cases l <;> first | rfl | (cases a <;> cases b <;> cases k <;> rfl)

private theorem parityMerge (n : Nat) (u v t : Bits n) :
    (yPhase n (xorBits n u v) t).1 = ((yPhase n u t).1 ^^ (yPhase n v t).1) := by
  have law (a b c d e : Bool) :
      (((a ^^ b) && c) ^^ (d ^^ e)) = (((a && c) ^^ d) ^^ ((b && c) ^^ e)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,v⟩ := v
    obtain ⟨c,t⟩ := t
    rw [xorBits,parityStep,parityStep,parityStep,ih,law]

def mark (p : Mask) (t : Spin) := (false,p.s ^^ (yPhase 4 p.z t).1)

private theorem markJoin (f g : Mask) (t : Spin) :
    (mark (join f g) t).2 = ((mark f t).2 ^^ (mark g t).2) := by
  dsimp only [mark,join]
  rw [parityMerge]
  cases f.s <;> cases g.s <;> cases (yPhase 4 f.z t).1 <;> cases (yPhase 4 g.z t).1 <;> rfl

-- CNOT into the second bit of each pair, controlled Z, inverse CNOT.
theorem affinePairs (lo hi d c b a : Bool) :
    (mark (pairMask lo hi) (spin d c b a)).2 = ((lo && (a ^^ b)) ^^ (hi && (c ^^ d))) ∧
    spin (c ^^ (c ^^ d)) c (a ^^ (a ^^ b)) a = spin d c b a := by
  have e (x y : Bool) : (x ^^ (x ^^ y)) = y := by cases x <;> cases y <;> rfl
  refine ⟨?_,by rw [e,e]⟩
  cases lo <;> cases hi <;> cases d <;> cases c <;> cases b <;> cases a <;> rfl

theorem singledPhase (v k d c b a : Bool) :
    (mark (singled v k) (spin d c b a)).2 = (v ^^ (v && (fredkin k a c).1)) := by
  cases v <;> cases k <;> cases c <;> cases a <;> rfl

theorem measuredRow (e d a b l k : Bool) (t : Spin) :
    factor (resolved molecule (address e d a b l k)) t =
      mark (network (address e d a b l k) (bits2 (e && d) (a && b))) t := by
  let i := address e d a b l k
  let p := resolved molecule i
  have real : (yPhase 4 p.x p.z).1 = false := by
    unfold p
    rw [rowLaw]
    cases coins i with
    | stay z s => exact congrArg Prod.fst (zOnly 4 z)
    | jump h l => exact congrArg Prod.fst (twoPairs h l)
  have e' (u v : Bool) : (u ^^ v ^^ v) = u := by cases u <;> cases v <;> rfl
  change ((yPhase 4 p.x p.z).1, (network i (bits2 (e && d) (a && b))).s ^^
    (yPhase 4 p.x p.z).2 ^^ (yPhase 4 p.x p.z).2 ^^ (yPhase 4 p.z t).1) = _
  rw [real,e']
  rfl

end Molecular

namespace Molecular
open Orbit Sums

-- Balanced addition, in increasing address order. The unit contribution
-- at 50 is Z on bit zero and the one at 51 is Z on bit two.
def grouped {A : Type} [Add A] (f : Orbit → A) :=
  let low := f (stay (spin false false true true) true)
  let high := f (stay (spin true true false false) true)
  let top := gain 4 (f offsetRow) + gain 4 (f firstZ)
  let endZ := ((f offsetRow + f offsetRow) + (f firstZ + f thirdZ)) +
    ((low + low) + (high + high))
  let jumps := fun b => gain 1 (f (jump b false)) + gain 1 (f (jump b true))
  top + (gain 4 (f thirdZ) + (endZ + (jumps false + jumps true)))

private theorem groupedCoins {A : Type} [Add A] (f : Orbit → A) :
    total 6 (fun i => f (coins i)) = grouped f := rfl

private theorem reducedBands (q : Spin) : grouped (bands q) = spectrum q reduced := by
  obtain ⟨d,c,b,a,⟨⟩⟩ := q
  cases d <;> cases c <;> cases b <;> cases a <;> rfl

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

private theorem addressed (x : Spin → A) (q : Spin) :
    signal (fun i => describe (coins i)) x q = hamiltonian reduced x q := by
  refine Eq.trans (totalEq 6 (fun i => action (coins i) x q)) ?_
  rw [totalMap 6 (fun i => bands q (coins i)) (evaluate x q) (evaluateAdd x q),
    groupedCoins, reducedBands]
  rfl

private theorem fit (x : Spin → A) (q : Spin) :
    signal (resolved molecule) x q = centered 2 slopeH (hamiltonian original) x q :=
  (signalEq rowLaw x q).trans ((addressed x q).trans (reduction x q))

theorem molecularAction (x : Spin → A) (q : Spin) (m w : Bits 2) :
    encode (resolved molecule) (inject 6 x) (vacuum 6) q = pauliSum x q reduced ∧
    encode (resolved molecule) (inject 6 x) (vacuum 6) q =
      pauliSum x q original + -scale ((14 * bal (particles 4 q) 2 + 20) *
        bal (particles 4 q) 2) (x q) ∧
    branch molecule m (inject 6 x) w (vacuum 6) q = level (gain 2 (pauliSum x q reduced)) 2 w ∧
    (sector 2 x → encode (resolved molecule) (inject 6 x) (vacuum 6) q =
      pauliSum x q original) ∧
    (sector 2 x → branch molecule m (inject 6 x) w (vacuum 6) q =
      level (gain 2 (pauliSum x q original)) 2 w) := by
  have law := (sectorProjection molecule 2 slopeH (hamiltonian (A := A) original)).mp fit
  rw [branchExact,law.1,modelAction,modelAction,reduction]
  exact ⟨rfl,rfl,rfl,fun atN => centeredOn _ _ _ _ atN _,fun atN =>
    congrArg (fun z => level (gain 2 z) 2 w) (centeredOn _ _ _ _ atN _)⟩

end
end Molecular

/- Entries are addressed as (output, input). In the dual argument the
   competing rows are arbitrary signed Hermitian Paulis on four bits.
   Their real parts suffice, including when a Y makes a row imaginary. -/
namespace Molecular
open Sums Orbit

def s3 := spin false false true true
def s5 := spin false true false true
def s6 := spin false true true false
def s9 := spin true false false true
def s10 := spin true false true false
def s12 := spin true true false false

abbrev Expansion (R : Type) := List (Row 4 × R)

section
variable {R : Type} [Zero R] [Neg R] [Add R] [Sums R]

def ket (t : Spin) (u : R) (q : Spin) := level u 4 (xorBits 4 t q)

def atom (p : Row 4) (u : R) (q t : Spin) :=
  let v := xorBits 4 p.x q
  let e := factor p v
  bif e.1 then 0 else sign e.2 (ket t u v)

def entries : Expansion R → Spin → Spin → R
  | [], _, _ => 0
  | (p,u) :: xs, q, t => atom p u q t + entries xs q t

def expand (u : R) : Model → Expansion R
  | [] => []
  | (n,p) :: ps => (describe p,copies n u) :: expand u ps

private theorem atomAdd (p : Row 4) (u v : R) (q t : Spin) :
    atom p (u+v) q t = atom p u q t + atom p v q t := by
  dsimp only [atom,ket]
  rw [levelAdd,signAdd]
  cases (factor p (xorBits 4 p.x q)).1
  · rfl
  · exact (right (0 : R)).symm

private theorem atomCopies (p : Row 4) (n : Nat) (u : R) (q t : Spin) :
    atom p (copies n u) q t = copies n (atom p u q t) := by
  induction n with
  | zero =>
    have e := atomAdd p (0 : R) 0 q t
    rw [right] at e
    exact (recover _ (atom p (0 : R) q t)).symm.trans
      ((congrArg (fun y => y + -atom p (0 : R) q t) e.symm).trans (cancel _))
  | succ n ih => rw [copies,atomAdd,ih]; rfl

private theorem atomOrbit (p : Orbit) (u : R) (q t : Spin) :
    atom (describe p) u q t = evaluate (ket t u) q (bands q p) := by
  cases p with
  | stay z s =>
    dsimp only [atom,describe,factor,bands,evaluate]
    rw [flipVacuum,zOnly,signedUnit,show (s ^^ false) = s from by cases s <;> rfl]
    exact (right _).symm
  | jump h l =>
    dsimp only [atom,describe,factor,bands,evaluate]
    rw [twoPairs,signedUnit,show (false ^^ (h ^^ l)) = (h ^^ l) from by
      cases h <;> cases l <;> rfl]
    exact (left _).symm

private theorem modelEntries (u : R) (s : Model) (q t : Spin) :
    entries (expand u s) q t = hamiltonian s (ket t u) q := by
  unfold hamiltonian
  induction s with
  | nil => exact (right _).symm
  | cons p ps ih =>
    obtain ⟨n,p⟩ := p
    rw [expand,entries,spectrum,evaluateAdd,evaluateTimes,atomCopies,atomOrbit,ih]

omit [Neg R] [Add R] [Sums R] in
private theorem levelOff (n : Nat) (x y : Bits n) (u : R) (e : x ≠ y) :
    level u n (xorBits n x y) = 0 := by
  apply quiet
  intro h
  have t := flipBack n x y
  rw [h] at t
  exact e ((congrArg Prod.fst (putEmpty (x,vacuum n))).symm.trans t)

private theorem bitCompare (n : Nat) (x y : Bits n) : x = y ∨ x ≠ y := by
  induction n with
  | zero => cases x; cases y; exact Or.inl rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    rcases ih x y with h | h
    · rcases Decidable.em (a = b) with e | e
      · exact Or.inl (Prod.ext e h)
      · exact Or.inr (fun p => e (congrArg Prod.fst p))
    · exact Or.inr (fun p => h (congrArg Prod.snd p))

private theorem ketSector (t : Spin) (u : R) : sector (particles 4 t) (ket t u) := by
  intro q
  have z (n : Nat) : copies n (0 : R) = 0 := scaleZero (Int.ofNat n)
  rcases bitCompare 4 t q with h | h
  · rw [h]
  · unfold ket
    rw [levelOff _ _ _ _ h,z,z]

private theorem columnMatch (u : R) (q t : Spin) (occ : particles 4 t = 2) :
    entries (expand u reduced) q t = entries (expand u original) q t := by
  rw [modelEntries,modelEntries,reduction,centeredOn _ _ _ _ (occ ▸ ketSector t u)]

end

def axis (u : Int) : Four := ⟨u,0,0,0⟩

theorem atomReal (p : Row 4) (u : Int) (q t : Spin) :
    atom p u q t = (pauli p (ket t (axis u)) q).a := by
  have law (n : Nat) (w : Bits n) : level (axis u) n w = axis (level u n w) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨b,w⟩ := w
      cases b
      · exact ih w
      · rfl
  dsimp only [atom,ket,pauli,phase]
  rw [law]
  cases (factor p (xorBits 4 p.x q)).1 <;> cases (factor p (xorBits 4 p.x q)).2 <;> rfl

end Molecular

/- A dual witness supported on four of the six number-two labels.
   We work throughout with twice the functional to avoid division. -/
namespace Molecular
open Sums

private theorem flipComm (n : Nat) (x y : Bits n) : xorBits n x y = xorBits n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    exact Prod.ext (by cases a <;> cases b <;> rfl) (ih x y)

private theorem flipSelf (n : Nat) (x : Bits n) : xorBits n x x = vacuum n := by
  have e := flipBack n x (vacuum n)
  rw [flipComm n x (vacuum n),flipVacuum] at e
  exact e

private theorem complement (x y z : Spin) (h : xorBits 4 x y = full) :
    ((yPhase 4 z x).1 ^^ (yPhase 4 z y).1) = (yPhase 4 z full).1 := by
  have comm (k : Nat) (a b : Bits k) : (yPhase k a b).1 = (yPhase k b a).1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨c,a⟩ := a
      obtain ⟨d,b⟩ := b
      rw [parityStep,parityStep,ih]
      cases c <;> cases d <;> rfl
  rw [comm 4 z x, comm 4 z y, ← parityMerge,h,comm]

section
variable {R : Type} [Zero R] [Add R] [Neg R] [Sums R]

def dual2 (f : Spin → Spin → R) :=
  (-f s3 s3 + -f s12 s12) + (-f s5 s5 + f s10 s10) + (f s10 s5 + f s10 s5)

def extreme (v u : R) : Prop := v = 0 ∨ v = u + u ∨ v = -u + -u

omit [Sums R] in
private theorem twiceSign (b : Bool) (x : R) : extreme (sign b x + sign b x) x := by
  cases b
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem atomRange (p : Row 4) (q t : Spin) (u : R) :
    extreme (atom p u q t + atom p u q t) u := by
  have z : extreme (0+0 : R) u := Or.inl (right _)
  dsimp only [atom,ket]
  cases (factor p (xorBits 4 p.x q)).1
  · rcases bitCompare 4 t (xorBits 4 p.x q) with h | h
    · rw [h,flipSelf,clean]
      exact twiceSign _ _
    · rw [levelOff _ _ _ _ h]
      cases (factor p (xorBits 4 p.x q)).2
      · exact z
      · change extreme (-(0 : R) + -0) u
        rw [negZero]
        exact z
  · exact z

private theorem noDiagonal (p : Row 4) (h : p.x ≠ vacuum 4) (u : R) (q : Spin) :
    atom p u q q = 0 := by
  have e : q ≠ xorBits 4 p.x q := by
    intro eq
    have d := congrArg (xorBits 4 q) eq
    rw [flipSelf,flipComm 4 p.x q,flipBack] at d
    exact h d.symm
  dsimp only [atom,ket]
  rw [levelOff _ _ _ _ e]
  cases (factor p (xorBits 4 p.x q)).1 <;> cases (factor p (xorBits 4 p.x q)).2 <;>
    first | rfl | exact negZero

omit [Add R] [Sums R] in
private theorem zDiagonal (z : Spin) (s : Bool) (u : R) (q : Spin) :
    atom ⟨vacuum 4,z,s⟩ u q q = sign (s ^^ (yPhase 4 z q).1) u := by
  dsimp only [atom,ket,factor]
  rw [flipVacuum,flipSelf,clean,zOnly,show (s ^^ false) = s from by cases s <;> rfl]
  rfl

private theorem oppositePair (z : Spin) (s : Bool) (u : R) (q t : Spin)
    (h : xorBits 4 q t = full) :
    atom ⟨vacuum 4,z,s⟩ u t t =
      sign ((yPhase 4 z full).1) (atom ⟨vacuum 4,z,s⟩ u q q) := by
  rw [zDiagonal,zDiagonal,signTwice,← complement q t z h]
  cases s <;> cases (yPhase 4 z t).1 <;> cases (yPhase 4 z q).1 <;> rfl

private theorem diagonalRange (z : Spin) (s : Bool) (u : R) :
    extreme (dual2 (atom ⟨vacuum 4,z,s⟩ u)) u := by
  have off : atom ⟨vacuum 4,z,s⟩ u s10 s5 = 0 := by
    dsimp only [atom,factor]
    rw [flipVacuum,zOnly]
    change sign _ (0 : R) = 0
    cases (s ^^ (false,false).2 ^^ (yPhase 4 z s10).1)
    · rfl
    · exact negZero
  unfold dual2
  rw [off,right,right,oppositePair z s u s3 s12 rfl, oppositePair z s u s5 s10 rfl,
    zDiagonal,zDiagonal]
  have negD (b : Bool) : extreme (-sign b u + -sign b u) u := by
    cases b
    · exact Or.inr (Or.inr rfl)
    · change extreme (- -u + - -u) u
      rw [opposite]
      exact Or.inr (Or.inl rfl)
  have erase (v : R) : -v + v = 0 := (comm _ _).trans (cancel _)
  cases (yPhase 4 z full).1
  · dsimp only [sign,cond]
    rw [erase,right]
    exact negD _
  · dsimp only [sign,cond]
    rw [opposite,erase,left]
    exact negD _

-- All 16 X masks, all 16 Z masks, either sign and any real weight.
private theorem pauliWitness (p : Row 4) (u : R) :
    dual2 (atom p u) = 0 ∨ dual2 (atom p u) = u+u ∨ dual2 (atom p u) = -u + -u := by
  obtain ⟨x,z,s⟩ := p
  rcases bitCompare 4 x (vacuum 4) with h | h
  · rw [h]
    exact diagonalRange z s u
  · have e := noDiagonal ⟨x,z,s⟩ h u
    change extreme (dual2 (atom ⟨x,z,s⟩ u)) u
    unfold dual2
    rw [e,e,e,e,negZero,right,right,left]
    exact atomRange _ _ _ _

end
end Molecular

namespace Molecular
open Sums

section
variable {R : Type} [Zero R] [Add R] [Neg R] [Sums R]

private theorem dualPlus (f g : Spin → Spin → R) :
    dual2 (fun q t => f q t + g q t) = dual2 f + dual2 g := by
  dsimp only [dual2]
  rw [flipSum,flipSum,flipSum,
    interchange (-f s3 s3),interchange (-f s5 s5),interchange (f s10 s5),
    interchange (-f s3 s3 + -f s12 s12),interchange]

private theorem otherNe (q : Spin) : q ≠ other q := by
  intro h
  have t := congrArg (xorBits 4 q) h
  unfold other at t
  rw [flipSelf,flipComm 4 full q,flipBack] at t
  exact Bool.noConfusion (congrArg Prod.fst t)

private theorem diagonalEntry (u : R) (s : Model) (q : Spin) :
    entries (expand u s) q q = scale (spectrum q s).diagonal u := by
  rw [modelEntries]
  dsimp only [hamiltonian,evaluate,ket]
  rw [flipSelf,clean,levelOff _ _ _ _ (otherNe q),scaleZero,right]

private theorem offEntry (u : R) (s : Model) (q : Spin) :
    entries (expand u s) q (other q) = scale (spectrum q s).reverse u := by
  rw [modelEntries]
  dsimp only [hamiltonian,evaluate,ket]
  rw [flipSelf,clean,levelOff _ _ _ _ (fun h => otherNe q h.symm),scaleZero,left]

private theorem calibration (u : R) :
    dual2 (entries (expand u original)) = copies 64 u + copies 64 u := by
  have group (a b c d e : Int) :
      (-scale a u + -scale b u) + (-scale c u + scale d u) + (scale e u + scale e u) =
      scale ((-a + -b) + (-c+d) + (e+e)) u := by
    rw [scaleAdd,scaleAdd,scaleAdd,scaleAdd,scaleAdd,scaleNeg,scaleNeg,scaleNeg]
  unfold dual2
  rw [diagonalEntry,diagonalEntry,diagonalEntry,diagonalEntry,
    show entries (expand u original) s10 s5 = scale 8 u from offEntry u original s10,
    group,← copiesAdd]
  rfl

-- These are the only properties of an ordered additive group with
-- absolute value needed below. In particular no integrality, finiteness
-- or sign restriction is placed on a competing coefficient.
structure Pricing (R : Type) [Zero R] [Add R] [Neg R] [LE R] where
  magnitude : R → R
  refl (x : R) : x ≤ x
  mono {a b c d : R} : a ≤ b → c ≤ d → a+c ≤ b+d
  halve {x y : R} : x+x ≤ y+y → x ≤ y
  nonnegative (x : R) : 0 ≤ magnitude x
  upper (x : R) : x ≤ magnitude x
  lower (x : R) : -x ≤ magnitude x
  fixed (x : R) : 0 ≤ x → magnitude x = x

variable [LE R] (price : Pricing R)

def cost : Expansion R → R
  | [] => 0
  | (_,u) :: e => price.magnitude u + cost e

private theorem perRow (p : Row 4) (u : R)
    (w : extreme (dual2 (atom p u)) u) :
    dual2 (atom p u) ≤ price.magnitude u + price.magnitude u := by
  rcases w with h | h | h
  · rw [h]
    have z := price.mono (price.nonnegative u) (price.nonnegative u)
    rw [right] at z
    exact z
  · rw [h]
    exact price.mono (price.upper u) (price.upper u)
  · rw [h]
    exact price.mono (price.lower u) (price.lower u)

private theorem dualEstimate (e : Expansion R) :
    dual2 (entries e) ≤ cost price e + cost price e := by
  induction e with
  | nil =>
    change (-0 + -0) + (-0 + (0 : R)) + (0+0) ≤ 0+0
    rw [negZero,right,right,right]
    exact price.refl _
  | cons h t ih =>
    obtain ⟨p,u⟩ := h
    change dual2 (fun q j => atom p u q j + entries t q j) ≤ _
    rw [dualPlus,cost,interchange]
    exact price.mono (perRow price p u (pauliWitness p u)) ih

private theorem costExpand (u : R) (nonneg : 0 ≤ u) (s : Model) :
    cost price (expand u s) = copies (mass s) u := by
  have pos (n : Nat) : 0 ≤ copies n u := by
    induction n with
    | zero => exact price.refl _
    | succ n ih =>
      have h := price.mono ih nonneg
      rw [right] at h
      exact h
  induction s with
  | nil => rfl
  | cons h s ih =>
    obtain ⟨n,t⟩ := h
    rw [expand,cost,price.fixed _ (pos n),ih,mass,copiesAdd]

private theorem lowerBound (u : R) (e : Expansion R)
    (agree : ∀ q t, particles 4 t = 2 →
      entries e q t = entries (expand u original) q t) :
    copies 64 u ≤ cost price e := by
  have h : dual2 (entries e) = dual2 (entries (expand u original)) := by
    unfold dual2
    rw [agree s3 s3 rfl,agree s12 s12 rfl,agree s5 s5 rfl,agree s10 s10 rfl,
      agree s10 s5 rfl]
  have d := dualEstimate price e
  rw [h,calibration] at d
  exact price.halve d

-- The optimum is over all finite real signed Pauli expansions with
-- matching two-electron columns, not only number-polynomial shifts.
theorem dualOptimal (u : R) (nonneg : 0 ≤ u) :
    cost price (expand u original) = copies 84 u ∧
    cost price (expand u reduced) = copies 64 u ∧
    dual2 (entries (expand u original)) = copies 64 u + copies 64 u ∧
    (∀ q t, particles 4 t = 2 →
      entries (expand u reduced) q t = entries (expand u original) q t) ∧
    (∀ e : Expansion R, (∀ q t, particles 4 t = 2 →
      entries e q t = entries (expand u original) q t) →
      cost price (expand u reduced) ≤ cost price e) := by
  refine ⟨costExpand price u nonneg _,costExpand price u nonneg _,
    calibration u,columnMatch u,?_⟩
  intro e h
  rw [costExpand price u nonneg]
  exact lowerBound price u e h

end
end Molecular

/- An unconditional specialization to integer coefficients, and exact
   values on the number-two sector in the occupation basis. -/
namespace Molecular
open Sums

private theorem sameLe (x : Int) : x ≤ x := by
  change Int.NonNeg (x + -x)
  rw [cancel]
  exact ⟨0⟩

private theorem intOrder {a b c d : Int} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d := by
  change Int.NonNeg (b + -a) at h
  change Int.NonNeg (d + -c) at k
  change Int.NonNeg (b+d + -(a+c))
  rw [flipSum, interchange]
  have plus (x y : Int) (a : Int.NonNeg x) (b : Int.NonNeg y) : Int.NonNeg (x+y) := by
    cases a
    cases b
    exact ⟨_⟩
  exact plus _ _ h k

private theorem nonnegTwice (x : Int) (h : Int.NonNeg (x+x)) : Int.NonNeg x := by
  cases x with
  | ofNat n => exact ⟨n⟩
  | negSucc n => cases h

private theorem intHalve {x y : Int} (h : x+x ≤ y+y) : x ≤ y := by
  change Int.NonNeg (y+y + -(x+x)) at h
  rw [flipSum,interchange] at h
  exact nonnegTwice _ h

def integerPrice : Pricing Int where
  magnitude x := Int.ofNat x.natAbs
  refl := sameLe
  mono := intOrder
  halve := intHalve
  nonnegative x := Int.natCast_nonneg _
  upper x := by
    cases x with
    | ofNat n => exact sameLe _
    | negSucc n => exact ⟨(n+1)+(n+1)⟩
  lower x := by
    change Int.NonNeg (Int.ofNat x.natAbs + - -x)
    rw [opposite]
    cases x with
    | ofNat n => exact ⟨n+n⟩
    | negSucc n =>
      change Int.NonNeg (Int.ofNat (n+1) + -Int.ofNat (n+1))
      rw [cancel]
      exact ⟨0⟩
  fixed x h := by
    change Int.NonNeg (x + -0) at h
    rw [negZero,right] at h
    cases h
    rfl

theorem exactMinimum :
    cost integerPrice (expand 1 original) = 84 ∧
    cost integerPrice (expand 1 reduced) = 64 ∧
    dual2 (entries (expand (1 : Int) original)) = 128 ∧
    (∀ q t, particles 4 t = 2 →
      entries (expand (1 : Int) reduced) q t = entries (expand 1 original) q t) ∧
    (∀ e : Expansion Int, (∀ q t, particles 4 t = 2 →
      entries e q t = entries (expand 1 original) q t) →
      64 ≤ cost integerPrice e) :=
  by
    have ones (n : Nat) : copies n (1 : Int) = Int.ofNat n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [copies,ih]; rfl
    have cert := dualOptimal integerPrice 1 (by decide)
    rw [ones,ones] at cert
    exact ⟨cert.1,cert.2.1,cert.2.2.1,cert.2.2.2.1,fun e h => by
      change Int.ofNat 64 ≤ cost integerPrice e
      rw [← cert.2.1]
      exact cert.2.2.2.2 e h⟩

theorem numberTwo (t : Spin) :
    particles 4 t = 2 ↔ t = s3 ∨ t = s5 ∨ t = s6 ∨ t = s9 ∨ t = s10 ∨ t = s12 := by
  constructor
  · intro h
    obtain ⟨d,c,b,a,⟨⟩⟩ := t
    cases d <;> cases c <;> cases b <;> cases a <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            | contradiction
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

theorem sectorMatrix :
    spectrum s3 original = ⟨-22,0⟩ ∧ spectrum s12 original = ⟨-22,0⟩ ∧
    spectrum s5 original = ⟨-48,8⟩ ∧ spectrum s10 original = ⟨20,8⟩ ∧
    spectrum s6 original = ⟨-14,8⟩ ∧ spectrum s9 original = ⟨-14,8⟩ ∧
    other s5 = s10 ∧ other s10 = s5 ∧ other s6 = s9 ∧ other s9 = s6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem outside :
    ¬sector 2 (ket (vacuum 4) (1 : Four)) ∧
    (hamiltonian original (ket (vacuum 4) (1 : Four)) (vacuum 4)).a = 28 ∧
    (hamiltonian reduced (ket (vacuum 4) (1 : Four)) (vacuum 4)).a = 12 ∧
    encode (resolved molecule) (inject 6 (ket (vacuum 4) (1 : Four))) (vacuum 6) (vacuum 4) ≠
      pauliSum (ket (vacuum 4) (1 : Four)) (vacuum 4) original := by
  refine ⟨fun h => (by decide : (0 : Int) ≠ 2) (congrArg Four.a (h (vacuum 4))),rfl,rfl,?_⟩
  rw [topBlock,fit,← reduction,modelAction]
  exact fun h => (by decide : (12 : Int) ≠ 28) (congrArg Four.a h)

end Molecular

/- Big-to-small bit strings, unsigned on the wire. The sign of a
   Hermitian row and the outcome-dependent sign occupy distinct bits. -/
namespace Molecular

def number : (n : Nat) → Bits n → Nat
  | 0, _ => 0
  | n+1, (b,w) => bif b then number n w + 2^n else number n w

def digits : (n : Nat) → Nat → Bits n
  | 0, _ => ()
  | n+1, x =>
    if x < 2^n then (false,digits n x) else (true,digits n (x - 2^n))

private theorem doubled (n : Nat) : 2^(n+1) = 2^n + 2^n := by
  rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

private theorem numberBound (n : Nat) (w : Bits n) : number n w < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    rw [doubled]
    cases b
    · exact Nat.lt_of_lt_of_le (ih w) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_right (ih w) _

private theorem strip (a b : Nat) : a+b-b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,Nat.succ_sub_succ_eq_sub,ih]

private theorem restore {a b : Nat} (h : b ≤ a) : a-b+b = a := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  rw [← e,Nat.add_comm b k,strip]

private theorem digitsNumber (n : Nat) (w : Bits n) : digits n (number n w) = w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · change digits (n+1) (number n w) = _
      erw [digits,ite_eq_left (numberBound n w),ih]
    · change digits (n+1) (number n w + 2^n) = _
      erw [digits,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left _ _)),strip,ih]

private theorem numberDigits (n x : Nat) (h : x < 2^n) : number n (digits n x) = x := by
  induction n generalizing x with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
  | succ n ih =>
    rw [digits]
    rcases Decidable.em (x < 2^n) with small | big
    · erw [ite_eq_left small]
      exact ih x small
    · erw [ite_eq_right big]
      have lo : 2^n ≤ x := Nat.le_of_not_gt big
      have e := restore lo
      have k : x-2^n < 2^n := Nat.lt_of_add_lt_add_right (by
        rw [e,← doubled]
        exact h)
      change number n (digits n (x-2^n)) + 2^n = x
      rw [ih _ k,e]

def record (p : Row 4) : Bits 9 :=
  let (d,c,b,a,_) := p.z
  (p.negative,d,c,b,a,p.x)

def parse (w : Bits 9) : Row 4 :=
  let (s,d,c,b,a,x) := w
  ⟨x,spin d c b a,s⟩

def tag (p : Row 4) := number 9 (record p)

def unpack (w : UInt64) : Bool × Row 4 :=
  let d := digits 10 w.toNat
  (d.1,parse d.2)

private theorem parseRecord (p : Row 4) : parse (record p) = p := by
  obtain ⟨x,⟨d,c,b,a,⟨⟩⟩,s⟩ := p
  rfl

private theorem recordParse (w : Bits 9) : record (parse w) = w := by
  obtain ⟨s,d,c,b,a,x⟩ := w
  rfl

private theorem tagFormula (p : Row 4) :
    tag p = number 4 p.x + 16 * number 4 p.z + (bif p.negative then 256 else 0) := by
  obtain ⟨x,⟨d,c,b,a,⟨⟩⟩,s⟩ := p
  cases s <;> cases d <;> cases c <;> cases b <;> cases a <;> rfl

private theorem tagBound (p : Row 4) : tag p < 512 := numberBound 9 _

private theorem tagRoundTrip (p : Row 4) : (UInt64.ofNat (tag p)).toNat = tag p :=
  readSmall _ (Nat.lt_trans (tagBound p) (by decide))

private theorem readRecord (w : UInt64) (p : Row 4) (s : Bool)
    (h : w.toNat = tag p + (bif s then 512 else 0)) : unpack w = (s,p) := by
  have v : w.toNat = number 10 (s,record p) := by rw [h]; cases s <;> rfl
  dsimp only [unpack]
  erw [v,digitsNumber]
  exact Prod.ext rfl (parseRecord p)

private theorem everyRecord (w : UInt64) (h : w.toNat < 1024) :
    w.toNat = tag (unpack w).2 + (bif (unpack w).1 then 512 else 0) := by
  have e := numberDigits 10 w.toNat h
  dsimp only [tag,unpack]
  rw [recordParse]
  generalize digits 10 w.toNat = y at *
  obtain ⟨s,t⟩ := y
  cases s <;> exact e.symm

end Molecular

namespace Molecular

structure Packet where
  a : UInt64
  b : UInt64
  l : UInt64
  m : UInt64
  c : UInt64
  u : UInt64
  v : UInt64

def valid (p : Packet) := legal p.a p.b p.l p.m p.c p.u p.v

def checkWord (w : UInt64) : Option (Bool × Row 4) :=
  if w < 1024 then some (unpack w) else none

def fetch (p : Packet) :=
  checkWord (routeWord p.a p.b p.l p.m p.c p.u p.v)

def intended (p : Packet) : Bool × Row 4 :=
  (residual (sense p.a) (sense p.b) (sense p.m) (sense p.c),
    parse (digits 9 (bif sense p.l then p.v else p.u).toNat))

def request (a b l m c : Bool) (p q : Row 4) : Packet :=
  ⟨bit a,bit b,bit l,bit m,bit c,UInt64.ofNat (tag p),UInt64.ofNat (tag q)⟩

private theorem validRequest (a b l m c : Bool) (p q : Row 4) : valid (request a b l m c p q) := by
  have cap (r : Row 4) : UInt64.ofNat (tag r) < 512 := by
    change (UInt64.ofNat (tag r)).toNat < 512
    rw [tagRoundTrip]
    exact tagBound _
  exact ⟨smallBit a,smallBit b,smallBit l,smallBit m,smallBit c,cap p,cap q⟩

private theorem packetLaw (p : Packet) (h : valid p) : fetch p = some (intended p) := by
  have good := allWords p.a p.b p.l p.m p.c p.u p.v
  unfold fetch checkWord
  rw [ite_eq_left (show routeWord p.a p.b p.l p.m p.c p.u p.v < 1024 from good.1.mp h)]
  apply congrArg some
  apply readRecord
  have bound : (bif sense p.l then p.v else p.u).toNat < 512 := by
    cases sense p.l
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2
  dsimp only [intended,tag]
  rw [recordParse,numberDigits _ _ bound]
  exact good.2.2 h

private theorem rejectLaw (p : Packet) (h : ¬valid p) : fetch p = none := by
  unfold fetch
  rw [(allWords _ _ _ _ _ _ _).2.1.mpr h]
  rfl

private theorem intendedRequest (a b l m c : Bool) (p q : Row 4) :
    intended (request a b l m c p q) = (residual a b m c,bif l then q else p) := by
  have read (x : Bool) : sense (bit x) = x := by cases x <;> rfl
  have e (x : Row 4) : parse (digits 9 (UInt64.ofNat (tag x)).toNat) = x := by
    rw [tagRoundTrip,tag,digitsNumber,parseRecord]
  dsimp only [request,intended]
  rw [read,read,read,read,read]
  cases l
  · exact Prod.ext rfl (e p)
  · exact Prod.ext rfl (e q)

private theorem readPair (a b l m c : Bool) (p q : Row 4) :
    fetch (request a b l m c p q) = some (residual a b m c,bif l then q else p) := by
  rw [packetLaw _ (validRequest _ _ _ _ _ _ _), intendedRequest]

private theorem residualZero (a b m : Bool) : residual a b m m = false := by
  unfold residual
  cases a && b <;> cases m <;> rfl

-- The same bit is the phase measured on the AND and the high bit of
-- the successful scalar result. Both input records are checked.
theorem M5 (a b l m c u v : UInt64) :
    routeWord a b l m c u v =
      (if a < 2 then
        if b < 2 then
          if l < 2 then
            if m < 2 then
              if c < 2 then
                if u < 512 then
                  if v < 512 then
                    (if l < 1 then u else v) + 512 * (a*b*(m+c-2*m*c))
                  else 1024
                else 1024
              else 1024
            else 1024
          else 1024
        else 1024
      else 1024) ∧
    (legal a b l m c u v ↔ (routeWord a b l m c u v).toNat < 1024) ∧
    (routeWord a b l m c u v = 1024 ↔ ¬legal a b l m c u v) ∧
    (legal a b l m c u v →
      (routeWord a b l m c u v).toNat =
        (bif sense l then v else u).toNat +
          (bif residual (sense a) (sense b) (sense m) (sense c) then 512 else 0)) ∧
    (legal a b l m c u v →
      let w := routeWord a b l m c u v
      let p := (unpack w).2
      w.toNat = number 4 p.x + 16 * number 4 p.z +
        (bif p.negative then 256 else 0) + (bif (unpack w).1 then 512 else 0) ∧
      (∀ x : Four, scrub (sense a) (sense b) (sense m) (sense c) (sense m) x =
        (sign (unpack w).1 (x+x),0))) := by
  have h := allWords a b l m c u v
  refine ⟨rfl,h.1,h.2.1,h.2.2,?_⟩
  intro valid
  dsimp only
  constructor
  · rw [← tagFormula]
    exact everyRecord _ (h.1.mp valid)
  · have eq := packetLaw ⟨a,b,l,m,c,u,v⟩ valid
    change checkWord (routeWord a b l m c u v) = _ at eq
    rw [checkWord,ite_eq_left (show routeWord a b l m c u v < 1024 from h.1.mp valid)] at eq
    have e := congrArg Prod.fst (Option.some.inj eq)
    intro x
    rw [e,scrubLaw,show (sense m ^^ sense m) = false from by cases sense m <;> rfl]
    rfl

end Molecular

namespace Molecular

abbrev Readout := Bool × Row 4

-- The first call supplies the low nine bits of the last bank. Its sign
-- bit is kept separately even if the second call selects an earlier bank.
def pairRequest (i : Address) (m c : Bits 2) :=
  let (_,_,a,b,l,k,_) := i
  let p := tailPair a b k
  request a b l m.2.1 c.2.1 (describe p.1) (describe p.2)

def bankRequest (i : Address) (m c : Bits 2) (p : Row 4) :=
  let (e,d,_) := i
  request e d d m.1 c.1 (describe (bif e then thirdZ else offsetRow))
    (bif e then p else describe firstZ)

def twoReads (i : Address) (m c : Bits 2) : Option Readout :=
  match fetch (pairRequest i m c) with
  | none => none
  | some (s,p) =>
    match fetch (bankRequest i m c p) with
    | none => none
    | some (t,q) => some (s ^^ t,q)

private theorem readBanks (i : Address) (m c : Bits 2) :
    twoReads i m c =
      some (residual i.2.2.1 i.2.2.2.1 m.2.1 c.2.1 ^^ residual i.1 i.2.1 m.1 c.1,
        resolved molecule i) := by
  rw [rowLaw]
  obtain ⟨e,d,a,b,l,k,⟨⟩⟩ := i
  dsimp only [twoReads,pairRequest]
  rw [readPair]
  dsimp only [bankRequest]
  rw [readPair]
  cases e <;> cases d <;> cases l <;> rfl

def machine (m : Bits 2) (i : Address) : Row 4 :=
  match twoReads i m m with
  | some (s,p) => ⟨p.x,p.z,s ^^ p.negative⟩
  | none => ⟨vacuum 4,vacuum 4,false⟩

private theorem correctedMachine (m : Bits 2) (i : Address) :
    twoReads i m m = some (false,resolved molecule i) ∧ machine m i = resolved molecule i := by
  have e := readBanks i m m
  rw [residualZero,residualZero] at e
  refine ⟨e,?_⟩
  rw [machine,e]
  cases resolved molecule i with
  | mk x z s => cases s <;> rfl

def accepted : List Packet → Prop
  | [] => True
  | p :: ps => valid p ∧ accepted ps

def decodeStream : List Packet → Option (List Readout)
  | [] => some []
  | p :: ps =>
    match fetch p with
    | none => none
    | some x =>
      match decodeStream ps with
      | none => none
      | some ys => some (x :: ys)

private theorem validOr (p : Packet) : valid p ∨ ¬valid p := by
  rcases guardedWord p.a p.b p.l p.m p.c p.u p.v with h | h
  · exact Or.inl h
  · exact Or.inr ((allWords _ _ _ _ _ _ _).2.1.mp h)

private theorem streamLaw (ps : List Packet) :
    (accepted ps ∧ decodeStream ps = some (ps.map intended)) ∨
    (¬accepted ps ∧ decodeStream ps = none) := by
  induction ps with
  | nil => exact Or.inl ⟨True.intro,rfl⟩
  | cons p ps ih =>
    rw [decodeStream,accepted]
    rcases validOr p with h | h
    · rw [packetLaw _ h]
      rcases ih with ⟨ok,e⟩ | ⟨bad,e⟩
      · rw [e]
        exact Or.inl ⟨⟨h,ok⟩,rfl⟩
      · rw [e]
        exact Or.inr ⟨fun z => bad z.2,rfl⟩
    · rw [rejectLaw _ h]
      exact Or.inr ⟨fun z => h z.1,rfl⟩

private theorem concatenate (ps qs : List Packet) : accepted (ps ++ qs) ↔ accepted ps ∧ accepted qs := by
  induction ps with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  | cons p ps ih =>
    exact ⟨fun h => ⟨⟨h.1,(ih.mp h.2).1⟩,(ih.mp h.2).2⟩,
      fun h => ⟨h.1.1,ih.mpr ⟨h.1.2,h.2⟩⟩⟩

theorem M6 (ps : List Packet) :
    (∀ p, (valid p ↔ fetch p = some (intended p)) ∧ (¬valid p ↔ fetch p = none)) ∧
    (accepted ps ↔ decodeStream ps = some (ps.map intended)) ∧
    (¬accepted ps ↔ decodeStream ps = none) ∧
    (∀ qs, (accepted ps ∧ accepted qs ↔ decodeStream (ps ++ qs) =
      some ((ps ++ qs).map intended)) ∧
      (¬accepted ps → decodeStream (ps ++ qs) = none)) ∧
    (∀ a b l m c p q, valid (request a b l m c p q) ∧
      fetch (request a b l m c p q) = some (residual a b m c,bif l then q else p)) ∧
    (∀ i m c, valid (pairRequest i m c) ∧ (∀ p, valid (bankRequest i m c p)) ∧
      twoReads i m c =
        some (residual i.2.2.1 i.2.2.2.1 m.2.1 c.2.1 ^^ residual i.1 i.2.1 m.1 c.1,
          resolved molecule i)) ∧
    (∀ m i, twoReads i m m = some (false,resolved molecule i) ∧
      machine m i = resolved molecule i) := by
  have law (ts : List Packet) :
      (accepted ts ↔ decodeStream ts = some (ts.map intended)) ∧
      (¬accepted ts ↔ decodeStream ts = none) := by
    rcases streamLaw ts with ⟨ok,e⟩ | ⟨bad,e⟩
    · rw [e]
      exact ⟨⟨fun _ => rfl,fun _ => ok⟩,⟨fun h => False.elim (h ok),fun h => nomatch h⟩⟩
    · rw [e]
      exact ⟨⟨fun h => False.elim (bad h),fun h => nomatch h⟩,⟨fun _ => rfl,fun _ => bad⟩⟩
  refine ⟨?_,(law ps).1,(law ps).2,?_,fun a b l m c p q => ⟨validRequest _ _ _ _ _ _ _,
    readPair _ _ _ _ _ _ _⟩,?_,correctedMachine⟩
  · intro p
    refine ⟨⟨packetLaw p,?_⟩,⟨rejectLaw p,?_⟩⟩
    · intro e
      rcases validOr p with h | h
      · exact h
      · rw [rejectLaw p h] at e
        contradiction
    · intro e h
      rw [packetLaw p h] at e
      contradiction
  · intro qs
    exact ⟨(concatenate ps qs).symm.trans (law _).1,fun h =>
      (law _).2.mp (fun a => h ((concatenate ps qs).mp a).1)⟩
  · intro i m c
    obtain ⟨e,d,a,b,l,k,⟨⟩⟩ := i
    exact ⟨validRequest _ _ _ _ _ _ _,fun p => validRequest _ _ _ _ _ _ _,readBanks _ _ _⟩

end Molecular

/- Inverses on the entire space. The parity picked up on returning
   through X precisely cancels the square of the imaginary phase. -/
namespace Molecular
open Sums Rotation

private theorem imaginary (k : Nat) (x z : Bits k) : (yPhase k x z).1 = (yPhase k z x).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,z⟩ := z
    rw [parityStep]
    dsimp only [yPhase,advance]
    rw [ih]
    cases a <;> cases b <;> cases (yPhase k z x).1 <;> rfl

private theorem parityFlip (k : Nat) (z x q : Bits k) :
    (yPhase k z (xorBits k x q)).1 = ((yPhase k z x).1 ^^ (yPhase k z q).1) := by
  have symmetry (n : Nat) (u v : Bits n) : (yPhase n u v).1 = (yPhase n v u).1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨a,u⟩ := u
      obtain ⟨b,v⟩ := v
      rw [parityStep,parityStep,ih]
      cases a <;> cases b <;> rfl
  rw [symmetry, parityMerge,symmetry k x,symmetry k q]

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

private theorem walshSquare (n : Nat) (x : Bits n → A) (a : Bits n) :
    walsh n (walsh n x) a = gain n (x a) := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    let l := fun j : Bits n => x (false,j)
    let r := fun j : Bits n => x (true,j)
    change walsh n (fun j => walsh n l j + walsh n r j) a +
      sign b (walsh n (fun j => walsh n l j + -walsh n r j) a) = _
    rw [walshAdd,walshAdd,walshNeg,ih,ih]
    cases b
    · change _ + (_ + -_) = _
      rw [interchange,cancel,right]; rfl
    · change _ + -(_ + -_) = _
      rw [flipSum,opposite,interchange,cancel,left]; rfl

variable [Rotation A] {n k : Nat}

private theorem phaseReturn (b u v : Bool) (x : A) :
    phase (b,u ^^ (b ^^ v)) (phase (b,u ^^ v) x) = x := by
  have leftNeg : -quarter (quarter x) = x := (congrArg Neg.neg (fourth x)).trans (opposite _)
  have rightNeg : quarter (-quarter x) = x := (quarterNeg _).trans leftNeg
  cases b <;> cases u <;> cases v <;>
    first | rfl | exact opposite _ | exact leftNeg | exact rightNeg

private theorem pauliSquare (p : Row k) (x : Bits k → A) (q : Bits k) :
    pauli p (pauli p x) q = x q := by
  dsimp only [pauli,factor]
  rw [flipBack,parityFlip,imaginary,phaseReturn]

private theorem phaseGain (n : Nat) (p : Bool × Bool) (x : A) :
    phase p (gain n x) = gain n (phase p x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gain,phaseAdd,ih]; rfl

private theorem unitarySquare (p : Bits n → Row k) (x : Bits n → Bits k → A) (a : Bits n) (q : Bits k) :
    encode p (encode p x) a q = gain n (gain n (x a q)) := by
  let y := prep n k x
  have collapsed (i : Bits n) (j : Bits k) :
      prep n k (encode p x) i j = gain n (pauli (p i) (y i) j) :=
    walshSquare n (fun u => select p y u j) i
  have next (i : Bits n) : select p (prep n k (encode p x)) i q = gain n (y i q) := by
    change phase _ (prep n k (encode p x) i _) = _
    rw [collapsed,phaseGain]
    exact congrArg (gain n) (pauliSquare _ _ _)
  change walsh n (fun i => select p (prep n k (encode p x)) i q) a = _
  rw [walshEq n next,walshMap n (fun i => y i q) (gain n) (gainAdd n)]
  exact congrArg (gain n) (walshSquare n (fun i => x i q) a)

end
end Molecular

namespace Molecular
open Sums Rotation

def signedRow (p : Readout) : Row 4 :=
  ⟨p.2.x,p.2.z,p.1 ^^ p.2.negative⟩

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def evolve : List Readout → (Spin → A) → Spin → A
  | [], x => x
  | p :: ps, x => evolve ps (pauli (signedRow p) x)

def execute (ps : List Packet) (x : Spin → A) :=
  match decodeStream ps with
  | none => none
  | some ts => some (evolve ts x)

omit [Zero A] [Sums A] in
private theorem evolveEq (v : List Readout) {x y : Spin → A} (h : ∀ q, x q = y q) (q : Spin) :
    evolve v x q = evolve v y q := by
  induction v generalizing x y with
  | nil => exact h q
  | cons p v ih => exact ih (fun i => congrArg (phase (factor _ _)) (h _))

omit [Zero A] [Sums A] in
private theorem evolveMore (v w : List Readout) (x : Spin → A) (q : Spin) :
    evolve (v ++ w) x q = evolve w (evolve v x) q := by
  induction v generalizing x with
  | nil => rfl
  | cons p v ih => exact ih _

def inverseRows : List Readout → List Readout
  | [] => []
  | p :: v => inverseRows v ++ [p]

private theorem reversePath (v : List Readout) (x : Spin → A) (q : Spin) :
    evolve (inverseRows v) (evolve v x) q = x q := by
  induction v generalizing x q with
  | nil => rfl
  | cons p v ih =>
    rw [inverseRows,evolveMore]
    let r := signedRow p
    have e := ih (pauli r x) (xorBits 4 r.x q)
    exact (congrArg (phase (factor r (xorBits 4 r.x q))) e).trans (pauliSquare _ _ _)

variable {B : Type} [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem evolveGram (v : List Readout) (x y : Spin → A) :
    overlap f 4 (evolve v x) (evolve v y) = overlap f 4 x y := by
  induction v generalizing x y with
  | nil => rfl
  | cons p v ih => rw [evolve,evolve,ih,rowGram]

-- General conservation, adjunction and inversion laws for the three
-- layers. The powers are numerator factors, not probabilities.
theorem M1 {n k : Nat} (p : Bits n → Row k) (x y : Bits n → Bits k → A) :
    gram f n k (encode p x) (encode p y) = gain n (gain n (gram f n k x y)) ∧
    (∀ a q, encode p (encode p x) a q = gain n (gain n (x a q))) ∧
    (∀ a q, pauli (p a) (pauli (p a) (x a)) q = x a q) ∧
    (∀ a, overlap f k (pauli (p a) (x a)) (pauli (p a) (y a)) =
      overlap f k (x a) (y a)) ∧
    (∀ q, overlap f n (walsh n (fun i => x i q)) (fun j => y j q) =
      overlap f n (fun i => x i q) (walsh n (fun j => y j q))) ∧
    (∀ q, overlap f n (walsh n (fun i => x i q)) (walsh n (fun j => y j q)) =
      gain n (overlap f n (fun i => x i q) (fun i => y i q))) ∧
    (∀ a q, walsh n (walsh n (fun i => x i q)) a = gain n (x a q)) ∧
    gram f n k (prep n k x) (prep n k y) = gain n (gram f n k x y) ∧
    gram f n k (select p x) (select p y) = gram f n k x y ∧
    (∀ (u : Bits k → A) q, encode p (inject n u) (vacuum n) q = total n (fun i => pauli (p i) u q)) := by
  exact ⟨unitaryBlock f p x y,unitarySquare p x,fun a => pauliSquare _ _,
    fun a => rowGram f _ _ _,fun q => (walshLaws f n (fun i => x i q) (fun i => y i q)).1,
    fun q => (walshLaws f n (fun i => x i q) (fun i => y i q)).2,
    fun a q => walshSquare n _ a,prepGram f n k x y,selectGram f p x y,topBlock p⟩

-- Arbitrary initial address superpositions, every outcome string,
-- including the empty history. No postselection of work outcomes.
theorem M3 {n r k : Nat} (s : Schedule n r k) (x y : Bits n → Bits k → A) (m : Bits r) :
    (∀ w a q, branch s m x w a q = level (gain r (encode (resolved s) x a q)) r w) ∧
    (∀ a q, branch s m x (vacuum r) a q = gain r (encode (resolved s) x a q)) ∧
    (∀ w, w ≠ vacuum r → ∀ a q, branch s m x w a q = 0) ∧
    (∀ l w a q, branch s m x w a q = branch s l x w a q) ∧
    (∀ (u : Bits k → A) w q, branch s m (inject n u) w (vacuum n) q =
      level (gain r (total n (fun i => pauli (s.table i (conjunction r
        (s.first i) (s.second i))) u q))) r w) ∧
    workGram f n r k (branch s m x) (branch s m y) =
      gain r (gain r (gain n (gain n (gram f n k x y)))) ∧
    total r (fun l => workGram f n r k (branch s l x) (branch s l y)) =
      gain r (gain r (gain r (gain n (gain n (gram f n k x y))))) := by
  refine ⟨branchExact s m x,?_,?_,?_,?_,branchGram s f m x y,complete s f x y⟩
  · intro a q
    rw [branchExact,clean]
  · intro w e a q
    rw [branchExact,quiet r w e]
  · intro l w a q
    rw [branchExact,branchExact]
  · intro u w q
    rw [branchExact,topBlock]
    rfl

end
end Molecular

namespace Molecular
open Sums

abbrev State := Spin → Four

private theorem encodeEq {n k : Nat} {A : Type} [Add A] [Neg A] [Rotation A]
    {p t : Bits n → Row k} (h : ∀ i, p i = t i) (x : Bits n → Bits k → A)
    (a : Bits n) (q : Bits k) : encode p x a q = encode t x a q :=
  walshEq n (fun i => congrArg (fun r => pauli r (prep n k x i) q) (h i)) a

private theorem injectionGram (n : Nat) (x y : State) :
    gram Four.exactForm n 4 (inject n x) (inject n y) = overlap Four.exactForm 4 x y := by
  rw [transposeGram]
  exact totalEq 4 (fun q => cleanGram _ n _ _)

-- Exact inner products after a prefix of arbitrary signed rows and
-- another encoding. The system starts with clean addresses only.
theorem M4 {n r : Nat} (s : Schedule n r 4) (v : List Readout) :
    (∀ x y : State, overlap Four.exactForm 4 (evolve v x) (evolve v y) =
      overlap Four.exactForm 4 x y) ∧
    (∀ (x : State) q, evolve (inverseRows v) (evolve v x) q = x q) ∧
    (∀ (x : State) t q, evolve (v ++ t) x q = evolve t (evolve v x) q) ∧
    (∀ (x : State) t q, evolve (v ++ (inverseRows v ++ t)) x q = evolve t x q) ∧
    (∀ x y : State, gram Four.exactForm n 4
        (encode (resolved s) (inject n (evolve v x)))
        (encode (resolved s) (inject n (evolve v y))) =
      gain n (gain n (overlap Four.exactForm 4 x y))) ∧
    (∀ (x y : State) m, workGram Four.exactForm n r 4
        (branch s m (inject n (evolve v x))) (branch s m (inject n (evolve v y))) =
      gain r (gain r (gain n (gain n (overlap Four.exactForm 4 x y))))) ∧
    (∀ x y : State, total r (fun m => workGram Four.exactForm n r 4
        (branch s m (inject n (evolve v x))) (branch s m (inject n (evolve v y)))) =
      gain r (gain r (gain r (gain n (gain n (overlap Four.exactForm 4 x y)))))) ∧
    (∀ (x : State) a q, encode (resolved s)
        (encode (resolved s) (inject n (evolve v x))) a q =
      gain n (gain n (level (evolve v x q) n a))) := by
  refine ⟨evolveGram _ v,reversePath v,fun x t => evolveMore v t x,?_,?_,?_,?_,?_⟩
  · intro x t q
    rw [evolveMore,evolveMore]
    exact evolveEq t (reversePath v x) q
  · intro x y
    rw [(M1 Four.exactForm (resolved s) _ _).1,injectionGram,evolveGram]
  · intro x y m
    rw [branchGram,injectionGram,evolveGram]
  · intro x y
    rw [complete,injectionGram,evolveGram]
  · intro x a q
    exact unitarySquare _ _ _ _

-- The two actual scalar reads can be used in place of the network at
-- every address, including nonzero output addresses of the inverse PREP.
theorem M7 (ps : List Packet) (m : Bits 2) :
    (∀ x y : State,
      (¬accepted ps ∧ execute ps x = none ∧ execute ps y = none) ∨
      (∃ u v, accepted ps ∧ execute ps x = some u ∧ execute ps y = some v ∧
        u = evolve (ps.map intended) x ∧ v = evolve (ps.map intended) y ∧
        (∀ q, evolve (inverseRows (ps.map intended)) u q = x q) ∧
        overlap Four.exactForm 4 u v = overlap Four.exactForm 4 x y ∧
        workGram Four.exactForm 6 2 4 (branch molecule m (inject 6 u))
          (branch molecule m (inject 6 v)) =
          gain 2 (gain 2 (gain 6 (gain 6 (overlap Four.exactForm 4 x y)))) ∧
        total 2 (fun l => workGram Four.exactForm 6 2 4 (branch molecule l (inject 6 u))
          (branch molecule l (inject 6 v))) =
          gain 2 (gain 2 (gain 2 (gain 6 (gain 6 (overlap Four.exactForm 4 x y))))))) ∧
    (∀ i, twoReads i m m = some (false,resolved molecule i) ∧
      machine m i = resolved molecule i) ∧
    (∀ (x : Address → State) w a q,
      branch molecule m x w a q = level (gain 2 (encode (machine m) x a q)) 2 w) ∧
    (∀ (x : State) q, encode (machine m) (inject 6 x) (vacuum 6) q =
      pauliSum x q original + -scale (shift 2 slopeH q) (x q)) ∧
    (∀ x : State, sector 2 x → ∀ q,
      encode (machine m) (inject 6 x) (vacuum 6) q = pauliSum x q original ∧
      branch molecule m (inject 6 x) (vacuum 2) (vacuum 6) q =
        gain 2 (encode (machine m) (inject 6 x) (vacuum 6) q)) := by
  have stream := M6 ps
  have read := stream.2.2.2.2.2.2 m
  have same := fun i => (read i).2
  refine ⟨?_,read,?_,?_,?_⟩
  · intro x y
    rcases streamLaw ps with ⟨ok,_⟩ | ⟨bad,_⟩
    · have output := stream.2.1.mp ok
      have gram := M4 molecule (ps.map intended)
      have done (a : State) : execute ps a = some (evolve (ps.map intended) a) := by
        rw [execute,output]
      exact Or.inr ⟨_,_,ok,done x,done y,rfl,rfl,gram.2.1 x,gram.1 x y,
        gram.2.2.2.2.2.1 x y m,gram.2.2.2.2.2.2.1 x y⟩
    · have stopped (a : State) : execute ps a = none := by rw [execute,stream.2.2.1.mp bad]
      exact Or.inl ⟨bad,stopped x,stopped y⟩
  · intro x w a q
    rw [branchExact, encodeEq same]
  · intro x q
    rw [encodeEq same,topBlock,fit,modelAction]
    rfl
  · intro x occ q
    rw [encodeEq same,branchExact,clean]
    exact ⟨(molecularAction x q m (vacuum 2)).2.2.2.1 occ,rfl⟩

end Molecular

/- Public pulse identities. These are stated on amplitudes, including
   the phases which would be invisible in a truth table. -/
namespace Molecular
open Sums Rotation

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

-- The adjoint starts with the inverse of S, i.e. two inverse T steps.
theorem temporary (a b : Bool) (x y : A) :
    load a b = [.h,.t,.cx b,.td,.cx a,.t,.cx b,.td,.cx a,.h,.s] ∧
    run (load a b) (x,0) = place (a && b) (x+x) ∧
    run (load a b) (x,y) =
      (bif a && b then (-turn (turn (y+y)),x+x) else (x+x,turn (turn (y+y)))) ∧
    unload a b x y =
      run [.td,.td,.h,.cx a,.t,.cx b,.td,.cx a,.t,.cx b,.td,.h] (x,y) ∧
    unload a b x y =
      (bif a && b then (y+y,quarter (x+x)) else (x+x,-quarter (y+y))) ∧
    (∀ m, run (feed a b m m) (measure m (run (load a b) (x,0))) = (x+x,0)) ∧
    (∀ m c r, scrub a b m c r x =
      place (m ^^ r) (sign ((a && b) && (m ^^ c)) (x+x))) ∧
    (∀ m c r w, atWire w (scrub a b m c r x) =
      atWire w (place (m ^^ r) (sign (residual a b m c) (x+x)))) :=
  ⟨rfl,loaded a b x,anyLoad a b x y,rfl,anyUnload a b x y,
    fun m => scrubClean a b m x,fun m c r => scrubLaw a b m c r x,
    fun m c r w => congrArg (atWire w) (scrubLaw a b m c r x)⟩

-- A relative-phase Fredkin pair. After the first CNOT, v denotes the
-- XOR of the two targets. It is constant through the middle operation.
theorem exchangePair (l v : Bool) (f : Bool → Bool → A → A)
    (linear : ∀ a b x y, f a b (x+y) = f a b x + f a b y)
    (spinLaw : ∀ a b x, f a b (quarter x) = quarter (f a b x)) (x y : A) :
    let g := fun t => f t (t ^^ v)
    let p := fredkin l false v
    let q := fredkin l true (!v)
    sandwich l v g x y =
      (gain 2 (f p.1 p.2 x),gain 2 (f q.1 q.2 y)) ∧
    fredkin l p.1 p.2 = (false,v) ∧ fredkin l q.1 q.2 = (true,!v) ∧
    atWire false (sandwich l v g x y) =
      gain 2 (bif l then f v false x else f false v x) ∧
    atWire true (sandwich l v g x y) =
      gain 2 (bif l then f (!v) true y else f true (!v) y) := by
  dsimp only
  rw [relativePair l v _ (fun t => linear t _) (fun t => spinLaw t _)]
  refine ⟨?_,restored _ _ _,restored _ _ _,?_⟩
  · cases l <;> cases v <;> rfl
  · cases l <;> cases v <;> exact ⟨rfl,rfl⟩

theorem phaseSandwich (a b c d : Bool) (x y : A) :
    let f := fun t (u : A) => sign (c && (t ^^ d)) u
    sandwich a b f x y =
      (gain 2 (sign (c && (ccx a b false ^^ d)) x),
       gain 2 (sign (c && (ccx a b true ^^ d)) y)) ∧
    (∀ j, atWire j (sandwich a b f x y) =
      gain 2 (sign (c && (ccx a b j ^^ d)) (atWire j (x,y)))) ∧
    (∀ j, atWire j (toffoli a b x y) = atWire (ccx a b j) (x+x,y+y)) := by
  have spinLaw (t : Bool) (u : A) : sign t (quarter u) = quarter (sign t u) := by
    cases t
    · rfl
    · exact (quarterNeg u).symm
  dsimp only
  rw [relativePair _ _ _ (fun t => signAdd _) (fun t => spinLaw _)]
  exact ⟨rfl,fun j => by cases j <;> rfl,fun j =>
    (controlledExchange a b c d j j x y).1⟩

end

theorem M2 (m c r : Bool) :
    ((∀ a b (x : Four), scrub a b m c r x = (x+x,0)) ↔ c = m ∧ r = m) ∧
    ((∀ a b (x : Four), scrub a b m c r x = (x+x,0)) ↔
      scrub true true m c r (1 : Four) = (1+1,0)) ∧
    (∀ a b (x : Four), scrub a b m m m x = (x+x,0)) ∧
    (scrub false false true false true (1 : Four)).1 +
      (scrub true true true false true (1 : Four)).1 = 0 ∧
    (scrub true true true true true (1 : Four)).1 +
      (scrub false false true true true (1 : Four)).1 ≠ 0 ∧
    (scrub true true true true false (1 : Four)).2 ≠ 0 := by
  refine ⟨feedbackIff _ _ _,⟨fun h => h _ _ _,?_⟩,fun a b x => scrubClean a b m x,
    (comm _ _).trans missingPhase.2.2.1,missingPhase.2.2.2,?_⟩
  · intro test
    apply (feedbackIff _ _ _).mpr
    exact hitTest m c r test
  · rw [scrubLaw]
    exact fun h => (by decide : (2 : Int) ≠ 0) (congrArg Four.a h)

end Molecular

namespace Molecular
open Rotation Sums

theorem unaryFlags (a b w : Bool) :
    (flag10 a b w ^^ a) = w ∧
    ((!((!(w ^^ a)) ^^ b)) ^^ a ^^ b) = w ∧
    (flag10 a b (a && b) ^^ a) = (a && b) ∧
    (flag01 b (a && b),flag00 a b (a && b),flag10 a b (a && b)) =
      ((!a) && b,(!a) && (!b),a && (!b)) := by
  refine ⟨(flagCycle a b w).1,(flagCycle a b w).2,(flagCycle a b _).1,?_⟩
  cases a <;> cases b <;> rfl

theorem unaryRouting {n : Nat} (d : Bank n) (a b l w : Bool) (x : Bits n) (p : Records n) :
    forward d a b (a && b) (empty n) = d a b ∧
    reverseWalk d a b w (forward d a b w p) = p ∧
    swapBlock n l (forward d a b w p) =
      (bif l then ((forward d a b w p).2,(forward d a b w p).1) else forward d a b w p) ∧
    swapBlock n l (swapBlock n l p) = p ∧
    route d a b l (a && b) true x = (xorBits n (lookup d a b l) x,empty n) ∧
    route d a b l (a && b) true (xorBits n (lookup d a b l) x) = (x,empty n) ∧
    (route d a b l (a && b) false x = route d a b l (a && b) true x ↔
      l = false ∨ (d a b).1 = (d a b).2) := by
  refine ⟨fetched d a b,returnWalk d a b w p,swapBlockLaw _ _,swapTwice l p,
    selectSwap _ _ _ _ _,?_,skipCriterion _ _ _ _ _⟩
  rw [selectSwap,flipBack]

theorem lookupPort (a b l m : Bool) (x : Bits 1) :
    let w := routeWord (bit a) (bit b) (bit l) (bit m) (bit m) (bit (a && b)) (bit (a || b))
    w = bit (lookup gates a b l).1 ∧
    route gates a b l (a && b) true x = (xorBits 1 (sense w,()) x, empty 1) ∧
    (∀ (v : Bits 1 → Four) (q : Bits 1) (r : Bool),
      visit 1 (a,()) (b,()) (m,()) (bankRow gates a b l) v (r,()) q =
        level (gain 1 (v (xorBits 1 (sense w,()) q))) 1 (r,())) ∧
    (route gates a b l (a && b) false x = route gates a b l (a && b) true x ↔
      l = false ∨ (a && b) = (a || b)) := by
  have law : routeWord (bit a) (bit b) (bit l) (bit m) (bit m) (bit (a && b)) (bit (a || b)) =
      bit (lookup gates a b l).1 := by
    cases a <;> cases b <;> cases l <;> cases m <;> rfl
  dsimp only
  rw [law]
  have e : (sense (bit (lookup gates a b l).1),()) = lookup gates a b l := by
    obtain ⟨v,⟨⟩⟩ := lookup gates a b l
    cases v <;> rfl
  erw [e]
  refine ⟨rfl,selectSwap _ _ _ _ _,fun v q r =>
    (dynamicLookup gates a b l v q x m r).2.1,?_⟩
  exact (skipCriterion _ _ _ _ _).trans
    ⟨fun h => h.imp_right (fun k => congrArg Prod.fst k),
     fun h => h.imp_right (fun k => congrArg (fun z => (z,())) k)⟩

theorem recordCode (p q : Row 4) (a b l m c : Bool) :
    let u := UInt64.ofNat (tag p)
    let v := UInt64.ofNat (tag q)
    let w := routeWord (bit a) (bit b) (bit l) (bit m) (bit c) u v
    u.toNat = number 4 p.x + 16 * number 4 p.z + (bif p.negative then 256 else 0) ∧
    v.toNat = number 4 q.x + 16 * number 4 q.z + (bif q.negative then 256 else 0) ∧
    (u < 512 ∧ v < 512) ∧
    w = (bif l then v else u) + 512 * (bit a * bit b * (bit m + bit c - 2*bit m*bit c)) ∧
    w.toNat = tag (bif l then q else p) + (bif residual a b m c then 512 else 0) ∧
    checkWord w = some (residual a b m c,bif l then q else p) ∧
    unpack w = (residual a b m c,bif l then q else p) ∧
    (∀ z : Four, scrub a b m c m z = (sign (unpack w).1 (z+z),0)) ∧
    (∀ z : State, ∀ t, pauli (unpack w).2 z t =
      (bif l then pauli q z t else pauli p z t)) := by
  let u := UInt64.ofNat (tag p)
  let v := UInt64.ofNat (tag q)
  let w := routeWord (bit a) (bit b) (bit l) (bit m) (bit c) u v
  have caps : u < 512 ∧ v < 512 := (validRequest a b l m c p q).2.2.2.2.2
  have h := routeArithmetic a b l m c u v caps.1 caps.2
  have e : w.toNat = tag (bif l then q else p) + (bif residual a b m c then 512 else 0) := by
    unfold w u v
    refine h.2.1.trans ?_
    cases l <;> exact congrArg (fun j => j + _) (tagRoundTrip _)
  have read := readRecord w _ _ e
  refine ⟨(tagRoundTrip p).trans (tagFormula p),(tagRoundTrip q).trans (tagFormula q),caps,
    h.1,e,readPair a b l m c p q,read,?_,?_⟩
  · intro z
    rw [read,scrubLaw,show (m ^^ m) = false from by cases m <;> rfl]
    rfl
  · intro z t
    rw [read]
    cases l <;> rfl

end Molecular

/- A numerator over sqrt(2)^h is compared by clearing denominators.
   No physical probabilities are inferred by adding amplitudes across
   measurement records. The inner products are summed instead. -/
namespace Molecular
open Sums Rotation

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def roots : Nat → A → A
  | 0, x => x
  | n+1, x => radical (roots n x)

private theorem rootsGain (n : Nat) (x : A) : roots (n+n) x = gain n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,Nat.succ_add,roots,roots,radicalSquare,ih]
    rfl

omit [Zero A] [Sums A] in
private theorem rootsAdd (n r : Nat) (x : A) : roots (n+r) x = roots r (roots n x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change radical (roots (n+r) x) = radical (roots r (roots n x))
    rw [ih]

private theorem normalized {n r k : Nat} (s : Schedule n r k) (x : Bits n → Bits k → A)
    (m : Bits r) (a : Bits n) (q : Bits k) :
    roots r (branch s m x (vacuum r) a q) =
      roots (r+r+r) (encode (resolved s) x a q) := by
  rw [branchExact,clean,rootsAdd (r+r),rootsGain]

variable {B : Type} [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem rootProduct (n : Nat) (x y : A) :
    f.pair (roots n x) (roots n y) = gain n (f.pair x y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [roots,roots,weightRoot,ih]; rfl

-- The raw circuit has two Walsh transforms and three H pulses per
-- temporary AND, after cancelling paired relative-phase rotations.
theorem kraus {n r k : Nat} (s : Schedule n r k) (x y : Bits n → Bits k → A)
    (m : Bits r) :
    (∀ a q, roots r (branch s m x (vacuum r) a q) =
      roots (r+r+r) (encode (resolved s) x a q)) ∧
    (∀ a q, roots r (branch s m y (vacuum r) a q) =
      roots (r+r+r) (encode (resolved s) y a q)) ∧
    (∀ a q, f.pair (roots r (branch s m x (vacuum r) a q))
      (roots r (branch s m y (vacuum r) a q)) = gain (r+r+r)
        (f.pair (encode (resolved s) x a q) (encode (resolved s) y a q))) ∧
    (∀ j, workGram f n r k (branch s j x) (branch s j y) =
      workGram f n r k (branch s m x) (branch s m y)) ∧
    total r (fun j => workGram f n r k (branch s j x) (branch s j y)) =
      gain r (workGram f n r k (branch s m x) (branch s m y)) ∧
    total r (fun j => workGram f n r k (branch s j x) (branch s j y)) =
      gain (n+n+(r+r+r)) (gram f n k x y) := by
  have g (a b : Nat) (v : B) : gain (a+b) v = gain b (gain a v) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change gain (a+b) v + gain (a+b) v = _
      rw [ih]
      rfl
  refine ⟨normalized s x m,normalized s y m,?_,?_,?_,?_⟩
  · intro a q
    rw [normalized,normalized,rootProduct]
  · intro j
    rw [branchGram,branchGram]
  · rw [complete,branchGram]
  · rw [complete,g (n+n),g (r+r),g r r,g n n]

end

-- The inner product conjugates its first argument. The
-- radical has coefficients (0,1,0,-1), so two such factors give 2.
theorem cyclotomic (u v : Four) (n : Nat) :
    Four.product (Four.star u) v = Four.exactForm.pair u v ∧
    Four.product (Four.star u) v = ⟨Four.dot u v,Four.dot (turn u) v,
      Four.dot (turn (turn u)) v,Four.dot (turn (turn (turn u))) v⟩ ∧
    Four.product (Four.star (turn u)) (turn v) = Four.product (Four.star u) v ∧
    Four.product (Four.star (radical u)) v = Four.product (Four.star u) (radical v) ∧
    Four.product (Four.star (radical u)) (radical v) =
      Four.product (Four.star u) v + Four.product (Four.star u) v ∧
    Four.product (Four.star (roots n u)) (roots n v) = gain n (Four.product (Four.star u) v) ∧
    radical (1 : Four) = ⟨0,1,0,-1⟩ ∧ radical (radical u) = u+u ∧
    roots (n+n) u = gain n u ∧ turn (turn (turn (turn u))) = -u := by
  rw [Four.conjugateProduct,Four.conjugateProduct,Four.conjugateProduct,
    Four.conjugateProduct,Four.conjugateProduct,Four.conjugateProduct]
  exact ⟨rfl,rfl,Four.exactForm.spin _ _,shiftRoot _ _ _,weightRoot _ _ _,rootProduct _ _ _ _,
    rfl,radicalSquare u,rootsGain _ _,fourth u⟩

end Molecular

/- Column compression. For arbitrary nonzero input and output addresses
   the complete block depends only on their XOR. -/
namespace Molecular
open Sums

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A]

def column {k : Nat} (n : Nat) (b : Bits n) (x : Bits k → A) (i : Bits n) (q : Bits k) :=
  level (x q) n (xorBits n b i)

private theorem walshKernel (n : Nat) (x : Bits n → A) (a : Bits n) :
    walsh n x a = total n (fun i => sign ((yPhase n a i).1) (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    rw [walsh, total, ih, ih, ← totalMap n _ (sign b) (signAdd b)]
    congr 1
    · apply totalEq
      intro i
      change sign ((yPhase n a i).1) _ = sign ((b && false) ^^ (yPhase n a i).1) _
      cases b <;> cases (yPhase n a i).1 <;> rfl
    · apply totalEq
      intro i
      rw [signTwice]
      change _ = sign ((b && true) ^^ (yPhase n a i).1) _
      cases b <;> rfl

private theorem pulseAt (n : Nat) (a b : Bits n) (x : A) :
    walsh n (fun i => level x n (xorBits n b i)) a = sign ((yPhase n b a).1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    rw [walsh]
    cases v
    · change walsh n (fun i => level x n (xorBits n b i)) a +
        sign u (walsh n (fun _ => 0) a) = _
      rw [ih,walshZero]
      have ez : sign u (0 : A) = 0 := by cases u; rfl; exact negZero
      rw [ez,right]
      change _ = sign ((false && u) ^^ (yPhase n b a).1) _
      cases (yPhase n b a).1 <;> rfl
    · change walsh n (fun _ => 0) a +
        sign u (walsh n (fun i => level x n (xorBits n b i)) a) = _
      rw [ih,walshZero,left,signTwice]
      cases u <;> rfl

variable [Rotation A] {n k : Nat}

private theorem xorKernel (p : Bits n → Row k) (x : Bits k → A) (a b : Bits n) (q : Bits k) :
    encode p (column n b x) a q =
      total n (fun i => sign ((yPhase n (xorBits n a b) i).1) (pauli (p i) x q)) := by
  unfold encode
  rw [prep,walshKernel]
  apply totalEq
  intro i
  dsimp only [select,pauli,prep,column]
  rw [pulseAt,parityMerge]
  have pull (e : Bool × Bool) (u : Bool) (v : A) : phase e (sign u v) = sign u (phase e v) := by
    cases u
    · rfl
    · exact mapOpposite (phase e) (phaseAdd e) _
  rw [pull, signTwice]

theorem xorColumns (p : Bits n → Row k) (x : Bits k → A) (a b t : Bits n) (q : Bits k) :
    encode p (column n b x) a q = encode p (inject n x) (xorBits n a b) q ∧
    encode p (column n b x) a q = encode p (column n a x) b q ∧
    encode p (column n (xorBits n t b) x) (xorBits n t a) q =
      encode p (column n b x) a q ∧
    encode p (column n b x) b q = signal p x q ∧
    encode p (column n b x) a q =
      total n (fun i => sign ((yPhase n (xorBits n a b) i).1) (pauli (p i) x q)) := by
  have move (u v : Bits n) :
      encode p (column n v x) u q = encode p (inject n x) (xorBits n u v) q := by
    rw [xorKernel]
    unfold encode
    rw [prep,walshKernel]
    apply totalEq
    intro i
    dsimp only [select,pauli,prep,inject]
    rw [prepare]
  refine ⟨move a b,?_,?_,?_,xorKernel _ _ _ _ _⟩
  · rw [move,move b,flipComm n a b]
  · rw [xorKernel,xorKernel]
    apply totalEq
    intro i
    rw [parityMerge,parityMerge,parityMerge,parityMerge]
    have drop (u v w : Bool) : ((u ^^ v) ^^ (u ^^ w)) = (v ^^ w) := by
      cases u <;> cases v <;> cases w <;> rfl
    rw [drop]
  · rw [move,flipSelf,topBlock]

end
end Molecular

namespace Molecular
open Sums Rotation

-- The two nontrivial pairs and the two isolated states, without a
-- restriction on amplitudes outside the sector.
theorem projectedRows {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]
    (x : Spin → A) (m : Bits 2) :
    let block := encode (machine m) (inject 6 x) (vacuum 6)
    block s3 = scale (-22) (x s3) ∧ block s12 = scale (-22) (x s12) ∧
    block s5 = scale (-48) (x s5) + scale 8 (x s10) ∧
    block s10 = scale 20 (x s10) + scale 8 (x s5) ∧
    block s6 = scale (-14) (x s6) + scale 8 (x s9) ∧
    block s9 = scale (-14) (x s9) + scale 8 (x s6) ∧
    (∀ q, particles 4 q = 2 → block q = pauliSum x q original) ∧
    (∀ q, branch molecule m (inject 6 x) (vacuum 2) (vacuum 6) q =
      gain 2 (block q)) := by
  have law (q : Spin) (o : particles 4 q = 2) :
      encode (machine m) (inject 6 x) (vacuum 6) q = hamiltonian original x q := by
    rw [encodeEq (fun i => (correctedMachine m i).2),topBlock,fit]
    dsimp only [centered,shift]
    rw [o]
    change _ + -(0 : A) = _
    rw [negZero,right]
  have entry (q : Spin) (o : particles 4 q = 2) (b : Bands) (e : spectrum q original = b) :
      encode (machine m) (inject 6 x) (vacuum 6) q = evaluate x q b := by
    rw [law q o,hamiltonian,e]
  obtain ⟨p3,p12,p5,p10,p6,p9,_⟩ := sectorMatrix
  refine ⟨(entry s3 rfl _ p3).trans (right _),(entry s12 rfl _ p12).trans (right _),
    entry s5 rfl _ p5,entry s10 rfl _ p10,entry s6 rfl _ p6,entry s9 rfl _ p9,
    fun q h => (law q h).trans (modelAction original x q).symm,?_⟩
  intro q
  rw [branchExact,clean,encodeEq (fun i => (correctedMachine m i).2)]

-- One exact amplitude rule suffices for all address and system columns,
-- not merely the sixteen inputs with a clean address.
theorem molecularColumns (a b : Address) (m w : Bits 2) (x : State) (q : Spin) :
    let i := xorBits 6 a b
    let p := machine m
    let z := total 6 (fun j => sign ((yPhase 6 i j).1) (pauli (p j) x q))
    encode p (column 6 b x) a q = z ∧
    encode p (column 6 a x) b q = z ∧
    encode p (inject 6 x) i q = z ∧
    encode (resolved molecule) (column 6 b x) a q = z ∧
    branch molecule m (column 6 b x) w a q = level (gain 2 z) 2 w ∧
    (∀ t, branch molecule t (column 6 b x) (vacuum 2) a q = gain 2 z) ∧
    (∀ t, w ≠ vacuum 2 → branch molecule t (column 6 b x) w a q = 0) ∧
    (a = b → z = pauliSum x q reduced) ∧
    (a = b → sector 2 x → z = pauliSum x q original) := by
  have h := xorColumns (machine m) x a b (vacuum 6) q
  have z := xorKernel (machine m) x a b q
  have same := fun i => (correctedMachine m i).2
  have eq := (encodeEq same (column 6 b x) a q).symm.trans z
  refine ⟨z,h.2.1.symm.trans z,h.1.symm.trans z,eq,?_,?_,?_,?_,?_⟩
  · rw [branchExact,eq]
  · intro t
    rw [branchExact,clean,eq]
  · intro t dirty
    rw [branchExact,quiet _ _ dirty]
  · intro e
    rw [← eq, e, (xorColumns (resolved molecule) x b b b q).2.2.2.1,fit,← reduction,modelAction]
  · intro e occ
    rw [← eq,e,(xorColumns (resolved molecule) x b b b q).2.2.2.1,fit,
      centeredOn _ _ _ _ occ,modelAction]

-- The denominators of the reported arrays are powers of two. For a
-- single measurement the common numerator is multiplied by sqrt(2).
theorem outputScales (m : Bits 2) (x y : Address → State) (a : Address) (q : Spin) :
    let u := encode (resolved molecule) x a q
    let v := branch molecule m x (vacuum 2) a q
    v = gain 2 u ∧
    roots 2 v = roots 6 u ∧
    gain 6 v = gain 8 u ∧
    (∀ j, branch molecule j x (vacuum 2) a q = v) ∧
    (∀ w, w ≠ vacuum 2 → branch molecule m x w a q = 0) ∧
    gram Four.exactForm 6 4 (encode (resolved molecule) x) (encode (resolved molecule) y) =
      gain 12 (gram Four.exactForm 6 4 x y) ∧
    workGram Four.exactForm 6 2 4 (branch molecule m x) (branch molecule m y) =
      gain 16 (gram Four.exactForm 6 4 x y) ∧
    total 2 (fun j => workGram Four.exactForm 6 2 4 (branch molecule j x) (branch molecule j y)) =
      gain 18 (gram Four.exactForm 6 4 x y) := by
  have h := M3 Four.exactForm molecule x y m
  have law := h.2.1 a q
  exact ⟨law,normalized _ _ _ _ _,congrArg (gain 6) law,
    fun j => (h.2.2.2.1 j _ a q).symm,fun w d => h.2.2.1 w d a q,
    unitaryBlock _ _ _ _,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

end Molecular

/- Gate phases before the last controlled complement, including the
   two parity changes of basis and the exceptional 50/51 exchange. -/
namespace Molecular

private theorem initialPhase (e d C : Bool) (t : Spin) :
    (mark (initial e d C) t).2 = (((!e) ^^ d) ^^
      ((d && t.2.2.2.1) ^^ (e && t.2.1) ^^ (C && t.2.2.2.1) ^^ (C && t.2.1))) := by
  obtain ⟨j,u,k,v,⟨⟩⟩ := t
  cases e <;> cases d <;> cases C <;> cases u <;> cases v <;> rfl

private theorem terminalPhase (a b l : Bool) (t : Spin) :
    (mark (terminal a b l) t).2 = (a ^^ (a && b) ^^ (a && l)) := by
  obtain ⟨d,c,v,u,⟨⟩⟩ := t
  cases a <;> cases b <;> cases l <;> rfl

theorem networkPhase (e d a b l k t u v z : Bool) :
    let C := e && d
    let W := a && b
    let low := fredkin l (flag01 b W) a
    let high := fredkin l W b
    let one := C && (l && flag00 a b W)
    let pair := fredkin k z u
    let flip := C && a
    let p := resolved molecule (address e d a b l k)
    factor p (spin t u v z) =
      (false,
       (((!e) ^^ d) ^^ ((d && z) ^^ (e && u) ^^ (C && z) ^^ (C && u)) ^^
         (((C && low.1) && (z ^^ v)) ^^ ((C && high.1) && (u ^^ t)))) ^^
       ((one ^^ (one && pair.1)) ^^ (flip ^^ (flip && b) ^^ (flip && l)))) := by
  dsimp only
  rw [measuredRow]
  dsimp only [network,address,bits2]
  refine Prod.ext rfl ?_
  rw [markJoin,markJoin,markJoin,initialPhase,(affinePairs _ _ _ _ _ _).1,singledPhase,terminalPhase]
  rfl

theorem networkRestore (e d a b l k t u v z : Bool) :
    let C := e && d
    let W := a && b
    let low := fredkin l (flag01 b W) a
    let high := fredkin l W b
    let pair := fredkin k z u
    let one := ccx l (flag00 a b W) false
    let flip := ccx C a false
    fredkin l low.1 low.2 = (flag01 b W,a) ∧
    flag01 b (fredkin l low.1 low.2).1 = W ∧
    fredkin l high.1 high.2 = (W,b) ∧
    fredkin k pair.1 pair.2 = (z,u) ∧
    ccx l (flag00 a b W) one = false ∧
    ccx C a flip = false ∧
    (b ^^ (a ^^ (!flag00 a b W))) = W ∧
    spin (u ^^ (u ^^ t)) u (z ^^ (z ^^ v)) z = spin t u v z ∧
    xorBits 4 (resolved molecule (address e d a b l k)).x (spin t u v z) =
      (bif flip then other (spin t u v z) else spin t u v z) := by
  have clear (x y : Bool) : ccx x y (ccx x y false) = false := by
    cases x <;> cases y <;> rfl
  refine ⟨restored _ _ _,?_,restored _ _ _,restored _ _ _,clear _ _,clear _ _,?_,
    (affinePairs false false _ _ _ _).2,?_⟩
  · rw [restored]
    cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> rfl
  · change xorBits 4 (bif (e && d) && a then full else vacuum 4) _ = _
    unfold ccx
    cases (e && d) && a
    · exact flipVacuum 4 _
    · rfl

theorem printedTags (m : Bits 2) (e d a b l k : Bool) :
    let i := address e d a b l k
    let p := machine m i
    tag p = (bif e then
        bif d then
          bif a then
            bif b then (bif l then 255 else 207) else (bif l then 63 else 15)
          else bif b then (bif l then 448 else 304)
          else bif l then (bif k then 64 else 16) else 256
        else 64
      else bif d then 16 else 256) ∧
    tag p = tag (resolved molecule i) ∧
    tag p = number 4 p.x + 16 * number 4 p.z + (bif p.negative then 256 else 0) ∧
    tag p < 512 ∧
    parse (digits 9 (tag p)) = p := by
  dsimp only
  rw [(correctedMachine m _).2,rowLaw]
  refine ⟨?_,rfl,tagFormula _,tagBound _,?_⟩
  · cases e <;> cases d <;> cases l <;> first | rfl | (cases a <;> cases b <;> cases k <;> rfl)
  · rw [tag,digitsNumber,parseRecord]

end Molecular

/- Numerical form of the two calls. Taking the low nine bits amounts to
   deleting the displayed 512 term. The signs combine by exclusive OR. -/
namespace Molecular

private theorem packedRead (a b l m c : Bool) (x y : Row 4) :
    let p := request a b l m c x y
    let w := routeWord p.a p.b p.l p.m p.c p.u p.v
    w.toNat = tag (bif l then y else x) + (bif residual a b m c then 512 else 0) ∧
    unpack w = (residual a b m c,bif l then y else x) ∧
    w.toNat < 1024 := by
  have cap := (validRequest a b l m c x y).2.2.2.2.2
  have law := routeArithmetic a b l m c _ _ cap.1 cap.2
  have e := (recordCode (p := x) (q := y) a b l m c).2.2.2.2
  exact ⟨e.1,e.2.2.1,law.2.2⟩

theorem scalarBanks (e d a b l k u v s t : Bool) :
    let i := address e d a b l k
    let m := bits2 u v
    let c := bits2 s t
    let left := describe (tailPair a b k).1
    let right := describe (tailPair a b k).2
    let tail := bif l then right else left
    let h := pairRequest i m c
    let low := routeWord h.a h.b h.l h.m h.c h.u h.v
    let g := bankRequest i m c (unpack low).2
    let high := routeWord g.a g.b g.l g.m g.c g.u g.v
    h.u.toNat = tag left ∧ h.v.toNat = tag right ∧
    low.toNat = tag tail + (bif residual a b v t then 512 else 0) ∧
    low.toNat < 1024 ∧ unpack low = (residual a b v t,tail) ∧
    g.u.toNat = (bif e then 64 else 256) ∧
    g.v.toNat = (bif e then tag tail else 16) ∧
    high.toNat = tag (resolved molecule i) + (bif residual e d u s then 512 else 0) ∧
    high.toNat < 1024 ∧ unpack high = (residual e d u s,resolved molecule i) ∧
    twoReads i m c = some ((unpack low).1 ^^ (unpack high).1,(unpack high).2) := by
  let i := address e d a b l k
  let m := bits2 u v
  let c := bits2 s t
  let p := tailPair a b k
  let x := describe p.1
  let y := describe p.2
  let tail := bif l then y else x
  have low := packedRead a b l v t x y
  let f := describe (bif e then thirdZ else offsetRow)
  let r := bif e then tail else describe firstZ
  have high := packedRead e d d u s f r
  have chosen : (bif d then r else f) = resolved molecule i := by
    rw [rowLaw]
    cases e <;> cases d <;> cases l <;> rfl
  have base : (UInt64.ofNat (tag f)).toNat = (bif e then 64 else 256) := by
    rw [tagRoundTrip]
    cases e <;> rfl
  have slot : (UInt64.ofNat (tag r)).toNat = (bif e then tag tail else 16) := by
    rw [tagRoundTrip]
    cases e <;> rfl
  refine ⟨tagRoundTrip x,tagRoundTrip y,low.1,low.2.2,low.2.1,?_,?_,?_,?_,?_,?_⟩
  all_goals erw [low.2.1]
  · exact base
  · exact slot
  · exact high.1.trans (congrArg (fun p => tag p + _) chosen)
  · exact high.2.2
  · exact high.2.1.trans (congrArg (Prod.mk _) chosen)
  · have eq := high.2.1.trans (congrArg (Prod.mk _) chosen)
    erw [eq]
    exact readBanks i m c

end Molecular

/- Exact two-electron eigenvectors. For either z with z^2 = 305,
   the vector base + z * correction has eigenvalue -14 + 2*z.
   Both coefficient equations are over the integers. -/
namespace Molecular

def baseVector (q : Spin) := ket s5 (4 : Int) q + ket s10 (17 : Int) q

def correction := ket s10 (1 : Int)

def mixedPair (v : Int) (q : Spin) := ket s6 (1 : Int) q + ket s9 v q

private theorem radicalBlock (q : Spin) :
    hamiltonian original baseVector q =
      -14 * baseVector q + 2 * 305 * correction q ∧
    hamiltonian original correction q = 2 * baseVector q + -14 * correction q := by
  obtain ⟨d,c,b,a,⟨⟩⟩ := q
  cases d <;> cases c <;> cases b <;> cases a <;> exact ⟨rfl,rfl⟩

private theorem rationalBlock (q : Spin) :
    hamiltonian original (mixedPair 1) q = -6 * mixedPair 1 q ∧
    hamiltonian original (mixedPair (-1)) q = -22 * mixedPair (-1) q ∧
    hamiltonian original (ket s3 (1 : Int)) q = -22 * ket s3 1 q ∧
    hamiltonian original (ket s12 (1 : Int)) q = -22 * ket s12 1 q := by
  obtain ⟨d,c,b,a,⟨⟩⟩ := q
  cases d <;> cases c <;> cases b <;> cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem energies (q : Spin) :
    (baseVector s5,correction s5) = (4,0) ∧ (baseVector s10,correction s10) = (17,1) ∧
    hamiltonian original baseVector q = -14 * baseVector q + 2 * 305 * correction q ∧
    hamiltonian original correction q = 2 * baseVector q + -14 * correction q ∧
    hamiltonian original (mixedPair 1) q = -6 * mixedPair 1 q ∧
    hamiltonian original (mixedPair (-1)) q = -22 * mixedPair (-1) q ∧
    hamiltonian original (ket s3 (1 : Int)) q = -22 * ket s3 1 q ∧
    hamiltonian original (ket s12 (1 : Int)) q = -22 * ket s12 1 q ∧
    entries (expand (1 : Int) original) s5 s5 = -48 ∧
    entries (expand (1 : Int) reduced) s5 s5 = -48 ∧
    (17*17 : Nat) < 305 ∧ (305 : Nat) < 18*18 := by
  obtain ⟨u,v⟩ := radicalBlock q
  obtain ⟨w,z,a,b⟩ := rationalBlock q
  have ref : entries (expand (1 : Int) original) s5 s5 = -48 := by
    rw [diagonalEntry]
    rfl
  exact ⟨rfl,rfl,u,v,w,z,a,b,ref,(columnMatch 1 s5 s5 rfl).trans ref,
    by decide,by decide⟩

end Molecular
