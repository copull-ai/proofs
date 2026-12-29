set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi

-- Exact circuits over the eighth roots of unity.
-- Divide each output amplitude by 2^h, where h counts Hadamards.
-- Each of the two measurement records has its own output vector.
-- The main results are M1 through M7 and clean_and.

/- The scalar kernel and its local matrix specification -/

namespace Eighth

-- The row and column refer to the target. A controlled gate leaves its
-- control fixed, so the two diagonal blocks share one local interface.
-- Four base-65536 digits, low degree first, with bias 1 in every digit.
-- The Hadamard numerator requires a denominator of 2. A high digit of
-- 3 is reserved for invalid opcodes. Unsigned arithmetic is modular.
def entryWord (op control row col : UInt64) : UInt64 :=
  let c : UInt64 := if control < 1 then 0 else 1
  let r : UInt64 := if row < 1 then 0 else 1
  let j : UInt64 := if col < 1 then 0 else 1
  let flip := r + j + 0xfffffffffffffffe * (r * j)
  let same := 1 + 0xffffffffffffffff * flip
  let sign := 1 + 0xfffffffffffffffe * j
  let bias : UInt64 := 0x0001000100010001
  if op < 1 then bias + 0xffff000000010000 * (1 + 0xfffffffffffffffe * (r * j))
  else if op < 2 then bias + same * (1 + 0x00000000ffffffff * j)
  else if op < 3 then bias + same * (1 + 0xfffffffeffffffff * j)
  else if op < 4 then bias + flip
  else if op < 5 then bias + 0xffffffff00000000 * (flip * (0xffffffffffffffff + j + j))
  else if op < 6 then bias + same * sign
  else if op < 7 then bias + same * (1 + 0x000000000000ffff * j)
  else if op < 8 then bias + same * (1 + 0xfffeffffffffffff * j)
  else if op < 9 then bias + same + c * (flip + 0xffffffffffffffff * same)
  else if op < 10 then bias + same * (1 + 0xfffffffffffffffe * (c * j))
  else 0x0003000000000000

inductive Gate where
  | h | s | sd | x | y | z | t | td | cx | cz

inductive Coeff where
  | zero | one | minus | i | mi | w | wc | root | negRoot

def tag : Coeff → UInt64
  | .zero => 0x0001000100010001
  | .one => 0x0001000100010002
  | .minus => 0x0001000100010000
  | .i => 0x0001000200010001
  | .mi => 0x0001000000010001
  | .w => 0x0001000100020001
  | .wc => 0x0000000100010001
  | .root => 0x0000000100020001
  | .negRoot => 0x0002000100000001

def diagonal (a : Coeff) (r j : Bool) : Coeff :=
  bif r ^^ j then .zero else bif j then a else .one

def coefficient (g : Gate) (c r j : Bool) : Coeff :=
  match g with
  | .h => bif r && j then .negRoot else .root
  | .s => diagonal .i r j
  | .sd => diagonal .mi r j
  | .x => bif r ^^ j then .one else .zero
  | .y => bif r ^^ j then (bif j then .mi else .i) else .zero
  | .z => diagonal .minus r j
  | .t => diagonal .w r j
  | .td => diagonal .wc r j
  | .cx => bif (r ^^ j) ^^ c then .zero else .one
  | .cz => diagonal (bif c then .minus else .one) r j

def opcode : Gate → UInt64
  | .h => 0
  | .s => 1
  | .sd => 2
  | .x => 3
  | .y => 4
  | .z => 5
  | .t => 6
  | .td => 7
  | .cx => 8
  | .cz => 9

def bit (x : Bool) : UInt64 := bif x then 1 else 0
def sense (x : UInt64) : Bool := if x < 1 then false else true

end Eighth

/- Additive arithmetic and equality of packed entries -/

namespace Eighth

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

end Eighth

namespace Eighth

def readTag (k : UInt64) : Coeff :=
  if k < 0x0000000100020001 then .wc
  else if k < 0x0001000000010001 then .root
  else if k < 0x0001000100010000 then .mi
  else if k < 0x0001000100010001 then .minus
  else if k < 0x0001000100010002 then .zero
  else if k < 0x0001000100020001 then .one
  else if k < 0x0001000200010001 then .w
  else if k < 0x0002000100000001 then .i
  else .negRoot

private theorem readBack (a : Coeff) : readTag (tag a) = a := by cases a <;> rfl

private theorem onBits (P : Bool → Bool → Bool → Prop)
    (a : P false false false) (b : P false false true)
    (c : P false true false) (d : P false true true)
    (e : P true false false) (f : P true false true)
    (g : P true true false) (h : P true true true) :
    ∀ x y z, P x y z := by
  intro x y z
  cases x <;> cases y <;> cases z <;> assumption

private theorem bitWord (g : Gate) : ∀ c r j : Bool,
    entryWord (opcode g) (bit c) (bit r) (bit j) = tag (coefficient g c r j) := by
  cases g <;> apply onBits <;> rfl

private theorem normalize (x : UInt64) : (if x < 1 then (0 : UInt64) else 1) = bit (sense x) := by
  unfold sense
  split <;> rfl

private theorem normalizedWord (g : Gate) (c r j : UInt64) :
    entryWord (opcode g) c r j = tag (coefficient g (sense c) (sense r) (sense j)) := by
  rw [← bitWord]
  have back (x : Bool) : (if bit x < 1 then (0 : UInt64) else 1) = bit x := by cases x <;> rfl
  unfold entryWord
  rw [normalize c, normalize r, normalize j, back, back, back]

private theorem alphabet (n : Nat) (h : n < 10) : ∃ g, (opcode g).toNat = n := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.cz, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.cx, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.td, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.t, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.z, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.y, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.x, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.sd, e.symm⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | h
  · exact ⟨.s, e.symm⟩
  exact ⟨.h, (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm⟩

private theorem allWords (op c r j : UInt64) :
    (10 ≤ op.toNat ∧ entryWord op c r j = 0x0003000000000000) ∨
    (∃ g, op = opcode g ∧ entryWord op c r j < 0x0003000000000000 ∧
      readTag (entryWord op c r j) = coefficient g (sense c) (sense r) (sense j)) := by
  rcases Nat.lt_or_ge op.toNat 10 with small | large
  · obtain ⟨g, hg⟩ := alphabet _ small
    have e := UInt64.toNat_inj.mp hg.symm
    refine Or.inr ⟨g, e, ?_⟩
    rw [e, normalizedWord, readBack]
    exact ⟨(by cases coefficient g (sense c) (sense r) (sense j) <;> decide), rfl⟩
  · refine Or.inl ⟨large, ?_⟩
    have no (x : UInt64) (h : x.toNat ≤ 10) : ¬op < x := Nat.not_lt_of_ge (Nat.le_trans h large)
    unfold entryWord
    rw [ite_eq_right (no 1 (by decide)), ite_eq_right (no 2 (by decide)),
      ite_eq_right (no 3 (by decide)), ite_eq_right (no 4 (by decide)),
      ite_eq_right (no 5 (by decide)), ite_eq_right (no 6 (by decide)),
      ite_eq_right (no 7 (by decide)), ite_eq_right (no 8 (by decide)),
      ite_eq_right (no 9 (by decide)), ite_eq_right (no 10 (by decide))]

def fromWord (g : Gate) (c r j : Bool) : Coeff :=
  readTag (entryWord (opcode g) (bit c) (bit r) (bit j))

private theorem decoded (g : Gate) (c r j : Bool) :
    fromWord g c r j = coefficient g c r j :=
  (congrArg readTag (bitWord g c r j)).trans (readBack _)

end Eighth

/- Rotations, pairings and the four integer coefficients -/

namespace Eighth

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
end Eighth

namespace Eighth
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
end Eighth

/- An independent gate action and its implementation by matrix entries -/

namespace Eighth
open Rotation Sums

abbrev Pair (A : Type) := A × A

section Pair
variable {A B : Type} [Zero A] [Add A] [Neg A] [Rotation A]

def act (k : Coeff) (v : A) : A :=
  match k with
  | .zero => 0
  | .one => v
  | .minus => -v
  | .i => turn (turn v)
  | .mi => -turn (turn v)
  | .w => turn v
  | .wc => back v
  | .root => radical v
  | .negRoot => -radical v

def block (g : Gate) (c : Bool) (u : Pair A) : Pair A :=
  let row := fun r => act (fromWord g c r false) u.1 + act (fromWord g c r true) u.2
  (row false, row true)

-- Independent action, including the sign of Y on the occupied input.
def ideal (g : Gate) (c : Bool) (u : Pair A) : Pair A :=
  match g with
  | .h => (radical u.1 + radical u.2, radical u.1 + -radical u.2)
  | .s => (u.1, turn (turn u.2))
  | .sd => (u.1, -turn (turn u.2))
  | .x => (u.2, u.1)
  | .y => (-turn (turn u.2), turn (turn u.1))
  | .z => (u.1, -u.2)
  | .t => (u.1, turn u.2)
  | .td => (u.1, back u.2)
  | .cx => bif c then (u.2, u.1) else u
  | .cz => (u.1, bif c then -u.2 else u.2)

variable [Sums A]

private theorem blockAction (g : Gate) (c : Bool) (u : Pair A) :
    block g c u = ideal g c u := by
  dsimp only [block]
  rw [decoded, decoded, decoded, decoded]
  have diag (v w : A) : (v + 0, 0 + w) = (v, w) := Prod.ext (right _) (left _)
  have off (v w : A) : (0 + v, w + 0) = (v, w) := Prod.ext (left _) (right _)
  cases g with
  | h => rfl
  | x => exact off u.2 u.1
  | y => exact off (-turn (turn u.2)) (turn (turn u.1))
  | cx => cases c; exact diag u.1 u.2; exact off u.2 u.1
  | cz => cases c; exact diag u.1 u.2; exact diag u.1 (-u.2)
  | s => exact diag u.1 (turn (turn u.2))
  | sd => exact diag u.1 (-turn (turn u.2))
  | z => exact diag u.1 (-u.2)
  | t => exact diag u.1 (turn u.2)
  | td => exact diag u.1 (back u.2)

def squaredScale [Add B] (g : Gate) (x : B) : B :=
  match g with
  | .h => (x+x) + (x+x)
  | .s | .sd | .x | .y | .z | .t | .td | .cx | .cz => x

variable [Add B] (f : Form A B)

def inner (u v : Pair A) : B := f.pair u.1 v.1 + f.pair u.2 v.2

private theorem weightBack (x y : A) : f.pair (back x) (back y) = f.pair x y := by
  rw [← f.spin (back x), forwardBack, forwardBack]

variable [Zero B] [Neg B] [Sums B]

private theorem conservation (g : Gate) (c : Bool) (u v : Pair A) :
    inner f (ideal g c u) (ideal g c v) = squaredScale g (inner f u v) := by
  cases g with
  | h =>
    dsimp only [inner, ideal, squaredScale]
    rw [butterfly, weightRoot, weightRoot, interchange (f.pair u.1 v.1)]
  | s => dsimp only [inner, ideal, squaredScale]; rw [f.spin, f.spin]
  | sd => dsimp only [inner, ideal, squaredScale]; rw [weightMinus, f.spin, f.spin]
  | x => exact comm _ _
  | y =>
    dsimp only [inner, ideal, squaredScale]
    rw [weightMinus, f.spin, f.spin, f.spin, f.spin, comm]
  | z => dsimp only [inner, ideal, squaredScale]; rw [weightMinus]
  | t => dsimp only [inner, ideal, squaredScale]; rw [f.spin]
  | td => dsimp only [inner, ideal, squaredScale]; rw [weightBack]
  | cx => cases c; rfl; exact comm _ _
  | cz =>
    cases c
    · rfl
    · exact congrArg (fun x => f.pair u.1 v.1 + x) (weightMinus f u.2 v.2)

end Pair
end Eighth

namespace Eighth
open Rotation Sums

namespace Four

def scalar (a : Int) : Four := ⟨a,0,0,0⟩
def multiple (a : Int) (v : Four) : Four := ⟨a*v.a,a*v.b,a*v.c,a*v.d⟩

private theorem normalForm (x : Four) :
    scalar x.a + turn (scalar x.b + turn (scalar x.c + turn (scalar x.d))) = x := by
  have shift (a b c d : Int) : scalar a + turn (Four.mk b c d 0) = ⟨a,b,c,d⟩ :=
    components (right a) (left b) (left c) (left d)
  change scalar x.a + turn (scalar x.b + turn (scalar x.c + turn (Four.mk x.d 0 0 0))) = x
  rw [shift, shift, shift]

private theorem constantProduct (a : Int) (y : Four) : product (scalar a) y = multiple a y := by
  have z (x : Int) : 0 * x = 0 := (intProductComm 0 x).trans (Int.mul_zero x)
  apply components
  · change a*y.a + 0*y.b + (0*y.c + 0*y.d) = a*y.a
    rw [z, z, z, right, right, right]
  · change 0*y.a + a*y.b + (0*y.c + 0*y.d) = a*y.b
    rw [z, z, z, left, right, right]
  · change 0*y.a + 0*y.b + (a*y.c + 0*y.d) = a*y.c
    rw [z, z, z, left, left, right]
  · change 0*y.a + 0*y.b + (0*y.c + a*y.d) = a*y.d
    rw [z, z, z, left, left, left]

private theorem unitGram (y : Four) : gram 1 y = y :=
  (constantProduct 1 y).trans
    (components (Int.one_mul _) (Int.one_mul _) (Int.one_mul _) (Int.one_mul _))

private theorem gramTurn (x y : Four) : gram x (turn y) = turn (gram x y) := by
  have a : dot x (turn y) = -dot (turn (turn (turn x))) y := by
    have e : dot (-x) (turn y) = -dot x (turn y) :=
      congrArg Four.a (weightNeg exactForm x (turn y))
    have h := dotTurn (turn (turn (turn x))) y
    rw [fourth, e] at h
    rw [← h, opposite]
  exact components a (dotTurn _ _) (dotTurn _ _) (dotTurn _ _)

private theorem productTurn (x y : Four) : product (turn x) y = turn (product x y) := by
  have e : turn (star (turn x)) = star x := components (opposite x.a) rfl rfl rfl
  change exactForm.pair (star (turn x)) y = _
  rw [← exactForm.spin, e]
  exact gramTurn _ _

private theorem productPlus (x y z : Four) : product (x+y) z = product x z + product y z := by
  have e : star (x+y) = star x + star y :=
    components rfl (flipSum x.d y.d) (flipSum x.c y.c) (flipSum x.b y.b)
  unfold product
  rw [e]
  exact exactForm.first _ _ _

private theorem productNeg (x y : Four) : product (-x) y = -product x y :=
  mapOpposite (fun a => product a y) (fun u v => productPlus u v y) x

private theorem productZero (x : Four) : product 0 x = 0 := by
  have h := productPlus 0 0 x
  rw [right] at h
  exact (recover _ (product 0 x)).symm.trans
    ((congrArg (fun y => y + -product 0 x) h.symm).trans (cancel _))

private theorem multiplyEntry (k : Coeff) (v : Four) : product (act k 1) v = act k v := by
  have e : product 1 v = v := unitGram v
  cases k with
  | zero => exact productZero v
  | one => exact e
  | minus => dsimp only [act]; rw [productNeg, e]
  | i => dsimp only [act]; rw [productTurn, productTurn, e]
  | mi => dsimp only [act]; rw [productNeg, productTurn, productTurn, e]
  | w => dsimp only [act]; rw [productTurn, e]
  | wc => dsimp only [act, back]; rw [productNeg, productTurn, productTurn, productTurn, e]
  | root =>
    dsimp only [act, radical, back]
    rw [productPlus, productTurn, productNeg, productTurn, productTurn, productTurn, e]
  | negRoot =>
    dsimp only [act, radical, back]
    rw [productNeg, productPlus, productTurn, productNeg, productTurn, productTurn, productTurn, e]

end Four
end Eighth

namespace Eighth
open Rotation Sums

def digit (x : Int) := (x+1).toNat

def packed (x : Four) : Nat :=
  digit x.a + 65536 * (digit x.b + 65536 * (digit x.c + 65536 * digit x.d))

def fits (x : Int) : Prop := digit x ≤ 2 ∧ Int.ofNat (digit x) = x + 1

def bounded (x : Four) : Prop := fits x.a ∧ fits x.b ∧ fits x.c ∧ fits x.d

private theorem digits (k : Coeff) : (tag k).toNat = packed (act k 1) ∧ bounded (act k 1) := by
  have p : fits 1 := ⟨by decide, rfl⟩
  have z : fits 0 := ⟨by decide, rfl⟩
  have n : fits (-1) := ⟨by decide, rfl⟩
  cases k with
  | zero => exact ⟨rfl,z,z,z,z⟩
  | one => exact ⟨rfl,p,z,z,z⟩
  | minus => exact ⟨rfl,n,z,z,z⟩
  | i => exact ⟨rfl,z,z,p,z⟩
  | mi => exact ⟨rfl,z,z,n,z⟩
  | w => exact ⟨rfl,z,p,z,z⟩
  | wc => exact ⟨rfl,z,z,z,n⟩
  | root => exact ⟨rfl,z,p,z,n⟩
  | negRoot => exact ⟨rfl,z,n,z,p⟩

-- All four natural digits are bounded before any use of the packed
-- result as an integer. The scalar action is the ring product.
private theorem machineEntry (g : Gate) (c r j : UInt64) (v : Four) :
    let a := act (coefficient g (sense c) (sense r) (sense j)) (1 : Four)
    let w := entryWord (opcode g) c r j
    w.toNat = packed a ∧ bounded a ∧ act (readTag w) v = Four.product a v := by
  dsimp only
  rw [normalizedWord, readBack]
  exact ⟨(digits _).1, (digits _).2, (Four.multiplyEntry _ _).symm⟩

private theorem checkedBlock (g : Gate) (c : Bool) (x y : Four) :
    let a := fun r j => act (readTag (entryWord (opcode g) (bit c) (bit r) (bit j))) (1 : Four)
    let row := fun r => Four.product (a r false) x + Four.product (a r true) y
    (row false, row true) = ideal g c (x,y) := by
  dsimp only
  rw [Four.multiplyEntry, Four.multiplyEntry, Four.multiplyEntry, Four.multiplyEntry]
  exact blockAction g c (x,y)

end Eighth

/- Programs, columns, adjoints and reversal -/

namespace Eighth
open Rotation Sums

abbrev Plane (A : Type) := Pair (Pair A)
abbrev Pulse := Gate × Bool
abbrev Local (A : Type) := Gate → Bool → Pair A → Pair A

-- The two axes are exchanged when the higher numbered wire is the target.
-- Within a pair the false component is always the lower basis index.
section Pulse
variable {A B : Type}

def axes (b : Bool) (x : Plane A) : Plane A :=
  bif b then ((x.1.1,x.2.1),(x.1.2,x.2.2)) else x

private theorem axesTwice (b : Bool) (x : Plane A) : axes b (axes b x) = x := by cases b <;> rfl

def pulse (op : Local A) (p : Pulse) (u : Plane A) : Plane A :=
  let v := axes p.2 u
  axes p.2 (op p.1 false v.1, op p.1 true v.2)

def run (op : Local A) : List Pulse → Plane A → Plane A
  | [], u => u
  | p :: ps, u => run op ps (pulse op p u)

def degree : Gate → Nat
  | .h => 1
  | .s | .sd | .x | .y | .z | .t | .td | .cx | .cz => 0

def exponent : List Pulse → Nat
  | [] => 0
  | p :: ps => exponent ps + degree p.1

private theorem sequence (op : Local A) (ps qs : List Pulse) (x : Plane A) :
    run op (ps ++ qs) x = run op qs (run op ps x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih (pulse op p x)

variable [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

private theorem pulseAction (p : Pulse) (u : Plane A) : pulse block p u = pulse ideal p u := by
  dsimp only [pulse]
  rw [blockAction, blockAction]

private theorem programAction (ps : List Pulse) (u : Plane A) : run block ps u = run ideal ps u := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans (congrArg (run ideal ps) (pulseAction p u))

variable [Add B]

-- Multiply by the square of the common denominator, using only sums.
def timesFour (x : B) : B := (x+x)+(x+x)

def weight : Nat → B → B
  | 0, x => x
  | k+1, x => weight k (timesFour x)

private theorem weightStep (g : Gate) (n : Nat) (v : B) :
    weight n (squaredScale g v) = weight (n + degree g) v := by
  cases g <;> rfl

variable [Zero B] [Neg B] [Sums B]

private theorem scalePlus (g : Gate) (x y : B) :
    squaredScale g x + squaredScale g y = squaredScale g (x+y) := by
  cases g with
  | h =>
    dsimp only [squaredScale]
    rw [interchange (x+x) (x+x), interchange x x]
  | s | sd | x | y | z | t | td | cx | cz => rfl

variable (f : Form A B)

def bracket (u v : Plane A) := inner f u.1 v.1 + inner f u.2 v.2

omit [Zero A] [Sums A] in
private theorem axesPair (b : Bool) (u v : Plane A) :
    bracket f (axes b u) (axes b v) = bracket f u v := by
  cases b
  · rfl
  · exact interchange _ _ _ _

private theorem pulseLaw (p : Pulse) (x y : Plane A) :
    bracket f (pulse ideal p x) (pulse ideal p y) = squaredScale p.1 (bracket f x y) := by
  dsimp only [pulse]
  rw [axesPair]
  change inner f _ _ + inner f _ _ = _
  rw [conservation, conservation, scalePlus]
  exact congrArg (squaredScale p.1) (axesPair f p.2 x y)

private theorem programLaw (ps : List Pulse) (x y : Plane A) :
    bracket f (run ideal ps x) (run ideal ps y) = weight (exponent ps) (bracket f x y) := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    rw [run, run, ih, pulseLaw, weightStep]
    rfl

private theorem machinePrefix (ps qs : List Pulse) (x y : Plane A) :
    bracket f (run block (ps ++ qs) x) (run block (ps ++ qs) y) =
      weight (exponent qs) (weight (exponent ps) (bracket f x y)) := by
  rw [programAction, programAction, sequence, sequence, programLaw, programLaw]

end Pulse
end Eighth

namespace Eighth
open Rotation Sums Four

abbrev Index := Bool × Bool

-- The first coordinate is the low bit. A matrix stores its columns.
def basis (b : Bool) : Pair Four := bif b then (0,1) else (1,0)

def ket (j : Index) : Plane Four :=
  bif j.2 then ((0,0),basis j.1) else (basis j.1,(0,0))

def columns (ps : List Pulse) (j : Index) := run block ps (ket j)

def delta (i j : Index) : Four := bif (i.1 ^^ j.1) || (i.2 ^^ j.2) then 0 else 1

def dotFour (u v : Plane Four) : Four :=
  product (star u.1.1) v.1.1 + product (star u.1.2) v.1.2 +
  (product (star u.2.1) v.2.1 + product (star u.2.2) v.2.2)

private theorem dotFourExact (u v : Plane Four) : dotFour u v = bracket exactForm u v := by
  unfold dotFour
  rw [conjugateProduct, conjugateProduct, conjugateProduct, conjugateProduct]
  rfl

private theorem orthogonal (i j : Index) : bracket exactForm (ket i) (ket j) = delta i j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

-- The Gram matrix of the numerator has diagonal 4^h and no off-diagonal terms.
private theorem exactUnitary (ps : List Pulse) (i j : Index) :
    dotFour (columns ps i) (columns ps j) = weight (exponent ps) (delta i j) := by
  rw [dotFourExact, columns, columns, programAction, programAction, programLaw, orthogonal]

private theorem splitColumns (ps qs : List Pulse) (i j : Index) :
    dotFour (run block qs (columns ps i)) (run block qs (columns ps j)) =
      weight (exponent qs) (weight (exponent ps) (delta i j)) := by
  rw [dotFourExact, columns, columns, ← sequence, ← sequence, machinePrefix, orthogonal]

end Eighth

namespace Eighth
open Rotation Sums

def dagger : Gate → Gate
  | .h => .h
  | .s => .sd
  | .sd => .s
  | .x => .x
  | .y => .y
  | .z => .z
  | .t => .td
  | .td => .t
  | .cx => .cx
  | .cz => .cz

def undo (p : Pulse) : Pulse := (dagger p.1,p.2)

def reverseProgram : List Pulse → List Pulse
  | [] => []
  | p :: ps => reverseProgram ps ++ [undo p]

section
variable {A B : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]
  [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

omit [Zero B] [Neg B] [Sums B] in
private theorem shiftPhase (x y : A) : f.pair (turn x) y = f.pair x (back y) := by
  rw [← f.spin x (back y), forwardBack]

omit [Zero B] [Neg B] [Sums B] in
private theorem unshiftPhase (x y : A) : f.pair (back x) y = f.pair x (turn y) := by
  rw [← f.spin (back x) y, forwardBack]

private theorem shiftSign (x y : A) : f.pair (-x) y = f.pair x (-y) := by
  rw [weightNeg, mapOpposite (f.pair x) (f.second x)]

private theorem shiftI (x y : A) : f.pair (turn (turn x)) y = f.pair x (-turn (turn y)) := by
  rw [← f.spin, ← f.spin (turn (turn (turn x))), fourth,
    shiftSign]

private theorem shiftMinusI (x y : A) : f.pair (-turn (turn x)) y = f.pair x (turn (turn y)) := by
  rw [shiftSign, shiftI, turnNegative, turnNegative, opposite]

private theorem shiftBlock (g : Gate) (c : Bool) (x y : Pair A) :
    inner f (ideal g c x) y = inner f x (ideal (dagger g) c y) := by
  cases g with
  | h =>
    dsimp only [dagger, ideal, inner]
    rw [f.first, f.first, f.second, f.second, weightNeg, shiftRoot, shiftRoot, shiftRoot, shiftRoot,
        mapOpposite (f.pair x.2) (f.second x.2) (radical y.2), interchange]
  | s => exact congrArg (fun w => f.pair x.1 y.1 + w) (shiftI f x.2 y.2)
  | sd => exact congrArg (fun w => f.pair x.1 y.1 + w) (shiftMinusI f x.2 y.2)
  | x => exact comm _ _
  | y =>
    dsimp only [dagger, ideal, inner]
    rw [shiftMinusI, shiftI, comm]
  | z => exact congrArg (fun w => f.pair x.1 y.1 + w) (shiftSign f x.2 y.2)
  | t => exact congrArg (fun w => f.pair x.1 y.1 + w) (shiftPhase f x.2 y.2)
  | td => exact congrArg (fun w => f.pair x.1 y.1 + w) (unshiftPhase f x.2 y.2)
  | cx => cases c; rfl; exact comm _ _
  | cz =>
    cases c
    · rfl
    · exact congrArg (fun w => f.pair x.1 y.1 + w) (shiftSign f x.2 y.2)

omit [Zero A] [Sums A] in
private theorem shiftAxes (b : Bool) (x y : Plane A) :
    bracket f (axes b x) y = bracket f x (axes b y) := by
  rw [← axesPair f b x (axes b y), axesTwice]

private theorem shiftPulse (p : Pulse) (x y : Plane A) :
    bracket f (pulse block p x) y = bracket f x (pulse block (undo p) y) := by
  rw [pulseAction, pulseAction]
  dsimp only [pulse, undo]
  rw [shiftAxes, ← shiftAxes f p.2 x]
  dsimp only [bracket]
  rw [shiftBlock, shiftBlock]

private theorem adjointProgram (ps : List Pulse) (x y : Plane A) :
    bracket f (run block ps x) y = bracket f x (run block (reverseProgram ps) y) := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    rw [run, ih, shiftPulse, reverseProgram, sequence]
    rfl

end
end Eighth

namespace Eighth
open Rotation Sums Four

private theorem undoTwice (p : Pulse) : undo (undo p) = p := by
  rcases p with ⟨g,b⟩
  cases g <;> rfl

private theorem reverseLast (ps : List Pulse) (p : Pulse) :
    reverseProgram (ps ++ [p]) = undo p :: reverseProgram ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.cons_append, reverseProgram, ih, reverseProgram]
    rfl

private theorem reversedTwice (ps : List Pulse) :
    reverseProgram (reverseProgram ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [reverseProgram, reverseLast, undoTwice, ih]

private theorem exponentLast (ps : List Pulse) (p : Pulse) :
    exponent (ps ++ [p]) = degree p.1 + exponent ps := by
  induction ps with
  | nil => exact Nat.zero_add _
  | cons q qs ih =>
    rw [List.cons_append, exponent, ih, exponent, Nat.add_assoc]

private theorem reversedExponent (ps : List Pulse) :
    exponent (reverseProgram ps) = exponent ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have d : degree (undo p).1 = degree p.1 := by
      rcases p with ⟨g,b⟩
      cases g <;> rfl
    rw [reverseProgram, exponentLast, d, ih, Nat.add_comm, exponent]

def pick (i : Index) (v : Plane Four) : Four :=
  let u := bif i.2 then v.2 else v.1
  bif i.1 then u.2 else u.1

private theorem probeBasis (i : Index) (v : Plane Four) :
    bracket exactForm (ket i) v = pick i v := by
  have z (x : Four) : exactForm.pair 0 x = 0 := productZero x
  have o (x : Four) : exactForm.pair 1 x = x := unitGram x
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> dsimp only [ket, basis, bracket, inner, pick, cond] <;>
    rw [o, z, z, z]
  · rw [right, right, right]
  · rw [right, left, right]
  · rw [left, right, right]
  · rw [right, left, left]

private theorem leftInverse (ps : List Pulse) (x : Plane Four) (i : Index) :
    pick i (run block (reverseProgram ps) (run block ps x)) =
      weight (exponent ps) (pick i x) := by
  rw [← probeBasis, ← adjointProgram, programAction, programAction, programLaw, probeBasis]

private theorem rightInverse (ps : List Pulse) (x : Plane Four) (i : Index) :
    pick i (run block ps (run block (reverseProgram ps) x)) =
      weight (exponent ps) (pick i x) := by
  have e := leftInverse (reverseProgram ps) x i
  rw [reversedTwice, reversedExponent] at e
  exact e

private theorem reversedColumns (ps : List Pulse) (i j : Index) :
    dotFour (columns (reverseProgram ps) i) (columns (reverseProgram ps) j) =
      weight (exponent ps) (delta i j) := by
  rw [exactUnitary, reversedExponent]

private theorem inverseAfterPrefix (ps qs : List Pulse) (x : Plane Four) (i : Index) :
    pick i (run block (ps ++ qs ++ reverseProgram qs) x) =
      weight (exponent qs) (pick i (run ideal ps x)) := by
  rw [sequence, sequence, leftInverse, programAction]

end Eighth

/- The measurement record, tensor pairing and phase correction -/

namespace Eighth
open Rotation Sums

section
variable {A B : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

omit [Rotation A] in
private theorem minusZero : -(0 : A) = 0 := (inverseUnique 0 0 (right _)).symm

private theorem turnZero : turn (0 : A) = 0 := by
  have e := distribute (0 : A) 0
  rw [right] at e
  exact (recover _ (turn (0 : A))).symm.trans
    ((congrArg (fun y => y + -turn (0 : A)) e.symm).trans (cancel _))

private theorem radicalZero : radical (0 : A) = 0 := by
  rw [radical, back, turnZero, turnZero, turnZero, minusZero, right]

private theorem radicalNeg (x : A) : radical (-x) = -radical x := by
  rw [radical, radical, back, back, turnNegative, turnNegative, turnNegative, flipSum]

def place (b : Bool) (x : A) : Pair A := bif b then (0,x) else (x,0)
def readAt (b : Bool) (u : Pair A) := bif b then u.2 else u.1
def sign (b : Bool) (x : A) := bif b then -x else x

-- Each data coordinate carries a copy of the work wire. The local
-- value b can be the result of any Boolean predicate on that input.
def observed (m b : Bool) (x : A) :=
  readAt m (block .h false (place b x))

def erase (m fix reset b : Bool) (x : A) : Pair A :=
  let v := act (fromWord .cz fix b b) (observed m b x)
  block .cx reset (place m v)

private theorem measured (m b : Bool) (x : A) :
    observed m b x = sign (m && b) (radical x) := by
  rw [observed, blockAction]
  cases m <;> cases b <;> dsimp only [place, readAt, ideal, sign, Bool.and, cond] <;> rw [radicalZero]
  · exact right _
  · exact left _
  · rw [minusZero, right]
  · exact left _

omit [Sums A] in
private theorem diagonalFix (k b : Bool) (x : A) :
    act (fromWord .cz k b b) x = sign (k && b) x := by
  rw [decoded]
  cases k <;> cases b <;> rfl

private theorem resetWire (m r : Bool) (x : A) :
    block .cx r (place m x) = place (m ^^ r) x := by
  rw [blockAction]
  cases m <;> cases r <;> rfl

private theorem branchLaw (m k r b : Bool) (x : A) :
    erase m k r b x = place (m ^^ r) (sign ((m ^^ k) && b) (radical x)) := by
  dsimp only [erase]
  rw [resetWire, diagonalFix, measured]
  cases m <;> cases k <;> cases b <;> first | rfl | exact congrArg (place _) (opposite _)

private theorem cleanBranch (m : Bool) {X : Type} (f : X → Bool) (x : X → A) (i : X) :
    erase m m m (f i) (x i) = (radical (x i),0) := by
  rw [branchLaw]
  cases m <;> rfl

variable [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem zeroPair (x : A) : f.pair 0 x = 0 := by
  have e := f.first 0 0 x
  rw [right] at e
  exact (recover _ (f.pair 0 x)).symm.trans
    ((congrArg (fun y => y + -f.pair 0 x) e.symm).trans (cancel _))

private theorem branchPair (m b : Bool) (x y : A) :
    inner f (erase m m m b x) (erase m m m b y) = f.pair x y + f.pair x y := by
  have q (z : A) : erase m m m b z = (radical z,0) :=
    cleanBranch m (fun _ => b) (fun _ => z) b
  rw [q, q]
  dsimp only [inner]
  rw [zeroPair, right, weightRoot]

private theorem measurementComplete {X : Type} (predicate : X → Bool) (x y : X → A) (i : X) :
    let b := predicate i
    inner f (erase false false false b (x i)) (erase false false false b (y i)) +
    inner f (erase true true true b (x i)) (erase true true true b (y i)) =
      timesFour (f.pair (x i) (y i)) := by
  dsimp only
  rw [branchPair, branchPair]
  rfl

end
end Eighth

namespace Eighth
open Rotation Sums

section
variable {A B : Type}

instance [Zero A] : Zero (Pair A) := ⟨(0,0)⟩
instance [Add A] : Add (Pair A) := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
instance [Neg A] : Neg (Pair A) := ⟨fun x => (-x.1,-x.2)⟩

instance [Zero A] [Add A] [Neg A] [Sums A] : Sums (Pair A) where
  assoc x y z := Prod.ext (assoc x.1 y.1 z.1) (assoc x.2 y.2 z.2)
  comm x y := Prod.ext (comm x.1 y.1) (comm x.2 y.2)
  right x := Prod.ext (right x.1) (right x.2)
  cancel x := Prod.ext (cancel x.1) (cancel x.2)

variable [Add A] [Neg A] [Rotation A]

instance : Rotation (Pair A) where
  turn x := (turn x.1,turn x.2)
  distribute x y := Prod.ext (distribute x.1 y.1) (distribute x.2 y.2)
  fourth x := Prod.ext (fourth x.1) (fourth x.2)

variable [Zero B] [Add B] [Neg B] [Sums B]

def tensor (f : Form A B) : Form (Pair A) B where
  pair := inner f
  first x y z := by
    change f.pair (x.1 + y.1) z.1 + f.pair (x.2 + y.2) z.2 = _
    rw [f.first, f.first, interchange]
    rfl
  second x y z := by
    change f.pair x.1 (y.1+z.1) + f.pair x.2 (y.2+z.2) = _
    rw [f.second, f.second, interchange]
    rfl
  spin x y := by
    change f.pair (turn x.1) (turn y.1) + f.pair (turn x.2) (turn y.2) = _
    rw [f.spin, f.spin]
    rfl

end
end Eighth

namespace Eighth
open Rotation Sums

private theorem detectable (anc phase : Bool)
    (h : place anc (sign phase (radical (1 : Four))) = (radical 1,0)) :
    anc = false ∧ phase = false := by
  have eq := congrArg (fun p => p.1.b) h
  cases anc
  · cases phase
    · exact ⟨rfl,rfl⟩
    · change Int.negSucc 0 = Int.ofNat 1 at eq
      cases eq
  · change Int.ofNat 0 = Int.ofNat 1 at eq
    cases eq

private theorem xorOff (a b : Bool) (e : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> first | rfl | cases e

private theorem cleanIff (m k r b : Bool) :
    (∀ x : Four, erase m k r b x = (radical x,0)) ↔
      r = m ∧ (b = true → k = m) := by
  constructor
  · intro h
    have e := h 1
    rw [branchLaw] at e
    obtain ⟨anc, phase⟩ := detectable _ _ e
    refine ⟨xorOff m r anc, ?_⟩
    intro hb
    rw [hb] at phase
    apply xorOff
    cases m <;> cases k <;> first | rfl | cases phase
  · rintro ⟨rfl,hk⟩ x
    rw [branchLaw]
    cases b
    · cases k <;> cases r <;> rfl
    · rw [hk rfl]
      cases r <;> rfl

-- The two inputs 00 and 11 distinguish lost relative phase even when
-- the work wire was returned to zero.
private theorem omittedPhase (x y : Four) :
    (erase true false true (false && false) x, erase true false true (true && true) y) =
      ((radical x,0),(-radical y,0)) := by
  rw [branchLaw, branchLaw]
  rfl

private theorem andFeedbackIff (m k r : Bool) :
    (∀ (a b : Bool) (x : Four),
      block .cx r (place m (act (fromWord .cz k (a && b) (a && b))
        (observed m (a && b) x))) = (radical x,0)) ↔ k = m ∧ r = m := by
  constructor
  · intro h
    have t := (cleanIff m k r true).mp (h true true)
    exact ⟨t.2 rfl,t.1⟩
  · rintro ⟨rfl, e⟩ a b
    exact (cleanIff k k r (a && b)).mpr ⟨e,fun _ => rfl⟩

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

def projectAnd (m : Bool) (x : Plane A) : Plane A :=
  ((observed m false x.1.1, observed m false x.1.2),
    (observed m false x.2.1, observed m true x.2.2))

def correct (m : Bool) (x : Plane A) : Plane A :=
  bif m then pulse block (.cz,false) x else x

def expand (x : Plane A) : Plane A :=
  ((radical x.1.1, radical x.1.2), (radical x.2.1, radical x.2.2))

private theorem conditionalCZ (m : Bool) (x : Plane A) :
    correct m (projectAnd m x) = expand x := by
  unfold projectAnd
  rw [measured, measured, measured, measured]
  cases m
  · rfl
  · change pulse block (.cz,false) _ = _
    rw [pulseAction]
    dsimp only [pulse, axes, ideal, sign, expand, cond, Bool.and]
    rw [opposite]

private theorem uncomputeAnd (m : Bool) (x : Plane A) :
    block .cx m (place m (correct m (projectAnd m x))) = (expand x,0) := by
  rw [conditionalCZ, resetWire]
  cases m <;> rfl

end
end Eighth

/- Ordered Pauli products and signed Clifford evolution -/

namespace Eighth
open Rotation Sums

-- Ordered products in the Pauli group. Keeping the order records all
-- anticommutation signs. The two central letters denote -1 and i.
inductive Letter where
  | xt | zt | xc | zc | minus | imag

inductive Clifford where
  | h | s | sd | x | y | z | cx | cz

abbrev Step := Clifford × Bool
abbrev Row := List Letter

def gateOf : Clifford → Gate
  | .h => .h
  | .s => .s
  | .sd => .sd
  | .x => .x
  | .y => .y
  | .z => .z
  | .cx => .cx
  | .cz => .cz

def swapLetter : Letter → Letter
  | .xt => .xc
  | .zt => .zc
  | .xc => .xt
  | .zc => .zt
  | .minus => .minus
  | .imag => .imag

def image (g : Clifford) (l : Letter) : Row :=
  match l with
  | .minus => [.minus]
  | .imag => [.imag]
  | .xt =>
    match g with
    | .h => [.zt]
    | .s => [.imag,.xt,.zt]
    | .sd => [.minus,.imag,.xt,.zt]
    | .z | .y => [.minus,.xt]
    | .cz => [.zc,.xt]
    | .x | .cx => [.xt]
  | .zt =>
    match g with
    | .h => [.xt]
    | .x | .y => [.minus,.zt]
    | .cx => [.zc,.zt]
    | .z | .cz | .s | .sd => [.zt]
  | .xc =>
    match g with
    | .cx => [.xc,.xt]
    | .cz => [.xc,.zt]
    | .h | .s | .sd | .x | .y | .z => [.xc]
  | .zc => [.zc]

section
variable {A : Type} [Add A] [Neg A] [Rotation A]

def letter (l : Letter) (u : Plane A) : Plane A :=
  match l with
  | .xt => ((u.1.2,u.1.1),(u.2.2,u.2.1))
  | .zt => ((u.1.1,-u.1.2),(u.2.1,-u.2.2))
  | .xc => (u.2,u.1)
  | .zc => (u.1,-u.2)
  | .minus => -u
  | .imag => turn (turn u)

def action : Row → Plane A → Plane A
  | [], u => u
  | l :: ls, u => letter l (action ls u)

private theorem rowProduct (p q : Row) (x : Plane A) :
    action (p ++ q) x = action p (action q x) := by
  induction p with
  | nil => rfl
  | cons l ls ih => exact congrArg (letter l) ih

private theorem swapAction (p : Row) (u : Plane A) :
    axes true (action p u) = action (p.map swapLetter) (axes true u) := by
  have move (l : Letter) (x : Plane A) :
      axes true (letter l x) = letter (swapLetter l) (axes true x) := by cases l <;> rfl
  induction p with
  | nil => rfl
  | cons l ls ih => rw [action, move, ih]; rfl

end
end Eighth

namespace Eighth
open Rotation Sums

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]

private theorem radicalTurn (x : A) : radical (turn x) = turn (radical x) := by
  rw [radical, radical, distribute, forwardBack, backForward]

private theorem pairNeg {D : Type} [Neg D] (x : Pair D) : -x = (-x.1,-x.2) := rfl
private theorem pairTurn {D : Type} [Add D] [Neg D] [Rotation D] (x : Pair D) :
    turn x = (turn x.1, turn x.2) := rfl

private theorem hLetter (l : Letter) (u : Plane A) :
    pulse ideal (.h,false) (letter l u) = action (image .h l) (pulse ideal (.h,false) u) := by
  cases l <;> first | rfl |
    (dsimp only [pulse, letter, action, image, ideal, axes, cond]
     conv =>
       congr <;> simp only [pairNeg, pairTurn, radicalNeg, radicalTurn, distribute,
         turnNegative, comm, opposite, flipSum])

private theorem quarterLetter (b : Bool) (l : Letter) (u : Plane A) :
    let g : Clifford := bif b then .sd else .s
    pulse ideal (gateOf g,false) (letter l u) =
      action (image g l) (pulse ideal (gateOf g,false) u) := by
  cases b <;> cases l <;> first | rfl |
    (dsimp only [pulse, gateOf, letter, action, image, ideal, axes, cond]
     conv =>
       congr <;> simp only [pairNeg, pairTurn, turnNegative, fourth, opposite])

private theorem yLetter (l : Letter) (u : Plane A) :
    pulse ideal (.y,false) (letter l u) = action (image .y l) (pulse ideal (.y,false) u) := by
  cases l <;> first | rfl |
    (dsimp only [pulse, letter, action, image, ideal, axes, cond]
     conv =>
       congr <;> simp only [pairNeg, pairTurn, turnNegative, opposite])

private theorem letterLaw (g : Clifford) (l : Letter) (u : Plane A) :
    pulse ideal (gateOf g,false) (letter l u) =
      action (image g l) (pulse ideal (gateOf g,false) u) := by
  cases g with
  | h => exact hLetter l u
  | s => exact quarterLetter false l u
  | sd => exact quarterLetter true l u
  | y => exact yLetter l u
  | x | z | cx | cz =>
    cases l <;> first | rfl |
      (dsimp only [pulse, gateOf, letter, action, image, ideal, axes, cond]
       conv =>
         congr <;> simp only [pairNeg, pairTurn, turnNegative, opposite])

end
end Eighth

namespace Eighth
open Rotation Sums

def replaceRow (g : Clifford) : Row → Row
  | [] => []
  | l :: ls => image g l ++ replaceRow g ls

def update (s : Step) (r : Row) : Row :=
  bif s.2 then (replaceRow s.1 (r.map swapLetter)).map swapLetter else replaceRow s.1 r

def propagate : List Step → Row → Row
  | [], r => r
  | s :: ss, r => propagate ss (update s r)

def lower (s : Step) : Pulse := (gateOf s.1,s.2)

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]

private theorem replaceLaw (g : Clifford) (r : Row) (u : Plane A) :
    pulse ideal (gateOf g,false) (action r u) =
      action (replaceRow g r) (pulse ideal (gateOf g,false) u) := by
  induction r with
  | nil => rfl
  | cons l ls ih => rw [action, letterLaw, replaceRow, rowProduct, ih]

private theorem updateLaw (s : Step) (r : Row) (u : Plane A) :
    pulse block (lower s) (action r u) = action (update s r) (pulse block (lower s) u) := by
  rw [pulseAction, pulseAction]
  rcases s with ⟨g,b⟩
  cases b
  · exact replaceLaw g r u
  · change axes true (pulse ideal (gateOf g,false) (axes true (action r u))) = _
    rw [swapAction, replaceLaw, swapAction]
    rfl

private theorem tableauLaw (ss : List Step) (r : Row) (u : Plane A) :
    run block (ss.map lower) (action r u) =
      action (propagate ss r) (run block (ss.map lower) u) := by
  induction ss generalizing r u with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, run, updateLaw, ih]
    rfl

private theorem fixedRow (ss : List Step) (r : Row) (u : Plane A) (h : action r u = u) :
    action (propagate ss r) (run block (ss.map lower) u) = run block (ss.map lower) u := by
  rw [← tableauLaw, h]

private theorem signedY (u : Plane A) :
    action (update (.h,false) [.imag,.xt,.zt]) u = -action [.imag,.xt,.zt] u := by
  change turn (turn ((u.1.2,-u.1.1),(u.2.2,-u.2.1))) =
    -turn (turn ((-u.1.2,u.1.1),(-u.2.2,u.2.1)))
  rw [← turnNegative, ← turnNegative]
  have e : -((-u.1.2,u.1.1),(-u.2.2,u.2.1)) = ((u.1.2,-u.1.1),(u.2.2,-u.2.1)) :=
    Prod.ext (Prod.ext (opposite _) rfl) (Prod.ext (opposite _) rfl)
  rw [e]

end
end Eighth

/- Three-wire routing and the tensor product of independent gates -/

namespace Eighth
open Rotation Sums

-- From most to least significant, the coordinates are 2,1,0.
-- Routing sends the spectator to position 0. No wire is discarded.
abbrev Cube (A : Type) := Pair (Plane A)

inductive Wires where
  | low | outer | high

abbrev Routed := Wires × Pulse

section
variable {A B : Type}

def edge (x : Cube A) : Cube A := (axes true x.1, axes true x.2)
def route : Wires → Cube A → Cube A
  | .low, x => edge (axes true x)
  | .outer, x => edge x
  | .high, x => x

def restore : Wires → Cube A → Cube A
  | .low, x => axes true (edge x)
  | .outer, x => edge x
  | .high, x => x

private theorem restoreRoute (r : Wires) (x : Cube A) : restore r (route r x) = x := by cases r <;> rfl
private theorem routeRestore (r : Wires) (x : Cube A) : route r (restore r x) = x := by cases r <;> rfl

def routed (op : Local (Pair A)) (p : Routed) (x : Cube A) :=
  restore p.1 (pulse op p.2 (route p.1 x))

def evolve (op : Local (Pair A)) : List Routed → Cube A → Cube A
  | [], x => x
  | p :: ps, x => evolve op ps (routed op p x)

def power : List Routed → Nat
  | [] => 0
  | p :: ps => power ps + degree p.2.1

private theorem joinRuns (op : Local (Pair A)) (ps qs : List Routed) (x : Cube A) :
    evolve op (ps ++ qs) x = evolve op qs (evolve op ps x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih (routed op p x)

variable [Zero A] [Add A] [Neg A] [Sums A] [Rotation A]

private theorem threeAction (ps : List Routed) (x : Cube A) :
    evolve block ps x = evolve ideal ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [evolve, ih, evolve, routed, routed, pulseAction]

variable [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

omit [Zero A] [Sums A] in
private theorem routePair (r : Wires) (x y : Cube A) :
    bracket (tensor f) (route r x) (route r y) = bracket (tensor f) x y := by
  have swap (u v : Cube A) : bracket (tensor f) (edge u) (edge v) = bracket (tensor f) u v := by
    change bracket f (axes true u.1) (axes true v.1) + bracket f (axes true u.2) (axes true v.2) = _
    rw [axesPair, axesPair]
    rfl
  cases r
  · exact (swap _ _).trans (axesPair (tensor f) true x y)
  · exact swap _ _
  · rfl

private theorem routedLaw (p : Routed) (x y : Cube A) :
    bracket (tensor f) (routed ideal p x) (routed ideal p y) =
      squaredScale p.2.1 (bracket (tensor f) x y) := by
  rw [← routePair f p.1 (routed ideal p x), routed, routed, routeRestore, routeRestore,
      pulseLaw, routePair]

private theorem cubicLaw (ps : List Routed) (x y : Cube A) :
    bracket (tensor f) (evolve ideal ps x) (evolve ideal ps y) =
      weight (power ps) (bracket (tensor f) x y) := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    rw [evolve, evolve, ih, routedLaw, weightStep]
    rfl

end
end Eighth

namespace Eighth
open Rotation Sums

namespace Four

private theorem horner (x y : Four) :
    product x y = multiple x.a y + turn (multiple x.b y +
      turn (multiple x.c y + turn (multiple x.d y))) := by
  have h := congrArg (fun z => product z y) (normalForm x)
  rw [productPlus, productTurn, productPlus, productTurn, productPlus, productTurn,
      constantProduct, constantProduct, constantProduct, constantProduct] at h
  exact h.symm

end Four
end Eighth

namespace Eighth
open Rotation Sums

section
variable {A B : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]

-- Independent factors have fixed external controls. In particular H
-- acts on both wires by two applications of the same butterfly.
def kron (g factor : Gate) (c d : Bool) (x : Plane A) :=
  block g c (block factor d x.1,block factor d x.2)

private theorem doubleHadamard (x : Plane A) :
    kron .h .h false false x = run block [(.h,false),(.h,true)] x := by
  rw [kron, blockAction, blockAction, blockAction, programAction]
  rfl

variable [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem kronLaw (g factor : Gate) (c d : Bool) (x y : Plane A) :
    bracket f (kron g factor c d x) (kron g factor c d y) =
      squaredScale g (squaredScale factor (bracket f x y)) := by
  change inner (tensor f) (kron g factor c d x) (kron g factor c d y) = _
  rw [kron, kron, blockAction, blockAction, blockAction, blockAction, blockAction, blockAction,
      conservation]
  change squaredScale g (inner f _ _ + inner f _ _) = _
  rw [conservation, conservation, scalePlus]
  rfl

private theorem kronAdjoint (g factor : Gate) (c d : Bool) (x y : Plane A) :
    bracket f (kron g factor c d x) y =
      let u := block (dagger g) c y
      bracket f x (block (dagger factor) d u.1, block (dagger factor) d u.2) := by
  dsimp only [kron]
  rw [blockAction, blockAction, blockAction, blockAction, blockAction, blockAction]
  change inner (tensor f) (ideal g c _) y = _
  rw [shiftBlock]
  change inner f (ideal factor d x.1) _ + inner f (ideal factor d x.2) _ = _
  rw [shiftBlock, shiftBlock]
  rfl

private theorem hadamardProduct (x y : Plane A) :
    bracket f (run block [(.h,false),(.h,true)] x) (run block [(.h,false),(.h,true)] y) =
      timesFour (timesFour (bracket f x y)) := by
  rw [← doubleHadamard, ← doubleHadamard, kronLaw]
  rfl

end
end Eighth

/- The AND network, X-basis measurement and conditional feedback -/

namespace Eighth
open Rotation Sums

-- Seven T or inverse T gates. The final four commands act on the two
-- data wires and commute with the second work-wire Hadamard.
def workH : Routed := (.high,.h,true)

def phaseBody : List Routed :=
  [(.high,.cx,true),(.high,.td,true),(.outer,.cx,true),(.high,.t,true),
   (.high,.cx,true),(.high,.td,true),(.outer,.cx,true),(.low,.t,true),(.high,.t,true)]

def phaseTail : List Routed :=
  [(.low,.cx,true),(.low,.t,false),(.low,.td,true),(.low,.cx,true)]

def loadAnd : List Routed := workH :: (phaseBody ++ workH :: phaseTail)

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]

def beforeTail (x : Plane A) : Plane A :=
  (x.1,(turn x.2.1,back x.2.2))

def afterTail (x : Plane A) : Plane A :=
  (x.1,(back x.2.1,turn x.2.2))

def negateLast (x : Plane A) : Plane A :=
  (x.1,(x.2.1,-x.2.2))

private theorem phaseBodyAction (x y : Plane A) :
    evolve ideal phaseBody (x,y) = (beforeTail x, beforeTail (negateLast y)) := by
  have tp (u : Pair A) : turn u = (turn u.1, turn u.2) := rfl
  have bp (u : Pair A) : back u = (back u.1, back u.2) := rfl
  have neg (v : A) : back (-v) = turn (turn (turn v)) := by
    rw [back, turnNegative, turnNegative, turnNegative, opposite]
  dsimp only [phaseBody, evolve, routed, restore, route, edge, pulse, axes, ideal, cond,
    beforeTail, negateLast]
  conv =>
    lhs
    simp only [tp,bp,forwardBack,backForward]
  rw [neg]

private theorem phaseTailAction (x y : Plane A) :
    evolve ideal phaseTail (x,y) = (afterTail x, afterTail y) := by
  dsimp only [phaseTail, evolve, routed, restore, route, edge, pulse, axes, ideal, cond, afterTail]
  rw [backForward]
  rfl

end
end Eighth

namespace Eighth
open Rotation Sums

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]

omit [Zero A] [Sums A] in
private theorem onWork (x y : Plane A) : routed ideal workH (x,y) =
    (radical x + radical y,radical x + -radical y) := rfl

private theorem cancelTail (x : Plane A) : afterTail (beforeTail x) = x :=
  Prod.ext rfl (Prod.ext (backForward _) (forwardBack _))

private theorem tailSum (x y : Plane A) : afterTail (x+y) = afterTail x + afterTail y :=
  Prod.ext rfl (Prod.ext (backSum _ _) (distribute _ _))

private theorem tailRoot (x : Plane A) : afterTail (radical x) = radical (afterTail x) := by
  have inv (v : A) : back (radical v) = radical (back v) := by
    rw [radical, radical, backSum, backForward, forwardBack]
  exact Prod.ext rfl (Prod.ext (inv _) (radicalTurn _).symm)

private theorem middleAction (x y : Plane A) :
    evolve ideal (phaseBody ++ workH :: phaseTail) (x,y) =
      routed ideal workH (x,negateLast y) := by
  rw [joinRuns, phaseBodyAction, evolve, onWork, phaseTailAction, tailSum, tailSum,
    mapOpposite afterTail tailSum, tailRoot, tailRoot, cancelTail, cancelTail]
  rfl

-- Split data amplitudes across work-wire outcomes according to AND.
def loaded (x : Plane A) : Cube A :=
  ((x.1,(x.2.1,0)),((0,0),(0,x.2.2)))

private theorem workZero (x : Plane A) :
    routed ideal workH (x,0) = (radical x,radical x) := by
  rw [onWork, radicalZero, minusZero, right]

private theorem controlledPhase (x : Plane A) :
    radical (negateLast (radical x)) = negateLast (x+x) :=
  Prod.ext (radicalSquare x.1) (Prod.ext (radicalSquare x.2.1)
    ((radicalNeg _).trans (congrArg Neg.neg (radicalSquare x.2.2))))

omit [Rotation A] in
private theorem splitSigned (x : Plane A) : (x + negateLast x, x + -negateLast x) = loaded (x+x) :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl (cancel x.2.2)))
    (Prod.ext (cancel x.1) (Prod.ext (cancel x.2.1)
      (congrArg (fun y => x.2.2 + y) (opposite _))))

private theorem computeAnd (x : Plane A) : evolve block loadAnd (x,0) = loaded (timesFour x) := by
  rw [threeAction, loadAnd, evolve, workZero, middleAction, onWork, radicalSquare,
      controlledPhase, splitSigned]
  rfl

end
end Eighth

namespace Eighth
open Rotation Sums

def feedback (m : Bool) : List Routed :=
  bif m then [(.low,.cz,true),(.high,.x,true)] else []

section
variable {A B : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]

def project (m : Bool) (v : Cube A) : Cube A := place m (readAt m v)

def branch (m : Bool) (x : Plane A) :=
  evolve block (feedback m) (project m (routed block workH (evolve block loadAnd (x,0))))

private theorem workMeasurement (m : Bool) (x : Plane A) :
    project m (routed block workH (loaded x)) = place m (projectAnd m x) := by
  dsimp only [project, routed, pulse, projectAnd, observed]
  rw [blockAction, blockAction, blockAction, blockAction, blockAction, blockAction]
  cases m <;> rfl

private theorem feedbackAction (m : Bool) (x : Plane A) :
    evolve block (feedback m) (place m x) = block .cx m (place m (correct m x)) := by
  rw [threeAction, blockAction]
  cases m
  · rfl
  · dsimp only [correct, cond]
    rw [pulseAction]
    change ((x.1,(x.2.1,-x.2.2)),((0,0),(0,-(0 : A)))) = _
    rw [minusZero]
    rfl

private theorem branchValue (m : Bool) (x : Plane A) :
    branch m x = (radical (timesFour x),0) := by
  rw [branch, computeAnd, workMeasurement, feedbackAction, uncomputeAnd]
  rfl

variable [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

omit [Zero A] [Sums A] [Zero B] [Neg B] [Sums B] in
private theorem weightFour (x y : A) : f.pair (timesFour x) (timesFour y) = weight 2 (f.pair x y) := by
  have dbl (v w : A) : f.pair (v+v) (w+w) = timesFour (f.pair v w) := by
    rw [f.first, f.second]
    rfl
  rw [timesFour, timesFour, dbl, dbl]
  rfl

private theorem measuredMass (m : Bool) (x y : Plane A) :
    inner (tensor (tensor f)) (branch m x) (branch m y) =
      let u := weight 2 (bracket f x y)
      u + u := by
  rw [branchValue, branchValue]
  dsimp only [inner]
  rw [zeroPair, right, weightRoot, weightFour]
  rfl

private theorem completeAnd (x y : Plane A) :
    inner (tensor (tensor f)) (branch false x) (branch false y) +
    inner (tensor (tensor f)) (branch true x) (branch true y) =
      weight (power (loadAnd ++ [workH])) (bracket f x y) := by
  rw [measuredMass, measuredMass]
  rfl

end
end Eighth

/- Raw word streams, three-wire matrices and boundary cases -/

namespace Eighth

-- Packets carry a raw opcode and an orientation word. On a correct
-- packet every matrix entry uses the original opcode, including 0.
abbrev Packet := UInt64 × UInt64

def dispatch (op : UInt64) : Gate :=
  if op < 1 then .h else if op < 2 then .s else if op < 3 then .sd
  else if op < 4 then .x else if op < 5 then .y else if op < 6 then .z
  else if op < 7 then .t else if op < 8 then .td else if op < 9 then .cx else .cz

def layout (p : Packet) : Pulse := (dispatch p.1,sense p.2)

def accepted : List Packet → Prop
  | [] => True
  | p :: ps => p.1.toNat < 10 ∧ accepted ps

private theorem dispatchOpcode (g : Gate) : dispatch (opcode g) = g := by cases g <;> rfl

private theorem validOpcode (op : UInt64) (h : op.toNat < 10) : opcode (dispatch op) = op := by
  obtain ⟨g,e⟩ := alphabet op.toNat h
  have v := UInt64.toNat_inj.mp e
  rw [← v, dispatchOpcode]

private theorem readsValid (op c r j : UInt64) :
    entryWord op c r j < 0x0003000000000000 ↔ op.toNat < 10 := by
  rcases allWords op c r j with ⟨large, e⟩ | ⟨g,e,lt,_⟩
  · rw [e]
    constructor
    · intro bad
      exact False.elim ((by decide : ¬(0x0003000000000000 : UInt64) < 0x0003000000000000) bad)
    · intro bad
      exact False.elim (Nat.not_lt_of_ge large bad)
  · constructor
    · intro _
      rw [e]
      cases g <;> decide
    · exact fun _ => lt

section
variable {A : Type} [Zero A] [Add A] [Neg A] [Rotation A]

def packetStep (p : Packet) (x : Plane A) : Plane A :=
  let v := axes (sense p.2) x
  let row := fun c (u : Pair A) r =>
    act (readTag (entryWord p.1 (bit c) (bit r) 0)) u.1 +
    act (readTag (entryWord p.1 (bit c) (bit r) 1)) u.2
  axes (sense p.2) ((row false v.1 false,row false v.1 true),(row true v.2 false,row true v.2 true))

def stream : List Packet → Plane A → Option (Plane A)
  | [], x => some x
  | p :: ps, x =>
    if entryWord p.1 0 0 0 < 0x0003000000000000 then stream ps (packetStep p x) else none

private theorem rawStep (p : Packet) (x : Plane A) (ok : p.1.toNat < 10) :
    packetStep p x = pulse block (layout p) x := by
  rcases p with ⟨op,b⟩
  obtain ⟨g,e⟩ := alphabet op.toNat ok
  have v := UInt64.toNat_inj.mp e
  rw [← v, layout]
  dsimp only
  rw [dispatchOpcode]
  rfl

variable [Sums A]

private theorem acceptedStream (ps : List Packet) (x : Plane A) (ok : accepted ps) :
    stream ps x = some (run ideal (ps.map layout) x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [stream, ite_eq_left ((readsValid _ _ _ _).mpr ok.1), rawStep p x ok.1,
        pulseAction, ih _ ok.2]
    rfl

omit [Sums A] in
private theorem rejectedStream (ps : List Packet) (x : Plane A) (bad : ¬accepted ps) :
    stream ps x = none := by
  induction ps generalizing x with
  | nil => exact False.elim (bad trivial)
  | cons p ps ih =>
    rw [stream]
    split
    · next e => exact ih _ (fun h => bad ⟨(readsValid _ _ _ _).mp e,h⟩)
    · rfl

private theorem splitStream (ps : List Packet) (x : Plane A) :
    (accepted ps ∧ stream ps x = some (run ideal (ps.map layout) x)) ∨
    (¬accepted ps ∧ stream ps x = none) := by
  have d (ws : List Packet) : accepted ws ∨ ¬accepted ws := by
    induction ws with
    | nil => exact Or.inl trivial
    | cons p rest ih =>
      rcases Nat.lt_or_ge p.1.toNat 10 with h | h
      · cases ih with
        | inl a => exact Or.inl ⟨h,a⟩
        | inr b => exact Or.inr (fun q => b q.2)
      · exact Or.inr (fun q => Nat.not_lt_of_ge h q.1)
  exact (d ps).elim (fun h => Or.inl ⟨h,acceptedStream ps x h⟩)
    (fun h => Or.inr ⟨h,rejectedStream ps x h⟩)

end
end Eighth

namespace Eighth
open Rotation Sums Four

abbrev Address := Index × Bool

def ket3 (i : Address) := place i.2 (ket i.1)
def columns3 (ps : List Routed) (i : Address) := evolve block ps (ket3 i)
def delta3 (i j : Address) : Four := bif i.2 ^^ j.2 then 0 else delta i.1 j.1

def dotEight (x y : Cube Four) := dotFour x.1 y.1 + dotFour x.2 y.2

private theorem dotEightExact (x y : Cube Four) :
    dotEight x y = bracket (tensor exactForm) x y := by
  rw [dotEight, dotFourExact, dotFourExact]
  rfl

private theorem orthogonal3 (i j : Address) :
    bracket (tensor exactForm) (ket3 i) (ket3 j) = delta3 i j := by
  let f := tensor (tensor exactForm)
  have z (x : Plane Four) : f.pair x 0 = 0 := by
    have e := f.second x 0 0
    rw [right] at e
    exact (recover _ (f.pair x 0)).symm.trans
      ((congrArg (fun y => y + -f.pair x 0) e.symm).trans (cancel _))
  have o (a b : Index) : f.pair (ket a) (ket b) = delta a b := orthogonal a b
  change inner f (ket3 i) (ket3 j) = _
  rcases i with ⟨a,c⟩
  rcases j with ⟨b,d⟩
  cases c <;> cases d <;> dsimp only [ket3, place, delta3, inner, cond, Bool.xor]
  · rw [o, z, right]; rfl
  · rw [z, zeroPair, right]; rfl
  · rw [z, zeroPair, right]; rfl
  · rw [z, o, left]; rfl

private theorem exactCubic (ps : List Routed) (i j : Address) :
    dotEight (columns3 ps i) (columns3 ps j) = weight (power ps) (delta3 i j) := by
  rw [dotEightExact, columns3, columns3, threeAction, threeAction, cubicLaw, orthogonal3]

section
variable {A B : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]
  [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B)

private theorem splitCubic (ps qs : List Routed) (x y : Cube A) :
    bracket (tensor f) (evolve block (ps ++ qs) x) (evolve block (ps ++ qs) y) =
      weight (power qs) (weight (power ps) (bracket (tensor f) x y)) := by
  rw [threeAction, threeAction, joinRuns, joinRuns, cubicLaw, cubicLaw]

private theorem routeAdjoint (r : Wires) (p : Pulse) (x y : Cube A) :
    bracket (tensor f) (routed block (r,p) x) y =
      bracket (tensor f) x (routed block (r,undo p) y) := by
  rw [← routePair f r (routed block (r,p) x), ← routePair f r x]
  dsimp only [routed]
  rw [routeRestore, routeRestore, shiftPulse]

end
end Eighth

namespace Eighth
open Rotation Sums

private theorem conditionalSign (m k : Bool) (x : Plane Four) :
    correct k (projectAnd m x) =
      ((radical x.1.1,radical x.1.2),(radical x.2.1,sign (m ^^ k) (radical x.2.2))) := by
  unfold projectAnd
  rw [measured, measured, measured, measured]
  cases k
  · cases m <;> rfl
  · dsimp only [correct, cond]
    rw [pulseAction]
    cases m
    · rfl
    · dsimp only [pulse, axes, ideal, sign, cond, Bool.and]
      rw [opposite]
      rfl

private theorem correctionIff (m k r : Bool) :
    (∀ x : Plane Four, block .cx r (place m (correct k (projectAnd m x))) = (expand x,0)) ↔
      k = m ∧ r = m := by
  constructor
  · intro h
    let x : Plane Four := ((0,0),(0,1))
    have e := h x
    rw [resetWire, conditionalSign] at e
    have d := congrArg (fun y => (y.1.2.2,y.2.2.2)) e
    have projectLast (b : Bool) (v : Plane Four) :
        ((place b v).1.2.2,(place b v).2.2.2) = place b v.2.2 := by cases b <;> rfl
    dsimp only at d
    rw [projectLast] at d
    obtain ⟨anc,phase⟩ := detectable (m ^^ r) (m ^^ k) d
    exact ⟨xorOff m k phase,xorOff m r anc⟩
  · rintro ⟨e,q⟩ x
    rw [e,q]
    exact uncomputeAnd m x

end Eighth

/- Main results -/

namespace Eighth
open Rotation Sums Four

-- M1. Adjoint and norm laws use the same additive rotation module.
-- The output of its correlation can live in a different group.
theorem M1 {A B : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]
    [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B) :
    (∀ x : A, turn (turn (turn (turn x))) = -x ∧
      turn (back x) = x ∧ back (turn x) = x ∧
      radical x = turn x + -turn (turn (turn x)) ∧ radical (radical x) = x+x) ∧
    (∀ x y : A, f.pair (turn x) y = f.pair x (back y) ∧
      f.pair (back x) y = f.pair x (turn y) ∧
      f.pair (turn (turn x)) y = f.pair x (-turn (turn y)) ∧
      f.pair (radical x) y = f.pair x (radical y) ∧
      f.pair (radical x) (radical y) = f.pair x y + f.pair x y) ∧
    (∀ a b c d : A, f.pair (a+b) (c+d) + f.pair (a + -b) (c + -d) =
      (f.pair a c + f.pair b d) + (f.pair a c + f.pair b d)) ∧
    (∀ (g : Gate) (c : Bool) (x y : Pair A),
      inner f (ideal g c x) y =
        f.pair x.1 (ideal (dagger g) c y).1 + f.pair x.2 (ideal (dagger g) c y).2 ∧
      inner f (ideal g c x) (ideal g c y) = squaredScale g (inner f x y)) ∧
    (∀ x y : Pair A,
      -x = (-x.1,-x.2) ∧ turn x = (turn x.1,turn x.2) ∧
      (tensor f).pair (turn x) (turn y) = f.pair x.1 y.1 + f.pair x.2 y.2 ∧
      (tensor f).pair (radical x) (radical y) = inner f x y + inner f x y) ∧
    (∀ (g k : Gate) (c d : Bool) (x y : Plane A),
      bracket f (kron g k c d x) (kron g k c d y) =
        squaredScale g (squaredScale k (bracket f x y)) ∧
      bracket f (kron g k c d x) y =
        let u := block (dagger g) c y
        bracket f x (block (dagger k) d u.1,block (dagger k) d u.2)) ∧
    (∀ x y : Plane A,
      bracket f (run block [(.h,false),(.h,true)] x) (run block [(.h,false),(.h,true)] y) =
        timesFour (timesFour (bracket f x y))) :=
  ⟨fun x => ⟨fourth x,forwardBack x,backForward x,rfl,radicalSquare x⟩,
   fun x y => ⟨shiftPhase f x y,unshiftPhase f x y,shiftI f x y,shiftRoot f x y,weightRoot f x y⟩,
   butterfly f, fun g c x y => ⟨shiftBlock f g c x y,conservation f g c x y⟩,
   fun x y => ⟨pairNeg x,pairTurn x,(tensor f).spin x y,weightRoot (tensor f) x y⟩,
   fun g k c d x y => ⟨kronLaw f g k c d x y,kronAdjoint f g k c d x y⟩,hadamardProduct f⟩

-- M2. A bit is computed before measuring. The exact restoring condition
-- includes the constant-false case, in which no phase fix is observable.
theorem M2 (m k r : Bool) :
    (∀ (b : Bool) (x : Four),
      observed m b x = (bif m && b then -radical x else radical x) ∧
      erase m k r b x = place (m ^^ r) (sign ((m ^^ k) && b) (radical x))) ∧
    (∀ b : Bool, (∀ x : Four, erase m k r b x = (radical x,0)) ↔
      r = m ∧ (b = true → k = m)) ∧
    ((∀ (a b : Bool) (x : Four),
      block .cx r (place m (act (fromWord .cz k (a && b) (a && b))
        (observed m (a && b) x))) = (radical x,0)) ↔ k = m ∧ r = m) ∧
    (∀ x : Plane Four, correct k (projectAnd m x) =
      ((radical x.1.1,radical x.1.2),(radical x.2.1,sign (m ^^ k) (radical x.2.2)))) ∧
    ((∀ x : Plane Four,
      block .cx r (place m (correct k (projectAnd m x))) = (expand x,0)) ↔ k = m ∧ r = m) ∧
    (∀ x y : Four,
      (erase true false true (false && false) x, erase true false true (true && true) y) =
        ((radical x,0),(-radical y,0))) ∧
    (∀ (X : Type) (predicate : X → Bool) (x : X → Four) (i : X),
      erase m m m (predicate i) (x i) = (radical (x i),0)) ∧
    (∀ (X : Type) (predicate : X → Bool) (x y : X → Four) (i : X),
      let b := predicate i
      inner exactForm (erase false false false b (x i)) (erase false false false b (y i)) +
      inner exactForm (erase true true true b (x i)) (erase true true true b (y i)) =
        timesFour (product (star (x i)) (y i))) := by
  refine ⟨fun b x => ⟨measured m b x,branchLaw m k r b x⟩,
    cleanIff m k r,andFeedbackIff m k r,conditionalSign m k,correctionIff m k r,omittedPhase,
    fun _ => cleanBranch m,?_⟩
  intro X p x y i
  rw [conjugateProduct]
  exact measurementComplete exactForm p x y i

-- M3. Every initial pair of amplitudes, every cut and either wire order.
theorem M3 {A : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A] :
    (∀ (b : Bool) (x : Plane A), axes b (axes b x) = x) ∧
    (∀ (r : Wires) (u v : Plane A),
      restore r (route r (u,v)) = (u,v) ∧ route r (restore r (u,v)) = (u,v) ∧
      ∀ p : Pulse, route r (routed block (r,p) (u,v)) = pulse ideal p (route r (u,v))) ∧
    (∀ (ps qs : List Pulse) (x : Plane A),
      run block (ps ++ qs) x = run block qs (run block ps x) ∧
      run block (ps ++ qs) x = run ideal qs (run ideal ps x) ∧
      reverseProgram (reverseProgram ps) = ps ∧
      exponent (reverseProgram ps) = exponent ps) ∧
    (∀ (ps qs : List Routed) (x : Cube A),
      evolve block (ps ++ qs) x = evolve block qs (evolve block ps x) ∧
      evolve block (ps ++ qs) x = evolve ideal qs (evolve ideal ps x)) ∧
    (∀ (ss : List Step) (r : Row) (x : Plane A),
      run block (ss.map lower) (action r x) =
        action (propagate ss r) (run block (ss.map lower) x)) ∧
    (∀ (ss : List Step) (r s : Row) (x : Plane A),
      run block (ss.map lower) (action (r ++ s) x) =
        action (propagate ss r) (action (propagate ss s) (run block (ss.map lower) x)) ∧
      (action r x = x →
        action (propagate ss r) (run block (ss.map lower) x) = run block (ss.map lower) x)) ∧
    (∀ x : Plane A, action (update (.h,false) [.imag,.xt,.zt]) x =
      -action [.imag,.xt,.zt] x) := by
  refine ⟨axesTwice,?_,?_,?_,tableauLaw,?_,signedY⟩
  · intro r u v
    refine ⟨restoreRoute r _,routeRestore r _,fun p => ?_⟩
    dsimp only [routed]
    rw [routeRestore, pulseAction]
  · intro ps qs x
    exact ⟨sequence _ _ _ _,(programAction _ _).trans (sequence _ _ _ _),
      reversedTwice ps,reversedExponent ps⟩
  · intro ps qs x
    exact ⟨joinRuns _ _ _ _,(threeAction _ _).trans (joinRuns _ _ _ _)⟩
  · intro ss r s x
    exact ⟨by rw [rowProduct, tableauLaw, tableauLaw],fixedRow ss r x⟩

end Eighth

namespace Eighth
open Rotation Sums Four

private theorem scalarProbe (x : Four) : dot x 1 = x.a := by
  rw [dotComm]
  exact congrArg Four.a (unitGram x)

private theorem starProbe (x : Four) : exactForm.pair x 1 = star x :=
  components (scalarProbe x) (scalarProbe (turn x)) (scalarProbe (turn (turn x)))
    (scalarProbe (turn (turn (turn x))))

private theorem vanishing (x : Four) : exactForm.pair x 0 = 0 := by
  have e := exactForm.second x 0 0
  rw [right] at e
  exact (recover _ (exactForm.pair x 0)).symm.trans
    ((congrArg (fun y => y + -exactForm.pair x 0) e.symm).trans (cancel _))

private theorem rowRead (v : Plane Four) (j : Index) :
    bracket exactForm v (ket j) = star (pick j v) := by
  rcases j with ⟨a,b⟩
  cases a <;> cases b <;> dsimp only [ket, basis, bracket, inner, pick, cond] <;>
    rw [starProbe, vanishing, vanishing, vanishing]
  · rw [right, right, right]
  · rw [right, left, right]
  · rw [left, right, right]
  · rw [right, left, left]

private theorem adjointEntry (ps : List Pulse) (i j : Index) :
    pick i (columns (reverseProgram ps) j) = star (pick j (columns ps i)) := by
  rw [← probeBasis, columns, ← adjointProgram, rowRead]
  rfl

end Eighth

namespace Eighth
open Rotation Sums Four

-- M4. The integer numerator of a column and the row obtained from its
-- adjoint have a common power-of-two denominator throughout the program.
theorem M4 (ps : List Pulse) (ts : List Routed) :
    (∀ x y : Four,
      product (star x) y = ⟨dot x y,dot (turn x) y,
        dot (turn (turn x)) y,dot (turn (turn (turn x))) y⟩ ∧
      product x y = multiple x.a y + turn (multiple x.b y +
        turn (multiple x.c y + turn (multiple x.d y)))) ∧
    (∀ x y : Plane Four,
      dotFour (run ideal ps x) (run ideal ps y) = weight (exponent ps) (dotFour x y) ∧
      dotFour (run block ps x) y = dotFour x (run block (reverseProgram ps) y)) ∧
    (∀ i j : Index,
      dotFour (columns ps i) (columns ps j) = weight (exponent ps) (delta i j) ∧
      dotFour (columns (reverseProgram ps) i) (columns (reverseProgram ps) j) =
        weight (exponent ps) (delta i j)) ∧
    (∀ (x : Plane Four) (i : Index),
      pick i (run block (reverseProgram ps) (run block ps x)) =
        weight (exponent ps) (pick i x) ∧
      pick i (run block ps (run block (reverseProgram ps) x)) =
        weight (exponent ps) (pick i x)) ∧
    (∀ x y : Cube Four,
      dotEight (evolve ideal ts x) (evolve ideal ts y) =
        weight (power ts) (dotEight x y) ∧
      ∀ (r : Wires) (p : Pulse),
        dotEight (routed block (r,p) x) y = dotEight x (routed block (r,undo p) y)) ∧
    (∀ i j : Address, dotEight (columns3 ts i) (columns3 ts j) =
      weight (power ts) (delta3 i j)) ∧
    (∀ i j : Index,
      pick i (columns (reverseProgram ps) j) = star (pick j (columns ps i)) ∧
      let a := columns ps i
      let b := columns ps j
      product (star a.1.1) b.1.1 + product (star a.1.2) b.1.2 +
        (product (star a.2.1) b.2.1 + product (star a.2.2) b.2.2) =
          weight (exponent ps) (bif (i.1 ^^ j.1) || (i.2 ^^ j.2) then 0 else 1)) ∧
    (∀ (i j : Address) (tail : List Routed),
      let a := evolve block tail (columns3 ts i)
      let b := evolve block tail (columns3 ts j)
      dotFour a.1 b.1 + dotFour a.2 b.2 =
        weight (power tail) (weight (power ts) (bif i.2 ^^ j.2 then 0 else delta i.1 j.1))) := by
  refine ⟨fun x y => ⟨conjugateProduct x y,horner x y⟩,?_,
    fun i j => ⟨exactUnitary ps i j,reversedColumns ps i j⟩,
    fun x i => ⟨leftInverse ps x i,rightInverse ps x i⟩,?_,exactCubic ts,
    fun i j => ⟨adjointEntry ps i j,exactUnitary ps i j⟩,?_⟩
  · intro x y
    rw [dotFourExact, dotFourExact, dotFourExact, dotFourExact]
    exact ⟨programLaw _ _ _ _,adjointProgram _ _ _ _⟩
  · intro x y
    refine ⟨?_,fun r p => ?_⟩
    · rw [dotEightExact, dotEightExact, cubicLaw]
    · rw [dotEightExact, dotEightExact, routeAdjoint]

  · intro i j tail
    change dotEight (evolve block tail (columns3 ts i)) (evolve block tail (columns3 ts j)) =
      weight (power tail) (weight (power ts) (delta3 i j))
    rw [dotEightExact, columns3, columns3, ← joinRuns, ← joinRuns, splitCubic, orthogonal3]

-- M5. This is the whole scalar operation, including the reserved result.
-- Equality to the immediate-literal expression is definitional. Each
-- valid read also denotes the corresponding exact matrix-vector product.
theorem M5 (op c r j : UInt64) :
    (entryWord op c r j =
      let u : UInt64 := if c < 1 then 0 else 1
      let i : UInt64 := if r < 1 then 0 else 1
      let l : UInt64 := if j < 1 then 0 else 1
      let flip := i + l + 0xfffffffffffffffe * (i * l)
      let same := 1 + 0xffffffffffffffff * flip
      let sign := 1 + 0xfffffffffffffffe * l
      let bias : UInt64 := 0x0001000100010001
      if op < 1 then bias + 0xffff000000010000 * (1 + 0xfffffffffffffffe * (i * l))
      else if op < 2 then bias + same * (1 + 0x00000000ffffffff * l)
      else if op < 3 then bias + same * (1 + 0xfffffffeffffffff * l)
      else if op < 4 then bias + flip
      else if op < 5 then bias + 0xffffffff00000000 * (flip * (0xffffffffffffffff + l + l))
      else if op < 6 then bias + same * sign
      else if op < 7 then bias + same * (1 + 0x000000000000ffff * l)
      else if op < 8 then bias + same * (1 + 0xfffeffffffffffff * l)
      else if op < 9 then bias + same + u * (flip + 0xffffffffffffffff * same)
      else if op < 10 then bias + same * (1 + 0xfffffffffffffffe * (u * l))
      else 0x0003000000000000) ∧
    (∀ g : Gate, entryWord (opcode g) c r j = tag (coefficient g (sense c) (sense r) (sense j))) ∧
    (∀ (g : Gate) (v : Four),
      let a := act (coefficient g (sense c) (sense r) (sense j)) (1 : Four)
      let w := entryWord (opcode g) c r j
      w.toNat = digit a.a + 65536 * (digit a.b + 65536 * (digit a.c + 65536 * digit a.d)) ∧
      (digit a.a ≤ 2 ∧ Int.ofNat (digit a.a) = a.a + 1) ∧
      (digit a.b ≤ 2 ∧ Int.ofNat (digit a.b) = a.b + 1) ∧
      (digit a.c ≤ 2 ∧ Int.ofNat (digit a.c) = a.c + 1) ∧
      (digit a.d ≤ 2 ∧ Int.ofNat (digit a.d) = a.d + 1) ∧
      act (readTag w) v = product a v) ∧
    (∀ (g : Gate) (b : Bool) (x y : Four),
      let a := fun i l => act (readTag (entryWord (opcode g) (bit b) (bit i) (bit l))) (1 : Four)
      (product (a false false) x + product (a false true) y,
       product (a true false) x + product (a true true) y) = ideal g b (x,y)) := by
  refine ⟨rfl,fun g => normalizedWord g c r j,?_,checkedBlock⟩
  intro g v
  obtain ⟨e,⟨a,b,t,d⟩,h⟩ := machineEntry g c r j v
  exact ⟨e,a,b,t,d,h⟩

-- M6. All 64-bit arguments, all finite streams, and the empty stream.
-- A malformed opcode is never silently treated as a zero matrix.
theorem M6 (ps : List Packet) :
    (∀ op c r j : UInt64, (10 ≤ op.toNat ∧ entryWord op c r j = 0x0003000000000000) ∨
      (∃ g, op = opcode g ∧ entryWord op c r j < 0x0003000000000000 ∧
        readTag (entryWord op c r j) = coefficient g (sense c) (sense r) (sense j))) ∧
    (∀ p : Packet,
      (∀ c r j, entryWord p.1 c r j < 0x0003000000000000 ↔ p.1.toNat < 10) ∧
      (p.1.toNat < 10 → opcode (layout p).1 = p.1 ∧
        ∀ x : Plane Four, packetStep p x = pulse ideal (dispatch p.1,sense p.2) x)) ∧
    (∀ x : Plane Four,
      (accepted ps ∧ stream ps x = some (run ideal (ps.map layout) x)) ∨
      (¬accepted ps ∧ stream ps x = none)) ∧
    (∀ x y : Plane Four,
      stream ps x = some y ↔ accepted ps ∧ y = run block (ps.map layout) x) ∧
    (∀ (tail : List Packet) (x : Plane Four), accepted ps →
      stream (ps ++ tail) x = stream tail (run ideal (ps.map layout) x)) ∧
    (∀ x : Plane Four, stream ps x = none ↔ ¬accepted ps) ∧
    (∀ (bad : Packet) (tail : List Packet) (x : Plane Four),
      10 ≤ bad.1.toNat → stream (ps ++ bad :: tail) x = none) ∧
    (∀ (p : Packet) (x : Plane Four), p.1.toNat < 10 →
      stream (p :: ps) x =
        let u := axes (sense p.2) x
        stream ps (axes (sense p.2)
          (ideal (dispatch p.1) false u.1, ideal (dispatch p.1) true u.2))) := by
  refine ⟨allWords,?_,splitStream ps,?_,?_,?_,?_,?_⟩
  · intro p
    refine ⟨readsValid p.1,fun h => ⟨validOpcode p.1 h,fun x => ?_⟩⟩
    exact (rawStep p x h).trans (pulseAction _ _)
  · intro x y
    constructor
    · intro e
      rcases splitStream ps x with ⟨a,b⟩ | ⟨_,b⟩
      · rw [programAction]
        exact ⟨a,Option.some.inj (e.symm.trans b)⟩
      · rw [b] at e
        cases e
    · rintro ⟨ok,rfl⟩
      rw [programAction]
      exact acceptedStream ps x ok
  · intro tail x
    induction ps generalizing x with
    | nil => exact fun _ => rfl
    | cons p ps ih =>
      intro ok
      rw [List.cons_append, stream, ite_eq_left ((readsValid _ _ _ _).mpr ok.1),
          rawStep p x ok.1, pulseAction]
      exact ih _ ok.2

  · intro x
    refine ⟨?_,rejectedStream ps x⟩
    intro h ok
    rw [acceptedStream ps x ok] at h
    cases h
  · intro bad tail x h
    apply rejectedStream
    induction ps with
    | nil => exact fun ok => Nat.not_lt_of_ge h ok.1
    | cons p ps ih => exact fun ok => ih ok.2
  · intro p x ok
    rw [stream, ite_eq_left ((readsValid _ _ _ _).mpr ok), rawStep p x ok, pulseAction]
    rfl

private theorem streamEnd (ps : List Packet) :
    (∀ x y u v : Plane Four, stream ps x = some u → stream ps y = some v →
      (∀ m : Bool, branch m u =
        (radical (timesFour (run ideal (ps.map layout) x)),0)) ∧
      inner (tensor (tensor exactForm)) (branch false u) (branch false v) +
      inner (tensor (tensor exactForm)) (branch true u) (branch true v) =
        weight (power (loadAnd ++ [workH])) (weight (exponent (ps.map layout)) (dotFour x y)) ∧
      (∀ (steps : List Step) (r : Row), action r u = u →
        action (propagate steps r) (run block (steps.map lower) u) =
          run ideal (steps.map lower) (run ideal (ps.map layout) x))) := by
    intro x y u v hx hy
    have read := (M6 ps).2.2.2.1
    obtain ⟨_,rfl⟩ := (read _ _).mp hx
    obtain ⟨_,rfl⟩ := (read _ _).mp hy
    refine ⟨fun m => ?_,?_,?_⟩
    · rw [branchValue, programAction]
    · rw [completeAnd, ← dotFourExact, programAction, programAction, ((M4 _ []).2.1 _ _).1]
    · intro steps r initial
      rw [fixedRow steps r _ initial, programAction, programAction]

-- M7. Apply physical conservation to successful reads of the raw packets.
-- The stopped case is simultaneous for the two input columns.
theorem M7 (ps : List Packet) (qs : List Pulse) (ts us : List Routed) :
    (∀ x y : Plane Four,
      (¬accepted ps ∧ stream ps x = none ∧ stream ps y = none) ∨
      (∃ u v, stream ps x = some u ∧ stream ps y = some v ∧
        u = run block (ps.map layout) x ∧ v = run block (ps.map layout) y ∧
        dotFour u v = weight (exponent (ps.map layout)) (dotFour x y) ∧
        dotFour (run block qs u) (run block qs v) =
          weight (exponent qs) (weight (exponent (ps.map layout)) (dotFour x y)))) ∧
    (∀ i j : Index,
      dotFour (run block qs (columns (ps.map layout) i)) (run block qs (columns (ps.map layout) j)) =
        weight (exponent qs) (weight (exponent (ps.map layout)) (delta i j))) ∧
    (∀ (x : Plane Four) (i : Index),
      pick i (run block (ps.map layout ++ qs ++ reverseProgram qs) x) =
        weight (exponent qs) (pick i (run ideal (ps.map layout) x))) ∧
    (∀ (steps : List Step) (r : Row) (x : Plane Four),
      run block (steps.map lower) (action r (run block qs x)) =
        action (propagate steps r) (run ideal (steps.map lower) (run ideal qs x))) ∧
    (∀ x y : Cube Four,
      dotEight (evolve block (ts ++ us) x) (evolve block (ts ++ us) y) =
        weight (power us) (weight (power ts) (dotEight x y))) ∧
    (∀ x y u v : Plane Four, stream ps x = some u → stream ps y = some v →
      (∀ m : Bool, branch m u =
        (radical (timesFour (run ideal (ps.map layout) x)),0)) ∧
      inner (tensor (tensor exactForm)) (branch false u) (branch false v) +
      inner (tensor (tensor exactForm)) (branch true u) (branch true v) =
        weight (power (loadAnd ++ [workH])) (weight (exponent (ps.map layout)) (dotFour x y)) ∧
      (∀ (steps : List Step) (r : Row), action r u = u →
        action (propagate steps r) (run block (steps.map lower) u) =
          run ideal (steps.map lower) (run ideal (ps.map layout) x))) := by
  refine ⟨?_,splitColumns _ _,inverseAfterPrefix _ _,?_,?_,streamEnd ps⟩
  · intro x y
    have read := (M6 ps).2.2.1
    rcases read x with ⟨ok,hx⟩ | ⟨bad,hx⟩
    · have hy := acceptedStream ps y ok
      have gram := ((M4 (ps.map layout) ts).2.1 x y).1
      refine Or.inr ⟨_,_,hx,hy,(programAction _ _).symm,(programAction _ _).symm,gram,?_⟩
      rw [programAction, programAction, ((M4 qs us).2.1 _ _).1, gram]
    · exact Or.inl ⟨bad,hx,rejectedStream ps y bad⟩
  · intro steps r x
    rw [tableauLaw, programAction, programAction]
  · intro x y
    rw [dotEightExact, dotEightExact, splitCubic]

end Eighth

namespace Eighth
open Rotation Sums Four

-- Both outcomes retain the whole data superposition. With three
-- Hadamards, the numerator 4 sqrt(2) is understood over denominator 8.
-- The two projected branches are never added coherently.
theorem clean_and {A B : Type} [Zero A] [Add A] [Neg A] [Rotation A] [Sums A]
    [Zero B] [Add B] [Neg B] [Sums B] (f : Form A B) (m : Bool) :
    (loadAnd = [(.high,.h,true), (.high,.cx,true), (.high,.td,true),
      (.outer,.cx,true), (.high,.t,true), (.high,.cx,true), (.high,.td,true),
      (.outer,.cx,true), (.low,.t,true), (.high,.t,true), (.high,.h,true),
      (.low,.cx,true), (.low,.t,false), (.low,.td,true), (.low,.cx,true)] ∧
      power loadAnd = 2 ∧ power (loadAnd ++ [workH]) = 3) ∧
    (feedback m = bif m then [(.low,.cz,true),(.high,.x,true)] else []) ∧
    (∀ x : Plane A, evolve block loadAnd (x,0) =
      let u := timesFour x
      ((u.1,(u.2.1,0)),((0,0),(0,u.2.2)))) ∧
    (∀ x : Plane A,
      project m (routed block workH (evolve block loadAnd (x,0))) =
      place m (projectAnd m (timesFour x))) ∧
    (∀ x : Plane A, correct m (projectAnd m x) =
      ((radical x.1.1,radical x.1.2),(radical x.2.1,radical x.2.2))) ∧
    (∀ x : Plane A,
      evolve block (feedback m)
        (project m (routed block workH (evolve block loadAnd (x,0)))) =
          (radical (timesFour x),0)) ∧
    (∀ x y : Plane A,
      inner (tensor (tensor f)) (branch m x) (branch m y) =
        weight 2 (bracket f x y) + weight 2 (bracket f x y)) ∧
    (∀ x y : Plane A,
      inner (tensor (tensor f)) (branch false x) (branch false y) +
      inner (tensor (tensor f)) (branch true x) (branch true y) =
        weight (power (loadAnd ++ [workH])) (bracket f x y)) ∧
    (∀ x : Plane Four, (branch m x).2 = 0 ∧
      ∀ i : Index, pick i (branch m x).1 = product (act .root 1) (timesFour (pick i x)) ∧
        let v := timesFour (pick i x)
        pick i (branch m x).1 = turn v + -turn (turn (turn v)) ∧
        pick i (branch m x).1 = multiple 0 v + turn (multiple 1 v +
          turn (multiple 0 v + turn (multiple (-1) v)))) := by
  refine ⟨⟨rfl,rfl,rfl⟩,rfl,computeAnd,?_,conditionalCZ m,branchValue m,measuredMass f m,completeAnd f,?_⟩
  · intro x
    rw [computeAnd, workMeasurement]
  · intro x
    rw [branchValue]
    refine ⟨rfl,?_⟩
    rintro ⟨a,b⟩
    have e : pick (a,b) (radical (timesFour x)) =
        product (act .root 1) (timesFour (pick (a,b) x)) := by
      rw [multiplyEntry]
      cases a <;> cases b <;> rfl
    exact ⟨e, e.trans (multiplyEntry .root _), e.trans (horner _ _)⟩

end Eighth
