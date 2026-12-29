set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
-- SPDX-FileComment: https://github.com/copull-ai/proofs

namespace Encoding

-- Only finite sums and the indicated module laws are needed.
class SumLaws (A : Type u) [Zero A] [Add A] [Neg A] : Prop where
  assoc (x y z : A) : x + y + z = x + (y + z)
  comm (x y : A) : x + y = y + x
  zero (x : A) : x + 0 = x
  cancel (x : A) : x + -x = 0

class ProductLaws (R : Type u) [Zero R] [Add R] [Neg R] [Mul R] : Prop where
  assoc (a b c : R) : a * b * c = a * (b * c)
  comm (a b : R) : a * b = b * a
  dist (a b c : R) : a * (b + c) = a * b + a * c
  zero (a : R) : a * 0 = 0
  neg (a b : R) : a * -b = -(a * b)

class ScaleLaws (R : Type u) (V : Type v)
    [Add R] [Neg R] [Mul R] [Zero V] [Add V] [Neg V] [SMul R V] : Prop where
  left (a b : R) (v : V) : (a + b) • v = a • v + b • v
  right (a : R) (v w : V) : a • (v + w) = a • v + a • w
  prod (a b : R) (v : V) : (a * b) • v = a • (b • v)
  zero (a : R) : a • (0 : V) = 0
  neg (a : R) (v : V) : (-a) • v = -(a • v)

section Sums

variable {I : Type u} {A : Type v} [Zero A] [Add A]

def total (xs : List I) (f : I → A) : A :=
  match xs with
  | [] => 0
  | x :: tail => f x + total tail f

theorem totalEq (xs : List I) {f g : I → A} (h : ∀ i, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i + total xs f = g i + total xs g
    rw [h, ih]

theorem totalMap {B : Type w} [Zero B] [Add B] (xs : List I) (f : I → A) (m : A → B)
    (hz : m 0 = 0) (ha : ∀ a b, m (a + b) = m a + m b) :
    total xs (fun i => m (f i)) = m (total xs f) := by
  induction xs with
  | nil => exact hz.symm
  | cons i xs ih =>
    change m (f i) + total xs _ = m (f i + total xs f)
    rw [ha, ih]

variable [Neg A] [SumLaws A]
open SumLaws

theorem shuffle (a b c d : A) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc, ← assoc b, comm b c, assoc c b, ← assoc]

theorem totalAdd (xs : List I) (f g : I → A) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => exact (zero 0).symm
  | cons i xs ih =>
    change f i + g i + total xs _ = f i + total xs f + (g i + total xs g)
    rw [ih, shuffle]

theorem cancelTail (x y : A) : x + y + -y = x := by rw [assoc, cancel, zero]

theorem totalNeg (xs : List I) (f : I → A) :
    total xs (fun i => -(f i)) = -(total xs f) := by
  have h : total xs f + total xs (fun i => -(f i)) = 0 := by
    rw [← totalAdd]
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change f i + -f i + total xs _ = 0
      rw [cancel, ih, zero]
  rw [← cancelTail (total xs (fun i => -(f i))) (total xs f), comm _ (total xs f), h,
    comm, zero]

end Sums

section Operators

variable {I : Type u} {R : Type v} {V : Type w} [Zero V] [Add V] [SMul R V]

-- The label i can be an orbital pair (p,q). The order of the two operators matters.
def one (xs : List I) (e : I → V → V) (w : I → R) (v : V) :=
  total xs (fun i => w i • e i v)

def two (xs : List I) (e : I → V → V) (g : I → I → R) (v : V) :=
  total xs (fun i => total xs (fun j => g i j • e i (e j v)))

structure Linear (R : Type v) [SMul R V] (e : I → V → V) : Prop where
  zero (i) : e i 0 = 0
  add (i) (v w : V) : e i (v + w) = e i v + e i w
  scale (i) (a : R) (v : V) : e i (a • v) = a • e i v

variable [Add R] [Neg R] [Mul R] [Neg V] [ScaleLaws R V]

theorem oneScale (xs : List I) (e : I → V → V) (w : I → R) (a : R) (v : V) :
    one xs e (fun i => a * w i) v = a • one xs e w v := by
  unfold one
  rw [← totalMap xs _ (fun x : V => a • x) (ScaleLaws.zero a) (ScaleLaws.right a)]
  exact totalEq xs (fun i => ScaleLaws.prod a (w i) (e i v))

theorem oneArg [Zero R] [ProductLaws R] (xs : List I) (e : I → V → V)
    (lin : Linear R e) (w : I → R) (a : R) (v : V) :
    one xs e w (a • v) = a • one xs e w v := by
  rw [← oneScale]
  apply totalEq
  intro i
  change w i • e i (a • v) = (a * w i) • e i v
  rw [lin.scale, ← ScaleLaws.prod, ProductLaws.comm]

def outer (w u : I → R) (i j : I) := w i * u j

theorem twoOuter (xs : List I) (e : I → V → V) (lin : Linear R e) (w u : I → R) (v : V) :
    two xs e (outer w u) v = one xs e w (one xs e u v) := by
  apply totalEq
  intro i
  change total xs (fun j => (w i * u j) • e i (e j v)) = w i • e i (one xs e u v)
  unfold one
  rw [← totalMap xs _ (e i) (lin.zero i) (lin.add i),
    ← totalMap xs _ (fun x : V => w i • x) (ScaleLaws.zero _) (ScaleLaws.right _)]
  apply totalEq
  intro j
  rw [ScaleLaws.prod, lin.scale]

variable [SumLaws V]

theorem oneAdd (xs : List I) (e : I → V → V) (w u : I → R) (v : V) :
    one xs e (fun i => w i + u i) v = one xs e w v + one xs e u v := by
  unfold one
  rw [← totalAdd]
  exact totalEq xs (fun i => ScaleLaws.left _ _ _)

theorem oneNeg (xs : List I) (e : I → V → V) (w : I → R) (v : V) :
    one xs e (fun i => -w i) v = -one xs e w v := by
  unfold one
  rw [← totalNeg]
  exact totalEq xs (fun i => ScaleLaws.neg _ _)

theorem twoAdd (xs : List I) (e : I → V → V) (g k : I → I → R) (v : V) :
    two xs e (fun i j => g i j + k i j) v = two xs e g v + two xs e k v := by
  unfold two
  rw [← totalAdd]
  apply totalEq
  intro i
  rw [← totalAdd]
  exact totalEq xs (fun j => ScaleLaws.left _ _ _)

end Operators

section Sector

variable {I : Type u} {R : Type v} {V : Type w}

def shiftOne [Add R] [Neg R] [Mul R] (h d x : I → R) (n b : R) (i : I) :=
  h i + (b * d i + -(n * x i))

def shiftTwo [Add R] [Mul R] (g : I → I → R) (d x : I → R) (f : R) (i j : I) :=
  g i j + ((outer x d i j + outer d x i j) + outer (fun k => (f + f) * d k) d i j)

def twice [Add V] (v : V) := v + v

variable [Zero V] [Add V] [Neg V] [SumLaws V]

theorem balance (c h g b r y : V) :
    twice (c + (-b + -r) + (h + (b + -y))) + (g + twice (r + y)) =
      twice (c + h) + g := by
  open SumLaws in
    rw [comm g, ← assoc, show ∀ p q : V, twice p + twice q = twice (p + q) from
      fun p q => shuffle p p q q, shuffle c, shuffle (-b), comm (-b) b, cancel, comm 0,
      zero, assoc (c + h), shuffle (-r), comm (-r) r, comm (-y) y, cancel, cancel, zero, zero]

variable [Add R] [Mul R] [Neg R] [SMul R V] [ScaleLaws R V]

-- The constant part of O is included in b = f₁ + κ.
theorem oneOnSector (xs : List I) (e : I → V → V) (h d x : I → R) (n b : R)
    (v : V) (hv : one xs e d v = n • v) :
    one xs e (shiftOne h d x n b) v =
      one xs e h v + ((b * n) • v + -(n • one xs e x v)) := by
  unfold shiftOne
  rw [oneAdd, oneAdd, oneScale, oneNeg, oneScale, hv, ScaleLaws.prod]

variable [Zero R] [ProductLaws R]

-- In the unscaled polynomial the constant cancels before any division by two.
theorem centeredShiftZero (xs : List I) (e : I → V → V) (lin : Linear R e)
    (d : I → R) (n f₀ f₁ f₂ : R) (op : V → V) (opZero : op 0 = 0)
    (v : V) (hv : one xs e d v = n • v) :
    (f₀ • v + -(f₀ • v)) + f₁ • (one xs e d v + -(n • v)) +
      f₂ • (one xs e d (one xs e d v) + -((n * n) • v)) +
      op (one xs e d v + -(n • v)) = 0 := by
  open SumLaws in
    rw [hv, oneArg xs e lin, hv, ScaleLaws.prod, cancel, cancel, cancel, opZero,
      ScaleLaws.zero, ScaleLaws.zero, zero, zero, zero]

theorem twoOnSector (xs : List I) (e : I → V → V) (lin : Linear R e)
    (g : I → I → R) (d x : I → R) (n f : R) (v : V) (hv : one xs e d v = n • v)
    (hx : one xs e d (one xs e x v) = n • one xs e x v) :
    two xs e (shiftTwo g d x f) v =
      two xs e g v + twice ((f * (n * n)) • v + n • one xs e x v) := by
  unfold shiftTwo
  rw [twoAdd, twoAdd, twoAdd, twoOuter xs e lin, twoOuter xs e lin,
    twoOuter xs e lin, hx, hv, oneArg xs e lin, oneScale, oneArg xs e lin, hv,
    ScaleLaws.left, ScaleLaws.prod f, ScaleLaws.prod n]
  rw [SumLaws.comm (n • one xs e x v + _), shuffle]
  rfl

-- Twice the action of c + sum h_i E_i + (1/2) sum g_ij E_i E_j.
def action (xs : List I) (e : I → V → V) (c : R) (h : I → R) (g : I → I → R) (v : V) :=
  twice (c • v + one xs e h v) + two xs e g v

theorem sectorShiftInvariant (xs : List I) (e : I → V → V) (lin : Linear R e)
    (c : R) (h : I → R) (g : I → I → R) (d x : I → R) (n f₁ f₂ k : R) (v : V)
    (hv : one xs e d v = n • v)
    (commute : one xs e d (one xs e x v) = one xs e x (one xs e d v)) :
    action xs e (c + (-((f₁ + k) * n) + -(f₂ * (n * n))))
      (shiftOne h d x n (f₁ + k)) (shiftTwo g d x f₂) v = action xs e c h g v := by
  have hx : one xs e d (one xs e x v) = n • one xs e x v := by
    rw [commute, hv, oneArg xs e lin]
  unfold action
  rw [oneOnSector xs e h d x n _ v hv, twoOnSector xs e lin g d x n f₂ v hv hx,
    ScaleLaws.left, ScaleLaws.left (-_), ScaleLaws.neg, ScaleLaws.neg]
  exact balance _ _ _ _ _ _

end Sector

section Trace

-- The list here runs over diagonal labels only. Its sum of d is the orbital count.
variable {I : Type u} {R : Type v} [Zero R] [Add R] [Mul R] [Neg R] [ProductLaws R]

theorem totalLeft (xs : List I) (a : R) (u : I → R) :
    total xs (fun j => a * u j) = a * total xs u :=
  totalMap xs u (fun r => a * r) (ProductLaws.zero a) (ProductLaws.dist a)

theorem totalRight (xs : List I) (a : R) (u : I → R) :
    total xs (fun j => u j * a) = total xs u * a := by
  rw [ProductLaws.comm (total xs u), ← totalLeft]
  exact totalEq xs (fun j => ProductLaws.comm _ _)

def field (xs : List I) (g : I → I → R) (i : I) := total xs (g i)

def tangent (n t : R) (d u : I → R) (i : I) := d i * t + -(n * u i + n * u i)

def scaled (n : R) (g : I → I → R) (i j : I) := n * (n * g i j + n * g i j)

variable [SumLaws R]
open SumLaws

theorem tangentTrace (xs : List I) (d u : I → R) :
    total xs (tangent (total xs d) (total xs u) d u) = -(total xs d * total xs u) := by
  unfold tangent
  rw [totalAdd, totalRight, totalNeg, totalAdd, totalLeft]
  have h (a : R) : a + -(a + a) = -a := by
    rw [← cancelTail (a + -(a + a)) a, comm _ a, ← assoc a, cancel, comm, zero]
  exact h _

theorem traceBalance (n t d y : R) :
    n * y + ((d * t + -y) * n + d * -(n * t)) = 0 := by
  rw [ProductLaws.comm _ n, ProductLaws.dist, ProductLaws.neg, ProductLaws.neg,
    ← ProductLaws.assoc n d, ProductLaws.comm n d, ProductLaws.assoc d n,
    comm (d * _) (-(n * y)), assoc (-(n * y)), cancel, zero, cancel]

-- Absorb any quadratic coefficient into the diagonal part of the one-body correction.
theorem absorb (g : I → I → R) (d x : I → R) (f : R) (i j : I) :
    shiftTwo g d (fun k => x k + -(f * d k)) f i j =
      g i j + (x i * d j + d i * x j) := by
  unfold shiftTwo outer
  rw [ProductLaws.comm (_ + -_) (d j), ProductLaws.dist, ProductLaws.dist (d i),
    ProductLaws.neg, ProductLaws.neg, ProductLaws.comm (d j) (x i),
    ← ProductLaws.assoc (d j) f, ProductLaws.comm (d j) f,
    ProductLaws.assoc f (d j), ProductLaws.comm (d j) (d i),
    ← ProductLaws.assoc (d i) f, ProductLaws.comm (d i) f,
    ProductLaws.assoc f (d i), ProductLaws.assoc (f + f),
    ProductLaws.comm (f + f), ProductLaws.dist (d i * d j), ProductLaws.comm (d i * d j),
    shuffle (x i * d j), assoc (x i * d j + _), shuffle (-_), comm (-_), cancel, zero, zero]

-- Write u = g d and t = dᵀ u. The numerator d t - 2 n u has denominator 2 n².
theorem tangentMeanFieldZero (xs : List I) (d : I → R) (g : I → I → R) (f : R) (i : I) :
    let n := total xs d
    let u := field xs g
    let x := tangent n (total xs u) d u
    field xs (shiftTwo (scaled n g) d (fun k => x k + -(f * d k)) f) i = 0 := by
  dsimp only
  unfold field
  rw [totalEq xs (fun j => absorb _ _ _ _ i j), totalAdd, totalAdd, totalLeft,
    totalLeft, tangentTrace]
  unfold scaled
  rw [totalLeft, totalAdd, totalLeft]
  exact traceBalance _ _ _ _

end Trace

section Residual

variable {I : Type u} {R : Type v} [Zero R] [Add R] [Mul R] [Neg R]
  [ProductLaws R] [SumLaws R]
open SumLaws

-- In a residual calculation one subtracts the fitted tensor. The two
-- equations for the initial column and its trace need no division.
def residual (g : I → I → R) (d x : I → R) (i j : I) :=
  g i j + -(outer x d i j + outer d x i j)

theorem fittedTrace (xs : List I) (d x₀ : I → R) (k : R)
    (ht : total xs x₀ = k * total xs d + k * total xs d) :
    total xs (fun j => x₀ j + -(k * d j)) = k * total xs d := by
  rw [totalAdd, totalNeg, totalLeft, ht, cancelTail]

theorem residualFieldZero (xs : List I) (g : I → I → R) (d x₀ : I → R) (k : R)
    (fit : ∀ i, total xs d * x₀ i = field xs g i)
    (ht : total xs x₀ = k * total xs d + k * total xs d) (i : I) :
    field xs (residual g d (fun j => x₀ j + -(k * d j))) i = 0 := by
  have move (n t : R) : n * (k * t) = t * (k * n) := by
    rw [← ProductLaws.assoc, ProductLaws.comm (n * k), ProductLaws.comm n k]
  unfold field residual outer
  rw [totalAdd, totalNeg, totalAdd, totalLeft, totalLeft, fittedTrace xs d x₀ k ht]
  rw [ProductLaws.comm (_ + -_), ProductLaws.dist, ProductLaws.neg, move, fit,
    assoc (field xs g i), comm (-_), cancel, zero]
  exact cancel _

end Residual

-- Complete binary tables, with zero padding if necessary.
def Address : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Address n

def Table (A : Type u) : Nat → Type u
  | 0 => A
  | n + 1 => Table A n × Table A n

abbrev Bits := Table Bool

def read {A : Type u} : (n : Nat) → Address n → Table A n → A
  | 0, _, x => x
  | n + 1, (b, a), (l, r) => read n a (bif b then r else l)

def left (p b : Bool) := p && !b

def right (p b : Bool) := left p b ^^ p

theorem nodeRestore (p b t : Bool) :
    ((t ^^ left p b) ^^ p ^^ (p && b)) = t := by
  cases p <;> cases b <;> cases t <;> rfl

def flags : (n : Nat) → Address n → Bool → Bits n
  | 0, _, p => p
  | n + 1, (b, a), p => (flags n a (left p b), flags n a (right p b))

def ones : (n : Nat) → Bits n → Nat
  | 0, p => bif p then 1 else 0
  | n + 1, (l, r) => ones n l + ones n r

theorem flagCount (n : Nat) (a : Address n) (p : Bool) :
    ones n (flags n a p) = (bif p then 1 else 0) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, a⟩ := a
    rw [flags, ones, ih, ih]
    cases p <;> cases b <;> rfl

theorem active (n : Nat) (a i : Address n) (p : Bool)
    (h : read n i (flags n a p) = true) : p = true ∧ i = a := by
  induction n generalizing p with
  | zero =>
    cases a
    cases i
    exact ⟨h, rfl⟩
  | succ n ih =>
    obtain ⟨b, a⟩ := a
    obtain ⟨c, i⟩ := i
    rw [flags, read] at h
    obtain ⟨hp, hi⟩ := ih a i (bif c then right p b else left p b) (by cases c <;> exact h)
    subst i
    cases p <;> cases b <;> cases c <;> first | exact ⟨rfl, rfl⟩ | cases hp

theorem selectSwapExclusive (n : Nat) (a : Address n) :
    ones n (flags n a true) = 1 ∧
      ∀ i j, read n i (flags n a true) = true → read n j (flags n a true) = true → i = j := by
  refine ⟨flagCount n a true, ?_⟩
  intro i j hi hj
  exact (active n a i true hi).2.trans (active n a j true hj).2.symm

-- In reverse order the right subtree is visited first.
def visit {A : Type u} (put : A → A → A) (back : Bool) :
    (n : Nat) → Bits n → Table A n → A → A
  | 0, p, x, t => bif p then put x t else t
  | n + 1, (p, q), (x, y), t =>
    let l := visit put back n p x
    let r := visit put back n q y
    bif back then l (r t) else r (l t)

theorem visitSelected {A : Type u} (put : A → A → A) (back : Bool) (n : Nat)
    (a : Address n) (p : Bool) (table : Table A n) (t : A) :
    visit put back n (flags n a p) table t = (bif p then put (read n a table) t else t) := by
  induction n generalizing p t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, a⟩ := a
    obtain ⟨x, y⟩ := table
    rw [flags, visit, read]
    rw [ih, ih, ih, ih]
    cases back <;> cases b <;> cases p <;> rfl

def zeros : (n : Nat) → Bits n
  | 0 => false
  | n + 1 => (zeros n, zeros n)

def xorBits : (n : Nat) → Bits n → Bits n → Bits n
  | 0, x, y => x ^^ y
  | n + 1, (a, b), (c, d) => (xorBits n a c, xorBits n b d)

theorem xorEmpty (n : Nat) (x : Bits n) : xorBits n x (zeros n) = x := by
  induction n with
  | zero => cases x <;> rfl
  | succ n ih =>
    obtain ⟨a, b⟩ := x
    rw [zeros, xorBits, ih, ih]

theorem xorTwice (n : Nat) (x y : Bits n) : xorBits n x (xorBits n x y) = y := by
  induction n with
  | zero => cases x <;> cases y <;> rfl
  | succ n ih =>
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    rw [xorBits, xorBits, ih, ih]

theorem xorComm (n : Nat) (x y : Bits n) : xorBits n x y = xorBits n y x := by
  induction n with
  | zero => cases x <;> cases y <;> rfl
  | succ n ih =>
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    rw [xorBits, xorBits, ih a, ih b]

-- Each stage keeps its controlled differences until the reverse traversal.
def kept (n : Nat) (b : Bool) (x y t : Bits n) :=
  let d := xorBits n x y
  let k := xorBits n (bif b then d else zeros n) t
  let p := xorBits n k x
  (p, xorBits n p d, k)

def undoKept (n : Nat) (b : Bool) (p q k : Bits n) :=
  let d := xorBits n p q
  let x := xorBits n k p
  (x, xorBits n x d, xorBits n (bif b then d else zeros n) k)

theorem keptFirst (n : Nat) (b : Bool) (x y : Bits n) :
    (kept n b x y (zeros n)).1 = (bif b then y else x) := by
  unfold kept
  dsimp only
  rw [xorEmpty, xorComm n _ x]
  cases b
  · exact xorEmpty n x
  · exact xorTwice n x y

theorem keptInverse (n : Nat) (b : Bool) (x y t : Bits n) :
    let s := kept n b x y t
    undoKept n b s.1 s.2.1 s.2.2 = (x, y, t) := by
  unfold kept undoKept
  dsimp only
  rw [xorTwice, xorTwice, xorTwice, xorTwice]

def Scratch : Nat → Type
  | 0 => Unit
  | n + 1 => Bits n × Scratch n

def clean : (n : Nat) → Scratch n
  | 0 => ()
  | n + 1 => (zeros n, clean n)

def route : (n : Nat) → Address n → Bits n → Bits n × Scratch n
  | 0, _, x => (x, ())
  | n + 1, (b, a), (x, y) =>
    let s := kept n b x y (zeros n)
    let r := route n a s.1
    ((r.1, s.2.1), (s.2.2, r.2))

def reverseRoute : (n : Nat) → Address n → Bits n → Scratch n → Bits n × Scratch n
  | 0, _, x, k => (x, k)
  | n + 1, (b, a), (x, y), (t, k) =>
    let r := reverseRoute n a x k
    let s := undoKept n b r.1 y t
    ((s.1, s.2.1), (s.2.2, r.2))

def firstBit : (n : Nat) → Bits n → Bool
  | 0, x => x
  | n + 1, (x, _) => firstBit n x

theorem routedValue (n : Nat) (a : Address n) (x : Bits n) :
    firstBit n (route n a x).1 = read n a x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, a⟩ := a
    obtain ⟨x, y⟩ := x
    rw [route, firstBit, ih, keptFirst, read]

theorem reverseValue (n : Nat) (a : Address n) (x : Bits n) :
    reverseRoute n a (route n a x).1 (route n a x).2 = (x, clean n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, a⟩ := a
    obtain ⟨x, y⟩ := x
    rw [route, reverseRoute, ih, keptInverse, clean]

theorem keptSwapRestore (h n : Nat) (a : Address h) (b : Address n)
    (table : Table (Bits n) h) :
    let enabled := flags h a true
    let block := visit (xorBits n) false h enabled table (zeros n)
    let out := route n b block
    let back := reverseRoute n b out.1 out.2
    let cleared := visit (xorBits n) true h enabled table back.1
    (firstBit n out.1, cleared, back.2) = (read n b (read h a table), zeros n, clean n) := by
  dsimp only
  rw [routedValue, reverseValue, visitSelected, visitSelected]
  change (read n b (xorBits n _ (zeros n)), xorBits n _ (xorBits n _ (zeros n)), clean n) = _
  rw [xorTwice, xorEmpty]

-- Use a common denominator for the coefficients. A repeated label counts each time.
theorem equalWeight {I : Type u} (xs : List I) (weight : I → Nat) (w : Nat)
    (same : ∀ i, i ∈ xs → weight i = w) : total xs weight = xs.length * w := by
  induction xs with
  | nil => exact (Nat.zero_mul w).symm
  | cons i xs ih =>
    change weight i + total xs weight = (xs.length + 1) * w
    rw [same i (.head _), ih (fun j hj => same j (.tail _ hj)), Nat.succ_mul, Nat.add_comm]

def aligned (b : Bool) (x : Int) := bif b then -x else x

theorem magnitude (b : Bool) (x : Int) : (aligned b x).natAbs = x.natAbs := by
  cases b with
  | false => rfl
  | true =>
    cases x with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

theorem pauliOrbitWeightSum {I : Type u} (xs : List I) (coeff : I → Int) (flip : I → Bool)
    (w : Int) (same : ∀ i, i ∈ xs → aligned (flip i) (coeff i) = w) :
    total xs (fun i => (coeff i).natAbs) = xs.length * w.natAbs := by
  apply equalWeight
  intro i hi
  rw [← same i hi, magnitude]

-- In-place addition of the second pair, with the controls interchanged.
@[inline] def shear (a b f g : Bool) := (a ^^ g, b ^^ f)

theorem untoggle (x y : Bool) : (x ^^ y ^^ y) = x := by cases x <;> cases y <;> rfl

theorem restoreBasis (a b f g : Bool) :
    shear (shear a b f g).1 (shear a b f g).2 f g = (a,b) := by
  exact Prod.ext (untoggle a g) (untoggle b f)

def cross (a b f g : Bool) := (a && f) ^^ (b && g)

theorem bilinear (a b f g : Bool) :
    (((shear a b f g).1 && (shear a b f g).2) ^^ ((a && b) ^^ (f && g))) =
      cross a b f g := by
  cases a <;> cases b <;> cases f <;> cases g <;> rfl

-- Four radix-65537 digits. The high digit records changes of the two input wires.
def digit (x : Bool) : UInt64 := bif x then 1 else 0
def sense (x : UInt64) : Bool := if x < 1 then false else true

def packet (v p t da db : Bool) : UInt64 :=
  digit v + 0x10001 * (digit p + 0x10001 * (digit t + 0x10001 * (digit da + 3 * digit db)))

-- XOR on bits is x + y - 2xy in the word ring.
-- On input a word represents true exactly when nonzero. The scratch wire t
-- may start dirty. The Z sign uses the data wire AFTER the controlled flip.
def pulse (a b f g z p u t : UInt64) : UInt64 :=
  let a : UInt64 := if a < 1 then 0 else 1
  let b : UInt64 := if b < 1 then 0 else 1
  let f : UInt64 := if f < 1 then 0 else 1
  let g : UInt64 := if g < 1 then 0 else 1
  let z : UInt64 := if z < 1 then 0 else 1
  let p : UInt64 := if p < 1 then 0 else 1
  let u : UInt64 := if u < 1 then 0 else 1
  let t : UInt64 := if t < 1 then 0 else 1
  let m : UInt64 := 0xfffffffffffffffe
  let abfg := a * b + f * g + m * (a * b * (f * g))
  let l := a + g + m * (a * g)
  let r := b + f + m * (b * f)
  let w := t + l * r + m * (t * (l * r))
  let flip := w + abfg + m * (w * abfg)
  let v := u + flip + m * (u * flip)
  let phase := p + z * v + m * (p * (z * v))
  let back := w + l * r + m * (w * (l * r))
  let ea := l + g + m * (l * g)
  let eb := r + f + m * (r * f)
  let da := ea + a + m * (ea * a)
  let db := eb + b + m * (eb * b)
  v + 0x10001 * (phase + 0x10001 * (back + 0x10001 * (da + 3 * db)))

theorem normDigit (x : UInt64) : (if x < 1 then (0 : UInt64) else 1) = digit (sense x) := by
  unfold sense
  split <;> rfl

theorem jumpDigit (x y : Bool) :
    digit x + digit y + 0xfffffffffffffffe * digit (x && y) = digit (x ^^ y) := by
  cases x <;> cases y <;> rfl

theorem linkDigit (x y : Bool) : digit x * digit y = digit (x && y) := by
  cases x <;> cases y <;> rfl

def gate (a b f g z p u t : Bool) :=
  let l := shear a b f g
  let k := l.1 && l.2
  let w := t ^^ k
  let v := u ^^ (w ^^ ((a && b) ^^ (f && g)))
  let d := shear l.1 l.2 f g
  packet v (p ^^ (z && v)) (w ^^ k) (d.1 ^^ a) (d.2 ^^ b)

theorem implemented (a b f g z p u t : UInt64) :
    pulse a b f g z p u t =
      gate (sense a) (sense b) (sense f) (sense g) (sense z) (sense p) (sense u) (sense t) := by
  unfold pulse
  dsimp only
  rw [normDigit a, normDigit b, normDigit f, normDigit g, normDigit z, normDigit p,
    normDigit u, normDigit t]
  simp only [jumpDigit, linkDigit]
  rfl

def image (a b f g u t : Bool) := u ^^ (t ^^ cross a b f g)

theorem actionGate (a b f g z p u t : Bool) :
    gate a b f g z p u t =
      let v := image a b f g u t
      packet v (p ^^ (z && v)) t false false := by
  have erase (x : Bool) : (x ^^ x) = false := by cases x <;> rfl
  have group (x y w : Bool) : (x ^^ y ^^ w) = (x ^^ (y ^^ w)) := by
    cases x <;> cases y <;> cases w <;> rfl
  unfold gate
  dsimp only
  rw [restoreBasis, untoggle, group t, bilinear, erase a, erase b]
  rfl

theorem allWords (a b f g z p u t : UInt64) :
    let v := image (sense a) (sense b) (sense f) (sense g) (sense u) (sense t)
    pulse a b f g z p u t = packet v (sense p ^^ (sense z && v)) (sense t) false false := by
  rw [implemented, actionGate]

-- A fourth digit records both changes separately with coefficients one
-- and three. The first two digits suffice exactly when the work is clean.
theorem cleanExactly (u p t a b : Bool) :
    (packet u p t a b < 0x100020001) ↔ t = false ∧ a = false ∧ b = false := by
  cases t <;> cases a <;> cases b <;> cases p <;> cases u <;> decide

theorem uncomputeCriterion (a b f g u p : Bool) :
    let l := shear a b f g
    packet u p (l.1 && l.2) false false < 0x100020001 ↔
      l.1 = false ∨ l.2 = false := by
  dsimp only
  refine Iff.trans (cleanExactly _ _ _ _ _) ?_
  cases (shear a b f g).1 <;> cases (shear a b f g).2 <;> decide

theorem fedDigit (x : Bool) : sense (digit x) = x := by cases x <;> rfl

-- The encoded phase bit is carried from one factor to the next.
theorem cleanPulse (a b f g z p u : Bool) :
    let v := u ^^ cross a b f g
    pulse (digit a) (digit b) (digit f) (digit g) (digit z) (digit p) (digit u) (digit false) =
      packet v (p ^^ (z && v)) false false false := by
  rw [allWords]
  simp only [fedDigit, image]
  have clear (x : Bool) : (false ^^ x) = x := by cases x <;> rfl
  rw [clear]

-- Each gate updates its target using an unchanged control. A missing
-- control supplies a constant. Forward and inverse gates can differ.
section Affine

variable {W : Type u} [DecidableEq W] {D : Type v}

def enables (one : D) (c : Option W) (x : W → D) : D :=
  match c with
  | none => one
  | some j => x j

def flipAt (one : D) (act : D → D → D) (g : Option W × W) (x : W → D) (i : W) : D :=
  if i = g.2 then act (x i) (enables one g.1 x) else x i

theorem flipCongr (one : D) (act : D → D → D) (g : Option W × W)
    (x y : W → D) (same : ∀ i, x i = y i) (i : W) :
    flipAt one act g x i = flipAt one act g y i := by
  have hc : enables one g.1 x = enables one g.1 y := by
    cases g.1 with
    | none => rfl
    | some j => exact same j
  unfold flipAt
  rw [hc, same i]

theorem flipBack (one : D) (act rev : D → D → D)
    (undo : ∀ x y, rev (act x y) y = x) (g : Option W × W)
    (distinct : g.1 ≠ some g.2) (x : W → D) (i : W) :
    flipAt one rev g (flipAt one act g x) i = x i := by
  have hc : enables one g.1 (flipAt one act g x) = enables one g.1 x := by
    cases c : g.1 with
    | none => rfl
    | some j =>
      have hj : j ≠ g.2 := fun e => distinct (c.trans (congrArg some e))
      change flipAt one act g x j = x j
      rw [flipAt, ite_eq_right hj]
  rw [flipAt, hc, flipAt]
  split
  · exact undo _ _
  · rfl

theorem flipIff (g : Option W × W) :
    (∀ x i, flipAt true Bool.xor g (flipAt true Bool.xor g x) i = x i) ↔
      g.1 ≠ some g.2 := by
  constructor
  · intro back h
    have eq := back (fun _ => true) g.2
    have atTarget (x : W → Bool) : flipAt true Bool.xor g x g.2 = (x g.2 ^^ x g.2) := by
      unfold flipAt
      rw [ite_eq_left rfl, h]
      rfl
    rw [atTarget, atTarget] at eq
    cases eq
  · exact flipBack true Bool.xor Bool.xor untoggle g

def forward (one : D) (act : D → D → D) : List (Option W × W) → (W → D) → W → D
  | [], x => x
  | g :: gs, x => forward one act gs (flipAt one act g x)

def backward (one : D) (rev : D → D → D) : List (Option W × W) → (W → D) → W → D
  | [], x => x
  | g :: gs, x => flipAt one rev g (backward one rev gs x)

theorem restoreNetwork (one : D) (act rev : D → D → D) (undo : ∀ x y, rev (act x y) y = x)
    (gs : List (Option W × W)) (x : W → D)
    (valid : ∀ g, g ∈ gs → g.1 ≠ some g.2) (i : W) :
    backward one rev gs (forward one act gs x) i = x i := by
  induction gs generalizing x i with
  | nil => rfl
  | cons g gs ih =>
    rw [forward, backward]
    exact (flipCongr one rev g _ _ (ih _ (fun j hj => valid j (.tail _ hj))) i).trans
      (flipBack one act rev undo g (valid g (.head _)) x i)

theorem restoreCNOT (gs : List (Option W × W)) (x : W → Bool)
    (valid : ∀ g, g ∈ gs → g.1 ≠ some g.2) (i : W) :
    backward true Bool.xor gs (forward true Bool.xor gs x) i = x i :=
  restoreNetwork true Bool.xor Bool.xor untoggle gs x valid i

end Affine

-- Read only the four states of a clean output. All other words are rejected.
def unpack (w : UInt64) : Option (Bool × Bool) :=
  if w < 1 then some (false, false)
  else if w < 2 then some (true, false)
  else if w < 0x10001 then none
  else if w < 0x10002 then some (false, true)
  else if w < 0x10003 then some (true, true)
  else none

theorem readPacket (v p t a b : Bool) :
    unpack (packet v p t a b) =
      (bif t || a || b then none else some (v, p)) := by
  cases t <;> cases a <;> cases b <;> cases v <;> cases p <;> rfl

structure Cell where
  a : Bool
  b : Bool
  f : Bool
  g : Bool
  z : Bool

def Row : Nat → Type
  | 0 => Unit
  | n + 1 => Cell × Row n

abbrev Signed (n : Nat) := Address n × Bool

-- Signed Pauli action on n wires. At each wire X acts before Z.
def ideal : (n : Nat) → Row n → Address n → Bool → Signed n
  | 0, _, _, p => ((), p)
  | n + 1, (c, r), (x, xs), p =>
    let y := x ^^ cross c.a c.b c.f c.g
    let s := ideal n r xs (p ^^ (c.z && y))
    ((y, s.1), s.2)

-- A failed scratch check at any position aborts the entire row.
def runRow : (n : Nat) → Row n → Address n → Bool → Option (Signed n)
  | 0, _, _, p => some ((), p)
  | n + 1, (c, r), (x, xs), p =>
    let word := pulse (digit c.a) (digit c.b) (digit c.f) (digit c.g)
      (digit c.z) (digit p) (digit x) (digit false)
    (unpack word).bind fun q =>
      (runRow n r xs q.2).map fun s => ((q.1, s.1), s.2)

theorem rowCorrect (n : Nat) (r : Row n) (x : Address n) (p : Bool) :
    runRow n r x p = some (ideal n r x p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c, r⟩ := r
    obtain ⟨x, xs⟩ := x
    rw [runRow, cleanPulse, readPacket]
    dsimp only [Option.bind, Bool.or, cond]
    rw [ih]
    rfl

def chain (n : Nat) : List (Row n) → Signed n → Signed n
  | [], s => s
  | r :: rs, s => chain n rs (ideal n r s.1 s.2)

def replay (n : Nat) : List (Row n) → Signed n → Option (Signed n)
  | [], s => some s
  | r :: rs, s => (runRow n r s.1 s.2).bind (replay n rs)

theorem chainCorrect (n : Nat) (rs : List (Row n)) (s : Signed n) :
    replay n rs s = some (chain n rs s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [replay, rowCorrect]
    exact ih _

-- The two parts of the address select the initial sign of a branch.
def fetch (h k : Nat) (a : Address h) (b : Address k) (t : Table (Bits k) h) :=
  let enabled := flags h a true
  let block := visit (xorBits k) false h enabled t (zeros k)
  let out := route k b block
  let back := reverseRoute k b out.1 out.2
  (firstBit k out.1, visit (xorBits k) true h enabled t back.1, back.2)

structure Branch (n h k : Nat) where
  upper : Address h
  lower : Address k
  rows : List (Row n)

section Branches

variable {n h k : Nat}

def selected (t : Table (Bits k) h) (u : Address n) (b : Branch n h k) :=
  chain n b.rows (u, read k b.lower (read h b.upper t))

def execute (t : Table (Bits k) h) (u : Address n) (b : Branch n h k) :=
  let f := fetch h k b.upper b.lower t
  (replay n b.rows (u, f.1), f.2)

theorem branchCorrect (t : Table (Bits k) h) (u : Address n) (b : Branch n h k) :
    execute t u b = (some (selected t u b), zeros k, clean k) := by
  have ht : fetch h k b.upper b.lower t =
      (read k b.lower (read h b.upper t), zeros k, clean k) :=
    keptSwapRestore h k b.upper b.lower t
  unfold execute
  rw [ht]
  dsimp only
  rw [chainCorrect]
  rfl

end Branches

-- Basis vectors may live in any module. Amplitudes, weights and orbital
-- coefficients use the same scalar type. Both finite lists allow repeats.
structure Hamiltonian (I : Type u) (R : Type v) (V : Type w) where
  orbitals : List I
  op : I → V → V
  c : R
  h : I → R
  g : I → I → R

structure Shift (I : Type u) (R : Type v) where
  number : I → R
  correction : I → R
  occupation : R
  linear : R
  quadratic : R
  constant : R

section Signals

variable {I : Type u} {R : Type v} {V : Type w} {n h k : Nat}
  [Zero V] [Add V] [Neg V] [SMul R V]

abbrev State (R : Type v) (n : Nat) := List (R × Address n)
abbrev Mix (R : Type v) (n h k : Nat) := List (R × Branch n h k)

def expand (ket : Address n → V) (s : State R n) : V :=
  total s (fun a => a.1 • ket a.2)

def signedKet (ket : Address n → V) (x : Signed n) : V :=
  bif x.2 then -(ket x.1) else ket x.1

def targetBranch (t : Table (Bits k) h) (ket : Address n → V) (s : State R n)
    (b : Branch n h k) :=
  expand (fun u => signedKet ket (selected t u b)) s

def outputBranch (t : Table (Bits k) h) (ket : Address n → V) (s : State R n)
    (b : Branch n h k) :=
  expand (fun u => ((execute t u b).1.map (signedKet ket)).getD 0) s

def mix (m : Mix R n h k) (v : Branch n h k → V) :=
  total m (fun a => a.1 • v a.2)

theorem weightedCorrect (t : Table (Bits k) h) (ket : Address n → V)
    (s : State R n) (m : Mix R n h k) :
    mix m (outputBranch t ket s) = mix m (targetBranch t ket s) := by
  apply totalEq
  intro a
  apply congrArg (fun x : V => a.1 • x)
  apply totalEq
  intro i
  dsimp only
  rw [branchCorrect]
  rfl

variable [Zero R] [Add R] [Mul R] [Neg R] [ProductLaws R] [SumLaws V] [ScaleLaws R V]

def original (H : Hamiltonian I R V) (v : V) :=
  action H.orbitals H.op H.c H.h H.g v

def centered (H : Hamiltonian I R V) (q : Shift I R) (v : V) :=
  let b := q.linear + q.constant
  let r := q.occupation
  action H.orbitals H.op (H.c + (-(b * r) + -(q.quadratic * (r * r))))
    (shiftOne H.h q.number q.correction r b)
    (shiftTwo H.g q.number q.correction q.quadratic) v

structure Sector (H : Hamiltonian I R V) (q : Shift I R) (v : V) : Prop where
  linear : Linear R H.op
  number : one H.orbitals H.op q.number v = q.occupation • v
  commute : one H.orbitals H.op q.number (one H.orbitals H.op q.correction v) =
    one H.orbitals H.op q.correction (one H.orbitals H.op q.number v)

-- The lists may describe an arbitrary superposition and an arbitrary
-- signed linear combination of Pauli products. Only the input superposition
-- is required to lie in the sector. The two residuals agree as vectors.
theorem physicalResidual (H : Hamiltonian I R V) (q : Shift I R)
    (t : Table (Bits k) h) (ket : Address n → V) (s : State R n) (m : Mix R n h k)
    (hs : Sector H q (expand ket s)) :
    original H (expand ket s) + -mix m (outputBranch t ket s) =
      centered H q (expand ket s) + -mix m (targetBranch t ket s) := by
  rw [weightedCorrect]
  have hc : centered H q (expand ket s) = original H (expand ket s) :=
    sectorShiftInvariant _ _ hs.linear _ _ _ _ _ _ _ _ _ _ hs.number hs.commute
  rw [hc]

theorem sectorSignal (H : Hamiltonian I R V) (q : Shift I R)
    (t : Table (Bits k) h) (ket : Address n → V) (s : State R n) (m : Mix R n h k)
    (hs : Sector H q (expand ket s))
    (fit : centered H q (expand ket s) = mix m (targetBranch t ket s)) :
    mix m (outputBranch t ket s) = original H (expand ket s) := by
  have zero := physicalResidual H q t ket s m hs
  rw [fit, SumLaws.cancel] at zero
  have cut (x y : V) (hxy : x + -y = 0) : y = x := by
    have back : x + -y + y = x := by
      rw [SumLaws.assoc, SumLaws.comm (-y), SumLaws.cancel, SumLaws.zero]
    rw [hxy, SumLaws.comm 0, SumLaws.zero] at back
    exact back
  exact cut _ _ zero

theorem errorTransfer [LE R] (H : Hamiltonian I R V) (q : Shift I R)
    (t : Table (Bits k) h) (ket : Address n → V) (s : State R n) (m : Mix R n h k)
    (hs : Sector H q (expand ket s)) (size : V → R) (δ : R)
    (fit : size (centered H q (expand ket s) + -mix m (targetBranch t ket s)) ≤ δ) :
    size (original H (expand ket s) + -mix m (outputBranch t ket s)) ≤ δ := by
  rw [physicalResidual H q t ket s m hs]
  exact fit

end Signals

-- Ordered scalar laws needed for a one-sided dual estimate.
class BoundLaws (R : Type v) [Zero R] [One R] [Neg R] [Add R] [Mul R] [LE R] : Prop where
  refl (x : R) : x ≤ x
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  add {x y u v : R} : x ≤ y → u ≤ v → x + u ≤ y + v
  mul {x y b : R} : 0 ≤ b → x ≤ y → b * x ≤ b * y
  unit (x : R) : x * 1 = x
  other (x : R) : ¬ 0 ≤ x → 0 ≤ -x

section Duality

variable {I : Type u} {R : Type v} {V : Type w} {n h k : Nat}
  [Zero R] [One R] [Add R] [Neg R] [Mul R] [LE R] [DecidableLE R]
  [SumLaws R] [ProductLaws R] [BoundLaws R]
  [Zero V] [Add V] [SMul R V]

def price (x : R) : R := if 0 ≤ x then x else -x

theorem signedEstimate (x y : R) (pos : y ≤ 1) (neg : -y ≤ 1) : x * y ≤ price x := by
  have bound (z t : R) (a : 0 ≤ z) (b : t ≤ 1) : z * t ≤ z := by
    have r := BoundLaws.mul a b
    rw [BoundLaws.unit] at r
    exact r
  unfold price
  split
  · exact bound _ _ ‹0 ≤ x› pos
  · have inv (w : R) : - -w = w := by
      have r := cancelTail w (-w)
      rw [SumLaws.cancel, SumLaws.comm 0, SumLaws.zero] at r
      exact r
    have r := bound (-x) (-y) (BoundLaws.other x ‹¬ 0 ≤ x›) neg
    rw [ProductLaws.neg, ProductLaws.comm (-x), ProductLaws.neg, inv, ProductLaws.comm y] at r
    exact r

structure Functional (R : Type v) (V : Type w) [Zero R] [Add R] [Mul R]
    [Zero V] [Add V] [SMul R V] where
  eval : V → R
  zero : eval 0 = 0
  add (v w : V) : eval (v + w) = eval v + eval w
  scale (x : R) (v : V) : eval (x • v) = x * eval v

theorem mixBound (w : Functional R V) (m : Mix R n h k) (v : Branch n h k → V)
    (test : ∀ a, a ∈ m → w.eval (v a.2) ≤ 1 ∧ -w.eval (v a.2) ≤ 1) :
    w.eval (mix m v) ≤ total m (fun a => price a.1) := by
  induction m with
  | nil =>
    change w.eval 0 ≤ 0
    rw [w.zero]
    exact BoundLaws.refl _
  | cons a m ih =>
    change w.eval (a.1 • v a.2 + mix m v) ≤ price a.1 + total m _
    rw [w.add, w.scale]
    have ha := test a (.head _)
    exact BoundLaws.add (signedEstimate _ _ ha.1 ha.2) (ih (fun u hu => test u (.tail _ hu)))

variable [Neg V] [SumLaws V] [ScaleLaws R V]

-- The witness is tested on unit branches and on possible residuals.
-- Its value on the original Hamiltonian bounds the price of every
-- admissible fit to a centered representative of that Hamiltonian.
theorem quotientLowerBound (H : Hamiltonian I R V) (q : Shift I R)
    (t : Table (Bits k) h) (ket : Address n → V) (s : State R n) (m : Mix R n h k)
    (hs : Sector H q (expand ket s)) (size : V → R) (δ B : R)
    (fit : size (centered H q (expand ket s) + -mix m (targetBranch t ket s)) ≤ δ)
    (w : Functional R V) (nonneg : 0 ≤ B)
    (dual : ∀ v, w.eval v ≤ size v * B)
    (test : ∀ a, a ∈ m → w.eval (targetBranch t ket s a.2) ≤ 1 ∧
      -w.eval (targetBranch t ket s a.2) ≤ 1) :
    w.eval (original H (expand ket s)) + -(δ * B) ≤ total m (fun a => price a.1) := by
  let x := original H (expand ket s)
  let y := mix m (outputBranch t ket s)
  have pay : w.eval y ≤ total m (fun a => price a.1) := by
    unfold y
    rw [weightedCorrect]
    exact mixBound w m _ test
  have estimate : w.eval (x + -y) ≤ δ * B := by
    have r := BoundLaws.mul nonneg (errorTransfer H q t ket s m hs size δ fit)
    rw [ProductLaws.comm B, ProductLaws.comm B] at r
    exact BoundLaws.trans (dual _) r
  have refund : y + (x + -y) = x := by
    rw [← SumLaws.assoc, SumLaws.comm y, cancelTail]
  have budget := BoundLaws.add pay estimate
  rw [← w.add, refund] at budget
  have deduction := BoundLaws.add budget (BoundLaws.refl (-(δ * B)))
  rw [cancelTail] at deduction
  exact deduction

end Duality

-- A bounded product evaluates the unsigned orbit sum even with duplicate images.
theorem boundedOrbitSum {I : Type u} (xs : List I) (coeff : I → Int) (flip : I → Bool)
    (w : Int) (same : ∀ i, i ∈ xs → aligned (flip i) (coeff i) = w)
    (copies weight : UInt64) (hc : copies.toNat = xs.length) (hw : weight.toNat = w.natAbs)
    (bound : xs.length * w.natAbs < 2 ^ 64) :
    (copies * weight).toNat = total xs (fun i => (coeff i).natAbs) := by
  rw [pauliOrbitWeightSum xs coeff flip w same, UInt64.toNat_mul, hc, hw]
  generalize xs.length * w.natAbs = k at bound ⊢
  cases k with
  | zero => rfl
  | succ k =>
    change (if 2 ^ 64 ≤ k + 1 then Nat.modCore (k + 1) (2 ^ 64) else k + 1) = k + 1
    split
    · exact False.elim (Nat.not_le_of_gt bound (by assumption))
    · rfl

end Encoding
