set_option genInjectivity false
set_option autoImplicit false

-- [trism-project] module Core.Word

/-!
# Core.Word — L0 Root Module (Zero Imports, Zero Axioms)

Unifies the `TrismCore`, `WordRecoveryBasis`, and `LeanWebPosetCore` Nat and
unboxed machine-word (`UInt8` / `UInt32` / `UInt64`) arithmetic bases into a
single zero-axiom root module.
-/

namespace Core.Word

/-! ## 1. Structural Nat Arithmetic & Division Primitives (Zero Axioms) -/

theorem ite_t {α : Type} {p : Prop} [inst : Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem ite_f {α : Type} {p : Prop} [inst : Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem rdistrib (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm _ _).trans
    ((Nat.mul_add _ _ _).trans
      (congr (congrArg Nat.add (Nat.mul_comm c a)) (Nat.mul_comm c b)))

theorem subTail (x : Nat) : (m : Nat) → (x + m) - m = x
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ_eq_sub ..).trans (subTail x m)

theorem putBack {m x : Nat} (h : m ≤ x) : (x - m) + m = x := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ n =>
    change (if m ≤ n + 1 then Nat.modCore (n + 1) m else n + 1) = n + 1
    exact ite_f (Nat.not_le_of_gt h) _ _

/-! ## 2. Unboxed UInt8 / UInt32 / UInt64 Non-Overflow & M5 Scalar Bridges -/

def noWrap64 (n : Nat) : Prop := n < 2 ^ 64

theorem u64_add_noWrap (a b : UInt64) (h : noWrap64 (a.toNat + b.toNat)) :
    (a + b).toNat = a.toNat + b.toNat := by
  change (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat
  exact modSmall h

end Core.Word

-- [trism-project] module Core.Algebra

/-!
# Core.Algebra — L0 Polymorphic Algebra & Quotient-Free Signed Pair `Rep`

Unifies `Law.Semi`, `Scalar.CRing`, `CoinArithmetic`, and `ForwardAlgebra`
into one zero-axiom upstream module over `Core.Word`.
-/

namespace Core.Algebra

open Core.Word

/-! ## 1. Polymorphic Semiring, Commutative Ring, and Ordered Ring (M1) -/

structure CRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def CRing.sub {α : Type} (R : CRing α) (a b : α) : α := R.add a (R.neg b)

theorem CRing.add_zero {α : Type} (R : CRing α) (a : α) : R.add a R.zero = a :=
  (R.add_comm a R.zero).trans (R.zero_add a)

theorem CRing.neg_add {α : Type} (R : CRing α) (a : α) : R.add (R.neg a) a = R.zero :=
  (R.add_comm (R.neg a) a).trans (R.add_neg a)

theorem CRing.mul_one {α : Type} (R : CRing α) (a : α) : R.mul a R.one = a :=
  (R.mul_comm a R.one).trans (R.one_mul a)

theorem CRing.right_distrib {α : Type} (R : CRing α) (a b c : α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem CRing.add_left_cancel {α : Type} (R : CRing α) {a b c : α}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

theorem CRing.mul_zero {α : Type} (R : CRing α) (a : α) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

theorem CRing.zero_mul {α : Type} (R : CRing α) (a : α) : R.mul R.zero a = R.zero :=
  (R.mul_comm R.zero a).trans (R.mul_zero a)

theorem CRing.sub_self {α : Type} (R : CRing α) (a : α) : R.sub a a = R.zero :=
  R.add_neg a

theorem CRing.sub_add_cancel {α : Type} (R : CRing α) (a b : α) :
    R.add (R.sub a b) b = a := by
  unfold CRing.sub
  rw [R.add_assoc, R.neg_add, R.add_zero]

theorem CRing.mul_neg {α : Type} (R : CRing α) (a b : α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

theorem CRing.neg_mul {α : Type} (R : CRing α) (a b : α) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

structure OrderedRing (α : Type) extends CRing α where
  le : α → α → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)

theorem OrderedRing.nonneg_sub_of_le {α : Type} (O : OrderedRing α) {a b : α}
    (h : O.le a b) : O.le O.zero (O.sub b a) := by
  have h1 := O.add_le_add_left (O.neg a) h
  rw [O.neg_add, O.add_comm] at h1
  exact h1

end Core.Algebra

-- [trism-project] module Core.IntervalWord

/-!
# Core.IntervalWord — L0 Continuum Bounds from Grid Evaluations and Word-Level Lifts

Part 1 bounds a piecewise affine function on a whole continuum by its finitely many
grid values, over any ordered commutative ring and without division. Part 2 is the
structural cover principle for interval partition trees. Part 3 states the exact
value semantics of C99 unsigned 32-bit bit tricks on `Core.Bits`: the branchless
equality mask `(low - 1u) >> 16`, the masked select `y ^ ((x ^ y) & mask)` and the
rotation `(x << (r & 31u)) | (x >> ((0u - r) & 31u))`, whose shift counts stay in
range for every `r`.
-/

namespace Core.IntervalWord

open Core.Word
open Core.Algebra

/-! ## 1. Convexity in an ordered commutative ring and the grid maximum -/

theorem le_of_sub_nonneg {α : Type} (O : OrderedRing α) {x y : α}
    (h : O.le O.zero (O.sub y x)) : O.le x y := by
  have t := O.add_le_add_left x h
  rw [O.add_zero, O.add_comm x (O.sub y x), O.sub_add_cancel] at t
  exact t

theorem add_le_add {α : Type} (O : OrderedRing α) {a b c d : α}
    (h1 : O.le a b) (h2 : O.le c d) : O.le (O.add a c) (O.add b d) := by
  have t2 := O.add_le_add_left d h1
  rw [O.add_comm d a, O.add_comm d b] at t2
  exact O.le_trans (O.add_le_add_left a h2) t2

theorem mul_le_mul_left {α : Type} (O : OrderedRing α) {a b c : α}
    (hc : O.le O.zero c) (h : O.le a b) : O.le (O.mul c a) (O.mul c b) := by
  have e : O.mul c (O.sub b a) = O.sub (O.mul c b) (O.mul c a) := by
    unfold CRing.sub
    rw [O.left_distrib, O.mul_neg]
  have t := O.mul_nonneg hc (O.nonneg_sub_of_le h)
  rw [e] at t
  exact le_of_sub_nonneg O t

end Core.IntervalWord

-- [trism-project] module Core.StepConv

/-!
# Core.StepConv — L0 autoconvolution of a signed step function, at every shift

A step function with `n` equal cells of width `w` and heights `h_i = p_i - q_i` (two lists
of natural numbers) has the autoconvolution

    (f * f)((k + θ) w) = w ((1 - θ) c_(k-1) + θ c_k),      c_m = h_0 h_m + ... + h_m h_0,

because the overlap of two cells is a tent of the shift. The module proves, in every ordered
commutative ring, that integer facts about the knots `c_m` bound that profile at every shift,
and that the bound relative to the squared area is decided by one integer inequality. It also
proves the truth of the word kernels a machine checker runs on the same knots.
-/

namespace Core.StepConv

open Core.Word
open Core.Algebra
open Core.IntervalWord

/-! ## 1. Ring identities used below -/

theorem neg_neg {α : Type} (R : CRing α) (a : α) : R.neg (R.neg a) = a :=
  R.add_left_cancel (a := R.neg a) ((R.add_neg (R.neg a)).trans (R.neg_add a).symm)

theorem add4R {α : Type} (R : CRing α) (a b c d : α) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

theorem neg_add_distrib {α : Type} (R : CRing α) (a b : α) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) :=
  R.add_left_cancel (a := R.add a b) ((R.add_neg (R.add a b)).trans (by
    rw [add4R, R.add_neg, R.add_neg, R.zero_add]))

theorem neg_zero {α : Type} (R : CRing α) : R.neg R.zero = R.zero :=
  ((R.zero_add (R.neg R.zero)).symm).trans (R.add_neg R.zero)

theorem add4R' {α : Type} (R : CRing α) (a b c d : α) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a d) (R.add b c) :=
  (congrArg (R.add (R.add a b)) (R.add_comm c d)).trans (add4R R a b d c)

/-- `(a - b) (c - d) = (a c + b d) - (a d + b c)`. -/
theorem sub_mul_sub {α : Type} (R : CRing α) (a b c d : α) :
    R.mul (R.sub a b) (R.sub c d) =
      R.sub (R.add (R.mul a c) (R.mul b d)) (R.add (R.mul a d) (R.mul b c)) := by
  unfold CRing.sub
  rw [R.right_distrib, R.left_distrib, R.left_distrib, R.mul_neg, R.neg_mul, R.neg_mul, R.mul_neg,
    neg_neg, neg_add_distrib]
  exact add4R' R _ _ _ _

/-! ## 2. Order moves -/

theorem neg_le_neg {α : Type} (O : OrderedRing α) {a b : α} (h : O.le a b) :
    O.le (O.neg b) (O.neg a) := by
  have eL : O.add (O.add (O.neg a) (O.neg b)) a = O.neg b := by
    rw [O.add_comm (O.neg a) (O.neg b), O.add_assoc, O.neg_add, O.add_zero]
  have eR : O.add (O.add (O.neg a) (O.neg b)) b = O.neg a := by
    rw [O.add_assoc, O.neg_add, O.add_zero]
  have v := O.add_le_add_left (O.add (O.neg a) (O.neg b)) h
  rw [eL, eR] at v
  exact v

/-! ## 3. Natural numbers and finite sums in an ordered ring -/

/-- The image of a natural number: `1 + ... + 1`. -/
def natCast {α : Type} (O : OrderedRing α) : Nat → α
  | 0 => O.zero
  | n + 1 => O.add (natCast O n) O.one

theorem cast_add {α : Type} (O : OrderedRing α) (a : Nat) :
    ∀ b, natCast O (a + b) = O.add (natCast O a) (natCast O b)
  | 0 => (O.add_zero _).symm
  | b + 1 => by
    show O.add (natCast O (a + b)) O.one = O.add (natCast O a) (O.add (natCast O b) O.one)
    rw [cast_add O a b, O.add_assoc]

theorem cast_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) :
    ∀ n, O.le O.zero (natCast O n)
  | 0 => O.le_refl _
  | n + 1 => by
    have t := add_le_add O (cast_nonneg O h01 n) h01
    rw [O.zero_add] at t
    exact t

/-- The embedding is monotone as soon as `0 ≤ 1`. -/
theorem cast_le {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) {a b : Nat}
    (h : a ≤ b) : O.le (natCast O a) (natCast O b) := by
  have t := O.add_le_add_left (natCast O a) (cast_nonneg O h01 (b - a))
  rw [O.add_zero, ← cast_add, Nat.add_comm, putBack h] at t
  exact t

/-! ## 6. From the words of a checker to every shift (M7) -/

/-- The integers a list of words stands for. -/
noncomputable def natsOf : List UInt64 → List Nat
  | [] => []
  | a :: as => a.toNat :: natsOf as

end Core.StepConv

-- [trism-project] module Core.ChebBound

/-!
# Core.ChebBound — L0 Chebyshev envelope: a polynomial is bounded below by its coefficients

A polynomial written in the Chebyshev basis, `c_0 T_0(z) + c_1 T_1(z) + ... + c_n T_n(z)` with
integer coefficients, is at least `c_0 - (|c_1| + ... + |c_n|)` wherever `z * z ≤ 1`, because
every `T_k` stays in `[-1, 1]` there. The module proves this in every linearly ordered
commutative ring, without trigonometry:

* `T_k` and `V_k = U_(k-1)` are generated together by `T' = z T - s V`, `V' = z V + T` with
  `s = 1 - z * z`, and this step keeps `T * T + s * (V * V)` equal to one;
* so `T * T ≤ 1` as soon as `0 ≤ s`, and a square at most one lies in `[-1, 1]`;
* one comparison of natural numbers, `|c_1| + ... + |c_n| ≤ c_0`, therefore decides that the
  polynomial is nonnegative on the whole interval.

The module also gives the word kernels a machine checker runs on the leading words of the same
coefficients, their truth on all words, and the way from those words to the inequality.
-/

namespace Core.ChebBound

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv

/-! ## 1. Squares in a linearly ordered commutative ring -/

/-- The order is linear: every element is comparable with zero. -/
def Linear {α : Type} (O : OrderedRing α) : Prop :=
  ∀ x : α, O.le O.zero x ∨ O.le x O.zero

theorem nonneg_neg {α : Type} (O : OrderedRing α) {x : α} (h : O.le x O.zero) :
    O.le O.zero (O.neg x) := by
  have t := neg_le_neg O h
  rw [neg_zero] at t
  exact t

/-- In a linear order every square is nonnegative. -/
theorem sq_nonneg {α : Type} (O : OrderedRing α) (hlin : Linear O) (x : α) :
    O.le O.zero (O.mul x x) :=
  Or.elim (hlin x) (fun h => O.mul_nonneg h h) (fun h => by
    have t := O.mul_nonneg (nonneg_neg O h) (nonneg_neg O h)
    rw [O.neg_mul, O.mul_neg, neg_neg] at t
    exact t)

/-- `(x - y) (x - y) = (x x + y y) - (x y + x y)`. -/
theorem sq_sub {α : Type} (R : CRing α) (x y : α) :
    R.mul (R.sub x y) (R.sub x y) =
      R.sub (R.add (R.mul x x) (R.mul y y)) (R.add (R.mul x y) (R.mul x y)) := by
  rw [sub_mul_sub, R.mul_comm y x]

/-- `(x + y) (x + y) = (x x + y y) + (x y + x y)`. -/
theorem sq_add {α : Type} (R : CRing α) (x y : α) :
    R.mul (R.add x y) (R.add x y) =
      R.add (R.add (R.mul x x) (R.mul y y)) (R.add (R.mul x y) (R.mul x y)) := by
  rw [R.right_distrib, R.left_distrib, R.left_distrib, R.mul_comm y x]
  exact add4R' R _ _ _ _

/-- If twice an element is nonnegative, so is the element. -/
theorem nonneg_of_double {α : Type} (O : OrderedRing α) (hlin : Linear O) {u : α}
    (h : O.le O.zero (O.add u u)) : O.le O.zero u :=
  Or.elim (hlin u) id (fun hu => by
    have t := O.add_le_add_left u hu
    rw [O.add_zero] at t
    exact O.le_trans h t)

/-- `(1 + 1) - (x + x) = (1 - x) + (1 - x)`. -/
theorem two_sub_double {α : Type} (R : CRing α) (x : α) :
    R.sub (R.add R.one R.one) (R.add x x) = R.add (R.sub R.one x) (R.sub R.one x) := by
  unfold CRing.sub
  rw [neg_add_distrib]
  exact add4R R _ _ _ _

/-- A square at most one comes from an element at most one. -/
theorem le_one_of_sq {α : Type} (O : OrderedRing α) (hlin : Linear O) {x : α}
    (h : O.le (O.mul x x) O.one) : O.le x O.one := by
  have s := sq_nonneg O hlin (O.sub O.one x)
  rw [sq_sub, O.one_mul, O.one_mul] at s
  have up : O.le (O.sub (O.add O.one (O.mul x x)) (O.add x x))
      (O.sub (O.add O.one O.one) (O.add x x)) := by
    unfold CRing.sub
    have t := O.add_le_add_left (O.neg (O.add x x)) (O.add_le_add_left O.one h)
    rw [O.add_comm (O.neg (O.add x x)), O.add_comm (O.neg (O.add x x))] at t
    exact t
  have d := O.le_trans s up
  rw [two_sub_double] at d
  exact le_of_sub_nonneg O (nonneg_of_double O hlin d)

/-- A square at most one comes from an element at least minus one. -/
theorem neg_one_le_of_sq {α : Type} (O : OrderedRing α) (hlin : Linear O) {x : α}
    (h : O.le (O.mul x x) O.one) : O.le (O.neg O.one) x := by
  have h' : O.le (O.mul (O.neg x) (O.neg x)) O.one := by
    rw [O.neg_mul, O.mul_neg, neg_neg]
    exact h
  have t := neg_le_neg O (le_one_of_sq O hlin h')
  rw [neg_neg] at t
  exact t

/-! ## 2. The Chebyshev step and its invariant -/

/-- `(a b) (c d) = (a c) (b d)`. -/
theorem mul4 {α : Type} (R : CRing α) (a b c d : α) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc]

/-- `(A - B) + (C + B) = A + C`. -/
theorem sub_add_cancel_mid {α : Type} (R : CRing α) (A B C : α) :
    R.add (R.sub A B) (R.add C B) = R.add A C := by
  unfold CRing.sub
  rw [add4R, R.neg_add, R.add_zero]

/-- The next first-kind value: `z T - s V`. -/
def stepT {α : Type} (R : CRing α) (z s T V : α) : α := R.sub (R.mul z T) (R.mul s V)

/-- The next second-kind value: `z V + T`. -/
def stepV {α : Type} (R : CRing α) (z T V : α) : α := R.add (R.mul z V) T

/-- The quantity the step preserves: `T T + s (V V)`. -/
def norm {α : Type} (R : CRing α) (s T V : α) : α := R.add (R.mul T T) (R.mul s (R.mul V V))

/-- M1. With `z z + s = 1` the Chebyshev step preserves `T T + s (V V)`. -/
theorem norm_step {α : Type} (R : CRing α) (z s T V : α) (hs : R.add (R.mul z z) s = R.one) :
    norm R s (stepT R z s T V) (stepV R z T V) = norm R s T V := by
  unfold norm stepT stepV
  have cross : R.mul (R.mul z T) (R.mul s V) = R.mul s (R.mul (R.mul z V) T) := by
    rw [R.mul_comm (R.mul z T) (R.mul s V), R.mul_assoc s V (R.mul z T), ← R.mul_assoc V z T,
      R.mul_comm V z]
  have e1 : R.add (R.mul (R.mul z T) (R.mul z T)) (R.mul s (R.mul T T)) = R.mul T T := by
    rw [mul4, ← R.right_distrib, hs, R.one_mul]
  have e2 : R.add (R.mul (R.mul s V) (R.mul s V)) (R.mul s (R.mul (R.mul z V) (R.mul z V))) =
      R.mul s (R.mul V V) := by
    rw [R.mul_assoc s V (R.mul s V), ← R.left_distrib, R.mul_comm V (R.mul s V), R.mul_assoc s V V,
      mul4 R z V z V, ← R.right_distrib, R.add_comm s (R.mul z z), hs, R.one_mul]
  rw [sq_sub, sq_add, R.left_distrib, R.left_distrib, R.left_distrib, cross, sub_add_cancel_mid,
    add4R', e1, R.add_comm (R.mul (R.mul s V) (R.mul s V)), R.add_comm (R.mul s (R.mul (R.mul z V) (R.mul z V))),
    e2]

/-- From the invariant: the first-kind value has a square at most one. -/
theorem sq_le_one_of_norm {α : Type} (O : OrderedRing α) (hlin : Linear O) {s T V : α}
    (hs : O.le O.zero s) (hn : norm O.toCRing s T V = O.one) : O.le (O.mul T T) O.one := by
  have t := O.add_le_add_left (O.mul T T) (O.mul_nonneg hs (sq_nonneg O hlin V))
  rw [O.add_zero] at t
  exact hn ▸ t

/-! ## 3. Integer coefficients in the ring -/

/-- The image of an integer. -/
def intCast {α : Type} (O : OrderedRing α) : Int → α
  | Int.ofNat n => natCast O n
  | Int.negSucc n => O.neg (natCast O (n + 1))

/-- The absolute value of an integer as a natural number. -/
def absI : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

/-- `|c_0| + |c_1| + ...`. -/
def absSum : List Int → Nat
  | [] => 0
  | c :: cs => absI c + absSum cs

/-- A coefficient times a value in `[-1, 1]` is at least minus the absolute value. -/
theorem term_ge {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (c : Int) {T : α}
    (hlo : O.le (O.neg O.one) T) (hhi : O.le T O.one) :
    O.le (O.neg (natCast O (absI c))) (O.mul (intCast O c) T) := by
  cases c with
  | ofNat n =>
    have t := mul_le_mul_left O (cast_nonneg O h01 n) hlo
    rw [O.mul_neg, O.mul_one] at t
    exact t
  | negSucc n =>
    have t := neg_le_neg O (mul_le_mul_left O (cast_nonneg O h01 (n + 1)) hhi)
    rw [O.mul_one] at t
    show O.le (O.neg (natCast O (n + 1))) (O.mul (O.neg (natCast O (n + 1))) T)
    rw [O.neg_mul]
    exact t

/-! ## 4. The Chebyshev sum and its envelope -/

/-- `c_0 T + c_1 T' + c_2 T'' + ...` along the Chebyshev step started at `(T, V)`. -/
def chebFrom {α : Type} (O : OrderedRing α) (z s : α) : α → α → List Int → α
  | _, _, [] => O.zero
  | T, V, c :: cs =>
    O.add (O.mul (intCast O c) T) (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) cs)

/-- The polynomial `c_0 T_0(z) + c_1 T_1(z) + ... + c_n T_n(z)`. -/
def chebSum {α : Type} (O : OrderedRing α) (z : α) (cs : List Int) : α :=
  chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero cs

/-- M3. Along the step, from any state on the invariant, the sum is at least minus the sum
    of the absolute values of the coefficients. -/
theorem chebFrom_ge {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (hlin : Linear O)
    (z s : α) (hzs : O.add (O.mul z z) s = O.one) (hs : O.le O.zero s) :
    ∀ (cs : List Int) (T V : α), norm O.toCRing s T V = O.one →
      O.le (O.neg (natCast O (absSum cs))) (chebFrom O z s T V cs) := by
  intro cs
  induction cs with
  | nil =>
    intro T V _
    show O.le (O.neg O.zero) O.zero
    rw [neg_zero]
    exact O.le_refl _
  | cons c cs ih =>
    intro T V hn
    have hsq := sq_le_one_of_norm O hlin hs hn
    have h1 := term_ge O h01 c (neg_one_le_of_sq O hlin hsq) (le_one_of_sq O hlin hsq)
    have h2 := ih (stepT O.toCRing z s T V) (stepV O.toCRing z T V)
      ((norm_step O.toCRing z s T V hzs).trans hn)
    have t := add_le_add O h1 h2
    rw [← neg_add_distrib, ← cast_add] at t
    exact t

theorem norm_start {α : Type} (R : CRing α) (s : α) : norm R s R.one R.zero = R.one := by
  unfold norm
  rw [R.one_mul, R.mul_zero, R.mul_zero, R.add_zero]

/-- The test: the leading coefficient is a natural number that covers the absolute values of
    all the others. -/
noncomputable def chebOk : List Int → Bool
  | [] => true
  | c :: cs =>
    match c with
    | Int.ofNat p => Nat.ble (absSum cs) p
    | Int.negSucc _ => false

/-- M1/M3. The Chebyshev envelope, for every list of integer coefficients, every linearly
    ordered commutative ring with `0 ≤ 1` and every `z` with `z z ≤ 1`: if the leading
    coefficient covers the absolute values of the others, the polynomial is nonnegative. -/
theorem cheb_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (hlin : Linear O)
    (cs : List Int) (hok : chebOk cs = true) (z : α) (hz : O.le (O.mul z z) O.one) :
    O.le O.zero (chebSum O z cs) := by
  cases cs with
  | nil => exact O.le_refl _
  | cons c cs =>
    cases c with
    | negSucc n => exact Bool.noConfusion hok
    | ofNat p =>
      have hle : absSum cs ≤ p := Nat.le_of_ble_eq_true hok
      have hzs : O.add (O.mul z z) (O.sub O.one (O.mul z z)) = O.one := by
        rw [O.add_comm]
        exact O.sub_add_cancel O.one (O.mul z z)
      have hs : O.le O.zero (O.sub O.one (O.mul z z)) := O.nonneg_sub_of_le hz
      have rest := chebFrom_ge O h01 hlin z (O.sub O.one (O.mul z z)) hzs hs cs
        (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero) (stepV O.toCRing z O.one O.zero)
        ((norm_step O.toCRing z _ O.one O.zero hzs).trans (norm_start O.toCRing _))
      have lead := O.nonneg_sub_of_le (cast_le O h01 hle)
      have t := O.add_le_add_left (natCast O p) rest
      show O.le O.zero (O.add (O.mul (natCast O p) O.one) _)
      rw [O.mul_one]
      exact O.le_trans lead t

/-! ## 5. The envelope is attained (M2) -/

/-- At `z = 1` every Chebyshev value is one: the state stays `(1, k)`. -/
theorem chebFrom_at_one {α : Type} (O : OrderedRing α) :
    ∀ (cs : List Int) (V : α),
      chebFrom O O.one O.zero O.one V cs = (cs.foldr (fun c acc => O.add (intCast O c) acc) O.zero) := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro V
    have eT : stepT O.toCRing O.one O.zero O.one V = O.one := by
      unfold stepT CRing.sub
      rw [O.one_mul, O.zero_mul, neg_zero, O.add_zero]
    show O.add (O.mul (intCast O c) O.one) (chebFrom O O.one O.zero (stepT O.toCRing O.one O.zero O.one V)
      (stepV O.toCRing O.one O.one V) cs) = O.add (intCast O c) _
    rw [eT, O.mul_one, ih]

/-- M2. For `p - q T_1` the envelope `p - q` is the value at `z = 1`: it cannot be raised. -/
theorem envelope_attained {α : Type} (O : OrderedRing α) (p q : Nat) :
    chebSum O O.one [Int.ofNat p, Int.negSucc q] = O.sub (natCast O p) (natCast O (q + 1)) := by
  have e : O.sub O.one (O.mul O.one O.one) = O.zero := by
    rw [O.one_mul]
    exact O.sub_self O.one
  unfold chebSum
  rw [e, chebFrom_at_one]
  show O.add (natCast O p) (O.add (O.neg (natCast O (q + 1))) O.zero) = _
  rw [O.add_zero]
  rfl

/-- M2. The test is exact on two coefficients of this shape: it passes iff `q + 1 ≤ p`. -/
theorem chebOk_two_iff (p q : Nat) : chebOk [Int.ofNat p, Int.negSucc q] = true ↔ q + 1 ≤ p :=
  ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩

/-! ## 6. Leading words: the kernels of a machine checker (M5, M6) and the way back (M7) -/

/-- M5. One step of the leading-word test: the accumulator plus a leading word plus one. -/
def envStepWord (acc h : UInt64) : UInt64 := acc + h + 1

/-- M5. The comparison at the end: 1 if the accumulated words fit under the leading word. -/
def envOkWord (acc h0 : UInt64) : UInt64 := if acc ≤ h0 then 1 else 0

/-- The accumulator after a list of leading words. -/
noncomputable def envAcc : List UInt64 → UInt64 → UInt64
  | [], acc => acc
  | h :: hs, acc => envAcc hs (envStepWord acc h)

/-- The integer the accumulator stands for. -/
def envSum : List UInt64 → Nat
  | [] => 0
  | h :: hs => h.toNat + 1 + envSum hs

/-- M5. One step of the checker is one call of the kernel. -/
theorem envAcc_step (h : UInt64) (hs : List UInt64) (acc : UInt64) :
    envAcc (h :: hs) acc = envAcc hs (envStepWord acc h) := rfl

/-- M6. On all words whose total fits in 64 bits the accumulator is the integer sum. -/
theorem envAcc_exact : ∀ (hs : List UInt64) (acc : UInt64),
    noWrap64 (acc.toNat + envSum hs) → (envAcc hs acc).toNat = acc.toNat + envSum hs
  | [], _, _ => rfl
  | h :: hs, acc, hfit => by
    have hfit0 : noWrap64 (acc.toNat + (h.toNat + 1 + envSum hs)) := hfit
    have hfit' : noWrap64 (acc.toNat + h.toNat + 1 + envSum hs) := by
      rw [Nat.add_assoc acc.toNat h.toNat 1, Nat.add_assoc acc.toNat (h.toNat + 1)]
      exact hfit0
    have h1 : noWrap64 (acc.toNat + h.toNat) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hfit'
    have e1 := u64_add_noWrap acc h h1
    have h2 : noWrap64 ((acc + h).toNat + (1 : UInt64).toNat) := by
      rw [e1]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit'
    have e2 := u64_add_noWrap (acc + h) 1 h2
    rw [e1] at e2
    have e3 : (envStepWord acc h).toNat = acc.toNat + h.toNat + 1 := e2
    rw [envAcc_step, envAcc_exact hs (envStepWord acc h) (by rw [e3]; exact hfit'), e3]
    show acc.toNat + h.toNat + 1 + envSum hs = acc.toNat + (h.toNat + 1 + envSum hs)
    rw [Nat.add_assoc acc.toNat h.toNat 1, Nat.add_assoc acc.toNat (h.toNat + 1)]

/-- M6. The comparison kernel answers 1 exactly when the accumulator is at most the word. -/
theorem envOkWord_one_iff (acc h0 : UInt64) : envOkWord acc h0 = 1 ↔ acc.toNat ≤ h0.toNat := by
  unfold envOkWord
  constructor
  · intro h
    by_cases c : acc ≤ h0
    · exact UInt64.le_iff_toNat_le.mp c
    · rw [ite_f c] at h
      exact absurd h (by decide)
  · intro h
    rw [ite_t (UInt64.le_iff_toNat_le.mpr h)]

/-- Each coefficient lies under its leading word: `|c_k| < (h_k + 1) 2^e`. -/
def Under (e : Nat) : List Int → List UInt64 → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, h :: hs => absI c < (h.toNat + 1) * 2 ^ e ∧ Under e cs hs

theorem absSum_le_env (e : Nat) : ∀ (cs : List Int) (hs : List UInt64), Under e cs hs →
    absSum cs ≤ envSum hs * 2 ^ e
  | [], [], _ => Nat.zero_le _
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | c :: cs, h :: hs, hu => by
    show absI c + absSum cs ≤ (h.toNat + 1 + envSum hs) * 2 ^ e
    rw [rdistrib]
    exact Nat.add_le_add (Nat.le_of_lt hu.1) (absSum_le_env e cs hs hu.2)

/-- M7. From the words of a checker to the inequality: if the leading word `h0` of a natural
    leading coefficient `p` (so `h0 2^e ≤ p`) covers the accumulated leading words of the other
    coefficients, the test passes, hence the polynomial is nonnegative wherever `z z ≤ 1`. -/
theorem words_cheb_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (hlin : Linear O) (e p : Nat) (cs : List Int) (h0 : UInt64) (hs : List UInt64)
    (hlead : h0.toNat * 2 ^ e ≤ p) (hunder : Under e cs hs) (hfit : noWrap64 (envSum hs))
    (hword : envOkWord (envAcc hs 0) h0 = 1) (z : α) (hz : O.le (O.mul z z) O.one) :
    O.le O.zero (chebSum O z (Int.ofNat p :: cs)) := by
  have hacc : (envAcc hs 0).toNat = envSum hs := by
    have t := envAcc_exact hs 0 (by
      show noWrap64 (0 + envSum hs)
      rw [Nat.zero_add]
      exact hfit)
    rw [t]
    exact Nat.zero_add _
  have hle : envSum hs ≤ h0.toNat := hacc ▸ (envOkWord_one_iff (envAcc hs 0) h0).mp hword
  have hsum : absSum cs ≤ p :=
    Nat.le_trans (absSum_le_env e cs hs hunder)
      (Nat.le_trans (Nat.mul_le_mul_right (2 ^ e) hle) hlead)
  exact cheb_nonneg O h01 hlin (Int.ofNat p :: cs) (Nat.ble_eq_true_of_le hsum) z hz

/-! ## 7. Leading words as natural numbers: the form the kernel reads from a certificate -/

/-- Each coefficient lies under its leading word: `|c_k| < (h_k + 1) 2^e`. -/
def UnderN (e : Nat) : List Int → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, h :: hs => absI c < (h + 1) * 2 ^ e ∧ UnderN e cs hs

/-- `(h_1 + 1) + (h_2 + 1) + ...`: what the other coefficients can add up to, in units of `2^e`. -/
def capSum : List Nat → Nat
  | [] => 0
  | h :: hs => h + 1 + capSum hs

theorem absSum_le_cap (e : Nat) : ∀ (cs : List Int) (hs : List Nat), UnderN e cs hs →
    absSum cs ≤ capSum hs * 2 ^ e
  | [], [], _ => Nat.zero_le _
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | c :: cs, h :: hs, hu => by
    show absI c + absSum cs ≤ (h + 1 + capSum hs) * 2 ^ e
    rw [rdistrib]
    exact Nat.add_le_add (Nat.le_of_lt hu.1) (absSum_le_cap e cs hs hu.2)

/-- M3. Leading words decide the sign: if the leading word `h0` of a natural leading coefficient
    `p` covers the caps of all other coefficients, every integer polynomial under those words is
    nonnegative wherever `z z ≤ 1`. -/
theorem leading_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (hlin : Linear O)
    (e p h0 : Nat) (cs : List Int) (hs : List Nat) (hlead : h0 * 2 ^ e ≤ p)
    (hunder : UnderN e cs hs) (hcap : capSum hs ≤ h0) (z : α) (hz : O.le (O.mul z z) O.one) :
    O.le O.zero (chebSum O z (Int.ofNat p :: cs)) :=
  cheb_nonneg O h01 hlin (Int.ofNat p :: cs)
    (Nat.ble_eq_true_of_le (Nat.le_trans (absSum_le_cap e cs hs hunder)
      (Nat.le_trans (Nat.mul_le_mul_right (2 ^ e) hcap) hlead))) z hz

/-- The words of a checker and the natural numbers they stand for give the same cap. -/
theorem envSum_eq_cap : ∀ hs : List UInt64, envSum hs = capSum (natsOf hs)
  | [] => rfl
  | h :: hs => by
    show h.toNat + 1 + envSum hs = h.toNat + 1 + capSum (natsOf hs)
    rw [envSum_eq_cap hs]

end Core.ChebBound

-- [trism-project] module Core.AcorrCert

/-!
# Core.AcorrCert — L0 autocorrelation certificates of a spike plus a piecewise polynomial

A measure `a δ_0 + b(x) dx` with `b` a piecewise polynomial on `[t0, 1]` has, away from the
origin, the autocorrelation density

    Φ(t) = a b(t) + A(t),        A(t) = ∫ b(x) b(x + t) dx .

`A` is again piecewise polynomial. With the jump polynomials `J_i` of `b` at its breakpoints
`s_i` (the difference of the two adjacent pieces, both written around `s_i`),

    A(t) = Σ_{s_i - s_j ≥ t} K_ij(t - (s_i - s_j)),
    K_ij(w) = Σ_{k,l} k! J_i[k] (-1)^l l! J_j[l] w^(k+l+1) / (k+l+1)! ,

because the convolution of `u^k / k!` and `u^l / l!` on `[0, w]` is `w^(k+l+1) / (k+l+1)!`.

This module is the integer program that turns the coefficients of `b` into certificates: for
each interval between consecutive differences `s_i - s_j` it forms `Φ - c M^2` (`M = a + ∫ b`,
`c` the claimed bound, everything multiplied by one positive integer), rewrites it in the
Chebyshev basis of that interval, and tests it with `Core.ChebBound.chebOk`. All arithmetic is
on integers; no rounding occurs anywhere.

Products, shifts `u ↦ u + h` and Chebyshev expansions of polynomials are taken through values:
a polynomial with integer coefficients below `2^(wd-1)` in absolute value is the same thing as
its value at `x = 2^wd`, the coefficients being the digits of that value in base `x` when digits
are taken in `[-x/2, x/2)`. The value of a product is the product of the values, the value of
`c(u + h)` is `c(x + h)`, and with `ζ = (x + 1/x) / 2` the Chebyshev polynomial `T_k(ζ)` is
`(x^k + x^(-k)) / 2`, so a Chebyshev expansion is read off the digits of a value as well. A
multiplication by a power of `x` is a bit shift; the only products of two long numbers are those
of the pair kernels. The width `wd` is part of the witness; the digits are the coefficients as
soon as `wd - 1` exceeds the bit length of every coefficient that is written or read back.

The passage from the integral to the formula above is classical calculus, and the bound on the
coefficients that makes the digits right is a property of the particular witness; neither is a
theorem of this file.
-/

namespace Core.AcorrCert

open Core.Algebra
open Core.StepConv
open Core.ChebBound

/-! ## 1. Integer polynomials: coefficient lists and values at a power of two -/

/-- Coefficientwise sum; the longer list keeps its tail. -/
noncomputable def addP : List Int → List Int → List Int
  | [], q => q
  | a :: as, q =>
    match q with
    | [] => a :: as
    | b :: bs => Int.add a b :: addP as bs

/-- Every coefficient times `c`. -/
noncomputable def scaleP (c : Int) : List Int → List Int
  | [] => []
  | a :: as => Int.mul c a :: scaleP c as

/-- Every coefficient negated. -/
noncomputable def negP : List Int → List Int
  | [] => []
  | a :: as => Int.neg a :: negP as

/-- Coefficientwise product of two lists. -/
noncomputable def zipMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q =>
    match q with
    | [] => []
    | b :: bs => Int.mul a b :: zipMul as bs

/-- Signs `+, -, +, ...` when started with `false`. -/
noncomputable def altP : List Int → Bool → List Int
  | [] => fun _ => []
  | a :: as => fun neg =>
    (match neg with
     | false => a
     | true => Int.neg a) :: altP as (!neg)

noncomputable def lenL : List Int → Nat
  | [] => 0
  | _ :: t => lenL t + 1

noncomputable def revI : List Int → List Int → List Int
  | [] => fun acc => acc
  | a :: as => fun acc => revI as (a :: acc)

/-- Value at `x`. -/
noncomputable def horner (x : Int) : List Int → Int
  | [] => Int.ofNat 0
  | c :: cs => Int.add c (Int.mul x (horner x cs))

noncomputable def pow2 (e : Nat) : Int := Int.ofNat (Nat.shiftLeft 1 e)

/-- `v 2^e`. -/
noncomputable def shl (v : Int) (e : Nat) : Int :=
  match v with
  | Int.ofNat a => Int.ofNat (Nat.shiftLeft a e)
  | Int.negSucc a => Int.negSucc (Nat.sub (Nat.shiftLeft (Nat.add a 1) e) 1)

/-- `2^(wd-1) (1 + 2^wd + ... + 2^(wd (n-1)))`. Added to a number whose `n` digits in base
    `2^wd` lie in `[-2^(wd-1), 2^(wd-1))`, it turns them into ordinary digits. -/
noncomputable def offset (wd : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (Nat.shiftLeft 1 (wd - 1)) (Nat.shiftLeft (offset wd n) wd)

noncomputable def natOf : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

/-- The `n` lowest digits of `x` in base `2^wd`, lowest first, each minus `2^(wd-1)`. -/
noncomputable def peel (wd : Nat) : Nat → Nat → List Int
  | 0 => fun _ => []
  | n + 1 => fun x =>
    Int.sub (Int.ofNat (Nat.sub x (Nat.shiftLeft (Nat.shiftRight x wd) wd))) (pow2 (wd - 1)) ::
      peel wd n (Nat.shiftRight x wd)

/-- The `n` lowest of the `m` digits of `v` in base `2^wd`, digits taken in
    `[-2^(wd-1), 2^(wd-1))`: the `n` lowest coefficients of the polynomial with `m` coefficients
    whose value at `2^wd` is `v`. -/
noncomputable def digits (wd m n : Nat) (v : Int) : List Int :=
  peel wd n (natOf (Int.add v (Int.ofNat (offset wd m))))

/-- `Σ_k (c_k + 2^(wd-1)) 2^(wd k)`: the digits of the list, written one above the other. -/
noncomputable def packN (wd : Nat) : List Int → Nat
  | [] => 0
  | c :: cs => Nat.add (natOf (Int.add c (pow2 (wd - 1)))) (Nat.shiftLeft (packN wd cs) wd)

/-- The value of the list at `2^wd`; `digits` reads the list back from it. -/
noncomputable def pack (wd : Nat) (c : List Int) : Int :=
  Int.sub (Int.ofNat (packN wd c)) (Int.ofNat (offset wd (lenL c)))

/-- The value `c(2^wd + h)` of `c(u + h)` at `2^wd`, by Horner with
    `(2^wd + h) v = v 2^wd + h v`. -/
noncomputable def shiftV (wd : Nat) (h : Int) : List Int → Int
  | [] => Int.ofNat 0
  | c :: cs => Int.add c (Int.add (shl (shiftV wd h cs) wd) (Int.mul h (shiftV wd h cs)))

/-- The coefficients of `c(u + h)`, read off its value `c(2^wd + h)`. -/
noncomputable def shiftP (wd : Nat) (h : Int) (c : List Int) : List Int :=
  digits wd (lenL c) (lenL c) (shiftV wd h c)

/-! ## 2. Comparisons of integers as Booleans -/

noncomputable def leI : Int → Int → Bool
  | Int.ofNat a => fun y =>
    match y with
    | Int.ofNat b => Nat.ble a b
    | Int.negSucc _ => false
  | Int.negSucc a => fun y =>
    match y with
    | Int.ofNat _ => true
    | Int.negSucc b => Nat.ble b a

noncomputable def eqI : Int → Int → Bool
  | Int.ofNat a => fun y =>
    match y with
    | Int.ofNat b => Nat.beq a b
    | Int.negSucc _ => false
  | Int.negSucc a => fun y =>
    match y with
    | Int.ofNat _ => false
    | Int.negSucc b => Nat.beq a b

/-- Strictly increasing. -/
noncomputable def incr : List Int → Bool
  | [] => true
  | a :: as =>
    match as with
    | [] => true
    | b :: _ => (leI (Int.add a (Int.ofNat 1)) b) && incr as

/-! ## 3. Chebyshev form on an interval -/

/-- Horner for `r(Z)` with `4 Z = w (2 ζ + s2)`, on values at `x = 2^wd`: since
    `2 ζ = x + 1/x`, `4 Z x = w (x^2 + s2 x + 1)`. For `r` of degree `n` the first component is
    the value of `x^n 4^n r(Z)`, by `B_k = (4 x)^(n-k) r_k + w (x^2 + s2 x + 1) B_(k+1)`; the
    second is `(n + 1) (wd + 2)`, the exponent of `(4 x)^(n+1)`. -/
noncomputable def chebV (wd : Nat) (w s2 : Int) : List Int → Int × Nat
  | [] => (Int.ofNat 0, 0)
  | v :: vs =>
    match chebV wd w s2 vs with
    | (acc, e) =>
      (Int.add (shl v e)
        (Int.mul w (Int.add (Int.add (shl acc (2 * wd)) (Int.mul s2 (shl acc wd))) acc)),
       e + (wd + 2))

/-- For `r` of degree `n`: `4^n` times the Chebyshev coefficients of `r(Z)`, `Z = w (ζ + σ) / 2`,
    `s2 = 2 σ`. The value of `x^n 4^n r(Z)` has the digits `d_n, ..., d_1, d_0, d_1, ..., d_n`,
    where `4^n r(Z) = d_0 + Σ_k d_k (x^k + x^(-k)) = d_0 T_0 + Σ_k 2 d_k T_k`. -/
noncomputable def chebH (wd : Nat) (w s2 : Int) (r : List Int) : List Int :=
  match revI (digits wd (2 * lenL r - 1) (lenL r) (chebV wd w s2 r).1) [] with
  | [] => []
  | c0 :: t => c0 :: scaleP (Int.ofNat 2) t

/-! ## 4. The witness and the quantities derived from it -/

/-- The data of a certificate. `t0 = t0 / 2^qb`, the spike mass is `spike / 2^bc` (the exponent
    `bc` does not enter the integer program), breakpoint `i` is `m_i t0 + j_i` for the pair
    `(m_i, j_i)` of `lat`, piece `i` is `Σ_k pieces[i][k] / 2^bc (x - s_i)^k` on `[s_i, s_(i+1)]`,
    `deltas` lists the distinct positive differences of breakpoints in increasing order, and
    the claim is `Φ ≥ (cnum / cden) M^2` on `(0, 1]`. `wd` is the digit width of the program. -/
structure Witness where
  wd : Nat
  qb : Nat
  deg : Nat
  t0 : Int
  spike : Int
  lat : List (Int × Int)
  pieces : List (List Int)
  deltas : List (Int × Int)
  cnum : Int
  cden : Int

noncomputable def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `[n! / 1!, n! / 2!, ..., n! / len!]` shifted to start at `k + 1`. -/
noncomputable def weights (n : Nat) : Nat → Nat → List Int
  | 0 => fun _ => []
  | len + 1 => fun k => Int.ofNat (fact n / fact (k + 1)) :: weights n len (k + 1)

/-- `[f / 1, f / 2, ..., f / len]` shifted to start at `k + 1`. -/
noncomputable def massWeights (f : Nat) : Nat → Nat → List Int
  | 0 => fun _ => []
  | len + 1 => fun k => Int.ofNat (f / (k + 1)) :: massWeights f len (k + 1)

/-- `[0!, 1!, ...]` shifted to start at `k`. -/
noncomputable def facts : Nat → Nat → List Int
  | 0 => fun _ => []
  | len + 1 => fun k => Int.ofNat (fact k) :: facts len (k + 1)

/-- The value `m t0 + j 2^qb` of a lattice pair, in units of `2^-qb`. -/
noncomputable def latVal (w : Witness) (p : Int × Int) : Int :=
  Int.add (Int.mul p.1 w.t0) (Int.mul p.2 (pow2 w.qb))

noncomputable def latVals (w : Witness) : List (Int × Int) → List Int
  | [] => []
  | p :: ps => latVal w p :: latVals w ps

/-- Coefficient `k` times `2^(e - k qb)`: the piece as an integer polynomial in `U = 2^qb u`. -/
noncomputable def scaleUp (qb : Nat) : List Int → Nat → List Int
  | [] => fun _ => []
  | c :: cs => fun e => Int.mul c (pow2 e) :: scaleUp qb cs (e - qb)

noncomputable def scaledPieces (w : Witness) : List (List Int) → List (List Int)
  | [] => []
  | p :: ps => scaleUp w.qb p (w.qb * w.deg) :: scaledPieces w ps

/-- The jump polynomials: `J_i = P_i - P_(i-1)(. + S_i - S_(i-1))`, with nothing before the
    first breakpoint and nothing after the last. -/
noncomputable def jumps (wd : Nat) : List Int → List (List Int) → Int → List Int → List (List Int)
  | [] => fun _ _ _ => []
  | s :: ss => fun ps sPrev pPrev =>
    match ps with
    | [] => [negP (shiftP wd (Int.sub s sPrev) pPrev)]
    | p :: ps' => addP p (negP (shiftP wd (Int.sub s sPrev) pPrev)) :: jumps wd ss ps' s p

/-- One breakpoint against all earlier ones: the difference and the value of the product
    `Σ_k k! J_i[k] u^k · Σ_l (-1)^l l! J_j[l] u^l`. -/
noncomputable def pairsWith (si ai : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | e :: rest => (Int.sub si e.1, Int.mul ai e.2) :: pairsWith si ai rest

noncomputable def appendK : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [] => fun r => r
  | x :: xs => fun r => x :: appendK xs r

/-- All pairs `i > j`: `(S_i - S_j, value of the product)`. `fs` are the factorials. -/
noncomputable def pairTable (wd : Nat) (fs : List Int) :
    List Int → List (List Int) → List (Int × Int) → List (Int × Int)
  | [] => fun _ _ => []
  | s :: ss => fun js earlier =>
    match js with
    | [] => []
    | j :: js' =>
      appendK (pairsWith s (pack wd (zipMul fs j)) earlier)
        (pairTable wd fs ss js' ((s, pack wd (zipMul fs (altP j false))) :: earlier))

/-- The sum of the product values whose difference is `d`. -/
noncomputable def pick (d : Int) : List (Int × Int) → Int
  | [] => Int.ofNat 0
  | e :: rest =>
    match eqI e.1 d with
    | true => Int.add e.2 (pick d rest)
    | false => pick d rest

/-- The kernel `Σ K_ij` of the difference `d`, times `n!`: coefficient `m + 1` is `n! / (m + 1)!`
    times coefficient `m` of the summed products. -/
noncomputable def kernelAt (wd n : Nat) (wts : List Int) (table : List (Int × Int)) (d : Int) : List Int :=
  Int.ofNat 0 :: zipMul wts (digits wd n n (pick d table))

/-- How many pairs have their difference in the list `ds`. -/
noncomputable def countIn (ds : List Int) : List (Int × Int) → Nat
  | [] => 0
  | e :: rest =>
    (match ds.any (fun d => eqI e.1 d) with
     | true => 1
     | false => 0) + countIn ds rest

noncomputable def lenK : List (Int × Int) → Nat
  | [] => 0
  | _ :: t => lenK t + 1

/-- The last piece that starts at or before `lo`, with its breakpoint. -/
noncomputable def pieceAt (lo : Int) : List Int → List (List Int) → Option (Int × List Int) → Option (Int × List Int)
  | [] => fun _ best => best
  | s :: ss => fun ps best =>
    match ps with
    | [] => best
    | p :: ps' =>
      match leI s lo with
      | true => pieceAt lo ss ps' (some (s, p))
      | false => best

/-- `Σ_i Λ_i Σ_k (f / (k + 1)) P_i[k] Λ_i^k`: the integral of `b`, times `f 2^(bc + qb deg + qb)`. -/
noncomputable def bulkMass (mw : List Int) : List Int → List (List Int) → Int
  | [] => fun _ => Int.ofNat 0
  | s :: ss => fun ps =>
    match ss with
    | [] => Int.ofNat 0
    | s' :: _ =>
      match ps with
      | [] => Int.ofNat 0
      | p :: ps' =>
        Int.add (Int.mul (Int.sub s' s) (horner (Int.sub s' s) (zipMul mw p))) (bulkMass mw ss ps')

/-- The certificates of the intervals `(lo, hi]` between consecutive differences, from the
    largest difference down. `run` is the polynomial of `A` around the previous `hi`, with
    `n + 1` coefficients. The interval that ends at the first breakpoint `s0` is split as
    `R = R(0) + (-Z) (-Q(Z))`. -/
noncomputable def intervalCerts (wd n : Nat) (s0 : Int) (ss : List Int) (ps : List (List Int))
    (wts : List Int) (table : List (Int × Int)) (sc aterm kc : Int) :
    List Int → Option Int → List Int → List (List Int)
  | [] => fun _ _ => []
  | hi :: rest => fun prev run =>
    let run2 := Int.add
      (match prev with
       | none => pack wd run
       | some p => shiftV wd (Int.sub hi p) run)
      (pack wd (kernelAt wd n wts table hi))
    let lo :=
      match rest with
      | [] => Int.ofNat 0
      | l :: _ => l
    let phi :=
      match pieceAt lo ss ps none with
      | none => run2
      | some sp => Int.add run2 (Int.mul aterm (shiftV wd (Int.sub hi sp.1) sp.2))
    let r := digits wd (n + 1) (n + 1) (Int.sub (Int.mul sc phi) kc)
    match eqI hi s0 with
    | true =>
      (match r with
       | [] => [[Int.negSucc 0]]
       | r0 :: q =>
         [r0] :: chebH wd (Int.sub hi lo) (Int.negSucc 1) (negP q) ::
           intervalCerts wd n s0 ss ps wts table sc aterm kc rest (some hi)
             (digits wd (n + 1) (n + 1) run2))
    | false =>
      chebH wd (Int.sub hi lo) (Int.negSucc 1) r ::
        intervalCerts wd n s0 ss ps wts table sc aterm kc rest (some hi)
          (digits wd (n + 1) (n + 1) run2)

/-- The certificates of `b ≥ 0`: every piece on its own interval, the first one divided by
    `u` (it vanishes at `t0`). -/
noncomputable def pieceCerts (wd : Nat) : List Int → List (List Int) → Bool → List (List Int)
  | [] => fun _ _ => []
  | s :: ss => fun ps first =>
    match ss with
    | [] => []
    | s' :: _ =>
      match ps with
      | [] => []
      | p :: ps' =>
        chebH wd (Int.sub s' s) (Int.ofNat 2)
          (match first with
           | true => p.tail
           | false => p) :: pieceCerts wd ss ps' false

noncomputable def lastP : List (List Int) → List Int
  | [] => []
  | p :: ps =>
    match ps with
    | [] => p
    | _ :: _ => lastP ps

noncomputable def headI : List Int → Int
  | [] => Int.ofNat 0
  | a :: _ => a

noncomputable def allZero : List Int → Bool
  | [] => true
  | a :: as => eqI a (Int.ofNat 0) && allZero as

noncomputable def allShort (n : Nat) : List (List Int) → Bool
  | [] => true
  | p :: ps => Nat.ble (lenL p) n && allShort n ps

/-- All certificates of a witness: the intervals of `(0, 1 - t0]`, the plateau `(1 - t0, 1]`
    where `Φ = a b`, and the pieces of `b`. -/
noncomputable def certsOf (w : Witness) : List (List Int) :=
  let ss := latVals w w.lat
  let ps := scaledPieces w w.pieces
  let n := 2 * w.deg + 1
  let f := fact (w.deg + 1)
  let table := pairTable w.wd (facts (w.deg + 1) 0) ss (jumps w.wd ss ps (Int.ofNat 0) []) []
  let aterm := Int.mul (Int.mul (Int.ofNat (fact n)) w.spike) (pow2 (w.qb * w.deg + w.qb))
  let mh := Int.add (Int.mul (Int.mul (Int.ofNat f) w.spike) (pow2 (w.qb * w.deg + w.qb)))
    (bulkMass (massWeights f (w.deg + 1) 0) ss ps)
  let kc := Int.mul (Int.mul w.cnum (Int.ofNat (fact n))) (Int.mul mh mh)
  let sc := Int.mul (Int.mul w.cden (Int.ofNat (f * f))) (pow2 w.qb)
  let ds := revI (latVals w w.deltas) []
  intervalCerts w.wd n (headI ss) ss ps (weights n n 0) table sc aterm kc ds none [] ++
    ([Int.sub (Int.mul (Int.mul sc aterm) (headI (lastP ps))) kc] :: pieceCerts w.wd ss ps true)

/-- The shape a witness must have for the certificates to mean what the header says. -/
noncomputable def shapeOk (w : Witness) : Bool :=
  let ss := latVals w w.lat
  let ps := scaledPieces w w.pieces
  let table := pairTable w.wd (facts (w.deg + 1) 0) ss (jumps w.wd ss ps (Int.ofNat 0) []) []
  let ds := latVals w w.deltas
  incr (Int.ofNat 0 :: ss) && eqI (headI (revI ss [])) (pow2 w.qb) &&
    incr (Int.ofNat 0 :: ds) && Nat.beq (countIn ds table) (lenK table) &&
    allShort (w.deg + 1) w.pieces && Nat.beq (lenL ss) (w.pieces.length + 1) &&
    eqI (headI (headI' w.pieces)) (Int.ofNat 0) && allZero (lastP w.pieces).tail &&
    leI (Int.ofNat 1) w.spike && leI (Int.ofNat 1) w.cnum && leI (Int.ofNat 1) w.cden
where
  headI' : List (List Int) → List Int
    | [] => []
    | p :: _ => p

/-! ## 5. From the test to the inequalities -/

/-- Every list passes the Chebyshev test. -/
noncomputable def allOk : List (List Int) → Bool
  | [] => true
  | c :: cs => chebOk c && allOk cs

/-- Entry `r` of a list of lists, empty beyond its end. -/
noncomputable def nthC : List (List Int) → Nat → List Int
  | [] => fun _ => []
  | c :: cs => fun r =>
    match r with
    | 0 => c
    | r + 1 => nthC cs r

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem allOk_nth : ∀ (l : List (List Int)), allOk l = true → ∀ r, chebOk (nthC l r) = true
  | [], _, _ => rfl
  | c :: cs, h, r => by
    have s := both h
    cases r with
    | zero => exact s.1
    | succ r => exact allOk_nth cs s.2 r

/-- M3/M7. For every witness whose certificates pass the test, every certificate polynomial is
    nonnegative wherever `z z ≤ 1`, in every linearly ordered commutative ring with `0 ≤ 1`. -/
theorem certs_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (hlin : Linear O)
    (w : Witness) (h : allOk (certsOf w) = true) (r : Nat) (z : α)
    (hz : O.le (O.mul z z) O.one) : O.le O.zero (chebSum O z (nthC (certsOf w) r)) :=
  cheb_nonneg O h01 hlin _ (allOk_nth _ h r) z hz

/-! ## 6. Leading words of the certificates -/

/-- The leading words of one certificate: the exponent `e`, the leading word `h0` of the first
    coefficient, and the leading words of the absolute values of the others. -/
structure Lead where
  e : Nat
  h0 : Nat
  hs : List Nat

/-- The word test: the caps of the other coefficients fit under the leading word. -/
noncomputable def leadOk (l : Lead) : Bool := Nat.ble (capSum l.hs) l.h0

noncomputable def allLeadOk : List Lead → Bool
  | [] => true
  | l :: ls => leadOk l && allLeadOk ls

/-- Do the coefficients lie under the words? -/
noncomputable def underB (e : Nat) : List Int → List Nat → Bool
  | [] => fun hs =>
    match hs with
    | [] => true
    | _ :: _ => false
  | c :: cs => fun hs =>
    match hs with
    | [] => false
    | h :: hs' => Nat.blt (absI c) ((h + 1) * 2 ^ e) && underB e cs hs'

theorem underB_sound (e : Nat) : ∀ (cs : List Int) (hs : List Nat), underB e cs hs = true →
    UnderN e cs hs
  | [], [], _ => True.intro
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | c :: cs, h :: hs, hb => by
    have s := both hb
    exact ⟨Nat.le_of_ble_eq_true s.1, underB_sound e cs hs s.2⟩

/-- Does a certificate start with a natural number at least `h0 2^e` and lie under the words? -/
noncomputable def matchOne (c : List Int) (l : Lead) : Bool :=
  match c with
  | [] => false
  | c0 :: cs =>
    match c0 with
    | Int.ofNat p => Nat.ble (l.h0 * 2 ^ l.e) p && underB l.e cs l.hs
    | Int.negSucc _ => false

/-- Certificate by certificate, the lists lie under the words. -/
noncomputable def matchAll : List (List Int) → List Lead → Bool
  | [] => fun ls =>
    match ls with
    | [] => true
    | _ :: _ => false
  | c :: cs => fun ls =>
    match ls with
    | [] => false
    | l :: ls' => matchOne c l && matchAll cs ls'

/-- M3. One certificate under words that pass the test is a nonnegative polynomial. -/
theorem lead_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (hlin : Linear O)
    (c : List Int) (l : Lead) (hl : leadOk l = true) (hm : matchOne c l = true) (z : α)
    (hz : O.le (O.mul z z) O.one) : O.le O.zero (chebSum O z c) := by
  cases c with
  | nil => exact Bool.noConfusion hm
  | cons c0 cs =>
    cases c0 with
    | negSucc n => exact Bool.noConfusion hm
    | ofNat p =>
      have s := both hm
      exact leading_nonneg O h01 hlin l.e p l.h0 cs l.hs (Nat.le_of_ble_eq_true s.1)
        (underB_sound l.e cs l.hs s.2) (Nat.le_of_ble_eq_true hl) z hz

/-- M3/M7. For all lists of certificates and all lists of leading words: if the words pass the
    test and the certificates lie under them, every certificate polynomial is nonnegative
    wherever `z z ≤ 1`. -/
theorem matched_nonneg {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one) (hlin : Linear O) :
    ∀ (cs : List (List Int)) (ls : List Lead), allLeadOk ls = true → matchAll cs ls = true →
      ∀ (r : Nat) (z : α), O.le (O.mul z z) O.one → O.le O.zero (chebSum O z (nthC cs r))
  | [], _, _, _, _, _, _ => O.le_refl _
  | _ :: _, [], _, hm, _, _, _ => Bool.noConfusion hm
  | c :: cs, l :: ls, hl, hm, r, z, hz => by
    have sl := both hl
    have sm := both hm
    cases r with
    | zero => exact lead_nonneg O h01 hlin c l sl.1 sm.1 z hz
    | succ r => exact matched_nonneg O h01 hlin cs ls sl.2 sm.2 r z hz

end Core.AcorrCert

-- [trism-project] entry BarnardSteinerbergerLBChecked.lean

/-!
# BarnardSteinerbergerLBChecked — a spike plus a piecewise polynomial whose autocorrelation stays above a bound

The constant in question is the least `C` with
`min_(0 ≤ t ≤ 1) ∫ f(x) f(x + t) dx ≤ C (∫ f)^2` for all nonnegative integrable `f`. A lower
bound for `C` is given by any nonnegative measure `μ = a δ_0 + b(x) dx` whose autocorrelation
density `Φ(t) = a b(t) + ∫ b(x) b(x + t) dx` satisfies `Φ(t) ≥ c (a + ∫ b)^2` on `0 < t ≤ 1`:
stretching `μ` by `1 + s` and averaging it over an interval of length `s` gives integrable
functions whose ratios tend to `c` as `s → 0`.

`wit` is such a measure: `b` vanishes on `[0, t0)`, is a polynomial of degree at most 32 on each of
18 pieces between the points `m t0 + j` listed in `lat`, starts from zero at `t0` and is constant
on `[1 - t0, 1]`. All its numbers are binary fractions: `t0 = t0 / 2^158`, the spike mass and the
coefficients are over `2^320`. The claimed bound is `boundNum / 10^79`.

`Core.AcorrCert.certsOf wit` is the list of 52 integer Chebyshev coefficient lists of
`Φ - c M^2` on the intervals of `(0, 1]` and of `b` on its pieces, each times a positive integer.
`leads` holds, for each of them, the leading 62 bits of the first coefficient and of the absolute
values of the others. The kernel evaluates the program on `wit`, and the file proves:

* `shape`: the witness has the shape the program expects (increasing breakpoints ending at one,
  all pair differences listed, `b(t0) = 0`, a constant last piece);
* `leads_pass`: the words pass the word test;
* `certificates_match`: the lists computed from `wit` lie under `leads`, entry by entry;
* `autocorrelation_certificates`: hence each list computed from `wit` is a polynomial that is
  nonnegative wherever `z z ≤ 1`, in every linearly ordered commutative ring with `0 ≤ 1`;
* `bound_exceeds_record`: `boundNum / 10^79` is larger than `410378195722515456620959705443425185743805 / 10^42`;
* `toy_certificates`: the same for a function with two pieces, tested without leading words.

Read through the first paragraph, `shape` and `autocorrelation_certificates` give
`C ≥ boundNum / 10^79`. Not theorems of this file: the passage from the integral to the integer
program (the formula in `Core.AcorrCert`), the stretching argument, and the fact that the digits
the program reads are the coefficients they stand for. The largest coefficient read back has
12005 bits and the digit width of `wit` is 12096.

Provenance. The measure was computed from the definition of the constant alone: a closed-form
start (spike mass 2/5, `t0 = 4/25`, a sine ramp), Newton steps in double precision, and then
steps whose residuals are evaluated exactly in rational arithmetic. No published witness or
program for this constant was read.
-/

namespace BarnardSteinerbergerLBChecked

open Core.Algebra
open Core.StepConv
open Core.ChebBound
open Core.AcorrCert

/-- Numerator of the claimed bound; the denominator is `10^79`. -/
noncomputable def boundNum : Nat := nat_lit 4103781957225154566209597054434251857438050263112890056497048678810129421334635

/-- The measure: a spike at the origin and a piecewise polynomial on `[t0, 1]`. -/
noncomputable def wit : Witness where
  wd := 12096
  qb := 158
  deg := 32
  t0 := Int.ofNat (nat_lit 0xa40ab975559852d6c7a9b48edfe4471d5e3a43f)
  spike := Int.ofNat (nat_lit 0x66c27ed9a2a5c45e545a8d78a528a0ce7f4df321ed252bf66ac6236378a680ceb46537554e019d5e)
  lat := [(Int.ofNat (nat_lit 0x1), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x4), Int.ofNat (nat_lit 0x1)), (Int.negSucc (nat_lit 0xa), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0x8), Int.negSucc (nat_lit 0x0)), (Int.ofNat (nat_lit 0x2), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x3), Int.ofNat (nat_lit 0x1)),
      (Int.negSucc (nat_lit 0x9), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0x9), Int.negSucc (nat_lit 0x0)), (Int.ofNat (nat_lit 0x3), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x2), Int.ofNat (nat_lit 0x1)), (Int.negSucc (nat_lit 0x8), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0xa), Int.negSucc (nat_lit 0x0)),
      (Int.ofNat (nat_lit 0x4), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x1), Int.ofNat (nat_lit 0x1)), (Int.negSucc (nat_lit 0x7), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0xb), Int.negSucc (nat_lit 0x0)), (Int.ofNat (nat_lit 0x5), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x0), Int.ofNat (nat_lit 0x1)),
      (Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x1))]
  pieces := [
    [Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x1f63ce815e71d647cc7d8c57f04fca75c89d4dce4773e93e39939a94f19be09ed741fa855db1c1dce), Int.ofNat (nat_lit 0x1b897d623e07ad744fbcf4ae53ca90438e71fdd5d2fcb71bf9c68f664d491cd0a18628e9700637183), Int.negSucc (nat_lit 0x3bc16fd47f8906d97ed77875ee4eab14159c3a4c2a8c7a37c986931958efed7a62cf0d956fb943c10),
      Int.negSucc (nat_lit 0x18e70e275f6743263af6b441142a6fb34ba323b2cc63c67756b1f4d304d01dd06909d38a9434f3127), Int.ofNat (nat_lit 0x2e212ebc1d8e33dac4838749cd12f19cd9be30d57017be821fc0475032c885b93fb979cf161a85632), Int.ofNat (nat_lit 0x537419d413eb7e0c477acdffbfe4ab8ddbe3fef4f4107e79ac6eacf8843e8102c21455d60eefdd70), Int.negSucc (nat_lit 0x1425cd6470c8c56655d31a9a65287095cc77658146afe84bf1f81ec43544c10a26515193a7a596901),
      Int.ofNat (nat_lit 0xe22bfc3f6b576763b574ab81821eca6dab645234f5c4d984aa891f3e940f427e6f829fbbeb84f9f), Int.ofNat (nat_lit 0x578defc83aa3d39e63074464826d7579132d5bc4913a92ccced830eea6fc38768a6dae2337690459), Int.negSucc (nat_lit 0xb02739cda357bed4da27f03b2157599817fa4e350d40bd37086d979b2c904de1a70cce8ffe88e47), Int.negSucc (nat_lit 0xfe5c81984b24c29000c4a546ad8885aa915a3e327863590497aa95fab4a69a0958ff37e771171e6),
      Int.ofNat (nat_lit 0x2e247c98456be0828e6de1ab08de7efe088d666f45fe5a5633e36c972ebded0d7bbcef5e832d354), Int.ofNat (nat_lit 0x2138f35a926d8dc1dc30f5728fe5e067d5ec800f07f631f77aade82dc98aa780a13e3c7f8124cfe), Int.negSucc (nat_lit 0x78e911ce3011a31bda231fc9e4b76dc95f2b992a13f86cb0d32066ec9614598c9c870d4ce1772e), Int.negSucc (nat_lit 0x3562837668c5039cee3282de6aa07b465c12cb2ffa8d97daef85751e3988aa5973375835dfc53e),
      Int.ofNat (nat_lit 0xe4b10eee09409cafcf85687824fa35271686a5722ee1d9728550253afbffdd319fd0f8fcce00a), Int.ofNat (nat_lit 0x4579693fb84a61eacf1a9ec9c6fac57dbffa03c405ef0d23a4da81bf80c2fcfcaf758007526b1), Int.negSucc (nat_lit 0x1508a282a9e1a49a4c3d35cc4d0684229564bdba419b5835cbaa9d72d3e762f474ff3c931cb5d), Int.negSucc (nat_lit 0x4baa24e50cb39621af663c60a09546e6069cdaa7388a36e3dc0f2ebfeeb53f48d8c2e9079d7b),
      Int.ofNat (nat_lit 0x191cc12e642ab49a684e67709e9ffb15a2178dfb3b70746680fcd9aa554ce9c5444f10e3e860), Int.ofNat (nat_lit 0x465049f499e62b7a91405642aaa6f821e8f4d3143564e1387003da97f487860d626afa5bfda), Int.negSucc (nat_lit 0x18de3d5fabefb3c90201354726e622555e9c17fda1397d16a3dd5086fbcb32ef2f3d65eeaa8), Int.negSucc (nat_lit 0x38929c06a48c7f7c688ba471d3bf6735d7bea43a149bf45b60cb67bde7b696957da242859a),
      Int.ofNat (nat_lit 0x14b86f510e15825276562ddd625259514d8c1f972d10d50b7de28c4cf9be786df986d7cb71), Int.ofNat (nat_lit 0x27e8cc647d94996e31d0f1048e7a58fd263e389b020eb4ad75f9febee1d37a51dae430a93), Int.negSucc (nat_lit 0xeb50eaaac1d0e568a95a8ee150681beffd4421af0c2c3ec1761751630fd363e7ed77667f), Int.negSucc (nat_lit 0x18e9e0ca226dda81c4fa2a1a6ec4140ac0397d9fa051aafa7a23ab03844cf3b3d16edf80),
      Int.ofNat (nat_lit 0x8fea8c2fef5642325e60afb08a68927ad029e54e3e7c403f98db3827443f35e379c5fe9), Int.ofNat (nat_lit 0xdd59d405bc846d09395153a4a31d98a9c49cd08a4329b2e4a45c2849f0f9a2ffa8907b), Int.negSucc (nat_lit 0x4c9b8d08446b1581f535cdf5bb55919d5ce8b4b8b80367a0129b098fae6bed910d7c13), Int.negSucc (nat_lit 0x6e26ae12b0d0180f2fe99db337462013388e037fc91e1b8e3ddb6f4b80bed612713ad),
      Int.ofNat (nat_lit 0x258fc784dca46373bad948a050dd573b72853ff30823d84fdfa1f1fadc26fc38d97e3)],
    [Int.ofNat (nat_lit 0x141a3d4a32c5dabe85322980b748028abd0fa8a103751885d04079926f54fb8bc52a65e043a31bc3), Int.ofNat (nat_lit 0x214094e69f9b437daa8d72cab5e972ab9f8857afdad63c9aee4594addf1a29415ba5867ce4954c020), Int.ofNat (nat_lit 0x1461652068b5902b1fae22af81791d196f74f16ac44ea5c3403a401b4b1125cfd4e6ea040cc8dc163), Int.negSucc (nat_lit 0x3eec30a045ca48870f6424aaa462cab9e0d527d96704cc0eeff6ed2a9a44c3685a0d3ae812b6153de),
      Int.negSucc (nat_lit 0xfdf6572f0e1993cb8714b4a6ea6fa60dd3f0e7750e3deda1670d6c3b4298259150b3cfd3d784e570), Int.ofNat (nat_lit 0x2eb619c7a626157412301a45ff469357909474f92768ce753ce5fa44c00cc7bc192c72c543c1c304c), Int.negSucc (nat_lit 0x31e338d13c728ce3fad4b9a017c335125f2c85d0484c55b65ae6c2bbe3dcdce3a51775cf944fcae), Int.negSucc (nat_lit 0x139500d0c5e0fb17e9d13b57a8d372f08f5bedd27c8330a09b9be9e6a464e1e985be8db601a0a8633),
      Int.ofNat (nat_lit 0x2bd3a47d010c57e3c04a99dd058f1b2b4bf83bd509cb12ededf89a1ecabfae1182fac90a6e0702ad), Int.ofNat (nat_lit 0x5200f78b33996b0e70079838ff4f40d7cbfddb5a49ecdf79eaa555d95b6a0b1d5ea9302ea3ce7bf1), Int.negSucc (nat_lit 0x1146ae6f5c26f0b0784bb9f2d55de372685352af25cd09469053151880df90d4e4aecefb27cbe168), Int.negSucc (nat_lit 0xe7b36f9b00510d92b68bdc86af50941286d578776888755b3d39b7c201151b9325c3548e1a192c2),
      Int.ofNat (nat_lit 0x3b900ddeca1a9a3a2deccda7fceb9428233795400275854d5f72e4301098fdd6b9640586aa74f42), Int.ofNat (nat_lit 0x1e83c772b49291469989b51fc7679727ec91e97373776f9fbe6904c11e506891d6020e108c110d4), Int.negSucc (nat_lit 0x8ce222dfefd4cfc122f6fff351bf6a825e96fa94679f02dbdaf2734aebe7843680dd1eb25940f8), Int.negSucc (nat_lit 0x34098e5d21b89cad20d63daf37ba581901f867740d28cffbc7ea262bc4c3f8ca2117533b190411),
      Int.ofNat (nat_lit 0xfbbf24c08e8ef416b16e03dde629efaa1582ac2677169948652663b5e050476fa681665eeef36), Int.ofNat (nat_lit 0x4a2e0a95bae609ba62f44a241ce60eea5514db17b6f7127ca24005c53378501e7503431aecdb9), Int.negSucc (nat_lit 0x1639056510b466c677fa8a1c740c971f043ab31f38bef1b170eec659feb67c3d3153baebf805a), Int.negSucc (nat_lit 0x58ce908667c8308db4f4351e5ed38bd8c92e36452dd495c1ffc46faff8092f765a09f72b5f60),
      Int.ofNat (nat_lit 0x195feb26adf4f68a829a87bb107ec7fb000f1109aede55785324e14fbe610537d60c888f9a53), Int.ofNat (nat_lit 0x59abd4fdedbad6bc5f34f6ecaf5ac4483d7ae5e1667f14dce4706b6144bb254803a94936b5c), Int.negSucc (nat_lit 0x17d6cf8ef7297a3b237f60c895415e3285ac4b24a209bb9dcebdcf99428fa245f39a7380d42), Int.negSucc (nat_lit 0x4cfed35c10edf8e9c6d5088c56bdbabd8ff2cb21baa3699de7b27372d6613743c78b90cbfc),
      Int.ofNat (nat_lit 0x12c180818e8e7591b5f3f2c9f8cd1112d9d0368c620e69598a68523a7af204b684f9a34fd3), Int.ofNat (nat_lit 0x38b2b8bfd4dc26e1e5784ab129f038b68f48f06d1c9e39bdd22dca4f63f25ae66e9049126), Int.negSucc (nat_lit 0xc9063d36e87bf83aad635379e7908969585a52e50bb35827611d71caccf997833691e1d4), Int.negSucc (nat_lit 0x241561cbea2f2667b84701e9c65fc0e3464c4c5fb569ddbfbe870153e6276cf9cd5fe294),
      Int.ofNat (nat_lit 0x7446dc28ea08b1f60008c54c649cec1aae4f6d6bb8f65cf99c19317b6793dddf8182015), Int.ofNat (nat_lit 0x13fe89d856b17143e215c4651a373022b4653446a9534262056096ad96cd4ab0015e624), Int.negSucc (nat_lit 0x3abd859b06fabb79c559e61e61441a26c3fd6c3c280484ef2f44896758471b7547aba5), Int.negSucc (nat_lit 0x9c3d690e5933b1534b7591f74e9c86e3921741fbbe895c0dca27e2c88190d5d66496a),
      Int.ofNat (nat_lit 0x1cb4f80facaf830dc7338ec09d18a689e895c932ab6b1f949bccab227972d7d9c3ae4)],
    [Int.ofNat (nat_lit 0x292fbf625507ce062e35d52218196195a901110f1553d8a08c21cd63e4cf5a0357795c6379d8da6f), Int.ofNat (nat_lit 0x228c0026acaa5356dc355aaf6e5ff0531f3dd48388f7c8b4250d6ac21ee0eaf1a92a4c45c228ee9d8), Int.ofNat (nat_lit 0xcefd37db6f40d9d4f6bae4aabb07b84ed13fd221e97725057a76323e5b6b7cb4dd24beaa8ec5e4ec), Int.negSucc (nat_lit 0x40af60f0315f3e939e217b869e5e3ac2922436904f7322b1ef63cfa89614262d81dd513426af2176a),
      Int.negSucc (nat_lit 0x6d9c515933ed87399b21f3b8444646f715994a07de1240e4ab097e188706e7e2f6d57116b3840fa5), Int.ofNat (nat_lit 0x2e0e869f0144f3f2383d906d8bf36c15b59bb99deaabeffadb2ce2021de058e6c5b35d20cdaae25eb), Int.negSucc (nat_lit 0x56020acb1767e2c2429e837e00c1fbc903cb48d97381d32a8da52bddab69ca260fdcc6c2ba30a54c), Int.negSucc (nat_lit 0x12762f683b7b2cfd43515a46260db046cc75e2f1a999ff0586ca48346f18dd2e4a28ffccd54332b69),
      Int.ofNat (nat_lit 0x472b13b34fc77b20db5afb0bb6972f6642085ea7ebbdc82e1e5ae59b65afd1675444039adf8278fa), Int.ofNat (nat_lit 0x4a2604becdc8502d0362408ad6ccaadc68b7b1bd40d97808a6145bb708a2717990a93877a71a3ede), Int.negSucc (nat_lit 0x170f025b8797a8ad5b40d90e9e5bada2f4d40400d882e951968329527f131dbb4d88583ea65c69b6), Int.negSucc (nat_lit 0xc891322bb41c492baea51cd663fce5a1550a0d4ebb643ec1b3f135d4287db116168fb2e39a1dbe6),
      Int.ofNat (nat_lit 0x49abe4355dfd49b2619e2bd97c65a0aab5ebbe326245355fbe0a6da3ef11a2b036fd4526700e319), Int.ofNat (nat_lit 0x193fb32fe8cd2b411fd4a1efa16c4cc41d7cea0a568fecd6c235112fd8e5490415f7d31c26dc948), Int.negSucc (nat_lit 0xa829bd9ca56bee14636e7c20def80fc5a36808872a71745700a23000bd6215654dd251d980e162), Int.negSucc (nat_lit 0x296268f0745fb55106038bf6d448a4e112ae98e43ab22bcc4ac0f4534a693144f00b921674ad7c),
      Int.ofNat (nat_lit 0x127470c83bec9e9b0138223e71dd8e4e1fe54ccbe4fecd6d9658896d6fab27423faf99ad1ce364), Int.ofNat (nat_lit 0x395535a9baf54b24c4e121194ff9263f9c6454e34e92597adc32fbe6cbbd9f4f5a2b23f35b2f0), Int.negSucc (nat_lit 0x19d62e1960c18e1993db96ac2259165fcb3c418d05ba5a8b0fb6cad600f3cd2fb5eacb3f39d33), Int.negSucc (nat_lit 0x43795e7edace9c9a870c69e6290bbddd5d4b50219d10510197442bc1e3175b4f46644b66dff6),
      Int.ofNat (nat_lit 0x1d6530dc81391d2ed998f7d2efa32ff9347821d97d09b32f6c53816bebd37a6dff7969101fdf), Int.ofNat (nat_lit 0x439fa3ce2a00217a1d339ec23bc5ac5965ab0dc8d4a191f14a9414a3efa315878627c09e783), Int.negSucc (nat_lit 0x1b9eae389db89e42e67bc4d4c6e53328b2e80127dc588a84f0e3bfe8bc1c8674ece47570a15), Int.negSucc (nat_lit 0x3a0b94441a5f03024d0a830e3cb43f51f756d28c3aeaf667e9d5ba1e58a6ea5b4da84b1275),
      Int.ofNat (nat_lit 0x15c9945b34c45a699928ddd0a68cb101aa19394bbae31071ddfd00956a0ede885b9347b71e), Int.ofNat (nat_lit 0x2aea8f6b2f0457a8e4247e53790f1c9ac52438a40b87aa82ead794de2a0ec3426a1f0b161), Int.negSucc (nat_lit 0xea73343b287e13baf25e200fb281a4ef881ae783ff87cf5ef26810da1dceec4ab3761225), Int.negSucc (nat_lit 0x1b7a353125fe1813ff0281a80ecb0ee052cfb0de33e0da299d37a06772a54a3b1ecc9888),
      Int.ofNat (nat_lit 0x8839436a56c33c66d39ba33fdb0ddaad2522b1d3435cb3d6fec505df62b24443f9d9aa5), Int.ofNat (nat_lit 0xf52f9cd631682204ad384403f46b4782a01fe1967d16c92a7d94ff4aeebb94b2a093cf), Int.negSucc (nat_lit 0x45204924e1c59a39ee0f08bc72b89d79bf445fb8e0273c884e33eadfa47eb04572d930), Int.negSucc (nat_lit 0x7899ec25711fedb85c966069860d53bc943deb1a3a01857e9e9dc863e96e186da156b),
      Int.ofNat (nat_lit 0x210d7978c61b76b535d94c9ad4c9aa3c2483ede023a07eca11a38cd84f7933ac9e997)],
    [Int.ofNat (nat_lit 0x41ad24474f34b1f1e0fbfe51a0c01523926bcc71a6edef4e8effbf55f328cc862dcab64edb269fc0), Int.ofNat (nat_lit 0x234e50ff03fe4ab1287ecefcdc3353c338af8ffba57401f4eccfcab458a197b3dee0e169667330f7f), Int.ofNat (nat_lit 0x4683effa953536f00c98e23a19b8506302d00a22e46d73a029eec79d76d9e4170625585c9d605de6), Int.negSucc (nat_lit 0x410385bd8eb89621e124f0e0d9072de8370715147aba938185b1f043e6b8e3dad2c3fef9be52699f6),
      Int.ofNat (nat_lit 0x3042399639a54e63350655e5d32cf7c211908470efc2cbfb6c25332abf26c903eaaaa1b5414b08a6), Int.ofNat (nat_lit 0x2bed425551d65a5899c8a528e43f14e67be24bd9d50cea029414fcd2d2bd69b74b8602bcfd8010465), Int.negSucc (nat_lit 0xac254a03312d544c9725b45e9a5902f50f041e077d02e8dd5cbac0777164314654b502e516c409ce), Int.negSucc (nat_lit 0x1099e2505459f24d3d865f70b5b1a76ae6dec622fd177f5a02dcbbbfede4ddde4b877458d1ba466a2),
      Int.ofNat (nat_lit 0x62361bf971079981723bde5d8d6fe4ad71b3beaef32cbb301596867bb9541b44a7beface0b74c4ba), Int.ofNat (nat_lit 0x3ed4a0d90c938e1d6678f2b7c641840c136005438d22cac214813fa7f3b8b12b08d419db6f6723a9), Int.negSucc (nat_lit 0x1c7951747f962bca285b017cf8aaa16368d770fdfc0278f1b31a37d085e7d904a4306c399221a620), Int.negSucc (nat_lit 0x9e74e6b6dd844ccefd26f92e44a2881105a5cd86099035ec5fdfd237ad0a25990be1569c7367c3d),
      Int.ofNat (nat_lit 0x561c05f9f95705ab50627d16714e34162daa5f2f973f07c1d34be9c23129ca5455e561f273b1a41), Int.ofNat (nat_lit 0x12591ad3d1ccc5baa62ac97c4a57aacc21092fdfc0211790f41759a0bf1c140e57cd60fa9abd1f2), Int.negSucc (nat_lit 0xbee54634def40e46b84d33b70b44585b7bdfaebcbe1e58b2eacfa781b9767afec4d7120acdbed0), Int.negSucc (nat_lit 0x1ba5f99e2cdbb50c2eddae3af6e08955dd8a2db9c6ad098db108378475602412b85790f03c6654),
      Int.ofNat (nat_lit 0x14a0a965f500bbc957f496d4e9008ff7bf9dae615d9825a44b4d577055e94437bda4a9605960a0), Int.ofNat (nat_lit 0x23c9f93e3da21450409213d3a7f2a35da5bdbbfd9222db6f1d137adf6ad130c21837dfc3d9e36), Int.negSucc (nat_lit 0x1ca5fdf10fd9da99ec6668f0d5af4fc797637dcf2553a9d5fb724ddba962140d889f0f11908d9), Int.negSucc (nat_lit 0x284c82f0b8629cd584c932e34d6638941944dc4b7fef254e298ac8a3ee2cd695b15b6e745c3b),
      Int.ofNat (nat_lit 0x207d257a7453223d7cea4f1d2940d90138249e2b707d73eaea72276c7c45efcbdf849ae35fe4), Int.ofNat (nat_lit 0x27994676bc45094839443e43245483863a717472c66ac54c513c5009b24b7bfceb2f48be314), Int.negSucc (nat_lit 0x1e8662f36e96a7a1bba5b41c9c0810c1322d9286f5acc690f4c16c5cfd219fbeac85d5d002f), Int.negSucc (nat_lit 0x2207d6f5e3f2fc755e09b586e4753dbde5fa1852a155885cceb482603e2b4bdaf70cf696bf),
      Int.ofNat (nat_lit 0x181e8d1d9d4a05d033782273efac5561b2d7f915f9305d63d81a7462ba710942f4855c00d1), Int.ofNat (nat_lit 0x198c5b22c55ffd6996d43234d6a4ba955edf9d0e6c02e441d7c8bc69dc30db2e555780da6), Int.negSucc (nat_lit 0x1041d9ab082ce82ede74c7e8a6fc0513ef9e396e4c288bda1d7b21ebcda39c13cad50fd26), Int.negSucc (nat_lit 0x10ba9f5797f86ca2427d199d7c8e5c2d2ac5f8bff017116d8cd8521d93c567805ff29df8),
      Int.ofNat (nat_lit 0x9772d56cfacf631ee787af789efae152550df0913bde1f702d0ca7d3ffe0c80c96e663c), Int.ofNat (nat_lit 0x9914dd09a2d27a283a88a2d849126850540dc0a75216096581f1a9769d7db27112fb12), Int.negSucc (nat_lit 0x4cfd25ac2e8786b2cffaf7853365583dad767245a541841d740b20bd386f2e1dec6a9d), Int.negSucc (nat_lit 0x4d26ca64b4f2b46d576f0722ffd25ae6c236ce5a270de5e3d650878aea15a1582b7fa),
      Int.ofNat (nat_lit 0x23ab36178dcd986578d566a6bd2d408079a099739cb29e10e946b6be961f15472237d)],
    [Int.ofNat (nat_lit 0x57a642c77be988e1825131bf8c1a93220efe08aaad94ceb240941aadd569b49921b72de7312d6e7f), Int.ofNat (nat_lit 0x235afadf6fa205063345267a6ee5088ce6713b85326089d9c2849ec8e7f0cf513423735d3a89e0565), Int.negSucc (nat_lit 0x31c74522dd9fc3552b6d690883e637f67f0504d38240f6cbafec2fab1294f726dc43982b890028d6), Int.negSucc (nat_lit 0x3fe5befe310f1f296e9820475056907d6d24131edeae1d7cf56d3f2c563334a56852e2b98a2779653),
      Int.ofNat (nat_lit 0xb43fc728be3806bccabf796bcb8f423eb5b3780dfee4160a60b59d14d3b718e9b864f773761d0b5d), Int.ofNat (nat_lit 0x3135d239d139c924868c660e0301e359da61ff015dc0adab23cb27533415bc9fb376262732ee43417), Int.negSucc (nat_lit 0xa246b7392c6b0a2bf20dcc7f8c60ca43b2f1a3502b2c9970445aa02cf56f48ff770aedc358192b2c), Int.negSucc (nat_lit 0x13adc1908d69e5c026171e54bc11be5e45d36980b423bf689d68f63931c88d723c505adfeab0de21c),
      Int.ofNat (nat_lit 0x4e48e4db6592077d8bfc6ca29b6cfbacdd2c8cac5da4a7258d2daa63b8c649d0867f1e612f8f812c), Int.ofNat (nat_lit 0x4eddd53fbdcb88290e3e4581395c3dff6c554ff6173102269532cf1a146235a58fe5db146b280219), Int.negSucc (nat_lit 0x16de20c307b43a7b8cdddf1bb7664e929f39cd5f9b712f4765a4bff4da6ac6ec8d1d0d7a1ce05cfc), Int.negSucc (nat_lit 0xe098485f1396f9533b4604160f5db7a4ffddd2c9265733e6760483cfb1a42ea83f962718e01de32),
      Int.ofNat (nat_lit 0x46812deff4cd686c248fe09b30f2bbaaf9311075a276799a842fa62f6da76db882061dee2fa2b89), Int.ofNat (nat_lit 0x1eb072c405cbafefd0d6a5ee9250fbb640ca75c2e8b1148c99dfd6640562b523ac36212176eeb4a), Int.negSucc (nat_lit 0x9f7ebadb73142a902b6982500acee0f26f10a26ab99009f8dc20fb9b5a0b03a345f17426e46027), Int.negSucc (nat_lit 0x35e37fff92f9aa842341b6cbb7861acd4f9bd089641426c1b049f123a28bb16a8ac1889cbf7fd8),
      Int.ofNat (nat_lit 0x11c1ccee866dc6945f082e15f5150265783db083e9680fdd1a82d02926da7d9d1ca3909ba2388c), Int.ofNat (nat_lit 0x4db1a1f5c6b04d484b9fe1d38f21863954a80f34acae12d521ba67a825e01c88a8a09182a54d3), Int.negSucc (nat_lit 0x198f36fb71d1c003a4e0b44eaaad775a8acf2dd459d3f0a6cf7328e3ec12328189d89be3a3983), Int.negSucc (nat_lit 0x5d4093e6bff3d5d3c6e08a3a0610bdcf625b8848d05a0b7d0b61cb0661a0f33cdae9c38f7362),
      Int.ofNat (nat_lit 0x1e060283cab121cce72a754bb427cb91402585d13a271665c7d49de6a42a03893170628f6429), Int.ofNat (nat_lit 0x5e71b9b6ece45d55c25ae5e2968f6137586e828e18e2c46848ef6b5276466933971fd65c4b0), Int.negSucc (nat_lit 0x1d23b8c48a74b1197d5f7340cec7f79951acdd0d6705b9421758fa369ad4e099ad2251bacf3), Int.negSucc (nat_lit 0x51aef9c7334f515e87517a90d6b6c71a94ff2a8ff01f633946353c1ed24abeca2a18f24d19),
      Int.ofNat (nat_lit 0x17ba57a513b1656423844e211cd98406a2c4d861f383c3366150dffb779e20d8d082cdb21f), Int.ofNat (nat_lit 0x3cdf8293e231f5604530f9a1e0711a607af3576cecc5ec0cc1accefa9fd5c16eba3ad9086), Int.negSucc (nat_lit 0x10730687357827862af3a117ec7d673083c1f7dd5dd4dc89ce25127b3016aabbca46d761b), Int.negSucc (nat_lit 0x275d6443f6b0edb8e6e41623ddad3c9e8ed3c02ba4986630cdbd657bded479108338e77c),
      Int.ofNat (nat_lit 0x9d50293f56a252e6ebcdba512292dfbae25efa6c6ac761da6e0ae6b2605b22e9ba73927), Int.ofNat (nat_lit 0x163c6939be73b6563855e29e95ee9e654e7c5cb141c468267b900eb07e60f05e300bdbc), Int.negSucc (nat_lit 0x51f28a029d06ae0cc6f75e8e1e05fb4cb089d3450c686f72f6787bf9f7c266872a78b6), Int.negSucc (nat_lit 0xb196cbf56c5d8e37ac58f208ba0cf56b0cc07ee61f9d1fb3276c7279b5d8856f9833d),
      Int.ofNat (nat_lit 0x2878815c6125aaa884afd1fb40891bbd7ced462fa02d7a7dd10d6f01e64ede5c6d24b)],
    [Int.ofNat (nat_lit 0x6d7930a4074c4c39d7f1e650fac62a0c38e5fb8f650d1c6812f2c4938c177e1ad7f38e5c75e145b0), Int.ofNat (nat_lit 0x22d405c23a85dde574b019de82de445d0b1d345f322d3d03a7a510c15b506e13f50494795cc887a1e), Int.negSucc (nat_lit 0xa6bfd13e65025f7f2f685c949e9caaf67e4a650c8b28e4b0d3024f13bd1c5a1a4e62554f7e7d4e8e), Int.negSucc (nat_lit 0x3d6b910dce0807060021f84ba996c1d3c8bd69ac6c272b10254bf0654f760d0ab9c97dd382424f706),
      Int.ofNat (nat_lit 0x148c40fd194409c9b33337668f595c05330b68df1ed4b4e8e9bf6a2bd2ec4ae76cbab17b0d5529c24), Int.ofNat (nat_lit 0x2e3e28da2125149887376ef6680880612f906f94928da93be648e1bb181993e0d2eff51369d45e56a), Int.negSucc (nat_lit 0xf426a15be16115bc72775bc85a1416569ed910ddda3f272243142689e50d1ca67ca0c61a35a76ab6), Int.negSucc (nat_lit 0x11e71347f9f04fb84473fdf8147043f09f38ccba1f7b910ea182a704815d49228816847af35a9a4cf),
      Int.ofNat (nat_lit 0x6473c5c0e17de02129cdae08dfaaf22e1f8632f3ef73d27c57a84e76740431db979207946ec8b3e1), Int.ofNat (nat_lit 0x47c651fcb8b69e252139a11f2f94c226658d50a7b936ded1f5d36c0a3d715311ad1b0e0a3dff3d55), Int.negSucc (nat_lit 0x19ababfb9a7dfdb9333db13cb7b3dbb5794b60f0f13297205b5584c2c274112185475737c350387c), Int.negSucc (nat_lit 0xde61bfb74fb15586d5df178863dd9bf58b6070f3c69d4145e6d6c1efbb092c12474c9d81c7cdf78),
      Int.ofNat (nat_lit 0x48879b3f18b6baf373f8505c9246efdda11618633937436447c510f18a7fef2b6afd6dda75ec867), Int.ofNat (nat_lit 0x224bc1cefc3d085bb0b4d845c93755ad8601fda17cf0002698d0cdeeefff974c71fa5c450bf186e), Int.negSucc (nat_lit 0x9a5123266ac7e30b7a0608a38e4e61bee07ad420be5a973dc917b342f94630780f56781c13cf45), Int.negSucc (nat_lit 0x4220bc3449e03bc404c043baeb4ec2221cf1cf58b55764f59368f700c103e475fd9f9dce2acf9b),
      Int.ofNat (nat_lit 0x10128e589beb9660fd9e10d7ce07529f94f79ee7a4a085064516645f27f949d81189cb539faa71), Int.ofNat (nat_lit 0x6485ba618082e3558a890bd1a554568236d02e8ff48cfcf82c07d8264622a6f5917fd435fdf17), Int.negSucc (nat_lit 0x155b8a842b3a36d35e1783ca0427156639af0a1c0f868a9edc18a9d246cfd5629560a97ba64b1), Int.negSucc (nat_lit 0x7b8094c2dcde1bb64ab8c48dc8676a9971fddc54a5f7cb4801bf995dc9d64182e466318cf13c),
      Int.ofNat (nat_lit 0x1711fce20081c371348ba054584f30458cf02656aa9b82d8a6301f99ade547753dad0285f237), Int.ofNat (nat_lit 0x7d5be807dc74e73a17a97b6359ac1d9ab18175592d4c26ee993c2eaf472bbb20168ae7b6c22), Int.negSucc (nat_lit 0x14b3af2ea1c118458c252426aad45fdb42738d0aca2bf453a4687f2271c6f5be3df1c008711), Int.negSucc (nat_lit 0x6ad45ce32ad434a09214f4021ae08537f9c31f878fb2f6a952bb5b33ab9c333a7b0bb195c9),
      Int.ofNat (nat_lit 0xfbae36c21abe9cba06ee2981916ead7bad3bae4928906f3dd76c729eb64d4c1b812d4338f), Int.ofNat (nat_lit 0x4d6fbd942fc4e6c5a208048d2812da76cc407c5873fba72e562ed7ae4688133b1cfa392cc), Int.negSucc (nat_lit 0xa45a59c3202f8ff95902f712f135da87b639ffa91734db20e8113dea2b0d966a2e4f1020), Int.negSucc (nat_lit 0x304d9f87c779fba75fb40f6a550a21d6a12e6fdd4a511b1efb96b01ac722ce7de12742ba),
      Int.ofNat (nat_lit 0x5d50c534a82af0290cf4f6b358c814950328db2ef90eb6f3cb714e17c8fca85bbc0bc12), Int.ofNat (nat_lit 0x1a339f01ca5cddb1e34b4187fcdd82ccc43ac7be8a668009d340e3426c0197bf67cfdfc), Int.negSucc (nat_lit 0x2e7f95b62eb067f6a533403792919cfeee8c13efc1226fa0a1be03981ab87189b81b83), Int.negSucc (nat_lit 0xc893fe713f21413967a419545abbc8967b6a14f2d34a3aca50d11d268345a2dd34fb8),
      Int.ofNat (nat_lit 0x17c52597a841f16d7f1dc0b0617570633f59aefd70b0b65d98fabde57dafacc2786f6)],
    [Int.ofNat (nat_lit 0x82cbdc2ee5739c3bc4e7d8e4a8d1fc06a7e44c138a79f65414369daf3d0dd5e19246efe8ba6bbf82), Int.ofNat (nat_lit 0x21bf2ef98310e632ea08f1e1f10edb54223f9e87b057cd8df07ad04117d837a5e00ebc6ba41e65e7b), Int.negSucc (nat_lit 0x115cad574a6d736ffdf1e1ba6e148f0ca853a22dd5640bfd1cbf001ccb621f08907c2d067b36da122), Int.negSucc (nat_lit 0x398d5e8ae3306a59d24340d7235e45980935e003c1a39bd984aa8f6905facf917d05c1e694c762875),
      Int.ofNat (nat_lit 0x1d2475eb3386eee87fb91d3a7200ff37d948423bd7e857c092eee8ead8349e6c8731f51e21be142e6), Int.ofNat (nat_lit 0x2a24e99cfdfd6702d1cc1342cf996e14e614ea7290278aaf85eddba071348a2f0ab27fa1f37f692f0), Int.negSucc (nat_lit 0x13d67a83d77528c67c70b6bfd4f3559c6686a668e044ab36a47bd6e34b4781f35544cc44316655706), Int.negSucc (nat_lit 0xfb8b8b13d4bfadb839aa8b08d352a9c5589a8284ca15b59afa3a8db49124958dcc83fdaaa1def66f),
      Int.ofNat (nat_lit 0x7ba8578aa0357ce40fb44dfca61689c5f16fcde6f0cd578792aaac71d0081e72a8a1c387dbcf98c3), Int.ofNat (nat_lit 0x3cb851bd7b225e99ccf0b31998ecdac0a9122f4eaf3c590b2fc31582d816d4058cb7a30a327d0afe), Int.negSucc (nat_lit 0x1f1eb9312455120caaedcce0229aef8a8a4ba203ddc5ccc1179f1101692e92a8643607e13ccecaa1), Int.negSucc (nat_lit 0xb8c8c10f4a737520dd36609fddd735f793b49d2da8508d5fa1c63759782928d031024788aa8f9d2),
      Int.ofNat (nat_lit 0x586878d78c02dd8298c4e178778040c8c8bfc735079ff2ad13609ffa1a3bb19af9527cc4465da9c), Int.ofNat (nat_lit 0x1c6f863f7a7a85e9af67ff07833b6dd734cadc2390e2bc5c03165c0bce96e7948d85713086012b5), Int.negSucc (nat_lit 0xbdac8ef1ccd01bf78e291b36fe2efd13931747404c1406650f2f04f39a2c3b1cc97b9679903234), Int.negSucc (nat_lit 0x36ed136f2e424407ef5e5e5392dcaf12fda2aadd23ccd8c71384045c0ce2c9e8e58dba74c70bb4),
      Int.ofNat (nat_lit 0x13e2625a97281aa26a36b196eb8b100d7e43f9a44bc04f063c0900fdf5b14e92ba588ad9e373b6), Int.ofNat (nat_lit 0x53b6a5b34757f48ab0ec8cc3517f45f31189033101ffda6e446afef89fe8b0b10b10fa47929a1), Int.negSucc (nat_lit 0x1a99da01ddbb2805de931bc0fa85f85509122d6370928c7f43a04be5c23fd0497921ef657ac23), Int.negSucc (nat_lit 0x673cc8e3b4b03eafcf900446495391079d80b65b3b61aaf0f000b8264882b0478733a47d5048),
      Int.ofNat (nat_lit 0x1cf70873b963e320b1b386c597aedd66a8052581881c75b8037014e4deb2f42b9c945490a304), Int.ofNat (nat_lit 0x694278afb5a3402e596d8d432c5361a1f41d1bfb9b03e0e8c2ca5053c88ae5efdb7dac10296), Int.negSucc (nat_lit 0x1a36ff08e00d95d86bf48bbdc685ec2f3a1bbc54298055016f7678e6e2e17c05e700bb18849), Int.negSucc (nat_lit 0x5a179b9c4585a2d611e0b853f535ed10b8d50d169adc2532e016fe16ad351604ce87a75ec6),
      Int.ofNat (nat_lit 0x1414b6d3ac1e32e64626529b7c810b2f3ef0b7180277c587ec30d9cb74143d0e9d5f723ba7), Int.ofNat (nat_lit 0x418c1e0a379f4f7b5edb295282f55851f3519e89f5a4147707885fb07006beb812b1f9ab6), Int.negSucc (nat_lit 0xd34d1bb30fb8127b420a2ed366df2c61156cf5bb775dcc955d67b2406cf6ee0918d2b76e), Int.negSucc (nat_lit 0x290271c843e6aa6621824a6871f6021e6b0ba83ae38d7c2a5d2a7f74569156083f05d891),
      Int.ofNat (nat_lit 0x78ac64e28e6fd91f92ade996a8df7d9b41396a8cd85309df52b4f716712e35c036da386), Int.ofNat (nat_lit 0x164c8d37e53bfcb8636d735d9900126b7b1f4f9eff11caa32ebfc8121122077791bb1f9), Int.negSucc (nat_lit 0x3c67ef44ce1ceda9a01efc7e53cd87b1edbf887f95c73c2b87fcec337ef8275646a613), Int.negSucc (nat_lit 0xab3fcf5b9cd394c23f3edda0596daaa3a408d6e19a35539927e2e0a8465bccdc0d2ab),
      Int.ofNat (nat_lit 0x1dcc029b5f7dff5f84598c35c37be2cddcff4ea46731a9363a74dacb2dedcc9ffb760)],
    [Int.ofNat (nat_lit 0x99cf60c5f9510d1e38e5d1954f6503af129d93ea31551c7e4696abb501cd03291b692a867e7eb822), Int.ofNat (nat_lit 0x1fe869e4822b5e63e1201b13250f446b016fab4c64d1897855bc4b58c763c9d2acb1bbff012a279dc), Int.negSucc (nat_lit 0x188bda98c49209145a04747156147755250c42434cbbad899de2b2cecafdbda33bedf547975232165), Int.negSucc (nat_lit 0x33ae7026322cb2e91d47918fd672d9620758d2d099f1c09e92140dcaa641a4a16e791797f860bb5c3),
      Int.ofNat (nat_lit 0x25bf4616985ce39d8454ef20de6892f2edfe12f749205efb5fdadb37b3a51cf9fedf8f71d39016d9f), Int.ofNat (nat_lit 0x2457e3ce51647f428cc69dcaa832a597f4d1514c784b7b2f77b089ed8ac9875600a4f99d2e0c97cdc), Int.negSucc (nat_lit 0x18367c2b646b4e683fdbf821fd8a90ff64d26ceb207269d2cbe2c2d9c7e6a5364493ff3a77908b656), Int.negSucc (nat_lit 0xcc6956eff8c02cb93c7b90dcc6df12a7291b68cc14835a9773467dbfa07b864f1fc2bcbae591236c),
      Int.ofNat (nat_lit 0x90bc1b54054046cad68561398fcd8b67ea3be8a7be6dd804f4d015703923e8693b55d48fa4c63625), Int.ofNat (nat_lit 0x2dff2f21cd915feda7c43470b8bb951aaf58ef68847c6762617bc818d17283add64ccbff43956082), Int.negSucc (nat_lit 0x23f0990abf5d077c914666e439fb6684ab575bb4191a9bdcf35d5790269ee409b46ef54d060a9f9d), Int.negSucc (nat_lit 0x8681ceef754a1a7714b6824e5aea8bc538f26e27762e8b64456a3880bd118744caff7dfb9e43e7b),
      Int.ofNat (nat_lit 0x66648cc3bffc9e2332fb28b8e6d938d5ef81930b3fb5f698872ae8202b3fb762a71a5028bbee87d), Int.ofNat (nat_lit 0x148be7729c97896fb05685d6064a3fc6fed449ba67143347645306acd5b16310379bd110ff5f648), Int.negSucc (nat_lit 0xdcdf060ae57f319866f6ee826b017c43dec4163207de5a30fe3b8eeed00355dbbf13a9da36a96b), Int.negSucc (nat_lit 0x27c3fdd2b175ddebb9977cc0a96223b661d008e791aca30ea60b8c326faa8337aa51265dcbd82c),
      Int.ofNat (nat_lit 0x17420640ddbabb5fb2bd641bbb2f84cf8e36c5e909c04af0041966a899024da8e2fcd8dd9d8be0), Int.ofNat (nat_lit 0x3cd6407b02db4fb58d383ffcc73f251423eecd63fe726273ce37e44f141bd83b55bdeca2c26e3), Int.negSucc (nat_lit 0x1f4349950ca5d40d2912416a9d59ff2e06a3d7f87acc7db9c7e85bd7b35fad707034ca2ce7640), Int.negSucc (nat_lit 0x4b793e63f3835399debc77727b7baa858ba640863b9ce53bf82ae06cc1f1075e49210368d66a),
      Int.ofNat (nat_lit 0x223c48f51e036165661f8328b80cc8bd8f5c07759de963add298c16b97c15557e98dd244db58), Int.ofNat (nat_lit 0x4d879552a766eb786f05a6fd220ea6b579572ada6ca523513ea515cb17ce7a50668bc56ada9), Int.negSucc (nat_lit 0x1f2bf0028321597e152111ea9128f959cd8671b568c8463e463a8ec861c9d4b82629b705e2f), Int.negSucc (nat_lit 0x42db9fe51f86a1859d449a6eb27d5d23d1e9b6929b91b6513b896c86c04b23ed949f93e441),
      Int.ofNat (nat_lit 0x1802eaaa7d93e9eea2a3ed83b88e4949e869fdc4042341c317515664314e4115d13b48bdec), Int.ofNat (nat_lit 0x30f8ae8d0dfb6b2bd734097d8453cbd6d02b031774feaaa901459d527ea6953c1a9059604), Int.negSucc (nat_lit 0xfdda2c1c062e223febd4c887fd90b06ecf72481058c4d1af12287f6fd461bf8f613b75ae), Int.negSucc (nat_lit 0x1ed1f437211c0d0c863a78ccfc50e56a38e50eef2b685cfd9529c0b31c584f99b49e0596),
      Int.ofNat (nat_lit 0x91814c44fa16728026c0a77857f0e047c305e69eeed43c25215e5b9ba42c7f9b3c1c869), Int.ofNat (nat_lit 0x10d8f815f6d271a8568d2e57e67c4e20df5971d5fac8fc0272da7b5739a34b0eebd6b7e), Int.negSucc (nat_lit 0x49085b5d0dd032e9948350e2cfa3cc1f18986b780c24964fad1c0fb72e37a070a54210), Int.negSucc (nat_lit 0x81d8320fa4d70292201c2356bf491ef24934ef02d453900fa852c6805d8c630e8b134),
      Int.ofNat (nat_lit 0x2265ad4d9575b8c419a4908ea068a0922b5f541e58306d16cd838c159f8c1adddb6d5)],
    [Int.ofNat (nat_lit 0xacfd0bcc20509913f576f92fea05026b8aac3e40aab2cbbb6ff2148c7a7b03da0f2ec2b3e09f7d68), Int.ofNat (nat_lit 0x1dc7214dce7c3720e859f80ccac725a4a2e4bc71ba59c5b2a015f6b4a4227d2a4c8d6e523fa66dc7a), Int.negSucc (nat_lit 0x1e33f78117ccb4d9b4129785cba3589337a7ce04fcbb319f93bb61de6fd942aa6f68e7565dbab1383), Int.negSucc (nat_lit 0x2d4d59d8247ef887e33a84876eccc6d70c51fdbb36989795d4a7b9542845b0791791efc55c07e902b),
      Int.ofNat (nat_lit 0x2c3a9b6002215e514bd2a32d617a31a2c1da31253d1f351a9dde7ad4b33702be73df81c11ff00d4c4), Int.ofNat (nat_lit 0x1e548b23d478da73d0b0440cae622f1dec3a65ec7ae4cba50145d538a7e42b4e8a3d031f8e7480b1a), Int.negSucc (nat_lit 0x1b4a2103412009f160e96a62d2abb54a25ee43cb779be67790e80e2e5c75d34f0bcfd7ea41425b977), Int.negSucc (nat_lit 0xacabac265a1398ab39009bfb4e1d978788f809ed4db293029bc06a8d9354916a9266fa94386c3376),
      Int.ofNat (nat_lit 0x942235aab0cfdd31dea504aaaf4f35bed4ff549ebd7940461568c9cab629dab5d1f7c6257533e7f8), Int.ofNat (nat_lit 0x28f9b96659b550f49f65f5129625d4f655271ece939c28bd72544f8b4df7ea105200b27d43360fc4), Int.negSucc (nat_lit 0x20fd1feb78efe8224fac4636d5b4b7a5ec586fc9cf26a52f727f4d3a97a5a2cc54f3c5722ed92ccf), Int.negSucc (nat_lit 0x7f1dface1d2a965d1b9be30dcd4d8848dc8c0ff398ad5c6fd965eb74ede0cc6d4934d04b5e45f16),
      Int.ofNat (nat_lit 0x5818e6d589a722726757294f73c8f58961957bbd8490716c00cc486ca54028b1f9496ab06c094bf), Int.ofNat (nat_lit 0x14f94e5c2a47560af8c2605a7ad5456b5f05de135ff87aee9184c1efe4c075de1471674070a2dda), Int.negSucc (nat_lit 0xb91f67c7d3a8163fecd8878dfbd7b7d5916e3329e0023ef791f0d52ba71f719e21a8421630d9f1), Int.negSucc (nat_lit 0x2c7594c92b84e685aa76da80184a9091f0d56d6f5147bbf4c54e72660957a397dbe676c7bb265a),
      Int.ofNat (nat_lit 0x134759ddf4fdf3e429901691b959eb37d93cc6b96eb2c7954c0d76b5d2d41ba587f5d62ae2f502), Int.ofNat (nat_lit 0x4a23f22728db6ea5859cec0cf2c6481e21e34e9055f0836ba2b996e21ab0c71f96c5b9ca41787), Int.negSucc (nat_lit 0x19cee70ec22f9c72a9dd7dac9f48943f43bae4bd767f614e7d29b19b317cac2b0bbe55e16ca4d), Int.negSucc (nat_lit 0x62d2c3bb4a061fed5e49d96c0d10f1eafc65f52cb751524fc957db049087ba7ab6ffcc67c68a),
      Int.ofNat (nat_lit 0x1c576612bb54f82559fbc9e2d82e7b0057d5ce348bdfc983f83eb23c1f9f50f6b171c6c907b9), Int.ofNat (nat_lit 0x6b8d0a17c1bf3dfaa0b3b7264a0a4fb128f576061e4624645962ab8bdd234266fa04a2b9f9d), Int.negSucc (nat_lit 0x1a0819a65094015548286e53569721d8a695b22db099ad5289f123a87b9548112e79d216135), Int.negSucc (nat_lit 0x61425a387ee7732f449a0a9d4c719516a7de950f67e5cce380ce97e8b2c9584d809ec45bca),
      Int.ofNat (nat_lit 0x144f5ce6e291101b359606089360f591e6ff2c85c45ffcb1d879d87a9bf37c9db08fcde607), Int.ofNat (nat_lit 0x4a2df40622a0ac6b61d14483602fa584624b7b8c750c2b7ef0a79052fcadb353cc2257ba8), Int.negSucc (nat_lit 0xda1bf02e8782791a84690d90f0a09862b10eb91ec6a1627897105168bed9328084eb44a4), Int.negSucc (nat_lit 0x305da6a968d44cdd3e1271e0b9f83c2c1e3ca5739149c81437facdde0bbb9cfdd0e257ed),
      Int.ofNat (nat_lit 0x7f503445c8f4cfad5f7cce8c0812604f4d69bfebe5eb29687067f70ae023f89a1376f54), Int.ofNat (nat_lit 0x1b494af74e851285415beb16341a0f466bade8290117c673b6d3867282cee04b7c4c906), Int.negSucc (nat_lit 0x41394b3cee48f0182f0e4322c8571249279d30eed82cbc7ac2b0c9141741a58d0d131a), Int.negSucc (nat_lit 0xd87597c6f11952153412ff48f25b5a716480e28668bd88190d8d4b0d228da3d5d7c4c),
      Int.ofNat (nat_lit 0x212ae7edbb826b3ae1dc9797cdb3f0db0123861b5730f1abfa13f0da964f012245a00)],
    [Int.ofNat (nat_lit 0xbeb6ba78eb0b3855231bf8c33befff6106446497a8cbc13859c5fc3d349fd9377b840f4fa6aac902), Int.ofNat (nat_lit 0x1b3d2d0d8485c1d3cb58b6ad421709aa946bd6b6b82a76a7c127d32e0b78a7a91ff8505f82e68d30b), Int.negSucc (nat_lit 0x230fd46e850a090ff8000f180bd6cdd56400beb16c5b740d7dda41b7781d79a00d9390b9ecd96d89b), Int.negSucc (nat_lit 0x2602b281607ac6939641120c517221b1011f662797dac2008ef51dcf5c1962b0c6007531c35c193cd),
      Int.ofNat (nat_lit 0x317a6bd9576054f35718ba72137110868ae70f2a9f69d6ac566626c3c3075031d23861d9da102929d), Int.ofNat (nat_lit 0x17a9fa96fbefaf727a931c8eb53f21492a34aa56ecb864f8d01a5358d0e772e1a6f7ca36fe49eb607), Int.negSucc (nat_lit 0x1b2ad401a8fa5fd0092a9fc6e3aaeb1b921fc4d6771b6236fa582ff2bfd4637e20b2546371ca1d1c4), Int.negSucc (nat_lit 0x9c9888c19a3664211cc91c29d23367bd227363157aba2c1fee8fc5bde2f5659146e289e9cb947588),
      Int.ofNat (nat_lit 0x7e6c7d8054d25043d2cb13c13944d92f9acd793acd1154a290e810712408d87f8719954ce7181f96), Int.ofNat (nat_lit 0x32b0953b8f22c4dc072571cd231e8069a330863a8f52ac60550723d77560041111f46e20a90bf3cc), Int.negSucc (nat_lit 0x18c3f13948921ca93dc490cec0becf9d665698f346218f0f85731cf21fdbaec3b189a94f33ad2531), Int.negSucc (nat_lit 0xbbcb37966968845db105f96a22d38f05c8b3d3ea0a3eaeb653fba6a1a2df8c079d9b0e8ec90df41),
      Int.ofNat (nat_lit 0x3b2da94240312ec335cc19c6cfbed8c9fea5e83291b2d54d9a570a33022e4703fd38a6e1c6bb4a6), Int.ofNat (nat_lit 0x1f1b303fa22f27ba6371f352ee4ed4db012abe17421ec11ddf6087fbec8b799b6803fe4417ba262), Int.negSucc (nat_lit 0x6decc7a6ff16099214a51d92588857304d522f9e62014c00ed00c093d1e053f2245de8999b85d8), Int.negSucc (nat_lit 0x3db36200f6c65efab4f430982fb86284e0ee29e7612b43839f8bc03301c05dfedd42d7d1828ac7),
      Int.ofNat (nat_lit 0xa05e16f5f80dd1a75a1dff6fb625cafbbbd6d42b4d2ad6769eb4a88055a18700ce46992ba836a), Int.ofNat (nat_lit 0x5f3046c8bf7afc681cc48195407ebd0009bc60a8c3c247f880c3859fee8f1ccb7fea82cc59c78), Int.negSucc (nat_lit 0xbe62f5bc70810f04115498152c0533e45b488311ac7106c6bf1158938cb276668ec26f9dfc94), Int.negSucc (nat_lit 0x75935e80f65c004b5ba889d2b810a55902fb383f30307d02c0a3aff6979da21d7ac0d82e3391),
      Int.ofNat (nat_lit 0xbee81db572eea52b917c965607bfb34242d1f7d513a2a79bdac947c864d46bd29d37903d0d4), Int.ofNat (nat_lit 0x77148f1fbe6eae95c126f9c5ea1bae7ca22b267bbdbc92b4fc2d3350728567d3d6b045e8a6e), Int.negSucc (nat_lit 0xa520643e4b2e194e4c484aad9b45636ed33f4da7a4b9e25bf257b52dd46eaa7806781c49f7), Int.negSucc (nat_lit 0x64db79a504c281cf9d633f11d90f9609963463460f5d6500f6b5ce65ff03f1875ed93299af),
      Int.ofNat (nat_lit 0x7c387f8732e34cff9ebe83901b8707109d4a329fcb5339bdc5e23060cfd631d940845828b), Int.ofNat (nat_lit 0x489338243c91b33938da94ea4c84f23d13affec283fac983ce6f32258cac3135cfd06d967), Int.negSucc (nat_lit 0x51a18420c25c2a5eb44028839449ed6e368f1a9c1699a5c6e1c17e714b0ded237767b1fc), Int.negSucc (nat_lit 0x2cf0fb0b68809a6a877f32f5226b8a9457acf9638055599710172cce09aa0fc125739521),
      Int.ofNat (nat_lit 0x2f11da2db8f7765b34a65d49710a95b5430a33a1ab16586bfe55dd24b293e59ab500379), Int.ofNat (nat_lit 0x18358bec99fbc010aff8323c9748e54368f08c749dde0dbdf65508f29efeadf3c34382a), Int.negSucc (nat_lit 0x17ec42fe3f8a1e54667ed7f75efebd85056f6682270201e2c69d873032420fc2e365f4), Int.negSucc (nat_lit 0xb82679f7a7b02b3d0bcce4ee229120c6e16545289bfd69f696268b5608ad97d85fd97),
      Int.ofNat (nat_lit 0xdcc466f5e17a0147a09ccc565f0f0ad4d5760570d411b270e1762ec8e577aecf490e)],
    [Int.ofNat (nat_lit 0xcec08c49950143ffefe3ec555e547a2a93223081e6d4b1d775c64734eeb9c5614f5926c8b817ecd5), Int.ofNat (nat_lit 0x185b6379e1cb8c8684d6b34c829339a09c5359f09d10cf1fc9f2b4b06dc045e4999feefe5b40dd521), Int.negSucc (nat_lit 0x27072aac332ddf8c122613907b51d4c532d74c10b855f46fc5dcd16f53a36d9954127e67e60d6e14e), Int.negSucc (nat_lit 0x1e010cf06a27948d5399bcf5eceb4e29154a21c64561e65573206e2b45b3f2934648dbf42ecacb241),
      Int.ofNat (nat_lit 0x357032810031ff202f470a243c3456d53ef2383c650bde43bcdbf0b1945ce68f941826c34475660ce), Int.ofNat (nat_lit 0x110dc08480e8e7d70e5082780d7fd86f3fefbf87c346fa56024fe996cb6d7c36f8279b8bb60ffa6cd), Int.negSucc (nat_lit 0x1d7a8074dff7a5cac703c680cd61b1db2ca744a02bfbcf56a9a54629f7484c367eee35c70d8453d12), Int.negSucc (nat_lit 0x72c4f86231d25497e6fcecd474bfb99b64c1f02523805fc015ed6cb9e9c7191504229fe17332307c),
      Int.ofNat (nat_lit 0x8e582655c5a826121b99eae85c4c1696016709ea329404a097e8a4489f8b7b161cc4864e16a54b24), Int.ofNat (nat_lit 0x28279221915fcf21b3cf8a8e2483360a93cfb617a7fbbf0cb6dec10441221dc577a051222c5b6c07), Int.negSucc (nat_lit 0x1d60b0f3e45d62bb52fc9d9d630189de4096d7a2875a1f9c4cb286720629291a17ed59d1f1b3c37d), Int.negSucc (nat_lit 0x9cbafb70e593014668d3138595b7a6e8811d25fbafca13f2ecfe1f00dbef1e71c2594f4803e92ff),
      Int.ofNat (nat_lit 0x49d5573d695a1cf7b46f2aa88f08dad1d990d3958d5b3ee24de45194785bd59d36affd888971b88), Int.ofNat (nat_lit 0x1ac8f5c0e5266c0b256bffac42b41dd615528dbad3ab48016119d7b5a50131896113040d5eb606e), Int.negSucc (nat_lit 0x8fcea822cfe098cca24a259e12ecea7b49f76ca1975aaf0493d36c471b9ed8e391bb3cc5f6be0b), Int.negSucc (nat_lit 0x364bcabaa108d210c987672d2ee0c12f76e0c5646e7139879c0bab23f57ae66f2726ad9031aec8),
      Int.ofNat (nat_lit 0xdc07e79437d6ffe8127a617f0b2d6d0653d643018420db4d4fa5b6248f6cea8edc1b573ec7122), Int.ofNat (nat_lit 0x550980756a36cd9ceccb49c8a4f1515e11410be77ed88a2343335db718f7650cf8f8a1fae121d), Int.negSucc (nat_lit 0x1111e5377d7cb0d339bc2ba8fe58f62a8baabd220436a436b7a9528a535d28537d896d053ece3), Int.negSucc (nat_lit 0x6a060781dadca088afa450eae9f27386bf7be4fda827e3defff7f0e9c5644a0191e2a767c5b8),
      Int.ofNat (nat_lit 0x11bbe6eb4251e2b0cf15739cda3645d4102cdd1c4a9f886b47eb927a45088d9f078700615914), Int.ofNat (nat_lit 0x6beda35b03bddb906526a2eda319f332e52693a478ad64822558a4788210582638e69eaaa10), Int.negSucc (nat_lit 0xfb54d16a943dc5f150a8ff0a26f5e7dedd368001267a928fe2e463b04362f143135823aecd), Int.negSucc (nat_lit 0x5ba05276056338c66af4f6767e80ddf68d085e201b7ba7a1bb1f84eacd1c6ff263f0df1db3),
      Int.ofNat (nat_lit 0xbf9d7c0b177a48ed923930ab3db69ff021004639a9a5802ed35c64dd2c6131f723a0db291), Int.ofNat (nat_lit 0x41fb0d2a04de14877f70b2f3784d4bcbea81c61160cf735a6ae28a86692d85aed0f184150), Int.negSucc (nat_lit 0x7e993584a48aa3a1c073820959174855d3b63abe6f8b4ac8f6d5de03e821f3a3c2dc549e), Int.negSucc (nat_lit 0x28dac52f49e3adfd9f325310f6eab4a26bc6a377e7d43160f4e7888745f8f8e0690202f3),
      Int.ofNat (nat_lit 0x48f874718e337fcad60338446d36200accf9dab3c0058b2142386eb8ed5f47383bd5d5c), Int.ofNat (nat_lit 0x16002af5483484add4cea21f6f1f0e0b0926474aafe7150870272468b81f36ad95aa9c6), Int.negSucc (nat_lit 0x24eda9e794b33f7aa6f297e86299ba220bef632fde326f33e958395cb04a11387816d0), Int.negSucc (nat_lit 0xa78406131eac4554d083bb86177c3139412e6a31df71074ab59f567c00ee3acd8c2c9),
      Int.ofNat (nat_lit 0x13901691942888e4d01d3de2bdd7cb4fdb451d521d78a9905605e5146cae519c311f6)],
    [Int.ofNat (nat_lit 0xde9186675e6c43152e45fb3c9092503da28a3dfa45c3700733eed44f2598c075133f1956be4fc0e7), Int.ofNat (nat_lit 0x14c9cbca37d3cce0780da9614c7b60aae1911901c056b347892c4e4d1e36d252bf32ef3d71524a1f7), Int.negSucc (nat_lit 0x2a56e61731789504668ebd64a5c191b65894464a830a4df5509d1d4ad04e3bbace964a3b17a2dd97a), Int.negSucc (nat_lit 0x146088bc373f80a24506d8bf30d58b52f6e76d5f5de8d52d37209dccf2d07ba9165219a5d7b4ee71f),
      Int.ofNat (nat_lit 0x384db4f221ba37910e265ed0b5f522258c0e23281087bdd8c71a100ae9a2d181a5d07cdbca385134d), Int.ofNat (nat_lit 0x912217bdc087aa426d82b648e39f711f8cb50b52c4b5d138a868218671ec871eb09814a7167276f8), Int.negSucc (nat_lit 0x1f2ea331d0489165de3a80158469e2dd33df41726e94b6282a0f22ad8818a94cdee4334a414debe22), Int.negSucc (nat_lit 0x3e7e4cd2a4874b36944f1287228a8a369c5d257ad80115603e3b561122b24db97c9888a574930ee2),
      Int.ofNat (nat_lit 0x9b7f4a877f23bf4796ac33951a8785c4270e62760e2ba46668ba1d8b698a143ee3fcecb283ffcd45), Int.ofNat (nat_lit 0x1a5c73c7e42dbfb22664117f91d01e7ca381b91795bcb55623fb84973eda4519694264e099917511), Int.negSucc (nat_lit 0x21787d2f4320f8c327ec0a262c4d0c039c4b8d685be7e9eff02cad2233ead3850957205faee57754), Int.negSucc (nat_lit 0x72436f30bb72edb263a92fef678bf7ccd5e96a044fd6fe027404e9ddbb65f720685e96a0c15f4b5),
      Int.ofNat (nat_lit 0x5760a42a57853e19055568af4e4d69420092df8c1cc78007e74f1f21f634142de5455e9c91dbd02), Int.ofNat (nat_lit 0x14a43e6f748bcdcdd56b20e394d388bf3285da7ee0e14ecbbc8362a9754590b64a5729f3026e24f), Int.negSucc (nat_lit 0xaffce6cd759d2055c01f89aabd8aa70502f1109a24c8201c999dd6b6f6443f8b7d5252b9282da9), Int.negSucc (nat_lit 0x2b5dab49bb2d50f2adc4854fd20521dfc0062db40dc013ce0c0711471a3e87975ce89d1fd86e9c),
      Int.ofNat (nat_lit 0x115c1c625a9fd8d9165cd89a7daccbd45d5072563ac7943f13abdec65c070ba12040af8a787a04), Int.ofNat (nat_lit 0x458ac37147b0594e3980d68534e044c1f11f70c0aba8a56d8c5c9112487317f1ae4150414e564), Int.negSucc (nat_lit 0x162124de02263d90c4040e63a97eed5a5b60daea6c69a7ed20c08ab62991d7ae930f888097b90), Int.negSucc (nat_lit 0x57ef45e9a89297bd87d15b62f8b356da3eb70e8810f30e4d81ea4cf37f5360b854248cbe9240),
      Int.ofNat (nat_lit 0x17721d3ac072187d76bfb2fd1cf5cf80f5a5a101facc90ed64e85ad4b90dc959d5e9123dbc21), Int.ofNat (nat_lit 0x5a2d1e37137c04dc1744f9c894c01996284eb8386203dde7e44e48633f6178cc5676caa11a5), Int.negSucc (nat_lit 0x1506e80111e55aa01df8b06701e69c1e1ba74cc2026a37b2894cdf9bd94dc1e782f06ade04b), Int.negSucc (nat_lit 0x4ccd88bb6293f255cf31163abd12162f2483d378d59d66045192153a9150f918f39af58e60),
      Int.ofNat (nat_lit 0x10240ae4d419332c9eb8eb1e90fc1fdb8a068234df1b32ce5f28019693f088ac73324eeffc), Int.ofNat (nat_lit 0x375a42d5b89664852572c0845bbc162863d395601f63e34fd03f662bd8c3fbe7e81afa40c), Int.negSucc (nat_lit 0xab2679d8b65e2da7706953152ebc85aabdf23ae522213b7a2656cbc550557fad5325ef76), Int.negSucc (nat_lit 0x2241ca30cc74a1a2d97a04d79e43c93080016b83f38e14c4cdde03a5bc34da7bdc2620dc),
      Int.ofNat (nat_lit 0x62b8494b5aec1a43cc4a5fc3c927c3ef3b4313a95102eaf1b33d2833e97b8c21d38ca57), Int.ofNat (nat_lit 0x126d405abbcc7386b900a706911201bd057c8690d2b0068ebba334b2dd4c72c459cf723), Int.negSucc (nat_lit 0x31eef7a092d502143337d4b4d1f10a39249a03c95b07100f40ff71dd0d97a693efddc3), Int.negSucc (nat_lit 0x8beacec320eea6ed5db039cd878f51ca13572a0aface6cf7fa8da1fee72b22bb047a8),
      Int.ofNat (nat_lit 0x1886ffa94e5478443fea432b3b474df39433558b2bb5f1fc221537e0722f0b7d2003f)],
    [Int.ofNat (nat_lit 0xea7115c927e064f1d3adf1d04bfc34de45077dd87ee82975a46d7b001fbcf6756fdf39727424a608), Int.ofNat (nat_lit 0x116c24669532799b0786c16d4377e81242bb069bc6b517a4bc3e99cf5cf05e64d74b7866532a92633), Int.negSucc (nat_lit 0x2c32fa227fd995e10b08705be6d2b5644abdfe9c8f74fc4cb01dc78fb588d69dd0c6e25d4552606bd), Int.negSucc (nat_lit 0xb88f5dd8b9784cbf74d7e9dce5e5690dccbf2dac4ed231ceb59f3e36940d3c6214852ce3a548ca9e),
      Int.ofNat (nat_lit 0x395a54ee6a3b73bc125e33c04f7a81d8a4aae0681ea8868c773269ab40bb12f40783fcb5a1e5f159a), Int.ofNat (nat_lit 0x1b7935b890a8459787d8031ce2bf4b985efbeaa58b020fcae67e8a2941fb140d09a0bfab9fa1680b), Int.negSucc (nat_lit 0x1fd38cd664bb7e1283639711b0aae40216475b15767bc9548b6d7085af1c6afee833a7d7d162996c8), Int.negSucc (nat_lit 0xd040a766065adb6edb51421181d8e297a0b2c192491704653f6cb9f3f428f82c60917176364c6d7),
      Int.ofNat (nat_lit 0xa25fde54e61ea966c2522dbfe311c99d126d1813e454228d13ce2f10796f5630599c4bde848c7a43), Int.ofNat (nat_lit 0xde5be12838dc358ba4233f2630f7bf7552b7ad1ce97f137875d61fca00523f6d0c5aeeda578bfca), Int.negSucc (nat_lit 0x2338a5fefd0b42b37c7081647a29267ca7c555e6ccf74cc67dbf24d7f36b5a49c54665d5b17e355b), Int.negSucc (nat_lit 0x517670a2095803dbd21ad3280037773342a97272eccde8c6dfc7207500c3c65a619a712ac209791),
      Int.ofNat (nat_lit 0x58ffbb58296fa6a99121bb66a1d8f4c60af7dfa6a25d2fa86e97e3e64a61d80a4515a61e5552552), Int.ofNat (nat_lit 0x10ac01455e2e5c1f96e977a88bd88a94f2f446e9ff8aebd51bbbb9a6b04417f42f6a63ae01b8cda), Int.negSucc (nat_lit 0xa9dab4b1dde2bcc732587d5de9559da6930d568af4bbb26c0a21a3974d2e1bf33304f9eea36a7b), Int.negSucc (nat_lit 0x25d02a9b8c7f81e71a01c7f437e9170907da7d4bdffcb7758b891c82b44f4dc001e13969e04adf),
      Int.ofNat (nat_lit 0xfd573857ffc1748634f86fdfb8eed170bd121e763195a843453922482fe9154dae45e8da87ac8), Int.ofNat (nat_lit 0x4108b2a6161a4fe13ac13a74fad2d8e29531657de4a0659c77fddf5804447b1743b140efe588e), Int.negSucc (nat_lit 0x130e2d35af57aafa23efa6cb436ece0a9fa41ff2adc5ab723817561d52827b712ff325476640d), Int.negSucc (nat_lit 0x5822ccd1d761bf888adce0c516602762dd87ca8c4460908a3ba2e091da7c83f4fa78c2dc525a),
      Int.ofNat (nat_lit 0x130a8f34e6d615234d0193d62ca9b644b15eeefee0b2b620292b4e850cc028d8eadc6f5e49f0), Int.ofNat (nat_lit 0x607cec4b5a9ab1cf91ebd1bc7e81bd02a483dde6dbb0224c9cb91ceb57be1cba7b7197b7ac5), Int.negSucc (nat_lit 0x10308e5793611ed7e5704c97456ebfeff0ecec1c87f25d2980d4d10198e048d2ad2939aa45e), Int.negSucc (nat_lit 0x57407398397a2ee640e1709dd3fe1a8ae6e17cfda6a92063aa0176d793794a296c4f4cf4e6),
      Int.ofNat (nat_lit 0xbee7511a415386211b40659a5b2b5a3f4c0e4920b91e8ee6153daff0cf6c733e31ae6f8d0), Int.ofNat (nat_lit 0x426f34218e1c270c0ec0c28b9074aa0e571512c16753d8516e6d995dd433b88a28d0225a4), Int.negSucc (nat_lit 0x7b78274a60bb8d7033d9a7043903ba3af6ba6896fdd3cb7455fcf624f6dae33a32931a3b), Int.negSucc (nat_lit 0x2b40cd083c5e73562f5b20dbb8915e87f795027a2b0009a415f0b396cd94fd5408da78cd),
      Int.ofNat (nat_lit 0x46a3ef1b7b4d5e5361414d9d9f1f65c85f4d3b82cd7f20bd72f4ffa60d83dfaa8b88a09), Int.ofNat (nat_lit 0x18611e6d66683db4dcdad07936003576a2deb66e547c32bf1fd4b99ff0247e65e182756), Int.negSucc (nat_lit 0x23f068c42b9f26f20941eb4e886fcb2f7c20b40b79969b590a4d13b8c5667ac0884ffa), Int.negSucc (nat_lit 0xc14e71924baeef68d996d23d54c5afa11fa117b67420bd937840d004b752ce3d47332),
      Int.ofNat (nat_lit 0x1399dc30010b5c388c3a654c7eb2ab85137265c200c5a59c73f91b889eec08d30dcfe)],
    [Int.ofNat (nat_lit 0xf43024c0daee2d717662e4c0021496572080121bf27b659d5eca904a5f8377e75be51758703b8665), Int.ofNat (nat_lit 0xdf3cd454bc8f2d3541478c07e7bf8dfa23df8b4de35b8e6c3ac6834bc4937be3e55aa8da1295bd1c), Int.negSucc (nat_lit 0x2d0622eb322e6c9441b801a25bb00f89318b50e823101636bef3e040dd835bad0416cb5cf60434a5e), Int.negSucc (nat_lit 0x2a42c46c6a8dfae2254235af0ee6ce121fe3803d359338411dcc5cdebce86d6ecb69e7516aa32702),
      Int.ofNat (nat_lit 0x28af892c1dc3dee331e42ee447a0f394b7eeaadefe32b6f7041eca2ca3e57e64c8a5f4217bb62b98b), Int.ofNat (nat_lit 0x5bd10e5965addcbbb8288e826df0a2027e3a1eb30eca443bf7841edfd428aca4a7b2c61f1e98f15b), Int.negSucc (nat_lit 0x115e684fa046acd2fbc4ad226cc58f6c4246faa15b508ca1305c3dd9a7bd0c64a36b41921a4ac54d1), Int.negSucc (nat_lit 0x5747bc42db1743a2ddf861002483f05901c92c874282adda137ddea46999f5e228e48c38b09688cc),
      Int.ofNat (nat_lit 0x49d5cc7e13fae90f8aab86a0be9abe437b106eca446b7b26bf99d6660d833ff8d3543348d8f5fdfb), Int.ofNat (nat_lit 0x216ee4d47245e68afa5651ccd4a747353ad205e654f0cd3204895ca5709734a1554a0dfd21c6aaac), Int.negSucc (nat_lit 0xcff1cfc2867b93f0ed1fff71e61eadde7149e467d4b017a425286264a45b9081e7fb79b6db8d168), Int.negSucc (nat_lit 0x771a8dc119ce99c6455aad5c219ac46026726d43bb3f0ca4887260e569ba45177fcef5d8fc4153f),
      Int.ofNat (nat_lit 0x18b7363a1bd87b2295cb2af5cf7aab4c5e753967ed08773c96392694641a72567c9c0f12f5a0ce6), Int.ofNat (nat_lit 0x125b1dfaab6110c1a8b17373c014979b7368df7ec4143a4a534fc9cd91301a46f9e05dfabba07e0), Int.negSucc (nat_lit 0x21dd11671c78bca8c76bb7ad0a50267bded58503b388e14584038ca7f1ad9e12dea0a3e6e06914), Int.negSucc (nat_lit 0x22801d8c2047d15c6ec140f8376ed9f78f6e5a5ef4b46b993255378f68191d848343f12124196e),
      Int.ofNat (nat_lit 0x24d7ad39d72118f03f92902baf127063d4e0447d645ee04353c421f4349015a7dd09baa034b9a), Int.ofNat (nat_lit 0x33fa3e18822b04360bdc6651dbe20076942d7d0f692ab14f9d4ac5d2213cb69ea64f5625282ac), Int.negSucc (nat_lit 0x228c749c60eccd7f6897b0c95fca4f0fd5deef7d2675885ff6a5dc24fee01518ec5e6d1b4db7), Int.negSucc (nat_lit 0x40291cb8b82009d96422486547d606c4c08eb86082ef8521153db2add27df4e2a7c349f0835c),
      Int.ofNat (nat_lit 0x1d7a6d6b6583c1484418662c991a8f45e98764f018045a09b5fbae09d05947521045671f48a), Int.ofNat (nat_lit 0x41a64221da24ee2e97a2394b5299222c85235c52260b1f98e6ab9a4a64c710e8478d861331b), Int.negSucc (nat_lit 0x17e5ba8e9ca76aad27257fd60c51f8bb58586d97fcf435de1abaadf67ec8719daf6ba5c72b), Int.negSucc (nat_lit 0x38513bf5788ad02424593f67517cf700eb7e2633100ce1494d933129bfccf88d733a7b43bf),
      Int.ofNat (nat_lit 0x12aba42b7e0b975fbe9d7c3285c5b5b8ac4e94420dc02f9276522af3fafb2db1c041fcc1d), Int.ofNat (nat_lit 0x2903cd322e750986fc26cae3608540bf6d214bcb551992f42ed09a63c58362e56bfc4099e), Int.negSucc (nat_lit 0xda3f81b6fb93eabb9fbd55f426ce519c0e84ee2a310c488543cad7b2b28272b245e2991), Int.negSucc (nat_lit 0x19ac0b842963740e9ff3f5342594a1d684aed31fcbda59b355884805a484ccae4eea723f),
      Int.ofNat (nat_lit 0x8f2985fd5296d2f3742ea67bb484d5e78acb8a5fb278ff1e89e98c3ec959fe02f76d7a), Int.ofNat (nat_lit 0xdf6c39d1a41299ee0cebe13844c70c10cae1128559eb75ac81220ba96a69a7ff4a87a6), Int.negSucc (nat_lit 0x525783df1f7ed12e8c56481566bc086e23147a2f3e8e18a3cc9b64ff84289ae6b68d7), Int.negSucc (nat_lit 0x6b2e934f403c00775c117e76a01ddcd7d593b5e20f4dbf75a855783f0fac185a4c19e),
      Int.ofNat (nat_lit 0x4609fb978688016a9aa9d08a55b6f4d8d126b55c516e1e43a80dbbe44efb1932fa98)],
    [Int.ofNat (nat_lit 0xfbc45d64b000429ea9932a9bcc51dcb483dcc2ec667ab2a64d7649ec1ed8a8192d6477fa2c4c8045), Int.ofNat (nat_lit 0xa74601d74232ad9ef061d6230933f5cbfd73e7885bcd7018806a8e21ca3a537792b36446b8ce5ff4), Int.negSucc (nat_lit 0x2cf6027dd1c40b7be88c81e7679f8ea28153f28d024c4d3059bd3ef714a97152eef79c9a7e1e94ae0), Int.ofNat (nat_lit 0x3bddb6bb8fb05385887f464ccb43bb9175ca62a3b05ca13dbcf0f3c8235edf5dee30da26016e90bd),
      Int.ofNat (nat_lit 0x29657fd8b7cb2e4c655d2fcf129e466feac8dbe5994733ec06e6310b65124961733d80778b0edd9e1), Int.ofNat (nat_lit 0x189515f154940b2b0447abdaefcfc5f57631b0b2ae411fa1663f2d26fc492f41089c8d4688129e18), Int.negSucc (nat_lit 0x12a57e69df99d326e4f255c1ae1f591bfe21161ac00c58eb69f0e5be749e7b8c4a2e5f0fbdc20f007), Int.negSucc (nat_lit 0x3ea286e4fc01367284d14c685a556060870944a4910e5b94d2d7485acb774534c18466a74afc47d8),
      Int.ofNat (nat_lit 0x54905efaacb4c833a1bc30c36b17b2c46158c867034d9492f980a663185091a0e3534ad4e7fb22d9), Int.ofNat (nat_lit 0x1bcb0a3e3c0bb947a67066d16f3d89024fca1880855358f6ecabb7bcace912357e33bca39f03a4c2), Int.negSucc (nat_lit 0x1000a72900360d1f30f529ecf81ab51eb00bb54802ece45661e35b876951c1d8735a753e5afb3f9a), Int.negSucc (nat_lit 0x697c43b15a542a4d0ea2df5b2f7c381d4737269faa18d498005fdf54cd0aa6df80076089386d3dd),
      Int.ofNat (nat_lit 0x21a1afab66c9b7ad1d610a7a3a04a90c677e884a1686dfdc7891201973c5a8905ed3b1bebfc903d), Int.ofNat (nat_lit 0x10ded353b00868c14371c2c963308d82ea140bd53f1347c3c1544ee65a7174d2258e0851f8bf66d), Int.negSucc (nat_lit 0x356842d694694226eca10230d16259deae027e10e33132da90eb362ac1fbc100e1a1ab85712c28), Int.negSucc (nat_lit 0x2069cbe3d5748d87c39657011c0eb638ab86444c34be5a3d81af0c7aff80ef8eeab4a950a411c7),
      Int.ofNat (nat_lit 0x466b277de40713eaf4ae9edfeb8bd98c8bfab759d23cfb39f400ea1a68555ea36423c87effde5), Int.ofNat (nat_lit 0x31725cfe99816d55b31de4216026c4103593e84c77400e4355e3edc39e5c09a2101e43699cdeb), Int.negSucc (nat_lit 0x5106314782f4b361322db6013b7618e7267e20cd2d9062cac0b995f8d7874708497d0f19d4c0), Int.negSucc (nat_lit 0x3d7147f54d1689d38a0b89ecc9fbf254525dd05a6a4f06c69cc6e7c83ed466394e9418c3f932),
      Int.ofNat (nat_lit 0x5215dc1688769960e0d2cc077d8e0a4356b5e9cf4fdfae012a60ddbf09ff10071f23fbe8e98), Int.ofNat (nat_lit 0x3f09886ceb59e4c35d9d2711efd1cad7710c0c62a628734c73b4dd1aa7985bf8767852c23c3), Int.negSucc (nat_lit 0x4935adf293f9ce610a3897008e1baf196073d6f6bae03a7e5a6320f99a703683f7988cf5a1), Int.negSucc (nat_lit 0x3613ec66ff690970e164f893cad607c3f3b39e1e5d36b8a91ae0c19ffa66bee00edb246069),
      Int.ofNat (nat_lit 0x3973dc37d35c7520f35ac42910e683fc965b12b2593c01d627d155da33f18120159fe9dd1), Int.ofNat (nat_lit 0x27543107b97f7414a3b0a4cec7d427c659af3216186ea1d8c38d66de96d696f84d85e5b06), Int.negSucc (nat_lit 0x279220240c599aa12faa8c956fdf17e185dc499ec2a08984f19cfac5ce9d9dc345568a75), Int.negSucc (nat_lit 0x1892477ef63107615d72b5521208844ff7e0b4261bc03278ec189bd27703468c7bd0884d),
      Int.ofNat (nat_lit 0x17de1e5061036d4007cadc396e4d95f0ae630b270c1873532719fe7d098206c0118e66f), Int.ofNat (nat_lit 0xd575cb0220f2fbd1f364572f71abe894d93c5590dd92a7f6d17addd91f31b13068404a), Int.negSucc (nat_lit 0xc9bc988454e950a05c3f37286eda31cdb66084ae98efeb7a5f8f47332485208946d62), Int.negSucc (nat_lit 0x665d0e483799edd81d29f56341bacddf5ab3e99d69ecc858b05b5d25f3f6d6e9ba57a),
      Int.ofNat (nat_lit 0x7c1ed98aff5e8b473fe6f533922fa147c50abb77ea1907797d04ddc592e095a28f81)],
    [Int.ofNat (nat_lit 0x101b721ef8a05e45b9c4e24247bc34d9fb5e91c0e9e530449f101c08cb615a775646fde3399c7cb58), Int.ofNat (nat_lit 0x68e641e51582f02c81c107c3e195fee1c41464a273f354d9794c6330d319f2a099425cef737f0f9d), Int.negSucc (nat_lit 0x2bfe8e01a3bc9f1a761137e1299205dc084749bcd8fe6fdfde0c3567fe21a9c85224bfafd3928fa4f), Int.ofNat (nat_lit 0xafbaba486e61337b8209fd0acb1f167f7f35649b8f12e98a8fe99580b4ce3bee2599872349951a95),
      Int.ofNat (nat_lit 0x292fec14f0007e7d836e5c26b72cad3688ffdbe4af41791127f142d07e56a3f8b9aab61ecc17fcf3c), Int.negSucc (nat_lit 0x37d5920a1aa97111b9cf956624879d136482d914090821a298f6d0a9d24af6c13471737e82b4d53a), Int.negSucc (nat_lit 0x138cf42b1e5a9145733a05c320a2f341c2e83a837e9472b403f29c3ff894d159fd5111f07788039de), Int.negSucc (nat_lit 0x1f4b3903eeb42fe6b52be03566f84423b3d2311d08bce06e2ced54e2c40b9a24becc121f190e4b62),
      Int.ofNat (nat_lit 0x5e0a96b68f85483c6833e972b9be33b0c4b0d6c8370a2fdfc6a86ed295b92c8dc817908d327b7391), Int.ofNat (nat_lit 0x1423dede4c96885e7653d8d8f447c2091c8d11d64602075d04ffe4f8cfdc500b20bfd9c7941ed3a3), Int.negSucc (nat_lit 0x12e29993c10e6f5d173ee11d65ed3f89b971b36d3808b9ea62a4f44e054d20c839917b583f83dd88), Int.negSucc (nat_lit 0x556c7ed63f810685ca66edce97aa11f493b4c853a5faae06e00cd6ca0bdc1eb2f952220bd60b469),
      Int.ofNat (nat_lit 0x2a91bf336c86975494840c555b761f7056c6a22a028cd090113457fe029d1d7f6b8fc877a27fac4), Int.ofNat (nat_lit 0xe6efeff880071798bb1da5aa1d21f500d2c1331b8c3d89253f0d6c9c92f408c58766ab79ba99bd), Int.negSucc (nat_lit 0x497e707988e01275df046654cfeb10579c3ccff4f8a5fc58e79557a9b25b681c96e7ea9ad74c3e), Int.negSucc (nat_lit 0x1c8daa09ef2405743c187816fbd3f958c68b44c18671dd4811e9a28ea07d80ff96fdcee29a78fa),
      Int.ofNat (nat_lit 0x69674a87d05d81235056079500a42c6578684235b16254da9f38f6fcce6cba125c81d9cc91a7b), Int.ofNat (nat_lit 0x2c3d0940b0b874b74c144e28489be70e5ef9f49dae2452468ffb7da6ca945d4eb5c693a3a06c7), Int.negSucc (nat_lit 0x81cc6059e5155f87be85984c664bd9a974e077184fbfd79ea972de7a0ea11a642d05773e928b), Int.negSucc (nat_lit 0x376a04e9646cc0e0e2a3b263b81955091acc114c836f90502d011360c6ef958ad9f37fe70fff),
      Int.ofNat (nat_lit 0x897b5780a91fd1f6e64d2a646580624bba669ab31aa50f5898556e12e70626d488051701e46), Int.ofNat (nat_lit 0x390aceaac770c9fdb84df237e70f0518a63420bf5c6fff6c8829c2335a6e898b2f173b9376d), Int.negSucc (nat_lit 0x7d42a7a3ff2d7bcac05fc2924caec96a820f680b9c55d1a257e272013efb7090837c09c87b), Int.negSucc (nat_lit 0x30efb46af4e27a7d96fdf184c4d5c3b669f1aceaab834144b4cfcdd3740f771bd6c611810a),
      Int.ofNat (nat_lit 0x628ef024ebeb58a705fc0bca2dc7214382388854bb0026bb997256e2549e091befc94573b), Int.ofNat (nat_lit 0x2383acbceac0c539b9165548b99a76eaa2eb8d969ddf0baa327398ffed9c0334be9f35952), Int.negSucc (nat_lit 0x4343c298e19483df8a1eaa69fa0bb52420a01ba342478e5671ca3b5363add235874cc9b6), Int.negSucc (nat_lit 0x161dafe7b19552d509663ef7f0e19fe55f5a861286f6cb8b55afdd81ebedceba495960ab),
      Int.ofNat (nat_lit 0x27fd9342801e45b742140fb53566e3653ec7588aab851c67979ee436de3777e1c048a09), Int.ofNat (nat_lit 0xbf6d039e3245c5af0a9184663752ade34114884cee438d1836c39bf8b8f1681138695b), Int.negSucc (nat_lit 0x14cf7031c1a67bbf18478a9018c914d543353c1a3b84322258dc03711d55324bc74640), Int.negSucc (nat_lit 0x5b55acd2ea3acc1654066fe6d82ce59b1c73491b0936dbb07369b02bb8770a727d8f9),
      Int.ofNat (nat_lit 0xb043043450643a3ca7f3196c8d5e2e0a04b03e4126da55819908154e0c55c717134b)],
    [Int.ofNat (nat_lit 0x104bd072cf01521f3bc9070c80b38e56e9629ea3ccd4506b514f0172dbf89c13bc8b4bd36f2adc48c), Int.ofNat (nat_lit 0x3333255885115c0e4974f5b67f382e439583d268c1b611649c6296b6f5672ea7fb668fc5b3d9b9a8), Int.negSucc (nat_lit 0x2a5880d053b4ef0659a5d9b1f6730b4ef993af015cd193bc480b40bb7cbdab1ef4e63c2de3b877be9), Int.ofNat (nat_lit 0x114d754f39c87999ada9a6b2d4c09586a7757b4f2e89213dd210fb2510fdd75e956e1fc267279c795),
      Int.ofNat (nat_lit 0x2810a28a289d105cb9c30d414d0ee7d06cf0334a83bebf64da5dcf9490ba1d68507236f61dd72f1ce), Int.negSucc (nat_lit 0x815d7b4c0921e8d36412441fae5947f96225a23221b87ce4514e3a29b2bb03a9442d08f3ee2336de), Int.negSucc (nat_lit 0x13d4166895ea8cbc268961ffd4b8198faecc72fd6f8a79eae6456313c319b16f179c91c7b87218f1e), Int.negSucc (nat_lit 0x1226c8e7c29c270e7251c9263a183ecc4e91c45cb4849e72368b513eff37cb9c777f3591102b144),
      Int.ofNat (nat_lit 0x63bf9a71872592ae797466d650bb264f78802ffbfc19016ce6310ae66b8cec60f5783ce89c8142f0), Int.ofNat (nat_lit 0xc671473a455ca9217631fa0067375ba1978282dc15967404d9f41ee7865f93b9b106d7a646efcaf), Int.negSucc (nat_lit 0x14e2c696f9ef89d08af087331f05aa7b323c042413b9c027e0bef384fad25aac00e044e98a0faee6), Int.negSucc (nat_lit 0x40bf2f4a094f77b527218b5aa80c17e2252144950cd460f7db523459da218baf03ac7247a1ec987),
      Int.ofNat (nat_lit 0x30a1ee316c0b0f6393634c018f89b8ddd3a0011cf23f3057c6da35d3051013cb58ca7a2da9b1f1d), Int.ofNat (nat_lit 0xc1ae397e69d376b178b8a759afa2f9641c9c8cb0bfae838afee3424854956c98f6250dfb8d8663), Int.negSucc (nat_lit 0x534d6a61489c5ad553c8d57344e0de2a242a75326153241d063e1bb75a783ab0f7ee3f05510a9e), Int.negSucc (nat_lit 0x1957665cfa19be406ba7cecde404b1295b4163e9dd755ddfb3a834ab94cf030e0bfeae2409a416),
      Int.ofNat (nat_lit 0x6f421270936033380ca8dedd8bcbc547c27d0829ce2ecb30265f2f9fd97dc53b4cedd3fe00581), Int.ofNat (nat_lit 0x285dfa63ab047913078325bfcde6dfbbeb16bdd5b2e089f48a45d9b15ddab97dd82a2100dc731), Int.negSucc (nat_lit 0x798012fe19502b358cbeea1616c63d21907997e0b747225b95ab45370748dc71817c57a248e9), Int.negSucc (nat_lit 0x3396637e4478882d125ea0814bc1786d39b764e52cb4a0c9cdbb500cd1b52ec2e691ccfd80c2),
      Int.ofNat (nat_lit 0x6fe8444b0c9f6b01731a56ecb9e9d163fbca7ef8dbb7ed0e33f6847ba61294b2ad40a874203), Int.ofNat (nat_lit 0x36979d123a46149762c1b88e5a5b4bc286e8575b56500c39f11f1b19fac7c523c8c21db9fcb), Int.negSucc (nat_lit 0x58b36d8d52ef9591cde6778559edd115d05308f3524d2259565ba72e6f9f0002f0f5e87981), Int.negSucc (nat_lit 0x30aa84d27a1ce11e46fa16d3d121ba68412796fe15b50abbeef6ec84ed3a206389c848842d),
      Int.ofNat (nat_lit 0x3d9c56e6b5482caed9f6417da5cafe03c4848e6ab422335f2f450a5fe49f26beba49ee89e), Int.ofNat (nat_lit 0x24f66ded6a9b402311cc305b8bed6c1ba3ecc24b4c1c573f7323a0396ec3ffea630d7303b), Int.negSucc (nat_lit 0x262b6ec84888b3ddc016e3011b9a3a479ea2aeb5fb275b54dbf6839cee0a3e3c752a64fe), Int.negSucc (nat_lit 0x182969b13f3fec1e5e34417704be2dd4a2dc15552a303d1ed007195ddde0a25dabc8163e),
      Int.ofNat (nat_lit 0x155df36c0a14d67cb55b71cfbf51802bcb8372a491442624186777e3ad4f4a5d10ade13), Int.ofNat (nat_lit 0xdb9011cf429c45d5abe6368d5e4f33e5ff87da81dced2ba7fb80201bea9e0404ce211f), Int.negSucc (nat_lit 0xadc204f982b5fc7aa299b9cb766ac782efec8fd650485311725561623e8bcafae3628), Int.negSucc (nat_lit 0x6ddb0bb961667043c290b9b0445897824a3a0bed391fa159314e3c6e59c5ebb2a0bef),
      Int.ofNat (nat_lit 0x6e90d980f4e8c65ef8725658a52e02ddc49cae006d352460a60e14356701528be8e3)],
    [Int.ofNat (nat_lit 0x105b8fa6533c4640300825effbc502f3c7aeaa0157a0d1fb1e448b507c09b7a5891be6613a6b309a5), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x0),
      Int.ofNat (nat_lit 0x0)]]
  deltas := [(Int.negSucc (nat_lit 0x5), Int.ofNat (nat_lit 0x1)), (Int.ofNat (nat_lit 0x13), Int.negSucc (nat_lit 0x2)), (Int.negSucc (nat_lit 0xb), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0xd), Int.negSucc (nat_lit 0x1)), (Int.negSucc (nat_lit 0x11), Int.ofNat (nat_lit 0x3)), (Int.ofNat (nat_lit 0x7), Int.negSucc (nat_lit 0x0)),
      (Int.ofNat (nat_lit 0x1), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x4), Int.ofNat (nat_lit 0x1)), (Int.ofNat (nat_lit 0x14), Int.negSucc (nat_lit 0x2)), (Int.negSucc (nat_lit 0xa), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0xe), Int.negSucc (nat_lit 0x1)), (Int.negSucc (nat_lit 0x10), Int.ofNat (nat_lit 0x3)),
      (Int.ofNat (nat_lit 0x8), Int.negSucc (nat_lit 0x0)), (Int.ofNat (nat_lit 0x2), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x3), Int.ofNat (nat_lit 0x1)), (Int.ofNat (nat_lit 0x15), Int.negSucc (nat_lit 0x2)), (Int.negSucc (nat_lit 0x9), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0xf), Int.negSucc (nat_lit 0x1)),
      (Int.negSucc (nat_lit 0xf), Int.ofNat (nat_lit 0x3)), (Int.ofNat (nat_lit 0x9), Int.negSucc (nat_lit 0x0)), (Int.ofNat (nat_lit 0x3), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x2), Int.ofNat (nat_lit 0x1)), (Int.ofNat (nat_lit 0x16), Int.negSucc (nat_lit 0x2)), (Int.negSucc (nat_lit 0x8), Int.ofNat (nat_lit 0x2)),
      (Int.ofNat (nat_lit 0x10), Int.negSucc (nat_lit 0x1)), (Int.ofNat (nat_lit 0xa), Int.negSucc (nat_lit 0x0)), (Int.ofNat (nat_lit 0x4), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x1), Int.ofNat (nat_lit 0x1)), (Int.negSucc (nat_lit 0x7), Int.ofNat (nat_lit 0x2)), (Int.ofNat (nat_lit 0xb), Int.negSucc (nat_lit 0x0)),
      (Int.ofNat (nat_lit 0x5), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x0), Int.ofNat (nat_lit 0x1))]
  cnum := Int.ofNat boundNum
  cden := Int.ofNat (10 ^ 79)

/-- Leading words of the certificates of `wit`, in the order of `certsOf wit`. -/
noncomputable def leads : List Lead := [
    ⟨11684, nat_lit 4066774166077116912,
      [nat_lit 80, nat_lit 11, nat_lit 85, nat_lit 1, nat_lit 87, nat_lit 8,
        nat_lit 81, nat_lit 9, nat_lit 82, nat_lit 6, nat_lit 76, nat_lit 2,
        nat_lit 66, nat_lit 13, nat_lit 59, nat_lit 13, nat_lit 51, nat_lit 5,
        nat_lit 46, nat_lit 11, nat_lit 29, nat_lit 0, nat_lit 20, nat_lit 7,
        nat_lit 17, nat_lit 4, nat_lit 0, nat_lit 10, nat_lit 2, nat_lit 5,
        nat_lit 0, nat_lit 21, nat_lit 5972891044358312, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116912,
      [nat_lit 61, nat_lit 9, nat_lit 65, nat_lit 1, nat_lit 66, nat_lit 6,
        nat_lit 62, nat_lit 6, nat_lit 63, nat_lit 4, nat_lit 58, nat_lit 1,
        nat_lit 51, nat_lit 10, nat_lit 45, nat_lit 9, nat_lit 39, nat_lit 4,
        nat_lit 35, nat_lit 8, nat_lit 22, nat_lit 0, nat_lit 15, nat_lit 5,
        nat_lit 13, nat_lit 3, nat_lit 0, nat_lit 8, nat_lit 1, nat_lit 3,
        nat_lit 0, nat_lit 16, nat_lit 4564850062264183, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116949,
      [nat_lit 3669, nat_lit 537, nat_lit 3910, nat_lit 89, nat_lit 3957, nat_lit 387,
        nat_lit 3697, nat_lit 414, nat_lit 3770, nat_lit 290, nat_lit 3465, nat_lit 100,
        nat_lit 3039, nat_lit 619, nat_lit 2706, nat_lit 591, nat_lit 2340, nat_lit 244,
        nat_lit 2131, nat_lit 511, nat_lit 1322, nat_lit 10, nat_lit 949, nat_lit 353,
        nat_lit 812, nat_lit 213, nat_lit 6, nat_lit 494, nat_lit 95, nat_lit 237,
        nat_lit 36, nat_lit 959, nat_lit 271574774672699470, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116910,
      [nat_lit 76, nat_lit 11, nat_lit 81, nat_lit 1, nat_lit 82, nat_lit 8,
        nat_lit 77, nat_lit 8, nat_lit 78, nat_lit 6, nat_lit 72, nat_lit 2,
        nat_lit 63, nat_lit 12, nat_lit 56, nat_lit 12, nat_lit 48, nat_lit 5,
        nat_lit 44, nat_lit 10, nat_lit 27, nat_lit 0, nat_lit 19, nat_lit 7,
        nat_lit 16, nat_lit 4, nat_lit 0, nat_lit 10, nat_lit 1, nat_lit 4,
        nat_lit 0, nat_lit 20, nat_lit 5671899081166472, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116908,
      [nat_lit 137, nat_lit 19, nat_lit 146, nat_lit 3, nat_lit 147, nat_lit 14,
        nat_lit 138, nat_lit 15, nat_lit 140, nat_lit 10, nat_lit 129, nat_lit 3,
        nat_lit 113, nat_lit 23, nat_lit 101, nat_lit 22, nat_lit 87, nat_lit 9,
        nat_lit 79, nat_lit 19, nat_lit 49, nat_lit 0, nat_lit 35, nat_lit 13,
        nat_lit 30, nat_lit 8, nat_lit 0, nat_lit 21, nat_lit 7513, nat_lit 4131426,
        nat_lit 6262815333, nat_lit 3707435078482, nat_lit 10151914156745242, nat_lit 3707435078446, nat_lit 6262815335, nat_lit 4131435,
        nat_lit 7516, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116909,
      [nat_lit 90, nat_lit 13, nat_lit 96, nat_lit 2, nat_lit 97, nat_lit 9,
        nat_lit 91, nat_lit 10, nat_lit 93, nat_lit 7, nat_lit 85, nat_lit 2,
        nat_lit 75, nat_lit 15, nat_lit 66, nat_lit 14, nat_lit 57, nat_lit 6,
        nat_lit 52, nat_lit 12, nat_lit 32, nat_lit 0, nat_lit 23, nat_lit 8,
        nat_lit 20, nat_lit 5, nat_lit 0, nat_lit 16, nat_lit 6323, nat_lit 5254533,
        nat_lit 4707147837, nat_lit 4843689280812, nat_lit 6710649421174519, nat_lit 4843689280789, nat_lit 4707147838, nat_lit 5254539,
        nat_lit 6325, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4062589899586052608,
      [nat_lit 8909663234137464, nat_lit 10532781113332547, nat_lit 13233243621318249, nat_lit 16990388490307377, nat_lit 21747633765004784, nat_lit 27383973895799113,
        nat_lit 33677197584180083, nat_lit 40260787921990044, nat_lit 46579476145985000, nat_lit 51853206239153761, nat_lit 55066008385904430, nat_lit 55004539220018366,
        nat_lit 50379108844215060, nat_lit 40063912177396909, nat_lit 23485557031838181, nat_lit 1158281516750912, nat_lit 24704450814583946, nat_lit 49692325259712721,
        nat_lit 67174606478700660, nat_lit 69286527181023461, nat_lit 49514154500951669, nat_lit 7130869988997857, nat_lit 47392210072073798, nat_lit 89184603100929176,
        nat_lit 84361648122031383, nat_lit 11987535876727171, nat_lit 96590298127374190, nat_lit 129703933190307697, nat_lit 32453458033616873, nat_lit 228558195488536834,
        nat_lit 208293863479246017, nat_lit 69380106167623322, nat_lit 8258503616444999, nat_lit 3831507735923, nat_lit 5780894614, nat_lit 4159177,
        nat_lit 7197, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 3997522295696187694,
      [nat_lit 140630202470247145, nat_lit 140908733080659484, nat_lit 120826471974919766, nat_lit 55150327691235564, nat_lit 59953164656352227, nat_lit 153989508032839242,
        nat_lit 85783482257499098, nat_lit 133481800504863797, nat_lit 106220884681339706, nat_lit 214638837937839462, nat_lit 149481507472115260, nat_lit 63475960231621804,
        nat_lit 18977910993788070, nat_lit 4271700786935583, nat_lit 752594759233486, nat_lit 106432543102281, nat_lit 12292834068953, nat_lit 1173758627991,
        nat_lit 93445194273, nat_lit 6238348266, nat_lit 350417760, nat_lit 16583114, nat_lit 660674, nat_lit 22095,
        nat_lit 617, nat_lit 14, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4067325493536288316,
      [nat_lit 1099650228838909, nat_lit 1089718446496395, nat_lit 1070107691584557, nat_lit 1036253178583727, nat_lit 981872161682644, nat_lit 899225435960561,
        nat_lit 779679450731330, nat_lit 614740142337279, nat_lit 397747841917847, nat_lit 126394862390932, nat_lit 193889553533953, nat_lit 545907324125258,
        nat_lit 896711249593863, nat_lit 1195107310338387, nat_lit 1373009851261494, nat_lit 1353917809374576, nat_lit 1072024450037675, nat_lit 503924693641695,
        nat_lit 290129259876013, nat_lit 1128639773002835, nat_lit 1703487908020062, nat_lit 1650436751813458, nat_lit 737432510498986, nat_lit 839146095823630,
        nat_lit 2204095143512770, nat_lit 1989253848573418, nat_lit 513451999607255, nat_lit 3302578296623083, nat_lit 1315512499767701, nat_lit 5466081063998286,
        nat_lit 3681180924674965, nat_lit 1027306445962326, nat_lit 106861225195598, nat_lit 26173971841, nat_lit 56891236, nat_lit 21394,
        nat_lit 51, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066318777072223585,
      [nat_lit 681677683431062, nat_lit 34076739647206, nat_lit 1231507110795492, nat_lit 2595258444005377, nat_lit 3167617399477078, nat_lit 1605433889485144,
        nat_lit 1939106470780425, nat_lit 3409368553922640, nat_lit 1196608859749448, nat_lit 3687080765951475, nat_lit 4445420069813746, nat_lit 2597887460482835,
        nat_lit 995321327521735, nat_lit 277384479240453, nat_lit 59301150061714, nat_lit 10043354819018, nat_lit 1376399254632, nat_lit 154880663395,
        nat_lit 14455523748, nat_lit 1126727691, nat_lit 73649340, nat_lit 4044833, nat_lit 186589, nat_lit 7211,
        nat_lit 232, nat_lit 6, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116911,
      [nat_lit 148, nat_lit 21, nat_lit 158, nat_lit 3, nat_lit 160, nat_lit 15,
        nat_lit 149, nat_lit 17, nat_lit 152, nat_lit 11, nat_lit 140, nat_lit 3,
        nat_lit 123, nat_lit 24, nat_lit 109, nat_lit 23, nat_lit 94, nat_lit 10,
        nat_lit 86, nat_lit 20, nat_lit 53, nat_lit 0, nat_lit 38, nat_lit 14,
        nat_lit 32, nat_lit 8, nat_lit 0, nat_lit 31, nat_lit 13831, nat_lit 10798769,
        nat_lit 9302244987, nat_lit 8785984118523, nat_lit 10993786433537987, nat_lit 8785984118485, nat_lit 9302244988, nat_lit 10798778,
        nat_lit 13835, nat_lit 11, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116909,
      [nat_lit 80, nat_lit 11, nat_lit 85, nat_lit 2, nat_lit 86, nat_lit 8,
        nat_lit 80, nat_lit 9, nat_lit 82, nat_lit 6, nat_lit 75, nat_lit 1,
        nat_lit 66, nat_lit 13, nat_lit 59, nat_lit 12, nat_lit 51, nat_lit 5,
        nat_lit 46, nat_lit 11, nat_lit 28, nat_lit 0, nat_lit 20, nat_lit 7,
        nat_lit 17, nat_lit 4, nat_lit 0, nat_lit 26, nat_lit 10004, nat_lit 12675107,
        nat_lit 5773945311, nat_lit 10089307986670, nat_lit 5939057053732613, nat_lit 10089307986649, nat_lit 5773945312, nat_lit 12675112,
        nat_lit 10006, nat_lit 15, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4134937968154019097,
      [nat_lit 138419485819466422, nat_lit 138690127105034387, nat_lit 118918724435791291, nat_lit 54274123225843484, nat_lit 59006849669687570, nat_lit 151538392785811838,
        nat_lit 84406523234383736, nat_lit 131337030997147419, nat_lit 104495666365235203, nat_lit 211135322486503377, nat_lit 147022573688338269, nat_lit 62422246381871594,
        nat_lit 18659577785942415, nat_lit 4199198081109063, nat_lit 739650107691916, nat_lit 104574272592078, nat_lit 12074554442119, nat_lit 1152516334474,
        nat_lit 91717304957, nat_lit 6120149117, nat_lit 343591456, nat_lit 16249635, nat_lit 646892, nat_lit 21614,
        nat_lit 602, nat_lit 13, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066756662336732388,
      [nat_lit 18929823544833571, nat_lit 44671097478359, nat_lit 29380763363600571, nat_lit 73281136917043, nat_lit 49870806217685420, nat_lit 118194343301776,
        nat_lit 77953178335676110, nat_lit 170032280127136, nat_lit 105932126886639216, nat_lit 206371090871898, nat_lit 117252610265752897, nat_lit 189134422569210,
        nat_lit 87291128308445284, nat_lit 79894440067713, nat_lit 887471075324469, nat_lit 108146167924471, nat_lit 116069669310896341, nat_lit 236597869083953,
        nat_lit 139804461358329058, nat_lit 86569565361698, nat_lit 46181857512266759, nat_lit 237418388704821, nat_lit 210579582102928543, nat_lit 3531724884577,
        nat_lit 206760091582312745, nat_lit 112501759879797, nat_lit 85092546603521726, nat_lit 61738914305193, nat_lit 18323636546985763, nat_lit 15059889516240,
        nat_lit 2036794055357267, nat_lit 1797716565689, nat_lit 92616328594655, nat_lit 85639395026, nat_lit 69498909, nat_lit 81499,
        nat_lit 82, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 3998358347196640885,
      [nat_lit 138932892156091979, nat_lit 139209455802627845, nat_lit 119371494937344999, nat_lit 54488370258401153, nat_lit 59231099714546168, nat_lit 152143031861440809,
        nat_lit 84759428952048141, nat_lit 131889208099643713, nat_lit 104960881045166969, nat_lit 212099678087895318, nat_lit 147720686553337857, nat_lit 62732035322489965,
        nat_lit 18756802316415737, nat_lit 4222269133799494, nat_lit 743953682780825, nat_lit 105221477347204, nat_lit 12154405942199, nat_lit 1160699817015,
        nat_lit 92420127647, nat_lit 6171043532, nat_lit 346711189, nat_lit 16411837, nat_lit 654046, nat_lit 21881,
        nat_lit 611, nat_lit 14, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4067362094629565203,
      [nat_lit 1172652593296462, nat_lit 1162060418798958, nat_lit 1141146014373020, nat_lit 1105041577273142, nat_lit 1047047352608662, nat_lit 958910545500928,
        nat_lit 831424816671561, nat_lit 655532821410251, nat_lit 424133701430118, nat_lit 134767829308172, nat_lit 206773601653433, nat_lit 582149253800517,
        nat_lit 956223653134417, nat_lit 1274404552982106, nat_lit 1464089309743484, nat_lit 1443705154336050, nat_lit 1143088344738972, nat_lit 537295380248472,
        nat_lit 309407382049690, nat_lit 1203470788991487, nat_lit 1816346456260136, nat_lit 1759686440517949, nat_lit 786141851322716, nat_lit 894777436653158,
        nat_lit 2349832665434779, nat_lit 2120462882848376, nat_lit 547647759116209, nat_lit 3520047115060722, nat_lit 1401049480432094, nat_lit 5822999645961894,
        nat_lit 3920376534971266, nat_lit 1093315888687043, nat_lit 113489027693460, nat_lit 68313342004, nat_lit 85950878, nat_lit 64214,
        nat_lit 96, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066288531682853806,
      [nat_lit 726960209770863, nat_lit 36312884595507, nat_lit 1313256905616083, nat_lit 2767598730269042, nat_lit 3378029174421903, nat_lit 1712125183750498,
        nat_lit 2067955061417916, nat_lit 3636044222587866, nat_lit 1276165835423682, nat_lit 3932440568997871, nat_lit 4741372844365639, nat_lit 2770937225100208,
        nat_lit 1061664345535548, nat_lit 295887261950065, nat_lit 63260165272538, nat_lit 10714512304443, nat_lit 1468480694488, nat_lit 165255412905,
        nat_lit 15425253632, nat_lit 1202441149, nat_lit 78608211, nat_lit 4317810, nat_lit 199217, nat_lit 7701,
        nat_lit 248, nat_lit 6, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116907,
      [nat_lit 117, nat_lit 16, nat_lit 124, nat_lit 3, nat_lit 126, nat_lit 12,
        nat_lit 117, nat_lit 13, nat_lit 120, nat_lit 9, nat_lit 110, nat_lit 2,
        nat_lit 96, nat_lit 19, nat_lit 86, nat_lit 18, nat_lit 74, nat_lit 8,
        nat_lit 67, nat_lit 16, nat_lit 42, nat_lit 0, nat_lit 30, nat_lit 11,
        nat_lit 25, nat_lit 6, nat_lit 0, nat_lit 37, nat_lit 14955, nat_lit 17211162,
        nat_lit 8687960812, nat_lit 13222231252221, nat_lit 8654252610240287, nat_lit 13222231252191, nat_lit 8687960814, nat_lit 17211170,
        nat_lit 14958, nat_lit 22, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116904,
      [nat_lit 43, nat_lit 5, nat_lit 45, nat_lit 1, nat_lit 46, nat_lit 4,
        nat_lit 43, nat_lit 5, nat_lit 44, nat_lit 3, nat_lit 40, nat_lit 0,
        nat_lit 35, nat_lit 6, nat_lit 31, nat_lit 6, nat_lit 27, nat_lit 3,
        nat_lit 25, nat_lit 6, nat_lit 15, nat_lit 0, nat_lit 11, nat_lit 4,
        nat_lit 9, nat_lit 2, nat_lit 0, nat_lit 32, nat_lit 8189, nat_lit 18898926,
        nat_lit 3568865640, nat_lit 13649124706359, nat_lit 3191784847195886, nat_lit 13649124706348, nat_lit 3568865641, nat_lit 18898929,
        nat_lit 8190, nat_lit 26, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4112024092502951244,
      [nat_lit 91887880697198435, nat_lit 92065594181786520, nat_lit 78937935800429884, nat_lit 36024008174858576, nat_lit 39168754722498857, nat_lit 100579825501677310,
        nat_lit 56016336551609137, nat_lit 87160529805451634, nat_lit 69337268160857624, nat_lit 140087507012574258, nat_lit 97538402319115801, nat_lit 41407155423870370,
        nat_lit 12375808686844156, nat_lit 2784611002107339, nat_lit 490388603309385, nat_lit 69317473345387, nat_lit 8001636990940, nat_lit 763533793708,
        nat_lit 60741617872, nat_lit 4051607520, nat_lit 227357392, nat_lit 10746712, nat_lit 427546, nat_lit 14274,
        nat_lit 397, nat_lit 9, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066748663015595361,
      [nat_lit 12594096662397261, nat_lit 65086075148097, nat_lit 19547154472642155, nat_lit 106771088044862, nat_lit 33179273363628150, nat_lit 172209921623749,
        nat_lit 51862603928669654, nat_lit 247738134171759, nat_lit 70477127168902822, nat_lit 300684022089945, nat_lit 78008698570688141, nat_lit 275570090572307,
        nat_lit 58075190035086946, nat_lit 116406727572392, nat_lit 590435966744269, nat_lit 157569674945494, nat_lit 77221687357737496, nat_lit 344724666701260,
        nat_lit 93012563678586061, nat_lit 126132442369690, nat_lit 30725001801658073, nat_lit 345920210408661, nat_lit 140099608712832726, nat_lit 5145728573345,
        nat_lit 137558496455683811, nat_lit 163915834706175, nat_lit 56612495761163893, nat_lit 89954034578257, nat_lit 12190810492105277, nat_lit 21942370278268,
        nat_lit 1355090488041278, nat_lit 2619287434668, nat_lit 61618276258789, nat_lit 124777443605, nat_lit 55066805, nat_lit 131408,
        nat_lit 76, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4021157049537604235,
      [nat_lit 92635917050120942, nat_lit 92822259446952680, nat_lit 79597625334607035, nat_lit 36336167468905600, nat_lit 39495488484253989, nat_lit 101460788489446090,
        nat_lit 56530522403348869, nat_lit 87965055325766794, nat_lit 70015088827962827, nat_lit 141492579063162720, nat_lit 98555557018143991, nat_lit 41858519773427548,
        nat_lit 12517465403022480, nat_lit 2818225659718056, nat_lit 496658936585781, nat_lit 70260454231955, nat_lit 8117981049737, nat_lit 775457169176,
        nat_lit 61765633881, nat_lit 4125760906, nat_lit 231902856, nat_lit 10983041, nat_lit 437970, nat_lit 14663,
        nat_lit 410, nat_lit 9, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4067221740233608941,
      [nat_lit 892708311796905, nat_lit 884643294240281, nat_lit 868719256840336, nat_lit 841230509552503, nat_lit 797076829490493, nat_lit 729975860724081,
        nat_lit 632919586019433, nat_lit 499013762935270, nat_lit 322854008815667, nat_lit 102569655209155, nat_lit 157428475193707, nat_lit 443175466362945,
        nat_lit 727922215824180, nat_lit 970109684999491, nat_lit 1114471714685913, nat_lit 1098919018299850, nat_lit 870054373586346, nat_lit 408910672005789,
        nat_lit 235567825868687, nat_lit 916033997312444, nat_lit 1382409120829528, nat_lit 1339152695109471, nat_lit 598120377908269, nat_lit 681060813442608,
        nat_lit 1788036790744846, nat_lit 1613048947645685, nat_lit 417062919976702, nat_lit 2677204788623825, nat_lit 1064049381637397, nat_lit 4424489320850495,
        nat_lit 2977162725837361, nat_lit 829224552869400, nat_lit 85739309418045, nat_lit 108758901305, nat_lit 80176547, nat_lit 113941,
        nat_lit 102, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066404446812145373,
      [nat_lit 553454520034363, nat_lit 27607150675567, nat_lit 999737856401765, nat_lit 2106966503943953, nat_lit 2571775467062258, nat_lit 1303551485423274,
        nat_lit 1574443214827192, nat_lit 2768498530166161, nat_lit 971676455054497, nat_lit 2994486715687250, nat_lit 3610656564058174, nat_lit 2110263401265650,
        nat_lit 808592643390966, nat_lit 225375266626257, nat_lit 48189577680817, nat_lit 8162893632514, nat_lit 1118912101597, nat_lit 125935364719,
        nat_lit 11757051949, nat_lit 916676087, nat_lit 59940505, nat_lit 3293323, nat_lit 151998, nat_lit 5878,
        nat_lit 189, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11684, nat_lit 4066774166077116904,
      [nat_lit 67, nat_lit 9, nat_lit 71, nat_lit 2, nat_lit 72, nat_lit 7,
        nat_lit 67, nat_lit 7, nat_lit 68, nat_lit 5, nat_lit 63, nat_lit 1,
        nat_lit 55, nat_lit 10, nat_lit 49, nat_lit 10, nat_lit 42, nat_lit 4,
        nat_lit 38, nat_lit 9, nat_lit 24, nat_lit 0, nat_lit 17, nat_lit 6,
        nat_lit 14, nat_lit 3, nat_lit 0, nat_lit 39, nat_lit 11817, nat_lit 21058700,
        nat_lit 5727003574, nat_lit 15103560588331, nat_lit 4957961296618507, nat_lit 15103560588313, nat_lit 5727003574, nat_lit 21058704,
        nat_lit 11819, nat_lit 30, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11554, nat_lit 4071762322998810540,
      []⟩,
    ⟨11786, nat_lit 3249801168361241644,
      [nat_lit 58334699147647457, nat_lit 499431736876355, nat_lit 2328817436710, nat_lit 49892875668, nat_lit 20640599, nat_lit 1993071,
        nat_lit 2586, nat_lit 43, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11941, nat_lit 4204849789161031425,
      [nat_lit 240889321242638532, nat_lit 313485315550714, nat_lit 299176718888, nat_lit 241236419, nat_lit 505576, nat_lit 73,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11942, nat_lit 3023649013293328499,
      [nat_lit 793249653691710970, nat_lit 7732928759605612, nat_lit 45922467728504, nat_lit 313588043789, nat_lit 3815486028, nat_lit 5850260,
        nat_lit 123258, nat_lit 38, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11942, nat_lit 3919430712538937396,
      [nat_lit 110140628853007097, nat_lit 170082600556617, nat_lit 131910428830, nat_lit 159701492, nat_lit 242315, nat_lit 74,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11943, nat_lit 2378657121123696850,
      [nat_lit 359815977482069259, nat_lit 4160471536695815, nat_lit 19693852840503, nat_lit 199367639814, nat_lit 1800118215, nat_lit 4904001,
        nat_lit 61486, nat_lit 27, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11943, nat_lit 2783910649256922085,
      [nat_lit 49526808159983874, nat_lit 90761533696803, nat_lit 54717604464, nat_lit 98288929, nat_lit 112383, nat_lit 55,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11943, nat_lit 3203320850374119466,
      [nat_lit 364201644585128423, nat_lit 5796107332608982, nat_lit 23130779487965, nat_lit 415250443126, nat_lit 3206715332, nat_lit 15745777,
        nat_lit 153675, nat_lit 236, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11554, nat_lit 4066774166077116907,
      []⟩,
    ⟨5219, nat_lit 4595852515693371038,
      [nat_lit 70443246324177355, nat_lit 1658013805659961, nat_lit 5611424463898, nat_lit 118889737978, nat_lit 71439920, nat_lit 4806321,
        nat_lit 4023, nat_lit 120, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0]⟩,
    ⟨5375, nat_lit 4409095152110166489,
      [nat_lit 1519533018875824461, nat_lit 7244039547982767, nat_lit 269547866453216, nat_lit 464090828406, nat_lit 18464325909, nat_lit 10863469,
        nat_lit 713292, nat_lit 1310, nat_lit 17, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5376, nat_lit 3847747013771596468,
      [nat_lit 882534937021214020, nat_lit 2392938094390827, nat_lit 196171504510764, nat_lit 61513342998, nat_lit 16289890936, nat_lit 32090782,
        nat_lit 759473, nat_lit 2513, nat_lit 22, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5377, nat_lit 2762002945686766316,
      [nat_lit 395900625580560449, nat_lit 68886666352407, nat_lit 68059837810880, nat_lit 73685572032, nat_lit 4220430177, nat_lit 12461943,
        nat_lit 145705, nat_lit 615, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5377, nat_lit 3551787428004393923,
      [nat_lit 393211368287082697, nat_lit 737927458553415, nat_lit 66185187820663, nat_lit 163303910371, nat_lit 4749118595, nat_lit 12283423,
        nat_lit 176131, nat_lit 519, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5377, nat_lit 4329827750206115070,
      [nat_lit 384182584680195829, nat_lit 1513394500573967, nat_lit 62830125243838, nat_lit 254949023136, nat_lit 4397134424, nat_lit 16963568,
        nat_lit 157587, nat_lit 637, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 2564956571151244243,
      [nat_lit 207330664116156516, nat_lit 1450304298734195, nat_lit 41308640981816, nat_lit 276990417919, nat_lit 3551314846, nat_lit 21828631,
        nat_lit 154290, nat_lit 994, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 2945029566707855543,
      [nat_lit 172769190426164044, nat_lit 1490286116090519, nat_lit 25604135941048, nat_lit 210216243340, nat_lit 1657960634, nat_lit 12442517,
        nat_lit 52944, nat_lit 431, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 3277714656402882536,
      [nat_lit 159677494076793785, nat_lit 1776314609186872, nat_lit 21992107581721, nat_lit 240275679132, nat_lit 1342716764, nat_lit 13792982,
        nat_lit 43541, nat_lit 438, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 3582070831716553580,
      [nat_lit 144478634140959027, nat_lit 2016325953879640, nat_lit 17950962497879, nat_lit 263809983773, nat_lit 1013093637, nat_lit 13675556,
        nat_lit 39788, nat_lit 382, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 3869789891585386543,
      [nat_lit 142479749378175012, nat_lit 2814177989294486, nat_lit 19036615221768, nat_lit 454130056610, nat_lit 1182727325, nat_lit 30031783,
        nat_lit 60121, nat_lit 1102, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 4118736381425005870,
      [nat_lit 106953428031206406, nat_lit 2354778066866985, nat_lit 8415252386736, nat_lit 291346077881, nat_lit 268455742, nat_lit 15214465,
        nat_lit 11097, nat_lit 451, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 4313541359368704935,
      [nat_lit 87790796266295092, nat_lit 2427679174580355, nat_lit 3730677925443, nat_lit 293047065138, nat_lit 98770425, nat_lit 15320282,
        nat_lit 3608, nat_lit 465, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 4469612998570808384,
      [nat_lit 68265182743258905, nat_lit 2446703741159517, nat_lit 283465138727, nat_lit 210285045345, nat_lit 182153046, nat_lit 8693026,
        nat_lit 22001, nat_lit 225, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5378, nat_lit 4592082772622334955,
      [nat_lit 53572072313655807, nat_lit 3073515753244957, nat_lit 5554671496859, nat_lit 341545840440, nat_lit 85626798, nat_lit 18907067,
        nat_lit 31926, nat_lit 661, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5379, nat_lit 2336081885459680388,
      [nat_lit 13610782861624443, nat_lit 1173863856791882, nat_lit 3730335842339, nat_lit 104103710453, nat_lit 143378280, nat_lit 4754003,
        nat_lit 2397, nat_lit 137, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5379, nat_lit 2354074111923353967,
      [nat_lit 4426986049439155, nat_lit 1119220621660415, nat_lit 5366841687164, nat_lit 100092349114, nat_lit 257775189, nat_lit 4758363,
        nat_lit 2118, nat_lit 143, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩,
    ⟨5379, nat_lit 2357387344022637696,
      [nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0]⟩]

/-- The witness has the shape the certificate program expects. -/
theorem shape : shapeOk wit = true := by decide +kernel

/-- M6. Every entry of `leads` passes the word test. -/
theorem leads_pass : allLeadOk leads = true := by decide +kernel

/-- M6. The lists the program computes from `wit` lie under `leads`, entry by entry. -/
theorem certificates_match : matchAll (certsOf wit) leads = true := by decide +kernel

/-- M4/M7. Every certificate of the witness is a polynomial that is nonnegative wherever
    `z z ≤ 1`, in every linearly ordered commutative ring with `0 ≤ 1`. -/
theorem autocorrelation_certificates {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (hlin : Linear O) (r : Nat) (z : α) (hz : O.le (O.mul z z) O.one) :
    O.le O.zero (chebSum O z (nthC (certsOf wit) r)) :=
  matched_nonneg O h01 hlin (certsOf wit) leads leads_pass certificates_match r z hz

/-- The claimed bound is larger than the previous best lower bound `410378195722515456620959705443425185743805 / 10^42`. -/
theorem bound_exceeds_record : 410378195722515456620959705443425185743805 * 10 ^ 79 < boundNum * 10 ^ 42 := by
  decide +kernel

/-- A function small enough to follow by hand: spike mass 1, `b(x) = 4 (x - 1/4)` on
    `[1/4, 3/4]` and `b = 2` on `[3/4, 1]`, total mass 2, claimed bound `1/5`. -/
noncomputable def toy : Witness where
  wd := 32
  qb := 2
  deg := 1
  t0 := Int.ofNat (nat_lit 0x1)
  spike := Int.ofNat (nat_lit 0x1)
  lat := [(Int.ofNat (nat_lit 0x1), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x0), Int.ofNat (nat_lit 0x1)), (Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x1))]
  pieces := [
    [Int.ofNat (nat_lit 0x0), Int.ofNat (nat_lit 0x4)],
    [Int.ofNat (nat_lit 0x2), Int.ofNat (nat_lit 0x0)]]
  deltas := [(Int.ofNat (nat_lit 0x1), Int.ofNat (nat_lit 0x0)), (Int.negSucc (nat_lit 0x1), Int.ofNat (nat_lit 0x1)), (Int.negSucc (nat_lit 0x0), Int.ofNat (nat_lit 0x1))]
  cnum := Int.ofNat (nat_lit 0x1)
  cden := Int.ofNat (nat_lit 0x5)

theorem toy_shape : shapeOk toy = true := by decide +kernel

theorem toy_pass : allOk (certsOf toy) = true := by decide +kernel

/-- M4. For the small function the kernel runs the whole program: all its certificates are
    nonnegative polynomials, so its autocorrelation density is at least `(1/5) 2^2` on `(0, 1]`. -/
theorem toy_certificates {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (hlin : Linear O) (r : Nat) (z : α) (hz : O.le (O.mul z z) O.one) :
    O.le O.zero (chebSum O z (nthC (certsOf toy) r)) :=
  certs_nonneg O h01 hlin toy toy_pass r z hz

end BarnardSteinerbergerLBChecked
