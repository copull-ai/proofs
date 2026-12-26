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

theorem cancelL (a : Nat) {b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem cancelR {a b : Nat} (c : Nat) (h : a + c = b + c) : a = b :=
  cancelL c ((Nat.add_comm c a).trans (h.trans (Nat.add_comm b c)))

theorem rdistrib (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm _ _).trans
    ((Nat.mul_add _ _ _).trans
      (congr (congrArg Nat.add (Nat.mul_comm c a)) (Nat.mul_comm c b)))

theorem mulA (a b : Nat) : (c : Nat) → (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (mulA a b c)).trans (Nat.mul_add _ _ _).symm

theorem subTail (x : Nat) : (m : Nat) → (x + m) - m = x
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ_eq_sub ..).trans (subTail x m)

theorem putBack {m x : Nat} (h : m ≤ x) : (x - m) + m = x := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem le_trans_w {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem pow2_pos : (k : Nat) → 0 < 2 ^ k
  | 0 => Nat.zero_lt_succ 0
  | _ + 1 => Nat.mul_pos (pow2_pos _) (Nat.zero_lt_succ 1)

theorem pow2_add (a : Nat) : (b : Nat) → 2 ^ a * 2 ^ b = 2 ^ (a + b)
  | 0 => Nat.mul_one _
  | b + 1 => by
    change 2 ^ a * (2 ^ b * 2) = 2 ^ (a + b) * 2
    rw [← mulA, pow2_add a b]

theorem pow_pos_w (b : Nat) (hb : 0 < b) : (k : Nat) → 0 < b ^ k
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => Nat.mul_pos (pow_pos_w b hb k) hb

theorem modCoreEq (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
  have sm : ∀ u, u < y → Nat.modCore u y = u := fun u hu => by
    unfold Nat.modCore; split
    · rw [Nat.modCore.go]; split
      · exact False.elim (Nat.not_le_of_gt hu (by assumption))
      · rfl
    · contradiction
  cases x with
  | zero => exact sm 0 hy
  | succ n =>
    change Nat.modCore (n + 1) y = (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1)
    split
    · rfl
    · exact sm (n + 1) (Nat.lt_of_not_ge (by assumption))

theorem division (x y : Nat) (hy : 0 < y) : y * (x / y) + x % y = x := by
  have go : ∀ f u (hf : u < f),
      y * Nat.div.go y hy f u hf + Nat.modCore.go y hy f u hf = u := by
    intro f; induction f with
    | zero => intro u hf; exact False.elim (Nat.not_succ_le_zero u hf)
    | succ _ ih =>
      intro u hf; rw [Nat.div.go, Nat.modCore.go]; split
      · rename_i hx; rw [Nat.mul_succ, Nat.add_right_comm, ih, putBack hx]
      · exact Nat.zero_add u
  rw [← modCoreEq x y hy]; change y * Nat.div x y + Nat.modCore x y = x
  unfold Nat.div Nat.modCore; split
  · apply go
  · contradiction

theorem rem_lt (x y : Nat) (hy : 0 < y) : x % y < y :=
  modCoreEq x y hy ▸ Nat.modCore_lt hy

theorem components (x y q r : Nat) (hy : 0 < y) (hr : r < y) (e : y * q + r = x) :
    x / y = q ∧ x % y = r := by
  have fb : ∀ a b c d, c < y → a < b → y * a + c ≠ y * b + d := fun a b c d hc hab eq =>
    Nat.lt_irrefl _ (eq ▸ Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _)
      (le_trans_w (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y * b) d)))
  have t := (division x y hy).trans e.symm
  have l : x / y = q := Nat.le_antisymm
    (Nat.le_of_not_gt (fun h => fb _ _ _ _ hr h t.symm))
    (Nat.le_of_not_gt (fun h => fb _ _ _ _ (rem_lt _ _ hy) h t))
  rw [l] at t
  exact ⟨l, cancelL _ t⟩

theorem quot_quot (n a c : Nat) (ha : 0 < a) (hc : 0 < c) : n / a / c = n / (a * c) := by
  have e := Nat.add_lt_add_left (rem_lt n a ha) (a * (n / a % c))
  rw [← Nat.mul_succ] at e
  exact (components n (a * c) (n / a / c) (a * (n / a % c) + n % a) (Nat.mul_pos ha hc)
    (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left a (rem_lt _ c hc)))
    (by rw [mulA, ← Nat.add_assoc, ← Nat.mul_add, division _ _ hc, division _ _ ha])).1.symm

/-! ## 2. Unboxed UInt8 / UInt32 / UInt64 Non-Overflow & M5 Scalar Bridges -/

private theorem zero_sub_w : (k : Nat) → 0 - k = 0
  | 0 => rfl
  | k + 1 => congrArg Nat.pred (zero_sub_w k)

private theorem sub_add_zero_w (a k : Nat) : a - (a + k) = 0 := by
  induction a with
  | zero => rw [Nat.zero_add]; exact zero_sub_w k
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]; exact ih

theorem sub_eq_zero_of_le_w {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  exact sub_add_zero_w a k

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

structure Semi (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero

theorem Semi.add_zero {α : Type} (S : Semi α) (a : α) : S.add a S.zero = a :=
  (S.add_comm a S.zero).trans (S.zero_add a)

theorem Semi.add_left_comm {α : Type} (S : Semi α) (a b c : α) :
    S.add a (S.add b c) = S.add b (S.add a c) := by
  rw [← S.add_assoc, S.add_comm a b, S.add_assoc]

def natSemi : Semi Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := mulA
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  left_distrib := Nat.mul_add
  right_distrib := rdistrib
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero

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

/-! ## 2. Quotient-Free Signed Integer Pair `Rep := Nat × Nat` -/

abbrev Rep := Nat × Nat

def repEq (x y : Rep) : Prop := x.1 + y.2 = y.1 + x.2
def repZero : Rep := (0, 0)
def repOne  : Rep := (1, 0)
def repNeg (x : Rep) : Rep := (x.2, x.1)
def repAdd (x y : Rep) : Rep := (x.1 + y.1, x.2 + y.2)
def repMul (x y : Rep) : Rep := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem repEq_refl (x : Rep) : repEq x x := rfl
theorem repEq_symm {x y : Rep} (h : repEq x y) : repEq y x := h.symm

private theorem add4_mid_a (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem repEq_trans {x y z : Rep} (h1 : repEq x y) (h2 : repEq y z) : repEq x z := by
  unfold repEq at h1 h2 ⊢
  apply cancelR y.2
  apply cancelR y.1
  have eq1 : x.1 + z.2 + y.2 + y.1 = (x.1 + y.2) + (y.1 + z.2) := by
    rw [Nat.add_assoc (x.1 + z.2), add4_mid_a, Nat.add_comm z.2 y.1]
  have eq2 : z.1 + x.2 + y.2 + y.1 = (y.1 + x.2) + (z.1 + y.2) := by
    rw [Nat.add_assoc (z.1 + x.2), add4_mid_a,
        Nat.add_comm (z.1 + y.2), Nat.add_comm x.2 y.1]
  rw [eq1, eq2, h1, h2]

theorem repAdd_comm (x y : Rep) : repEq (repAdd x y) (repAdd y x) := by
  unfold repEq repAdd
  rw [Nat.add_comm x.1 y.1, Nat.add_comm x.2 y.2]

theorem repAdd_assoc (x y z : Rep) :
    repEq (repAdd (repAdd x y) z) (repAdd x (repAdd y z)) := by
  unfold repEq repAdd
  rw [Nat.add_assoc x.1 y.1 z.1, Nat.add_assoc x.2 y.2 z.2]

theorem repZero_add (x : Rep) : repEq (repAdd repZero x) x := by
  unfold repEq repAdd repZero
  rw [Nat.zero_add, Nat.zero_add]

theorem repAdd_neg (x : Rep) : repEq (repAdd x (repNeg x)) repZero := by
  unfold repEq repAdd repNeg repZero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem repMul_comm (x y : Rep) : repEq (repMul x y) (repMul y x) := by
  unfold repEq repMul
  rw [Nat.mul_comm x.1 y.1, Nat.mul_comm x.2 y.2,
      Nat.mul_comm x.1 y.2, Nat.mul_comm x.2 y.1, Nat.add_comm (y.2 * x.1)]

theorem repOne_mul (x : Rep) : repEq (repMul repOne x) x := by
  unfold repEq repMul repOne
  dsimp only
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]

theorem repLeft_distrib (x y z : Rep) :
    repEq (repMul x (repAdd y z)) (repAdd (repMul x y) (repMul x z)) := by
  unfold repEq repMul repAdd
  have p1 : x.1 * (y.1 + z.1) + x.2 * (y.2 + z.2) =
            (x.1 * y.1 + x.2 * y.2) + (x.1 * z.1 + x.2 * z.2) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (x.1 * z.1),
        Nat.add_comm (x.1 * z.1) (x.2 * y.2), Nat.add_assoc (x.2 * y.2), ← Nat.add_assoc]
  have p2 : x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) =
            (x.1 * y.2 + x.2 * y.1) + (x.1 * z.2 + x.2 * z.1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (x.1 * z.2),
        Nat.add_comm (x.1 * z.2) (x.2 * y.1), Nat.add_assoc (x.2 * y.1), ← Nat.add_assoc]
  rw [p1, p2]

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

-- [trism-project] module Core.Poly

/-!
# Core.Poly — L0 coefficient lists, exact products and packed certificates

A list of natural numbers is read as the coefficients of a polynomial. The module proves
the facts an exact convolution checker relies on:

* the schoolbook product of two lists evaluates to the product of the evaluations, at
  every radix, and its coefficients are the Cauchy sums;
* two lists whose coefficients stay below the radix and whose evaluations agree have the
  same coefficients, so one big multiplication decides every coefficient at once;
* a packed certificate: from three products of packed numbers and one pass over the
  digits of their combination, every coefficient of the signed self-product of `p - q`
  lies in `[-M, M]`.
-/

namespace Core.Poly

open Core.Word

/-! ## 5. Halving: the same certificate for long lists

The checks above walk a packed number digit by digit. For long lists the same facts are read
by halving: a packed number of `2^d` digits is split into its lower and upper half, so the
work per level is linear in the length of the number. -/

theorem div_one_w (n : Nat) : n / 1 = n :=
  (components n 1 n 0 (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
    ((Nat.add_zero _).trans (Nat.one_mul n))).1

end Core.Poly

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
open Core.Poly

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

theorem add_sub_cancel_left {α : Type} (R : CRing α) (a b : α) : R.sub (R.add a b) a = b := by
  unfold CRing.sub
  rw [R.add_comm a b, R.add_assoc, R.add_neg, R.add_zero]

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

theorem cast_mul {α : Type} (O : OrderedRing α) (a : Nat) :
    ∀ b, natCast O (a * b) = O.mul (natCast O a) (natCast O b)
  | 0 => (O.mul_zero _).symm
  | b + 1 => by
    show natCast O (a * b + a) = O.mul (natCast O a) (O.add (natCast O b) O.one)
    rw [cast_add, cast_mul O a b, O.left_distrib, O.mul_one]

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

/-! ## 5. From the test to the inequalities -/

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

-- [trism-project] module Core.RingNF

/-!
# Core.RingNF — L0 identities of commutative (semi)rings by evaluation of normal forms

An expression built from atoms, natural numbers, sums and products is rewritten as a sorted list
of monomials with natural coefficients. Two expressions with the same list denote the same
element in every commutative semiring, for every choice of the atoms; the kernel compares the
lists. For a commutative ring an expression with differences is split into a positive and a
negative part, and `x = y` follows from `x⁺ + y⁻ = y⁺ + x⁻`.
-/

namespace Core.RingNF

open Core.Word
open Core.Algebra
open Core.StepConv

/-! ## 1. Commutative semirings -/

/-- A semiring with a commutative product. -/
structure CSemi (α : Type) extends Semi α where
  mul_comm : ∀ a b, mul a b = mul b a

/-- The natural numbers. -/
def natCSemi : CSemi Nat where
  toSemi := natSemi
  mul_comm := Nat.mul_comm

/-- A commutative ring, with its difference forgotten. -/
def ringCSemi {α : Type} (R : CRing α) : CSemi α where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := R.zero_mul
  mul_zero := R.mul_zero
  mul_comm := R.mul_comm

theorem mul_left_comm {α : Type} (C : CSemi α) (a b c : α) :
    C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

theorem mul4S {α : Type} (C : CSemi α) (a b c d : α) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
  rw [C.mul_assoc, ← C.mul_assoc b c d, C.mul_comm b c, C.mul_assoc c b d, ← C.mul_assoc]

/-! ## 2. Expressions and what they denote -/

/-- Entry `i` of a list, `d` beyond its end. -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [] => fun _ => d
  | x :: xs => fun i =>
    match i with
    | 0 => x
    | i + 1 => nth d xs i

/-- The image of a natural number in a semiring. -/
def ncS {α : Type} (C : CSemi α) : Nat → α
  | 0 => C.zero
  | k + 1 => C.add (ncS C k) C.one

/-- Semiring expressions: atom, natural number, sum, product. -/
inductive SE where
  | v : Nat → SE
  | n : Nat → SE
  | a : SE → SE → SE
  | m : SE → SE → SE

def denS {α : Type} (C : CSemi α) (env : List α) : SE → α
  | SE.v i => nth C.zero env i
  | SE.n k => ncS C k
  | SE.a x y => C.add (denS C env x) (denS C env y)
  | SE.m x y => C.mul (denS C env x) (denS C env y)

theorem nc_add {α : Type} (C : CSemi α) (a : Nat) :
    ∀ b, ncS C (a + b) = C.add (ncS C a) (ncS C b)
  | 0 => (C.toSemi.add_zero _).symm
  | b + 1 => by
    show C.add (ncS C (a + b)) C.one = C.add (ncS C a) (C.add (ncS C b) C.one)
    rw [nc_add C a b, C.add_assoc]

theorem nc_mul {α : Type} (C : CSemi α) (a : Nat) :
    ∀ b, ncS C (a * b) = C.mul (ncS C a) (ncS C b)
  | 0 => (C.mul_zero _).symm
  | b + 1 => by
    show ncS C (a * b + a) = C.mul (ncS C a) (C.add (ncS C b) C.one)
    rw [nc_add, nc_mul C a b, C.left_distrib, C.mul_one]

/-! ## 3. Normal forms: sorted monomials with natural coefficients -/

/-- Insert an atom into a sorted monomial. -/
noncomputable def insV (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: insV x ys

/-- Product of two monomials. -/
noncomputable def mulM : List Nat → List Nat → List Nat
  | [] => fun b => b
  | x :: xs => fun b => insV x (mulM xs b)

noncomputable def eqM : List Nat → List Nat → Bool
  | [] => fun b =>
    match b with
    | [] => true
    | _ :: _ => false
  | x :: xs => fun b =>
    match b with
    | [] => false
    | y :: ys => Nat.beq x y && eqM xs ys

/-- Lexicographic order, a proper prefix first. -/
noncomputable def ltM : List Nat → List Nat → Bool
  | [] => fun b =>
    match b with
    | [] => false
    | _ :: _ => true
  | x :: xs => fun b =>
    match b with
    | [] => false
    | y :: ys => Nat.blt x y || (Nat.beq x y && ltM xs ys)

/-- Add the term `c m` to a sorted polynomial. -/
noncomputable def addT (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [(m, c)]
  | t :: p =>
    match eqM m t.1 with
    | true => (t.1, c + t.2) :: p
    | false =>
      match ltM m t.1 with
      | true => (m, c) :: t :: p
      | false => t :: addT m c p

noncomputable def addQ : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => fun q => q
  | t :: p => fun q => addT t.1 t.2 (addQ p q)

/-- The polynomial times the term `c m`. -/
noncomputable def mulT (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | t :: q => addT (mulM m t.1) (c * t.2) (mulT m c q)

noncomputable def mulQ : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => fun _ => []
  | t :: p => fun q => addQ (mulT t.1 t.2 q) (mulQ p q)

/-- The normal form of an expression. -/
noncomputable def norm : SE → List (List Nat × Nat)
  | SE.v i => [([i], 1)]
  | SE.n k =>
    match k with
    | 0 => []
    | k + 1 => [([], k + 1)]
  | SE.a x y => addQ (norm x) (norm y)
  | SE.m x y => mulQ (norm x) (norm y)

noncomputable def eqQ : List (List Nat × Nat) → List (List Nat × Nat) → Bool
  | [] => fun q =>
    match q with
    | [] => true
    | _ :: _ => false
  | t :: p => fun q =>
    match q with
    | [] => false
    | u :: q' => eqM t.1 u.1 && Nat.beq t.2 u.2 && eqQ p q'

def denM {α : Type} (C : CSemi α) (env : List α) : List Nat → α
  | [] => C.one
  | i :: m => C.mul (nth C.zero env i) (denM C env m)

def denQ {α : Type} (C : CSemi α) (env : List α) : List (List Nat × Nat) → α
  | [] => C.zero
  | t :: p => C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p)

theorem eqM_sound : ∀ (a b : List Nat), eqM a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    have s := Core.AcorrCert.both h
    rw [Nat.eq_of_beq_eq_true s.1, eqM_sound xs ys s.2]

theorem eqQ_sound : ∀ (p q : List (List Nat × Nat)), eqQ p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (m1, c1) :: p, (m2, c2) :: q, h => by
    have s := Core.AcorrCert.both h
    have s1 := Core.AcorrCert.both s.1
    have e1 : m1 = m2 := eqM_sound m1 m2 s1.1
    have e2 : c1 = c2 := Nat.eq_of_beq_eq_true s1.2
    rw [e1, e2, eqQ_sound p q s.2]

theorem den_insV {α : Type} (C : CSemi α) (env : List α) (x : Nat) :
    ∀ l, denM C env (insV x l) = C.mul (nth C.zero env x) (denM C env l)
  | [] => rfl
  | y :: ys => by
    show denM C env (match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: insV x ys) = _
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show C.mul (nth C.zero env y) (denM C env (insV x ys)) =
        C.mul (nth C.zero env x) (C.mul (nth C.zero env y) (denM C env ys))
      rw [den_insV C env x ys, mul_left_comm]

theorem den_mulM {α : Type} (C : CSemi α) (env : List α) :
    ∀ a b, denM C env (mulM a b) = C.mul (denM C env a) (denM C env b)
  | [], b => (C.one_mul _).symm
  | x :: xs, b => by
    show denM C env (insV x (mulM xs b)) = C.mul (C.mul (nth C.zero env x) (denM C env xs)) (denM C env b)
    rw [den_insV, den_mulM C env xs b, C.mul_assoc]

theorem den_addT {α : Type} (C : CSemi α) (env : List α) (m : List Nat) (c : Nat) :
    ∀ p, denQ C env (addT m c p) = C.add (C.mul (ncS C c) (denM C env m)) (denQ C env p)
  | [] => rfl
  | t :: p => by
    show denQ C env (match eqM m t.1 with
      | true => (t.1, c + t.2) :: p
      | false =>
        match ltM m t.1 with
        | true => (m, c) :: t :: p
        | false => t :: addT m c p) = _
    cases h : eqM m t.1 with
    | true =>
      show C.add (C.mul (ncS C (c + t.2)) (denM C env t.1)) (denQ C env p) =
        C.add (C.mul (ncS C c) (denM C env m))
          (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p))
      rw [eqM_sound m t.1 h, nc_add, C.right_distrib, C.add_assoc]
    | false =>
      show denQ C env (match ltM m t.1 with
        | true => (m, c) :: t :: p
        | false => t :: addT m c p) = _
      cases ltM m t.1 with
      | true => rfl
      | false =>
        show C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env (addT m c p)) =
          C.add (C.mul (ncS C c) (denM C env m))
            (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p))
        rw [den_addT C env m c p, C.toSemi.add_left_comm]

theorem den_addQ {α : Type} (C : CSemi α) (env : List α) :
    ∀ p q, denQ C env (addQ p q) = C.add (denQ C env p) (denQ C env q)
  | [], q => (C.zero_add _).symm
  | t :: p, q => by
    show denQ C env (addT t.1 t.2 (addQ p q)) =
      C.add (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p)) (denQ C env q)
    rw [den_addT, den_addQ C env p q, C.add_assoc]

theorem den_mulT {α : Type} (C : CSemi α) (env : List α) (m : List Nat) (c : Nat) :
    ∀ q, denQ C env (mulT m c q) = C.mul (C.mul (ncS C c) (denM C env m)) (denQ C env q)
  | [] => (C.mul_zero _).symm
  | t :: q => by
    show denQ C env (addT (mulM m t.1) (c * t.2) (mulT m c q)) =
      C.mul (C.mul (ncS C c) (denM C env m))
        (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env q))
    rw [den_addT, den_mulT C env m c q, nc_mul, den_mulM, C.left_distrib, mul4S]

theorem den_mulQ {α : Type} (C : CSemi α) (env : List α) :
    ∀ p q, denQ C env (mulQ p q) = C.mul (denQ C env p) (denQ C env q)
  | [], q => (C.zero_mul _).symm
  | t :: p, q => by
    show denQ C env (addQ (mulT t.1 t.2 q) (mulQ p q)) =
      C.mul (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p)) (denQ C env q)
    rw [den_addQ, den_mulT, den_mulQ C env p q, C.right_distrib]

theorem den_norm {α : Type} (C : CSemi α) (env : List α) :
    ∀ e, denQ C env (norm e) = denS C env e
  | SE.v i => by
    show C.add (C.mul (C.add C.zero C.one) (C.mul (nth C.zero env i) C.one)) C.zero = nth C.zero env i
    rw [C.zero_add, C.one_mul, C.mul_one, C.toSemi.add_zero]
  | SE.n 0 => rfl
  | SE.n (k + 1) => by
    show C.add (C.mul (ncS C (k + 1)) C.one) C.zero = ncS C (k + 1)
    rw [C.mul_one, C.toSemi.add_zero]
  | SE.a x y => by
    show denQ C env (addQ (norm x) (norm y)) = C.add (denS C env x) (denS C env y)
    rw [den_addQ, den_norm C env x, den_norm C env y]
  | SE.m x y => by
    show denQ C env (mulQ (norm x) (norm y)) = C.mul (denS C env x) (denS C env y)
    rw [den_mulQ, den_norm C env x, den_norm C env y]

/-- Two semiring expressions with the same normal form denote the same element. -/
theorem semi_eq {α : Type} (C : CSemi α) (env : List α) (x y : SE)
    (h : eqQ (norm x) (norm y) = true) : denS C env x = denS C env y := by
  rw [← den_norm C env x, ← den_norm C env y, eqQ_sound _ _ h]

/-! ## 4. Commutative rings -/

/-- Ring expressions: atom, zero, one, natural number, sum, product, opposite, difference. -/
inductive E where
  | v : Nat → E
  | z : E
  | o : E
  | n : Nat → E
  | a : E → E → E
  | m : E → E → E
  | g : E → E
  | s : E → E → E

/-- The image of a natural number in a ring. -/
def ncR {α : Type} (R : CRing α) : Nat → α
  | 0 => R.zero
  | k + 1 => R.add (ncR R k) R.one

def den {α : Type} (R : CRing α) (env : List α) : E → α
  | E.v i => nth R.zero env i
  | E.z => R.zero
  | E.o => R.one
  | E.n k => ncR R k
  | E.a x y => R.add (den R env x) (den R env y)
  | E.m x y => R.mul (den R env x) (den R env y)
  | E.g x => R.neg (den R env x)
  | E.s x y => R.sub (den R env x) (den R env y)

/-- Positive and negative part of a ring expression. -/
def split : E → SE × SE
  | E.v i => (SE.v i, SE.n 0)
  | E.z => (SE.n 0, SE.n 0)
  | E.o => (SE.n 1, SE.n 0)
  | E.n k => (SE.n k, SE.n 0)
  | E.a x y => (SE.a (split x).1 (split y).1, SE.a (split x).2 (split y).2)
  | E.m x y =>
    (SE.a (SE.m (split x).1 (split y).1) (SE.m (split x).2 (split y).2),
     SE.a (SE.m (split x).1 (split y).2) (SE.m (split x).2 (split y).1))
  | E.g x => ((split x).2, (split x).1)
  | E.s x y => (SE.a (split x).1 (split y).2, SE.a (split x).2 (split y).1)

theorem nc_ring {α : Type} (R : CRing α) : ∀ k, ncS (ringCSemi R) k = ncR R k
  | 0 => rfl
  | k + 1 => by
    show R.add (ncS (ringCSemi R) k) R.one = R.add (ncR R k) R.one
    rw [nc_ring R k]

theorem sub_zero {α : Type} (R : CRing α) (a : α) : R.sub a R.zero = a := by
  unfold CRing.sub
  rw [neg_zero, R.add_zero]

theorem sub_add_sub {α : Type} (R : CRing α) (a b c d : α) :
    R.add (R.sub a b) (R.sub c d) = R.sub (R.add a c) (R.add b d) := by
  unfold CRing.sub
  rw [neg_add_distrib, add4R]

theorem neg_sub {α : Type} (R : CRing α) (a b : α) : R.neg (R.sub a b) = R.sub b a := by
  unfold CRing.sub
  rw [neg_add_distrib, neg_neg, R.add_comm]

theorem sub_sub_sub {α : Type} (R : CRing α) (a b c d : α) :
    R.sub (R.sub a b) (R.sub c d) = R.sub (R.add a d) (R.add b c) := by
  show R.add (R.sub a b) (R.neg (R.sub c d)) = _
  rw [neg_sub, sub_add_sub]

/-- An expression denotes its positive part minus its negative part. -/
theorem den_split {α : Type} (R : CRing α) (env : List α) :
    ∀ e, den R env e = R.sub (denS (ringCSemi R) env (split e).1) (denS (ringCSemi R) env (split e).2)
  | E.v i => (sub_zero R _).symm
  | E.z => (sub_zero R _).symm
  | E.o => by
    show R.one = R.sub (R.add R.zero R.one) R.zero
    rw [sub_zero, R.zero_add]
  | E.n k => by
    show ncR R k = R.sub (ncS (ringCSemi R) k) R.zero
    rw [sub_zero, nc_ring]
  | E.a x y => by
    show R.add (den R env x) (den R env y) = _
    rw [den_split R env x, den_split R env y, sub_add_sub]
    rfl
  | E.m x y => by
    show R.mul (den R env x) (den R env y) = _
    rw [den_split R env x, den_split R env y, sub_mul_sub]
    rfl
  | E.g x => by
    show R.neg (den R env x) = _
    rw [den_split R env x, neg_sub]
    rfl
  | E.s x y => by
    show R.sub (den R env x) (den R env y) = _
    rw [den_split R env x, den_split R env y, sub_sub_sub]
    rfl

theorem sub_eq_of_add {α : Type} (R : CRing α) {a b c d : α} (h : R.add a d = R.add c b) :
    R.sub a b = R.sub c d := by
  have e : a = R.sub (R.add c b) d := by
    rw [← h]
    unfold CRing.sub
    rw [R.add_assoc, R.add_neg, R.add_zero]
  rw [e]
  unfold CRing.sub
  rw [R.add_assoc, R.add_assoc, R.add_comm (R.neg d) (R.neg b), ← R.add_assoc b, R.add_neg, R.zero_add]

/-- Two ring expressions denote the same element as soon as `x⁺ + y⁻` and `y⁺ + x⁻` have the same
    normal form. -/
theorem ring_eq {α : Type} (R : CRing α) (env : List α) (x y : E)
    (h : eqQ (norm (SE.a (split x).1 (split y).2)) (norm (SE.a (split y).1 (split x).2)) = true) :
    den R env x = den R env y := by
  rw [den_split R env x, den_split R env y]
  exact sub_eq_of_add R (semi_eq (ringCSemi R) env _ _ h)

end Core.RingNF

-- [trism-project] module Core.IntRing

/-!
# Core.IntRing — L0 the integers as a commutative ring, their absolute values and their images

The laws of `Int.add`, `Int.mul` and `Int.neg` are derived here from the laws of the natural
numbers through pairs `(p, q)` standing for `p - q` (`Core.Algebra.Rep`): every integer is the
difference of its pair, the three operations act on pairs by polynomial formulas, and pairs with
`p + q' = p' + q` give the same integer. The module also bounds absolute values of sums and
products, and shows that the image of an integer in an ordered ring respects the operations.
-/

namespace Core.IntRing

open Core.Word
open Core.Algebra
open Core.StepConv
open Core.ChebBound
open Core.RingNF

/-! ## 1. Differences of natural numbers -/

theorem subNatNat_add_left (q k : Nat) : Int.subNatNat (q + k) q = Int.ofNat k := by
  unfold Int.subNatNat
  rw [sub_eq_zero_of_le_w (Nat.le_add_right q k), Nat.add_comm q k, subTail]

theorem subNatNat_add_right (p k : Nat) : Int.subNatNat p (p + k + 1) = Int.negSucc k := by
  unfold Int.subNatNat
  rw [Nat.add_assoc, Nat.add_comm p (k + 1), subTail]

theorem subNatNat_zero (k : Nat) : Int.subNatNat k 0 = Int.ofNat k := by
  have t := subNatNat_add_left 0 k
  rw [Nat.zero_add] at t
  exact t

theorem subNatNat_zero_left (k : Nat) : Int.subNatNat 0 (k + 1) = Int.negSucc k := by
  have t := subNatNat_add_right 0 k
  rw [Nat.zero_add] at t
  exact t

theorem subNatNat_zero_neg : ∀ k : Nat, Int.subNatNat 0 k = Int.negOfNat k
  | 0 => rfl
  | k + 1 => subNatNat_zero_left k

/-- A difference of natural numbers is a natural number or the opposite of a successor. -/
theorem subNatNat_cases (p q : Nat) :
    (∃ k, p = q + k ∧ Int.subNatNat p q = Int.ofNat k) ∨
      (∃ k, q = p + k + 1 ∧ Int.subNatNat p q = Int.negSucc k) :=
  Or.elim (Nat.lt_or_ge p q)
    (fun hlt => Or.inr ⟨q - (p + 1), by
      have e : q = p + (q - (p + 1)) + 1 := by
        have t := putBack (m := p + 1) (x := q) hlt
        rw [← Nat.add_assoc, Nat.add_comm (q - (p + 1)) p] at t
        exact t.symm
      exact ⟨e, by
        have t := subNatNat_add_right p (q - (p + 1))
        rw [← e] at t
        exact t⟩⟩)
    (fun hge => Or.inl ⟨p - q, by
      have e : p = q + (p - q) := by
        have t := putBack hge
        rw [Nat.add_comm] at t
        exact t.symm
      exact ⟨e, by
        have t := subNatNat_add_left q (p - q)
        rw [← e] at t
        exact t⟩⟩)

/-- Pairs with `p + q' = p' + q` have the same difference. -/
theorem subNatNat_congr {p q p' q' : Nat} (h : p + q' = p' + q) :
    Int.subNatNat p q = Int.subNatNat p' q' :=
  Or.elim (subNatNat_cases p q)
    (fun ⟨k, hp, hv⟩ => by
      have e : p' = q' + k := by
        rw [hp] at h
        have h2 : (q' + k) + q = p' + q :=
          ((Core.RingNF.semi_eq natCSemi [q, k, q'] (SE.a (SE.a (SE.v 2) (SE.v 1)) (SE.v 0)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.v 2)) (by decide +kernel))).trans h
        exact (cancelR q h2).symm
      rw [hv, e, subNatNat_add_left])
    (fun ⟨k, hq, hv⟩ => by
      have e : q' = p' + k + 1 := by
        rw [hq] at h
        have h2 : p + q' = p + (p' + k + 1) :=
          h.trans ((Core.RingNF.semi_eq natCSemi [p, k, p'] (SE.a (SE.v 2) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1))) (SE.a (SE.v 0) (SE.a (SE.a (SE.v 2) (SE.v 1)) (SE.n 1))) (by decide +kernel)))
        exact cancelL p h2
      rw [hv, e, subNatNat_add_right])

/-! ## 2. Integers as pairs -/

/-- The pair of an integer: `(n, 0)` or `(0, n + 1)`. -/
def toRep : Int → Rep
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

/-- The integer of a pair. -/
def ofRep (x : Rep) : Int := Int.subNatNat x.1 x.2

theorem of_to : ∀ z : Int, ofRep (toRep z) = z
  | Int.ofNat n => subNatNat_zero n
  | Int.negSucc n => subNatNat_zero_left n

theorem ofRep_congr {x y : Rep} (h : repEq x y) : ofRep x = ofRep y :=
  subNatNat_congr h

theorem to_of (x : Rep) : repEq (toRep (ofRep x)) x :=
  Or.elim (subNatNat_cases x.1 x.2)
    (fun ⟨k, hp, hv⟩ => by
      show (toRep (Int.subNatNat x.1 x.2)).1 + x.2 = x.1 + (toRep (Int.subNatNat x.1 x.2)).2
      rw [hv]
      show k + x.2 = x.1 + 0
      rw [hp, Nat.add_zero, Nat.add_comm])
    (fun ⟨k, hq, hv⟩ => by
      show (toRep (Int.subNatNat x.1 x.2)).1 + x.2 = x.1 + (toRep (Int.subNatNat x.1 x.2)).2
      rw [hv]
      show 0 + x.2 = x.1 + (k + 1)
      rw [hq, Nat.zero_add, Nat.add_assoc])

theorem eq_of_rep {a b : Int} (h : repEq (toRep a) (toRep b)) : a = b := by
  rw [← of_to a, ← of_to b]
  exact ofRep_congr h

theorem add_ofRep : ∀ a b : Int, Int.add a b = ofRep (repAdd (toRep a) (toRep b))
  | Int.ofNat m, Int.ofNat n => (subNatNat_zero (m + n)).symm
  | Int.ofNat m, Int.negSucc n => by
    show Int.subNatNat m (n + 1) = Int.subNatNat m (0 + (n + 1))
    rw [Nat.zero_add]
  | Int.negSucc m, Int.ofNat n => by
    show Int.subNatNat n (m + 1) = Int.subNatNat (0 + n) (m + 1)
    rw [Nat.zero_add]
  | Int.negSucc m, Int.negSucc n => by
    show Int.negSucc (m + n + 1) = Int.subNatNat 0 ((m + 1 + n) + 1)
    rw [subNatNat_zero_left]
    exact congrArg Int.negSucc ((Core.RingNF.semi_eq natCSemi [m, n] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (by decide +kernel)))

theorem mul_ofRep : ∀ a b : Int, Int.mul a b = ofRep (repMul (toRep a) (toRep b))
  | Int.ofNat m, Int.ofNat n => by
    show Int.ofNat (m * n) = Int.subNatNat (m * n + 0 * 0) (m * 0 + 0 * n)
    rw [Nat.zero_mul n]
    exact (subNatNat_zero (m * n)).symm
  | Int.ofNat m, Int.negSucc n => by
    show Int.negOfNat (m * (n + 1)) = Int.subNatNat (m * 0 + 0 * (n + 1)) (m * (n + 1) + 0 * 0)
    rw [Nat.zero_mul (n + 1)]
    exact (subNatNat_zero_neg (m * (n + 1))).symm
  | Int.negSucc m, Int.ofNat n => by
    show Int.negOfNat ((m + 1) * n) = Int.subNatNat (0 * n + (m + 1) * 0) (0 * 0 + (m + 1) * n)
    rw [Nat.zero_mul n, Nat.zero_add ((m + 1) * n)]
    exact (subNatNat_zero_neg ((m + 1) * n)).symm
  | Int.negSucc m, Int.negSucc n => by
    show Int.ofNat ((m + 1) * (n + 1)) =
      Int.subNatNat (0 * 0 + (m + 1) * (n + 1)) (0 * (n + 1) + (m + 1) * 0)
    rw [Nat.zero_mul (n + 1), Nat.zero_add ((m + 1) * (n + 1))]
    exact (subNatNat_zero ((m + 1) * (n + 1))).symm

theorem neg_ofRep : ∀ a : Int, Int.neg a = ofRep (repNeg (toRep a))
  | Int.ofNat n => (subNatNat_zero_neg n).symm
  | Int.negSucc n => (subNatNat_zero (n + 1)).symm

/-! ## 3. Operations on pairs respect equal differences -/

theorem repAdd_congr {x x' y y' : Rep} (h1 : repEq x x') (h2 : repEq y y') :
    repEq (repAdd x y) (repAdd x' y') := by
  have a1 : x.1 + x'.2 = x'.1 + x.2 := h1
  have a2 : y.1 + y'.2 = y'.1 + y.2 := h2
  show (x.1 + y.1) + (x'.2 + y'.2) = (x'.1 + y'.1) + (x.2 + y.2)
  have e1 : (x.1 + y.1) + (x'.2 + y'.2) = (x.1 + x'.2) + (y.1 + y'.2) :=
    (Core.RingNF.semi_eq natCSemi [x.1, y.1, x'.2, y'.2] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.v 3))) (by decide +kernel))
  have e2 : (x'.1 + x.2) + (y'.1 + y.2) = (x'.1 + y'.1) + (x.2 + y.2) :=
    (Core.RingNF.semi_eq natCSemi [x'.1, x.2, y'.1, y.2] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.v 3))) (by decide +kernel))
  rw [e1, a1, a2, e2]

theorem repMul_congr_left {x x' : Rep} (y : Rep) (h : repEq x x') :
    repEq (repMul x y) (repMul x' y) := by
  have a : x.1 + x'.2 = x'.1 + x.2 := h
  show (x.1 * y.1 + x.2 * y.2) + (x'.1 * y.2 + x'.2 * y.1) =
    (x'.1 * y.1 + x'.2 * y.2) + (x.1 * y.2 + x.2 * y.1)
  have e1 : (x.1 * y.1 + x.2 * y.2) + (x'.1 * y.2 + x'.2 * y.1) =
      (x.1 + x'.2) * y.1 + (x'.1 + x.2) * y.2 :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, x'.1, x'.2, y.1, y.2] (SE.a (SE.a (SE.m (SE.v 0) (SE.v 4)) (SE.m (SE.v 1) (SE.v 5))) (SE.a (SE.m (SE.v 2) (SE.v 5)) (SE.m (SE.v 3) (SE.v 4)))) (SE.a (SE.m (SE.a (SE.v 0) (SE.v 3)) (SE.v 4)) (SE.m (SE.a (SE.v 2) (SE.v 1)) (SE.v 5))) (by decide +kernel))
  have e2 : (x'.1 + x.2) * y.1 + (x.1 + x'.2) * y.2 =
      (x'.1 * y.1 + x'.2 * y.2) + (x.1 * y.2 + x.2 * y.1) :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, x'.1, x'.2, y.1, y.2] (SE.a (SE.m (SE.a (SE.v 2) (SE.v 1)) (SE.v 4)) (SE.m (SE.a (SE.v 0) (SE.v 3)) (SE.v 5))) (SE.a (SE.a (SE.m (SE.v 2) (SE.v 4)) (SE.m (SE.v 3) (SE.v 5))) (SE.a (SE.m (SE.v 0) (SE.v 5)) (SE.m (SE.v 1) (SE.v 4)))) (by decide +kernel))
  rw [e1, ← e2, a]

theorem repMul_congr {x x' y y' : Rep} (h1 : repEq x x') (h2 : repEq y y') :
    repEq (repMul x y) (repMul x' y') :=
  repEq_trans (repMul_congr_left y h1)
    (repEq_trans (repMul_comm x' y)
      (repEq_trans (repMul_congr_left x' h2) (repMul_comm y' x')))

theorem add_rep (a b : Int) : repEq (toRep (Int.add a b)) (repAdd (toRep a) (toRep b)) := by
  rw [add_ofRep]
  exact to_of _

theorem mul_rep (a b : Int) : repEq (toRep (Int.mul a b)) (repMul (toRep a) (toRep b)) := by
  rw [mul_ofRep]
  exact to_of _

theorem neg_rep (a : Int) : repEq (toRep (Int.neg a)) (repNeg (toRep a)) := by
  rw [neg_ofRep]
  exact to_of _

theorem repMul_assoc (x y z : Rep) : repMul (repMul x y) z = repMul x (repMul y z) := by
  show ((x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2,
      (x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1) =
    (x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1),
      x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2))
  have e1 : (x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2 =
      x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1) :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, y.1, y.2, z.1, z.2] (SE.a (SE.m (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.v 1) (SE.v 3))) (SE.v 4)) (SE.m (SE.a (SE.m (SE.v 0) (SE.v 3)) (SE.m (SE.v 1) (SE.v 2))) (SE.v 5))) (SE.a (SE.m (SE.v 0) (SE.a (SE.m (SE.v 2) (SE.v 4)) (SE.m (SE.v 3) (SE.v 5)))) (SE.m (SE.v 1) (SE.a (SE.m (SE.v 2) (SE.v 5)) (SE.m (SE.v 3) (SE.v 4))))) (by decide +kernel))
  have e2 : (x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1 =
      x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2) :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, y.1, y.2, z.1, z.2] (SE.a (SE.m (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.v 1) (SE.v 3))) (SE.v 5)) (SE.m (SE.a (SE.m (SE.v 0) (SE.v 3)) (SE.m (SE.v 1) (SE.v 2))) (SE.v 4))) (SE.a (SE.m (SE.v 0) (SE.a (SE.m (SE.v 2) (SE.v 5)) (SE.m (SE.v 3) (SE.v 4)))) (SE.m (SE.v 1) (SE.a (SE.m (SE.v 2) (SE.v 4)) (SE.m (SE.v 3) (SE.v 5))))) (by decide +kernel))
  rw [e1, e2]

/-! ## 4. The ring laws of the integers -/

theorem add_assoc (a b c : Int) : Int.add (Int.add a b) c = Int.add a (Int.add b c) :=
  eq_of_rep (repEq_trans (add_rep _ c)
    (repEq_trans (repAdd_congr (add_rep a b) (repEq_refl _))
      (repEq_trans (repAdd_assoc _ _ _)
        (repEq_trans (repAdd_congr (repEq_refl _) (repEq_symm (add_rep b c)))
          (repEq_symm (add_rep a _))))))

theorem add_comm (a b : Int) : Int.add a b = Int.add b a :=
  eq_of_rep (repEq_trans (add_rep a b) (repEq_trans (repAdd_comm _ _) (repEq_symm (add_rep b a))))

theorem zero_add (a : Int) : Int.add (Int.ofNat 0) a = a :=
  eq_of_rep (repEq_trans (add_rep _ a) (repZero_add _))

theorem add_neg (a : Int) : Int.add a (Int.neg a) = Int.ofNat 0 :=
  eq_of_rep (repEq_trans (add_rep a _)
    (repEq_trans (repAdd_congr (repEq_refl _) (neg_rep a)) (repAdd_neg _)))

theorem mul_assoc (a b c : Int) : Int.mul (Int.mul a b) c = Int.mul a (Int.mul b c) :=
  eq_of_rep (repEq_trans (mul_rep _ c)
    (repEq_trans (repMul_congr (mul_rep a b) (repEq_refl _))
      (repEq_trans (by rw [repMul_assoc]; exact repEq_refl _)
        (repEq_trans (repMul_congr (repEq_refl _) (repEq_symm (mul_rep b c)))
          (repEq_symm (mul_rep a _))))))

theorem mul_comm (a b : Int) : Int.mul a b = Int.mul b a :=
  eq_of_rep (repEq_trans (mul_rep a b) (repEq_trans (repMul_comm _ _) (repEq_symm (mul_rep b a))))

theorem one_mul (a : Int) : Int.mul (Int.ofNat 1) a = a :=
  eq_of_rep (repEq_trans (mul_rep _ a) (repOne_mul _))

theorem left_distrib (a b c : Int) :
    Int.mul a (Int.add b c) = Int.add (Int.mul a b) (Int.mul a c) :=
  eq_of_rep (repEq_trans (mul_rep a _)
    (repEq_trans (repMul_congr (repEq_refl _) (add_rep b c))
      (repEq_trans (repLeft_distrib _ _ _)
        (repEq_trans (repAdd_congr (repEq_symm (mul_rep a b)) (repEq_symm (mul_rep a c)))
          (repEq_symm (add_rep _ _))))))

/-- The integers as a commutative ring. -/
def intRing : CRing Int where
  zero := Int.ofNat 0
  one := Int.ofNat 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib

/-! ## 5. Absolute values -/

theorem abs_toRep : ∀ a : Int, (toRep a).1 + (toRep a).2 = absI a
  | Int.ofNat n => Nat.add_zero n
  | Int.negSucc n => Nat.zero_add (n + 1)

/-- The absolute value of a difference is at most the sum. -/
theorem abs_ofRep (x : Rep) : absI (ofRep x) ≤ x.1 + x.2 :=
  Or.elim (subNatNat_cases x.1 x.2)
    (fun ⟨k, hp, hv⟩ => by
      show absI (Int.subNatNat x.1 x.2) ≤ x.1 + x.2
      rw [hv, hp]
      show k ≤ x.2 + k + x.2
      exact Nat.le_trans (Nat.le_add_left k x.2) (Nat.le_add_right _ _))
    (fun ⟨k, hq, hv⟩ => by
      show absI (Int.subNatNat x.1 x.2) ≤ x.1 + x.2
      rw [hv, hq]
      show k + 1 ≤ x.1 + (x.1 + k + 1)
      rw [Nat.add_assoc x.1 k 1]
      exact Nat.le_trans (Nat.le_add_left (k + 1) x.1) (Nat.le_add_left _ _))

theorem abs_add (a b : Int) : absI (Int.add a b) ≤ absI a + absI b := by
  rw [add_ofRep, ← abs_toRep a, ← abs_toRep b]
  have t := abs_ofRep (repAdd (toRep a) (toRep b))
  have e : (repAdd (toRep a) (toRep b)).1 + (repAdd (toRep a) (toRep b)).2 =
      ((toRep a).1 + (toRep a).2) + ((toRep b).1 + (toRep b).2) :=
    (Core.RingNF.semi_eq natCSemi [(toRep a).1, (toRep a).2, (toRep b).1, (toRep b).2] (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.v 3))) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (by decide +kernel))
  rw [e] at t
  exact t

theorem abs_mul (a b : Int) : absI (Int.mul a b) ≤ absI a * absI b := by
  rw [mul_ofRep, ← abs_toRep a, ← abs_toRep b]
  have t := abs_ofRep (repMul (toRep a) (toRep b))
  have e : (repMul (toRep a) (toRep b)).1 + (repMul (toRep a) (toRep b)).2 =
      ((toRep a).1 + (toRep a).2) * ((toRep b).1 + (toRep b).2) :=
    (Core.RingNF.semi_eq natCSemi [(toRep a).1, (toRep a).2, (toRep b).1, (toRep b).2] (SE.a (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.v 1) (SE.v 3))) (SE.a (SE.m (SE.v 0) (SE.v 3)) (SE.m (SE.v 1) (SE.v 2)))) (SE.m (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (by decide +kernel))
  rw [e] at t
  exact t

theorem abs_neg : ∀ a : Int, absI (Int.neg a) = absI a
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

/-! ## 6. Images in an ordered ring -/

/-- The image of a pair: the difference of the images. -/
def repCast {α : Type} (O : OrderedRing α) (x : Rep) : α :=
  O.sub (natCast O x.1) (natCast O x.2)

theorem cast_toRep {α : Type} (O : OrderedRing α) : ∀ z : Int, intCast O z = repCast O (toRep z)
  | Int.ofNat n => (sub_zero O.toCRing _).symm
  | Int.negSucc n => by
    show O.neg (natCast O (n + 1)) = O.add O.zero (O.neg (natCast O (n + 1)))
    rw [O.zero_add]

theorem repCast_congr {α : Type} (O : OrderedRing α) {x y : Rep} (h : repEq x y) :
    repCast O x = repCast O y := by
  have a : x.1 + y.2 = y.1 + x.2 := h
  have t := congrArg (natCast O) a
  rw [cast_add, cast_add] at t
  exact sub_eq_of_add O.toCRing t

theorem repCast_add {α : Type} (O : OrderedRing α) (x y : Rep) :
    repCast O (repAdd x y) = O.add (repCast O x) (repCast O y) := by
  show O.sub (natCast O (x.1 + y.1)) (natCast O (x.2 + y.2)) = _
  rw [cast_add, cast_add]
  exact (sub_add_sub O.toCRing _ _ _ _).symm

theorem repCast_mul {α : Type} (O : OrderedRing α) (x y : Rep) :
    repCast O (repMul x y) = O.mul (repCast O x) (repCast O y) := by
  show O.sub (natCast O (x.1 * y.1 + x.2 * y.2)) (natCast O (x.1 * y.2 + x.2 * y.1)) = _
  rw [cast_add, cast_add, cast_mul, cast_mul, cast_mul, cast_mul]
  exact (sub_mul_sub O.toCRing _ _ _ _).symm

theorem repCast_neg {α : Type} (O : OrderedRing α) (x : Rep) :
    repCast O (repNeg x) = O.neg (repCast O x) :=
  (neg_sub O.toCRing _ _).symm

theorem cast_ofRep {α : Type} (O : OrderedRing α) (x : Rep) : intCast O (ofRep x) = repCast O x := by
  rw [cast_toRep]
  exact repCast_congr O (to_of x)

/-- The image of a sum is the sum of the images. -/
theorem cast_iadd {α : Type} (O : OrderedRing α) (a b : Int) :
    intCast O (Int.add a b) = O.add (intCast O a) (intCast O b) := by
  rw [add_ofRep, cast_ofRep, repCast_add, ← cast_toRep, ← cast_toRep]

/-- The image of a product is the product of the images. -/
theorem cast_imul {α : Type} (O : OrderedRing α) (a b : Int) :
    intCast O (Int.mul a b) = O.mul (intCast O a) (intCast O b) := by
  rw [mul_ofRep, cast_ofRep, repCast_mul, ← cast_toRep, ← cast_toRep]

theorem cast_ineg {α : Type} (O : OrderedRing α) (a : Int) :
    intCast O (Int.neg a) = O.neg (intCast O a) := by
  rw [neg_ofRep, cast_ofRep, repCast_neg, ← cast_toRep]

theorem cast_isub {α : Type} (O : OrderedRing α) (a b : Int) :
    intCast O (Int.sub a b) = O.sub (intCast O a) (intCast O b) := by
  show intCast O (Int.add a (Int.neg b)) = O.add (intCast O a) (O.neg (intCast O b))
  rw [cast_iadd, cast_ineg]

end Core.IntRing

-- [trism-project] module Core.PolyK

/-!
# Core.PolyK — L0 polynomials as coefficient lists over a commutative ring or an ordered field

A list `[c_0, c_1, ...]` stands for `c_0 + c_1 x + ...`. The module gives sums, products,
the substitution `x ↦ x + h`, formal derivatives and (over a field) formal antiderivatives,
each with the value it has at a point. Nothing here depends on limits.
-/

namespace Core.PolyK

open Core.Word
open Core.Algebra
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing

/-! ## 1. Lists over a commutative ring -/

/-- Value at `x`. -/
def evalK {α : Type} (R : CRing α) (x : α) : List α → α
  | [] => R.zero
  | c :: cs => R.add c (R.mul x (evalK R x cs))

/-- Coefficientwise sum; the longer list keeps its tail. -/
def addK {α : Type} (R : CRing α) : List α → List α → List α
  | [] => fun q => q
  | a :: as => fun q =>
    match q with
    | [] => a :: as
    | b :: bs => R.add a b :: addK R as bs

def scaleK {α : Type} (R : CRing α) (c : α) : List α → List α
  | [] => []
  | a :: as => R.mul c a :: scaleK R c as

def negK {α : Type} (R : CRing α) : List α → List α
  | [] => []
  | a :: as => R.neg a :: negK R as

/-- Schoolbook product. -/
def mulK {α : Type} (R : CRing α) : List α → List α → List α
  | [] => fun _ => []
  | a :: as => fun b => addK R (scaleK R a b) (R.zero :: mulK R as b)

/-- `(x + h) q(x)`. -/
def mulLin {α : Type} (R : CRing α) (h : α) (q : List α) : List α :=
  addK R (scaleK R h q) (R.zero :: q)

/-- The coefficients of `p(x + h)`, by Horner: `c_0 + (x + h) (c_1 + (x + h) (...))`. -/
def shiftK {α : Type} (R : CRing α) (h : α) : List α → List α
  | [] => []
  | c :: cs => addK R [c] (mulLin R h (shiftK R h cs))

def tailK {α : Type} : List α → List α
  | [] => []
  | _ :: t => t

theorem eval_addK {α : Type} (R : CRing α) (x : α) :
    ∀ a b, evalK R x (addK R a b) = R.add (evalK R x a) (evalK R x b)
  | [], _ => (R.zero_add _).symm
  | _ :: _, [] => (R.add_zero _).symm
  | a :: as, b :: bs => by
    show R.add (R.add a b) (R.mul x (evalK R x (addK R as bs))) =
      R.add (R.add a (R.mul x (evalK R x as))) (R.add b (R.mul x (evalK R x bs)))
    rw [eval_addK R x as bs]
    exact (Core.RingNF.ring_eq R [a, b, x, evalK R x as, evalK R x bs] (E.a (E.a (E.v 0) (E.v 1)) (E.m (E.v 2) (E.a (E.v 3) (E.v 4)))) (E.a (E.a (E.v 0) (E.m (E.v 2) (E.v 3))) (E.a (E.v 1) (E.m (E.v 2) (E.v 4)))) (by decide +kernel))

theorem eval_scaleK {α : Type} (R : CRing α) (x c : α) :
    ∀ a, evalK R x (scaleK R c a) = R.mul c (evalK R x a)
  | [] => (R.mul_zero _).symm
  | a :: as => by
    show R.add (R.mul c a) (R.mul x (evalK R x (scaleK R c as))) =
      R.mul c (R.add a (R.mul x (evalK R x as)))
    rw [eval_scaleK R x c as]
    exact (Core.RingNF.ring_eq R [a, c, x, evalK R x as] (E.a (E.m (E.v 1) (E.v 0)) (E.m (E.v 2) (E.m (E.v 1) (E.v 3)))) (E.m (E.v 1) (E.a (E.v 0) (E.m (E.v 2) (E.v 3)))) (by decide +kernel))

theorem eval_negK {α : Type} (R : CRing α) (x : α) :
    ∀ a, evalK R x (negK R a) = R.neg (evalK R x a)
  | [] => (neg_zero R).symm
  | a :: as => by
    show R.add (R.neg a) (R.mul x (evalK R x (negK R as))) =
      R.neg (R.add a (R.mul x (evalK R x as)))
    rw [eval_negK R x as]
    exact (Core.RingNF.ring_eq R [a, x, evalK R x as] (E.a (E.g (E.v 0)) (E.m (E.v 1) (E.g (E.v 2)))) (E.g (E.a (E.v 0) (E.m (E.v 1) (E.v 2)))) (by decide +kernel))

theorem eval_mulK {α : Type} (R : CRing α) (x : α) :
    ∀ a b, evalK R x (mulK R a b) = R.mul (evalK R x a) (evalK R x b)
  | [], _ => (R.zero_mul _).symm
  | a :: as, b => by
    show evalK R x (addK R (scaleK R a b) (R.zero :: mulK R as b)) =
      R.mul (R.add a (R.mul x (evalK R x as))) (evalK R x b)
    rw [eval_addK, eval_scaleK]
    show R.add (R.mul a (evalK R x b)) (R.add R.zero (R.mul x (evalK R x (mulK R as b)))) = _
    rw [eval_mulK R x as b]
    exact (Core.RingNF.ring_eq R [a, x, evalK R x as, evalK R x b] (E.a (E.m (E.v 0) (E.v 3)) (E.a E.z (E.m (E.v 1) (E.m (E.v 2) (E.v 3))))) (E.m (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.v 3)) (by decide +kernel))

theorem eval_mulLin {α : Type} (R : CRing α) (x h : α) (q : List α) :
    evalK R x (mulLin R h q) = R.mul (R.add x h) (evalK R x q) := by
  unfold mulLin
  rw [eval_addK, eval_scaleK]
  show R.add (R.mul h (evalK R x q)) (R.add R.zero (R.mul x (evalK R x q))) = _
  exact (Core.RingNF.ring_eq R [x, h, evalK R x q] (E.a (E.m (E.v 1) (E.v 2)) (E.a E.z (E.m (E.v 0) (E.v 2)))) (E.m (E.a (E.v 0) (E.v 1)) (E.v 2)) (by decide +kernel))

/-- The shifted list has the value of the list at the shifted point. -/
theorem eval_shiftK {α : Type} (R : CRing α) (x h : α) :
    ∀ p, evalK R x (shiftK R h p) = evalK R (R.add x h) p
  | [] => rfl
  | c :: cs => by
    show evalK R x (addK R [c] (mulLin R h (shiftK R h cs))) =
      R.add c (R.mul (R.add x h) (evalK R (R.add x h) cs))
    rw [eval_addK, eval_mulLin, eval_shiftK R x h cs]
    show R.add (R.add c (R.mul x R.zero)) (R.mul (R.add x h) (evalK R (R.add x h) cs)) = _
    exact (Core.RingNF.ring_eq R [c, x, h, evalK R (R.add x h) cs] (E.a (E.a (E.v 0) (E.m (E.v 1) E.z)) (E.m (E.a (E.v 1) (E.v 2)) (E.v 3))) (E.a (E.v 0) (E.m (E.a (E.v 1) (E.v 2)) (E.v 3))) (by decide +kernel))

/-! ## 2. Lengths -/

theorem len_scaleK {α : Type} (R : CRing α) (c : α) : ∀ a, (scaleK R c a).length = a.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (len_scaleK R c as)

theorem len_negK {α : Type} (R : CRing α) : ∀ a, (negK R a).length = a.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (len_negK R as)

theorem len_addK_short {α : Type} (R : CRing α) :
    ∀ a b, a.length ≤ b.length → (addK R a b).length = b.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ :: as, _ :: bs, h => congrArg (· + 1) (len_addK_short R as bs (Nat.le_of_succ_le_succ h))

theorem len_addK_long {α : Type} (R : CRing α) :
    ∀ a b, b.length ≤ a.length → (addK R a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _ => rfl
  | _ :: as, _ :: bs, h => congrArg (· + 1) (len_addK_long R as bs (Nat.le_of_succ_le_succ h))

theorem len_addK_le {α : Type} (R : CRing α) (n : Nat) :
    ∀ a b, a.length ≤ n → b.length ≤ n → (addK R a b).length ≤ n := fun a b ha hb =>
  Or.elim (Nat.le_total a.length b.length)
    (fun h => by rw [len_addK_short R a b h]; exact hb)
    (fun h => by rw [len_addK_long R a b h]; exact ha)

theorem len_mulLin {α : Type} (R : CRing α) (h : α) (q : List α) :
    (mulLin R h q).length = q.length + 1 := by
  unfold mulLin
  rw [len_addK_short R _ _ (by
    rw [len_scaleK]
    exact Nat.le_succ _)]
  rfl

theorem len_shiftK {α : Type} (R : CRing α) (h : α) : ∀ p, (shiftK R h p).length = p.length
  | [] => rfl
  | c :: cs => by
    show (addK R [c] (mulLin R h (shiftK R h cs))).length = cs.length + 1
    rw [len_addK_short R _ _ (by
      rw [len_mulLin]
      exact Nat.succ_le_succ (Nat.zero_le _)), len_mulLin, len_shiftK R h cs]

/-- The product of two nonempty lists has one entry less than both together. -/
theorem len_mulK {α : Type} (R : CRing α) (b0 : α) (bt : List α) (a0 : α) :
    ∀ at', (mulK R (a0 :: at') (b0 :: bt)).length = at'.length + (bt.length + 1)
  | [] => by
    show (addK R (scaleK R a0 (b0 :: bt)) [R.zero]).length = 0 + (bt.length + 1)
    rw [len_addK_long R _ _ (by
      rw [len_scaleK]
      exact Nat.succ_le_succ (Nat.zero_le _)), len_scaleK, Nat.zero_add]
    rfl
  | a1 :: at' => by
    show (addK R (scaleK R a0 (b0 :: bt)) (R.zero :: mulK R (a1 :: at') (b0 :: bt))).length =
      (at'.length + 1) + (bt.length + 1)
    have ih := len_mulK R b0 bt a1 at'
    rw [len_addK_short R _ _ (by
      rw [len_scaleK]
      show bt.length + 1 ≤ (mulK R (a1 :: at') (b0 :: bt)).length + 1
      rw [ih]
      exact Nat.succ_le_succ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _)))]
    show (mulK R (a1 :: at') (b0 :: bt)).length + 1 = (at'.length + 1) + (bt.length + 1)
    rw [ih]
    exact (Core.RingNF.semi_eq natCSemi [at'.length, bt.length] (SE.a (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.n 1)) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.a (SE.v 1) (SE.n 1))) (by decide +kernel))

/-! ## 3. Ring maps -/

/-- A map of rings that respects zero, one, sums, products and opposites. -/
structure RHom {α β : Type} (R : CRing α) (S : CRing β) (f : α → β) : Prop where
  zero : f R.zero = S.zero
  one : f R.one = S.one
  add : ∀ a b, f (R.add a b) = S.add (f a) (f b)
  mul : ∀ a b, f (R.mul a b) = S.mul (f a) (f b)
  neg : ∀ a, f (R.neg a) = S.neg (f a)

def mapK {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: mapK f as

theorem len_mapK {α β : Type} (f : α → β) : ∀ a, (mapK f a).length = a.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (len_mapK f as)

theorem map_addK {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) :
    ∀ a b, mapK f (addK R a b) = addK S (mapK f a) (mapK f b)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show f (R.add a b) :: mapK f (addK R as bs) = S.add (f a) (f b) :: addK S (mapK f as) (mapK f bs)
    rw [hf.add, map_addK hf as bs]

theorem map_scaleK {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) (c : α) :
    ∀ a, mapK f (scaleK R c a) = scaleK S (f c) (mapK f a)
  | [] => rfl
  | a :: as => by
    show f (R.mul c a) :: mapK f (scaleK R c as) = S.mul (f c) (f a) :: scaleK S (f c) (mapK f as)
    rw [hf.mul, map_scaleK hf c as]

theorem map_negK {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) :
    ∀ a, mapK f (negK R a) = negK S (mapK f a)
  | [] => rfl
  | a :: as => by
    show f (R.neg a) :: mapK f (negK R as) = S.neg (f a) :: negK S (mapK f as)
    rw [hf.neg, map_negK hf as]

theorem map_mulK {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) :
    ∀ a b, mapK f (mulK R a b) = mulK S (mapK f a) (mapK f b)
  | [], _ => rfl
  | a :: as, b => by
    show mapK f (addK R (scaleK R a b) (R.zero :: mulK R as b)) =
      addK S (scaleK S (f a) (mapK f b)) (S.zero :: mulK S (mapK f as) (mapK f b))
    rw [map_addK hf, map_scaleK hf]
    show addK S (scaleK S (f a) (mapK f b)) (f R.zero :: mapK f (mulK R as b)) = _
    rw [hf.zero, map_mulK hf as b]

theorem map_shiftK {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) (h : α) :
    ∀ p, mapK f (shiftK R h p) = shiftK S (f h) (mapK f p)
  | [] => rfl
  | c :: cs => by
    show mapK f (addK R [c] (addK R (scaleK R h (shiftK R h cs)) (R.zero :: shiftK R h cs))) =
      addK S [f c] (addK S (scaleK S (f h) (shiftK S (f h) (mapK f cs)))
        (S.zero :: shiftK S (f h) (mapK f cs)))
    rw [map_addK hf, map_addK hf, map_scaleK hf]
    show addK S [f c] (addK S (scaleK S (f h) (mapK f (shiftK R h cs)))
      (f R.zero :: mapK f (shiftK R h cs))) = _
    rw [hf.zero, map_shiftK hf h cs]

theorem eval_mapK {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) (x : α) :
    ∀ p, evalK S (f x) (mapK f p) = f (evalK R x p)
  | [] => hf.zero.symm
  | c :: cs => by
    show S.add (f c) (S.mul (f x) (evalK S (f x) (mapK f cs))) = f (R.add c (R.mul x (evalK R x cs)))
    rw [eval_mapK hf x cs, hf.add, hf.mul]

/-- The image of the integers in an ordered ring is a ring map. -/
theorem intHom {α : Type} (O : OrderedRing α) : RHom intRing O.toCRing (intCast O) where
  zero := rfl
  one := O.zero_add O.one
  add := cast_iadd O
  mul := cast_imul O
  neg := cast_ineg O

/-! ## 4. Ordered fields -/

/-- An ordered field whose order is total and decided by `leB`. -/
structure OField (α : Type) extends OrderedRing α where
  inv : α → α
  mul_inv : ∀ a, (a = zero → False) → mul a (inv a) = one
  leB : α → α → Bool
  leB_le : ∀ a b, leB a b = true → le a b
  le_leB : ∀ a b, le a b → leB a b = true
  total : ∀ a b, le a b ∨ le b a
  zero_ne_one : zero = one → False

theorem fLinear {α : Type} (F : OField α) : Linear F.toOrderedRing := fun x => F.total F.zero x

theorem f01 {α : Type} (F : OField α) : F.le F.zero F.one := by
  have t := sq_nonneg F.toOrderedRing (fLinear F) F.one
  rw [F.one_mul] at t
  exact t

/-- A positive natural number is not zero in an ordered field. -/
theorem cast_ne {α : Type} (F : OField α) (k : Nat) :
    natCast F.toOrderedRing (k + 1) = F.zero → False := fun h => by
  have t := cast_le F.toOrderedRing (f01 F) (Nat.succ_le_succ (Nat.zero_le k))
  rw [h] at t
  have t1 : F.le F.one F.zero := by
    have e : natCast F.toOrderedRing 1 = F.one := F.zero_add F.one
    rw [e] at t
    exact t
  exact F.zero_ne_one (F.le_antisymm (f01 F) t1)

theorem inv_mul {α : Type} (F : OField α) (a : α) (h : a = F.zero → False) :
    F.mul (F.inv a) a = F.one :=
  (F.mul_comm _ _).trans (F.mul_inv a h)

/-! ## 5. Formal derivatives and antiderivatives -/

/-- Entry `j` times `k + j`. -/
def derivFrom {α : Type} (O : OrderedRing α) : Nat → List α → List α
  | _, [] => []
  | k, c :: cs => O.mul (natCast O k) c :: derivFrom O (k + 1) cs

/-- The formal derivative. -/
def derivK {α : Type} (O : OrderedRing α) (p : List α) : List α := derivFrom O 1 (tailK p)

/-- Entry `j` divided by `k + j`. -/
def antiFrom {α : Type} (F : OField α) : Nat → List α → List α
  | _, [] => []
  | k, c :: cs => F.mul (F.inv (natCast F.toOrderedRing k)) c :: antiFrom F (k + 1) cs

/-- The formal antiderivative that vanishes at zero. -/
def antiK {α : Type} (F : OField α) (p : List α) : List α := F.zero :: antiFrom F 1 p

theorem len_derivFrom {α : Type} (O : OrderedRing α) : ∀ (p : List α) (k : Nat),
    (derivFrom O k p).length = p.length
  | [], _ => rfl
  | _ :: cs, k => congrArg (· + 1) (len_derivFrom O cs (k + 1))

theorem len_antiFrom {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat),
    (antiFrom F k p).length = p.length
  | [], _ => rfl
  | _ :: cs, k => congrArg (· + 1) (len_antiFrom F cs (k + 1))

theorem len_antiK {α : Type} (F : OField α) (p : List α) : (antiK F p).length = p.length + 1 :=
  congrArg (· + 1) (len_antiFrom F p 1)

theorem derivFrom_addK {α : Type} (O : OrderedRing α) : ∀ (a b : List α) (k : Nat),
    derivFrom O k (addK O.toCRing a b) = addK O.toCRing (derivFrom O k a) (derivFrom O k b)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, k => by
    show O.mul (natCast O k) (O.add a b) :: derivFrom O (k + 1) (addK O.toCRing as bs) =
      O.add (O.mul (natCast O k) a) (O.mul (natCast O k) b) ::
        addK O.toCRing (derivFrom O (k + 1) as) (derivFrom O (k + 1) bs)
    rw [derivFrom_addK O as bs (k + 1), O.left_distrib]

theorem derivFrom_scaleK {α : Type} (O : OrderedRing α) (c : α) : ∀ (a : List α) (k : Nat),
    derivFrom O k (scaleK O.toCRing c a) = scaleK O.toCRing c (derivFrom O k a)
  | [], _ => rfl
  | a :: as, k => by
    show O.mul (natCast O k) (O.mul c a) :: derivFrom O (k + 1) (scaleK O.toCRing c as) =
      O.mul c (O.mul (natCast O k) a) :: scaleK O.toCRing c (derivFrom O (k + 1) as)
    rw [derivFrom_scaleK O c as (k + 1)]
    have e : O.mul (natCast O k) (O.mul c a) = O.mul c (O.mul (natCast O k) a) :=
      (Core.RingNF.ring_eq O.toCRing [natCast O k, c, a] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e]

/-- `(k + 1 + j) s_j = s_j + (k + j) s_j`. -/
theorem derivFrom_succ {α : Type} (O : OrderedRing α) : ∀ (s : List α) (k : Nat),
    derivFrom O (k + 1) s = addK O.toCRing s (derivFrom O k s)
  | [], _ => rfl
  | c :: cs, k => by
    show O.mul (O.add (natCast O k) O.one) c :: derivFrom O (k + 1 + 1) cs =
      O.add c (O.mul (natCast O k) c) :: addK O.toCRing cs (derivFrom O (k + 1) cs)
    rw [derivFrom_succ O cs (k + 1)]
    have e : O.mul (O.add (natCast O k) O.one) c = O.add c (O.mul (natCast O k) c) :=
      (Core.RingNF.ring_eq O.toCRing [natCast O k, c] (E.m (E.a (E.v 0) E.o) (E.v 1)) (E.a (E.v 1) (E.m (E.v 0) (E.v 1))) (by decide +kernel))
    rw [e]

/-- The value of `x s(x)` differentiated: `s(x) + x s'(x)`. -/
theorem eval_derivFrom_one {α : Type} (O : OrderedRing α) (x : α) (s : List α) :
    evalK O.toCRing x (derivFrom O 1 s) =
      O.add (evalK O.toCRing x s) (O.mul x (evalK O.toCRing x (derivK O s))) := by
  rw [derivFrom_succ, eval_addK]
  cases s with
  | nil =>
    show O.add O.zero O.zero = O.add O.zero (O.mul x O.zero)
    rw [O.mul_zero]
  | cons c cs =>
    show O.add (evalK O.toCRing x (c :: cs))
        (O.add (O.mul O.zero c) (O.mul x (evalK O.toCRing x (derivFrom O 1 cs)))) = _
    rw [O.zero_mul, O.zero_add]
    rfl

theorem derivK_const_add {α : Type} (O : OrderedRing α) (c : α) :
    ∀ q : List α, derivK O (addK O.toCRing [c] q) = derivK O q
  | [] => rfl
  | _ :: _ => rfl

/-- Product rule for a linear factor: `((a + d x) q)' = d q + (a + d x) q'`. -/
theorem eval_deriv_mulAff {α : Type} (O : OrderedRing α) (x a d : α) :
    ∀ q : List α,
      evalK O.toCRing x (derivK O (addK O.toCRing (scaleK O.toCRing a q) (O.zero :: scaleK O.toCRing d q))) =
        O.add (O.mul d (evalK O.toCRing x q))
          (O.mul (O.add a (O.mul d x)) (evalK O.toCRing x (derivK O q)))
  | [] => by
    show O.zero = O.add (O.mul d O.zero) (O.mul (O.add a (O.mul d x)) O.zero)
    rw [O.mul_zero, O.mul_zero, O.add_zero]
  | b :: bs => by
    show evalK O.toCRing x (derivFrom O 1 (addK O.toCRing (scaleK O.toCRing a bs)
        (scaleK O.toCRing d (b :: bs)))) = _
    rw [derivFrom_addK, derivFrom_scaleK, derivFrom_scaleK, eval_addK, eval_scaleK, eval_scaleK,
      eval_derivFrom_one O x (b :: bs)]
    show O.add (O.mul a (evalK O.toCRing x (derivK O (b :: bs))))
        (O.mul d (O.add (evalK O.toCRing x (b :: bs))
          (O.mul x (evalK O.toCRing x (derivK O (b :: bs)))))) = _
    exact (Core.RingNF.ring_eq O.toCRing [a, d, x, evalK O.toCRing x (b :: bs), evalK O.toCRing x (derivK O (b :: bs))] (E.a (E.m (E.v 0) (E.v 4)) (E.m (E.v 1) (E.a (E.v 3) (E.m (E.v 2) (E.v 4))))) (E.a (E.m (E.v 1) (E.v 3)) (E.m (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.v 4))) (by decide +kernel))

/-- The coefficients of `p(a + d x)`. -/
def compAff {α : Type} (R : CRing α) (a d : α) : List α → List α
  | [] => []
  | c :: cs => addK R [c] (addK R (scaleK R a (compAff R a d cs)) (R.zero :: scaleK R d (compAff R a d cs)))

theorem eval_compAff {α : Type} (R : CRing α) (x a d : α) :
    ∀ p, evalK R x (compAff R a d p) = evalK R (R.add a (R.mul d x)) p
  | [] => rfl
  | c :: cs => by
    show evalK R x (addK R [c] (addK R (scaleK R a (compAff R a d cs))
        (R.zero :: scaleK R d (compAff R a d cs)))) =
      R.add c (R.mul (R.add a (R.mul d x)) (evalK R (R.add a (R.mul d x)) cs))
    rw [eval_addK, eval_addK, eval_scaleK]
    show R.add (R.add c (R.mul x R.zero)) (R.add (R.mul a (evalK R x (compAff R a d cs)))
        (R.add R.zero (R.mul x (evalK R x (scaleK R d (compAff R a d cs)))))) = _
    rw [eval_scaleK, eval_compAff R x a d cs]
    exact (Core.RingNF.ring_eq R [c, x, a, d, evalK R (R.add a (R.mul d x)) cs] (E.a (E.a (E.v 0) (E.m (E.v 1) E.z)) (E.a (E.m (E.v 2) (E.v 4)) (E.a E.z (E.m (E.v 1) (E.m (E.v 3) (E.v 4)))))) (E.a (E.v 0) (E.m (E.a (E.v 2) (E.m (E.v 3) (E.v 1))) (E.v 4))) (by decide +kernel))

theorem len_compAff {α : Type} (R : CRing α) (a d : α) : ∀ p, (compAff R a d p).length = p.length
  | [] => rfl
  | c :: cs => by
    have ih := len_compAff R a d cs
    have l2 : (addK R (scaleK R a (compAff R a d cs)) (R.zero :: scaleK R d (compAff R a d cs))).length =
        cs.length + 1 := by
      rw [len_addK_short R _ _ (by
        rw [len_scaleK]
        show (compAff R a d cs).length ≤ (scaleK R d (compAff R a d cs)).length + 1
        rw [len_scaleK]
        exact Nat.le_succ _)]
      show (scaleK R d (compAff R a d cs)).length + 1 = cs.length + 1
      rw [len_scaleK, ih]
    show (addK R [c] (addK R (scaleK R a (compAff R a d cs))
      (R.zero :: scaleK R d (compAff R a d cs)))).length = cs.length + 1
    rw [len_addK_short R _ _ (by
      rw [l2]
      exact Nat.succ_le_succ (Nat.zero_le _)), l2]

/-- Chain rule for `x ↦ a + d x`. -/
theorem eval_deriv_compAff {α : Type} (O : OrderedRing α) (x a d : α) :
    ∀ p : List α, evalK O.toCRing x (derivK O (compAff O.toCRing a d p)) =
      O.mul d (evalK O.toCRing (O.add a (O.mul d x)) (derivK O p))
  | [] => (O.mul_zero d).symm
  | c :: cs => by
    show evalK O.toCRing x (derivK O (addK O.toCRing [c]
        (addK O.toCRing (scaleK O.toCRing a (compAff O.toCRing a d cs))
          (O.zero :: scaleK O.toCRing d (compAff O.toCRing a d cs))))) =
      O.mul d (evalK O.toCRing (O.add a (O.mul d x)) (derivFrom O 1 cs))
    rw [derivK_const_add, eval_deriv_mulAff, eval_compAff, eval_deriv_compAff O x a d cs,
      eval_derivFrom_one]
    exact (Core.RingNF.ring_eq O.toCRing [d, a, x, evalK O.toCRing (O.add a (O.mul d x)) cs, evalK O.toCRing (O.add a (O.mul d x)) (derivK O cs)] (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.a (E.v 1) (E.m (E.v 0) (E.v 2))) (E.m (E.v 0) (E.v 4)))) (E.m (E.v 0) (E.a (E.v 3) (E.m (E.a (E.v 1) (E.m (E.v 0) (E.v 2))) (E.v 4)))) (by decide +kernel))

/-- Differentiating the antiderivative gives the list back. -/
theorem derivFrom_antiFrom {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat),
    derivFrom F.toOrderedRing (k + 1) (antiFrom F (k + 1) p) = p
  | [], _ => rfl
  | c :: cs, k => by
    show F.mul (natCast F.toOrderedRing (k + 1)) (F.mul (F.inv (natCast F.toOrderedRing (k + 1))) c) ::
      derivFrom F.toOrderedRing (k + 1 + 1) (antiFrom F (k + 1 + 1) cs) = c :: cs
    rw [derivFrom_antiFrom F cs (k + 1), ← F.mul_assoc, F.mul_inv _ (cast_ne F k), F.one_mul]

theorem deriv_antiK {α : Type} (F : OField α) (p : List α) :
    derivK F.toOrderedRing (antiK F p) = p :=
  derivFrom_antiFrom F p 0

theorem eval_antiK_zero {α : Type} (F : OField α) (p : List α) :
    evalK F.toCRing F.zero (antiK F p) = F.zero := by
  show F.add F.zero (F.mul F.zero (evalK F.toCRing F.zero (antiFrom F 1 p))) = F.zero
  rw [F.zero_mul, F.zero_add]

end Core.PolyK

-- [trism-project] module Core.Quad

/-!
# Core.Quad — L0 the fundamental theorem of calculus for polynomials, without limits

A finite list of points `x_i` strictly between 0 and 1 with weights `w_i ≥ 0` is a rule of degree
`D` when `(k + 1) Σ w_i x_i^k = 1` for `k ≤ D`. For a polynomial `p` with at most `D + 2`
coefficients such a rule gives, by algebra alone,

    p(b) - p(a) = (b - a) Σ w_i p'(a + (b - a) x_i) :

an increment is a positive combination of values of the derivative. Hence a polynomial whose
derivative is nonnegative between `a` and `b` does not decrease, and a formal integral is
determined by the values of its integrand. The module also turns a rule given by natural numbers
into a rule over any ordered field.
-/

namespace Core.Quad

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.AcorrCert

/-! ## 1. Strict order in an ordered field -/

/-- `a < b`: not `b ≤ a`. -/
def Lt {α : Type} (F : OField α) (a b : α) : Prop := F.le b a → False

theorem lt_le {α : Type} (F : OField α) {a b : α} (h : Lt F a b) : F.le a b :=
  Or.elim (F.total a b) id (fun h2 => False.elim (h h2))

theorem le_or_lt {α : Type} (F : OField α) (a b : α) : F.le a b ∨ Lt F b a := by
  cases hb : F.leB a b with
  | true => exact Or.inl (F.leB_le a b hb)
  | false =>
    exact Or.inr (fun h => by
      have t := F.le_leB a b h
      rw [hb] at t
      exact Bool.noConfusion t)

theorem lt_irrefl {α : Type} (F : OField α) (a : α) (h : Lt F a a) : False := h (F.le_refl a)

theorem lt_of_lt_of_le {α : Type} (F : OField α) {a b c : α} (h1 : Lt F a b) (h2 : F.le b c) :
    Lt F a c := fun h => h1 (F.le_trans h2 h)

theorem lt_of_le_of_lt {α : Type} (F : OField α) {a b c : α} (h1 : F.le a b) (h2 : Lt F b c) :
    Lt F a c := fun h => h2 (F.le_trans h h1)

theorem le_cancel_left {α : Type} (O : OrderedRing α) {a b : α} (c : α)
    (h : O.le (O.add c a) (O.add c b)) : O.le a b := by
  have t := O.add_le_add_left (O.neg c) h
  rw [← O.add_assoc, ← O.add_assoc, O.neg_add, O.zero_add, O.zero_add] at t
  exact t

theorem sub_pos {α : Type} (F : OField α) {a b : α} (h : Lt F a b) : Lt F F.zero (F.sub b a) :=
  fun hle => h (by
    have t := F.add_le_add_left a hle
    rw [F.add_zero] at t
    have e : F.add a (F.sub b a) = b := (Core.RingNF.ring_eq F.toCRing [a, b] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
    rw [e] at t
    exact t)

theorem eq_zero_of_mul {α : Type} (F : OField α) {u v : α} (hu : u = F.zero → False)
    (h : F.mul u v = F.zero) : v = F.zero := by
  have t := congrArg (F.mul (F.inv u)) h
  rw [← F.mul_assoc, inv_mul F u hu, F.one_mul, F.mul_zero] at t
  exact t

theorem ne_of_pos {α : Type} (F : OField α) {u : α} (h : Lt F F.zero u) : u = F.zero → False :=
  fun e => h (by rw [e]; exact F.le_refl _)

theorem mul_pos {α : Type} (F : OField α) {u v : α} (hu : Lt F F.zero u) (hv : Lt F F.zero v) :
    Lt F F.zero (F.mul u v) := fun hle =>
  ne_of_pos F hv (eq_zero_of_mul F (ne_of_pos F hu)
    (F.le_antisymm hle (F.mul_nonneg (lt_le F hu) (lt_le F hv))))

theorem nonpos_of_neg_nonneg {α : Type} (O : OrderedRing α) {u : α} (h : O.le O.zero (O.neg u)) :
    O.le u O.zero := by
  have t := neg_le_neg O h
  rw [neg_neg, neg_zero] at t
  exact t

/-- A point `a + (b - a) x` with `0 < x < 1` lies strictly between `a` and `b`. -/
theorem node_between {α : Type} (F : OField α) {a b x : α} (hab : Lt F a b)
    (hx0 : Lt F F.zero x) (hx1 : Lt F x F.one) :
    Lt F a (F.add a (F.mul (F.sub b a) x)) ∧ Lt F (F.add a (F.mul (F.sub b a) x)) b := by
  constructor
  · intro h
    have t : F.le (F.add a (F.mul (F.sub b a) x)) (F.add a F.zero) := by
      rw [F.add_zero]
      exact h
    exact mul_pos F (sub_pos F hab) hx0 (le_cancel_left F.toOrderedRing a t)
  · intro h
    have t := F.nonneg_sub_of_le h
    have e : F.sub (F.add a (F.mul (F.sub b a) x)) b = F.neg (F.mul (F.sub b a) (F.sub F.one x)) :=
      (Core.RingNF.ring_eq F.toCRing [a, b, x] (E.s (E.a (E.v 0) (E.m (E.s (E.v 1) (E.v 0)) (E.v 2))) (E.v 1)) (E.g (E.m (E.s (E.v 1) (E.v 0)) (E.s E.o (E.v 2)))) (by decide +kernel))
    rw [e] at t
    exact mul_pos F (sub_pos F hab) (sub_pos F hx1) (nonpos_of_neg_nonneg F.toOrderedRing t)

/-! ## 2. Weighted sums over the points of a rule -/

/-- `Σ w_i f(x_i)` over a list of pairs `(x_i, w_i)`. -/
def quad {α : Type} (R : CRing α) : List (α × α) → (α → α) → α
  | [] => fun _ => R.zero
  | p :: ps => fun f => R.add (R.mul p.2 (f p.1)) (quad R ps f)

theorem quad_congr {α : Type} (R : CRing α) {f g : α → α} (h : ∀ x, f x = g x) :
    ∀ pts, quad R pts f = quad R pts g
  | [] => rfl
  | p :: ps => by
    show R.add (R.mul p.2 (f p.1)) (quad R ps f) = R.add (R.mul p.2 (g p.1)) (quad R ps g)
    rw [h p.1, quad_congr R h ps]

theorem quad_add {α : Type} (R : CRing α) (f g : α → α) :
    ∀ pts, quad R pts (fun x => R.add (f x) (g x)) = R.add (quad R pts f) (quad R pts g)
  | [] => (R.zero_add _).symm
  | p :: ps => by
    show R.add (R.mul p.2 (R.add (f p.1) (g p.1))) (quad R ps (fun x => R.add (f x) (g x))) =
      R.add (R.add (R.mul p.2 (f p.1)) (quad R ps f)) (R.add (R.mul p.2 (g p.1)) (quad R ps g))
    rw [quad_add R f g ps]
    exact (Core.RingNF.ring_eq R [p.2, f p.1, g p.1, quad R ps f, quad R ps g] (E.a (E.m (E.v 0) (E.a (E.v 1) (E.v 2))) (E.a (E.v 3) (E.v 4))) (E.a (E.a (E.m (E.v 0) (E.v 1)) (E.v 3)) (E.a (E.m (E.v 0) (E.v 2)) (E.v 4))) (by decide +kernel))

theorem quad_smul {α : Type} (R : CRing α) (c : α) (f : α → α) :
    ∀ pts, quad R pts (fun x => R.mul c (f x)) = R.mul c (quad R pts f)
  | [] => (R.mul_zero _).symm
  | p :: ps => by
    show R.add (R.mul p.2 (R.mul c (f p.1))) (quad R ps (fun x => R.mul c (f x))) =
      R.mul c (R.add (R.mul p.2 (f p.1)) (quad R ps f))
    rw [quad_smul R c f ps]
    exact (Core.RingNF.ring_eq R [p.2, c, f p.1, quad R ps f] (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.v 3))) (E.m (E.v 1) (E.a (E.m (E.v 0) (E.v 2)) (E.v 3))) (by decide +kernel))

theorem quad_zero {α : Type} (R : CRing α) : ∀ pts, quad R pts (fun _ => R.zero) = R.zero
  | [] => rfl
  | p :: ps => by
    show R.add (R.mul p.2 R.zero) (quad R ps (fun _ => R.zero)) = R.zero
    rw [quad_zero R ps, R.mul_zero, R.add_zero]

theorem quad_sub {α : Type} (R : CRing α) (f g : α → α) (pts : List (α × α)) :
    quad R pts (fun x => R.sub (f x) (g x)) = R.sub (quad R pts f) (quad R pts g) := by
  show quad R pts (fun x => R.add (f x) (R.neg (g x))) = R.add (quad R pts f) (R.neg (quad R pts g))
  rw [quad_add R f (fun x => R.neg (g x))]
  have e : quad R pts (fun x => R.neg (g x)) = R.neg (quad R pts g) := by
    rw [quad_congr R (f := fun x => R.neg (g x)) (g := fun x => R.mul (R.neg R.one) (g x))
      (fun x => (Core.RingNF.ring_eq R [g x] (E.g (E.v 0)) (E.m (E.g E.o) (E.v 0)) (by decide +kernel))) pts, quad_smul]
    exact (Core.RingNF.ring_eq R [quad R pts g] (E.m (E.g E.o) (E.v 0)) (E.g (E.v 0)) (by decide +kernel))
  rw [e]

/-- Weights are nonnegative and points lie strictly between 0 and 1. -/
def Good {α : Type} (F : OField α) : List (α × α) → Prop
  | [] => True
  | p :: ps => (F.le F.zero p.2 ∧ Lt F F.zero p.1 ∧ Lt F p.1 F.one) ∧ Good F ps

theorem quad_le {α : Type} (F : OField α) {f g : α → α}
    (h : ∀ x, Lt F F.zero x → Lt F x F.one → F.le (f x) (g x)) :
    ∀ pts, Good F pts → F.le (quad F.toCRing pts f) (quad F.toCRing pts g)
  | [], _ => F.le_refl _
  | p :: ps, hg =>
    add_le_add F.toOrderedRing (mul_le_mul_left F.toOrderedRing hg.1.1 (h p.1 hg.1.2.1 hg.1.2.2))
      (quad_le F h ps hg.2)

/-- `x^k`. -/
def pw {α : Type} (R : CRing α) (x : α) : Nat → α
  | 0 => R.one
  | k + 1 => R.mul x (pw R x k)

/-- A rule of degree `D`: good points whose first `D + 1` moments are those of the unit interval. -/
structure Rule {α : Type} (F : OField α) (D : Nat) where
  pts : List (α × α)
  good : Good F pts
  mom : ∀ k, k ≤ D →
    F.mul (natCast F.toOrderedRing (k + 1)) (quad F.toCRing pts (fun x => pw F.toCRing x k)) = F.one

theorem quad_one {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) :
    quad F.toCRing Q.pts (fun _ => F.one) = F.one := by
  have t := Q.mom 0 (Nat.zero_le D)
  have e : natCast F.toOrderedRing (0 + 1) = F.one := F.zero_add F.one
  rw [e, F.one_mul] at t
  exact t

theorem quad_const {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (c : α) :
    quad F.toCRing Q.pts (fun _ => c) = c := by
  rw [quad_congr F.toCRing (f := fun _ => c) (g := fun _ => F.mul c F.one)
    (fun _ => (F.mul_one c).symm) Q.pts, quad_smul, quad_one F D Q, F.mul_one]

/-! ## 3. Increments are weighted sums of the derivative -/

/-- Exactness on `x^k ψ(x)`: `Σ w_i x_i^k (x^(k+1) ψ)'/x^k = ψ(1)`. -/
theorem deriv_exact {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) :
    ∀ (ψ : List α) (k : Nat), k + ψ.length ≤ D + 1 →
      quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k)
        (evalK F.toCRing x (derivFrom F.toOrderedRing (k + 1) ψ))) = evalK F.toCRing F.one ψ
  | [], k, _ => by
    show quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) F.zero) = F.zero
    have e : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) F.zero) =
        quad F.toCRing Q.pts (fun _ => F.zero) :=
      quad_congr F.toCRing (fun x => F.mul_zero _) Q.pts
    rw [e]
    exact quad_zero F.toCRing Q.pts
  | c :: ψ, k, h => by
    have hk : k ≤ D := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right k ψ.length)) h)
    have hi : (k + 1) + ψ.length ≤ D + 1 := by
      have e : (k + 1) + ψ.length = k + (ψ.length + 1) :=
        (Core.RingNF.semi_eq natCSemi [k, ψ.length] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (by decide +kernel))
      rw [e]
      exact h
    have ih := deriv_exact F D Q ψ (k + 1) hi
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k)
          (evalK F.toCRing x (derivFrom F.toOrderedRing (k + 1) (c :: ψ)))) =
        quad F.toCRing Q.pts (fun x =>
          F.add (F.mul (F.mul (natCast F.toOrderedRing (k + 1)) c) (pw F.toCRing x k))
            (F.mul (pw F.toCRing x (k + 1)) (evalK F.toCRing x (derivFrom F.toOrderedRing (k + 1 + 1) ψ)))) :=
      quad_congr F.toCRing (fun x => (Core.RingNF.ring_eq F.toCRing [pw F.toCRing x k, natCast F.toOrderedRing (k + 1), c, x, evalK F.toCRing x (derivFrom F.toOrderedRing (k + 1 + 1) ψ)] (E.m (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4)))) (E.a (E.m (E.m (E.v 1) (E.v 2)) (E.v 0)) (E.m (E.m (E.v 3) (E.v 0)) (E.v 4))) (by decide +kernel))) Q.pts
    rw [e0, quad_add F.toCRing
      (fun x => F.mul (F.mul (natCast F.toOrderedRing (k + 1)) c) (pw F.toCRing x k))
      (fun x => F.mul (pw F.toCRing x (k + 1)) (evalK F.toCRing x (derivFrom F.toOrderedRing (k + 1 + 1) ψ))),
      quad_smul F.toCRing (F.mul (natCast F.toOrderedRing (k + 1)) c) (fun x => pw F.toCRing x k), ih]
    show F.add (F.mul (F.mul (natCast F.toOrderedRing (k + 1)) c)
        (quad F.toCRing Q.pts (fun x => pw F.toCRing x k))) (evalK F.toCRing F.one ψ) =
      F.add c (F.mul F.one (evalK F.toCRing F.one ψ))
    have e : F.mul (F.mul (natCast F.toOrderedRing (k + 1)) c)
        (quad F.toCRing Q.pts (fun x => pw F.toCRing x k)) =
        F.mul c (F.mul (natCast F.toOrderedRing (k + 1))
          (quad F.toCRing Q.pts (fun x => pw F.toCRing x k))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k + 1), c, quad F.toCRing Q.pts (fun x => pw F.toCRing x k)] (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e, Q.mom k hk, F.mul_one, F.one_mul]

theorem deriv_exact_unit {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) :
    ∀ (p : List α), p.length ≤ D + 2 →
      quad F.toCRing Q.pts (fun x => evalK F.toCRing x (derivK F.toOrderedRing p)) =
        F.sub (evalK F.toCRing F.one p) (evalK F.toCRing F.zero p)
  | [], _ => by
    show quad F.toCRing Q.pts (fun _ => F.zero) = F.sub F.zero F.zero
    rw [quad_zero, F.sub_self]
  | c :: ψ, h => by
    have t := deriv_exact F D Q ψ 0 (by
      rw [Nat.zero_add]
      exact Nat.le_of_succ_le_succ h)
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x 0)
          (evalK F.toCRing x (derivFrom F.toOrderedRing (0 + 1) ψ))) =
        quad F.toCRing Q.pts (fun x => evalK F.toCRing x (derivFrom F.toOrderedRing 1 ψ)) :=
      quad_congr F.toCRing (fun x => F.one_mul _) Q.pts
    rw [e0] at t
    show quad F.toCRing Q.pts (fun x => evalK F.toCRing x (derivFrom F.toOrderedRing 1 ψ)) =
      F.sub (F.add c (F.mul F.one (evalK F.toCRing F.one ψ)))
        (F.add c (F.mul F.zero (evalK F.toCRing F.zero ψ)))
    rw [t]
    exact (Core.RingNF.ring_eq F.toCRing [c, evalK F.toCRing F.one ψ, evalK F.toCRing F.zero ψ] (E.v 1) (E.s (E.a (E.v 0) (E.m E.o (E.v 1))) (E.a (E.v 0) (E.m E.z (E.v 2)))) (by decide +kernel))

/-- An increment of a polynomial is a weighted sum of values of its derivative. -/
theorem ftc {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (p : List α)
    (hp : p.length ≤ D + 2) (a b : α) :
    F.sub (evalK F.toCRing b p) (evalK F.toCRing a p) =
      F.mul (F.sub b a) (quad F.toCRing Q.pts (fun x =>
        evalK F.toCRing (F.add a (F.mul (F.sub b a) x)) (derivK F.toOrderedRing p))) := by
  have t := deriv_exact_unit F D Q (compAff F.toCRing a (F.sub b a) p) (by
    rw [len_compAff]
    exact hp)
  rw [quad_congr F.toCRing
    (g := fun x => F.mul (F.sub b a)
      (evalK F.toCRing (F.add a (F.mul (F.sub b a) x)) (derivK F.toOrderedRing p)))
    (fun x => eval_deriv_compAff F.toOrderedRing x a (F.sub b a) p) Q.pts,
    quad_smul, eval_compAff, eval_compAff] at t
  have e1 : F.add a (F.mul (F.sub b a) F.one) = b := (Core.RingNF.ring_eq F.toCRing [a, b] (E.a (E.v 0) (E.m (E.s (E.v 1) (E.v 0)) E.o)) (E.v 1) (by decide +kernel))
  have e0 : F.add a (F.mul (F.sub b a) F.zero) = a := (Core.RingNF.ring_eq F.toCRing [a, b] (E.a (E.v 0) (E.m (E.s (E.v 1) (E.v 0)) E.z)) (E.v 0) (by decide +kernel))
  rw [e1, e0] at t
  exact t.symm

/-- A formal integral is a weighted sum of values of the integrand. -/
theorem integral_values {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (p : List α)
    (hp : p.length ≤ D + 1) (a b : α) :
    F.sub (evalK F.toCRing b (antiK F p)) (evalK F.toCRing a (antiK F p)) =
      F.mul (F.sub b a) (quad F.toCRing Q.pts (fun x =>
        evalK F.toCRing (F.add a (F.mul (F.sub b a) x)) p)) := by
  have t := ftc F D Q (antiK F p) (by
    rw [len_antiK]
    exact Nat.succ_le_succ hp) a b
  rw [deriv_antiK] at t
  exact t

/-- The same from zero: `∫_0^h p = h Σ w_i p(h x_i)`. -/
theorem integral_values_zero {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (p : List α)
    (hp : p.length ≤ D + 1) (h : α) :
    evalK F.toCRing h (antiK F p) =
      F.mul h (quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul h x) p)) := by
  have t := integral_values F D Q p hp F.zero h
  rw [eval_antiK_zero, sub_zero, sub_zero] at t
  have e0 : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add F.zero (F.mul h x)) p) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul h x) p) :=
    quad_congr F.toCRing (fun x => congrArg (fun y => evalK F.toCRing y p) (F.zero_add (F.mul h x))) Q.pts
  rw [e0] at t
  exact t

/-! ## 4. Moments of `x^k (1 - x)^l` -/

/-- `(k + l + 1)! Σ w_i x_i^k (1 - x_i)^l = k! l!` for `k + l ≤ D`. -/
theorem beta_moment {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) :
    ∀ (l k : Nat), k + l ≤ D →
      F.mul (natCast F.toOrderedRing (fact (k + l + 1)))
          (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l))) =
        natCast F.toOrderedRing (fact k * fact l)
  | 0, k, h => by
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) 0)) =
        quad F.toCRing Q.pts (fun x => pw F.toCRing x k) :=
      quad_congr F.toCRing (fun x => F.mul_one _) Q.pts
    rw [e0]
    show F.mul (natCast F.toOrderedRing ((k + 1) * fact k)) _ = natCast F.toOrderedRing (fact k * 1)
    rw [cast_mul, Nat.mul_one]
    have e : F.mul (F.mul (natCast F.toOrderedRing (k + 1)) (natCast F.toOrderedRing (fact k)))
        (quad F.toCRing Q.pts (fun x => pw F.toCRing x k)) =
        F.mul (natCast F.toOrderedRing (fact k)) (F.mul (natCast F.toOrderedRing (k + 1))
          (quad F.toCRing Q.pts (fun x => pw F.toCRing x k))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k + 1), natCast F.toOrderedRing (fact k), quad F.toCRing Q.pts (fun x => pw F.toCRing x k)] (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e, Q.mom k h, F.mul_one]
  | l + 1, k, h => by
    have h1 : k + l ≤ D := Nat.le_trans (Nat.le_succ _) h
    have h2 : (k + 1) + l ≤ D := by
      have e : (k + 1) + l = k + (l + 1) := (Core.RingNF.semi_eq natCSemi [k, l] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (by decide +kernel))
      rw [e]
      exact h
    have i1 := beta_moment F D Q l k h1
    have i2 := beta_moment F D Q l (k + 1) h2
    have ei : (k + 1) + l + 1 = k + l + 1 + 1 := (Core.RingNF.semi_eq natCSemi [k, l] (SE.a (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.n 1)) (SE.a (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (SE.n 1)) (by decide +kernel))
    rw [ei] at i2
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) (l + 1))) =
        quad F.toCRing Q.pts (fun x => F.sub (F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l))
          (F.mul (pw F.toCRing x (k + 1)) (pw F.toCRing (F.sub F.one x) l))) :=
      quad_congr F.toCRing (fun x => (Core.RingNF.ring_eq F.toCRing [pw F.toCRing x k, x, pw F.toCRing (F.sub F.one x) l] (E.m (E.v 0) (E.m (E.s E.o (E.v 1)) (E.v 2))) (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.m (E.v 1) (E.v 0)) (E.v 2))) (by decide +kernel))) Q.pts
    rw [e0, quad_sub F.toCRing
      (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l))
      (fun x => F.mul (pw F.toCRing x (k + 1)) (pw F.toCRing (F.sub F.one x) l))]
    show F.mul (natCast F.toOrderedRing ((k + l + 1 + 1) * fact (k + l + 1))) _ = _
    rw [cast_mul]
    have e : F.mul (F.mul (natCast F.toOrderedRing (k + l + 1 + 1)) (natCast F.toOrderedRing (fact (k + l + 1))))
        (F.sub (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l)))
          (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x (k + 1)) (pw F.toCRing (F.sub F.one x) l)))) =
        F.sub (F.mul (natCast F.toOrderedRing (k + l + 1 + 1))
            (F.mul (natCast F.toOrderedRing (fact (k + l + 1)))
              (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l)))))
          (F.mul (F.mul (natCast F.toOrderedRing (k + l + 1 + 1)) (natCast F.toOrderedRing (fact (k + l + 1))))
            (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x (k + 1)) (pw F.toCRing (F.sub F.one x) l)))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k + l + 1 + 1), natCast F.toOrderedRing (fact (k + l + 1)), quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l)), quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x (k + 1)) (pw F.toCRing (F.sub F.one x) l))] (E.m (E.m (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.s (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.m (E.v 0) (E.v 1)) (E.v 3))) (by decide +kernel))
    rw [e, i1, ← cast_mul F.toOrderedRing (k + l + 1 + 1) (fact (k + l + 1))]
    have i2' : F.mul (natCast F.toOrderedRing ((k + l + 1 + 1) * fact (k + l + 1)))
        (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x (k + 1)) (pw F.toCRing (F.sub F.one x) l))) =
        natCast F.toOrderedRing (fact (k + 1) * fact l) := i2
    rw [i2', ← cast_mul]
    have en : (k + l + 1 + 1) * (fact k * fact l) = fact (k + 1) * fact l + fact k * fact (l + 1) := by
      show (k + l + 1 + 1) * (fact k * fact l) = ((k + 1) * fact k) * fact l + fact k * ((l + 1) * fact l)
      exact (Core.RingNF.semi_eq natCSemi [k, l, fact k, fact l] (SE.m (SE.a (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (SE.n 1)) (SE.m (SE.v 2) (SE.v 3))) (SE.a (SE.m (SE.m (SE.a (SE.v 0) (SE.n 1)) (SE.v 2)) (SE.v 3)) (SE.m (SE.v 2) (SE.m (SE.a (SE.v 1) (SE.n 1)) (SE.v 3)))) (by decide +kernel))
    rw [en, cast_add]
    exact add_sub_cancel_left F.toCRing _ _

/-! ## 5. Rules given by natural numbers -/

theorem cast_ne_pos {α : Type} (F : OField α) : ∀ n : Nat, 0 < n →
    natCast F.toOrderedRing n = F.zero → False
  | 0, h, _ => Nat.lt_irrefl 0 h
  | n + 1, _, e => cast_ne F n e

theorem pw_mul {α : Type} (R : CRing α) (a b : α) : ∀ k, pw R (R.mul a b) k = R.mul (pw R a k) (pw R b k)
  | 0 => (R.one_mul _).symm
  | k + 1 => by
    show R.mul (R.mul a b) (pw R (R.mul a b) k) = R.mul (R.mul a (pw R a k)) (R.mul b (pw R b k))
    rw [pw_mul R a b k]
    exact (Core.RingNF.ring_eq R [a, b, pw R a k, pw R b k] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel))

theorem pw_one {α : Type} (R : CRing α) : ∀ k, pw R R.one k = R.one
  | 0 => rfl
  | k + 1 => by
    show R.mul R.one (pw R R.one k) = R.one
    rw [pw_one R k, R.one_mul]

theorem pw_cast {α : Type} (O : OrderedRing α) (x : Nat) : ∀ k, pw O.toCRing (natCast O x) k = natCast O (x ^ k)
  | 0 => (O.zero_add O.one).symm
  | k + 1 => by
    show O.mul (natCast O x) (pw O.toCRing (natCast O x) k) = natCast O (x ^ k * x)
    rw [pw_cast O x k, cast_mul, O.mul_comm]

/-- The points `x_i / N` with the weights `w_i / W`. -/
def mkPts {α : Type} (F : OField α) (N W : Nat) : List Nat → List Nat → List (α × α)
  | [] => fun _ => []
  | x :: xs => fun ws =>
    match ws with
    | [] => []
    | w :: ws' =>
      (F.mul (natCast F.toOrderedRing x) (F.inv (natCast F.toOrderedRing N)),
        F.mul (natCast F.toOrderedRing w) (F.inv (natCast F.toOrderedRing W))) :: mkPts F N W xs ws'

/-- `Σ w_i x_i^k`. -/
noncomputable def momN (k : Nat) : List Nat → List Nat → Nat
  | [] => fun _ => 0
  | x :: xs => fun ws =>
    match ws with
    | [] => 0
    | w :: ws' => w * x ^ k + momN k xs ws'

/-- Every point is strictly between `0` and `N`. -/
noncomputable def inside (N : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Nat.blt 0 x && Nat.blt x N && inside N xs

/-- `(k + 1) Σ w_i x_i^k = W N^k` for the first `n` values of `k`. -/
noncomputable def momOk (N W : Nat) (xs ws : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => Nat.beq ((n + 1) * momN n xs ws) (W * N ^ n) && momOk N W xs ws n

theorem momOk_get (N W : Nat) (xs ws : List Nat) : ∀ n, momOk N W xs ws n = true →
    ∀ k, k < n → (k + 1) * momN k xs ws = W * N ^ k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    have s := both h
    cases Nat.lt_or_ge k n with
    | inl hlt => exact momOk_get N W xs ws n s.2 k hlt
    | inr hge =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      rw [e]
      exact Nat.eq_of_beq_eq_true s.1

theorem quad_mkPts {α : Type} (F : OField α) (N W k : Nat) : ∀ (xs ws : List Nat),
    quad F.toCRing (mkPts F N W xs ws) (fun y => pw F.toCRing y k) =
      F.mul (F.mul (F.inv (natCast F.toOrderedRing W)) (pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k))
        (natCast F.toOrderedRing (momN k xs ws))
  | [], _ => (F.mul_zero _).symm
  | _ :: _, [] => (F.mul_zero _).symm
  | x :: xs, w :: ws => by
    show F.add (F.mul (F.mul (natCast F.toOrderedRing w) (F.inv (natCast F.toOrderedRing W)))
        (pw F.toCRing (F.mul (natCast F.toOrderedRing x) (F.inv (natCast F.toOrderedRing N))) k))
        (quad F.toCRing (mkPts F N W xs ws) (fun y => pw F.toCRing y k)) =
      F.mul (F.mul (F.inv (natCast F.toOrderedRing W)) (pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k))
        (natCast F.toOrderedRing (w * x ^ k + momN k xs ws))
    rw [quad_mkPts F N W k xs ws, pw_mul, pw_cast, cast_add, cast_mul]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing w, F.inv (natCast F.toOrderedRing W), natCast F.toOrderedRing (x ^ k), pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k, natCast F.toOrderedRing (momN k xs ws)] (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 1) (E.v 3)) (E.v 4))) (E.m (E.m (E.v 1) (E.v 3)) (E.a (E.m (E.v 0) (E.v 2)) (E.v 4))) (by decide +kernel))

theorem inv_nonneg {α : Type} (F : OField α) {u : α} (hu : Lt F F.zero u) : F.le F.zero (F.inv u) :=
  Or.elim (F.total F.zero (F.inv u)) id (fun h => by
    have t := mul_le_mul_left F.toOrderedRing (lt_le F hu) h
    rw [F.mul_inv u (ne_of_pos F hu), F.mul_zero] at t
    exact False.elim (F.zero_ne_one (F.le_antisymm (f01 F) t)))

theorem cast_lt {α : Type} (F : OField α) {a b : Nat} (h : a < b) :
    Lt F (natCast F.toOrderedRing a) (natCast F.toOrderedRing b) := fun hle => by
  have e : b = a + (b - (a + 1) + 1) := by
    have t := putBack (m := a + 1) (x := b) h
    exact t.symm.trans ((Core.RingNF.semi_eq natCSemi [b - (a + 1), a] (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.a (SE.v 1) (SE.a (SE.v 0) (SE.n 1))) (by decide +kernel)))
  rw [e, cast_add] at hle
  have t : F.le (F.add (natCast F.toOrderedRing a) (natCast F.toOrderedRing (b - (a + 1) + 1)))
      (F.add (natCast F.toOrderedRing a) F.zero) := by
    rw [F.add_zero]
    exact hle
  exact cast_ne F (b - (a + 1))
    (F.le_antisymm (le_cancel_left F.toOrderedRing _ t) (cast_nonneg F.toOrderedRing (f01 F) _))

theorem good_mkPts {α : Type} (F : OField α) (N W : Nat) (hN : 0 < N) (hW : 0 < W) :
    ∀ (xs ws : List Nat), inside N xs = true → Good F (mkPts F N W xs ws)
  | [], _, _ => True.intro
  | _ :: _, [], _ => True.intro
  | x :: xs, w :: ws, h => by
    have s := both h
    have s1 := both s.1
    have hx0 : 0 < x := Nat.le_of_ble_eq_true s1.1
    have hxN : x < N := Nat.le_of_ble_eq_true s1.2
    have pN : Lt F F.zero (natCast F.toOrderedRing N) := cast_lt F hN
    have pW : Lt F F.zero (natCast F.toOrderedRing W) := cast_lt F hW
    have px : Lt F F.zero (natCast F.toOrderedRing x) := cast_lt F hx0
    have iN : Lt F F.zero (F.inv (natCast F.toOrderedRing N)) := fun hle =>
      F.zero_ne_one (by
        have t := F.mul_inv _ (ne_of_pos F pN)
        rw [F.le_antisymm hle (inv_nonneg F pN), F.mul_zero] at t
        exact t)
    refine ⟨⟨F.mul_nonneg (cast_nonneg F.toOrderedRing (f01 F) w) (inv_nonneg F pW), mul_pos F px iN, ?_⟩,
      good_mkPts F N W hN hW xs ws s.2⟩
    intro hle
    have t := mul_le_mul_left F.toOrderedRing (lt_le F pN) hle
    have e : F.mul (natCast F.toOrderedRing N)
        (F.mul (natCast F.toOrderedRing x) (F.inv (natCast F.toOrderedRing N))) =
        F.mul (natCast F.toOrderedRing x) (F.mul (natCast F.toOrderedRing N) (F.inv (natCast F.toOrderedRing N))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing N, natCast F.toOrderedRing x, F.inv (natCast F.toOrderedRing N)] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [F.mul_one, e, F.mul_inv _ (ne_of_pos F pN), F.mul_one] at t
    exact cast_lt F hxN t

/-- Natural numbers that pass the two tests give a rule of degree `D` over every ordered field. -/
def ruleOf {α : Type} (F : OField α) (D N W : Nat) (xs ws : List Nat) (hN : 0 < N) (hW : 0 < W)
    (hin : inside N xs = true) (hm : momOk N W xs ws (D + 1) = true) : Rule F D where
  pts := mkPts F N W xs ws
  good := good_mkPts F N W hN hW xs ws hin
  mom := fun k hk => by
    have hn := momOk_get N W xs ws (D + 1) hm k (Nat.lt_succ_of_le hk)
    rw [quad_mkPts]
    have e : F.mul (natCast F.toOrderedRing (k + 1))
        (F.mul (F.mul (F.inv (natCast F.toOrderedRing W)) (pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k))
          (natCast F.toOrderedRing (momN k xs ws))) =
        F.mul (F.mul (F.inv (natCast F.toOrderedRing W)) (pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k))
          (F.mul (natCast F.toOrderedRing (k + 1)) (natCast F.toOrderedRing (momN k xs ws))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k + 1), F.inv (natCast F.toOrderedRing W), pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k, natCast F.toOrderedRing (momN k xs ws)] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 2)) (E.v 3))) (E.m (E.m (E.v 1) (E.v 2)) (E.m (E.v 0) (E.v 3))) (by decide +kernel))
    rw [e, ← cast_mul, hn, cast_mul, ← pw_cast]
    have e2 : F.mul (F.mul (F.inv (natCast F.toOrderedRing W)) (pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k))
        (F.mul (natCast F.toOrderedRing W) (pw F.toCRing (natCast F.toOrderedRing N) k)) =
        F.mul (F.mul (F.inv (natCast F.toOrderedRing W)) (natCast F.toOrderedRing W))
          (F.mul (pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k) (pw F.toCRing (natCast F.toOrderedRing N) k)) :=
      (Core.RingNF.ring_eq F.toCRing [F.inv (natCast F.toOrderedRing W), pw F.toCRing (F.inv (natCast F.toOrderedRing N)) k, natCast F.toOrderedRing W, pw F.toCRing (natCast F.toOrderedRing N) k] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel))
    rw [e2, inv_mul F _ (cast_ne_pos F W hW), ← pw_mul, inv_mul F _ (cast_ne_pos F N hN), pw_one, F.mul_one]

end Core.Quad

-- [trism-project] module Core.Piecewise

/-!
# Core.Piecewise — L0 piecewise polynomial functions, their products and their formal integrals

A piece `⟨lo, hi, p⟩` is the function `p(x - lo)` on `lo ≤ x < hi` and zero elsewhere; a piecewise
polynomial function is a finite list of pieces, the sum of their functions. Its formal integral
is the sum over the pieces of the antiderivative of `p` at `hi - lo`. The pointwise product of
two such lists is the list of the products of their pieces on the intersections of their
intervals.

The module proves that the product list has the product of the values, that a piece may be cut
in two without changing the integral, and the closed form of a correlation: for functions given
by their jumps, `F(x) = Σ_(σ_i ≤ x) P_i(x - σ_i)` up to a common far end `L`,

    ∫ F(x) G(x + t) dx = - Σ_(σ_i ≤ τ_j - t) ∫_0^z P_i(u) Q_j(u - z) du,   z = τ_j - t - σ_i,

as soon as the jumps of `G` add up to the zero polynomial.
-/

namespace Core.Piecewise

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.AcorrCert

/-! ## 1. Order: maxima, minima and half-open intervals -/

theorem leB_false_of_lt {α : Type} (F : OField α) {a b : α} (h : Lt F a b) : F.leB b a = false := by
  cases hb : F.leB b a with
  | true => exact False.elim (h (F.leB_le b a hb))
  | false => rfl

theorem lt_of_leB_false {α : Type} (F : OField α) {a b : α} (h : F.leB b a = false) : Lt F a b :=
  fun hle => by
    have t := F.le_leB b a hle
    rw [h] at t
    exact Bool.noConfusion t

theorem bool_ext {p q : Bool} (h1 : p = true → q = true) (h2 : q = true → p = true) : p = q := by
  cases p with
  | true => exact (h1 rfl).symm
  | false =>
    cases q with
    | true => exact Bool.noConfusion (h2 rfl)
    | false => rfl

theorem and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

def maxF {α : Type} (F : OField α) (a b : α) : α :=
  match F.leB a b with
  | true => b
  | false => a

def minF {α : Type} (F : OField α) (a b : α) : α :=
  match F.leB a b with
  | true => a
  | false => b

theorem maxF_le_case {α : Type} (F : OField α) {a b : α} (h : F.leB a b = true) : maxF F a b = b := by
  unfold maxF
  rw [h]

theorem maxF_gt_case {α : Type} (F : OField α) {a b : α} (h : F.leB a b = false) : maxF F a b = a := by
  unfold maxF
  rw [h]

theorem minF_le_case {α : Type} (F : OField α) {a b : α} (h : F.leB a b = true) : minF F a b = a := by
  unfold minF
  rw [h]

theorem minF_gt_case {α : Type} (F : OField α) {a b : α} (h : F.leB a b = false) : minF F a b = b := by
  unfold minF
  rw [h]

theorem le_of_maxF {α : Type} (F : OField α) {a b x : α} (h : F.le (maxF F a b) x) :
    F.le a x ∧ F.le b x := by
  cases hb : F.leB a b with
  | true =>
    rw [maxF_le_case F hb] at h
    exact ⟨F.le_trans (F.leB_le a b hb) h, h⟩
  | false =>
    rw [maxF_gt_case F hb] at h
    exact ⟨h, F.le_trans (lt_le F (lt_of_leB_false F hb)) h⟩

theorem maxF_le {α : Type} (F : OField α) {a b x : α} (h1 : F.le a x) (h2 : F.le b x) :
    F.le (maxF F a b) x := by
  cases hb : F.leB a b with
  | true => rw [maxF_le_case F hb]; exact h2
  | false => rw [maxF_gt_case F hb]; exact h1

theorem lt_of_minF {α : Type} (F : OField α) {c d x : α} (h : Lt F x (minF F c d)) :
    Lt F x c ∧ Lt F x d := by
  cases hb : F.leB c d with
  | true =>
    rw [minF_le_case F hb] at h
    exact ⟨h, fun hd => h (F.le_trans (F.leB_le c d hb) hd)⟩
  | false =>
    rw [minF_gt_case F hb] at h
    exact ⟨fun hc => h (F.le_trans (lt_le F (lt_of_leB_false F hb)) hc), h⟩

theorem minF_lt {α : Type} (F : OField α) {c d x : α} (h1 : Lt F x c) (h2 : Lt F x d) :
    Lt F x (minF F c d) := by
  cases hb : F.leB c d with
  | true => rw [minF_le_case F hb]; exact h1
  | false => rw [minF_gt_case F hb]; exact h2

theorem maxF_lt {α : Type} (F : OField α) {a b x : α} (h1 : Lt F a x) (h2 : Lt F b x) :
    Lt F (maxF F a b) x := by
  cases hb : F.leB a b with
  | true => rw [maxF_le_case F hb]; exact h2
  | false => rw [maxF_gt_case F hb]; exact h1

theorem maxF_comm {α : Type} (F : OField α) (a b : α) : maxF F a b = maxF F b a := by
  cases h1 : F.leB a b with
  | true =>
    cases h2 : F.leB b a with
    | true =>
      rw [maxF_le_case F h1, maxF_le_case F h2]
      exact F.le_antisymm (F.leB_le b a h2) (F.leB_le a b h1)
    | false => rw [maxF_le_case F h1, maxF_gt_case F h2]
  | false =>
    cases h2 : F.leB b a with
    | true => rw [maxF_gt_case F h1, maxF_le_case F h2]
    | false =>
      exact False.elim (lt_of_leB_false F h1 (lt_le F (lt_of_leB_false F h2)))

theorem minF_comm {α : Type} (F : OField α) (a b : α) : minF F a b = minF F b a := by
  cases h1 : F.leB a b with
  | true =>
    cases h2 : F.leB b a with
    | true =>
      rw [minF_le_case F h1, minF_le_case F h2]
      exact F.le_antisymm (F.leB_le a b h1) (F.leB_le b a h2)
    | false => rw [minF_le_case F h1, minF_gt_case F h2]
  | false =>
    cases h2 : F.leB b a with
    | true => rw [minF_gt_case F h1, minF_le_case F h2]
    | false =>
      exact False.elim (lt_of_leB_false F h1 (lt_le F (lt_of_leB_false F h2)))

/-- `lo ≤ x < hi`. -/
noncomputable def inB {α : Type} (F : OField α) (lo hi x : α) : Bool :=
  match F.leB lo x with
  | true =>
    (match F.leB hi x with
     | true => false
     | false => true)
  | false => false

theorem inB_true {α : Type} (F : OField α) {lo hi x : α} (h : inB F lo hi x = true) :
    F.le lo x ∧ Lt F x hi := by
  unfold inB at h
  cases h1 : F.leB lo x with
  | false =>
    rw [h1] at h
    exact Bool.noConfusion h
  | true =>
    rw [h1] at h
    cases h2 : F.leB hi x with
    | true =>
      rw [h2] at h
      exact Bool.noConfusion h
    | false => exact ⟨F.leB_le lo x h1, lt_of_leB_false F h2⟩

theorem inB_intro {α : Type} (F : OField α) {lo hi x : α} (h1 : F.le lo x) (h2 : Lt F x hi) :
    inB F lo hi x = true := by
  unfold inB
  rw [F.le_leB lo x h1, leB_false_of_lt F h2]

theorem inB_mul {α : Type} (F : OField α) (a b c d x : α) :
    inB F (maxF F a b) (minF F c d) x = (inB F a c x && inB F b d x) :=
  bool_ext
    (fun h => by
      have s := inB_true F h
      have s1 := le_of_maxF F s.1
      have s2 := lt_of_minF F s.2
      exact and_intro (inB_intro F s1.1 s2.1) (inB_intro F s1.2 s2.2))
    (fun h => by
      have s := both h
      have t1 := inB_true F s.1
      have t2 := inB_true F s.2
      exact inB_intro F (maxF_le F t1.1 t2.1) (minF_lt F t1.2 t2.2))

/-! ## 2. Pieces, piecewise functions and their formal integrals -/

/-- The polynomial `p(x - lo)` on `lo ≤ x < hi`. -/
structure Bump (α : Type) where
  lo : α
  hi : α
  p : List α

/-- The value of a piece at `x`. -/
noncomputable def evalB {α : Type} (F : OField α) (b : Bump α) (x : α) : α :=
  match inB F b.lo b.hi x with
  | true => evalK F.toCRing (F.sub x b.lo) b.p
  | false => F.zero

/-- The value of a piecewise polynomial function: the sum of its pieces. -/
noncomputable def evalPW {α : Type} (F : OField α) : List (Bump α) → α → α
  | [] => fun _ => F.zero
  | b :: bs => fun x => F.add (evalB F b x) (evalPW F bs x)

/-- The formal integral of a piece: the antiderivative of `p` at `hi - lo` when `lo < hi`. -/
def integB {α : Type} (F : OField α) (b : Bump α) : α :=
  match F.leB b.hi b.lo with
  | true => F.zero
  | false => evalK F.toCRing (F.sub b.hi b.lo) (antiK F b.p)

/-- The formal integral of a piecewise polynomial function. -/
def integ {α : Type} (F : OField α) : List (Bump α) → α
  | [] => F.zero
  | b :: bs => F.add (integB F b) (integ F bs)

/-- The product of two pieces: on the intersection of the intervals, both polynomials written
    around its left end. -/
def mulB {α : Type} (F : OField α) (b c : Bump α) : Bump α :=
  ⟨maxF F b.lo c.lo, minF F b.hi c.hi,
    mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
      (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p)⟩

def mulRow {α : Type} (F : OField α) (b : Bump α) : List (Bump α) → List (Bump α)
  | [] => []
  | c :: cs => mulB F b c :: mulRow F b cs

def app {β : Type} : List β → List β → List β
  | [] => fun m => m
  | x :: xs => fun m => x :: app xs m

/-- The pointwise product: all products of a piece of the first with a piece of the second. -/
def mulPW {α : Type} (F : OField α) : List (Bump α) → List (Bump α) → List (Bump α)
  | [] => fun _ => []
  | b :: bs => fun m => app (mulRow F b m) (mulPW F bs m)

/-- The piece moved left by `t`: the function `x ↦ f(x + t)`. -/
def shiftB {α : Type} (F : OField α) (t : α) (b : Bump α) : Bump α :=
  ⟨F.sub b.lo t, F.sub b.hi t, b.p⟩

def shiftPW {α : Type} (F : OField α) (t : α) : List (Bump α) → List (Bump α)
  | [] => []
  | b :: bs => shiftB F t b :: shiftPW F t bs

theorem eval_mulB {α : Type} (F : OField α) (b c : Bump α) (x : α) :
    evalB F (mulB F b c) x = F.mul (evalB F b x) (evalB F c x) := by
  show (match inB F (maxF F b.lo c.lo) (minF F b.hi c.hi) x with
    | true => evalK F.toCRing (F.sub x (maxF F b.lo c.lo))
        (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
          (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p))
    | false => F.zero) =
    F.mul (match inB F b.lo b.hi x with
      | true => evalK F.toCRing (F.sub x b.lo) b.p
      | false => F.zero)
      (match inB F c.lo c.hi x with
      | true => evalK F.toCRing (F.sub x c.lo) c.p
      | false => F.zero)
  rw [inB_mul]
  cases inB F b.lo b.hi x with
  | false => exact (F.zero_mul _).symm
  | true =>
    cases inB F c.lo c.hi x with
    | false => exact (F.mul_zero _).symm
    | true =>
      show evalK F.toCRing (F.sub x (maxF F b.lo c.lo))
          (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
            (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p)) =
        F.mul (evalK F.toCRing (F.sub x b.lo) b.p) (evalK F.toCRing (F.sub x c.lo) c.p)
      rw [eval_mulK, eval_shiftK, eval_shiftK]
      have e1 : F.add (F.sub x (maxF F b.lo c.lo)) (F.sub (maxF F b.lo c.lo) b.lo) = F.sub x b.lo :=
        (Core.RingNF.ring_eq F.toCRing [x, maxF F b.lo c.lo, b.lo] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
      have e2 : F.add (F.sub x (maxF F b.lo c.lo)) (F.sub (maxF F b.lo c.lo) c.lo) = F.sub x c.lo :=
        (Core.RingNF.ring_eq F.toCRing [x, maxF F b.lo c.lo, c.lo] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
      rw [e1, e2]

theorem eval_app {α : Type} (F : OField α) (x : α) : ∀ (l m : List (Bump α)),
    evalPW F (app l m) x = F.add (evalPW F l x) (evalPW F m x)
  | [], _ => (F.zero_add _).symm
  | b :: bs, m => by
    show F.add (evalB F b x) (evalPW F (app bs m) x) =
      F.add (F.add (evalB F b x) (evalPW F bs x)) (evalPW F m x)
    rw [eval_app F x bs m, F.add_assoc]

theorem eval_mulRow {α : Type} (F : OField α) (b : Bump α) (x : α) : ∀ (m : List (Bump α)),
    evalPW F (mulRow F b m) x = F.mul (evalB F b x) (evalPW F m x)
  | [] => (F.mul_zero _).symm
  | c :: cs => by
    show F.add (evalB F (mulB F b c) x) (evalPW F (mulRow F b cs) x) =
      F.mul (evalB F b x) (F.add (evalB F c x) (evalPW F cs x))
    rw [eval_mulB, eval_mulRow F b x cs, F.left_distrib]

/-- The product list has the product of the values, at every point. -/
theorem eval_mulPW {α : Type} (F : OField α) (x : α) : ∀ (l m : List (Bump α)),
    evalPW F (mulPW F l m) x = F.mul (evalPW F l x) (evalPW F m x)
  | [], _ => (F.zero_mul _).symm
  | b :: bs, m => by
    show evalPW F (app (mulRow F b m) (mulPW F bs m)) x =
      F.mul (F.add (evalB F b x) (evalPW F bs x)) (evalPW F m x)
    rw [eval_app, eval_mulRow, eval_mulPW F x bs m, F.right_distrib]

theorem leB_sub {α : Type} (F : OField α) (a b t : α) : F.leB (F.sub a t) (F.sub b t) = F.leB a b :=
  bool_ext
    (fun h => F.le_leB a b (by
      have u := F.add_le_add_left t (F.leB_le _ _ h)
      have e1 : F.add t (F.sub a t) = a := (Core.RingNF.ring_eq F.toCRing [t, a] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
      have e2 : F.add t (F.sub b t) = b := (Core.RingNF.ring_eq F.toCRing [t, b] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
      rw [e1, e2] at u
      exact u))
    (fun h => F.le_leB _ _ (by
      have u := F.add_le_add_left (F.neg t) (F.leB_le _ _ h)
      rw [F.add_comm (F.neg t) a, F.add_comm (F.neg t) b] at u
      exact u))

theorem inB_shift {α : Type} (F : OField α) (lo hi t x : α) :
    inB F (F.sub lo t) (F.sub hi t) x = inB F lo hi (F.add x t) := by
  have e : x = F.sub (F.add x t) t := (Core.RingNF.ring_eq F.toCRing [x, t] (E.v 0) (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (by decide +kernel))
  have a1 : F.leB (F.sub lo t) x = F.leB lo (F.add x t) := by
    have u := leB_sub F lo (F.add x t) t
    rw [← e] at u
    exact u
  have a2 : F.leB (F.sub hi t) x = F.leB hi (F.add x t) := by
    have u := leB_sub F hi (F.add x t) t
    rw [← e] at u
    exact u
  unfold inB
  rw [a1, a2]

theorem eval_shiftB {α : Type} (F : OField α) (t : α) (b : Bump α) (x : α) :
    evalB F (shiftB F t b) x = evalB F b (F.add x t) := by
  show (match inB F (F.sub b.lo t) (F.sub b.hi t) x with
    | true => evalK F.toCRing (F.sub x (F.sub b.lo t)) b.p
    | false => F.zero) =
    (match inB F b.lo b.hi (F.add x t) with
    | true => evalK F.toCRing (F.sub (F.add x t) b.lo) b.p
    | false => F.zero)
  rw [inB_shift]
  have e : F.sub x (F.sub b.lo t) = F.sub (F.add x t) b.lo :=
    (Core.RingNF.ring_eq F.toCRing [x, b.lo, t] (E.s (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.a (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel))
  rw [e]

/-- The moved list is the function `x ↦ f(x + t)`. -/
theorem eval_shiftPW {α : Type} (F : OField α) (t x : α) : ∀ (l : List (Bump α)),
    evalPW F (shiftPW F t l) x = evalPW F l (F.add x t)
  | [] => rfl
  | b :: bs => by
    show F.add (evalB F (shiftB F t b) x) (evalPW F (shiftPW F t bs) x) =
      F.add (evalB F b (F.add x t)) (evalPW F bs (F.add x t))
    rw [eval_shiftB, eval_shiftPW F t x bs]

theorem integ_app {α : Type} (F : OField α) : ∀ (l m : List (Bump α)),
    integ F (app l m) = F.add (integ F l) (integ F m)
  | [], _ => (F.zero_add _).symm
  | b :: bs, m => by
    show F.add (integB F b) (integ F (app bs m)) = F.add (F.add (integB F b) (integ F bs)) (integ F m)
    rw [integ_app F bs m, F.add_assoc]

/-! ## 3. Lengths of products -/

theorem len_mulK_le {α : Type} (R : CRing α) : ∀ (a b : List α),
    (mulK R a b).length ≤ a.length + b.length
  | [], _ => Nat.zero_le _
  | a :: as, b => by
    show (addK R (scaleK R a b) (R.zero :: mulK R as b)).length ≤ (as.length + 1) + b.length
    apply len_addK_le
    · rw [len_scaleK]
      exact Nat.le_add_left _ _
    · show (mulK R as b).length + 1 ≤ (as.length + 1) + b.length
      have e : (as.length + 1) + b.length = (as.length + b.length) + 1 :=
        (Core.RingNF.semi_eq natCSemi [as.length, b.length] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (by decide +kernel))
      rw [e]
      exact Nat.succ_le_succ (len_mulK_le R as b)

theorem len_prod_shift {α : Type} (R : CRing α) (s u : α) (P Qp : List α) :
    (mulK R (shiftK R s P) (shiftK R u Qp)).length ≤ P.length + Qp.length := by
  have t := len_mulK_le R (shiftK R s P) (shiftK R u Qp)
  rw [len_shiftK, len_shiftK] at t
  exact t

/-! ## 4. Integrals of a product around two centres; cutting a piece -/

/-- The integral from 0 to `b` of `P(u + s) Q(u + s + δ)` is the increment from `s` to `b + s`
    of the antiderivative of `P(u) Q(u + δ)`. -/
theorem recenter {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (P Qp : List α)
    (hlen : P.length + Qp.length ≤ D + 1) (s δ b : α) :
    evalK F.toCRing b (antiK F (mulK F.toCRing (shiftK F.toCRing s P)
        (shiftK F.toCRing (F.add s δ) Qp))) =
      F.sub (evalK F.toCRing (F.add b s) (antiK F (mulK F.toCRing P (shiftK F.toCRing δ Qp))))
        (evalK F.toCRing s (antiK F (mulK F.toCRing P (shiftK F.toCRing δ Qp)))) := by
  rw [integral_values_zero F D Q _ (Nat.le_trans (len_prod_shift F.toCRing _ _ P Qp) hlen) b,
    integral_values F D Q _ (Nat.le_trans (by
      have t := len_mulK_le F.toCRing P (shiftK F.toCRing δ Qp)
      rw [len_shiftK] at t
      exact t) hlen) s (F.add b s)]
  have e : F.sub (F.add b s) s = b := (Core.RingNF.ring_eq F.toCRing [b, s] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
  rw [e]
  have eq : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul b x)
        (mulK F.toCRing (shiftK F.toCRing s P) (shiftK F.toCRing (F.add s δ) Qp))) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add s (F.mul b x))
        (mulK F.toCRing P (shiftK F.toCRing δ Qp))) :=
    quad_congr F.toCRing (fun x => by
      rw [eval_mulK, eval_mulK, eval_shiftK, eval_shiftK, eval_shiftK]
      have e1 : F.add (F.mul b x) s = F.add s (F.mul b x) := F.add_comm _ _
      have e2 : F.add (F.mul b x) (F.add s δ) = F.add (F.add s (F.mul b x)) δ :=
        (Core.RingNF.ring_eq F.toCRing [F.mul b x, s, δ] (E.a (E.v 0) (E.a (E.v 1) (E.v 2))) (E.a (E.a (E.v 1) (E.v 0)) (E.v 2)) (by decide +kernel))
      rw [e1, e2]) Q.pts
  rw [eq]

/-- Moving the centre of one polynomial: `∫_0^b p(u + s) du = ∫_s^(b+s) p`. -/
theorem integral_shift {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (p : List α)
    (hlen : p.length ≤ D + 1) (s b : α) :
    evalK F.toCRing b (antiK F (shiftK F.toCRing s p)) =
      F.sub (evalK F.toCRing (F.add b s) (antiK F p)) (evalK F.toCRing s (antiK F p)) := by
  rw [integral_values_zero F D Q _ (by rw [len_shiftK]; exact hlen) b,
    integral_values F D Q p hlen s (F.add b s)]
  have e : F.sub (F.add b s) s = b := (Core.RingNF.ring_eq F.toCRing [b, s] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
  rw [e]
  have eq : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul b x) (shiftK F.toCRing s p)) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add s (F.mul b x)) p) :=
    quad_congr F.toCRing (fun x => by
      rw [eval_shiftK, F.add_comm]) Q.pts
  rw [eq]

/-- A piece cut at an interior point: the two integrals add up to the integral of the piece. -/
theorem integB_split {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (lo mid hi : α) (p : List α)
    (hlen : p.length ≤ D + 1) (h1 : Lt F lo mid) (h2 : Lt F mid hi) :
    integB F ⟨lo, hi, p⟩ =
      F.add (integB F ⟨lo, mid, p⟩) (integB F ⟨mid, hi, shiftK F.toCRing (F.sub mid lo) p⟩) := by
  have h3 : Lt F lo hi := lt_of_lt_of_le F h1 (lt_le F h2)
  show (match F.leB hi lo with
    | true => F.zero
    | false => evalK F.toCRing (F.sub hi lo) (antiK F p)) =
    F.add (match F.leB mid lo with
      | true => F.zero
      | false => evalK F.toCRing (F.sub mid lo) (antiK F p))
      (match F.leB hi mid with
      | true => F.zero
      | false => evalK F.toCRing (F.sub hi mid) (antiK F (shiftK F.toCRing (F.sub mid lo) p)))
  rw [leB_false_of_lt F h3, leB_false_of_lt F h1, leB_false_of_lt F h2]
  show evalK F.toCRing (F.sub hi lo) (antiK F p) =
    F.add (evalK F.toCRing (F.sub mid lo) (antiK F p))
      (evalK F.toCRing (F.sub hi mid) (antiK F (shiftK F.toCRing (F.sub mid lo) p)))
  rw [integral_shift F D Q p hlen]
  have e : F.add (F.sub hi mid) (F.sub mid lo) = F.sub hi lo :=
    (Core.RingNF.ring_eq F.toCRing [hi, mid, lo] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  rw [e]
  exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub hi lo) (antiK F p), evalK F.toCRing (F.sub mid lo) (antiK F p)] (E.v 0) (E.a (E.v 1) (E.s (E.v 0) (E.v 1))) (by decide +kernel))

/-! ## 5. Finite sums over lists -/

def sumL {α β : Type} (R : CRing α) : List β → (β → α) → α
  | [] => fun _ => R.zero
  | x :: xs => fun f => R.add (f x) (sumL R xs f)

/-- A property of every entry of a list. -/
def All {β : Type} (P : β → Prop) : List β → Prop
  | [] => True
  | x :: xs => P x ∧ All P xs

theorem All_mono {β : Type} {P Qp : β → Prop} (h : ∀ x, P x → Qp x) : ∀ l, All P l → All Qp l
  | [], _ => True.intro
  | x :: xs, hl => ⟨h x hl.1, All_mono h xs hl.2⟩

theorem sumL_congr {α β : Type} (R : CRing α) {f g : β → α} :
    ∀ l, All (fun x => f x = g x) l → sumL R l f = sumL R l g
  | [], _ => rfl
  | x :: xs, h => by
    show R.add (f x) (sumL R xs f) = R.add (g x) (sumL R xs g)
    rw [h.1, sumL_congr R xs h.2]

theorem sumL_congr_all {α β : Type} (R : CRing α) {f g : β → α} (h : ∀ x, f x = g x) :
    ∀ l, sumL R l f = sumL R l g
  | [] => rfl
  | x :: xs => by
    show R.add (f x) (sumL R xs f) = R.add (g x) (sumL R xs g)
    rw [h x, sumL_congr_all R h xs]

theorem sumL_add {α β : Type} (R : CRing α) (f g : β → α) :
    ∀ l, sumL R l (fun x => R.add (f x) (g x)) = R.add (sumL R l f) (sumL R l g)
  | [] => (R.zero_add _).symm
  | x :: xs => by
    show R.add (R.add (f x) (g x)) (sumL R xs (fun x => R.add (f x) (g x))) =
      R.add (R.add (f x) (sumL R xs f)) (R.add (g x) (sumL R xs g))
    rw [sumL_add R f g xs]
    exact add4R R _ _ _ _

theorem sumL_smul {α β : Type} (R : CRing α) (c : α) (f : β → α) :
    ∀ l, sumL R l (fun x => R.mul c (f x)) = R.mul c (sumL R l f)
  | [] => (R.mul_zero _).symm
  | x :: xs => by
    show R.add (R.mul c (f x)) (sumL R xs (fun x => R.mul c (f x))) = R.mul c (R.add (f x) (sumL R xs f))
    rw [sumL_smul R c f xs, R.left_distrib]

theorem sumL_zero {α β : Type} (R : CRing α) : ∀ l : List β, sumL R l (fun _ => R.zero) = R.zero
  | [] => rfl
  | _ :: xs => by
    show R.add R.zero (sumL R xs (fun _ => R.zero)) = R.zero
    rw [sumL_zero R xs, R.zero_add]

theorem sumL_sub {α β : Type} (R : CRing α) (f g : β → α) (l : List β) :
    sumL R l (fun x => R.sub (f x) (g x)) = R.sub (sumL R l f) (sumL R l g) := by
  show sumL R l (fun x => R.add (f x) (R.neg (g x))) = R.add (sumL R l f) (R.neg (sumL R l g))
  rw [sumL_add R f (fun x => R.neg (g x))]
  have e : sumL R l (fun x => R.neg (g x)) = R.neg (sumL R l g) := by
    have e1 : sumL R l (fun x => R.neg (g x)) = sumL R l (fun x => R.mul (R.neg R.one) (g x)) :=
      sumL_congr_all R (fun x => (Core.RingNF.ring_eq R [g x] (E.g (E.v 0)) (E.m (E.g E.o) (E.v 0)) (by decide +kernel))) l
    rw [e1, sumL_smul]
    exact (Core.RingNF.ring_eq R [sumL R l g] (E.m (E.g E.o) (E.v 0)) (E.g (E.v 0)) (by decide +kernel))
  rw [e]

/-- A sum of weighted sums is the weighted sum of the sums. -/
theorem sumL_quad {α β : Type} (R : CRing α) (pts : List (α × α)) (f : β → α → α) :
    ∀ l : List β, sumL R l (fun j => quad R pts (f j)) = quad R pts (fun x => sumL R l (fun j => f j x))
  | [] => (quad_zero R pts).symm
  | j :: js => by
    show R.add (quad R pts (f j)) (sumL R js (fun j => quad R pts (f j))) =
      quad R pts (fun x => R.add (f j x) (sumL R js (fun j => f j x)))
    rw [sumL_quad R pts f js, quad_add R (f j) (fun x => sumL R js (fun j => f j x))]

theorem sumL_swap {α β γ : Type} (R : CRing α) (f : β → γ → α) (m : List γ) :
    ∀ l : List β, sumL R l (fun a => sumL R m (fun b => f a b)) =
      sumL R m (fun b => sumL R l (fun a => f a b))
  | [] => (sumL_zero R m).symm
  | a :: as => by
    show R.add (sumL R m (fun b => f a b)) (sumL R as (fun a => sumL R m (fun b => f a b))) =
      sumL R m (fun b => R.add (f a b) (sumL R as (fun a => f a b)))
    rw [sumL_swap R f m as, sumL_add R (fun b => f a b) (fun b => sumL R as (fun a => f a b))]

theorem integ_mulRow {α : Type} (F : OField α) (b : Bump α) : ∀ (m : List (Bump α)),
    integ F (mulRow F b m) = sumL F.toCRing m (fun c => integB F (mulB F b c))
  | [] => rfl
  | c :: cs => by
    show F.add (integB F (mulB F b c)) (integ F (mulRow F b cs)) =
      F.add (integB F (mulB F b c)) (sumL F.toCRing cs (fun c => integB F (mulB F b c)))
    rw [integ_mulRow F b cs]

theorem integ_mulPW {α : Type} (F : OField α) (m : List (Bump α)) : ∀ (l : List (Bump α)),
    integ F (mulPW F l m) =
      sumL F.toCRing l (fun b => sumL F.toCRing m (fun c => integB F (mulB F b c)))
  | [] => rfl
  | b :: bs => by
    show integ F (app (mulRow F b m) (mulPW F bs m)) =
      F.add (sumL F.toCRing m (fun c => integB F (mulB F b c)))
        (sumL F.toCRing bs (fun b => sumL F.toCRing m (fun c => integB F (mulB F b c))))
    rw [integ_app, integ_mulRow, integ_mulPW F m bs]

theorem sumL_shiftPW {α : Type} (F : OField α) (t : α) (f : Bump α → α) : ∀ (l : List (Bump α)),
    sumL F.toCRing (shiftPW F t l) f = sumL F.toCRing l (fun b => f (shiftB F t b))
  | [] => rfl
  | b :: bs => by
    show F.add (f (shiftB F t b)) (sumL F.toCRing (shiftPW F t bs) f) =
      F.add (f (shiftB F t b)) (sumL F.toCRing bs (fun b => f (shiftB F t b)))
    rw [sumL_shiftPW F t f bs]

/-! ## 6. Functions given by their jumps, and the closed form of a correlation -/

/-- The pieces of `Σ_(σ_i ≤ x) P_i(x - σ_i)` up to the common far end `L`. -/
def fwd {α : Type} (L : α) : List (α × List α) → List (Bump α)
  | [] => []
  | j :: js => ⟨j.1, L, j.2⟩ :: fwd L js

/-- `∫_0^z P(u) Q(u - z) du`. -/
def corrK {α : Type} (F : OField α) (P Qp : List α) (z : α) : α :=
  evalK F.toCRing z (antiK F (mulK F.toCRing P (shiftK F.toCRing (F.neg z) Qp)))

theorem sumL_fwd {α : Type} (F : OField α) (L : α) (f : Bump α → α) : ∀ (l : List (α × List α)),
    sumL F.toCRing (fwd L l) f = sumL F.toCRing l (fun j => f ⟨j.1, L, j.2⟩)
  | [] => rfl
  | j :: js => by
    show F.add (f ⟨j.1, L, j.2⟩) (sumL F.toCRing (fwd L js) f) =
      F.add (f ⟨j.1, L, j.2⟩) (sumL F.toCRing js (fun j => f ⟨j.1, L, j.2⟩))
    rw [sumL_fwd F L f js]

/-- One pair of jumps: the integral of the product piece, from the later of the two starts to the
    common end `M`, is the antiderivative around the first start at `M` minus the overlap term. -/
theorem pair_integral {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (σ τ M : α) (P Qp : List α)
    (hlen : P.length + Qp.length ≤ D + 1) (hM : Lt F (maxF F σ τ) M) :
    integB F ⟨maxF F σ τ, M, mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F σ τ) σ) P)
        (shiftK F.toCRing (F.sub (maxF F σ τ) τ) Qp)⟩ =
      F.sub (evalK F.toCRing (F.sub M σ) (antiK F (mulK F.toCRing P (shiftK F.toCRing (F.sub σ τ) Qp))))
        (match F.leB σ τ with
         | true => corrK F P Qp (F.sub τ σ)
         | false => F.zero) := by
  show (match F.leB M (maxF F σ τ) with
    | true => F.zero
    | false => evalK F.toCRing (F.sub M (maxF F σ τ)) (antiK F (mulK F.toCRing
        (shiftK F.toCRing (F.sub (maxF F σ τ) σ) P) (shiftK F.toCRing (F.sub (maxF F σ τ) τ) Qp)))) = _
  rw [leB_false_of_lt F hM]
  show evalK F.toCRing (F.sub M (maxF F σ τ)) (antiK F (mulK F.toCRing
      (shiftK F.toCRing (F.sub (maxF F σ τ) σ) P) (shiftK F.toCRing (F.sub (maxF F σ τ) τ) Qp))) = _
  have e1 : F.sub (maxF F σ τ) τ = F.add (F.sub (maxF F σ τ) σ) (F.sub σ τ) :=
    (Core.RingNF.ring_eq F.toCRing [maxF F σ τ, σ, τ] (E.s (E.v 0) (E.v 2)) (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (by decide +kernel))
  rw [e1, recenter F D Q P Qp hlen]
  have e2 : F.add (F.sub M (maxF F σ τ)) (F.sub (maxF F σ τ) σ) = F.sub M σ :=
    (Core.RingNF.ring_eq F.toCRing [M, maxF F σ τ, σ] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  rw [e2]
  cases hb : F.leB σ τ with
  | true =>
    rw [maxF_le_case F hb]
    show F.sub _ (evalK F.toCRing (F.sub τ σ) (antiK F (mulK F.toCRing P (shiftK F.toCRing (F.sub σ τ) Qp)))) =
      F.sub _ (evalK F.toCRing (F.sub τ σ) (antiK F (mulK F.toCRing P
        (shiftK F.toCRing (F.neg (F.sub τ σ)) Qp))))
    rw [neg_sub]
  | false =>
    rw [maxF_gt_case F hb, F.sub_self, eval_antiK_zero]

/-- The closed form of a correlation of two functions given by their jumps. `M` is the common end
    of the product pieces, `min(L, L - t)`; the jumps of the second function add up to zero. -/
theorem jump_corr {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (L t : α) (n1 n2 : Nat)
    (hn : n1 + n2 ≤ D + 1) (B : List (α × List α))
    (hB : All (fun j => Lt F (F.sub j.1 t) (minF F L (F.sub L t)) ∧ j.2.length ≤ n2) B)
    (hz : ∀ y, sumL F.toCRing B (fun j => evalK F.toCRing (F.sub y j.1) j.2) = F.zero) :
    ∀ (A : List (α × List α)),
      All (fun i => Lt F i.1 (minF F L (F.sub L t)) ∧ i.2.length ≤ n1) A →
      integ F (mulPW F (fwd L A) (shiftPW F t (fwd L B))) =
        F.neg (sumL F.toCRing A (fun i => sumL F.toCRing B (fun j =>
          match F.leB i.1 (F.sub j.1 t) with
          | true => corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1)
          | false => F.zero)))
  | [], _ => (neg_zero F.toCRing).symm
  | i :: A, hA => by
    have ih := jump_corr F D Q L t n1 n2 hn B hB hz A hA.2
    show integ F (app (mulRow F ⟨i.1, L, i.2⟩ (shiftPW F t (fwd L B)))
        (mulPW F (fwd L A) (shiftPW F t (fwd L B)))) =
      F.neg (F.add (sumL F.toCRing B (fun j =>
          match F.leB i.1 (F.sub j.1 t) with
          | true => corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1)
          | false => F.zero))
        (sumL F.toCRing A (fun i => sumL F.toCRing B (fun j =>
          match F.leB i.1 (F.sub j.1 t) with
          | true => corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1)
          | false => F.zero))))
    rw [integ_app, ih, integ_mulRow, sumL_shiftPW, sumL_fwd]
    have hlen : ∀ j : α × List α, j.2.length ≤ n2 → i.2.length + j.2.length ≤ D + 1 := fun j hj =>
      Nat.le_trans (Nat.add_le_add hA.1.2 hj) hn
    -- every pair: antiderivative at the common end minus the overlap term
    have row : sumL F.toCRing B (fun j => integB F (mulB F ⟨i.1, L, i.2⟩ (shiftB F t ⟨j.1, L, j.2⟩))) =
        sumL F.toCRing B (fun j => F.sub
          (evalK F.toCRing (F.sub (minF F L (F.sub L t)) i.1)
            (antiK F (mulK F.toCRing i.2 (shiftK F.toCRing (F.sub i.1 (F.sub j.1 t)) j.2))))
          (match F.leB i.1 (F.sub j.1 t) with
           | true => corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1)
           | false => F.zero)) :=
      sumL_congr F.toCRing B (All_mono (fun j hj =>
        pair_integral F D Q i.1 (F.sub j.1 t) (minF F L (F.sub L t)) i.2 j.2 (hlen j hj.2)
          (maxF_lt F hA.1.1 hj.1)) B hB)
    rw [row, sumL_sub]
    -- the antiderivatives at the common end add up to zero
    have zs : sumL F.toCRing B (fun j => evalK F.toCRing (F.sub (minF F L (F.sub L t)) i.1)
        (antiK F (mulK F.toCRing i.2 (shiftK F.toCRing (F.sub i.1 (F.sub j.1 t)) j.2)))) = F.zero := by
      have s1 : sumL F.toCRing B (fun j => evalK F.toCRing (F.sub (minF F L (F.sub L t)) i.1)
            (antiK F (mulK F.toCRing i.2 (shiftK F.toCRing (F.sub i.1 (F.sub j.1 t)) j.2)))) =
          sumL F.toCRing B (fun j => F.mul (F.sub (minF F L (F.sub L t)) i.1)
            (quad F.toCRing Q.pts (fun x => F.mul
              (evalK F.toCRing (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.2)
              (evalK F.toCRing (F.sub (F.add (F.add (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.1) t) j.1)
                j.2)))) :=
        sumL_congr F.toCRing B (All_mono (fun j hj => by
          rw [integral_values_zero F D Q _ (Nat.le_trans (by
            have u := len_mulK_le F.toCRing i.2 (shiftK F.toCRing (F.sub i.1 (F.sub j.1 t)) j.2)
            rw [len_shiftK] at u
            exact u) (hlen j hj.2))]
          have eq : quad F.toCRing Q.pts (fun x =>
                evalK F.toCRing (F.mul (F.sub (minF F L (F.sub L t)) i.1) x)
                  (mulK F.toCRing i.2 (shiftK F.toCRing (F.sub i.1 (F.sub j.1 t)) j.2))) =
              quad F.toCRing Q.pts (fun x => F.mul
                (evalK F.toCRing (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.2)
                (evalK F.toCRing (F.sub (F.add (F.add (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.1) t) j.1)
                  j.2)) :=
            quad_congr F.toCRing (fun x => by
              rw [eval_mulK, eval_shiftK]
              have e : F.add (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) (F.sub i.1 (F.sub j.1 t)) =
                  F.sub (F.add (F.add (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.1) t) j.1 :=
                (Core.RingNF.ring_eq F.toCRing [F.mul (F.sub (minF F L (F.sub L t)) i.1) x, i.1, j.1, t] (E.a (E.v 0) (E.s (E.v 1) (E.s (E.v 2) (E.v 3)))) (E.s (E.a (E.a (E.v 0) (E.v 1)) (E.v 3)) (E.v 2)) (by decide +kernel))
              rw [e]) Q.pts
          rw [eq]) B hB)
      rw [s1, sumL_smul, sumL_quad]
      have s2 : quad F.toCRing Q.pts (fun x => sumL F.toCRing B (fun j => F.mul
            (evalK F.toCRing (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.2)
            (evalK F.toCRing (F.sub (F.add (F.add (F.mul (F.sub (minF F L (F.sub L t)) i.1) x) i.1) t) j.1)
              j.2))) = quad F.toCRing Q.pts (fun _ => F.zero) :=
        quad_congr F.toCRing (fun x => by
          rw [sumL_smul, hz, F.mul_zero]) Q.pts
      rw [s2, quad_zero, F.mul_zero]
    rw [zs]
    exact (Core.RingNF.ring_eq F.toCRing [sumL F.toCRing B (fun j =>
        match F.leB i.1 (F.sub j.1 t) with
        | true => corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1)
        | false => F.zero), sumL F.toCRing A (fun i => sumL F.toCRing B (fun j =>
        match F.leB i.1 (F.sub j.1 t) with
        | true => corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1)
        | false => F.zero))] (E.a (E.s E.z (E.v 0)) (E.g (E.v 1))) (E.g (E.a (E.v 0) (E.v 1))) (by decide +kernel))

/-! ## 7. Products commute and move together -/

theorem integB_comm {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (b c : Bump α)
    (hlen : b.p.length + c.p.length ≤ D + 1) : integB F (mulB F b c) = integB F (mulB F c b) := by
  show (match F.leB (minF F b.hi c.hi) (maxF F b.lo c.lo) with
    | true => F.zero
    | false => evalK F.toCRing (F.sub (minF F b.hi c.hi) (maxF F b.lo c.lo))
        (antiK F (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
          (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p)))) =
    (match F.leB (minF F c.hi b.hi) (maxF F c.lo b.lo) with
    | true => F.zero
    | false => evalK F.toCRing (F.sub (minF F c.hi b.hi) (maxF F c.lo b.lo))
        (antiK F (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F c.lo b.lo) c.lo) c.p)
          (shiftK F.toCRing (F.sub (maxF F c.lo b.lo) b.lo) b.p))))
  rw [minF_comm F c.hi b.hi, maxF_comm F c.lo b.lo]
  cases F.leB (minF F b.hi c.hi) (maxF F b.lo c.lo) with
  | true => rfl
  | false =>
    show evalK F.toCRing (F.sub (minF F b.hi c.hi) (maxF F b.lo c.lo))
        (antiK F (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
          (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p))) =
      evalK F.toCRing (F.sub (minF F b.hi c.hi) (maxF F b.lo c.lo))
        (antiK F (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p)
          (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)))
    rw [integral_values_zero F D Q _ (Nat.le_trans (len_prod_shift F.toCRing _ _ b.p c.p) hlen),
      integral_values_zero F D Q _ (Nat.le_trans (len_prod_shift F.toCRing _ _ c.p b.p) (by
        rw [Nat.add_comm]
        exact hlen))]
    have eq : quad F.toCRing Q.pts (fun x =>
          evalK F.toCRing (F.mul (F.sub (minF F b.hi c.hi) (maxF F b.lo c.lo)) x)
            (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
              (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p))) =
        quad F.toCRing Q.pts (fun x =>
          evalK F.toCRing (F.mul (F.sub (minF F b.hi c.hi) (maxF F b.lo c.lo)) x)
            (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p)
              (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p))) :=
      quad_congr F.toCRing (fun x => by
        rw [eval_mulK, eval_mulK, F.mul_comm]) Q.pts
    rw [eq]

/-- The integral of a product does not depend on the order of the factors. -/
theorem integ_comm {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (n1 n2 : Nat)
    (hn : n1 + n2 ≤ D + 1) (l m : List (Bump α))
    (hl : All (fun b => b.p.length ≤ n1) l) (hm : All (fun c => c.p.length ≤ n2) m) :
    integ F (mulPW F l m) = integ F (mulPW F m l) := by
  rw [integ_mulPW, integ_mulPW, sumL_swap]
  exact sumL_congr F.toCRing m (All_mono (fun c hc =>
    sumL_congr F.toCRing l (All_mono (fun b hb =>
      integB_comm F D Q b c (Nat.le_trans (Nat.add_le_add hb hc) hn)) l hl)) m hm)

theorem maxF_sub {α : Type} (F : OField α) (a b t : α) :
    maxF F (F.sub a t) (F.sub b t) = F.sub (maxF F a b) t := by
  unfold maxF
  rw [leB_sub]
  cases F.leB a b with
  | true => rfl
  | false => rfl

theorem minF_sub {α : Type} (F : OField α) (a b t : α) :
    minF F (F.sub a t) (F.sub b t) = F.sub (minF F a b) t := by
  unfold minF
  rw [leB_sub]
  cases F.leB a b with
  | true => rfl
  | false => rfl

theorem integB_shift {α : Type} (F : OField α) (t : α) (b : Bump α) :
    integB F (shiftB F t b) = integB F b := by
  show (match F.leB (F.sub b.hi t) (F.sub b.lo t) with
    | true => F.zero
    | false => evalK F.toCRing (F.sub (F.sub b.hi t) (F.sub b.lo t)) (antiK F b.p)) =
    (match F.leB b.hi b.lo with
    | true => F.zero
    | false => evalK F.toCRing (F.sub b.hi b.lo) (antiK F b.p))
  have e : F.sub (F.sub b.hi t) (F.sub b.lo t) = F.sub b.hi b.lo :=
    (Core.RingNF.ring_eq F.toCRing [b.hi, b.lo, t] (E.s (E.s (E.v 0) (E.v 2)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 1)) (by decide +kernel))
  rw [leB_sub, e]

theorem mulB_shift {α : Type} (F : OField α) (t : α) (b c : Bump α) :
    mulB F (shiftB F t b) (shiftB F t c) = shiftB F t (mulB F b c) := by
  show Bump.mk (maxF F (F.sub b.lo t) (F.sub c.lo t)) (minF F (F.sub b.hi t) (F.sub c.hi t))
      (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F (F.sub b.lo t) (F.sub c.lo t)) (F.sub b.lo t)) b.p)
        (shiftK F.toCRing (F.sub (maxF F (F.sub b.lo t) (F.sub c.lo t)) (F.sub c.lo t)) c.p)) =
    Bump.mk (F.sub (maxF F b.lo c.lo) t) (F.sub (minF F b.hi c.hi) t)
      (mulK F.toCRing (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) b.lo) b.p)
        (shiftK F.toCRing (F.sub (maxF F b.lo c.lo) c.lo) c.p))
  have e1 : F.sub (F.sub (maxF F b.lo c.lo) t) (F.sub b.lo t) = F.sub (maxF F b.lo c.lo) b.lo :=
    (Core.RingNF.ring_eq F.toCRing [maxF F b.lo c.lo, b.lo, t] (E.s (E.s (E.v 0) (E.v 2)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 1)) (by decide +kernel))
  have e2 : F.sub (F.sub (maxF F b.lo c.lo) t) (F.sub c.lo t) = F.sub (maxF F b.lo c.lo) c.lo :=
    (Core.RingNF.ring_eq F.toCRing [maxF F b.lo c.lo, c.lo, t] (E.s (E.s (E.v 0) (E.v 2)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 1)) (by decide +kernel))
  rw [maxF_sub, minF_sub, e1, e2]

/-- Moving both factors by the same amount does not change the integral of the product. -/
theorem integ_shift_both {α : Type} (F : OField α) (t : α) (l m : List (Bump α)) :
    integ F (mulPW F (shiftPW F t l) (shiftPW F t m)) = integ F (mulPW F l m) := by
  rw [integ_mulPW, integ_mulPW, sumL_shiftPW]
  exact sumL_congr_all F.toCRing (fun b => by
    rw [sumL_shiftPW]
    exact sumL_congr_all F.toCRing (fun c => by
      rw [mulB_shift, integB_shift]) m) l

theorem shiftPW_back {α : Type} (F : OField α) (t : α) : ∀ (l : List (Bump α)),
    shiftPW F t (shiftPW F (F.neg t) l) = l
  | [] => rfl
  | b :: bs => by
    show Bump.mk (F.sub (F.sub b.lo (F.neg t)) t) (F.sub (F.sub b.hi (F.neg t)) t) b.p ::
      shiftPW F t (shiftPW F (F.neg t) bs) = b :: bs
    have e1 : F.sub (F.sub b.lo (F.neg t)) t = b.lo := (Core.RingNF.ring_eq F.toCRing [b.lo, t] (E.s (E.s (E.v 0) (E.g (E.v 1))) (E.v 1)) (E.v 0) (by decide +kernel))
    have e2 : F.sub (F.sub b.hi (F.neg t)) t = b.hi := (Core.RingNF.ring_eq F.toCRing [b.hi, t] (E.s (E.s (E.v 0) (E.g (E.v 1))) (E.v 1)) (E.v 0) (by decide +kernel))
    rw [e1, e2, shiftPW_back F t bs]

theorem All_shiftPW {α : Type} (F : OField α) (t : α) (n : Nat) : ∀ (l : List (Bump α)),
    All (fun b => b.p.length ≤ n) l → All (fun b => b.p.length ≤ n) (shiftPW F t l)
  | [], _ => True.intro
  | _ :: bs, h => ⟨h.1, All_shiftPW F t n bs h.2⟩

/-- A correlation at the lag `-t` is the correlation at `t` with the factors exchanged. -/
theorem integ_reflect {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (n1 n2 : Nat)
    (hn : n1 + n2 ≤ D + 1) (t : α) (l m : List (Bump α))
    (hl : All (fun b => b.p.length ≤ n1) l) (hm : All (fun c => c.p.length ≤ n2) m) :
    integ F (mulPW F l (shiftPW F (F.neg t) m)) = integ F (mulPW F m (shiftPW F t l)) := by
  rw [← integ_shift_both F t l (shiftPW F (F.neg t) m), shiftPW_back,
    integ_comm F D Q n1 n2 hn (shiftPW F t l) m (All_shiftPW F t n1 l hl) hm]

end Core.Piecewise

-- [trism-project] module Core.Kernel

/-!
# Core.Kernel — L0 the overlap integral of two polynomials as a polynomial

For polynomials `P = Σ p_k u^k` and `Q = Σ q_l u^l`,

    ∫_0^z P(u) Q(u - z) du = Σ_(k,l) p_k q_l (-1)^l k! l! / (k + l + 1)! z^(k+l+1) .

In the coordinates `k! p_k` (derivatives at zero) the right side is one ordinary product of
lists: with `A_k = k! p_k` and `B_l = (-1)^l l! q_l`, coefficient `m + 1` is
`(A B)_m / (m + 1)!`. The module proves this from the moments of `x^k (1 - x)^l`, by linearity
in `P` and `Q`, and computes the first two derivatives of the resulting list when `P` or `Q` is
an antiderivative.
-/

namespace Core.Kernel

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.AcorrCert

/-! ## 1. Alternating signs -/

/-- Signs `+, -, +, ...` when started with `false`: the list of `Q(-u)`. -/
def altK {α : Type} (R : CRing α) : List α → Bool → List α
  | [] => fun _ => []
  | a :: as => fun ng =>
    (match ng with
     | false => a
     | true => R.neg a) :: altK R as (!ng)

theorem len_altK {α : Type} (R : CRing α) : ∀ (q : List α) (ng : Bool), (altK R q ng).length = q.length
  | [], _ => rfl
  | _ :: as, ng => congrArg (· + 1) (len_altK R as (!ng))

theorem eval_altK {α : Type} (R : CRing α) (y : α) : ∀ q : List α,
    evalK R y (altK R q false) = evalK R (R.neg y) q ∧
      evalK R y (altK R q true) = R.neg (evalK R (R.neg y) q)
  | [] => ⟨rfl, (neg_zero R).symm⟩
  | c :: cs => by
    have ih := eval_altK R y cs
    constructor
    · show R.add c (R.mul y (evalK R y (altK R cs true))) = R.add c (R.mul (R.neg y) (evalK R (R.neg y) cs))
      rw [ih.2]
      exact (Core.RingNF.ring_eq R [c, y, evalK R (R.neg y) cs] (E.a (E.v 0) (E.m (E.v 1) (E.g (E.v 2)))) (E.a (E.v 0) (E.m (E.g (E.v 1)) (E.v 2))) (by decide +kernel))
    · show R.add (R.neg c) (R.mul y (evalK R y (altK R cs false))) =
        R.neg (R.add c (R.mul (R.neg y) (evalK R (R.neg y) cs)))
      rw [ih.1]
      exact (Core.RingNF.ring_eq R [c, y, evalK R (R.neg y) cs] (E.a (E.g (E.v 0)) (E.m (E.v 1) (E.v 2))) (E.g (E.a (E.v 0) (E.m (E.g (E.v 1)) (E.v 2)))) (by decide +kernel))

theorem altK_neg {α : Type} (R : CRing α) : ∀ q : List α,
    altK R q true = negK R (altK R q false) ∧ negK R (altK R q true) = altK R q false
  | [] => ⟨rfl, rfl⟩
  | c :: cs => by
    have ih := altK_neg R cs
    constructor
    · show R.neg c :: altK R cs false = R.neg c :: negK R (altK R cs true)
      rw [ih.2]
    · show R.neg (R.neg c) :: negK R (altK R cs false) = c :: altK R cs true
      rw [neg_neg, ih.1]

/-! ## 2. Coordinates `k! p_k` -/

/-- Entry `j` times `(k + j)!`. -/
noncomputable def dpFrom {α : Type} (F : OField α) : Nat → List α → List α
  | _, [] => []
  | k, c :: cs => F.mul (natCast F.toOrderedRing (fact k)) c :: dpFrom F (k + 1) cs

/-- Entry `j` divided by `(k + j)!`. -/
noncomputable def undpFrom {α : Type} (F : OField α) : Nat → List α → List α
  | _, [] => []
  | k, c :: cs => F.mul c (F.inv (natCast F.toOrderedRing (fact k))) :: undpFrom F (k + 1) cs

theorem len_dpFrom {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat), (dpFrom F k p).length = p.length
  | [], _ => rfl
  | _ :: cs, k => congrArg (· + 1) (len_dpFrom F cs (k + 1))

theorem len_undpFrom {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat), (undpFrom F k p).length = p.length
  | [], _ => rfl
  | _ :: cs, k => congrArg (· + 1) (len_undpFrom F cs (k + 1))

theorem cast_fact_ne {α : Type} (F : OField α) : ∀ n : Nat,
    natCast F.toOrderedRing (fact n) = F.zero → False
  | 0 => cast_ne F 0
  | n + 1 => fun h => by
    have t : F.mul (natCast F.toOrderedRing (n + 1)) (natCast F.toOrderedRing (fact n)) = F.zero := by
      rw [← cast_mul]
      exact h
    exact cast_fact_ne F n (eq_zero_of_mul F (cast_ne F n) t)

theorem undp_dp {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat), undpFrom F k (dpFrom F k p) = p
  | [], _ => rfl
  | c :: cs, k => by
    show F.mul (F.mul (natCast F.toOrderedRing (fact k)) c) (F.inv (natCast F.toOrderedRing (fact k))) ::
      undpFrom F (k + 1) (dpFrom F (k + 1) cs) = c :: cs
    have e : F.mul (F.mul (natCast F.toOrderedRing (fact k)) c) (F.inv (natCast F.toOrderedRing (fact k))) =
        F.mul c (F.mul (natCast F.toOrderedRing (fact k)) (F.inv (natCast F.toOrderedRing (fact k)))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (fact k), c, F.inv (natCast F.toOrderedRing (fact k))] (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e, F.mul_inv _ (cast_fact_ne F k), F.mul_one, undp_dp F cs (k + 1)]

theorem undp_addK {α : Type} (F : OField α) : ∀ (a b : List α) (k : Nat),
    undpFrom F k (addK F.toCRing a b) = addK F.toCRing (undpFrom F k a) (undpFrom F k b)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, k => by
    show F.mul (F.add a b) (F.inv (natCast F.toOrderedRing (fact k))) ::
        undpFrom F (k + 1) (addK F.toCRing as bs) =
      F.add (F.mul a (F.inv (natCast F.toOrderedRing (fact k))))
          (F.mul b (F.inv (natCast F.toOrderedRing (fact k)))) ::
        addK F.toCRing (undpFrom F (k + 1) as) (undpFrom F (k + 1) bs)
    rw [undp_addK F as bs (k + 1), F.right_distrib]

theorem undp_scaleK {α : Type} (F : OField α) (c : α) : ∀ (a : List α) (k : Nat),
    undpFrom F k (scaleK F.toCRing c a) = scaleK F.toCRing c (undpFrom F k a)
  | [], _ => rfl
  | a :: as, k => by
    show F.mul (F.mul c a) (F.inv (natCast F.toOrderedRing (fact k))) ::
        undpFrom F (k + 1) (scaleK F.toCRing c as) =
      F.mul c (F.mul a (F.inv (natCast F.toOrderedRing (fact k)))) ::
        scaleK F.toCRing c (undpFrom F (k + 1) as)
    rw [undp_scaleK F c as (k + 1), F.mul_assoc]

theorem undp_negK {α : Type} (F : OField α) : ∀ (a : List α) (k : Nat),
    undpFrom F k (negK F.toCRing a) = negK F.toCRing (undpFrom F k a)
  | [], _ => rfl
  | a :: as, k => by
    show F.mul (F.neg a) (F.inv (natCast F.toOrderedRing (fact k))) ::
        undpFrom F (k + 1) (negK F.toCRing as) =
      F.neg (F.mul a (F.inv (natCast F.toOrderedRing (fact k)))) ::
        negK F.toCRing (undpFrom F (k + 1) as)
    rw [undp_negK F as (k + 1), F.neg_mul]

theorem dp_negK {α : Type} (F : OField α) : ∀ (a : List α) (k : Nat),
    dpFrom F k (negK F.toCRing a) = negK F.toCRing (dpFrom F k a)
  | [], _ => rfl
  | a :: as, k => by
    show F.mul (natCast F.toOrderedRing (fact k)) (F.neg a) :: dpFrom F (k + 1) (negK F.toCRing as) =
      F.neg (F.mul (natCast F.toOrderedRing (fact k)) a) :: negK F.toCRing (dpFrom F (k + 1) as)
    rw [dp_negK F as (k + 1), F.mul_neg]

/-- The coordinates of an antiderivative are those of the list, moved up by one. -/
theorem dp_anti {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat),
    dpFrom F (k + 1) (antiFrom F (k + 1) p) = dpFrom F k p
  | [], _ => rfl
  | c :: cs, k => by
    show F.mul (natCast F.toOrderedRing ((k + 1) * fact k)) (F.mul (F.inv (natCast F.toOrderedRing (k + 1))) c) ::
        dpFrom F (k + 1 + 1) (antiFrom F (k + 1 + 1) cs) =
      F.mul (natCast F.toOrderedRing (fact k)) c :: dpFrom F (k + 1) cs
    rw [dp_anti F cs (k + 1), cast_mul]
    have e : F.mul (F.mul (natCast F.toOrderedRing (k + 1)) (natCast F.toOrderedRing (fact k)))
        (F.mul (F.inv (natCast F.toOrderedRing (k + 1))) c) =
        F.mul (F.mul (natCast F.toOrderedRing (k + 1)) (F.inv (natCast F.toOrderedRing (k + 1))))
          (F.mul (natCast F.toOrderedRing (fact k)) c) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k + 1), natCast F.toOrderedRing (fact k), F.inv (natCast F.toOrderedRing (k + 1)), c] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel))
    rw [e, F.mul_inv _ (cast_ne F k), F.one_mul]

theorem altK_antiFrom {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat) (ng : Bool),
    altK F.toCRing (antiFrom F k p) ng = antiFrom F k (altK F.toCRing p ng)
  | [], _, _ => rfl
  | c :: cs, k, false => by
    show F.mul (F.inv (natCast F.toOrderedRing k)) c :: altK F.toCRing (antiFrom F (k + 1) cs) true =
      F.mul (F.inv (natCast F.toOrderedRing k)) c :: antiFrom F (k + 1) (altK F.toCRing cs true)
    rw [altK_antiFrom F cs (k + 1) true]
  | c :: cs, k, true => by
    show F.neg (F.mul (F.inv (natCast F.toOrderedRing k)) c) :: altK F.toCRing (antiFrom F (k + 1) cs) false =
      F.mul (F.inv (natCast F.toOrderedRing k)) (F.neg c) :: antiFrom F (k + 1) (altK F.toCRing cs false)
    rw [altK_antiFrom F cs (k + 1) false, F.mul_neg]

/-- Differentiating in the coordinates `c_j / (k + j)!` lowers `k`. -/
theorem deriv_undp {α : Type} (F : OField α) : ∀ (c : List α) (k : Nat),
    derivFrom F.toOrderedRing (k + 1) (undpFrom F (k + 1) c) = undpFrom F k c
  | [], _ => rfl
  | a :: as, k => by
    show F.mul (natCast F.toOrderedRing (k + 1)) (F.mul a (F.inv (natCast F.toOrderedRing ((k + 1) * fact k)))) ::
        derivFrom F.toOrderedRing (k + 1 + 1) (undpFrom F (k + 1 + 1) as) =
      F.mul a (F.inv (natCast F.toOrderedRing (fact k))) :: undpFrom F (k + 1) as
    rw [deriv_undp F as (k + 1)]
    have hne : natCast F.toOrderedRing ((k + 1) * fact k) = F.zero → False := cast_fact_ne F (k + 1)
    have e : F.mul (natCast F.toOrderedRing (k + 1)) (F.mul a (F.inv (natCast F.toOrderedRing ((k + 1) * fact k)))) =
        F.mul a (F.inv (natCast F.toOrderedRing (fact k))) := by
      have m1 : F.mul (F.mul (natCast F.toOrderedRing (k + 1)) (natCast F.toOrderedRing (fact k)))
          (F.inv (natCast F.toOrderedRing ((k + 1) * fact k))) = F.one := by
        rw [← cast_mul]
        exact F.mul_inv _ hne
      have m2 : F.mul (natCast F.toOrderedRing (k + 1)) (F.inv (natCast F.toOrderedRing ((k + 1) * fact k))) =
          F.inv (natCast F.toOrderedRing (fact k)) := by
        have t := congrArg (F.mul (F.inv (natCast F.toOrderedRing (fact k)))) m1
        rw [F.mul_one] at t
        rw [← t]
        have e2 : F.mul (F.inv (natCast F.toOrderedRing (fact k)))
            (F.mul (F.mul (natCast F.toOrderedRing (k + 1)) (natCast F.toOrderedRing (fact k)))
              (F.inv (natCast F.toOrderedRing ((k + 1) * fact k)))) =
            F.mul (F.mul (F.inv (natCast F.toOrderedRing (fact k))) (natCast F.toOrderedRing (fact k)))
              (F.mul (natCast F.toOrderedRing (k + 1)) (F.inv (natCast F.toOrderedRing ((k + 1) * fact k)))) :=
          (Core.RingNF.ring_eq F.toCRing [F.inv (natCast F.toOrderedRing (fact k)), natCast F.toOrderedRing (k + 1), natCast F.toOrderedRing (fact k), F.inv (natCast F.toOrderedRing ((k + 1) * fact k))] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 2)) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel))
        rw [e2, inv_mul F _ (cast_fact_ne F k), F.one_mul]
      rw [← m2]
      exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k + 1), a, F.inv (natCast F.toOrderedRing ((k + 1) * fact k))] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e]

/-! ## 3. Values in the coordinates `c_j / (m + j)!` -/

/-- `Σ_j c_j z^j / (m + j)!`. -/
noncomputable def hK {α : Type} (F : OField α) (m : Nat) (z : α) (c : List α) : α :=
  evalK F.toCRing z (undpFrom F m c)

theorem hK_cons {α : Type} (F : OField α) (m : Nat) (z c : α) (cs : List α) :
    hK F m z (c :: cs) = F.add (F.mul c (F.inv (natCast F.toOrderedRing (fact m)))) (F.mul z (hK F (m + 1) z cs)) :=
  rfl

theorem hK_negK {α : Type} (F : OField α) (m : Nat) (z : α) (c : List α) :
    hK F m z (negK F.toCRing c) = F.neg (hK F m z c) := by
  unfold hK
  rw [undp_negK, eval_negK]

/-- First factor split off: `(a + u A) B = a B + u (A B)`. -/
theorem hK_mul_left {α : Type} (F : OField α) (m : Nat) (z a : α) (as b : List α) :
    hK F m z (mulK F.toCRing (a :: as) b) =
      F.add (F.mul a (hK F m z b)) (F.mul z (hK F (m + 1) z (mulK F.toCRing as b))) := by
  show evalK F.toCRing z (undpFrom F m (addK F.toCRing (scaleK F.toCRing a b)
    (F.zero :: mulK F.toCRing as b))) = _
  rw [undp_addK, undp_scaleK, eval_addK, eval_scaleK]
  show F.add (F.mul a (hK F m z b))
      (F.add (F.mul F.zero (F.inv (natCast F.toOrderedRing (fact m))))
        (F.mul z (hK F (m + 1) z (mulK F.toCRing as b)))) = _
  exact (Core.RingNF.ring_eq F.toCRing [a, hK F m z b, F.inv (natCast F.toOrderedRing (fact m)), z, hK F (m + 1) z (mulK F.toCRing as b)] (E.a (E.m (E.v 0) (E.v 1)) (E.a (E.m E.z (E.v 2)) (E.m (E.v 3) (E.v 4)))) (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 3) (E.v 4))) (by decide +kernel))

/-- Second factor split off. -/
theorem hK_mul_right {α : Type} (F : OField α) (z b : α) (bs : List α) : ∀ (as : List α) (m : Nat),
    hK F m z (mulK F.toCRing as (b :: bs)) =
      F.add (F.mul b (hK F m z as)) (F.mul z (hK F (m + 1) z (mulK F.toCRing as bs)))
  | [], m => by
    show F.zero = F.add (F.mul b F.zero) (F.mul z F.zero)
    exact (Core.RingNF.ring_eq F.toCRing [b, z] E.z (E.a (E.m (E.v 0) E.z) (E.m (E.v 1) E.z)) (by decide +kernel))
  | a :: as, m => by
    rw [hK_mul_left, hK_mul_right F z b bs as (m + 1), hK_cons, hK_mul_left, hK_cons]
    exact (Core.RingNF.ring_eq F.toCRing [a, b, F.inv (natCast F.toOrderedRing (fact m)), z, hK F (m + 1) z bs, hK F (m + 1) z as, hK F (m + 1 + 1) z (mulK F.toCRing as bs)] (E.a (E.m (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4)))) (E.m (E.v 3) (E.a (E.m (E.v 1) (E.v 5)) (E.m (E.v 3) (E.v 6))))) (E.a (E.m (E.v 1) (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.v 5)))) (E.m (E.v 3) (E.a (E.m (E.v 0) (E.v 4)) (E.m (E.v 3) (E.v 6))))) (by decide +kernel))

theorem hK_mul_nil {α : Type} (F : OField α) (z : α) : ∀ (as : List α) (m : Nat),
    hK F m z (mulK F.toCRing as []) = F.zero
  | [], _ => rfl
  | a :: as, m => by
    rw [hK_mul_left, hK_mul_nil F z as (m + 1)]
    show F.add (F.mul a F.zero) (F.mul z F.zero) = F.zero
    exact (Core.RingNF.ring_eq F.toCRing [a, z] (E.a (E.m (E.v 0) E.z) (E.m (E.v 1) E.z)) E.z (by decide +kernel))

theorem hK_mul_neg {α : Type} (F : OField α) (z : α) (b : List α) : ∀ (as : List α) (m : Nat),
    hK F m z (mulK F.toCRing as (negK F.toCRing b)) = F.neg (hK F m z (mulK F.toCRing as b))
  | [], _ => (neg_zero F.toCRing).symm
  | a :: as, m => by
    rw [hK_mul_left, hK_mul_left, hK_mul_neg F z b as (m + 1), hK_negK]
    exact (Core.RingNF.ring_eq F.toCRing [a, hK F m z b, z, hK F (m + 1) z (mulK F.toCRing as b)] (E.a (E.m (E.v 0) (E.g (E.v 1))) (E.m (E.v 2) (E.g (E.v 3)))) (E.g (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3)))) (by decide +kernel))

/-! ## 4. The overlap integral as a list -/

/-- The list of `z ↦ ∫_0^z P(u) Q(u - z) du`. -/
noncomputable def kerK {α : Type} (F : OField α) (P Qp : List α) : List α :=
  F.zero :: undpFrom F 1 (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)))

theorem eval_kerK {α : Type} (F : OField α) (P Qp : List α) (z : α) :
    evalK F.toCRing z (kerK F P Qp) =
      F.mul z (hK F 1 z (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)))) :=
  F.zero_add _

theorem pw_add {α : Type} (R : CRing α) (z : α) (k : Nat) : ∀ l, pw R z (k + l) = R.mul (pw R z k) (pw R z l)
  | 0 => (R.mul_one _).symm
  | l + 1 => by
    show R.mul z (pw R z (k + l)) = R.mul (pw R z k) (R.mul z (pw R z l))
    rw [pw_add R z k l]
    exact (Core.RingNF.ring_eq R [z, pw R z k, pw R z l] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))

/-- One monomial against one monomial. -/
theorem mono_corr {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (z : α) (k l : Nat) (h : k + l ≤ D) :
    F.mul z (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
        (pw F.toCRing (F.mul z (F.sub F.one x)) l))) =
      F.mul (F.mul (natCast F.toOrderedRing (fact k * fact l)) (F.inv (natCast F.toOrderedRing (fact (k + l + 1)))))
        (pw F.toCRing z (k + l + 1)) := by
  have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
        (pw F.toCRing (F.mul z (F.sub F.one x)) l)) =
      quad F.toCRing Q.pts (fun x => F.mul (F.mul (pw F.toCRing z k) (pw F.toCRing z l))
        (F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l))) :=
    quad_congr F.toCRing (fun x => by
      rw [pw_mul, pw_mul]
      exact (Core.RingNF.ring_eq F.toCRing [pw F.toCRing z k, pw F.toCRing x k, pw F.toCRing z l, pw F.toCRing (F.sub F.one x) l] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel))) Q.pts
  rw [e0, quad_smul]
  have bm := beta_moment F D Q l k h
  have eB : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing x k) (pw F.toCRing (F.sub F.one x) l)) =
      F.mul (F.inv (natCast F.toOrderedRing (fact (k + l + 1)))) (natCast F.toOrderedRing (fact k * fact l)) := by
    rw [← bm, ← F.mul_assoc, inv_mul F _ (cast_fact_ne F (k + l + 1)), F.one_mul]
  rw [eB]
  show _ = F.mul _ (F.mul z (pw F.toCRing z (k + l)))
  rw [pw_add]
  exact (Core.RingNF.ring_eq F.toCRing [z, pw F.toCRing z k, pw F.toCRing z l, F.inv (natCast F.toOrderedRing (fact (k + l + 1))), natCast F.toOrderedRing (fact k * fact l)] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4)))) (E.m (E.m (E.v 4) (E.v 3)) (E.m (E.v 0) (E.m (E.v 1) (E.v 2)))) (by decide +kernel))

/-- One monomial `u^k` against a list in the reflected variable, started at `(z - u)^l`. -/
theorem mono_list_corr {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (z : α) (k : Nat) :
    ∀ (r : List α) (l : Nat), k + l + r.length ≤ D + 1 →
      F.mul z (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) l)
            (evalK F.toCRing (F.mul z (F.sub F.one x)) r)))) =
        F.mul (natCast F.toOrderedRing (fact k))
          (F.mul (pw F.toCRing z (k + l + 1)) (hK F (k + l + 1) z (dpFrom F l r)))
  | [], l, _ => by
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) l) F.zero)) =
        quad F.toCRing Q.pts (fun _ => F.zero) :=
      quad_congr F.toCRing (fun x => by rw [F.mul_zero, F.mul_zero]) Q.pts
    show F.mul z (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
        (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) l) F.zero))) =
      F.mul (natCast F.toOrderedRing (fact k)) (F.mul (pw F.toCRing z (k + l + 1)) F.zero)
    rw [e0, quad_zero, F.mul_zero, F.mul_zero, F.mul_zero]
  | c :: r, l, h => by
    have hkl : k + l ≤ D :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right (k + l) r.length)) h)
    have hi : k + (l + 1) + r.length ≤ D + 1 := by
      have e : k + (l + 1) + r.length = k + l + (r.length + 1) :=
        (Core.RingNF.semi_eq natCSemi [k, l, r.length] (SE.a (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.v 2)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.n 1))) (by decide +kernel))
      rw [e]
      exact h
    have ih := mono_list_corr F D Q z k r (l + 1) hi
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) l)
            (evalK F.toCRing (F.mul z (F.sub F.one x)) (c :: r)))) =
        quad F.toCRing Q.pts (fun x => F.add
          (F.mul c (F.mul (pw F.toCRing (F.mul z x) k) (pw F.toCRing (F.mul z (F.sub F.one x)) l)))
          (F.mul (pw F.toCRing (F.mul z x) k)
            (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) (l + 1))
              (evalK F.toCRing (F.mul z (F.sub F.one x)) r)))) :=
      quad_congr F.toCRing (fun x => (Core.RingNF.ring_eq F.toCRing [pw F.toCRing (F.mul z x) k, pw F.toCRing (F.mul z (F.sub F.one x)) l, c, F.mul z (F.sub F.one x), evalK F.toCRing (F.mul z (F.sub F.one x)) r] (E.m (E.v 0) (E.m (E.v 1) (E.a (E.v 2) (E.m (E.v 3) (E.v 4))))) (E.a (E.m (E.v 2) (E.m (E.v 0) (E.v 1))) (E.m (E.v 0) (E.m (E.m (E.v 3) (E.v 1)) (E.v 4)))) (by decide +kernel))) Q.pts
    rw [e0, quad_add F.toCRing
      (fun x => F.mul c (F.mul (pw F.toCRing (F.mul z x) k) (pw F.toCRing (F.mul z (F.sub F.one x)) l)))
      (fun x => F.mul (pw F.toCRing (F.mul z x) k)
        (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) (l + 1))
          (evalK F.toCRing (F.mul z (F.sub F.one x)) r))),
      quad_smul F.toCRing c
        (fun x => F.mul (pw F.toCRing (F.mul z x) k) (pw F.toCRing (F.mul z (F.sub F.one x)) l)),
      F.left_distrib, ih]
    have e1 : F.mul z (F.mul c (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (pw F.toCRing (F.mul z (F.sub F.one x)) l)))) =
        F.mul c (F.mul z (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (pw F.toCRing (F.mul z (F.sub F.one x)) l)))) :=
      (Core.RingNF.ring_eq F.toCRing [z, c, quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (pw F.toCRing (F.mul z (F.sub F.one x)) l))] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e1, mono_corr F D Q z k l hkl, cast_mul]
    show _ = F.mul (natCast F.toOrderedRing (fact k)) (F.mul (pw F.toCRing z (k + l + 1))
      (F.add (F.mul (F.mul (natCast F.toOrderedRing (fact l)) c)
          (F.inv (natCast F.toOrderedRing (fact (k + l + 1)))))
        (F.mul z (hK F (k + l + 1 + 1) z (dpFrom F (l + 1) r)))))
    show F.add _ (F.mul (natCast F.toOrderedRing (fact k))
        (F.mul (F.mul z (pw F.toCRing z (k + l + 1))) (hK F (k + l + 1 + 1) z (dpFrom F (l + 1) r)))) = _
    exact (Core.RingNF.ring_eq F.toCRing [c, natCast F.toOrderedRing (fact k), natCast F.toOrderedRing (fact l), F.inv (natCast F.toOrderedRing (fact (k + l + 1))), pw F.toCRing z (k + l + 1), z, hK F (k + l + 1 + 1) z (dpFrom F (l + 1) r)] (E.a (E.m (E.v 0) (E.m (E.m (E.m (E.v 1) (E.v 2)) (E.v 3)) (E.v 4))) (E.m (E.v 1) (E.m (E.m (E.v 5) (E.v 4)) (E.v 6)))) (E.m (E.v 1) (E.m (E.v 4) (E.a (E.m (E.m (E.v 2) (E.v 0)) (E.v 3)) (E.m (E.v 5) (E.v 6))))) (by decide +kernel))

/-- A list started at `u^k` against a list in the reflected variable. -/
theorem list_corr {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (z : α) (r : List α) :
    ∀ (p : List α) (k : Nat), k + p.length + r.length ≤ D + 1 →
      F.mul z (quad F.toCRing Q.pts (fun x => F.mul
          (F.mul (pw F.toCRing (F.mul z x) k) (evalK F.toCRing (F.mul z x) p))
          (evalK F.toCRing (F.mul z (F.sub F.one x)) r))) =
        F.mul (pw F.toCRing z (k + 1)) (hK F (k + 1) z (mulK F.toCRing (dpFrom F k p) (dpFrom F 0 r)))
  | [], k, _ => by
    have e0 : quad F.toCRing Q.pts (fun x => F.mul (F.mul (pw F.toCRing (F.mul z x) k) F.zero)
          (evalK F.toCRing (F.mul z (F.sub F.one x)) r)) =
        quad F.toCRing Q.pts (fun _ => F.zero) :=
      quad_congr F.toCRing (fun x => by rw [F.mul_zero, F.zero_mul]) Q.pts
    show F.mul z (quad F.toCRing Q.pts (fun x => F.mul (F.mul (pw F.toCRing (F.mul z x) k) F.zero)
        (evalK F.toCRing (F.mul z (F.sub F.one x)) r))) = F.mul (pw F.toCRing z (k + 1)) F.zero
    rw [e0, quad_zero, F.mul_zero, F.mul_zero]
  | c :: p, k, h => by
    have h1 : k + 0 + r.length ≤ D + 1 := by
      have t : k + r.length ≤ k + (p.length + 1) + r.length :=
        Nat.add_le_add_right (Nat.le_add_right k (p.length + 1)) r.length
      exact Nat.le_trans t h
    have h2 : (k + 1) + p.length + r.length ≤ D + 1 := by
      have e : (k + 1) + p.length + r.length = k + (p.length + 1) + r.length :=
        (Core.RingNF.semi_eq natCSemi [k, p.length, r.length] (SE.a (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.v 2)) (SE.a (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.v 2)) (by decide +kernel))
      rw [e]
      exact h
    have ih := list_corr F D Q z r p (k + 1) h2
    have ml := mono_list_corr F D Q z k r 0 h1
    have e0 : quad F.toCRing Q.pts (fun x => F.mul
          (F.mul (pw F.toCRing (F.mul z x) k) (evalK F.toCRing (F.mul z x) (c :: p)))
          (evalK F.toCRing (F.mul z (F.sub F.one x)) r)) =
        quad F.toCRing Q.pts (fun x => F.add
          (F.mul c (F.mul (pw F.toCRing (F.mul z x) k)
            (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) 0) (evalK F.toCRing (F.mul z (F.sub F.one x)) r))))
          (F.mul (F.mul (pw F.toCRing (F.mul z x) (k + 1)) (evalK F.toCRing (F.mul z x) p))
            (evalK F.toCRing (F.mul z (F.sub F.one x)) r))) :=
      quad_congr F.toCRing (fun x => (Core.RingNF.ring_eq F.toCRing [pw F.toCRing (F.mul z x) k, c, F.mul z x, evalK F.toCRing (F.mul z x) p, evalK F.toCRing (F.mul z (F.sub F.one x)) r] (E.m (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 2) (E.v 3)))) (E.v 4)) (E.a (E.m (E.v 1) (E.m (E.v 0) (E.m E.o (E.v 4)))) (E.m (E.m (E.m (E.v 2) (E.v 0)) (E.v 3)) (E.v 4))) (by decide +kernel))) Q.pts
    rw [e0, quad_add F.toCRing
      (fun x => F.mul c (F.mul (pw F.toCRing (F.mul z x) k)
        (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) 0) (evalK F.toCRing (F.mul z (F.sub F.one x)) r))))
      (fun x => F.mul (F.mul (pw F.toCRing (F.mul z x) (k + 1)) (evalK F.toCRing (F.mul z x) p))
        (evalK F.toCRing (F.mul z (F.sub F.one x)) r)),
      quad_smul F.toCRing c
        (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) 0) (evalK F.toCRing (F.mul z (F.sub F.one x)) r))),
      F.left_distrib, ih]
    have e1 : F.mul z (F.mul c (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) 0) (evalK F.toCRing (F.mul z (F.sub F.one x)) r))))) =
        F.mul c (F.mul z (quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) 0) (evalK F.toCRing (F.mul z (F.sub F.one x)) r))))) :=
      (Core.RingNF.ring_eq F.toCRing [z, c, quad F.toCRing Q.pts (fun x => F.mul (pw F.toCRing (F.mul z x) k)
          (F.mul (pw F.toCRing (F.mul z (F.sub F.one x)) 0) (evalK F.toCRing (F.mul z (F.sub F.one x)) r)))] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e1, ml]
    show F.add (F.mul c (F.mul (natCast F.toOrderedRing (fact k))
          (F.mul (pw F.toCRing z (k + 1)) (hK F (k + 1) z (dpFrom F 0 r)))))
        (F.mul (F.mul z (pw F.toCRing z (k + 1)))
          (hK F (k + 1 + 1) z (mulK F.toCRing (dpFrom F (k + 1) p) (dpFrom F 0 r)))) =
      F.mul (pw F.toCRing z (k + 1)) (hK F (k + 1) z (mulK F.toCRing
        (F.mul (natCast F.toOrderedRing (fact k)) c :: dpFrom F (k + 1) p) (dpFrom F 0 r)))
    rw [hK_mul_left]
    exact (Core.RingNF.ring_eq F.toCRing [c, natCast F.toOrderedRing (fact k), pw F.toCRing z (k + 1), hK F (k + 1) z (dpFrom F 0 r), z, hK F (k + 1 + 1) z (mulK F.toCRing (dpFrom F (k + 1) p) (dpFrom F 0 r))] (E.a (E.m (E.v 0) (E.m (E.v 1) (E.m (E.v 2) (E.v 3)))) (E.m (E.m (E.v 4) (E.v 2)) (E.v 5))) (E.m (E.v 2) (E.a (E.m (E.m (E.v 1) (E.v 0)) (E.v 3)) (E.m (E.v 4) (E.v 5)))) (by decide +kernel))

/-- The overlap integral is the value of the list `kerK`. -/
theorem corr_eq_ker {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (P Qp : List α)
    (hlen : P.length + Qp.length ≤ D + 1) (z : α) :
    corrK F P Qp z = evalK F.toCRing z (kerK F P Qp) := by
  unfold corrK
  rw [integral_values_zero F D Q _ (Nat.le_trans (by
    have t := len_mulK_le F.toCRing P (shiftK F.toCRing (F.neg z) Qp)
    rw [len_shiftK] at t
    exact t) hlen), eval_kerK]
  have e0 : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul z x)
        (mulK F.toCRing P (shiftK F.toCRing (F.neg z) Qp))) =
      quad F.toCRing Q.pts (fun x => F.mul
        (F.mul (pw F.toCRing (F.mul z x) 0) (evalK F.toCRing (F.mul z x) P))
        (evalK F.toCRing (F.mul z (F.sub F.one x)) (altK F.toCRing Qp false))) :=
    quad_congr F.toCRing (fun x => by
      rw [eval_mulK, eval_shiftK, (eval_altK F.toCRing (F.mul z (F.sub F.one x)) Qp).1]
      have e : F.neg (F.mul z (F.sub F.one x)) = F.add (F.mul z x) (F.neg z) :=
        (Core.RingNF.ring_eq F.toCRing [z, x] (E.g (E.m (E.v 0) (E.s E.o (E.v 1)))) (E.a (E.m (E.v 0) (E.v 1)) (E.g (E.v 0))) (by decide +kernel))
      rw [e]
      exact (congrArg (fun w => F.mul w (evalK F.toCRing (F.add (F.mul z x) (F.neg z)) Qp))
        (F.one_mul (evalK F.toCRing (F.mul z x) P))).symm) Q.pts
  rw [e0, list_corr F D Q z (altK F.toCRing Qp false) P 0 (by
    rw [Nat.zero_add, len_altK]
    exact hlen)]
  show F.mul (F.mul z F.one) _ = _
  rw [F.mul_one]

/-! ## 5. The list near zero and its derivatives -/

theorem eval_kerK_zero {α : Type} (F : OField α) (P Qp : List α) :
    evalK F.toCRing F.zero (kerK F P Qp) = F.zero := by
  rw [eval_kerK, F.zero_mul]

theorem deriv_kerK {α : Type} (F : OField α) (P Qp : List α) :
    derivK F.toOrderedRing (kerK F P Qp) =
      undpFrom F 0 (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false))) :=
  deriv_undp F _ 0

theorem deriv2_kerK {α : Type} (F : OField α) (P Qp : List α) :
    derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F P Qp)) =
      undpFrom F 0 (tailK (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)))) := by
  rw [deriv_kerK]
  cases mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)) with
  | nil => rfl
  | cons c cs => exact deriv_undp F cs 0

theorem cast_fact_zero {α : Type} (F : OField α) : natCast F.toOrderedRing (fact 0) = F.one :=
  F.zero_add F.one

theorem dp_antiK {α : Type} (F : OField α) (x : List α) :
    dpFrom F 0 (antiK F x) = F.zero :: dpFrom F 0 x := by
  show F.mul (natCast F.toOrderedRing (fact 0)) F.zero :: dpFrom F (0 + 1) (antiFrom F (0 + 1) x) = _
  rw [F.mul_zero, dp_anti]

theorem dp_alt_antiK {α : Type} (F : OField α) (y : List α) :
    dpFrom F 0 (altK F.toCRing (antiK F y) false) = F.zero :: dpFrom F 0 (altK F.toCRing y true) := by
  show F.mul (natCast F.toOrderedRing (fact 0)) F.zero ::
      dpFrom F (0 + 1) (altK F.toCRing (antiFrom F (0 + 1) y) true) = _
  rw [F.mul_zero, altK_antiFrom, dp_anti]

theorem hK_dp {α : Type} (F : OField α) (z : α) (x : List α) : hK F 0 z (dpFrom F 0 x) = evalK F.toCRing z x := by
  unfold hK
  rw [undp_dp]

/-- The derivative of the list vanishes at zero when the first polynomial is an antiderivative. -/
theorem deriv_kerK_zero_left {α : Type} (F : OField α) (x Qp : List α) :
    evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F (antiK F x) Qp)) = F.zero := by
  rw [deriv_kerK, dp_antiK]
  show hK F 0 F.zero (mulK F.toCRing (F.zero :: dpFrom F 0 x) (dpFrom F 0 (altK F.toCRing Qp false))) = F.zero
  rw [hK_mul_left, F.zero_mul, F.zero_mul, F.add_zero]

/-- The same when the second polynomial is an antiderivative. -/
theorem deriv_kerK_zero_right {α : Type} (F : OField α) (P y : List α) :
    evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F P (antiK F y))) = F.zero := by
  rw [deriv_kerK, dp_alt_antiK]
  show hK F 0 F.zero (mulK F.toCRing (dpFrom F 0 P) (F.zero :: dpFrom F 0 (altK F.toCRing y true))) = F.zero
  rw [hK_mul_right, F.zero_mul, F.zero_mul, F.add_zero]

theorem tailK_addK {α : Type} (R : CRing α) (a b : α) (as bs : List α) :
    tailK (addK R (a :: as) (b :: bs)) = addK R as bs := rfl

/-- Second derivative, both polynomials antiderivatives: minus the list of the integrands. -/
theorem deriv2_kerK_anti {α : Type} (F : OField α) (x y : List α) (u : α) :
    evalK F.toCRing u (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F (antiK F x) (antiK F y)))) =
      F.neg (evalK F.toCRing u (kerK F x y)) := by
  rw [deriv2_kerK, dp_antiK, dp_alt_antiK, eval_kerK]
  show hK F 0 u (tailK (addK F.toCRing
      (F.mul F.zero F.zero :: scaleK F.toCRing F.zero (dpFrom F 0 (altK F.toCRing y true)))
      (F.zero :: mulK F.toCRing (dpFrom F 0 x) (F.zero :: dpFrom F 0 (altK F.toCRing y true))))) = _
  rw [tailK_addK]
  show evalK F.toCRing u (undpFrom F 0 (addK F.toCRing
      (scaleK F.toCRing F.zero (dpFrom F 0 (altK F.toCRing y true)))
      (mulK F.toCRing (dpFrom F 0 x) (F.zero :: dpFrom F 0 (altK F.toCRing y true))))) = _
  rw [undp_addK, undp_scaleK, eval_addK, eval_scaleK]
  show F.add (F.mul F.zero (hK F 0 u (dpFrom F 0 (altK F.toCRing y true))))
      (hK F 0 u (mulK F.toCRing (dpFrom F 0 x) (F.zero :: dpFrom F 0 (altK F.toCRing y true)))) = _
  rw [hK_mul_right, (altK_neg F.toCRing y).1, dp_negK, hK_mul_neg]
  exact (Core.RingNF.ring_eq F.toCRing [hK F 0 u (negK F.toCRing (dpFrom F 0 (altK F.toCRing y false))), hK F 0 u (dpFrom F 0 x), u, hK F (0 + 1) u (mulK F.toCRing (dpFrom F 0 x) (dpFrom F 0 (altK F.toCRing y false)))] (E.a (E.m E.z (E.v 0)) (E.a (E.m E.z (E.v 1)) (E.m (E.v 2) (E.g (E.v 3))))) (E.g (E.m (E.v 2) (E.v 3))) (by decide +kernel))

theorem addK_nil {α : Type} (R : CRing α) : ∀ a : List α, addK R a [] = a
  | [] => rfl
  | _ :: _ => rfl

/-- Second derivative, a constant first and an antiderivative second: `-a y(-u)`. -/
theorem deriv2_kerK_const_anti {α : Type} (F : OField α) (a : α) (y : List α) (u : α) :
    evalK F.toCRing u (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F [a] (antiK F y)))) =
      F.neg (F.mul a (evalK F.toCRing (F.neg u) y)) := by
  rw [deriv2_kerK, dp_alt_antiK]
  show hK F 0 u (tailK (addK F.toCRing
      (F.mul (F.mul (natCast F.toOrderedRing (fact 0)) a) F.zero ::
        scaleK F.toCRing (F.mul (natCast F.toOrderedRing (fact 0)) a) (dpFrom F 0 (altK F.toCRing y true)))
      [F.zero])) = _
  rw [tailK_addK, addK_nil]
  show evalK F.toCRing u (undpFrom F 0 (scaleK F.toCRing (F.mul (natCast F.toOrderedRing (fact 0)) a)
    (dpFrom F 0 (altK F.toCRing y true)))) = _
  rw [undp_scaleK, eval_scaleK, undp_dp, (eval_altK F.toCRing u y).2, cast_fact_zero, F.one_mul, F.mul_neg]

/-- Second derivative, an antiderivative first and a constant second: `a x(u)`. -/
theorem deriv2_kerK_anti_const {α : Type} (F : OField α) (x : List α) (a u : α) :
    evalK F.toCRing u (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F (antiK F x) [a]))) =
      F.mul a (evalK F.toCRing u x) := by
  rw [deriv2_kerK, dp_antiK]
  show hK F 0 u (tailK (addK F.toCRing
      [F.mul F.zero (F.mul (natCast F.toOrderedRing (fact 0)) a)]
      (F.zero :: mulK F.toCRing (dpFrom F 0 x) [F.mul (natCast F.toOrderedRing (fact 0)) a]))) = _
  rw [tailK_addK]
  show hK F 0 u (mulK F.toCRing (dpFrom F 0 x) [F.mul (natCast F.toOrderedRing (fact 0)) a]) = _
  rw [hK_mul_right, hK_mul_nil, hK_dp, cast_fact_zero, F.one_mul, F.mul_zero, F.add_zero]

theorem len_kerK {α : Type} (F : OField α) (P Qp : List α) :
    (kerK F P Qp).length ≤ P.length + Qp.length + 1 := by
  show (undpFrom F 1 (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)))).length + 1 ≤ _
  rw [len_undpFrom]
  have t := len_mulK_le F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false))
  rw [len_dpFrom, len_dpFrom, len_altK] at t
  exact Nat.succ_le_succ t

end Core.Kernel

-- [trism-project] module Core.Long

/-!
# Core.Long — the packed certificate for very long lists

For lists of millions of cells the packed check of `Core.Poly` is read in pieces.

* The heights are the digits of one number `P` in radix `2^w`; the negative part is one constant
  `c` in every cell. Its packed number and both products with it are geometric sums: each is
  obtained by one shift and one division by `2^w - 1`, and is checked by one multiplication
  with `2^w - 1`. The only long product left is `P * P`.
* Splitting at a digit boundary is a shift, not a division.
* The digit conditions are read block by block, each block in its own check, so that no
  single check has to hold the whole tree of digits.
* The sum of the heights is the remainder of `P` modulo `2^w - 1`.
* A coefficient of a product is at most the sum of one list times the largest entry of the
  other, so the digit width `w` only has to hold `cells * c0^2`, not the square of a sum.

Information read later: for each knot only whether it lies in `[-M, M]` (one bit, combined by
`and`), and for one knot whether it equals the bound. Time is the knot index; it is known
before the pass. Widths: a height is below `c0 + 1`, a digit of the packed square is below
`2^w`, a slack digit is at most `2 M`.
-/

namespace Core.Long

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.Poly
open Core.StepConv

/-! ## 1. Shifts are divisions and multiplications by powers of two -/

theorem shr_eq (n : Nat) : ∀ k, n >>> k = n / 2 ^ k
  | 0 => (div_one_w n).symm
  | k + 1 => (Nat.shiftRight_succ n k).trans ((congrArg (· / 2) (shr_eq n k)).trans
      (quot_quot n (2 ^ k) 2 (pow_pos_w 2 (by decide) k) (by decide)))

theorem shl_eq (n : Nat) : ∀ k, n <<< k = n * 2 ^ k
  | 0 => (Nat.mul_one n).symm
  | k + 1 => (Nat.shiftLeft_succ n k).trans ((congrArg (2 * ·) (shl_eq n k)).trans
      ((Nat.mul_comm 2 (n * 2 ^ k)).trans (mulA n (2 ^ k) 2)))

theorem add_sub_left : ∀ a b : Nat, a + b - a = b
  | 0, b => congrArg (· - 0) (Nat.zero_add b)
  | a + 1, b => (congrArg (· - (a + 1)) (Nat.add_right_comm a 1 b)).trans
      ((Nat.succ_sub_succ_eq_sub (a + b) a).trans (add_sub_left a b))

/-- The low `k` bits by two shifts and one subtraction. -/
theorem low_eq (n k : Nat) : n - (n >>> k) <<< k = n % 2 ^ k := by
  have e := add_sub_left (2 ^ k * (n / 2 ^ k)) (n % 2 ^ k)
  rw [division n (2 ^ k) (pow_pos_w 2 (by decide) k)] at e
  rw [shr_eq, shl_eq, Nat.mul_comm (n / 2 ^ k) (2 ^ k)]
  exact e

end Core.Long

-- [trism-project] module Core.Kron

/-!
# Core.Kron — L0 a list of small integers and its value at a power of two are the same thing

`Core.AcorrCert` computes with polynomials through their values at `X = 2^wd`: it writes a
coefficient list as one integer (`pack`), multiplies and shifts such integers, and reads
coefficients back as digits in base `X` taken in `[-X/2, X/2)` (`digits`). This module proves
that nothing is lost: for a list `c` whose entries are below `2^(wd-1)` in absolute value,

    pack wd c = c(X),          digits wd m n (c(X)) = the first n entries of c ,

the shift program is a Horner evaluation at `X + h`, and the Chebyshev program is the value of
the palindromic polynomial whose lower half is the list of half coefficients. It also bounds
the sum of the absolute values of sums, products and shifts of lists, which is how smallness
is checked before a list is read.
-/

namespace Core.Kron

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.AcorrCert

/-! ## 1. Lists of integers -/

theorem succ_ne (n : Nat) (h : n + 1 = 0) : False :=
  Nat.lt_irrefl 0 (Eq.subst (motive := fun x => 0 < x) h (Nat.succ_pos n))

theorem lenL_eq : ∀ c : List Int, lenL c = c.length
  | [] => rfl
  | _ :: t => congrArg (· + 1) (lenL_eq t)

theorem addP_eq : ∀ a b : List Int, addP a b = addK intRing a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => congrArg (Int.add a b :: ·) (addP_eq as bs)

theorem scaleP_eq (c : Int) : ∀ a : List Int, scaleP c a = scaleK intRing c a
  | [] => rfl
  | a :: as => congrArg (Int.mul c a :: ·) (scaleP_eq c as)

theorem negP_eq : ∀ a : List Int, negP a = negK intRing a
  | [] => rfl
  | a :: as => congrArg (Int.neg a :: ·) (negP_eq as)

theorem horner_eq (x : Int) : ∀ c : List Int, horner x c = evalK intRing x c
  | [] => rfl
  | c :: cs => congrArg (fun t => Int.add c (Int.mul x t)) (horner_eq x cs)

theorem add_nilK : ∀ a : List Int, addK intRing a [] = a
  | [] => rfl
  | _ :: _ => rfl

theorem eval_head_tail (x : Int) : ∀ c : List Int,
    evalK intRing x c = Int.add (headI c) (Int.mul x (evalK intRing x (tailK c)))
  | [] => by
    show Int.ofNat 0 = Int.add (Int.ofNat 0) (Int.mul x (Int.ofNat 0))
    exact (Core.RingNF.ring_eq intRing [x] E.z (E.a E.z (E.m (E.v 0) E.z)) (by decide +kernel))
  | _ :: _ => rfl

theorem len_tail_le : ∀ (c : List Int) (m : Nat), c.length ≤ m + 1 → (tailK c).length ≤ m
  | [], _, _ => Nat.zero_le _
  | _ :: _, _, h => Nat.le_of_succ_le_succ h

/-- The first `n` entries, with zeros after the end of the list. -/
noncomputable def takePad : Nat → List Int → List Int
  | 0 => fun _ => []
  | n + 1 => fun c => headI c :: takePad n (tailK c)

/-- The list with zeros appended up to `n` entries. -/
noncomputable def padTo : Nat → List Int → List Int
  | 0 => fun c => c
  | n + 1 => fun c => headI c :: padTo n (tailK c)

theorem eval_padTo (x : Int) : ∀ (n : Nat) (c : List Int),
    evalK intRing x (padTo n c) = evalK intRing x c
  | 0, _ => rfl
  | n + 1, c => by
    show Int.add (headI c) (Int.mul x (evalK intRing x (padTo n (tailK c)))) = _
    rw [eval_padTo x n (tailK c)]
    exact (eval_head_tail x c).symm

theorem takePad_padTo : ∀ (n : Nat) (c : List Int), c.length ≤ n → takePad n c = padTo n c
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, [], _ => congrArg (Int.ofNat 0 :: ·) (takePad_padTo n [] (Nat.zero_le n))
  | n + 1, a :: as, h => congrArg (a :: ·) (takePad_padTo n as (Nat.le_of_succ_le_succ h))

theorem len_padTo : ∀ (n : Nat) (c : List Int), c.length ≤ n → (padTo n c).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, [], _ => congrArg (· + 1) (len_padTo n [] (Nat.zero_le n))
  | n + 1, _ :: as, h => congrArg (· + 1) (len_padTo n as (Nat.le_of_succ_le_succ h))

theorem absSum_padTo : ∀ (n : Nat) (c : List Int), absSum (padTo n c) = absSum c
  | 0, _ => rfl
  | n + 1, [] => (congrArg (fun t => 0 + t) (absSum_padTo n [])).trans (Nat.zero_add 0)
  | n + 1, a :: as => congrArg (absI a + ·) (absSum_padTo n as)

theorem takePad_self : ∀ c : List Int, takePad c.length c = c
  | [] => rfl
  | a :: as => congrArg (a :: ·) (takePad_self as)

theorem len_zipMul : ∀ a b : List Int, (zipMul a b).length ≤ b.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl 0
  | _ :: as, _ :: bs => Nat.succ_le_succ (len_zipMul as bs)

theorem len_altP : ∀ (j : List Int) (ng : Bool), (altP j ng).length = j.length
  | [], _ => rfl
  | _ :: as, ng => congrArg (· + 1) (len_altP as (!ng))

/-- The product of two lists has at most one entry less than both together. -/
theorem len_mulK_sharp : ∀ a b : List Int, (mulK intRing a b).length ≤ a.length + (b.length - 1)
  | [], _ => Nat.zero_le _
  | a0 :: at', [] => len_mulK_le intRing (a0 :: at') []
  | a0 :: at', b0 :: bt => by
    rw [len_mulK intRing b0 bt a0 at']
    show at'.length + (bt.length + 1) ≤ (at'.length + 1) + bt.length
    exact Nat.le_of_eq (Core.RingNF.semi_eq natCSemi [at'.length, bt.length] (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (by decide +kernel))

/-! ## 2. Sums of absolute values -/

theorem absSum_addK : ∀ a b : List Int, absSum (addK intRing a b) ≤ absSum a + absSum b
  | [], b => Nat.le_of_eq (Nat.zero_add (absSum b)).symm
  | _ :: _, [] => Nat.le_add_right _ _
  | a :: as, b :: bs => by
    show absI (Int.add a b) + absSum (addK intRing as bs) ≤ (absI a + absSum as) + (absI b + absSum bs)
    have e : (absI a + absSum as) + (absI b + absSum bs) = (absI a + absI b) + (absSum as + absSum bs) :=
      (Core.RingNF.semi_eq natCSemi [absI a, absSum as, absI b, absSum bs] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.v 3))) (by decide +kernel))
    rw [e]
    exact Nat.add_le_add (abs_add a b) (absSum_addK as bs)

theorem absSum_scaleK (c : Int) : ∀ a : List Int, absSum (scaleK intRing c a) ≤ absI c * absSum a
  | [] => Nat.zero_le _
  | a :: as => by
    show absI (Int.mul c a) + absSum (scaleK intRing c as) ≤ absI c * (absI a + absSum as)
    rw [Nat.mul_add]
    exact Nat.add_le_add (abs_mul c a) (absSum_scaleK c as)

theorem absSum_mulK : ∀ a b : List Int, absSum (mulK intRing a b) ≤ absSum a * absSum b
  | [], _ => Nat.zero_le _
  | a :: as, b => by
    show absSum (addK intRing (scaleK intRing a b) (Int.ofNat 0 :: mulK intRing as b)) ≤
      (absI a + absSum as) * absSum b
    rw [rdistrib]
    have t := absSum_addK (scaleK intRing a b) (Int.ofNat 0 :: mulK intRing as b)
    have t2 : absSum (Int.ofNat 0 :: mulK intRing as b) = absSum (mulK intRing as b) := Nat.zero_add _
    rw [t2] at t
    exact Nat.le_trans t (Nat.add_le_add (absSum_scaleK a b) (absSum_mulK as b))

theorem absSum_mulLin (h : Int) (q : List Int) :
    absSum (mulLin intRing h q) ≤ (1 + absI h) * absSum q := by
  have t := absSum_addK (scaleK intRing h q) (Int.ofNat 0 :: q)
  have t2 : absSum (Int.ofNat 0 :: q) = absSum q := Nat.zero_add _
  rw [t2] at t
  have e : (1 + absI h) * absSum q = absI h * absSum q + absSum q :=
    (Core.RingNF.semi_eq natCSemi [absI h, absSum q] (SE.m (SE.a (SE.n 1) (SE.v 0)) (SE.v 1)) (SE.a (SE.m (SE.v 0) (SE.v 1)) (SE.v 1)) (by decide +kernel))
  rw [e]
  exact Nat.le_trans t (Nat.add_le_add_right (absSum_scaleK h q) _)

/-- `Σ |c_k| ρ^k`. -/
noncomputable def ahN (rho : Nat) : List Int → Nat
  | [] => 0
  | c :: cs => absI c + rho * ahN rho cs

/-- The coefficients of `c(u + h)` add up to at most `Σ |c_k| (1 + |h|)^k`. -/
theorem absSum_shiftK (h : Int) : ∀ c : List Int, absSum (shiftK intRing h c) ≤ ahN (1 + absI h) c
  | [] => Nat.le_refl 0
  | c :: cs => by
    show absSum (addK intRing [c] (mulLin intRing h (shiftK intRing h cs))) ≤
      absI c + (1 + absI h) * ahN (1 + absI h) cs
    have t := absSum_addK [c] (mulLin intRing h (shiftK intRing h cs))
    have t1 : absSum [c] = absI c := Nat.add_zero _
    rw [t1] at t
    exact Nat.le_trans t (Nat.add_le_add_left
      (Nat.le_trans (absSum_mulLin h _) (Nat.mul_le_mul_left _ (absSum_shiftK h cs))) _)

/-- Every entry is below `2^(wd-1)` in absolute value. -/
def Small (wd : Nat) : List Int → Prop
  | [] => True
  | c :: cs => absI c < 2 ^ (wd - 1) ∧ Small wd cs

theorem small_of_sum (wd : Nat) : ∀ c : List Int, absSum c < 2 ^ (wd - 1) → Small wd c
  | [], _ => True.intro
  | _ :: as, h => ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h,
      small_of_sum wd as (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)⟩

theorem small_tail (wd : Nat) : ∀ c : List Int, Small wd c → Small wd (tailK c)
  | [], _ => True.intro
  | _ :: _, h => h.2

theorem small_head (wd : Nat) : ∀ c : List Int, Small wd c → absI (headI c) < 2 ^ (wd - 1)
  | [], _ => pow2_pos (wd - 1)
  | _ :: _, h => h.1

theorem small_revI (wd : Nat) : ∀ t acc : List Int, Small wd t → Small wd acc → Small wd (revI t acc)
  | [], _, _, h => h
  | a :: as, acc, ht, h => small_revI wd as (a :: acc) ht.2 ⟨ht.1, h⟩

/-! ## 3. Shifts and powers of two -/

theorem pow2_val (e : Nat) : pow2 e = Int.ofNat (2 ^ e) :=
  congrArg Int.ofNat ((Core.Long.shl_eq 1 e).trans (Nat.one_mul _))

theorem pow2_add_int (a b : Nat) : pow2 (a + b) = Int.mul (pow2 a) (pow2 b) := by
  rw [pow2_val, pow2_val, pow2_val, ← pow2_add a b]
  rfl

/-- `v 2^e` is a product. -/
theorem shl_val : ∀ (v : Int) (e : Nat), shl v e = Int.mul v (pow2 e)
  | Int.ofNat a, e => by
    rw [pow2_val]
    exact congrArg Int.ofNat (Core.Long.shl_eq a e)
  | Int.negSucc a, e => by
    rw [pow2_val]
    have h : Nat.shiftLeft (Nat.add a 1) e = (a + 1) * 2 ^ e := Core.Long.shl_eq (a + 1) e
    have hp : 0 < (a + 1) * 2 ^ e := Nat.mul_pos (Nat.succ_pos a) (pow2_pos e)
    show Int.negSucc (Nat.sub (Nat.shiftLeft (Nat.add a 1) e) 1) = Int.negOfNat ((a + 1) * 2 ^ e)
    rw [h]
    generalize (a + 1) * 2 ^ e = k at hp
    cases k with
    | zero => exact absurd hp (Nat.lt_irrefl 0)
    | succ k' => rfl

theorem half_double : ∀ wd : Nat, 1 ≤ wd → 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | k + 1, _ => by
    show 2 ^ k + 2 ^ k = 2 ^ k * 2
    exact (Core.RingNF.semi_eq natCSemi [2 ^ k] (SE.a (SE.v 0) (SE.v 0)) (SE.m (SE.v 0) (SE.n 2)) (by decide +kernel))

/-! ## 4. Writing and reading digits -/

/-- A small integer plus `H` is a natural number below `2 H`. -/
theorem bias_spec (H : Nat) : ∀ c : Int, absI c < H →
    Int.add c (Int.ofNat H) = Int.ofNat (natOf (Int.add c (Int.ofNat H))) ∧
      natOf (Int.add c (Int.ofNat H)) < H + H
  | Int.ofNat a, h => ⟨rfl, Nat.add_lt_add_right h H⟩
  | Int.negSucc a, h => by
    have hle : a + 1 ≤ H := Nat.le_of_lt h
    have e : Int.add (Int.negSucc a) (Int.ofNat H) = Int.ofNat (H - (a + 1)) := by
      show Int.subNatNat H (a + 1) = Int.ofNat (H - (a + 1))
      have t := subNatNat_add_left (a + 1) (H - (a + 1))
      have e2 : a + 1 + (H - (a + 1)) = H := by
        rw [Nat.add_comm]
        exact putBack hle
      rw [e2] at t
      exact t
    rw [e]
    refine ⟨rfl, ?_⟩
    show H - (a + 1) < H + H
    have hpos : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    have t := Nat.add_lt_add_left hpos H
    rw [Nat.add_zero] at t
    exact Nat.lt_of_le_of_lt (Nat.sub_le H (a + 1)) t

/-- The digits `c_k + 2^(wd-1)` of the first `m` coefficients, one above the other. -/
noncomputable def packB (wd : Nat) : Nat → List Int → Nat
  | 0 => fun _ => 0
  | m + 1 => fun c =>
    natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) + packB wd m (tailK c) * 2 ^ wd

theorem offset_succ (wd m : Nat) : offset wd (m + 1) = 2 ^ (wd - 1) + offset wd m * 2 ^ wd := by
  show Nat.add (Nat.shiftLeft 1 (wd - 1)) (Nat.shiftLeft (offset wd m) wd) =
    Nat.add (2 ^ (wd - 1)) (offset wd m * 2 ^ wd)
  exact congr (congrArg Nat.add ((Core.Long.shl_eq 1 (wd - 1)).trans (Nat.one_mul _)))
    (Core.Long.shl_eq (offset wd m) wd)

/-- The value of a small list plus the offset is the number with the shifted digits. -/
theorem packB_val (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) :
    ∀ (m : Nat) (c : List Int), c.length ≤ m → Small wd c →
      Int.add (evalK intRing (pow2 wd) c) (Int.ofNat (offset wd m)) = Int.ofNat (packB wd m c)
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | m + 1, c, hl, hs => by
    have ih := packB_val wd hw m (tailK c) (len_tail_le c m hl) (small_tail wd c hs)
    have hb := bias_spec (2 ^ (wd - 1)) (headI c) (small_head wd c hs)
    rw [pow2_val] at ih
    rw [eval_head_tail, offset_succ, pow2_val]
    show Int.add (Int.add (headI c) (Int.mul (Int.ofNat (2 ^ wd)) (evalK intRing (Int.ofNat (2 ^ wd)) (tailK c))))
        (Int.add (Int.ofNat (2 ^ (wd - 1))) (Int.mul (Int.ofNat (offset wd m)) (Int.ofNat (2 ^ wd)))) =
      Int.add (Int.ofNat (natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1))))))
        (Int.mul (Int.ofNat (packB wd m (tailK c))) (Int.ofNat (2 ^ wd)))
    rw [← hb.1, ← ih]
    exact (Core.RingNF.ring_eq intRing [headI c, Int.ofNat (2 ^ wd), evalK intRing (Int.ofNat (2 ^ wd)) (tailK c), Int.ofNat (2 ^ (wd - 1)), Int.ofNat (offset wd m)] (E.a (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.a (E.v 3) (E.m (E.v 4) (E.v 1)))) (E.a (E.a (E.v 0) (E.v 3)) (E.m (E.a (E.v 2) (E.v 4)) (E.v 1))) (by decide +kernel))

/-- Peeling the shifted digits gives the list back. -/
theorem peel_packB (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) :
    ∀ (n m : Nat) (c : List Int), n ≤ m → Small wd c → peel wd n (packB wd m c) = takePad n c
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, c, h, hs => by
    have hb := bias_spec (2 ^ (wd - 1)) (headI c) (small_head wd c hs)
    have hu : natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) < 2 ^ wd := by
      have t := hb.2
      rw [hw] at t
      exact t
    have cmp := components (packB wd (m + 1) c) (2 ^ wd) (packB wd m (tailK c))
      (natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1))))) (pow2_pos wd) hu
      (Core.RingNF.semi_eq natCSemi [2 ^ wd, packB wd m (tailK c), natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1))))] (SE.a (SE.m (SE.v 0) (SE.v 1)) (SE.v 2)) (SE.a (SE.v 2) (SE.m (SE.v 1) (SE.v 0))) (by decide +kernel))
    have e1 : Nat.shiftRight (packB wd (m + 1) c) wd = packB wd m (tailK c) :=
      (Core.Long.shr_eq _ wd).trans cmp.1
    have e2 : Nat.sub (packB wd (m + 1) c) (Nat.shiftLeft (Nat.shiftRight (packB wd (m + 1) c) wd) wd) =
        natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) :=
      (Core.Long.low_eq _ wd).trans cmp.2
    have e3 : Int.sub (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) (Int.ofNat (2 ^ (wd - 1))) = headI c :=
      (Core.RingNF.ring_eq intRing [headI c, Int.ofNat (2 ^ (wd - 1))] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
    show Int.sub (Int.ofNat (Nat.sub (packB wd (m + 1) c)
          (Nat.shiftLeft (Nat.shiftRight (packB wd (m + 1) c) wd) wd))) (pow2 (wd - 1)) ::
        peel wd n (Nat.shiftRight (packB wd (m + 1) c) wd) = headI c :: takePad n (tailK c)
    rw [e2, e1, peel_packB wd hw n m (tailK c) (Nat.le_of_succ_le_succ h) (small_tail wd c hs), ← hb.1,
      pow2_val, e3]

/-- Kronecker round trip: the digits of the value of a small list are its entries. -/
theorem digits_eval (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (m n : Nat) (c : List Int)
    (hl : c.length ≤ m) (hn : n ≤ m) (hs : Small wd c) :
    digits wd m n (evalK intRing (pow2 wd) c) = takePad n c := by
  show peel wd n (natOf (Int.add (evalK intRing (pow2 wd) c) (Int.ofNat (offset wd m)))) = takePad n c
  rw [packB_val wd hw m c hl hs]
  exact peel_packB wd hw n m c hn hs

theorem packN_eq (wd : Nat) : ∀ c : List Int, packN wd c = packB wd (lenL c) c
  | [] => rfl
  | c :: cs => by
    show Nat.add (natOf (Int.add c (pow2 (wd - 1)))) (Nat.shiftLeft (packN wd cs) wd) =
      Nat.add (natOf (Int.add c (Int.ofNat (2 ^ (wd - 1))))) (packB wd (lenL cs) cs * 2 ^ wd)
    exact congr (congrArg Nat.add (congrArg (fun t => natOf (Int.add c t)) (pow2_val (wd - 1))))
      ((Core.Long.shl_eq (packN wd cs) wd).trans (congrArg (· * 2 ^ wd) (packN_eq wd cs)))

/-- The packed integer of a small list is its value at `2^wd`. -/
theorem pack_eval (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (c : List Int)
    (hs : Small wd c) : pack wd c = evalK intRing (pow2 wd) c := by
  have t := packB_val wd hw (lenL c) c (Nat.le_of_eq (lenL_eq c).symm) hs
  show Int.sub (Int.ofNat (packN wd c)) (Int.ofNat (offset wd (lenL c))) = _
  rw [packN_eq, ← t]
  exact (Core.RingNF.ring_eq intRing [evalK intRing (pow2 wd) c, Int.ofNat (offset wd (lenL c))] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))

/-- The shift program is a Horner evaluation at `2^wd + h`. -/
theorem shiftV_eval (wd : Nat) (h : Int) : ∀ c : List Int,
    shiftV wd h c = evalK intRing (Int.add (pow2 wd) h) c
  | [] => rfl
  | c :: cs => by
    show Int.add c (Int.add (shl (shiftV wd h cs) wd) (Int.mul h (shiftV wd h cs))) =
      Int.add c (Int.mul (Int.add (pow2 wd) h) (evalK intRing (Int.add (pow2 wd) h) cs))
    rw [shl_val, shiftV_eval wd h cs]
    exact (Core.RingNF.ring_eq intRing [c, evalK intRing (Int.add (pow2 wd) h) cs, pow2 wd, h] (E.a (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 1)))) (E.a (E.v 0) (E.m (E.a (E.v 2) (E.v 3)) (E.v 1))) (by decide +kernel))

/-- The digit program for `c(u + h)` returns the list of `c(u + h)`. -/
theorem shiftP_eq (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (h : Int) (c : List Int)
    (hb : ahN (1 + absI h) c < 2 ^ (wd - 1)) : shiftP wd h c = shiftK intRing h c := by
  have e := digits_eval wd hw (shiftK intRing h c).length (shiftK intRing h c).length (shiftK intRing h c)
    (Nat.le_refl _) (Nat.le_refl _) (small_of_sum wd _ (Nat.lt_of_le_of_lt (absSum_shiftK h c) hb))
  rw [takePad_self, len_shiftK, eval_shiftK] at e
  show digits wd (lenL c) (lenL c) (shiftV wd h c) = shiftK intRing h c
  rw [shiftV_eval, lenL_eq]
  exact e

/-! ## 5. Half lists: the lower half of a palindromic polynomial -/

/-- Descending value: `a_1 X^(m-1) + ... + a_m`. -/
noncomputable def dsc (X : Int) : List Int → Int
  | [] => Int.ofNat 0
  | a :: as => Int.add (dsc X as) (Int.mul (pw intRing X as.length) a)

theorem eval_revI (X : Int) : ∀ (t acc : List Int), evalK intRing X (revI t acc) =
    Int.add (dsc X t) (Int.mul (pw intRing X t.length) (evalK intRing X acc))
  | [], acc => by
    show evalK intRing X acc = Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (evalK intRing X acc))
    exact (Core.RingNF.ring_eq intRing [evalK intRing X acc] (E.v 0) (E.a E.z (E.m E.o (E.v 0))) (by decide +kernel))
  | a :: as, acc => by
    show evalK intRing X (revI as (a :: acc)) =
      Int.add (Int.add (dsc X as) (Int.mul (pw intRing X as.length) a))
        (Int.mul (Int.mul X (pw intRing X as.length)) (evalK intRing X acc))
    rw [eval_revI X as (a :: acc)]
    show Int.add (dsc X as) (Int.mul (pw intRing X as.length) (Int.add a (Int.mul X (evalK intRing X acc)))) = _
    exact (Core.RingNF.ring_eq intRing [dsc X as, pw intRing X as.length, a, X, evalK intRing X acc] (E.a (E.v 0) (E.m (E.v 1) (E.a (E.v 2) (E.m (E.v 3) (E.v 4))))) (E.a (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.m (E.v 3) (E.v 1)) (E.v 4))) (by decide +kernel))

/-- For `l = [l_0, ..., l_m]`: `X^m (l_0 + Σ l_k (X^k + X^(-k)))`. -/
noncomputable def halfVal (X : Int) (l : List Int) : Int :=
  Int.add (dsc X (tailK l)) (Int.mul (pw intRing X (tailK l).length) (evalK intRing X l))

/-- The palindromic list `l_m, ..., l_1, l_0, l_1, ..., l_m`. -/
noncomputable def fullL (l : List Int) : List Int := revI (tailK l) l

theorem eval_fullL (X : Int) (l : List Int) : evalK intRing X (fullL l) = halfVal X l :=
  eval_revI X (tailK l) l

theorem len_revI : ∀ (t acc : List Int), (revI t acc).length = t.length + acc.length
  | [], acc => (Nat.zero_add _).symm
  | _ :: as, acc => (len_revI as (_ :: acc)).trans
      (Core.RingNF.semi_eq natCSemi [as.length, acc.length] (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (by decide +kernel))

theorem takePad_revI : ∀ (t acc : List Int) (j : Nat),
    takePad (t.length + j) (revI t acc) = revI t (takePad j acc)
  | [], acc, j => congrArg (fun k => takePad k acc) (Nat.zero_add j)
  | a :: as, acc, j =>
    (congrArg (fun k => takePad k (revI as (a :: acc)))
      (Core.RingNF.semi_eq natCSemi [as.length, j] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (by decide +kernel))).trans
      (takePad_revI as (a :: acc) (j + 1))

theorem revI_revI : ∀ (l a : List Int), revI (revI l a) [] = revI a l
  | [], _ => rfl
  | x :: xs, a => revI_revI xs (x :: a)

/-- The lower half of the palindromic list, read upwards, is the half list reversed. -/
theorem takePad_fullL : ∀ l : List Int, takePad l.length (fullL l) = revI l []
  | [] => rfl
  | l0 :: t => takePad_revI t (l0 :: t) 1

theorem dsc_addK (X : Int) : ∀ (v u : List Int) (k : Nat), u.length = v.length + k →
    dsc X (addK intRing u v) = Int.add (dsc X u) (Int.mul (pw intRing X k) (dsc X v))
  | [], u, k, _ => by
    rw [add_nilK]
    show dsc X u = Int.add (dsc X u) (Int.mul (pw intRing X k) (Int.ofNat 0))
    exact (Core.RingNF.ring_eq intRing [dsc X u, pw intRing X k] (E.v 0) (E.a (E.v 0) (E.m (E.v 1) E.z)) (by decide +kernel))
  | _ :: bs, [], k, h =>
    False.elim (succ_ne _ (h.trans (Core.RingNF.semi_eq natCSemi [bs.length, k] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (by decide +kernel))).symm)
  | b :: bs, c :: cs, k, h => by
    have hl : cs.length = bs.length + k :=
      cancelR 1 (h.trans (Core.RingNF.semi_eq natCSemi [bs.length, k] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (by decide +kernel)))
    have ih := dsc_addK X bs cs k hl
    have hlen : (addK intRing cs bs).length = cs.length :=
      len_addK_long intRing cs bs (by
        rw [hl]
        exact Nat.le_add_right _ _)
    show Int.add (dsc X (addK intRing cs bs))
        (Int.mul (pw intRing X (addK intRing cs bs).length) (Int.add c b)) =
      Int.add (Int.add (dsc X cs) (Int.mul (pw intRing X cs.length) c))
        (Int.mul (pw intRing X k) (Int.add (dsc X bs) (Int.mul (pw intRing X bs.length) b)))
    rw [ih, hlen, hl, pw_add]
    exact (Core.RingNF.ring_eq intRing [dsc X cs, pw intRing X k, dsc X bs, pw intRing X bs.length, c, b] (E.a (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.m (E.v 3) (E.v 1)) (E.a (E.v 4) (E.v 5)))) (E.a (E.a (E.v 0) (E.m (E.m (E.v 3) (E.v 1)) (E.v 4))) (E.m (E.v 1) (E.a (E.v 2) (E.m (E.v 3) (E.v 5))))) (by decide +kernel))

/-- Adding a shorter half list: its value moves up by the difference of the lengths. -/
theorem halfVal_add (X : Int) : ∀ (u v : List Int) (k : Nat), u.length = v.length + k →
    halfVal X (addK intRing u v) = Int.add (halfVal X u) (Int.mul (pw intRing X k) (halfVal X v))
  | u, [], k, _ => by
    rw [add_nilK]
    show halfVal X u = Int.add (halfVal X u)
      (Int.mul (pw intRing X k) (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0))))
    exact (Core.RingNF.ring_eq intRing [halfVal X u, pw intRing X k] (E.v 0) (E.a (E.v 0) (E.m (E.v 1) (E.a E.z (E.m E.o E.z)))) (by decide +kernel))
  | [], _ :: bs, k, h =>
    False.elim (succ_ne _ (h.trans (Core.RingNF.semi_eq natCSemi [bs.length, k] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (by decide +kernel))).symm)
  | c :: cs, b :: bs, k, h => by
    have hl : cs.length = bs.length + k :=
      cancelR 1 (h.trans (Core.RingNF.semi_eq natCSemi [bs.length, k] (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (by decide +kernel)))
    have hd := dsc_addK X bs cs k hl
    have hlen : (addK intRing cs bs).length = cs.length :=
      len_addK_long intRing cs bs (by
        rw [hl]
        exact Nat.le_add_right _ _)
    show Int.add (dsc X (addK intRing cs bs)) (Int.mul (pw intRing X (addK intRing cs bs).length)
        (Int.add (Int.add c b) (Int.mul X (evalK intRing X (addK intRing cs bs))))) =
      Int.add (Int.add (dsc X cs) (Int.mul (pw intRing X cs.length) (Int.add c (Int.mul X (evalK intRing X cs)))))
        (Int.mul (pw intRing X k) (Int.add (dsc X bs)
          (Int.mul (pw intRing X bs.length) (Int.add b (Int.mul X (evalK intRing X bs))))))
    rw [hd, hlen, hl, pw_add, eval_addK]
    exact (Core.RingNF.ring_eq intRing [dsc X cs, pw intRing X k, dsc X bs, pw intRing X bs.length, c, b, X, evalK intRing X cs, evalK intRing X bs] (E.a (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.m (E.v 3) (E.v 1)) (E.a (E.a (E.v 4) (E.v 5)) (E.m (E.v 6) (E.a (E.v 7) (E.v 8)))))) (E.a (E.a (E.v 0) (E.m (E.m (E.v 3) (E.v 1)) (E.a (E.v 4) (E.m (E.v 6) (E.v 7))))) (E.m (E.v 1) (E.a (E.v 2) (E.m (E.v 3) (E.a (E.v 5) (E.m (E.v 6) (E.v 8))))))) (by decide +kernel))

theorem dsc_scaleK (X c : Int) : ∀ u : List Int, dsc X (scaleK intRing c u) = Int.mul c (dsc X u)
  | [] => by
    show Int.ofNat 0 = Int.mul c (Int.ofNat 0)
    exact (Core.RingNF.ring_eq intRing [c] E.z (E.m (E.v 0) E.z) (by decide +kernel))
  | a :: as => by
    show Int.add (dsc X (scaleK intRing c as))
        (Int.mul (pw intRing X (scaleK intRing c as).length) (Int.mul c a)) =
      Int.mul c (Int.add (dsc X as) (Int.mul (pw intRing X as.length) a))
    rw [dsc_scaleK X c as, len_scaleK]
    exact (Core.RingNF.ring_eq intRing [c, dsc X as, pw intRing X as.length, a] (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.m (E.v 0) (E.v 3)))) (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 2) (E.v 3)))) (by decide +kernel))

theorem halfVal_scale (X c : Int) : ∀ u : List Int, halfVal X (scaleK intRing c u) = Int.mul c (halfVal X u)
  | [] => by
    show Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0)) =
      Int.mul c (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0)))
    exact (Core.RingNF.ring_eq intRing [c] (E.a E.z (E.m E.o E.z)) (E.m (E.v 0) (E.a E.z (E.m E.o E.z))) (by decide +kernel))
  | a :: as => by
    show Int.add (dsc X (scaleK intRing c as)) (Int.mul (pw intRing X (scaleK intRing c as).length)
        (Int.add (Int.mul c a) (Int.mul X (evalK intRing X (scaleK intRing c as))))) =
      Int.mul c (Int.add (dsc X as) (Int.mul (pw intRing X as.length) (Int.add a (Int.mul X (evalK intRing X as)))))
    rw [dsc_scaleK, len_scaleK, eval_scaleK]
    exact (Core.RingNF.ring_eq intRing [c, dsc X as, pw intRing X as.length, a, X, evalK intRing X as] (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 4) (E.m (E.v 0) (E.v 5)))))) (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 2) (E.a (E.v 3) (E.m (E.v 4) (E.v 5)))))) (by decide +kernel))

/-- The entries `2 l_1, l_2, l_3, ...`. -/
noncomputable def lcDn : List Int → List Int
  | [] => []
  | a :: as => Int.add a a :: as

/-- Half coordinates of the product with `x + 1/x`: entry `k` is `l_(k-1) + l_(k+1)`, entry 0
    is `2 l_1`. -/
noncomputable def lcM : List Int → List Int
  | [] => []
  | l0 :: t => addK intRing (Int.ofNat 0 :: l0 :: t) (lcDn t)

theorem len_lcDn : ∀ t : List Int, (lcDn t).length = t.length
  | [] => rfl
  | _ :: _ => rfl

theorem len_lcM (l0 : Int) (t : List Int) : (lcM (l0 :: t)).length = t.length + 2 :=
  len_addK_long intRing (Int.ofNat 0 :: l0 :: t) (lcDn t) (by
    rw [len_lcDn]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))

/-- The half list of the product with `x + 1/x` has the value `(X^2 + 1)` times the old one. -/
theorem halfVal_lcM (X : Int) : ∀ l : List Int,
    halfVal X (lcM l) = Int.mul (Int.add (Int.mul X X) (Int.ofNat 1)) (halfVal X l)
  | [] => by
    show Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0)) =
      Int.mul (Int.add (Int.mul X X) (Int.ofNat 1)) (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0)))
    exact (Core.RingNF.ring_eq intRing [X] (E.a E.z (E.m E.o E.z)) (E.m (E.a (E.m (E.v 0) (E.v 0)) E.o) (E.a E.z (E.m E.o E.z))) (by decide +kernel))
  | l0 :: t => by
    have ha := halfVal_add X (Int.ofNat 0 :: l0 :: t) (lcDn t) 2 (congrArg (· + 2) (len_lcDn t)).symm
    show halfVal X (addK intRing (Int.ofNat 0 :: l0 :: t) (lcDn t)) = _
    rw [ha]
    cases t with
    | nil =>
      show Int.add (Int.add (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) l0))
            (Int.mul (Int.mul X (Int.ofNat 1))
              (Int.add (Int.ofNat 0) (Int.mul X (Int.add l0 (Int.mul X (Int.ofNat 0)))))))
          (Int.mul (Int.mul X (Int.mul X (Int.ofNat 1)))
            (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0)))) =
        Int.mul (Int.add (Int.mul X X) (Int.ofNat 1))
          (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.add l0 (Int.mul X (Int.ofNat 0)))))
      exact (Core.RingNF.ring_eq intRing [X, l0] (E.a (E.a (E.a E.z (E.m E.o (E.v 1))) (E.m (E.m (E.v 0) E.o) (E.a E.z (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 0) E.z)))))) (E.m (E.m (E.v 0) (E.m (E.v 0) E.o)) (E.a E.z (E.m E.o E.z)))) (E.m (E.a (E.m (E.v 0) (E.v 0)) E.o) (E.a E.z (E.m E.o (E.a (E.v 1) (E.m (E.v 0) E.z))))) (by decide +kernel))
    | cons a as =>
      show Int.add
          (Int.add (Int.add (Int.add (dsc X as) (Int.mul (pw intRing X as.length) a))
              (Int.mul (Int.mul X (pw intRing X as.length)) l0))
            (Int.mul (Int.mul X (Int.mul X (pw intRing X as.length)))
              (Int.add (Int.ofNat 0) (Int.mul X (Int.add l0 (Int.mul X (Int.add a (Int.mul X (evalK intRing X as)))))))))
          (Int.mul (Int.mul X (Int.mul X (Int.ofNat 1)))
            (Int.add (dsc X as) (Int.mul (pw intRing X as.length)
              (Int.add (Int.add a a) (Int.mul X (evalK intRing X as)))))) =
        Int.mul (Int.add (Int.mul X X) (Int.ofNat 1))
          (Int.add (Int.add (dsc X as) (Int.mul (pw intRing X as.length) a))
            (Int.mul (Int.mul X (pw intRing X as.length))
              (Int.add l0 (Int.mul X (Int.add a (Int.mul X (evalK intRing X as)))))))
      exact (Core.RingNF.ring_eq intRing [X, dsc X as, pw intRing X as.length, a, l0, evalK intRing X as] (E.a (E.a (E.a (E.a (E.v 1) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.v 4))) (E.m (E.m (E.v 0) (E.m (E.v 0) (E.v 2))) (E.a E.z (E.m (E.v 0) (E.a (E.v 4) (E.m (E.v 0) (E.a (E.v 3) (E.m (E.v 0) (E.v 5))))))))) (E.m (E.m (E.v 0) (E.m (E.v 0) E.o)) (E.a (E.v 1) (E.m (E.v 2) (E.a (E.a (E.v 3) (E.v 3)) (E.m (E.v 0) (E.v 5))))))) (E.m (E.a (E.m (E.v 0) (E.v 0)) E.o) (E.a (E.a (E.v 1) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.a (E.v 4) (E.m (E.v 0) (E.a (E.v 3) (E.m (E.v 0) (E.v 5)))))))) (by decide +kernel))

/-- Horner in half coordinates for `Σ r_k 4^(n-k) (w (x + 1/x + s2))^k`: the half list and
    `4^len`. -/
noncomputable def lcH (w s2 : Int) : List Int → List Int × Int
  | [] => ([], Int.ofNat 1)
  | v :: vs =>
    (addK intRing (scaleK intRing w (addK intRing (lcM (lcH w s2 vs).1) (scaleK intRing s2 (lcH w s2 vs).1)))
        [Int.mul (lcH w s2 vs).2 v],
      Int.mul (lcH w s2 vs).2 (Int.ofNat 4))

/-- One Horner step on half lists, read on values. -/
theorem halfVal_step (X w s2 c0 : Int) : ∀ l : List Int,
    halfVal X (addK intRing (scaleK intRing w (addK intRing (lcM l) (scaleK intRing s2 l))) [c0]) =
      Int.add (Int.mul w (Int.mul (Int.add (Int.add (Int.mul X X) (Int.mul s2 X)) (Int.ofNat 1)) (halfVal X l)))
        (Int.mul (pw intRing X l.length) c0) ∧
    (addK intRing (scaleK intRing w (addK intRing (lcM l) (scaleK intRing s2 l))) [c0]).length = l.length + 1
  | [] => by
    constructor
    · show Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.add c0 (Int.mul X (Int.ofNat 0)))) =
        Int.add (Int.mul w (Int.mul (Int.add (Int.add (Int.mul X X) (Int.mul s2 X)) (Int.ofNat 1))
          (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0))))) (Int.mul (Int.ofNat 1) c0)
      exact (Core.RingNF.ring_eq intRing [X, w, s2, c0] (E.a E.z (E.m E.o (E.a (E.v 3) (E.m (E.v 0) E.z)))) (E.a (E.m (E.v 1) (E.m (E.a (E.a (E.m (E.v 0) (E.v 0)) (E.m (E.v 2) (E.v 0))) E.o) (E.a E.z (E.m E.o E.z)))) (E.m E.o (E.v 3))) (by decide +kernel))
    · rfl
  | l0 :: t => by
    have h1 : (lcM (l0 :: t)).length = (scaleK intRing s2 (l0 :: t)).length + 1 := by
      rw [len_lcM, len_scaleK]
      rfl
    have a1 := halfVal_add X (lcM (l0 :: t)) (scaleK intRing s2 (l0 :: t)) 1 h1
    have len1 : (addK intRing (lcM (l0 :: t)) (scaleK intRing s2 (l0 :: t))).length = t.length + 2 := by
      rw [len_addK_long intRing _ _ (by
        rw [h1]
        exact Nat.le_succ _), len_lcM]
    have h2 : (scaleK intRing w (addK intRing (lcM (l0 :: t)) (scaleK intRing s2 (l0 :: t)))).length =
        [c0].length + (t.length + 1) := by
      rw [len_scaleK, len1]
      exact (Core.RingNF.semi_eq natCSemi [t.length] (SE.a (SE.v 0) (SE.n 2)) (SE.a (SE.n 1) (SE.a (SE.v 0) (SE.n 1))) (by decide +kernel))
    have a2 := halfVal_add X (scaleK intRing w (addK intRing (lcM (l0 :: t)) (scaleK intRing s2 (l0 :: t))))
      [c0] (t.length + 1) h2
    constructor
    · rw [a2, halfVal_scale, a1, halfVal_lcM, halfVal_scale]
      show Int.add (Int.mul w (Int.add (Int.mul (Int.add (Int.mul X X) (Int.ofNat 1)) (halfVal X (l0 :: t)))
            (Int.mul (Int.mul X (Int.ofNat 1)) (Int.mul s2 (halfVal X (l0 :: t))))))
          (Int.mul (pw intRing X (t.length + 1))
            (Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.add c0 (Int.mul X (Int.ofNat 0)))))) =
        Int.add (Int.mul w (Int.mul (Int.add (Int.add (Int.mul X X) (Int.mul s2 X)) (Int.ofNat 1))
          (halfVal X (l0 :: t)))) (Int.mul (pw intRing X (t.length + 1)) c0)
      exact (Core.RingNF.ring_eq intRing [X, w, s2, c0, halfVal X (l0 :: t), pw intRing X (t.length + 1)] (E.a (E.m (E.v 1) (E.a (E.m (E.a (E.m (E.v 0) (E.v 0)) E.o) (E.v 4)) (E.m (E.m (E.v 0) E.o) (E.m (E.v 2) (E.v 4))))) (E.m (E.v 5) (E.a E.z (E.m E.o (E.a (E.v 3) (E.m (E.v 0) E.z)))))) (E.a (E.m (E.v 1) (E.m (E.a (E.a (E.m (E.v 0) (E.v 0)) (E.m (E.v 2) (E.v 0))) E.o) (E.v 4))) (E.m (E.v 5) (E.v 3))) (by decide +kernel))
    · rw [len_addK_long intRing _ _ (by
        rw [h2]
        exact Nat.le_add_right _ _), len_scaleK, len1]
      rfl

theorem pow2_two_mul (wd : Nat) : pow2 (2 * wd) = Int.mul (pow2 wd) (pow2 wd) := by
  have e : 2 * wd = wd + wd := (Core.RingNF.semi_eq natCSemi [wd] (SE.m (SE.n 2) (SE.v 0)) (SE.a (SE.v 0) (SE.v 0)) (by decide +kernel))
  rw [e]
  exact pow2_add_int wd wd

/-- The value the Chebyshev program computes is the value of the palindromic list of the half
    coordinates; its exponent is that of `(4 X)^len`. -/
theorem chebV_val (wd : Nat) (w s2 : Int) : ∀ r : List Int,
    (chebV wd w s2 r).1 = halfVal (pow2 wd) (lcH w s2 r).1 ∧
      pow2 (chebV wd w s2 r).2 = Int.mul (lcH w s2 r).2 (pw intRing (pow2 wd) r.length) ∧
      (lcH w s2 r).1.length = r.length
  | [] => by
    refine ⟨?_, rfl, rfl⟩
    show Int.ofNat 0 = Int.add (Int.ofNat 0) (Int.mul (Int.ofNat 1) (Int.ofNat 0))
    exact (Core.RingNF.ring_eq intRing [pow2 wd] E.z (E.a E.z (E.m E.o E.z)) (by decide +kernel))
  | v :: vs => by
    have ih := chebV_val wd w s2 vs
    have st := halfVal_step (pow2 wd) w s2 (Int.mul (lcH w s2 vs).2 v) (lcH w s2 vs).1
    refine ⟨?_, ?_, ?_⟩
    · show Int.add (shl v (chebV wd w s2 vs).2)
          (Int.mul w (Int.add (Int.add (shl (chebV wd w s2 vs).1 (2 * wd))
            (Int.mul s2 (shl (chebV wd w s2 vs).1 wd))) (chebV wd w s2 vs).1)) =
        halfVal (pow2 wd) (addK intRing (scaleK intRing w (addK intRing (lcM (lcH w s2 vs).1)
          (scaleK intRing s2 (lcH w s2 vs).1))) [Int.mul (lcH w s2 vs).2 v])
      rw [st.1, shl_val, shl_val, shl_val, pow2_two_mul, ih.2.1, ih.1, ih.2.2]
      exact (Core.RingNF.ring_eq intRing [v, (lcH w s2 vs).2, pw intRing (pow2 wd) vs.length, w, halfVal (pow2 wd) (lcH w s2 vs).1, pow2 wd, s2] (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.a (E.a (E.m (E.v 4) (E.m (E.v 5) (E.v 5))) (E.m (E.v 6) (E.m (E.v 4) (E.v 5)))) (E.v 4)))) (E.a (E.m (E.v 3) (E.m (E.a (E.a (E.m (E.v 5) (E.v 5)) (E.m (E.v 6) (E.v 5))) E.o) (E.v 4))) (E.m (E.v 2) (E.m (E.v 1) (E.v 0)))) (by decide +kernel))
    · show pow2 ((chebV wd w s2 vs).2 + (wd + 2)) =
        Int.mul (Int.mul (lcH w s2 vs).2 (Int.ofNat 4)) (Int.mul (pow2 wd) (pw intRing (pow2 wd) vs.length))
      rw [pow2_add_int, pow2_add_int, ih.2.1]
      have e4 : pow2 2 = Int.ofNat 4 := rfl
      rw [e4]
      exact (Core.RingNF.ring_eq intRing [(lcH w s2 vs).2, pw intRing (pow2 wd) vs.length, pow2 wd, Int.ofNat 4] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 3)) (E.m (E.v 2) (E.v 1))) (by decide +kernel))
    · exact st.2.trans (congrArg (· + 1) ih.2.2)

/-- A bound for the sum of the absolute values of the half list, and `4^len`. -/
noncomputable def lcB (w s2 : Int) : List Int → Nat × Nat
  | [] => (0, 1)
  | v :: vs =>
    (absI w * ((3 + absI s2) * (lcB w s2 vs).1) + (lcB w s2 vs).2 * absI v, (lcB w s2 vs).2 * 4)

theorem absSum_lcDn : ∀ t : List Int, absSum (lcDn t) ≤ 2 * absSum t
  | [] => Nat.zero_le _
  | a :: as => by
    show absI (Int.add a a) + absSum as ≤ 2 * (absI a + absSum as)
    have e : 2 * (absI a + absSum as) = ((absI a + absI a) + absSum as) + absSum as :=
      (Core.RingNF.semi_eq natCSemi [absI a, absSum as] (SE.m (SE.n 2) (SE.a (SE.v 0) (SE.v 1))) (SE.a (SE.a (SE.a (SE.v 0) (SE.v 0)) (SE.v 1)) (SE.v 1)) (by decide +kernel))
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_right (abs_add a a) _) (Nat.le_add_right _ _)

theorem absSum_lcM : ∀ l : List Int, absSum (lcM l) ≤ 3 * absSum l
  | [] => Nat.zero_le _
  | l0 :: t => by
    have t1 := absSum_addK (Int.ofNat 0 :: l0 :: t) (lcDn t)
    have t2 : absSum (Int.ofNat 0 :: l0 :: t) = absI l0 + absSum t := Nat.zero_add _
    rw [t2] at t1
    have e : 3 * (absI l0 + absSum t) = ((absI l0 + absSum t) + 2 * absSum t) + (absI l0 + absI l0) :=
      (Core.RingNF.semi_eq natCSemi [absI l0, absSum t] (SE.m (SE.n 3) (SE.a (SE.v 0) (SE.v 1))) (SE.a (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.m (SE.n 2) (SE.v 1))) (SE.a (SE.v 0) (SE.v 0))) (by decide +kernel))
    show absSum (addK intRing (Int.ofNat 0 :: l0 :: t) (lcDn t)) ≤ 3 * (absI l0 + absSum t)
    rw [e]
    exact Nat.le_trans (Nat.le_trans t1 (Nat.add_le_add_left (absSum_lcDn t) _)) (Nat.le_add_right _ _)

theorem lcH_bound (w s2 : Int) : ∀ r : List Int,
    absSum (lcH w s2 r).1 ≤ (lcB w s2 r).1 ∧ absI (lcH w s2 r).2 ≤ (lcB w s2 r).2
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 1⟩
  | v :: vs => by
    have ih := lcH_bound w s2 vs
    constructor
    · show absSum (addK intRing (scaleK intRing w (addK intRing (lcM (lcH w s2 vs).1)
          (scaleK intRing s2 (lcH w s2 vs).1))) [Int.mul (lcH w s2 vs).2 v]) ≤
        absI w * ((3 + absI s2) * (lcB w s2 vs).1) + (lcB w s2 vs).2 * absI v
      have b1 := absSum_addK (scaleK intRing w (addK intRing (lcM (lcH w s2 vs).1)
        (scaleK intRing s2 (lcH w s2 vs).1))) [Int.mul (lcH w s2 vs).2 v]
      have b2 : absSum [Int.mul (lcH w s2 vs).2 v] = absI (Int.mul (lcH w s2 vs).2 v) := Nat.add_zero _
      rw [b2] at b1
      have b3 := absSum_scaleK w (addK intRing (lcM (lcH w s2 vs).1) (scaleK intRing s2 (lcH w s2 vs).1))
      have b4 := absSum_addK (lcM (lcH w s2 vs).1) (scaleK intRing s2 (lcH w s2 vs).1)
      have b5 : absSum (lcM (lcH w s2 vs).1) + absSum (scaleK intRing s2 (lcH w s2 vs).1) ≤
          (3 + absI s2) * (lcB w s2 vs).1 := by
        rw [rdistrib]
        exact Nat.add_le_add (Nat.le_trans (absSum_lcM _) (Nat.mul_le_mul_left 3 ih.1))
          (Nat.le_trans (absSum_scaleK s2 _) (Nat.mul_le_mul_left (absI s2) ih.1))
      exact Nat.le_trans b1 (Nat.add_le_add
        (Nat.le_trans b3 (Nat.mul_le_mul_left (absI w) (Nat.le_trans b4 b5)))
        (Nat.le_trans (abs_mul _ _) (Nat.mul_le_mul_right (absI v) ih.2)))
    · show absI (Int.mul (lcH w s2 vs).2 (Int.ofNat 4)) ≤ (lcB w s2 vs).2 * 4
      exact Nat.le_trans (abs_mul _ _) (Nat.mul_le_mul_right 4 ih.2)

/-- The first entry and twice the others. -/
noncomputable def dbl : List Int → List Int
  | [] => []
  | c0 :: t => c0 :: scaleP (Int.ofNat 2) t

noncomputable def dblK : List Int → List Int
  | [] => []
  | c0 :: t => c0 :: scaleK intRing (Int.ofNat 2) t

theorem dbl_eq : ∀ l : List Int, dbl l = dblK l
  | [] => rfl
  | c0 :: t => congrArg (c0 :: ·) (scaleP_eq (Int.ofNat 2) t)

/-- The Chebyshev coefficients of `4^n r(Z)`, `Z = w (ζ + s2 / 2) / 2`, by list arithmetic. -/
noncomputable def chebL (w s2 : Int) (r : List Int) : List Int := dblK (lcH w s2 r).1

theorem chebH_unfold (wd : Nat) (w s2 : Int) (r : List Int) :
    chebH wd w s2 r = dbl (revI (digits wd (2 * lenL r - 1) (lenL r) (chebV wd w s2 r).1) []) := rfl

/-- The digit program for the Chebyshev coefficients returns the list program's coefficients
    as soon as the bound of the half list is below `2^(wd-1)`. -/
theorem chebH_eq (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (w s2 : Int) :
    ∀ r : List Int, (lcB w s2 r).1 < 2 ^ (wd - 1) → chebH wd w s2 r = chebL w s2 r
  | [], _ => rfl
  | v :: vs, hb => by
    have hv := chebV_val wd w s2 (v :: vs)
    have hs : Small wd (lcH w s2 (v :: vs)).1 :=
      small_of_sum wd _ (Nat.lt_of_le_of_lt (lcH_bound w s2 (v :: vs)).1 hb)
    have hlen : (lcH w s2 (v :: vs)).1.length = vs.length + 1 := hv.2.2
    have hfl : (fullL (lcH w s2 (v :: vs)).1).length ≤ 2 * vs.length + 1 := by
      show (revI (tailK (lcH w s2 (v :: vs)).1) (lcH w s2 (v :: vs)).1).length ≤ 2 * vs.length + 1
      rw [len_revI, hlen]
      have ht : (tailK (lcH w s2 (v :: vs)).1).length ≤ vs.length := len_tail_le _ _ (Nat.le_of_eq hlen)
      have e : 2 * vs.length + 1 = vs.length + (vs.length + 1) :=
        (Core.RingNF.semi_eq natCSemi [vs.length] (SE.a (SE.m (SE.n 2) (SE.v 0)) (SE.n 1)) (SE.a (SE.v 0) (SE.a (SE.v 0) (SE.n 1))) (by decide +kernel))
      rw [e]
      exact Nat.add_le_add_right ht _
    have hn : vs.length + 1 ≤ 2 * vs.length + 1 := by
      have e : 2 * vs.length + 1 = (vs.length + 1) + vs.length :=
        (Core.RingNF.semi_eq natCSemi [vs.length] (SE.a (SE.m (SE.n 2) (SE.v 0)) (SE.n 1)) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 0)) (by decide +kernel))
      rw [e]
      exact Nat.le_add_right _ _
    have hd := digits_eval wd hw (2 * vs.length + 1) (vs.length + 1) (fullL (lcH w s2 (v :: vs)).1) hfl hn
      (small_revI wd _ _ (small_tail wd _ hs) hs)
    rw [eval_fullL, ← hv.1, ← hlen, takePad_fullL, hlen] at hd
    rw [chebH_unfold]
    show dbl (revI (digits wd (2 * (lenL vs + 1) - 1) (lenL vs + 1) (chebV wd w s2 (v :: vs)).1) []) = _
    rw [lenL_eq]
    show dbl (revI (digits wd (2 * vs.length + 1) (vs.length + 1) (chebV wd w s2 (v :: vs)).1) []) = _
    rw [hd, revI_revI, dbl_eq]
    rfl

end Core.Kron

-- [trism-project] module Core.AcorrList

/-!
# Core.AcorrList — L0 the certificate program on lists, and the digit program agrees with it

`certsOfList` is the certificate program of `Core.AcorrCert` written with ordinary list
arithmetic: schoolbook products, Horner shifts and the Chebyshev recurrence on half lists. No
number is ever packed or read back.

`chkC` runs the digit program once more and, before each list is written or read, compares a
bound for the sum of the absolute values of its entries with `2^(wd-1)`; each bound is computed
from lists that were read earlier. The theorem `kron_bridge` says: for every witness, if all
comparisons hold, the digit program and the list program return the same certificates. No
digit ever overflows into its neighbour.
-/

namespace Core.AcorrList

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.Kron
open Core.AcorrCert

/-! ## 1. Choices -/

/-- Choice by a Boolean. -/
def bsel {β : Type} (b : Bool) (x y : β) : β :=
  match b with
  | true => x
  | false => y

/-- Choice by an optional earlier point. -/
def psel {β : Type} (o : Option Int) (x : β) (f : Int → β) : β :=
  match o with
  | none => x
  | some p => f p

/-- Choice by an optional piece. -/
def osel {β : Type} (o : Option (Int × List Int)) (x : β) (f : Int × List Int → β) : β :=
  match o with
  | none => x
  | some sp => f sp

theorem pred_le {b d : Nat} (h : b ≤ d + 1) : b - 1 ≤ d := by
  cases b with
  | zero => exact Nat.zero_le _
  | succ b' => exact Nat.le_of_succ_le_succ h

/-! ## 2. Jumps -/

/-- The jump polynomials by list arithmetic. -/
noncomputable def jumpsL : List Int → List (List Int) → Int → List Int → List (List Int)
  | [] => fun _ _ _ => []
  | s :: ss => fun ps sPrev pPrev =>
    match ps with
    | [] => [negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)]
    | p :: ps' =>
      addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)) :: jumpsL ss ps' s p

/-- Before a shifted piece is read: `Σ |c_k| (1 + |h|)^k < H`. -/
noncomputable def jumpChk (H : Nat) : List Int → List (List Int) → Int → List Int → Bool
  | [] => fun _ _ _ => true
  | s :: ss => fun ps sPrev pPrev =>
    Nat.blt (ahN (1 + absI (Int.sub s sPrev)) pPrev) H &&
      (match ps with
       | [] => true
       | p :: ps' => jumpChk H ss ps' s p)

theorem jumps_eq (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) :
    ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int),
      jumpChk (2 ^ (wd - 1)) ss ps sPrev pPrev = true →
      jumps wd ss ps sPrev pPrev = jumpsL ss ps sPrev pPrev
  | [], _, _, _, _ => rfl
  | s :: ss, [], sPrev, pPrev, h => by
    have c := both h
    show [negP (shiftP wd (Int.sub s sPrev) pPrev)] =
      [negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)]
    rw [shiftP_eq wd hw _ _ (Nat.le_of_ble_eq_true c.1), negP_eq]
  | s :: ss, p :: ps', sPrev, pPrev, h => by
    have c := both h
    show addP p (negP (shiftP wd (Int.sub s sPrev) pPrev)) :: jumps wd ss ps' s p =
      addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)) :: jumpsL ss ps' s p
    rw [shiftP_eq wd hw _ _ (Nat.le_of_ble_eq_true c.1), negP_eq, addP_eq,
      jumps_eq wd hw ss ps' s p c.2]

/-! ## 3. The table of pair products -/

noncomputable def pairsWithL (si : Int) (ai : List Int) :
    List (Int × List Int) → List (Int × List Int)
  | [] => []
  | e :: rest => (Int.sub si e.1, mulK intRing ai e.2) :: pairsWithL si ai rest

/-- All pairs `i > j`: the difference and the product of the two weighted jump lists. -/
noncomputable def pairTableL (fs : List Int) :
    List Int → List (List Int) → List (Int × List Int) → List (Int × List Int)
  | [] => fun _ _ => []
  | s :: ss => fun js earlier =>
    match js with
    | [] => []
    | j :: js' =>
      app (pairsWithL s (zipMul fs j) earlier)
        (pairTableL fs ss js' ((s, zipMul fs (altP j false)) :: earlier))

/-- Entry by entry: the same difference, the packed number is the value of the list, and the
    list has at most `2 d + 1` entries. -/
def TR (wd d : Nat) : List (Int × Int) → List (Int × List Int) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | e :: es, eL :: eLs =>
    (e.1 = eL.1 ∧ e.2 = evalK intRing (pow2 wd) eL.2 ∧ eL.2.length ≤ 2 * d + 1) ∧ TR wd d es eLs

/-- The same for the earlier breakpoints, with at most `d + 1` entries. -/
def ER (wd d : Nat) : List (Int × Int) → List (Int × List Int) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | e :: es, eL :: eLs =>
    (e.1 = eL.1 ∧ e.2 = evalK intRing (pow2 wd) eL.2 ∧ eL.2.length ≤ d + 1) ∧ ER wd d es eLs

theorem TR_app (wd d : Nat) : ∀ (a : List (Int × Int)) (aL : List (Int × List Int))
    (b : List (Int × Int)) (bL : List (Int × List Int)),
    TR wd d a aL → TR wd d b bL → TR wd d (appendK a b) (app aL bL)
  | [], [], _, _, _, hb => hb
  | [], _ :: _, _, _, ha, _ => False.elim ha
  | _ :: _, [], _, _, ha, _ => False.elim ha
  | _ :: as, _ :: aLs, b, bL, ha, hb => ⟨ha.1, TR_app wd d as aLs b bL ha.2 hb⟩

theorem TR_pairsWith (wd d : Nat) (s ai : Int) (aL : List Int)
    (ha : ai = evalK intRing (pow2 wd) aL) (hal : aL.length ≤ d + 1) :
    ∀ (E : List (Int × Int)) (EL : List (Int × List Int)), ER wd d E EL →
      TR wd d (pairsWith s ai E) (pairsWithL s aL EL)
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | e :: es, eL :: eLs, h => by
    refine ⟨⟨?_, ?_, ?_⟩, TR_pairsWith wd d s ai aL ha hal es eLs h.2⟩
    · show Int.sub s e.1 = Int.sub s eL.1
      rw [h.1.1]
    · exact (congr (congrArg Int.mul ha) h.1.2.1).trans (eval_mulK intRing (pow2 wd) aL eL.2).symm
    · show (mulK intRing aL eL.2).length ≤ 2 * d + 1
      have e2 : 2 * d + 1 = (d + 1) + d := (Core.RingNF.semi_eq natCSemi [d] (SE.a (SE.m (SE.n 2) (SE.v 0)) (SE.n 1)) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 0)) (by decide +kernel))
      rw [e2]
      exact Nat.le_trans (len_mulK_sharp aL eL.2) (Nat.add_le_add hal (pred_le h.1.2.2))

/-- Every jump: both weighted lists are small and the jump has at most `d + 1` coefficients. -/
def JOk (wd d : Nat) (fs : List Int) : List (List Int) → Prop
  | [] => True
  | j :: js =>
    (Small wd (zipMul fs j) ∧ Small wd (zipMul fs (altP j false)) ∧ j.length ≤ d + 1) ∧ JOk wd d fs js

theorem TR_pairTable (wd d : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (fs : List Int) :
    ∀ (ss : List Int) (js : List (List Int)) (E : List (Int × Int)) (EL : List (Int × List Int)),
      ER wd d E EL → JOk wd d fs js → TR wd d (pairTable wd fs ss js E) (pairTableL fs ss js EL)
  | [], _, _, _, _, _ => True.intro
  | _ :: _, [], _, _, _, _ => True.intro
  | s :: ss, j :: js', E, EL, hE, hJ => by
    have p1 := pack_eval wd hw (zipMul fs j) hJ.1.1
    have p2 := pack_eval wd hw (zipMul fs (altP j false)) hJ.1.2.1
    have l1 : (zipMul fs j).length ≤ d + 1 := Nat.le_trans (len_zipMul fs j) hJ.1.2.2
    have l2 : (zipMul fs (altP j false)).length ≤ d + 1 := by
      have t := len_zipMul fs (altP j false)
      rw [len_altP] at t
      exact Nat.le_trans t hJ.1.2.2
    show TR wd d (appendK (pairsWith s (pack wd (zipMul fs j)) E)
        (pairTable wd fs ss js' ((s, pack wd (zipMul fs (altP j false))) :: E)))
      (app (pairsWithL s (zipMul fs j) EL) (pairTableL fs ss js' ((s, zipMul fs (altP j false)) :: EL)))
    exact TR_app wd d _ _ _ _ (TR_pairsWith wd d s _ _ p1 l1 E EL hE)
      (TR_pairTable wd d hw fs ss js' _ _ ⟨⟨rfl, p2, l2⟩, hE⟩ hJ.2)

/-- The sum of the lists whose difference is `x`. -/
noncomputable def pickL (x : Int) : List (Int × List Int) → List Int
  | [] => []
  | e :: rest => bsel (eqI e.1 x) (addK intRing e.2 (pickL x rest)) (pickL x rest)

theorem pick_spec (wd d : Nat) (x : Int) : ∀ (table : List (Int × Int)) (tableL : List (Int × List Int)),
    TR wd d table tableL →
      pick x table = evalK intRing (pow2 wd) (pickL x tableL) ∧ (pickL x tableL).length ≤ 2 * d + 1
  | [], [], _ => ⟨rfl, Nat.zero_le _⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | e :: es, eL :: eLs, h => by
    have ih := pick_spec wd d x es eLs h.2
    show bsel (eqI e.1 x) (Int.add e.2 (pick x es)) (pick x es) =
        evalK intRing (pow2 wd) (bsel (eqI eL.1 x) (addK intRing eL.2 (pickL x eLs)) (pickL x eLs)) ∧
      (bsel (eqI eL.1 x) (addK intRing eL.2 (pickL x eLs)) (pickL x eLs)).length ≤ 2 * d + 1
    rw [h.1.1]
    cases eqI eL.1 x with
    | true =>
      exact ⟨(congr (congrArg Int.add h.1.2.1) ih.1).trans
          (eval_addK intRing (pow2 wd) eL.2 (pickL x eLs)).symm,
        len_addK_le intRing _ _ _ h.1.2.2 ih.2⟩
    | false => exact ih

/-- The sum of the sums of absolute values of all entries. -/
noncomputable def totN : List (Int × List Int) → Nat
  | [] => 0
  | e :: rest => absSum e.2 + totN rest

theorem pickL_norm (x : Int) : ∀ t : List (Int × List Int), absSum (pickL x t) ≤ totN t
  | [] => Nat.le_refl 0
  | e :: rest => by
    show absSum (bsel (eqI e.1 x) (addK intRing e.2 (pickL x rest)) (pickL x rest)) ≤
      absSum e.2 + totN rest
    cases eqI e.1 x with
    | true =>
      exact Nat.le_trans (absSum_addK e.2 (pickL x rest)) (Nat.add_le_add_left (pickL_norm x rest) _)
    | false => exact Nat.le_trans (pickL_norm x rest) (Nat.le_add_left _ _)

theorem totN_app : ∀ a b : List (Int × List Int), totN (app a b) = totN a + totN b
  | [], b => (Nat.zero_add _).symm
  | e :: rest, b => by
    show absSum e.2 + totN (app rest b) = (absSum e.2 + totN rest) + totN b
    rw [totN_app rest b, Nat.add_assoc]

theorem totN_pairsWithL (s : Int) (a : List Int) : ∀ E : List (Int × List Int),
    totN (pairsWithL s a E) ≤ absSum a * totN E
  | [] => Nat.zero_le _
  | e :: rest => by
    show absSum (mulK intRing a e.2) + totN (pairsWithL s a rest) ≤ absSum a * (absSum e.2 + totN rest)
    rw [Nat.mul_add]
    exact Nat.add_le_add (absSum_mulK a e.2) (totN_pairsWithL s a rest)

noncomputable def sumA (fs : List Int) : List (List Int) → Nat
  | [] => 0
  | j :: js => absSum (zipMul fs j) + sumA fs js

noncomputable def sumB (fs : List Int) : List (List Int) → Nat
  | [] => 0
  | j :: js => absSum (zipMul fs (altP j false)) + sumB fs js

theorem totN_pairTableL (fs : List Int) : ∀ (ss : List Int) (js : List (List Int))
    (E : List (Int × List Int)), totN (pairTableL fs ss js E) ≤ sumA fs js * (totN E + sumB fs js)
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | s :: ss, j :: js', E => by
    show totN (app (pairsWithL s (zipMul fs j) E)
        (pairTableL fs ss js' ((s, zipMul fs (altP j false)) :: E))) ≤
      (absSum (zipMul fs j) + sumA fs js') * (totN E + (absSum (zipMul fs (altP j false)) + sumB fs js'))
    rw [totN_app]
    have t1 := totN_pairsWithL s (zipMul fs j) E
    have t2 := totN_pairTableL fs ss js' ((s, zipMul fs (altP j false)) :: E)
    have e : (absSum (zipMul fs j) + sumA fs js') *
          (totN E + (absSum (zipMul fs (altP j false)) + sumB fs js')) =
        (absSum (zipMul fs j) * totN E +
            sumA fs js' * ((absSum (zipMul fs (altP j false)) + totN E) + sumB fs js')) +
          absSum (zipMul fs j) * (absSum (zipMul fs (altP j false)) + sumB fs js') :=
      (Core.RingNF.semi_eq natCSemi [absSum (zipMul fs j), sumA fs js', totN E, absSum (zipMul fs (altP j false)), sumB fs js'] (SE.m (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.a (SE.v 3) (SE.v 4)))) (SE.a (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.v 1) (SE.a (SE.a (SE.v 3) (SE.v 2)) (SE.v 4)))) (SE.m (SE.v 0) (SE.a (SE.v 3) (SE.v 4)))) (by decide +kernel))
    rw [e]
    exact Nat.le_trans (Nat.add_le_add t1 t2) (Nat.le_add_right _ _)

theorem JOk_of (wd d : Nat) (fs : List Int) : ∀ js : List (List Int),
    sumA fs js < 2 ^ (wd - 1) → sumB fs js < 2 ^ (wd - 1) → allShort (d + 1) js = true →
      JOk wd d fs js
  | [], _, _, _ => True.intro
  | j :: js, ha, hb, hs => by
    have c := both hs
    refine ⟨⟨small_of_sum wd _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ha),
      small_of_sum wd _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb), ?_⟩,
      JOk_of wd d fs js (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ha)
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hb) c.2⟩
    have t := Nat.le_of_ble_eq_true c.1
    rw [lenL_eq] at t
    exact t

/-- The kernel of one difference, times `n!`, by list arithmetic. -/
noncomputable def kernelAtL (n : Nat) (wts : List Int) (table : List (Int × List Int)) (x : Int) :
    List Int :=
  Int.ofNat 0 :: zipMul wts (padTo n (pickL x table))

theorem kernel_eq (wd d : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (wts : List Int)
    (table : List (Int × Int)) (tableL : List (Int × List Int)) (hT : TR wd d table tableL)
    (hN : totN tableL < 2 ^ (wd - 1)) (x : Int) :
    kernelAt wd (2 * d + 1) wts table x = kernelAtL (2 * d + 1) wts tableL x ∧
      (kernelAtL (2 * d + 1) wts tableL x).length ≤ 2 * d + 1 + 1 := by
  have hp := pick_spec wd d x table tableL hT
  constructor
  · show Int.ofNat 0 :: zipMul wts (digits wd (2 * d + 1) (2 * d + 1) (pick x table)) =
      Int.ofNat 0 :: zipMul wts (padTo (2 * d + 1) (pickL x tableL))
    rw [hp.1, digits_eval wd hw _ _ _ hp.2 (Nat.le_refl _)
      (small_of_sum wd _ (Nat.lt_of_le_of_lt (pickL_norm x tableL) hN)), takePad_padTo _ _ hp.2]
  · show (zipMul wts (padTo (2 * d + 1) (pickL x tableL))).length + 1 ≤ 2 * d + 1 + 1
    exact Nat.succ_le_succ (Nat.le_trans (len_zipMul wts _) (Nat.le_of_eq (len_padTo _ _ hp.2)))

/-! ## 4. One interval: the digit side, the list side and the comparisons -/

/-- The value of the running polynomial around `hi`. -/
noncomputable def run2D (wd n : Nat) (wts : List Int) (table : List (Int × Int)) (hi : Int)
    (prev : Option Int) (run : List Int) : Int :=
  Int.add (psel prev (pack wd run) (fun p => shiftV wd (Int.sub hi p) run))
    (pack wd (kernelAt wd n wts table hi))

/-- The running polynomial read back. -/
noncomputable def nextD (wd n : Nat) (wts : List Int) (table : List (Int × Int)) (hi : Int)
    (prev : Option Int) (run : List Int) : List Int :=
  digits wd (n + 1) (n + 1) (run2D wd n wts table hi prev run)

noncomputable def phiD (wd : Nat) (aterm hi : Int) (o : Option (Int × List Int)) (run2 : Int) : Int :=
  osel o run2 (fun sp => Int.add run2 (Int.mul aterm (shiftV wd (Int.sub hi sp.1) sp.2)))

/-- The interval polynomial read back. -/
noncomputable def rD (wd n : Nat) (ss : List Int) (ps : List (List Int)) (wts : List Int)
    (table : List (Int × Int)) (sc aterm kc hi lo : Int) (prev : Option Int) (run : List Int) : List Int :=
  digits wd (n + 1) (n + 1) (Int.sub (Int.mul sc (phiD wd aterm hi (pieceAt lo ss ps none)
    (run2D wd n wts table hi prev run))) kc)

noncomputable def asmT (cheb : Int → Int → List Int → List Int) (neg : List Int → List Int)
    (hi lo : Int) (r : List Int) (tl : List (List Int)) : List (List Int) :=
  match r with
  | [] => [[Int.negSucc 0]]
  | r0 :: q => [r0] :: cheb (Int.sub hi lo) (Int.negSucc 1) (neg q) :: tl

/-- The certificates of one interval in front of those of the later ones. -/
noncomputable def asm (cheb : Int → Int → List Int → List Int) (neg : List Int → List Int)
    (hi lo s0 : Int) (r : List Int) (tl : List (List Int)) : List (List Int) :=
  bsel (eqI hi s0) (asmT cheb neg hi lo r tl) (cheb (Int.sub hi lo) (Int.negSucc 1) r :: tl)

theorem intervalCerts_cons (wd n : Nat) (s0 : Int) (ss : List Int) (ps : List (List Int))
    (wts : List Int) (table : List (Int × Int)) (sc aterm kc hi : Int) (rest : List Int)
    (prev : Option Int) (run : List Int) :
    intervalCerts wd n s0 ss ps wts table sc aterm kc (hi :: rest) prev run =
      asm (chebH wd) negP hi (headI rest) s0 (rD wd n ss ps wts table sc aterm kc hi (headI rest) prev run)
        (intervalCerts wd n s0 ss ps wts table sc aterm kc rest (some hi)
          (nextD wd n wts table hi prev run)) := rfl

/-- The bound for the running polynomial. -/
noncomputable def b5Of (wd n : Nat) (wts : List Int) (table : List (Int × Int)) (hi : Int)
    (prev : Option Int) (run : List Int) : Nat :=
  psel prev (absSum run) (fun p => ahN (1 + absI (Int.sub hi p)) run) +
    absSum (kernelAt wd n wts table hi)

noncomputable def pieceB (aterm hi : Int) (o : Option (Int × List Int)) : Nat :=
  osel o 0 (fun sp => absI aterm * ahN (1 + absI (Int.sub hi sp.1)) sp.2)

noncomputable def pieceLen (n : Nat) (o : Option (Int × List Int)) : Bool :=
  osel o true (fun sp => Nat.ble (lenL sp.2) (n + 1))

/-- The comparisons of one interval: the kernel that is written, the running polynomial, the
    interval polynomial and the half list of its Chebyshev form. -/
noncomputable def stepChk (wd n : Nat) (ss : List Int) (ps : List (List Int)) (wts : List Int)
    (table : List (Int × Int)) (sc aterm kc s0 hi lo : Int) (prev : Option Int) (run : List Int) : Bool :=
  Nat.blt (absSum (kernelAt wd n wts table hi)) (2 ^ (wd - 1)) &&
    Nat.blt (b5Of wd n wts table hi prev run) (2 ^ (wd - 1)) &&
    Nat.blt (absI sc * (b5Of wd n wts table hi prev run + pieceB aterm hi (pieceAt lo ss ps none)) +
      absI kc) (2 ^ (wd - 1)) &&
    pieceLen n (pieceAt lo ss ps none) &&
    Nat.blt (lcB (Int.sub hi lo) (Int.negSucc 1)
      (bsel (eqI hi s0) (negP (tailK (rD wd n ss ps wts table sc aterm kc hi lo prev run)))
        (rD wd n ss ps wts table sc aterm kc hi lo prev run))).1 (2 ^ (wd - 1))

/-- The digit program for the intervals together with its comparisons. -/
noncomputable def intervalCertsC (wd n : Nat) (s0 : Int) (ss : List Int) (ps : List (List Int))
    (wts : List Int) (table : List (Int × Int)) (sc aterm kc : Int) :
    List Int → Option Int → List Int → Bool × List (List Int)
  | [] => fun _ _ => (true, [])
  | hi :: rest => fun prev run =>
    (stepChk wd n ss ps wts table sc aterm kc s0 hi (headI rest) prev run &&
        (intervalCertsC wd n s0 ss ps wts table sc aterm kc rest (some hi)
          (nextD wd n wts table hi prev run)).1,
      asm (chebH wd) negP hi (headI rest) s0 (rD wd n ss ps wts table sc aterm kc hi (headI rest) prev run)
        (intervalCertsC wd n s0 ss ps wts table sc aterm kc rest (some hi)
          (nextD wd n wts table hi prev run)).2)

/-- Its certificates are those of `Core.AcorrCert.intervalCerts`. -/
theorem intervalC_snd (wd n : Nat) (s0 : Int) (ss : List Int) (ps : List (List Int))
    (wts : List Int) (table : List (Int × Int)) (sc aterm kc : Int) :
    ∀ (ds : List Int) (prev : Option Int) (run : List Int),
      (intervalCertsC wd n s0 ss ps wts table sc aterm kc ds prev run).2 =
        intervalCerts wd n s0 ss ps wts table sc aterm kc ds prev run
  | [], _, _ => rfl
  | hi :: rest, prev, run => by
    rw [intervalCerts_cons]
    show asm (chebH wd) negP hi (headI rest) s0 (rD wd n ss ps wts table sc aterm kc hi (headI rest) prev run)
        (intervalCertsC wd n s0 ss ps wts table sc aterm kc rest (some hi)
          (nextD wd n wts table hi prev run)).2 = _
    rw [intervalC_snd wd n s0 ss ps wts table sc aterm kc rest (some hi) (nextD wd n wts table hi prev run)]

/-- The running polynomial around `hi` by list arithmetic. -/
noncomputable def run2L (n : Nat) (wts : List Int) (tableL : List (Int × List Int)) (hi : Int)
    (prev : Option Int) (run : List Int) : List Int :=
  padTo (n + 1) (addK intRing (psel prev run (fun p => shiftK intRing (Int.sub hi p) run))
    (kernelAtL n wts tableL hi))

noncomputable def phiL (aterm hi : Int) (o : Option (Int × List Int)) (run2 : List Int) : List Int :=
  osel o run2 (fun sp => addK intRing run2 (scaleK intRing aterm (shiftK intRing (Int.sub hi sp.1) sp.2)))

/-- The interval polynomial `sc phi - kc` by list arithmetic. -/
noncomputable def rL (n : Nat) (sc kc : Int) (phi : List Int) : List Int :=
  padTo (n + 1) (addK intRing (scaleK intRing sc phi) [Int.neg kc])

/-- The certificates of the intervals by list arithmetic. -/
noncomputable def intervalCertsL (n : Nat) (s0 : Int) (ss : List Int) (ps : List (List Int))
    (wts : List Int) (tableL : List (Int × List Int)) (sc aterm kc : Int) :
    List Int → Option Int → List Int → List (List Int)
  | [] => fun _ _ => []
  | hi :: rest => fun prev run =>
    asm chebL (negK intRing) hi (headI rest) s0
      (rL n sc kc (phiL aterm hi (pieceAt (headI rest) ss ps none) (run2L n wts tableL hi prev run)))
      (intervalCertsL n s0 ss ps wts tableL sc aterm kc rest (some hi) (run2L n wts tableL hi prev run))

theorem read_sum (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (n : Nat) (PRE K : List Int)
    (v : Int) (B : Nat) (hv : v = evalK intRing (pow2 wd) PRE) (hPl : PRE.length ≤ n + 1)
    (hPn : absSum PRE ≤ B) (hKl : K.length ≤ n + 1) (hsum : B + absSum K < 2 ^ (wd - 1)) :
    Int.add v (evalK intRing (pow2 wd) K) =
        evalK intRing (pow2 wd) (padTo (n + 1) (addK intRing PRE K)) ∧
      digits wd (n + 1) (n + 1) (Int.add v (evalK intRing (pow2 wd) K)) =
        padTo (n + 1) (addK intRing PRE K) ∧
      absSum (padTo (n + 1) (addK intRing PRE K)) ≤ B + absSum K ∧
      (padTo (n + 1) (addK intRing PRE K)).length = n + 1 := by
  have hl : (addK intRing PRE K).length ≤ n + 1 := len_addK_le intRing (n + 1) PRE K hPl hKl
  have hn : absSum (addK intRing PRE K) ≤ B + absSum K :=
    Nat.le_trans (absSum_addK PRE K) (Nat.add_le_add_right hPn _)
  have hval : Int.add v (evalK intRing (pow2 wd) K) = evalK intRing (pow2 wd) (addK intRing PRE K) := by
    rw [hv]
    exact (eval_addK intRing (pow2 wd) PRE K).symm
  refine ⟨?_, ?_, ?_, len_padTo _ _ hl⟩
  · rw [eval_padTo]
    exact hval
  · rw [hval, digits_eval wd hw (n + 1) (n + 1) _ hl (Nat.le_refl _)
      (small_of_sum wd _ (Nat.lt_of_le_of_lt hn hsum))]
    exact takePad_padTo _ _ hl
  · rw [absSum_padTo]
    exact hn

theorem run2_spec (wd d : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (wts : List Int)
    (table : List (Int × Int)) (tableL : List (Int × List Int)) (hT : TR wd d table tableL)
    (hN : totN tableL < 2 ^ (wd - 1)) (hi : Int) :
    ∀ (prev : Option Int) (run : List Int), Small wd run → run.length ≤ 2 * d + 1 + 1 →
      absSum (kernelAt wd (2 * d + 1) wts table hi) < 2 ^ (wd - 1) →
      b5Of wd (2 * d + 1) wts table hi prev run < 2 ^ (wd - 1) →
      run2D wd (2 * d + 1) wts table hi prev run =
          evalK intRing (pow2 wd) (run2L (2 * d + 1) wts tableL hi prev run) ∧
        nextD wd (2 * d + 1) wts table hi prev run = run2L (2 * d + 1) wts tableL hi prev run ∧
        absSum (run2L (2 * d + 1) wts tableL hi prev run) ≤ b5Of wd (2 * d + 1) wts table hi prev run ∧
        (run2L (2 * d + 1) wts tableL hi prev run).length = 2 * d + 1 + 1 := by
  intro prev run hs hl h1 h2
  have hk := kernel_eq wd d hw wts table tableL hT hN hi
  rw [hk.1] at h1
  have hKe := pack_eval wd hw _ (small_of_sum wd _ h1)
  cases prev with
  | none =>
    have e1 : run2D wd (2 * d + 1) wts table hi none run =
        Int.add (pack wd run) (evalK intRing (pow2 wd) (kernelAtL (2 * d + 1) wts tableL hi)) := by
      show Int.add (pack wd run) (pack wd (kernelAt wd (2 * d + 1) wts table hi)) = _
      rw [hk.1, hKe]
    have e2 : b5Of wd (2 * d + 1) wts table hi none run =
        absSum run + absSum (kernelAtL (2 * d + 1) wts tableL hi) := by
      show absSum run + absSum (kernelAt wd (2 * d + 1) wts table hi) = _
      rw [hk.1]
    rw [e2] at h2
    have core := read_sum wd hw (2 * d + 1) run (kernelAtL (2 * d + 1) wts tableL hi) (pack wd run)
      (absSum run) (pack_eval wd hw run hs) hl (Nat.le_refl _) hk.2 h2
    refine ⟨?_, ?_, ?_, core.2.2.2⟩
    · rw [e1]
      exact core.1
    · show digits wd (2 * d + 1 + 1) (2 * d + 1 + 1) (run2D wd (2 * d + 1) wts table hi none run) = _
      rw [e1]
      exact core.2.1
    · rw [e2]
      exact core.2.2.1
  | some p =>
    have e1 : run2D wd (2 * d + 1) wts table hi (some p) run =
        Int.add (shiftV wd (Int.sub hi p) run)
          (evalK intRing (pow2 wd) (kernelAtL (2 * d + 1) wts tableL hi)) := by
      show Int.add (shiftV wd (Int.sub hi p) run) (pack wd (kernelAt wd (2 * d + 1) wts table hi)) = _
      rw [hk.1, hKe]
    have e2 : b5Of wd (2 * d + 1) wts table hi (some p) run =
        ahN (1 + absI (Int.sub hi p)) run + absSum (kernelAtL (2 * d + 1) wts tableL hi) := by
      show ahN (1 + absI (Int.sub hi p)) run + absSum (kernelAt wd (2 * d + 1) wts table hi) = _
      rw [hk.1]
    rw [e2] at h2
    have core := read_sum wd hw (2 * d + 1) (shiftK intRing (Int.sub hi p) run)
      (kernelAtL (2 * d + 1) wts tableL hi) (shiftV wd (Int.sub hi p) run)
      (ahN (1 + absI (Int.sub hi p)) run)
      ((shiftV_eval wd (Int.sub hi p) run).trans (eval_shiftK intRing (pow2 wd) (Int.sub hi p) run).symm)
      (Nat.le_trans (Nat.le_of_eq (len_shiftK intRing (Int.sub hi p) run)) hl)
      (absSum_shiftK (Int.sub hi p) run) hk.2 h2
    refine ⟨?_, ?_, ?_, core.2.2.2⟩
    · rw [e1]
      exact core.1
    · show digits wd (2 * d + 1 + 1) (2 * d + 1 + 1) (run2D wd (2 * d + 1) wts table hi (some p) run) = _
      rw [e1]
      exact core.2.1
    · rw [e2]
      exact core.2.2.1

theorem read_r (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (n : Nat) (sc kc : Int)
    (Φ : List Int) (B : Nat) (hl : Φ.length ≤ n + 1) (hn : absSum Φ ≤ B)
    (hb : absI sc * B + absI kc < 2 ^ (wd - 1)) :
    digits wd (n + 1) (n + 1) (Int.sub (Int.mul sc (evalK intRing (pow2 wd) Φ)) kc) = rL n sc kc Φ := by
  have hl2 : (addK intRing (scaleK intRing sc Φ) [Int.neg kc]).length ≤ n + 1 :=
    len_addK_le intRing (n + 1) _ _ (by
      rw [len_scaleK]
      exact hl) (Nat.succ_le_succ (Nat.zero_le n))
  have t2 : absSum [Int.neg kc] = absI kc := (congrArg (· + 0) (abs_neg kc)).trans (Nat.add_zero _)
  have hn2 : absSum (addK intRing (scaleK intRing sc Φ) [Int.neg kc]) ≤ absI sc * B + absI kc := by
    have t := absSum_addK (scaleK intRing sc Φ) [Int.neg kc]
    rw [t2] at t
    exact Nat.le_trans t (Nat.add_le_add_right
      (Nat.le_trans (absSum_scaleK sc Φ) (Nat.mul_le_mul_left _ hn)) _)
  have hv : Int.sub (Int.mul sc (evalK intRing (pow2 wd) Φ)) kc =
      evalK intRing (pow2 wd) (addK intRing (scaleK intRing sc Φ) [Int.neg kc]) := by
    rw [eval_addK, eval_scaleK]
    show _ = Int.add (Int.mul sc (evalK intRing (pow2 wd) Φ))
      (Int.add (Int.neg kc) (Int.mul (pow2 wd) (Int.ofNat 0)))
    exact (Core.RingNF.ring_eq intRing [sc, evalK intRing (pow2 wd) Φ, kc, pow2 wd] (E.s (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.a (E.m (E.v 0) (E.v 1)) (E.a (E.g (E.v 2)) (E.m (E.v 3) E.z))) (by decide +kernel))
  show digits wd (n + 1) (n + 1) (Int.sub (Int.mul sc (evalK intRing (pow2 wd) Φ)) kc) =
    padTo (n + 1) (addK intRing (scaleK intRing sc Φ) [Int.neg kc])
  rw [hv, digits_eval wd hw (n + 1) (n + 1) _ hl2 (Nat.le_refl _)
    (small_of_sum wd _ (Nat.lt_of_le_of_lt hn2 hb))]
  exact takePad_padTo _ _ hl2

theorem phi_spec (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (n : Nat)
    (sc aterm kc hi : Int) (R2 : List Int) (B5 : Nat) (hR2l : R2.length ≤ n + 1)
    (hR2n : absSum R2 ≤ B5) :
    ∀ o : Option (Int × List Int), pieceLen n o = true →
      absI sc * (B5 + pieceB aterm hi o) + absI kc < 2 ^ (wd - 1) →
      digits wd (n + 1) (n + 1)
          (Int.sub (Int.mul sc (phiD wd aterm hi o (evalK intRing (pow2 wd) R2))) kc) =
        rL n sc kc (phiL aterm hi o R2)
  | none, _, hb => by
    show digits wd (n + 1) (n + 1) (Int.sub (Int.mul sc (evalK intRing (pow2 wd) R2)) kc) =
      rL n sc kc R2
    exact read_r wd hw n sc kc R2 (B5 + 0) hR2l (Nat.le_trans hR2n (Nat.le_add_right _ _)) hb
  | some sp, hlen, hb => by
    have hl : sp.2.length ≤ n + 1 := by
      have t := Nat.le_of_ble_eq_true hlen
      rw [lenL_eq] at t
      exact t
    have hv : Int.add (evalK intRing (pow2 wd) R2)
          (Int.mul aterm (shiftV wd (Int.sub hi sp.1) sp.2)) =
        evalK intRing (pow2 wd)
          (addK intRing R2 (scaleK intRing aterm (shiftK intRing (Int.sub hi sp.1) sp.2))) := by
      rw [eval_addK, eval_scaleK, eval_shiftK, shiftV_eval]
      rfl
    show digits wd (n + 1) (n + 1) (Int.sub (Int.mul sc (Int.add (evalK intRing (pow2 wd) R2)
        (Int.mul aterm (shiftV wd (Int.sub hi sp.1) sp.2)))) kc) =
      rL n sc kc (addK intRing R2 (scaleK intRing aterm (shiftK intRing (Int.sub hi sp.1) sp.2)))
    rw [hv]
    exact read_r wd hw n sc kc _ (B5 + absI aterm * ahN (1 + absI (Int.sub hi sp.1)) sp.2)
      (len_addK_le intRing (n + 1) _ _ hR2l (by
        rw [len_scaleK, len_shiftK]
        exact hl))
      (Nat.le_trans (absSum_addK _ _) (Nat.add_le_add hR2n
        (Nat.le_trans (absSum_scaleK aterm _) (Nat.mul_le_mul_left _ (absSum_shiftK _ sp.2))))) hb

theorem asm_eq (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (hi lo : Int) (r : List Int)
    (tl : List (List Int)) : ∀ b : Bool,
    (lcB (Int.sub hi lo) (Int.negSucc 1) (bsel b (negP (tailK r)) r)).1 < 2 ^ (wd - 1) →
    bsel b (asmT (chebH wd) negP hi lo r tl) (chebH wd (Int.sub hi lo) (Int.negSucc 1) r :: tl) =
      bsel b (asmT chebL (negK intRing) hi lo r tl) (chebL (Int.sub hi lo) (Int.negSucc 1) r :: tl)
  | false, h => by
    show chebH wd (Int.sub hi lo) (Int.negSucc 1) r :: tl = chebL (Int.sub hi lo) (Int.negSucc 1) r :: tl
    rw [chebH_eq wd hw _ _ r h]
  | true, h => by
    cases r with
    | nil => rfl
    | cons r0 q =>
      show [r0] :: chebH wd (Int.sub hi lo) (Int.negSucc 1) (negP q) :: tl =
        [r0] :: chebL (Int.sub hi lo) (Int.negSucc 1) (negK intRing q) :: tl
      rw [chebH_eq wd hw _ _ (negP q) h, negP_eq]

theorem step_spec (wd d : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (s0 : Int)
    (ss : List Int) (ps : List (List Int)) (wts : List Int) (table : List (Int × Int))
    (tableL : List (Int × List Int)) (sc aterm kc : Int) (hT : TR wd d table tableL)
    (hN : totN tableL < 2 ^ (wd - 1)) (hi lo : Int) (prev : Option Int) (run : List Int)
    (hs : Small wd run) (hl : run.length ≤ 2 * d + 1 + 1)
    (hc : stepChk wd (2 * d + 1) ss ps wts table sc aterm kc s0 hi lo prev run = true) :
    nextD wd (2 * d + 1) wts table hi prev run = run2L (2 * d + 1) wts tableL hi prev run ∧
      (∀ tl, asm (chebH wd) negP hi lo s0
          (rD wd (2 * d + 1) ss ps wts table sc aterm kc hi lo prev run) tl =
        asm chebL (negK intRing) hi lo s0 (rL (2 * d + 1) sc kc
          (phiL aterm hi (pieceAt lo ss ps none) (run2L (2 * d + 1) wts tableL hi prev run))) tl) ∧
      Small wd (run2L (2 * d + 1) wts tableL hi prev run) ∧
      (run2L (2 * d + 1) wts tableL hi prev run).length ≤ 2 * d + 1 + 1 := by
  unfold stepChk at hc
  have c4 := both hc
  have c3 := both c4.1
  have c2 := both c3.1
  have c1 := both c2.1
  have h2 := Nat.le_of_ble_eq_true c1.2
  have h5 := Nat.le_of_ble_eq_true c4.2
  have r2 := run2_spec wd d hw wts table tableL hT hN hi prev run hs hl
    (Nat.le_of_ble_eq_true c1.1) h2
  have hr : rD wd (2 * d + 1) ss ps wts table sc aterm kc hi lo prev run =
      rL (2 * d + 1) sc kc
        (phiL aterm hi (pieceAt lo ss ps none) (run2L (2 * d + 1) wts tableL hi prev run)) := by
    show digits wd (2 * d + 1 + 1) (2 * d + 1 + 1) (Int.sub (Int.mul sc (phiD wd aterm hi
      (pieceAt lo ss ps none) (run2D wd (2 * d + 1) wts table hi prev run))) kc) = _
    rw [r2.1]
    exact phi_spec wd hw (2 * d + 1) sc aterm kc hi _ _ (Nat.le_of_eq r2.2.2.2) r2.2.2.1 _ c3.2
      (Nat.le_of_ble_eq_true c2.2)
  refine ⟨r2.2.1, fun tl => ?_, small_of_sum wd _ (Nat.lt_of_le_of_lt r2.2.2.1 h2),
    Nat.le_of_eq r2.2.2.2⟩
  rw [hr] at h5
  rw [hr]
  exact asm_eq wd hw hi lo _ tl (eqI hi s0) h5

/-- Interval by interval: if the comparisons hold, the digit program returns the lists of the
    list program. -/
theorem interval_sim (wd d : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (s0 : Int)
    (ss : List Int) (ps : List (List Int)) (wts : List Int) (table : List (Int × Int))
    (tableL : List (Int × List Int)) (sc aterm kc : Int) (hT : TR wd d table tableL)
    (hN : totN tableL < 2 ^ (wd - 1)) :
    ∀ (ds : List Int) (prev : Option Int) (run : List Int), Small wd run →
      run.length ≤ 2 * d + 1 + 1 →
      (intervalCertsC wd (2 * d + 1) s0 ss ps wts table sc aterm kc ds prev run).1 = true →
      (intervalCertsC wd (2 * d + 1) s0 ss ps wts table sc aterm kc ds prev run).2 =
        intervalCertsL (2 * d + 1) s0 ss ps wts tableL sc aterm kc ds prev run
  | [], _, _, _, _, _ => rfl
  | hi :: rest, prev, run, hs, hl, hc => by
    have c0 := both hc
    have st := step_spec wd d hw s0 ss ps wts table tableL sc aterm kc hT hN hi (headI rest) prev run
      hs hl c0.1
    have c2 := c0.2
    rw [st.1] at c2
    show asm (chebH wd) negP hi (headI rest) s0
        (rD wd (2 * d + 1) ss ps wts table sc aterm kc hi (headI rest) prev run)
        (intervalCertsC wd (2 * d + 1) s0 ss ps wts table sc aterm kc rest (some hi)
          (nextD wd (2 * d + 1) wts table hi prev run)).2 =
      asm chebL (negK intRing) hi (headI rest) s0 (rL (2 * d + 1) sc kc
          (phiL aterm hi (pieceAt (headI rest) ss ps none) (run2L (2 * d + 1) wts tableL hi prev run)))
        (intervalCertsL (2 * d + 1) s0 ss ps wts tableL sc aterm kc rest (some hi)
          (run2L (2 * d + 1) wts tableL hi prev run))
    rw [st.2.1, st.1, interval_sim wd d hw s0 ss ps wts table tableL sc aterm kc hT hN rest (some hi)
      (run2L (2 * d + 1) wts tableL hi prev run) st.2.2.1 st.2.2.2 c2]

/-! ## 5. The pieces -/

noncomputable def pieceChk (H : Nat) : List Int → List (List Int) → Bool → Bool
  | [] => fun _ _ => true
  | s :: ss => fun ps first =>
    match ss with
    | [] => true
    | s' :: _ =>
      match ps with
      | [] => true
      | p :: ps' =>
        Nat.blt (lcB (Int.sub s' s) (Int.ofNat 2) (bsel first (tailK p) p)).1 H && pieceChk H ss ps' false

/-- The certificates of the pieces by list arithmetic. -/
noncomputable def pieceCertsL : List Int → List (List Int) → Bool → List (List Int)
  | [] => fun _ _ => []
  | s :: ss => fun ps first =>
    match ss with
    | [] => []
    | s' :: _ =>
      match ps with
      | [] => []
      | p :: ps' =>
        chebL (Int.sub s' s) (Int.ofNat 2) (bsel first (tailK p) p) :: pieceCertsL ss ps' false

theorem pieces_eq (wd : Nat) (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) :
    ∀ (ss : List Int) (ps : List (List Int)) (first : Bool),
      pieceChk (2 ^ (wd - 1)) ss ps first = true → pieceCerts wd ss ps first = pieceCertsL ss ps first
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: _ :: _, [], _, _ => rfl
  | s :: s' :: ss, p :: ps', first, h => by
    have c := both h
    have e : chebH wd (Int.sub s' s) (Int.ofNat 2) (bsel first (tailK p) p) =
        chebL (Int.sub s' s) (Int.ofNat 2) (bsel first (tailK p) p) :=
      chebH_eq wd hw _ _ _ (Nat.le_of_ble_eq_true c.1)
    have ih := pieces_eq wd hw (s' :: ss) ps' false c.2
    cases first with
    | false =>
      show chebH wd (Int.sub s' s) (Int.ofNat 2) p :: pieceCerts wd (s' :: ss) ps' false =
        chebL (Int.sub s' s) (Int.ofNat 2) p :: pieceCertsL (s' :: ss) ps' false
      exact congr (congrArg List.cons e) ih
    | true =>
      cases p with
      | nil =>
        show chebH wd (Int.sub s' s) (Int.ofNat 2) [] :: pieceCerts wd (s' :: ss) ps' false =
          chebL (Int.sub s' s) (Int.ofNat 2) [] :: pieceCertsL (s' :: ss) ps' false
        exact congr (congrArg List.cons e) ih
      | cons a as =>
        show chebH wd (Int.sub s' s) (Int.ofNat 2) as :: pieceCerts wd (s' :: ss) ps' false =
          chebL (Int.sub s' s) (Int.ofNat 2) as :: pieceCertsL (s' :: ss) ps' false
        exact congr (congrArg List.cons e) ih

/-! ## 6. The whole program -/

noncomputable def ssOf (w : Witness) : List Int := latVals w w.lat

noncomputable def psOf (w : Witness) : List (List Int) := scaledPieces w w.pieces

noncomputable def fsOf (w : Witness) : List Int := facts (w.deg + 1) 0

noncomputable def jsOf (w : Witness) : List (List Int) :=
  jumps w.wd (ssOf w) (psOf w) (Int.ofNat 0) []

noncomputable def tableOf (w : Witness) : List (Int × Int) :=
  pairTable w.wd (fsOf w) (ssOf w) (jsOf w) []

noncomputable def atermOf (w : Witness) : Int :=
  Int.mul (Int.mul (Int.ofNat (fact (2 * w.deg + 1))) w.spike) (pow2 (w.qb * w.deg + w.qb))

noncomputable def mhOf (w : Witness) : Int :=
  Int.add (Int.mul (Int.mul (Int.ofNat (fact (w.deg + 1))) w.spike) (pow2 (w.qb * w.deg + w.qb)))
    (bulkMass (massWeights (fact (w.deg + 1)) (w.deg + 1) 0) (ssOf w) (psOf w))

noncomputable def kcOf (w : Witness) : Int :=
  Int.mul (Int.mul w.cnum (Int.ofNat (fact (2 * w.deg + 1)))) (Int.mul (mhOf w) (mhOf w))

noncomputable def scOf (w : Witness) : Int :=
  Int.mul (Int.mul w.cden (Int.ofNat (fact (w.deg + 1) * fact (w.deg + 1)))) (pow2 w.qb)

noncomputable def dsOf (w : Witness) : List Int := revI (latVals w w.deltas) []

noncomputable def wtsOf (w : Witness) : List Int := weights (2 * w.deg + 1) (2 * w.deg + 1) 0

/-- The plateau certificate. -/
noncomputable def plateauOf (w : Witness) : List Int :=
  [Int.sub (Int.mul (Int.mul (scOf w) (atermOf w)) (headI (lastP (psOf w)))) (kcOf w)]

theorem certsOf_unfold (w : Witness) : certsOf w =
    intervalCerts w.wd (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableOf w)
        (scOf w) (atermOf w) (kcOf w) (dsOf w) none [] ++
      (plateauOf w :: pieceCerts w.wd (ssOf w) (psOf w) true) := rfl

/-- The digit program for the intervals with its comparisons, on a witness. -/
noncomputable def intC (w : Witness) : Bool × List (List Int) :=
  intervalCertsC w.wd (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableOf w)
    (scOf w) (atermOf w) (kcOf w) (dsOf w) none []

/-- The certificates of the digit program, computed together with the comparisons. -/
noncomputable def certsC (w : Witness) : List (List Int) :=
  (intC w).2 ++ (plateauOf w :: pieceCerts w.wd (ssOf w) (psOf w) true)

/-- All comparisons of a witness: no digit of the program overflows. -/
noncomputable def chkC (w : Witness) : Bool :=
  Nat.ble 1 w.wd && jumpChk (2 ^ (w.wd - 1)) (ssOf w) (psOf w) (Int.ofNat 0) [] &&
    allShort (w.deg + 1) (jsOf w) &&
    Nat.blt (sumA (fsOf w) (jsOf w)) (2 ^ (w.wd - 1)) &&
    Nat.blt (sumB (fsOf w) (jsOf w)) (2 ^ (w.wd - 1)) &&
    Nat.blt (sumA (fsOf w) (jsOf w) * sumB (fsOf w) (jsOf w)) (2 ^ (w.wd - 1)) &&
    (intC w).1 &&
    pieceChk (2 ^ (w.wd - 1)) (ssOf w) (psOf w) true

noncomputable def jsLOf (w : Witness) : List (List Int) := jumpsL (ssOf w) (psOf w) (Int.ofNat 0) []

noncomputable def tableLOf (w : Witness) : List (Int × List Int) :=
  pairTableL (fsOf w) (ssOf w) (jsLOf w) []

/-- The certificate program on lists. -/
noncomputable def certsOfList (w : Witness) : List (List Int) :=
  intervalCertsL (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableLOf w)
      (scOf w) (atermOf w) (kcOf w) (dsOf w) none [] ++
    (plateauOf w :: pieceCertsL (ssOf w) (psOf w) true)

/-- The certificates computed together with the comparisons are those of `certsOf`. -/
theorem certsC_eq (w : Witness) : certsC w = certsOf w := by
  rw [certsOf_unfold]
  exact congrArg (fun t => t ++ (plateauOf w :: pieceCerts w.wd (ssOf w) (psOf w) true))
    (intervalC_snd w.wd (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableOf w)
      (scOf w) (atermOf w) (kcOf w) (dsOf w) none [])

/-- M3. Kronecker bridge, for every witness: if the comparisons hold, the digit program returns
    exactly the certificates of the list program. -/
theorem kron_bridge (w : Witness) (h : chkC w = true) : certsOf w = certsOfList w := by
  unfold chkC at h
  have c7 := both h
  have c6 := both c7.1
  have c5 := both c6.1
  have c4 := both c5.1
  have c3 := both c4.1
  have c2 := both c3.1
  have c1 := both c2.1
  have hw := half_double w.wd (Nat.le_of_ble_eq_true c1.1)
  have hj : jsOf w = jsLOf w := jumps_eq w.wd hw (ssOf w) (psOf w) (Int.ofNat 0) [] c1.2
  have hS := c2.2
  have hA := Nat.le_of_ble_eq_true c3.2
  have hB := Nat.le_of_ble_eq_true c4.2
  have hAB := Nat.le_of_ble_eq_true c5.2
  rw [hj] at hS hA hB hAB
  have hJ := JOk_of w.wd w.deg (fsOf w) (jsLOf w) hA hB hS
  have hT : TR w.wd w.deg (tableOf w) (tableLOf w) := by
    show TR w.wd w.deg (pairTable w.wd (fsOf w) (ssOf w) (jsOf w) [])
      (pairTableL (fsOf w) (ssOf w) (jsLOf w) [])
    rw [hj]
    exact TR_pairTable w.wd w.deg hw (fsOf w) (ssOf w) (jsLOf w) [] [] True.intro hJ
  have hN : totN (tableLOf w) < 2 ^ (w.wd - 1) := by
    have t := totN_pairTableL (fsOf w) (ssOf w) (jsLOf w) []
    have e : sumA (fsOf w) (jsLOf w) * (totN [] + sumB (fsOf w) (jsLOf w)) =
        sumA (fsOf w) (jsLOf w) * sumB (fsOf w) (jsLOf w) :=
      congrArg (sumA (fsOf w) (jsLOf w) * ·) (Nat.zero_add _)
    rw [e] at t
    exact Nat.lt_of_le_of_lt t hAB
  have hI := interval_sim w.wd w.deg hw (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableOf w)
    (tableLOf w) (scOf w) (atermOf w) (kcOf w) hT hN (dsOf w) none [] True.intro (Nat.zero_le _) c6.2
  have hP := pieces_eq w.wd hw (ssOf w) (psOf w) true c7.2
  rw [← certsC_eq]
  show (intervalCertsC w.wd (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableOf w)
        (scOf w) (atermOf w) (kcOf w) (dsOf w) none []).2 ++
      (plateauOf w :: pieceCerts w.wd (ssOf w) (psOf w) true) =
    intervalCertsL (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableLOf w)
        (scOf w) (atermOf w) (kcOf w) (dsOf w) none [] ++
      (plateauOf w :: pieceCertsL (ssOf w) (psOf w) true)
  rw [hI, hP]

end Core.AcorrList

-- [trism-project] module Core.ChebSem

/-!
# Core.ChebSem — L0 what a Chebyshev certificate says about its polynomial

The certificate of a polynomial `r` on an interval is the list `chebL w s2 r` of the Chebyshev
coefficients of `4^n r(Z)`, `4 Z = w (2 z + s2)`. This module proves that reading:

    4 (c_0 T_0(z) + c_1 T_1(z) + ...) = 4^(n+1) r(Z)        for every `z`,

with the Chebyshev polynomials produced by the step of `Core.ChebBound`. The proof follows the
half lists of `Core.Kron`: multiplying by `x + 1/x` is multiplying by `2 z`, because
`2 z T_k = T_(k+1) + T_(k-1)` along the step and its inverse.

It also carries integers into an ordered field with their order, and lists of integers with
their arithmetic.
-/

namespace Core.ChebSem

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Kron
open Core.AcorrCert

/-! ## 1. Integers and lists of integers in an ordered field -/

/-- The image of a list of integers. -/
def cK {α : Type} (F : OField α) (c : List Int) : List α := mapK (intCast F.toOrderedRing) c

theorem cK_add {α : Type} (F : OField α) (a b : List Int) :
    cK F (addK intRing a b) = addK F.toCRing (cK F a) (cK F b) :=
  map_addK (intHom F.toOrderedRing) a b

theorem cK_scale {α : Type} (F : OField α) (c : Int) (a : List Int) :
    cK F (scaleK intRing c a) = scaleK F.toCRing (intCast F.toOrderedRing c) (cK F a) :=
  map_scaleK (intHom F.toOrderedRing) c a

theorem cK_neg {α : Type} (F : OField α) (a : List Int) :
    cK F (negK intRing a) = negK F.toCRing (cK F a) :=
  map_negK (intHom F.toOrderedRing) a

theorem cK_mul {α : Type} (F : OField α) (a b : List Int) :
    cK F (mulK intRing a b) = mulK F.toCRing (cK F a) (cK F b) :=
  map_mulK (intHom F.toOrderedRing) a b

theorem cK_shift {α : Type} (F : OField α) (h : Int) (p : List Int) :
    cK F (shiftK intRing h p) = shiftK F.toCRing (intCast F.toOrderedRing h) (cK F p) :=
  map_shiftK (intHom F.toOrderedRing) h p

theorem len_cK {α : Type} (F : OField α) (c : List Int) : (cK F c).length = c.length :=
  len_mapK (intCast F.toOrderedRing) c

theorem eval_cK_split {α : Type} (F : OField α) (y : α) : ∀ c : List Int,
    evalK F.toCRing y (cK F c) =
      F.add (intCast F.toOrderedRing (headI c)) (F.mul y (evalK F.toCRing y (cK F (tailK c))))
  | [] => by
    show F.zero = F.add F.zero (F.mul y F.zero)
    rw [F.mul_zero, F.add_zero]
  | _ :: _ => rfl

/-- Appended zeros do not change the value. -/
theorem eval_cK_pad {α : Type} (F : OField α) (y : α) : ∀ (n : Nat) (c : List Int),
    evalK F.toCRing y (cK F (padTo n c)) = evalK F.toCRing y (cK F c)
  | 0, _ => rfl
  | n + 1, c => by
    show F.add (intCast F.toOrderedRing (headI c))
      (F.mul y (evalK F.toCRing y (cK F (padTo n (tailK c))))) = _
    rw [eval_cK_pad F y n (tailK c)]
    exact (eval_cK_split F y c).symm

/-- The order of integers is the order of their images. -/
theorem leI_le {α : Type} (F : OField α) : ∀ (a b : Int), leI a b = true →
    F.le (intCast F.toOrderedRing a) (intCast F.toOrderedRing b)
  | Int.ofNat _, Int.ofNat _, h => cast_le F.toOrderedRing (f01 F) (Nat.le_of_ble_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc a, Int.ofNat b, _ => by
    show F.le (F.neg (natCast F.toOrderedRing (a + 1))) (natCast F.toOrderedRing b)
    have t1 := neg_le_neg F.toOrderedRing (cast_nonneg F.toOrderedRing (f01 F) (a + 1))
    rw [neg_zero] at t1
    exact F.le_trans t1 (cast_nonneg F.toOrderedRing (f01 F) b)
  | Int.negSucc _, Int.negSucc _, h =>
    neg_le_neg F.toOrderedRing (cast_le F.toOrderedRing (f01 F)
      (Nat.succ_le_succ (Nat.le_of_ble_eq_true h)))

/-- `a + 1 ≤ b` for integers gives a strict inequality of the images. -/
theorem leI_lt {α : Type} (F : OField α) (a b : Int) (h : leI (Int.add a (Int.ofNat 1)) b = true) :
    Lt F (intCast F.toOrderedRing a) (intCast F.toOrderedRing b) := fun hle => by
  have t := leI_le F _ _ h
  rw [cast_iadd] at t
  have t3 : F.le (F.add (intCast F.toOrderedRing a) (natCast F.toOrderedRing 1))
      (F.add (intCast F.toOrderedRing a) F.zero) := by
    rw [F.add_zero]
    exact F.le_trans t hle
  exact cast_ne F 0 (F.le_antisymm (le_cancel_left F.toOrderedRing _ t3)
    (cast_nonneg F.toOrderedRing (f01 F) 1))

theorem eqI_eq : ∀ (a b : Int), eqI a b = true → a = b
  | Int.ofNat _, Int.ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc _, Int.ofNat _, h => Bool.noConfusion h
  | Int.negSucc _, Int.negSucc _, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

/-- A positive natural number has a positive image. -/
theorem cast_pos {α : Type} (F : OField α) (k : Nat) : Lt F F.zero (natCast F.toOrderedRing (k + 1)) :=
  cast_lt F (a := 0) (b := k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- A product with a positive factor is nonnegative only if the other factor is. -/
theorem nonneg_of_pos_mul {α : Type} (F : OField α) {p x : α} (hp : Lt F F.zero p)
    (h : F.le F.zero (F.mul p x)) : F.le F.zero x := by
  have t := F.mul_nonneg (inv_nonneg F hp) h
  rw [← F.mul_assoc, inv_mul F p (ne_of_pos F hp), F.one_mul] at t
  exact t

/-- A positive factor can be removed from both sides. -/
theorem le_of_pos_mul {α : Type} (F : OField α) {p x y : α} (hp : Lt F F.zero p)
    (h : F.le (F.mul p x) (F.mul p y)) : F.le x y := by
  have t := F.nonneg_sub_of_le h
  have e : F.sub (F.mul p y) (F.mul p x) = F.mul p (F.sub y x) :=
    (Core.RingNF.ring_eq F.toCRing [p, y, x] (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 2))) (E.m (E.v 0) (E.s (E.v 1) (E.v 2))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing (nonneg_of_pos_mul F hp t)

/-! ## 2. The Chebyshev step and its inverse -/

/-- The first-kind value before `(T, V)`: `z T + s V`. -/
def backT {α : Type} (R : CRing α) (z s T V : α) : α := R.add (R.mul z T) (R.mul s V)

/-- The second-kind value before `(T, V)`: `z V - T`. -/
def backV {α : Type} (R : CRing α) (z T V : α) : α := R.sub (R.mul z V) T

theorem step_back {α : Type} (R : CRing α) (z T V : α) :
    stepT R z (R.sub R.one (R.mul z z)) (backT R z (R.sub R.one (R.mul z z)) T V) (backV R z T V) = T ∧
      stepV R z (backT R z (R.sub R.one (R.mul z z)) T V) (backV R z T V) = V :=
  ⟨(Core.RingNF.ring_eq R [z, T, V] (E.s (E.m (E.v 0) (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.v 2)))) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.s (E.m (E.v 0) (E.v 2)) (E.v 1)))) (E.v 1) (by decide +kernel)),
    (Core.RingNF.ring_eq R [z, T, V] (E.a (E.m (E.v 0) (E.s (E.m (E.v 0) (E.v 2)) (E.v 1))) (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.v 2)))) (E.v 2) (by decide +kernel))⟩

theorem back_step {α : Type} (R : CRing α) (z T V : α) :
    backT R z (R.sub R.one (R.mul z z)) (stepT R z (R.sub R.one (R.mul z z)) T V) (stepV R z T V) = T ∧
      backV R z (stepT R z (R.sub R.one (R.mul z z)) T V) (stepV R z T V) = V :=
  ⟨(Core.RingNF.ring_eq R [z, T, V] (E.a (E.m (E.v 0) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.v 2)))) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.a (E.m (E.v 0) (E.v 2)) (E.v 1)))) (E.v 1) (by decide +kernel)),
    (Core.RingNF.ring_eq R [z, T, V] (E.s (E.m (E.v 0) (E.a (E.m (E.v 0) (E.v 2)) (E.v 1))) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.v 2)))) (E.v 2) (by decide +kernel))⟩

theorem chebFrom_cons {α : Type} (O : OrderedRing α) (z s T V : α) (c : Int) (cs : List Int) :
    chebFrom O z s T V (c :: cs) =
      O.add (O.mul (intCast O c) T) (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) cs) :=
  rfl

theorem chebFrom_addK {α : Type} (O : OrderedRing α) (z s : α) : ∀ (a b : List Int) (T V : α),
    chebFrom O z s T V (addK intRing a b) = O.add (chebFrom O z s T V a) (chebFrom O z s T V b)
  | [], _, _, _ => (O.zero_add _).symm
  | _ :: _, [], _, _ => (O.add_zero _).symm
  | a :: as, b :: bs, T, V => by
    show O.add (O.mul (intCast O (Int.add a b)) T)
        (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) (addK intRing as bs)) =
      O.add (O.add (O.mul (intCast O a) T)
          (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) as))
        (O.add (O.mul (intCast O b) T)
          (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) bs))
    rw [chebFrom_addK O z s as bs, cast_iadd]
    exact (Core.RingNF.ring_eq O.toCRing [intCast O a, intCast O b, T, chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) as, chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) bs] (E.a (E.m (E.a (E.v 0) (E.v 1)) (E.v 2)) (E.a (E.v 3) (E.v 4))) (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.v 3)) (E.a (E.m (E.v 1) (E.v 2)) (E.v 4))) (by decide +kernel))

theorem chebFrom_scaleK {α : Type} (O : OrderedRing α) (z s : α) (c : Int) : ∀ (a : List Int) (T V : α),
    chebFrom O z s T V (scaleK intRing c a) = O.mul (intCast O c) (chebFrom O z s T V a)
  | [], _, _ => (O.mul_zero _).symm
  | a :: as, T, V => by
    show O.add (O.mul (intCast O (Int.mul c a)) T)
        (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) (scaleK intRing c as)) =
      O.mul (intCast O c) (O.add (O.mul (intCast O a) T)
        (chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) as))
    rw [chebFrom_scaleK O z s c as, cast_imul]
    exact (Core.RingNF.ring_eq O.toCRing [intCast O c, intCast O a, T, chebFrom O z s (stepT O.toCRing z s T V) (stepV O.toCRing z T V) as] (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 0) (E.v 3))) (E.m (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.v 3))) (by decide +kernel))

/-- `2 z Σ c_k T_k = Σ c_k T_(k+1) + Σ c_k T_(k-1)` from any state. -/
theorem chebFrom_double {α : Type} (O : OrderedRing α) (z : α) : ∀ (cs : List Int) (T V : α),
    O.mul (O.add z z) (chebFrom O z (O.sub O.one (O.mul z z)) T V cs) =
      O.add (chebFrom O z (O.sub O.one (O.mul z z))
          (stepT O.toCRing z (O.sub O.one (O.mul z z)) T V) (stepV O.toCRing z T V) cs)
        (chebFrom O z (O.sub O.one (O.mul z z))
          (backT O.toCRing z (O.sub O.one (O.mul z z)) T V) (backV O.toCRing z T V) cs)
  | [], _, _ => by
    show O.mul (O.add z z) O.zero = O.add O.zero O.zero
    rw [O.mul_zero, O.add_zero]
  | c :: cs, T, V => by
    have ih := chebFrom_double O z cs (stepT O.toCRing z (O.sub O.one (O.mul z z)) T V)
      (stepV O.toCRing z T V)
    rw [(back_step O.toCRing z T V).1, (back_step O.toCRing z T V).2] at ih
    rw [chebFrom_cons, chebFrom_cons, chebFrom_cons, (step_back O.toCRing z T V).1,
      (step_back O.toCRing z T V).2,
      O.left_distrib (O.add z z) (O.mul (intCast O c) T), ih]
    exact (Core.RingNF.ring_eq O.toCRing [z, intCast O c, T, V, chebFrom O z (O.sub O.one (O.mul z z))
          (stepT O.toCRing z (O.sub O.one (O.mul z z))
            (stepT O.toCRing z (O.sub O.one (O.mul z z)) T V) (stepV O.toCRing z T V))
          (stepV O.toCRing z (stepT O.toCRing z (O.sub O.one (O.mul z z)) T V) (stepV O.toCRing z T V)) cs, chebFrom O z (O.sub O.one (O.mul z z)) T V cs] (E.a (E.m (E.a (E.v 0) (E.v 0)) (E.m (E.v 1) (E.v 2))) (E.a (E.v 4) (E.v 5))) (E.a (E.a (E.m (E.v 1) (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.v 3)))) (E.v 4)) (E.a (E.m (E.v 1) (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) (E.v 3)))) (E.v 5))) (by decide +kernel))

/-! ## 3. Half lists as Chebyshev sums -/

/-- `Σ_k t_k T_(k+1)(z)`. -/
def upSum {α : Type} (O : OrderedRing α) (z : α) (t : List Int) : α :=
  chebFrom O z (O.sub O.one (O.mul z z))
    (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero) (stepV O.toCRing z O.one O.zero) t

/-- `Σ_k t_k T_(k+2)(z)`. -/
def up2Sum {α : Type} (O : OrderedRing α) (z : α) (t : List Int) : α :=
  chebFrom O z (O.sub O.one (O.mul z z))
    (stepT O.toCRing z (O.sub O.one (O.mul z z))
      (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero) (stepV O.toCRing z O.one O.zero))
    (stepV O.toCRing z (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero)
      (stepV O.toCRing z O.one O.zero)) t

/-- The value `l_0 + Σ_k 2 l_k T_k(z)` of a half list. -/
def halfSum {α : Type} (O : OrderedRing α) (z : α) : List Int → α
  | [] => O.zero
  | l0 :: t => O.add (intCast O l0) (O.add (upSum O z t) (upSum O z t))

theorem upSum_addK {α : Type} (O : OrderedRing α) (z : α) (a b : List Int) :
    upSum O z (addK intRing a b) = O.add (upSum O z a) (upSum O z b) :=
  chebFrom_addK O z _ a b _ _

theorem upSum_scaleK {α : Type} (O : OrderedRing α) (z : α) (c : Int) (a : List Int) :
    upSum O z (scaleK intRing c a) = O.mul (intCast O c) (upSum O z a) :=
  chebFrom_scaleK O z _ c a _ _

/-- The certificate list of a half list has the value of the half list. -/
theorem halfSum_dbl {α : Type} (O : OrderedRing α) (z : α) : ∀ l : List Int,
    chebSum O z (dblK l) = halfSum O z l
  | [] => rfl
  | l0 :: t => by
    show O.add (O.mul (intCast O l0) O.one) (upSum O z (scaleK intRing (Int.ofNat 2) t)) =
      O.add (intCast O l0) (O.add (upSum O z t) (upSum O z t))
    rw [upSum_scaleK]
    show O.add (O.mul (intCast O l0) O.one) (O.mul (O.add (O.add O.zero O.one) O.one) (upSum O z t)) = _
    exact (Core.RingNF.ring_eq O.toCRing [intCast O l0, upSum O z t] (E.a (E.m (E.v 0) E.o) (E.m (E.a (E.a E.z E.o) E.o) (E.v 1))) (E.a (E.v 0) (E.a (E.v 1) (E.v 1))) (by decide +kernel))

theorem halfSum_addK {α : Type} (O : OrderedRing α) (z : α) : ∀ a b : List Int,
    halfSum O z (addK intRing a b) = O.add (halfSum O z a) (halfSum O z b)
  | [], _ => (O.zero_add _).symm
  | _ :: _, [] => (O.add_zero _).symm
  | a :: as, b :: bs => by
    show O.add (intCast O (Int.add a b))
        (O.add (upSum O z (addK intRing as bs)) (upSum O z (addK intRing as bs))) =
      O.add (O.add (intCast O a) (O.add (upSum O z as) (upSum O z as)))
        (O.add (intCast O b) (O.add (upSum O z bs) (upSum O z bs)))
    rw [upSum_addK, cast_iadd]
    exact (Core.RingNF.ring_eq O.toCRing [intCast O a, intCast O b, upSum O z as, upSum O z bs] (E.a (E.a (E.v 0) (E.v 1)) (E.a (E.a (E.v 2) (E.v 3)) (E.a (E.v 2) (E.v 3)))) (E.a (E.a (E.v 0) (E.a (E.v 2) (E.v 2))) (E.a (E.v 1) (E.a (E.v 3) (E.v 3)))) (by decide +kernel))

theorem halfSum_scaleK {α : Type} (O : OrderedRing α) (z : α) (c : Int) : ∀ a : List Int,
    halfSum O z (scaleK intRing c a) = O.mul (intCast O c) (halfSum O z a)
  | [] => (O.mul_zero _).symm
  | a :: as => by
    show O.add (intCast O (Int.mul c a))
        (O.add (upSum O z (scaleK intRing c as)) (upSum O z (scaleK intRing c as))) =
      O.mul (intCast O c) (O.add (intCast O a) (O.add (upSum O z as) (upSum O z as)))
    rw [upSum_scaleK, cast_imul]
    exact (Core.RingNF.ring_eq O.toCRing [intCast O c, intCast O a, upSum O z as] (E.a (E.m (E.v 0) (E.v 1)) (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 0) (E.v 2)))) (E.m (E.v 0) (E.a (E.v 1) (E.a (E.v 2) (E.v 2)))) (by decide +kernel))

theorem halfSum_single {α : Type} (O : OrderedRing α) (z : α) (c : Int) :
    halfSum O z [c] = intCast O c := by
  show O.add (intCast O c) (O.add O.zero O.zero) = intCast O c
  rw [O.add_zero, O.add_zero]

theorem halfSum_lcDn {α : Type} (O : OrderedRing α) (z : α) : ∀ t : List Int,
    halfSum O z (lcDn t) =
      O.add (chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero t)
        (chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero t)
  | [] => (O.add_zero O.zero).symm
  | a :: as => by
    show O.add (intCast O (Int.add a a)) (O.add (upSum O z as) (upSum O z as)) =
      O.add (O.add (O.mul (intCast O a) O.one) (upSum O z as))
        (O.add (O.mul (intCast O a) O.one) (upSum O z as))
    rw [cast_iadd]
    exact (Core.RingNF.ring_eq O.toCRing [intCast O a, upSum O z as] (E.a (E.a (E.v 0) (E.v 0)) (E.a (E.v 1) (E.v 1))) (E.a (E.a (E.m (E.v 0) E.o) (E.v 1)) (E.a (E.m (E.v 0) E.o) (E.v 1))) (by decide +kernel))

/-- The half list of the product with `x + 1/x` has `2 z` times the value. -/
theorem halfSum_lcM {α : Type} (O : OrderedRing α) (z : α) : ∀ l : List Int,
    halfSum O z (lcM l) = O.mul (O.add z z) (halfSum O z l)
  | [] => (O.mul_zero _).symm
  | l0 :: t => by
    have d := chebFrom_double O z t (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero)
      (stepV O.toCRing z O.one O.zero)
    rw [(back_step O.toCRing z O.one O.zero).1, (back_step O.toCRing z O.one O.zero).2] at d
    have d' : O.mul (O.add z z) (upSum O z t) =
        O.add (up2Sum O z t) (chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero t) := d
    have e : O.mul (O.add z z) (O.add (intCast O l0) (O.add (upSum O z t) (upSum O z t))) =
        O.add (O.mul (O.add z z) (intCast O l0))
          (O.add (O.mul (O.add z z) (upSum O z t)) (O.mul (O.add z z) (upSum O z t))) :=
      (Core.RingNF.ring_eq O.toCRing [O.add z z, intCast O l0, upSum O z t] (E.m (E.v 0) (E.a (E.v 1) (E.a (E.v 2) (E.v 2)))) (E.a (E.m (E.v 0) (E.v 1)) (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 0) (E.v 2)))) (by decide +kernel))
    show halfSum O z (addK intRing (Int.ofNat 0 :: l0 :: t) (lcDn t)) =
      O.mul (O.add z z) (O.add (intCast O l0) (O.add (upSum O z t) (upSum O z t)))
    rw [halfSum_addK, halfSum_lcDn, e, d']
    show O.add (O.add O.zero
          (O.add (O.add (O.mul (intCast O l0) (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero))
              (up2Sum O z t))
            (O.add (O.mul (intCast O l0) (stepT O.toCRing z (O.sub O.one (O.mul z z)) O.one O.zero))
              (up2Sum O z t))))
        (O.add (chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero t)
          (chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero t)) = _
    exact (Core.RingNF.ring_eq O.toCRing [z, intCast O l0, up2Sum O z t, chebFrom O z (O.sub O.one (O.mul z z)) O.one O.zero t] (E.a (E.a E.z (E.a (E.a (E.m (E.v 1) (E.s (E.m (E.v 0) E.o) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) E.z))) (E.v 2)) (E.a (E.m (E.v 1) (E.s (E.m (E.v 0) E.o) (E.m (E.s E.o (E.m (E.v 0) (E.v 0))) E.z))) (E.v 2)))) (E.a (E.v 3) (E.v 3))) (E.a (E.m (E.a (E.v 0) (E.v 0)) (E.v 1)) (E.a (E.a (E.v 2) (E.v 3)) (E.a (E.v 2) (E.v 3)))) (by decide +kernel))

/-! ## 4. The certificate of a polynomial -/

/-- The half list of the Horner scheme has the value `4^n r(Z)`, `4 Z = w (2 z + s2)`. -/
theorem lcH_sem {α : Type} (O : OrderedRing α) (w s2 : Int) (z Z : α)
    (hZ : O.mul (intCast O (Int.ofNat 4)) Z = O.mul (intCast O w) (O.add (O.add z z) (intCast O s2))) :
    ∀ r : List Int, O.mul (intCast O (Int.ofNat 4)) (halfSum O z (lcH w s2 r).1) =
      O.mul (intCast O (lcH w s2 r).2) (evalK O.toCRing Z (mapK (intCast O) r))
  | [] => by
    show O.mul (intCast O (Int.ofNat 4)) O.zero = O.mul (intCast O (Int.ofNat 1)) O.zero
    rw [O.mul_zero, O.mul_zero]
  | v :: vs => by
    have ih := lcH_sem O w s2 z Z hZ vs
    show O.mul (intCast O (Int.ofNat 4)) (halfSum O z (addK intRing (scaleK intRing w
        (addK intRing (lcM (lcH w s2 vs).1) (scaleK intRing s2 (lcH w s2 vs).1)))
        [Int.mul (lcH w s2 vs).2 v])) =
      O.mul (intCast O (Int.mul (lcH w s2 vs).2 (Int.ofNat 4)))
        (O.add (intCast O v) (O.mul Z (evalK O.toCRing Z (mapK (intCast O) vs))))
    rw [halfSum_addK, halfSum_scaleK, halfSum_addK, halfSum_lcM, halfSum_scaleK, halfSum_single,
      cast_imul, cast_imul]
    have e1 : O.mul (intCast O (Int.ofNat 4))
        (O.add (O.mul (intCast O w) (O.add (O.mul (O.add z z) (halfSum O z (lcH w s2 vs).1))
            (O.mul (intCast O s2) (halfSum O z (lcH w s2 vs).1))))
          (O.mul (intCast O (lcH w s2 vs).2) (intCast O v))) =
        O.add (O.mul (O.mul (intCast O w) (O.add (O.add z z) (intCast O s2)))
            (O.mul (intCast O (Int.ofNat 4)) (halfSum O z (lcH w s2 vs).1)))
          (O.mul (O.mul (intCast O (Int.ofNat 4)) (intCast O (lcH w s2 vs).2)) (intCast O v)) :=
      (Core.RingNF.ring_eq O.toCRing [intCast O (Int.ofNat 4), intCast O w, O.add z z, halfSum O z (lcH w s2 vs).1, intCast O s2, intCast O (lcH w s2 vs).2, intCast O v] (E.m (E.v 0) (E.a (E.m (E.v 1) (E.a (E.m (E.v 2) (E.v 3)) (E.m (E.v 4) (E.v 3)))) (E.m (E.v 5) (E.v 6)))) (E.a (E.m (E.m (E.v 1) (E.a (E.v 2) (E.v 4))) (E.m (E.v 0) (E.v 3))) (E.m (E.m (E.v 0) (E.v 5)) (E.v 6))) (by decide +kernel))
    rw [e1, ← hZ, ih]
    exact (Core.RingNF.ring_eq O.toCRing [intCast O (Int.ofNat 4), Z, intCast O (lcH w s2 vs).2, evalK O.toCRing Z (mapK (intCast O) vs), intCast O v] (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.v 4))) (E.m (E.m (E.v 2) (E.v 0)) (E.a (E.v 4) (E.m (E.v 1) (E.v 3)))) (by decide +kernel))

theorem lcH_pos {α : Type} (F : OField α) (w s2 : Int) : ∀ r : List Int,
    Lt F F.zero (intCast F.toOrderedRing (lcH w s2 r).2)
  | [] => cast_pos F 0
  | v :: vs => by
    show Lt F F.zero (intCast F.toOrderedRing (Int.mul (lcH w s2 vs).2 (Int.ofNat 4)))
    rw [cast_imul]
    exact mul_pos F (lcH_pos F w s2 vs) (cast_pos F 3)

/-- A certificate that is nonnegative at `z` makes the polynomial nonnegative at `Z`. -/
theorem cert_nonneg {α : Type} (F : OField α) (w s2 : Int) (r : List Int) (z Z : α)
    (hZ : F.mul (intCast F.toOrderedRing (Int.ofNat 4)) Z =
      F.mul (intCast F.toOrderedRing w) (F.add (F.add z z) (intCast F.toOrderedRing s2)))
    (hc : F.le F.zero (chebSum F.toOrderedRing z (chebL w s2 r))) :
    F.le F.zero (evalK F.toCRing Z (cK F r)) := by
  have h1 : F.le F.zero (halfSum F.toOrderedRing z (lcH w s2 r).1) := by
    rw [← halfSum_dbl]
    exact hc
  have h2 : F.le F.zero (F.mul (intCast F.toOrderedRing (Int.ofNat 4))
      (halfSum F.toOrderedRing z (lcH w s2 r).1)) := F.mul_nonneg (lt_le F (cast_pos F 3)) h1
  rw [lcH_sem F.toOrderedRing w s2 z Z hZ r] at h2
  exact nonneg_of_pos_mul F (lcH_pos F w s2 r) h2

/-- A certificate with `s2 = -2`: the polynomial is nonnegative on `[-w, 0]`. -/
theorem cert_left {α : Type} (F : OField α) (w : Int) (r : List Int)
    (hw : Lt F F.zero (intCast F.toOrderedRing w))
    (hc : ∀ z, F.le (F.mul z z) F.one →
      F.le F.zero (chebSum F.toOrderedRing z (chebL w (Int.negSucc 1) r)))
    (Z : α) (h1 : F.le (F.neg (intCast F.toOrderedRing w)) Z) (h2 : F.le Z F.zero) :
    F.le F.zero (evalK F.toCRing Z (cK F r)) := by
  have hWi := F.mul_inv (intCast F.toOrderedRing w) (ne_of_pos F hw)
  have hi := inv_nonneg F hw
  have e : F.mul (intCast F.toOrderedRing w)
      (F.add (F.add (F.add F.one (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))))
          (F.add F.one (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w)))))
        (intCast F.toOrderedRing (Int.negSucc 1))) =
      F.mul (F.mul (intCast F.toOrderedRing w) (F.inv (intCast F.toOrderedRing w)))
        (F.mul (intCast F.toOrderedRing (Int.ofNat 4)) Z) :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing w, F.inv (intCast F.toOrderedRing w), Z] (E.m (E.v 0) (E.a (E.a (E.a E.o (E.m (E.a (E.v 2) (E.v 2)) (E.v 1))) (E.a E.o (E.m (E.a (E.v 2) (E.v 2)) (E.v 1)))) (E.g (E.a (E.a E.z E.o) E.o)))) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.a (E.a (E.a (E.a E.z E.o) E.o) E.o) E.o) (E.v 2))) (by decide +kernel))
  rw [hWi, F.one_mul] at e
  have hnZ : F.le F.zero (F.neg Z) := by
    have t := neg_le_neg F.toOrderedRing h2
    rw [neg_zero] at t
    exact t
  have p1 : F.le F.zero (F.mul (F.add (F.neg Z) (F.neg Z)) (F.inv (intCast F.toOrderedRing w))) := by
    have t := add_le_add F.toOrderedRing hnZ hnZ
    rw [F.add_zero] at t
    exact F.mul_nonneg t hi
  have hs := F.nonneg_sub_of_le h1
  have e2 : F.mul (F.add (F.sub Z (F.neg (intCast F.toOrderedRing w))) (F.sub Z (F.neg (intCast F.toOrderedRing w))))
      (F.inv (intCast F.toOrderedRing w)) =
      F.add (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w)))
        (F.add (F.mul (intCast F.toOrderedRing w) (F.inv (intCast F.toOrderedRing w)))
          (F.mul (intCast F.toOrderedRing w) (F.inv (intCast F.toOrderedRing w)))) :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing w, F.inv (intCast F.toOrderedRing w), Z] (E.m (E.a (E.s (E.v 2) (E.g (E.v 0))) (E.s (E.v 2) (E.g (E.v 0)))) (E.v 1)) (E.a (E.m (E.a (E.v 2) (E.v 2)) (E.v 1)) (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 1)))) (by decide +kernel))
  rw [hWi] at e2
  have p2 : F.le F.zero (F.add (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) (F.add F.one F.one)) := by
    rw [← e2]
    have t := add_le_add F.toOrderedRing hs hs
    rw [F.add_zero] at t
    exact F.mul_nonneg t hi
  have e3 : F.sub F.one (F.mul (F.add F.one (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))))
      (F.add F.one (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))))) =
      F.mul (F.mul (F.add (F.neg Z) (F.neg Z)) (F.inv (intCast F.toOrderedRing w)))
        (F.add (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) (F.add F.one F.one)) :=
    (Core.RingNF.ring_eq F.toCRing [Z, F.inv (intCast F.toOrderedRing w)] (E.s E.o (E.m (E.a E.o (E.m (E.a (E.v 0) (E.v 0)) (E.v 1))) (E.a E.o (E.m (E.a (E.v 0) (E.v 0)) (E.v 1))))) (E.m (E.m (E.a (E.g (E.v 0)) (E.g (E.v 0))) (E.v 1)) (E.a (E.m (E.a (E.v 0) (E.v 0)) (E.v 1)) (E.a E.o E.o))) (by decide +kernel))
  have hz : F.le (F.mul (F.add F.one (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))))
      (F.add F.one (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))))) F.one :=
    le_of_sub_nonneg F.toOrderedRing (by
      rw [e3]
      exact F.mul_nonneg p1 p2)
  exact cert_nonneg F w (Int.negSucc 1) r _ Z e.symm (hc _ hz)

/-- A certificate with `s2 = 2`: the polynomial is nonnegative on `[0, w]`. -/
theorem cert_right {α : Type} (F : OField α) (w : Int) (r : List Int)
    (hw : Lt F F.zero (intCast F.toOrderedRing w))
    (hc : ∀ z, F.le (F.mul z z) F.one →
      F.le F.zero (chebSum F.toOrderedRing z (chebL w (Int.ofNat 2) r)))
    (Z : α) (h1 : F.le F.zero Z) (h2 : F.le Z (intCast F.toOrderedRing w)) :
    F.le F.zero (evalK F.toCRing Z (cK F r)) := by
  have hWi := F.mul_inv (intCast F.toOrderedRing w) (ne_of_pos F hw)
  have hi := inv_nonneg F hw
  have e : F.mul (intCast F.toOrderedRing w)
      (F.add (F.add (F.sub (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) F.one)
          (F.sub (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) F.one))
        (intCast F.toOrderedRing (Int.ofNat 2))) =
      F.mul (F.mul (intCast F.toOrderedRing w) (F.inv (intCast F.toOrderedRing w)))
        (F.mul (intCast F.toOrderedRing (Int.ofNat 4)) Z) :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing w, F.inv (intCast F.toOrderedRing w), Z] (E.m (E.v 0) (E.a (E.a (E.s (E.m (E.a (E.v 2) (E.v 2)) (E.v 1)) E.o) (E.s (E.m (E.a (E.v 2) (E.v 2)) (E.v 1)) E.o)) (E.a (E.a E.z E.o) E.o))) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.a (E.a (E.a (E.a E.z E.o) E.o) E.o) E.o) (E.v 2))) (by decide +kernel))
  rw [hWi, F.one_mul] at e
  have p1 : F.le F.zero (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) := by
    have t := add_le_add F.toOrderedRing h1 h1
    rw [F.add_zero] at t
    exact F.mul_nonneg t hi
  have hs := F.nonneg_sub_of_le h2
  have e2 : F.mul (F.add (F.sub (intCast F.toOrderedRing w) Z) (F.sub (intCast F.toOrderedRing w) Z))
      (F.inv (intCast F.toOrderedRing w)) =
      F.sub (F.add (F.mul (intCast F.toOrderedRing w) (F.inv (intCast F.toOrderedRing w)))
          (F.mul (intCast F.toOrderedRing w) (F.inv (intCast F.toOrderedRing w))))
        (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing w, F.inv (intCast F.toOrderedRing w), Z] (E.m (E.a (E.s (E.v 0) (E.v 2)) (E.s (E.v 0) (E.v 2))) (E.v 1)) (E.s (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 1))) (E.m (E.a (E.v 2) (E.v 2)) (E.v 1))) (by decide +kernel))
  rw [hWi] at e2
  have p2 : F.le F.zero (F.sub (F.add F.one F.one) (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w)))) := by
    rw [← e2]
    have t := add_le_add F.toOrderedRing hs hs
    rw [F.add_zero] at t
    exact F.mul_nonneg t hi
  have e3 : F.sub F.one (F.mul (F.sub (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) F.one)
      (F.sub (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) F.one)) =
      F.mul (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w)))
        (F.sub (F.add F.one F.one) (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w)))) :=
    (Core.RingNF.ring_eq F.toCRing [Z, F.inv (intCast F.toOrderedRing w)] (E.s E.o (E.m (E.s (E.m (E.a (E.v 0) (E.v 0)) (E.v 1)) E.o) (E.s (E.m (E.a (E.v 0) (E.v 0)) (E.v 1)) E.o))) (E.m (E.m (E.a (E.v 0) (E.v 0)) (E.v 1)) (E.s (E.a E.o E.o) (E.m (E.a (E.v 0) (E.v 0)) (E.v 1)))) (by decide +kernel))
  have hz : F.le (F.mul (F.sub (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) F.one)
      (F.sub (F.mul (F.add Z Z) (F.inv (intCast F.toOrderedRing w))) F.one)) F.one :=
    le_of_sub_nonneg F.toOrderedRing (by
      rw [e3]
      exact F.mul_nonneg p1 p2)
  exact cert_nonneg F w (Int.ofNat 2) r _ Z e.symm (hc _ hz)

end Core.ChebSem

-- [trism-project] module Core.JumpCalc

/-!
# Core.JumpCalc — L0 monotonicity and convexity of functions given by their jumps

A list of jumps `(δ_k, E_k)` is the function `y ↦ Σ_(δ_k ≤ y) E_k(y - δ_k)`: a piecewise
polynomial that changes by the polynomial `E_k` at `δ_k`. Its derivative away from the points
`δ_k` is the function of the list `(δ_k, E_k')`.

The module proves, without limits:

* `jump_mono`: if every jump inside an interval is upward (`E_k(0) ≥ 0`) and the derivative is
  nonnegative at the points of the interval outside a finite list, the function does not
  decrease on the interval;
* `second_diff`: if the function is continuous, the jumps of its derivative are upward and its
  second derivative is nonnegative outside a finite list, then
  `2 Ψ(y) ≤ Ψ(y + ε) + Ψ(y - ε)`;
* `corr_reflect`: the overlap integral at `-z` is minus the overlap integral with the two
  polynomials exchanged.
-/

namespace Core.JumpCalc

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.AcorrCert

/-! ## 1. Functions of lists of jumps -/

/-- `v` when the gate is open, zero otherwise. -/
def gate {α : Type} (F : OField α) (b : Bool) (v : α) : α :=
  match b with
  | true => v
  | false => F.zero

/-- The function `y ↦ Σ_(δ_k ≤ y) E_k(y - δ_k)` of a list of jumps `(δ_k, E_k)`. -/
def evalJ {α : Type} (F : OField α) (l : List (α × List α)) (y : α) : α :=
  sumL F.toCRing l (fun j => gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) j.2))

/-- The jumps of the derivative. -/
def derJ {α : Type} (F : OField α) : List (α × List α) → List (α × List α)
  | [] => []
  | j :: js => (j.1, derivK F.toOrderedRing j.2) :: derJ F js

/-- Membership in a list. -/
def Mem {β : Type} (x : β) : List β → Prop
  | [] => False
  | b :: bs => x = b ∨ Mem x bs

theorem mem_all {β : Type} {P : β → Prop} : ∀ (l : List β), All P l → ∀ x, Mem x l → P x
  | [], _, _, h => False.elim h
  | _ :: bs, ha, x, h =>
    Or.elim h (fun e => Eq.subst (motive := fun z => P z) e.symm ha.1) (fun h2 => mem_all bs ha.2 x h2)

theorem All_app {β : Type} {P : β → Prop} : ∀ (a b : List β), All P a → All P b → All P (app a b)
  | [], _, _, hb => hb
  | _ :: as, b, ha, hb => ⟨ha.1, All_app as b ha.2 hb⟩

theorem gate_neg {α : Type} (F : OField α) : ∀ (b : Bool) (v : α), gate F b (F.neg v) = F.neg (gate F b v)
  | true, _ => rfl
  | false, _ => (neg_zero F.toCRing).symm

theorem evalJ_app {α : Type} (F : OField α) (y : α) : ∀ (a b : List (α × List α)),
    evalJ F (app a b) y = F.add (evalJ F a y) (evalJ F b y)
  | [], _ => (F.zero_add _).symm
  | j :: js, b => by
    show F.add (gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) j.2)) (evalJ F (app js b) y) =
      F.add (F.add (gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) j.2)) (evalJ F js y)) (evalJ F b y)
    rw [evalJ_app F y js b, F.add_assoc]

/-- The jumps moved left by `ε`: the function `y ↦ Ψ(y + ε)`. -/
def shiftJ {α : Type} (F : OField α) (ε : α) : List (α × List α) → List (α × List α)
  | [] => []
  | j :: js => (F.sub j.1 ε, j.2) :: shiftJ F ε js

/-- The opposite jumps. -/
def negJ {α : Type} (F : OField α) : List (α × List α) → List (α × List α)
  | [] => []
  | j :: js => (j.1, negK F.toCRing j.2) :: negJ F js

theorem leB_shift {α : Type} (F : OField α) (a ε y : α) : F.leB (F.sub a ε) y = F.leB a (F.add y ε) := by
  have t := leB_sub F a (F.add y ε) ε
  have e : F.sub (F.add y ε) ε = y := (Core.RingNF.ring_eq F.toCRing [y, ε] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
  rw [e] at t
  exact t

theorem evalJ_shiftJ {α : Type} (F : OField α) (ε y : α) : ∀ l : List (α × List α),
    evalJ F (shiftJ F ε l) y = evalJ F l (F.add y ε)
  | [] => rfl
  | j :: js => by
    show F.add (gate F (F.leB (F.sub j.1 ε) y) (evalK F.toCRing (F.sub y (F.sub j.1 ε)) j.2))
        (evalJ F (shiftJ F ε js) y) =
      F.add (gate F (F.leB j.1 (F.add y ε)) (evalK F.toCRing (F.sub (F.add y ε) j.1) j.2))
        (evalJ F js (F.add y ε))
    have e : F.sub y (F.sub j.1 ε) = F.sub (F.add y ε) j.1 :=
      (Core.RingNF.ring_eq F.toCRing [y, j.1, ε] (E.s (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.a (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel))
    rw [leB_shift, e, evalJ_shiftJ F ε y js]

theorem evalJ_negJ {α : Type} (F : OField α) (y : α) : ∀ l : List (α × List α),
    evalJ F (negJ F l) y = F.neg (evalJ F l y)
  | [] => (neg_zero F.toCRing).symm
  | j :: js => by
    show F.add (gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) (negK F.toCRing j.2)))
        (evalJ F (negJ F js) y) =
      F.neg (F.add (gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) j.2)) (evalJ F js y))
    rw [eval_negK, gate_neg, evalJ_negJ F y js, neg_add_distrib]

theorem derJ_app {α : Type} (F : OField α) : ∀ (a b : List (α × List α)),
    derJ F (app a b) = app (derJ F a) (derJ F b)
  | [], _ => rfl
  | j :: js, b => congrArg ((j.1, derivK F.toOrderedRing j.2) :: ·) (derJ_app F js b)

theorem derJ_shiftJ {α : Type} (F : OField α) (ε : α) : ∀ l : List (α × List α),
    derJ F (shiftJ F ε l) = shiftJ F ε (derJ F l)
  | [] => rfl
  | j :: js => congrArg ((F.sub j.1 ε, derivK F.toOrderedRing j.2) :: ·) (derJ_shiftJ F ε js)

theorem derivFrom_negK {α : Type} (O : OrderedRing α) : ∀ (a : List α) (k : Nat),
    derivFrom O k (negK O.toCRing a) = negK O.toCRing (derivFrom O k a)
  | [], _ => rfl
  | a :: as, k => by
    show O.mul (natCast O k) (O.neg a) :: derivFrom O (k + 1) (negK O.toCRing as) =
      O.neg (O.mul (natCast O k) a) :: negK O.toCRing (derivFrom O (k + 1) as)
    rw [derivFrom_negK O as (k + 1), O.mul_neg]

theorem derivK_negK {α : Type} (O : OrderedRing α) : ∀ p : List α,
    derivK O (negK O.toCRing p) = negK O.toCRing (derivK O p)
  | [] => rfl
  | _ :: cs => derivFrom_negK O cs 1

theorem derJ_negJ {α : Type} (F : OField α) : ∀ l : List (α × List α),
    derJ F (negJ F l) = negJ F (derJ F l)
  | [] => rfl
  | j :: js => by
    show (j.1, derivK F.toOrderedRing (negK F.toCRing j.2)) :: derJ F (negJ F js) =
      (j.1, negK F.toCRing (derivK F.toOrderedRing j.2)) :: negJ F (derJ F js)
    rw [derivK_negK, derJ_negJ F js]

theorem len_derivK {α : Type} (O : OrderedRing α) : ∀ p : List α, (derivK O p).length ≤ p.length
  | [] => Nat.le_refl 0
  | _ :: cs => Nat.le_trans (Nat.le_of_eq (len_derivFrom O cs 1)) (Nat.le_succ _)

/-! ## 2. A function whose jumps are upward and whose derivative is nonnegative -/

theorem quad_congr_good {α : Type} (F : OField α) {f g : α → α}
    (h : ∀ x, Lt F F.zero x → Lt F x F.one → f x = g x) :
    ∀ pts, Good F pts → quad F.toCRing pts f = quad F.toCRing pts g
  | [], _ => rfl
  | p :: ps, hg => by
    show F.add (F.mul p.2 (f p.1)) (quad F.toCRing ps f) = F.add (F.mul p.2 (g p.1)) (quad F.toCRing ps g)
    rw [h p.1 hg.1.2.1 hg.1.2.2, quad_congr_good F h ps hg.2]

/-- One jump on an interval without its point inside: the value at the left end plus the
    weighted derivative is at most the value at the right end. -/
theorem jump_one {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (u v : α) (huv : Lt F u v)
    (δ : α) (Ej : List α) (hlen : Ej.length ≤ D + 2)
    (hup : Lt F u δ → F.le δ v → F.le F.zero (evalK F.toCRing F.zero Ej))
    (hno : Lt F u δ → Lt F δ v → False) :
    F.le (F.add (gate F (F.leB δ u) (evalK F.toCRing (F.sub u δ) Ej))
        (F.mul (F.sub v u) (quad F.toCRing Q.pts (fun x =>
          gate F (F.leB δ (F.add u (F.mul (F.sub v u) x)))
            (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) δ) (derivK F.toOrderedRing Ej))))))
      (gate F (F.leB δ v) (evalK F.toCRing (F.sub v δ) Ej)) :=
  Or.elim (le_or_lt F δ u)
    (fun hle => by
      have hv : F.le δ v := F.le_trans hle (lt_le F huv)
      have eq : quad F.toCRing Q.pts (fun x =>
            gate F (F.leB δ (F.add u (F.mul (F.sub v u) x)))
              (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) δ) (derivK F.toOrderedRing Ej))) =
          quad F.toCRing Q.pts (fun x =>
            evalK F.toCRing (F.add (F.sub u δ) (F.mul (F.sub (F.sub v δ) (F.sub u δ)) x))
              (derivK F.toOrderedRing Ej)) :=
        quad_congr_good F (fun x hx0 hx1 => by
          have hs := (node_between F huv hx0 hx1).1
          rw [F.le_leB δ _ (F.le_trans hle (lt_le F hs))]
          show evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) δ) (derivK F.toOrderedRing Ej) = _
          have e : F.sub (F.add u (F.mul (F.sub v u) x)) δ =
              F.add (F.sub u δ) (F.mul (F.sub (F.sub v δ) (F.sub u δ)) x) :=
            (Core.RingNF.ring_eq F.toCRing [u, v, x, δ] (E.s (E.a (E.v 0) (E.m (E.s (E.v 1) (E.v 0)) (E.v 2))) (E.v 3)) (E.a (E.s (E.v 0) (E.v 3)) (E.m (E.s (E.s (E.v 1) (E.v 3)) (E.s (E.v 0) (E.v 3))) (E.v 2))) (by decide +kernel))
          rw [e]) Q.pts Q.good
      have ft := ftc F D Q Ej hlen (F.sub u δ) (F.sub v δ)
      have e2 : F.sub (F.sub v δ) (F.sub u δ) = F.sub v u :=
        (Core.RingNF.ring_eq F.toCRing [v, δ, u] (E.s (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 1))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
      rw [eq, F.le_leB δ u hle, F.le_leB δ v hv]
      show F.le (F.add (evalK F.toCRing (F.sub u δ) Ej) (F.mul (F.sub v u) (quad F.toCRing Q.pts (fun x =>
        evalK F.toCRing (F.add (F.sub u δ) (F.mul (F.sub (F.sub v δ) (F.sub u δ)) x))
          (derivK F.toOrderedRing Ej))))) (evalK F.toCRing (F.sub v δ) Ej)
      rw [← e2, ← ft]
      have e3 : F.add (evalK F.toCRing (F.sub u δ) Ej)
          (F.sub (evalK F.toCRing (F.sub v δ) Ej) (evalK F.toCRing (F.sub u δ) Ej)) =
          evalK F.toCRing (F.sub v δ) Ej :=
        (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub u δ) Ej, evalK F.toCRing (F.sub v δ) Ej] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
      rw [e3]
      exact F.le_refl _)
    (fun hlt => by
      have hvd : F.le v δ := Or.elim (le_or_lt F v δ) id (fun h => False.elim (hno hlt h))
      have eq : quad F.toCRing Q.pts (fun x =>
            gate F (F.leB δ (F.add u (F.mul (F.sub v u) x)))
              (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) δ) (derivK F.toOrderedRing Ej))) =
          quad F.toCRing Q.pts (fun _ => F.zero) :=
        quad_congr_good F (fun x hx0 hx1 => by
          have hs := (node_between F huv hx0 hx1).2
          rw [leB_false_of_lt F (lt_of_lt_of_le F hs hvd)]
          rfl) Q.pts Q.good
      rw [eq, quad_zero, F.mul_zero, leB_false_of_lt F hlt]
      show F.le (F.add F.zero F.zero) (gate F (F.leB δ v) (evalK F.toCRing (F.sub v δ) Ej))
      rw [F.add_zero]
      cases hb : F.leB δ v with
      | false => exact F.le_refl _
      | true =>
        have hdv := F.leB_le δ v hb
        have ed : δ = v := F.le_antisymm hdv hvd
        have t := hup hlt hdv
        show F.le F.zero (evalK F.toCRing (F.sub v δ) Ej)
        rw [ed, F.sub_self]
        exact t)

/-- On an interval without points of the jumps inside. -/
theorem jump_mono_base {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (u v : α) (huv : Lt F u v) :
    ∀ (l : List (α × List α)), All (fun j => j.2.length ≤ D + 2) l →
      All (fun j => Lt F u j.1 → F.le j.1 v → F.le F.zero (evalK F.toCRing F.zero j.2)) l →
      All (fun j => Lt F u j.1 → Lt F j.1 v → False) l →
      F.le (F.add (evalJ F l u) (F.mul (F.sub v u) (quad F.toCRing Q.pts (fun x =>
        evalJ F (derJ F l) (F.add u (F.mul (F.sub v u) x)))))) (evalJ F l v)
  | [], _, _, _ => by
    show F.le (F.add F.zero (F.mul (F.sub v u) (quad F.toCRing Q.pts (fun _ => F.zero)))) F.zero
    rw [quad_zero, F.mul_zero, F.add_zero]
    exact F.le_refl _
  | j :: js, hlen, hup, hno => by
    have ih := jump_mono_base F D Q u v huv js hlen.2 hup.2 hno.2
    have h1 := jump_one F D Q u v huv j.1 j.2 hlen.1 hup.1 hno.1
    have eq : quad F.toCRing Q.pts (fun x => evalJ F (derJ F (j :: js)) (F.add u (F.mul (F.sub v u) x))) =
        F.add (quad F.toCRing Q.pts (fun x =>
            gate F (F.leB j.1 (F.add u (F.mul (F.sub v u) x)))
              (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) j.1) (derivK F.toOrderedRing j.2))))
          (quad F.toCRing Q.pts (fun x => evalJ F (derJ F js) (F.add u (F.mul (F.sub v u) x)))) :=
      quad_add F.toCRing
        (fun x => gate F (F.leB j.1 (F.add u (F.mul (F.sub v u) x)))
          (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) j.1) (derivK F.toOrderedRing j.2)))
        (fun x => evalJ F (derJ F js) (F.add u (F.mul (F.sub v u) x))) Q.pts
    rw [eq]
    have t := add_le_add F.toOrderedRing h1 ih
    show F.le (F.add (F.add (gate F (F.leB j.1 u) (evalK F.toCRing (F.sub u j.1) j.2)) (evalJ F js u))
        (F.mul (F.sub v u) (F.add
          (quad F.toCRing Q.pts (fun x =>
            gate F (F.leB j.1 (F.add u (F.mul (F.sub v u) x)))
              (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) j.1) (derivK F.toOrderedRing j.2))))
          (quad F.toCRing Q.pts (fun x => evalJ F (derJ F js) (F.add u (F.mul (F.sub v u) x)))))))
      (F.add (gate F (F.leB j.1 v) (evalK F.toCRing (F.sub v j.1) j.2)) (evalJ F js v))
    have e : F.add (F.add (gate F (F.leB j.1 u) (evalK F.toCRing (F.sub u j.1) j.2)) (evalJ F js u))
        (F.mul (F.sub v u) (F.add
          (quad F.toCRing Q.pts (fun x =>
            gate F (F.leB j.1 (F.add u (F.mul (F.sub v u) x)))
              (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) j.1) (derivK F.toOrderedRing j.2))))
          (quad F.toCRing Q.pts (fun x => evalJ F (derJ F js) (F.add u (F.mul (F.sub v u) x)))))) =
        F.add (F.add (gate F (F.leB j.1 u) (evalK F.toCRing (F.sub u j.1) j.2))
            (F.mul (F.sub v u) (quad F.toCRing Q.pts (fun x =>
              gate F (F.leB j.1 (F.add u (F.mul (F.sub v u) x)))
                (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) j.1) (derivK F.toOrderedRing j.2))))))
          (F.add (evalJ F js u) (F.mul (F.sub v u)
            (quad F.toCRing Q.pts (fun x => evalJ F (derJ F js) (F.add u (F.mul (F.sub v u) x)))))) :=
      (Core.RingNF.ring_eq F.toCRing [gate F (F.leB j.1 u) (evalK F.toCRing (F.sub u j.1) j.2), evalJ F js u, F.sub v u, quad F.toCRing Q.pts (fun x =>
            gate F (F.leB j.1 (F.add u (F.mul (F.sub v u) x)))
              (evalK F.toCRing (F.sub (F.add u (F.mul (F.sub v u) x)) j.1) (derivK F.toOrderedRing j.2))), quad F.toCRing Q.pts (fun x => evalJ F (derJ F js) (F.add u (F.mul (F.sub v u) x)))] (E.a (E.a (E.v 0) (E.v 1)) (E.m (E.v 2) (E.a (E.v 3) (E.v 4)))) (E.a (E.a (E.v 0) (E.m (E.v 2) (E.v 3))) (E.a (E.v 1) (E.m (E.v 2) (E.v 4)))) (by decide +kernel))
    rw [e]
    exact t

/-- A function of jumps does not decrease on `[u, v]` when its jumps inside `(u, v]` are upward
    and its derivative is nonnegative at the points of `(u, v)` outside the list `BS`, which
    contains the points of all jumps. -/
theorem jump_mono {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (l : List (α × List α))
    (BS : List α) (hlen : All (fun j => j.2.length ≤ D + 2) l) (hbs : All (fun j => Mem j.1 BS) l) :
    ∀ (bs : List α) (u v : α), F.le u v →
      All (fun b => Lt F u b → Lt F b v → Mem b bs) BS →
      All (fun j => Lt F u j.1 → F.le j.1 v → F.le F.zero (evalK F.toCRing F.zero j.2)) l →
      (∀ s, Lt F u s → Lt F s v → All (fun b => s = b → False) BS →
        F.le F.zero (evalJ F (derJ F l) s)) →
      F.le (evalJ F l u) (evalJ F l v)
  | [], u, v, huv, hin, hup, hder =>
    Or.elim (le_or_lt F v u)
      (fun hvu => by
        rw [F.le_antisymm huv hvu]
        exact F.le_refl _)
      (fun hlt => by
        have hno : All (fun j => Lt F u j.1 → Lt F j.1 v → False) l :=
          All_mono (fun j hj => mem_all BS hin j.1 hj) l hbs
        have base := jump_mono_base F D Q u v hlt l hlen hup hno
        have hq := quad_le F (f := fun _ => F.zero)
          (g := fun x => evalJ F (derJ F l) (F.add u (F.mul (F.sub v u) x)))
          (fun x hx0 hx1 => hder _ (node_between F hlt hx0 hx1).1 (node_between F hlt hx0 hx1).2
            (All_mono (P := fun b => Lt F u b → Lt F b v → False)
              (Qp := fun b => F.add u (F.mul (F.sub v u) x) = b → False)
              (fun _ hb e => hb
                (Eq.subst (motive := fun z => Lt F u z) e (node_between F hlt hx0 hx1).1)
                (Eq.subst (motive := fun z => Lt F z v) e (node_between F hlt hx0 hx1).2)) BS hin))
          Q.pts Q.good
        rw [quad_zero] at hq
        have hp := F.mul_nonneg (F.nonneg_sub_of_le huv) hq
        have t := F.add_le_add_left (evalJ F l u) hp
        rw [F.add_zero] at t
        exact F.le_trans t base)
  | b :: bs, u, v, huv, hin, hup, hder =>
    Or.elim (le_or_lt F b u)
      (fun hbu => jump_mono F D Q l BS hlen hbs bs u v huv
        (All_mono (fun x hx h1 h2 => Or.elim (hx h1 h2)
          (fun e => False.elim ((Eq.subst (motive := fun z => Lt F u z) e h1) hbu)) id) BS hin) hup hder)
      (fun hub => Or.elim (le_or_lt F v b)
        (fun hvb => jump_mono F D Q l BS hlen hbs bs u v huv
          (All_mono (fun x hx h1 h2 => Or.elim (hx h1 h2)
            (fun e => False.elim ((Eq.subst (motive := fun z => Lt F z v) e h2) hvb)) id) BS hin) hup hder)
        (fun hbv => by
          have h1 := jump_mono F D Q l BS hlen hbs bs u b (lt_le F hub)
            (All_mono (fun x hx hux hxb => Or.elim (hx hux (lt_of_lt_of_le F hxb (lt_le F hbv)))
              (fun e => False.elim (lt_irrefl F b (Eq.subst (motive := fun z => Lt F z b) e hxb))) id) BS hin)
            (All_mono (fun j hj huj hjb => hj huj (F.le_trans hjb (lt_le F hbv))) l hup)
            (fun s hus hsb hns => hder s hus (lt_of_lt_of_le F hsb (lt_le F hbv)) hns)
          have h2 := jump_mono F D Q l BS hlen hbs bs b v (lt_le F hbv)
            (All_mono (fun x hx hbx hxv => Or.elim (hx (lt_of_le_of_lt F (lt_le F hub) hbx) hxv)
              (fun e => False.elim (lt_irrefl F b (Eq.subst (motive := fun z => Lt F b z) e hbx))) id) BS hin)
            (All_mono (fun j hj hbj hjv => hj (lt_of_le_of_lt F (lt_le F hub) hbj) hjv) l hup)
            (fun s hbs' hsv hns => hder s (lt_of_le_of_lt F (lt_le F hub) hbs') hsv hns)
          exact F.le_trans h1 h2))

/-! ## 3. Convexity: second differences -/

/-- The points of a list moved left by `ε`. -/
def subAll {α : Type} (F : OField α) (ε : α) : List α → List α
  | [] => []
  | b :: bs => F.sub b ε :: subAll F ε bs

theorem mem_app_left {β : Type} (x : β) : ∀ (a b : List β), Mem x a → Mem x (app a b)
  | [], _, h => False.elim h
  | _ :: as, b, h => Or.elim h Or.inl (fun h2 => Or.inr (mem_app_left x as b h2))

theorem mem_app_right {β : Type} (x : β) : ∀ (a b : List β), Mem x b → Mem x (app a b)
  | [], _, h => h
  | _ :: as, b, h => Or.inr (mem_app_right x as b h)

theorem mem_subAll {α : Type} (F : OField α) (ε x : α) : ∀ bs : List α, Mem x bs →
    Mem (F.sub x ε) (subAll F ε bs)
  | [], h => False.elim h
  | _ :: bs, h => Or.elim h (fun e => Or.inl (congrArg (fun z => F.sub z ε) e))
      (fun h2 => Or.inr (mem_subAll F ε x bs h2))

theorem all_mem_self {β : Type} : ∀ l : List β, All (fun b => Mem b l) l
  | [] => True.intro
  | _ :: xs => ⟨Or.inl rfl, All_mono (fun _ hb => Or.inr hb) xs (all_mem_self xs)⟩

theorem all_shiftJ {α : Type} (F : OField α) (ε : α) {P : α × List α → Prop} : ∀ l : List (α × List α),
    All (fun j => P (F.sub j.1 ε, j.2)) l → All P (shiftJ F ε l)
  | [], _ => True.intro
  | _ :: js, h => ⟨h.1, all_shiftJ F ε js h.2⟩

theorem all_negJ {α : Type} (F : OField α) {P : α × List α → Prop} : ∀ l : List (α × List α),
    All (fun j => P (j.1, negK F.toCRing j.2)) l → All P (negJ F l)
  | [], _ => True.intro
  | _ :: js, h => ⟨h.1, all_negJ F js h.2⟩

theorem all_derJ {α : Type} (F : OField α) {P : α × List α → Prop} : ∀ l : List (α × List α),
    All (fun j => P (j.1, derivK F.toOrderedRing j.2)) l → All P (derJ F l)
  | [], _ => True.intro
  | _ :: js, h => ⟨h.1, all_derJ F js h.2⟩

theorem lt_sub_right {α : Type} (F : OField α) {a b : α} (ε : α) (h : Lt F a b) :
    Lt F (F.sub a ε) (F.sub b ε) := fun hle => h (by
  have t := F.add_le_add_left ε hle
  have e1 : F.add ε (F.sub b ε) = b := (Core.RingNF.ring_eq F.toCRing [ε, b] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
  have e2 : F.add ε (F.sub a ε) = a := (Core.RingNF.ring_eq F.toCRing [ε, a] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
  rw [e1, e2] at t
  exact t)

theorem le_sub_right {α : Type} (F : OField α) {a b : α} (ε : α) (h : F.le a b) :
    F.le (F.sub a ε) (F.sub b ε) := by
  have t := F.add_le_add_left (F.neg ε) h
  rw [F.add_comm (F.neg ε) a, F.add_comm (F.neg ε) b] at t
  exact t

theorem lt_add_right {α : Type} (F : OField α) {a b : α} (ε : α) (h : Lt F a b) :
    Lt F (F.add a ε) (F.add b ε) := fun hle => h (by
  have t := le_sub_right F ε hle
  have e1 : F.sub (F.add b ε) ε = b := (Core.RingNF.ring_eq F.toCRing [b, ε] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
  have e2 : F.sub (F.add a ε) ε = a := (Core.RingNF.ring_eq F.toCRing [a, ε] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
  rw [e1, e2] at t
  exact t)

theorem le_add_right {α : Type} (F : OField α) {a b : α} (ε : α) (h : F.le a b) :
    F.le (F.add a ε) (F.add b ε) := by
  have t := F.add_le_add_left ε h
  rw [F.add_comm ε a, F.add_comm ε b] at t
  exact t

/-- Second differences of a function of jumps on `[a, b]`: the function is continuous at the
    jumps inside, the jumps of its derivative are upward, and its second derivative is
    nonnegative at the points outside the list `BS`, which contains the points of all jumps. -/
theorem second_diff {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (l : List (α × List α))
    (BS : List α) (a b : α) (hlen : All (fun j => j.2.length ≤ D + 2) l)
    (hbs : All (fun j => Mem j.1 BS) l)
    (h0 : All (fun j => Lt F a j.1 → F.le j.1 b → evalK F.toCRing F.zero j.2 = F.zero) l)
    (h1 : All (fun j => Lt F a j.1 → F.le j.1 b →
      F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing j.2))) l)
    (h2 : ∀ r, Lt F a r → Lt F r b → All (fun x => r = x → False) BS →
      F.le F.zero (evalJ F (derJ F (derJ F l)) r))
    (y ε : α) (hε : F.le F.zero ε) (hya : F.le a (F.sub y ε)) (hyb : F.le (F.add y ε) b) :
    F.le (F.add (evalJ F l y) (evalJ F l y)) (F.add (evalJ F l (F.add y ε)) (evalJ F l (F.sub y ε))) := by
  -- the difference function `s ↦ Ψ(s + ε) - Ψ(s)`
  have hyε : F.le (F.sub y ε) y := by
    have t := F.add_le_add_left (F.sub y ε) hε
    have e : F.add (F.sub y ε) ε = y := (Core.RingNF.ring_eq F.toCRing [y, ε] (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
    rw [F.add_zero, e] at t
    exact t
  have hy2 : F.le y (F.add y ε) := by
    have t := F.add_le_add_left y hε
    rw [F.add_zero] at t
    exact t
  have key := jump_mono F D Q (app (shiftJ F ε l) (negJ F l)) (app (subAll F ε BS) BS)
    (All_app _ _ (all_shiftJ F ε l hlen) (all_negJ F l (All_mono (fun j hj => by
      show (negK F.toCRing j.2).length ≤ D + 2
      rw [len_negK]
      exact hj) l hlen)))
    (All_app _ _ (all_shiftJ F ε l (All_mono (fun j hj =>
        mem_app_left _ _ _ (mem_subAll F ε j.1 BS hj)) l hbs))
      (all_negJ F l (All_mono (fun j hj => mem_app_right _ _ _ hj) l hbs)))
    (app (subAll F ε BS) BS) (F.sub y ε) y hyε
    (All_mono (fun _ hx _ _ => hx) (app (subAll F ε BS) BS) (all_mem_self _))
    (All_app _ _
      (all_shiftJ F ε l (All_mono (fun j hj hlo hhi => by
        have t1 : Lt F a j.1 := by
          have t := lt_add_right F ε hlo
          have e : F.add (F.sub j.1 ε) ε = j.1 := (Core.RingNF.ring_eq F.toCRing [j.1, ε] (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
          have e' : F.add (F.sub y ε) ε = y := (Core.RingNF.ring_eq F.toCRing [y, ε] (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
          rw [e, e'] at t
          exact lt_of_le_of_lt F (F.le_trans hya hyε) t
        have t2 : F.le j.1 b := by
          have t := le_add_right F ε hhi
          have e : F.add (F.sub j.1 ε) ε = j.1 := (Core.RingNF.ring_eq F.toCRing [j.1, ε] (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
          rw [e] at t
          exact F.le_trans t hyb
        show F.le F.zero (evalK F.toCRing F.zero j.2)
        rw [hj t1 t2]
        exact F.le_refl _) l h0))
      (all_negJ F l (All_mono (fun j hj hlo hhi => by
        have t1 : Lt F a j.1 := lt_of_le_of_lt F hya hlo
        have t2 : F.le j.1 b := F.le_trans hhi (F.le_trans hy2 hyb)
        show F.le F.zero (evalK F.toCRing F.zero (negK F.toCRing j.2))
        rw [eval_negK, hj t1 t2, neg_zero]
        exact F.le_refl _) l h0)))
    (fun s hlo hhi _ => by
      -- the derivative of the difference is a difference of the derivative, which is monotone
      rw [derJ_app, derJ_shiftJ, derJ_negJ, evalJ_app, evalJ_shiftJ, evalJ_negJ]
      have has : Lt F a s := lt_of_le_of_lt F hya hlo
      have hsb : F.le (F.add s ε) b := F.le_trans (le_add_right F ε (lt_le F hhi)) hyb
      have hsε : F.le s (F.add s ε) := by
        have t := F.add_le_add_left s hε
        rw [F.add_zero] at t
        exact t
      have inner := jump_mono F D Q (derJ F l) BS
        (all_derJ F l (All_mono (fun j hj => Nat.le_trans (len_derivK F.toOrderedRing j.2) hj) l hlen))
        (all_derJ F l hbs) BS s (F.add s ε) hsε
        (All_mono (fun _ hx _ _ => hx) BS (all_mem_self BS))
        (all_derJ F l (All_mono (fun j hj hlo2 hhi2 =>
          hj (lt_of_lt_of_le F has (lt_le F hlo2)) (F.le_trans hhi2 hsb)) l h1))
        (fun r hr1 hr2 hrn => h2 r (lt_of_lt_of_le F has (lt_le F hr1))
          (lt_of_lt_of_le F hr2 hsb) hrn)
      exact F.nonneg_sub_of_le inner)
  rw [evalJ_app, evalJ_app, evalJ_shiftJ, evalJ_shiftJ, evalJ_negJ, evalJ_negJ] at key
  have e : F.add (F.sub y ε) ε = y := (Core.RingNF.ring_eq F.toCRing [y, ε] (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
  rw [e] at key
  have t := F.add_le_add_left (F.add (evalJ F l y) (evalJ F l (F.sub y ε))) key
  have e1 : F.add (F.add (evalJ F l y) (evalJ F l (F.sub y ε)))
      (F.add (evalJ F l y) (F.neg (evalJ F l (F.sub y ε)))) = F.add (evalJ F l y) (evalJ F l y) :=
    (Core.RingNF.ring_eq F.toCRing [evalJ F l y, evalJ F l (F.sub y ε)] (E.a (E.a (E.v 0) (E.v 1)) (E.a (E.v 0) (E.g (E.v 1)))) (E.a (E.v 0) (E.v 0)) (by decide +kernel))
  have e2 : F.add (F.add (evalJ F l y) (evalJ F l (F.sub y ε)))
      (F.add (evalJ F l (F.add y ε)) (F.neg (evalJ F l y))) =
      F.add (evalJ F l (F.add y ε)) (evalJ F l (F.sub y ε)) :=
    (Core.RingNF.ring_eq F.toCRing [evalJ F l y, evalJ F l (F.sub y ε), evalJ F l (F.add y ε)] (E.a (E.a (E.v 0) (E.v 1)) (E.a (E.v 2) (E.g (E.v 0)))) (E.a (E.v 2) (E.v 1)) (by decide +kernel))
  rw [e1, e2] at t
  exact t

/-! ## 4. The overlap integral read backwards -/

/-- A rule gives the same value to `p(1 - x)` and to `p(x)`. -/
theorem quad_reflect {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (p : List α)
    (hp : p.length ≤ D + 1) :
    quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.sub F.one x) p) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing x p) := by
  have hl : (antiK F p).length ≤ D + 2 := by
    rw [len_antiK]
    exact Nat.succ_le_succ hp
  have t1 := ftc F D Q (antiK F p) hl F.one F.zero
  have t2 := ftc F D Q (antiK F p) hl F.zero F.one
  rw [deriv_antiK] at t1 t2
  have eA : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add F.one (F.mul (F.sub F.zero F.one) x)) p) =
      F.sub (evalK F.toCRing F.one (antiK F p)) (evalK F.toCRing F.zero (antiK F p)) :=
    ((Core.RingNF.ring_eq F.toCRing [quad F.toCRing Q.pts (fun x =>
        evalK F.toCRing (F.add F.one (F.mul (F.sub F.zero F.one) x)) p)] (E.v 0) (E.g (E.m (E.s E.z E.o) (E.v 0))) (by decide +kernel))).trans
      ((congrArg F.neg t1.symm).trans
        (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing F.zero (antiK F p), evalK F.toCRing F.one (antiK F p)] (E.g (E.s (E.v 0) (E.v 1))) (E.s (E.v 1) (E.v 0)) (by decide +kernel)))
  have eB : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add F.zero (F.mul (F.sub F.one F.zero) x)) p) =
      F.sub (evalK F.toCRing F.one (antiK F p)) (evalK F.toCRing F.zero (antiK F p)) :=
    ((Core.RingNF.ring_eq F.toCRing [quad F.toCRing Q.pts (fun x =>
        evalK F.toCRing (F.add F.zero (F.mul (F.sub F.one F.zero) x)) p)] (E.v 0) (E.m (E.s E.o E.z) (E.v 0)) (by decide +kernel))).trans t2.symm
  have c1 : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.sub F.one x) p) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add F.one (F.mul (F.sub F.zero F.one) x)) p) :=
    quad_congr F.toCRing (fun x => congrArg (fun y => evalK F.toCRing y p)
      (Core.RingNF.ring_eq F.toCRing [x] (E.s E.o (E.v 0)) (E.a E.o (E.m (E.s E.z E.o) (E.v 0))) (by decide +kernel))) Q.pts
  have c2 : quad F.toCRing Q.pts (fun x => evalK F.toCRing x p) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.add F.zero (F.mul (F.sub F.one F.zero) x)) p) :=
    quad_congr F.toCRing (fun x => congrArg (fun y => evalK F.toCRing y p)
      (Core.RingNF.ring_eq F.toCRing [x] (E.v 0) (E.a E.z (E.m (E.s E.o E.z) (E.v 0))) (by decide +kernel))) Q.pts
  rw [c1, c2, eA, eB]

/-- `∫_0^(-z) Q(u) P(u + z) du = - ∫_0^z P(u) Q(u - z) du`. -/
theorem corr_reflect {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (P Qp : List α)
    (hlen : P.length + Qp.length ≤ D + 1) (z : α) :
    corrK F Qp P (F.neg z) = F.neg (corrK F P Qp z) := by
  have l1 : (mulK F.toCRing P (shiftK F.toCRing (F.neg z) Qp)).length ≤ D + 1 := by
    have t := len_mulK_le F.toCRing P (shiftK F.toCRing (F.neg z) Qp)
    rw [len_shiftK] at t
    exact Nat.le_trans t hlen
  have l2 : (mulK F.toCRing Qp (shiftK F.toCRing (F.neg (F.neg z)) P)).length ≤ D + 1 := by
    have t := len_mulK_le F.toCRing Qp (shiftK F.toCRing (F.neg (F.neg z)) P)
    rw [len_shiftK, Nat.add_comm] at t
    exact Nat.le_trans t hlen
  have lp : (mulK F.toCRing (compAff F.toCRing F.zero z P) (compAff F.toCRing (F.neg z) z Qp)).length ≤
      D + 1 := by
    have t := len_mulK_le F.toCRing (compAff F.toCRing F.zero z P) (compAff F.toCRing (F.neg z) z Qp)
    rw [len_compAff, len_compAff] at t
    exact Nat.le_trans t hlen
  have eA : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul z x)
        (mulK F.toCRing P (shiftK F.toCRing (F.neg z) Qp))) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing x
        (mulK F.toCRing (compAff F.toCRing F.zero z P) (compAff F.toCRing (F.neg z) z Qp))) :=
    quad_congr F.toCRing (fun x => by
      rw [eval_mulK, eval_mulK, eval_shiftK, eval_compAff, eval_compAff]
      have e1 : F.add F.zero (F.mul z x) = F.mul z x := F.zero_add _
      have e2 : F.add (F.neg z) (F.mul z x) = F.add (F.mul z x) (F.neg z) := F.add_comm _ _
      rw [e1, e2]) Q.pts
  have eB : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.neg z) x)
        (mulK F.toCRing Qp (shiftK F.toCRing (F.neg (F.neg z)) P))) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.sub F.one x)
        (mulK F.toCRing (compAff F.toCRing F.zero z P) (compAff F.toCRing (F.neg z) z Qp))) :=
    quad_congr F.toCRing (fun x => by
      rw [eval_mulK, eval_mulK, eval_shiftK, eval_compAff, eval_compAff]
      have e3 : F.add F.zero (F.mul z (F.sub F.one x)) = F.add (F.mul (F.neg z) x) (F.neg (F.neg z)) :=
        (Core.RingNF.ring_eq F.toCRing [z, x] (E.a E.z (E.m (E.v 0) (E.s E.o (E.v 1)))) (E.a (E.m (E.g (E.v 0)) (E.v 1)) (E.g (E.g (E.v 0)))) (by decide +kernel))
      have e4 : F.add (F.neg z) (F.mul z (F.sub F.one x)) = F.mul (F.neg z) x :=
        (Core.RingNF.ring_eq F.toCRing [z, x] (E.a (E.g (E.v 0)) (E.m (E.v 0) (E.s E.o (E.v 1)))) (E.m (E.g (E.v 0)) (E.v 1)) (by decide +kernel))
      rw [e3, e4]
      exact F.mul_comm _ _) Q.pts
  unfold corrK
  rw [integral_values_zero F D Q _ l1 z, integral_values_zero F D Q _ l2 (F.neg z), eA, eB,
    quad_reflect F D Q _ lp]
  exact (Core.RingNF.ring_eq F.toCRing [z, quad F.toCRing Q.pts (fun x => evalK F.toCRing x
      (mulK F.toCRing (compAff F.toCRing F.zero z P) (compAff F.toCRing (F.neg z) z Qp)))] (E.m (E.g (E.v 0)) (E.v 1)) (E.g (E.m (E.v 0) (E.v 1))) (by decide +kernel))

end Core.JumpCalc

-- [trism-project] module Core.PairCalc

/-!
# Core.PairCalc — L0 correlations of functions of jumps as functions of jumps

For two lists of jumps `A = (σ_a, P_a)` and `B = (σ_b, Q_b)` the list `pairJ A B` has the jumps
`(σ_a - σ_b, K_ab)`, `K_ab(z) = ∫_0^z P_a(u) Q_b(u - z) du`. Its function `N` gives the
correlation of the two functions (`corr_pair`):

    ∫ A(x) B(x + t) dx = - N(-t)        when the jumps of `B` add up to zero.

The module proves how `N` changes with the lists:

* `pair_diff`: for the differences `A(x) - A(x - η)` and `B(x) - B(x - η)` the function is
  `2 N(y) - N(y + η) - N(y - η)`;
* `pair_anti`: for the antiderivatives the second derivative of the function is `-N`;
* `second_diff_strong`: a function of jumps whose second derivative is at least `κ` has second
  differences at least `κ ε^2`;
* `sumJ_const_diff`: if the jumps of a list add up to a constant `c`, the jumps of
  `x ↦ ∫_(x - η)^x` add up to `η c`.
-/

namespace Core.PairCalc

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.JumpCalc
open Core.AcorrCert

/-! ## 1. Sums of all jumps -/

theorem gate_true {α : Type} (F : OField α) (v : α) : gate F true v = v := rfl

theorem gate_false {α : Type} (F : OField α) (v : α) : gate F false v = F.zero := rfl

theorem gate_scale {α : Type} (F : OField α) : ∀ (b : Bool) (u h : α),
    gate F b (F.mul u h) = F.mul u (gate F b h)
  | true, _, _ => rfl
  | false, _, _ => (F.mul_zero _).symm

/-- The sum of all jump polynomials at `y`, whether their points are below `y` or not. -/
def sumJ {α : Type} (F : OField α) (l : List (α × List α)) (y : α) : α :=
  sumL F.toCRing l (fun j => evalK F.toCRing (F.sub y j.1) j.2)

theorem evalJ_all {α : Type} (F : OField α) (y : α) : ∀ l : List (α × List α),
    All (fun j => F.le j.1 y) l → evalJ F l y = sumJ F l y
  | [], _ => rfl
  | j :: js, h => by
    show F.add (gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) j.2)) (evalJ F js y) =
      F.add (evalK F.toCRing (F.sub y j.1) j.2) (sumJ F js y)
    rw [F.le_leB j.1 y h.1, gate_true, evalJ_all F y js h.2]

theorem evalJ_none {α : Type} (F : OField α) (y : α) : ∀ l : List (α × List α),
    All (fun j => Lt F y j.1) l → evalJ F l y = F.zero
  | [], _ => rfl
  | j :: js, h => by
    show F.add (gate F (F.leB j.1 y) (evalK F.toCRing (F.sub y j.1) j.2)) (evalJ F js y) = F.zero
    rw [leB_false_of_lt F h.1, gate_false, evalJ_none F y js h.2, F.add_zero]

theorem sumJ_app {α : Type} (F : OField α) (y : α) : ∀ (a b : List (α × List α)),
    sumJ F (app a b) y = F.add (sumJ F a y) (sumJ F b y)
  | [], _ => (F.zero_add _).symm
  | j :: js, b => by
    show F.add (evalK F.toCRing (F.sub y j.1) j.2) (sumJ F (app js b) y) =
      F.add (F.add (evalK F.toCRing (F.sub y j.1) j.2) (sumJ F js y)) (sumJ F b y)
    rw [sumJ_app F y js b, F.add_assoc]

theorem sumJ_negJ {α : Type} (F : OField α) (y : α) : ∀ l : List (α × List α),
    sumJ F (negJ F l) y = F.neg (sumJ F l y)
  | [] => (neg_zero F.toCRing).symm
  | j :: js => by
    show F.add (evalK F.toCRing (F.sub y j.1) (negK F.toCRing j.2)) (sumJ F (negJ F js) y) =
      F.neg (F.add (evalK F.toCRing (F.sub y j.1) j.2) (sumJ F js y))
    rw [eval_negK, sumJ_negJ F y js, neg_add_distrib]

theorem sumJ_shiftJ {α : Type} (F : OField α) (ε y : α) : ∀ l : List (α × List α),
    sumJ F (shiftJ F ε l) y = sumJ F l (F.add y ε)
  | [] => rfl
  | j :: js => by
    show F.add (evalK F.toCRing (F.sub y (F.sub j.1 ε)) j.2) (sumJ F (shiftJ F ε js) y) =
      F.add (evalK F.toCRing (F.sub (F.add y ε) j.1) j.2) (sumJ F js (F.add y ε))
    have e : F.sub y (F.sub j.1 ε) = F.sub (F.add y ε) j.1 :=
      (Core.RingNF.ring_eq F.toCRing [y, j.1, ε] (E.s (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.a (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel))
    rw [e, sumJ_shiftJ F ε y js]

/-- The jumps of `x ↦ Ψ(x) - Ψ(x - η)`. -/
def diffJ {α : Type} (F : OField α) (η : α) (l : List (α × List α)) : List (α × List α) :=
  app l (negJ F (shiftJ F (F.neg η) l))

theorem evalJ_diffJ {α : Type} (F : OField α) (η y : α) (l : List (α × List α)) :
    evalJ F (diffJ F η l) y = F.add (evalJ F l y) (F.neg (evalJ F l (F.add y (F.neg η)))) := by
  show evalJ F (app l (negJ F (shiftJ F (F.neg η) l))) y = _
  rw [evalJ_app, evalJ_negJ, evalJ_shiftJ]

theorem sumJ_diffJ {α : Type} (F : OField α) (η y : α) (l : List (α × List α)) :
    sumJ F (diffJ F η l) y = F.add (sumJ F l y) (F.neg (sumJ F l (F.add y (F.neg η)))) := by
  show sumJ F (app l (negJ F (shiftJ F (F.neg η) l))) y = _
  rw [sumJ_app, sumJ_negJ, sumJ_shiftJ]

/-! ## 2. Antiderivatives of jumps -/

/-- The jumps of the antiderivative that vanishes before the first point. -/
def antiJ {α : Type} (F : OField α) : List (α × List α) → List (α × List α)
  | [] => []
  | j :: js => (j.1, antiK F j.2) :: antiJ F js

theorem derJ_antiJ {α : Type} (F : OField α) : ∀ l : List (α × List α), derJ F (antiJ F l) = l
  | [] => rfl
  | (σ, p) :: js => by
    show (σ, derivK F.toOrderedRing (antiK F p)) :: derJ F (antiJ F js) = (σ, p) :: js
    rw [deriv_antiK, derJ_antiJ F js]

theorem antiJ_app {α : Type} (F : OField α) : ∀ (a b : List (α × List α)),
    antiJ F (app a b) = app (antiJ F a) (antiJ F b)
  | [], _ => rfl
  | j :: js, b => congrArg ((j.1, antiK F j.2) :: ·) (antiJ_app F js b)

theorem antiJ_shiftJ {α : Type} (F : OField α) (ε : α) : ∀ l : List (α × List α),
    antiJ F (shiftJ F ε l) = shiftJ F ε (antiJ F l)
  | [] => rfl
  | j :: js => congrArg ((F.sub j.1 ε, antiK F j.2) :: ·) (antiJ_shiftJ F ε js)

theorem antiFrom_negK {α : Type} (F : OField α) : ∀ (p : List α) (k : Nat),
    antiFrom F k (negK F.toCRing p) = negK F.toCRing (antiFrom F k p)
  | [], _ => rfl
  | c :: cs, k => by
    show F.mul (F.inv (natCast F.toOrderedRing k)) (F.neg c) :: antiFrom F (k + 1) (negK F.toCRing cs) =
      F.neg (F.mul (F.inv (natCast F.toOrderedRing k)) c) :: negK F.toCRing (antiFrom F (k + 1) cs)
    rw [antiFrom_negK F cs (k + 1), F.mul_neg]

theorem eval_anti_neg {α : Type} (F : OField α) (z : α) (p : List α) :
    evalK F.toCRing z (antiK F (negK F.toCRing p)) = F.neg (evalK F.toCRing z (antiK F p)) := by
  show F.add F.zero (F.mul z (evalK F.toCRing z (antiFrom F 1 (negK F.toCRing p)))) =
    F.neg (F.add F.zero (F.mul z (evalK F.toCRing z (antiFrom F 1 p))))
  rw [antiFrom_negK, eval_negK]
  exact (Core.RingNF.ring_eq F.toCRing [z, evalK F.toCRing z (antiFrom F 1 p)] (E.a E.z (E.m (E.v 0) (E.g (E.v 1)))) (E.g (E.a E.z (E.m (E.v 0) (E.v 1)))) (by decide +kernel))

theorem sumJ_anti_negJ {α : Type} (F : OField α) (y : α) : ∀ l : List (α × List α),
    sumJ F (antiJ F (negJ F l)) y = F.neg (sumJ F (antiJ F l) y)
  | [] => (neg_zero F.toCRing).symm
  | j :: js => by
    show F.add (evalK F.toCRing (F.sub y j.1) (antiK F (negK F.toCRing j.2)))
        (sumJ F (antiJ F (negJ F js)) y) =
      F.neg (F.add (evalK F.toCRing (F.sub y j.1) (antiK F j.2)) (sumJ F (antiJ F js) y))
    rw [eval_anti_neg, sumJ_anti_negJ F y js, neg_add_distrib]

theorem sumJ_anti_diff {α : Type} (F : OField α) (η y : α) (l : List (α × List α)) :
    sumJ F (antiJ F (diffJ F η l)) y =
      F.add (sumJ F (antiJ F l) y) (F.neg (sumJ F (antiJ F l) (F.add y (F.neg η)))) := by
  show sumJ F (antiJ F (app l (negJ F (shiftJ F (F.neg η) l)))) y = _
  rw [antiJ_app, sumJ_app, sumJ_anti_negJ, antiJ_shiftJ, sumJ_shiftJ]

/-- An increment of the sum of the antiderivatives is a weighted sum of the sums of the jumps. -/
theorem sumJ_anti_incr {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (a b : α) :
    ∀ l : List (α × List α), All (fun j => j.2.length ≤ D + 1) l →
      F.sub (sumJ F (antiJ F l) b) (sumJ F (antiJ F l) a) =
        F.mul (F.sub b a) (quad F.toCRing Q.pts (fun x => sumJ F l (F.add a (F.mul (F.sub b a) x))))
  | [], _ => by
    show F.sub F.zero F.zero = F.mul (F.sub b a) (quad F.toCRing Q.pts (fun _ => F.zero))
    rw [quad_zero, F.mul_zero, F.sub_self]
  | j :: js, h => by
    have ih := sumJ_anti_incr F D Q a b js h.2
    have iv := integral_values F D Q j.2 h.1 (F.sub a j.1) (F.sub b j.1)
    have e1 : F.sub (F.sub b j.1) (F.sub a j.1) = F.sub b a :=
      (Core.RingNF.ring_eq F.toCRing [b, j.1, a] (E.s (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 1))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
    rw [e1] at iv
    have eq : quad F.toCRing Q.pts (fun x =>
          evalK F.toCRing (F.add (F.sub a j.1) (F.mul (F.sub b a) x)) j.2) =
        quad F.toCRing Q.pts (fun x =>
          evalK F.toCRing (F.sub (F.add a (F.mul (F.sub b a) x)) j.1) j.2) :=
      quad_congr F.toCRing (fun x => congrArg (fun u => evalK F.toCRing u j.2)
        (Core.RingNF.ring_eq F.toCRing [a, j.1, F.mul (F.sub b a) x] (E.a (E.s (E.v 0) (E.v 1)) (E.v 2)) (E.s (E.a (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel))) Q.pts
    rw [eq] at iv
    show F.sub (F.add (evalK F.toCRing (F.sub b j.1) (antiK F j.2)) (sumJ F (antiJ F js) b))
        (F.add (evalK F.toCRing (F.sub a j.1) (antiK F j.2)) (sumJ F (antiJ F js) a)) =
      F.mul (F.sub b a) (quad F.toCRing Q.pts (fun x =>
        F.add (evalK F.toCRing (F.sub (F.add a (F.mul (F.sub b a) x)) j.1) j.2)
          (sumJ F js (F.add a (F.mul (F.sub b a) x)))))
    rw [quad_add F.toCRing
      (fun x => evalK F.toCRing (F.sub (F.add a (F.mul (F.sub b a) x)) j.1) j.2)
      (fun x => sumJ F js (F.add a (F.mul (F.sub b a) x))), F.left_distrib (F.sub b a), ← iv, ← ih]
    exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub b j.1) (antiK F j.2), sumJ F (antiJ F js) b, evalK F.toCRing (F.sub a j.1) (antiK F j.2), sumJ F (antiJ F js) a] (E.s (E.a (E.v 0) (E.v 1)) (E.a (E.v 2) (E.v 3))) (E.a (E.s (E.v 0) (E.v 2)) (E.s (E.v 1) (E.v 3))) (by decide +kernel))

/-- If the jumps add up to the constant `c`, the jumps of `x ↦ ∫_(x-η)^x` add up to `η c`. -/
theorem sumJ_const_diff {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (l : List (α × List α))
    (hlen : All (fun j => j.2.length ≤ D + 1) l) (c η : α) (hc : ∀ y, sumJ F l y = c) (y : α) :
    sumJ F (antiJ F (diffJ F η l)) y = F.mul η c := by
  have t := sumJ_anti_incr F D Q (F.add y (F.neg η)) y l hlen
  have e : quad F.toCRing Q.pts (fun x =>
        sumJ F l (F.add (F.add y (F.neg η)) (F.mul (F.sub y (F.add y (F.neg η))) x))) =
      quad F.toCRing Q.pts (fun _ => c) := quad_congr F.toCRing (fun _ => hc _) Q.pts
  rw [e, quad_const F D Q] at t
  rw [sumJ_anti_diff]
  exact t.trans (congrArg (fun u => F.mul u c)
    (Core.RingNF.ring_eq F.toCRing [y, η] (E.s (E.v 0) (E.a (E.v 0) (E.g (E.v 1)))) (E.v 1) (by decide +kernel)))

/-! ## 3. The jumps of a correlation -/

/-- One jump of `A` against the jumps of `B`. -/
noncomputable def pairRow {α : Type} (F : OField α) (a : α × List α) :
    List (α × List α) → List (α × List α)
  | [] => []
  | b :: bs => (F.sub a.1 b.1, kerK F a.2 b.2) :: pairRow F a bs

/-- All jumps of `A` against all jumps of `B`. -/
noncomputable def pairJ {α : Type} (F : OField α) :
    List (α × List α) → List (α × List α) → List (α × List α)
  | [], _ => []
  | a :: as, B => app (pairRow F a B) (pairJ F as B)

/-- The contribution of one pair at `y`. -/
noncomputable def pairTerm {α : Type} (F : OField α) (y : α) (a b : α × List α) : α :=
  gate F (F.leB (F.sub a.1 b.1) y) (evalK F.toCRing (F.sub y (F.sub a.1 b.1)) (kerK F a.2 b.2))

theorem evalJ_pairRow {α : Type} (F : OField α) (y : α) (a : α × List α) :
    ∀ B : List (α × List α),
      evalJ F (pairRow F a B) y = sumL F.toCRing B (fun b => pairTerm F y a b)
  | [] => rfl
  | b :: bs => by
    show F.add (pairTerm F y a b) (evalJ F (pairRow F a bs) y) =
      F.add (pairTerm F y a b) (sumL F.toCRing bs (fun b => pairTerm F y a b))
    rw [evalJ_pairRow F y a bs]

theorem evalJ_pairJ {α : Type} (F : OField α) (y : α) (B : List (α × List α)) :
    ∀ A : List (α × List α), evalJ F (pairJ F A B) y =
      sumL F.toCRing A (fun a => sumL F.toCRing B (fun b => pairTerm F y a b))
  | [] => rfl
  | a :: as => by
    show evalJ F (app (pairRow F a B) (pairJ F as B)) y =
      F.add (sumL F.toCRing B (fun b => pairTerm F y a b))
        (sumL F.toCRing as (fun a => sumL F.toCRing B (fun b => pairTerm F y a b)))
    rw [evalJ_app, evalJ_pairRow, evalJ_pairJ F y B as]

theorem sumL_app {α β : Type} (R : CRing α) (f : β → α) : ∀ (a b : List β),
    sumL R (app a b) f = R.add (sumL R a f) (sumL R b f)
  | [], _ => (R.zero_add _).symm
  | x :: xs, b => by
    show R.add (f x) (sumL R (app xs b) f) = R.add (R.add (f x) (sumL R xs f)) (sumL R b f)
    rw [sumL_app R f xs b, R.add_assoc]

theorem sumL_neg {α β : Type} (R : CRing α) (f : β → α) : ∀ l : List β,
    sumL R l (fun x => R.neg (f x)) = R.neg (sumL R l f)
  | [] => (neg_zero R).symm
  | x :: xs => by
    show R.add (R.neg (f x)) (sumL R xs (fun x => R.neg (f x))) = R.neg (R.add (f x) (sumL R xs f))
    rw [sumL_neg R f xs, neg_add_distrib]

theorem sumL_negJ {α : Type} (F : OField α) (f : α × List α → α) : ∀ l : List (α × List α),
    sumL F.toCRing (negJ F l) f = sumL F.toCRing l (fun j => f (j.1, negK F.toCRing j.2))
  | [] => rfl
  | j :: js => by
    show F.add (f (j.1, negK F.toCRing j.2)) (sumL F.toCRing (negJ F js) f) =
      F.add (f (j.1, negK F.toCRing j.2)) (sumL F.toCRing js (fun j => f (j.1, negK F.toCRing j.2)))
    rw [sumL_negJ F f js]

theorem sumL_shiftJ {α : Type} (F : OField α) (ε : α) (f : α × List α → α) :
    ∀ l : List (α × List α),
      sumL F.toCRing (shiftJ F ε l) f = sumL F.toCRing l (fun j => f (F.sub j.1 ε, j.2))
  | [] => rfl
  | j :: js => by
    show F.add (f (F.sub j.1 ε, j.2)) (sumL F.toCRing (shiftJ F ε js) f) =
      F.add (f (F.sub j.1 ε, j.2)) (sumL F.toCRing js (fun j => f (F.sub j.1 ε, j.2)))
    rw [sumL_shiftJ F ε f js]

/-- The closed form of a correlation: minus the function of the pair jumps at `-t`. -/
theorem corr_pair {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (L t : α) (n1 n2 : Nat)
    (hn : n1 + n2 ≤ D + 1) (B : List (α × List α))
    (hB : All (fun j => Lt F (F.sub j.1 t) (minF F L (F.sub L t)) ∧ j.2.length ≤ n2) B)
    (hz : ∀ y, sumJ F B y = F.zero) (A : List (α × List α))
    (hA : All (fun i => Lt F i.1 (minF F L (F.sub L t)) ∧ i.2.length ≤ n1) A) :
    integ F (mulPW F (fwd L A) (shiftPW F t (fwd L B))) =
      F.neg (evalJ F (pairJ F A B) (F.neg t)) := by
  rw [jump_corr F D Q L t n1 n2 hn B hB hz A hA, evalJ_pairJ]
  exact congrArg F.neg (sumL_congr F.toCRing A (All_mono (fun i hi =>
    sumL_congr F.toCRing B (All_mono (fun j hj => by
      have e1 : F.leB (F.sub i.1 j.1) (F.neg t) = F.leB i.1 (F.sub j.1 t) := by
        have t1 := leB_sub F i.1 (F.sub j.1 t) j.1
        have e0 : F.sub (F.sub j.1 t) j.1 = F.neg t :=
          (Core.RingNF.ring_eq F.toCRing [j.1, t] (E.s (E.s (E.v 0) (E.v 1)) (E.v 0)) (E.g (E.v 1)) (by decide +kernel))
        rw [e0] at t1
        exact t1
      show _ = gate F (F.leB (F.sub i.1 j.1) (F.neg t))
        (evalK F.toCRing (F.sub (F.neg t) (F.sub i.1 j.1)) (kerK F i.2 j.2))
      rw [e1]
      cases F.leB i.1 (F.sub j.1 t) with
      | false => rfl
      | true =>
        show corrK F i.2 j.2 (F.sub (F.sub j.1 t) i.1) =
          evalK F.toCRing (F.sub (F.neg t) (F.sub i.1 j.1)) (kerK F i.2 j.2)
        rw [corr_eq_ker F D Q i.2 j.2 (Nat.le_trans (Nat.add_le_add hi.2 hj.2) hn)]
        exact congrArg (fun u => evalK F.toCRing u (kerK F i.2 j.2))
          (Core.RingNF.ring_eq F.toCRing [j.1, t, i.1] (E.s (E.s (E.v 0) (E.v 1)) (E.v 2)) (E.s (E.g (E.v 1)) (E.s (E.v 2) (E.v 0))) (by decide +kernel))) B hB)) A hA))

/-! ## 4. How the pair jumps change with the lists -/

theorem altK_negK {α : Type} (R : CRing α) : ∀ (q : List α) (ng : Bool),
    altK R (negK R q) ng = negK R (altK R q ng)
  | [], _ => rfl
  | c :: cs, false => by
    show R.neg c :: altK R (negK R cs) true = R.neg c :: negK R (altK R cs true)
    rw [altK_negK R cs true]
  | c :: cs, true => by
    show R.neg (R.neg c) :: altK R (negK R cs) false = R.neg (R.neg c) :: negK R (altK R cs false)
    rw [altK_negK R cs false]

theorem hK_mul_negL {α : Type} (F : OField α) (z : α) (b : List α) : ∀ (as : List α) (m : Nat),
    hK F m z (mulK F.toCRing (negK F.toCRing as) b) = F.neg (hK F m z (mulK F.toCRing as b))
  | [], _ => (neg_zero F.toCRing).symm
  | a :: as, m => by
    show hK F m z (mulK F.toCRing (F.neg a :: negK F.toCRing as) b) = _
    rw [hK_mul_left, hK_mul_left, hK_mul_negL F z b as (m + 1)]
    exact (Core.RingNF.ring_eq F.toCRing [a, hK F m z b, z, hK F (m + 1) z (mulK F.toCRing as b)] (E.a (E.m (E.g (E.v 0)) (E.v 1)) (E.m (E.v 2) (E.g (E.v 3)))) (E.g (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3)))) (by decide +kernel))

theorem ker_neg_left {α : Type} (F : OField α) (P Qp : List α) (z : α) :
    evalK F.toCRing z (kerK F (negK F.toCRing P) Qp) = F.neg (evalK F.toCRing z (kerK F P Qp)) := by
  rw [eval_kerK, eval_kerK, dp_negK, hK_mul_negL]
  exact (Core.RingNF.ring_eq F.toCRing [z, hK F 1 z (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)))] (E.m (E.v 0) (E.g (E.v 1))) (E.g (E.m (E.v 0) (E.v 1))) (by decide +kernel))

theorem ker_neg_right {α : Type} (F : OField α) (P Qp : List α) (z : α) :
    evalK F.toCRing z (kerK F P (negK F.toCRing Qp)) = F.neg (evalK F.toCRing z (kerK F P Qp)) := by
  rw [eval_kerK, eval_kerK, altK_negK, dp_negK, hK_mul_neg]
  exact (Core.RingNF.ring_eq F.toCRing [z, hK F 1 z (mulK F.toCRing (dpFrom F 0 P) (dpFrom F 0 (altK F.toCRing Qp false)))] (E.m (E.v 0) (E.g (E.v 1))) (E.g (E.m (E.v 0) (E.v 1))) (by decide +kernel))

theorem pt_neg_left {α : Type} (F : OField α) (y : α) (a b : α × List α) :
    pairTerm F y (a.1, negK F.toCRing a.2) b = F.neg (pairTerm F y a b) := by
  show gate F (F.leB (F.sub a.1 b.1) y)
      (evalK F.toCRing (F.sub y (F.sub a.1 b.1)) (kerK F (negK F.toCRing a.2) b.2)) =
    F.neg (gate F (F.leB (F.sub a.1 b.1) y)
      (evalK F.toCRing (F.sub y (F.sub a.1 b.1)) (kerK F a.2 b.2)))
  rw [ker_neg_left, gate_neg]

theorem pt_neg_right {α : Type} (F : OField α) (y : α) (a b : α × List α) :
    pairTerm F y a (b.1, negK F.toCRing b.2) = F.neg (pairTerm F y a b) := by
  show gate F (F.leB (F.sub a.1 b.1) y)
      (evalK F.toCRing (F.sub y (F.sub a.1 b.1)) (kerK F a.2 (negK F.toCRing b.2))) =
    F.neg (gate F (F.leB (F.sub a.1 b.1) y)
      (evalK F.toCRing (F.sub y (F.sub a.1 b.1)) (kerK F a.2 b.2)))
  rw [ker_neg_right, gate_neg]

theorem pt_shift_left {α : Type} (F : OField α) (y ε : α) (a b : α × List α) :
    pairTerm F y (F.sub a.1 ε, a.2) b = pairTerm F (F.add y ε) a b := by
  show gate F (F.leB (F.sub (F.sub a.1 ε) b.1) y)
      (evalK F.toCRing (F.sub y (F.sub (F.sub a.1 ε) b.1)) (kerK F a.2 b.2)) =
    gate F (F.leB (F.sub a.1 b.1) (F.add y ε))
      (evalK F.toCRing (F.sub (F.add y ε) (F.sub a.1 b.1)) (kerK F a.2 b.2))
  have e1 : F.sub (F.sub a.1 ε) b.1 = F.sub (F.sub a.1 b.1) ε :=
    (Core.RingNF.ring_eq F.toCRing [a.1, ε, b.1] (E.s (E.s (E.v 0) (E.v 1)) (E.v 2)) (E.s (E.s (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel))
  have e2 : F.sub y (F.sub (F.sub a.1 b.1) ε) = F.sub (F.add y ε) (F.sub a.1 b.1) :=
    (Core.RingNF.ring_eq F.toCRing [y, F.sub a.1 b.1, ε] (E.s (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.a (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel))
  rw [e1, leB_shift, e2]

theorem pt_shift_right {α : Type} (F : OField α) (y ε : α) (a b : α × List α) :
    pairTerm F y a (F.sub b.1 ε, b.2) = pairTerm F (F.add y (F.neg ε)) a b := by
  show gate F (F.leB (F.sub a.1 (F.sub b.1 ε)) y)
      (evalK F.toCRing (F.sub y (F.sub a.1 (F.sub b.1 ε))) (kerK F a.2 b.2)) =
    gate F (F.leB (F.sub a.1 b.1) (F.add y (F.neg ε)))
      (evalK F.toCRing (F.sub (F.add y (F.neg ε)) (F.sub a.1 b.1)) (kerK F a.2 b.2))
  have e1 : F.sub a.1 (F.sub b.1 ε) = F.sub (F.sub a.1 b.1) (F.neg ε) :=
    (Core.RingNF.ring_eq F.toCRing [a.1, b.1, ε] (E.s (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.s (E.v 0) (E.v 1)) (E.g (E.v 2))) (by decide +kernel))
  have e2 : F.sub y (F.sub (F.sub a.1 b.1) (F.neg ε)) = F.sub (F.add y (F.neg ε)) (F.sub a.1 b.1) :=
    (Core.RingNF.ring_eq F.toCRing [y, F.sub a.1 b.1, ε] (E.s (E.v 0) (E.s (E.v 1) (E.g (E.v 2)))) (E.s (E.a (E.v 0) (E.g (E.v 2))) (E.v 1)) (by decide +kernel))
  rw [e1, leB_shift, e2]

theorem pair_app_left {α : Type} (F : OField α) (y : α) (B A1 A2 : List (α × List α)) :
    evalJ F (pairJ F (app A1 A2) B) y =
      F.add (evalJ F (pairJ F A1 B) y) (evalJ F (pairJ F A2 B) y) := by
  rw [evalJ_pairJ, evalJ_pairJ, evalJ_pairJ, sumL_app]

theorem pair_app_right {α : Type} (F : OField α) (y : α) (A B1 B2 : List (α × List α)) :
    evalJ F (pairJ F A (app B1 B2)) y =
      F.add (evalJ F (pairJ F A B1) y) (evalJ F (pairJ F A B2) y) := by
  rw [evalJ_pairJ, evalJ_pairJ, evalJ_pairJ]
  exact (sumL_congr_all F.toCRing (fun a => sumL_app F.toCRing (fun b => pairTerm F y a b) B1 B2) A).trans
    (sumL_add F.toCRing (fun a => sumL F.toCRing B1 (fun b => pairTerm F y a b))
      (fun a => sumL F.toCRing B2 (fun b => pairTerm F y a b)) A)

theorem pair_neg_left {α : Type} (F : OField α) (y : α) (A B : List (α × List α)) :
    evalJ F (pairJ F (negJ F A) B) y = F.neg (evalJ F (pairJ F A B) y) := by
  rw [evalJ_pairJ, evalJ_pairJ, sumL_negJ]
  exact (sumL_congr_all F.toCRing (fun a =>
    (sumL_congr_all F.toCRing (fun b => pt_neg_left F y a b) B).trans
      (sumL_neg F.toCRing (fun b => pairTerm F y a b) B)) A).trans
    (sumL_neg F.toCRing (fun a => sumL F.toCRing B (fun b => pairTerm F y a b)) A)

theorem pair_neg_right {α : Type} (F : OField α) (y : α) (A B : List (α × List α)) :
    evalJ F (pairJ F A (negJ F B)) y = F.neg (evalJ F (pairJ F A B) y) := by
  rw [evalJ_pairJ, evalJ_pairJ]
  exact (sumL_congr_all F.toCRing (fun a =>
    ((sumL_negJ F (fun b => pairTerm F y a b) B).trans
      (sumL_congr_all F.toCRing (fun b => pt_neg_right F y a b) B)).trans
      (sumL_neg F.toCRing (fun b => pairTerm F y a b) B)) A).trans
    (sumL_neg F.toCRing (fun a => sumL F.toCRing B (fun b => pairTerm F y a b)) A)

theorem pair_shift_left {α : Type} (F : OField α) (y ε : α) (A B : List (α × List α)) :
    evalJ F (pairJ F (shiftJ F ε A) B) y = evalJ F (pairJ F A B) (F.add y ε) := by
  rw [evalJ_pairJ, evalJ_pairJ, sumL_shiftJ]
  exact sumL_congr_all F.toCRing (fun a =>
    sumL_congr_all F.toCRing (fun b => pt_shift_left F y ε a b) B) A

theorem pair_shift_right {α : Type} (F : OField α) (y ε : α) (A B : List (α × List α)) :
    evalJ F (pairJ F A (shiftJ F ε B)) y = evalJ F (pairJ F A B) (F.add y (F.neg ε)) := by
  rw [evalJ_pairJ, evalJ_pairJ]
  exact sumL_congr_all F.toCRing (fun a =>
    (sumL_shiftJ F ε (fun b => pairTerm F y a b) B).trans
      (sumL_congr_all F.toCRing (fun b => pt_shift_right F y ε a b) B)) A

theorem pair_diff_right {α : Type} (F : OField α) (y η : α) (A B : List (α × List α)) :
    evalJ F (pairJ F A (diffJ F η B)) y =
      F.add (evalJ F (pairJ F A B) y) (F.neg (evalJ F (pairJ F A B) (F.add y η))) := by
  show evalJ F (pairJ F A (app B (negJ F (shiftJ F (F.neg η) B)))) y = _
  rw [pair_app_right, pair_neg_right, pair_shift_right, neg_neg]

theorem pair_diff_left {α : Type} (F : OField α) (y η : α) (A B : List (α × List α)) :
    evalJ F (pairJ F (diffJ F η A) B) y =
      F.add (evalJ F (pairJ F A B) y) (F.neg (evalJ F (pairJ F A B) (F.add y (F.neg η)))) := by
  show evalJ F (pairJ F (app A (negJ F (shiftJ F (F.neg η) A))) B) y = _
  rw [pair_app_left, pair_neg_left, pair_shift_left]

/-- The pair jumps of two differences: `2 N(y) - N(y + η) - N(y - η)`. -/
theorem pair_diff {α : Type} (F : OField α) (y η : α) (A B : List (α × List α)) :
    evalJ F (pairJ F (diffJ F η A) (diffJ F η B)) y =
      F.sub (F.add (evalJ F (pairJ F A B) y) (evalJ F (pairJ F A B) y))
        (F.add (evalJ F (pairJ F A B) (F.add y η)) (evalJ F (pairJ F A B) (F.sub y η))) := by
  rw [pair_diff_left, pair_diff_right, pair_diff_right]
  have e : F.add (F.add y (F.neg η)) η = y := (Core.RingNF.ring_eq F.toCRing [y, η] (E.a (E.a (E.v 0) (E.g (E.v 1))) (E.v 1)) (E.v 0) (by decide +kernel))
  rw [e]
  exact (Core.RingNF.ring_eq F.toCRing [evalJ F (pairJ F A B) y, evalJ F (pairJ F A B) (F.add y η), evalJ F (pairJ F A B) (F.add y (F.neg η))] (E.a (E.a (E.v 0) (E.g (E.v 1))) (E.g (E.a (E.v 2) (E.g (E.v 0))))) (E.s (E.a (E.v 0) (E.v 0)) (E.a (E.v 1) (E.v 2))) (by decide +kernel))

theorem pair_anti_row {α : Type} (F : OField α) (y : α) (a : α × List α) :
    ∀ B : List (α × List α),
      evalJ F (derJ F (derJ F (pairRow F (a.1, antiK F a.2) (antiJ F B)))) y =
        F.neg (evalJ F (pairRow F a B) y)
  | [] => (neg_zero F.toCRing).symm
  | b :: bs => by
    show F.add (gate F (F.leB (F.sub a.1 b.1) y) (evalK F.toCRing (F.sub y (F.sub a.1 b.1))
          (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F (antiK F a.2) (antiK F b.2))))))
        (evalJ F (derJ F (derJ F (pairRow F (a.1, antiK F a.2) (antiJ F bs)))) y) =
      F.neg (F.add (gate F (F.leB (F.sub a.1 b.1) y)
          (evalK F.toCRing (F.sub y (F.sub a.1 b.1)) (kerK F a.2 b.2)))
        (evalJ F (pairRow F a bs) y))
    rw [deriv2_kerK_anti, gate_neg, pair_anti_row F y a bs, neg_add_distrib]

/-- The second derivative of the pair function of two antiderivatives is minus the pair
    function. -/
theorem pair_anti {α : Type} (F : OField α) (y : α) (B : List (α × List α)) :
    ∀ A : List (α × List α),
      evalJ F (derJ F (derJ F (pairJ F (antiJ F A) (antiJ F B)))) y =
        F.neg (evalJ F (pairJ F A B) y)
  | [] => (neg_zero F.toCRing).symm
  | a :: as => by
    show evalJ F (derJ F (derJ F (app (pairRow F (a.1, antiK F a.2) (antiJ F B))
        (pairJ F (antiJ F as) (antiJ F B))))) y =
      F.neg (evalJ F (app (pairRow F a B) (pairJ F as B)) y)
    rw [derJ_app, derJ_app, evalJ_app, evalJ_app, pair_anti_row, pair_anti F y B as, neg_add_distrib]

/-- A property of every pair is a property of every pair jump. -/
theorem all_pairRow {α : Type} (F : OField α) {P : α × List α → Prop} (a : α × List α) :
    ∀ B : List (α × List α), All (fun b => P (F.sub a.1 b.1, kerK F a.2 b.2)) B →
      All P (pairRow F a B)
  | [], _ => True.intro
  | _ :: bs, h => ⟨h.1, all_pairRow F a bs h.2⟩

theorem all_pairJ {α : Type} (F : OField α) {P : α × List α → Prop} (B : List (α × List α)) :
    ∀ A : List (α × List α),
      All (fun a => All (fun b => P (F.sub a.1 b.1, kerK F a.2 b.2)) B) A → All P (pairJ F A B)
  | [], _ => True.intro
  | a :: as, h => All_app _ _ (all_pairRow F a B h.1) (all_pairJ F B as h.2)

/-- The points of a list of jumps. -/
def ptsJ {α : Type} : List (α × List α) → List α
  | [] => []
  | j :: js => j.1 :: ptsJ js

theorem all_mem_pts {α : Type} : ∀ l : List (α × List α), All (fun j => Mem j.1 (ptsJ l)) l
  | [] => True.intro
  | _ :: js => ⟨Or.inl rfl, All_mono (fun _ hj => Or.inr hj) js (all_mem_pts js)⟩

/-! ## 5. Second differences when the second derivative is bounded below -/

theorem eval_quad {α : Type} (F : OField α) (u c : α) :
    evalK F.toCRing u [F.zero, F.zero, c] = F.mul c (F.mul u u) := by
  show F.add F.zero (F.mul u (F.add F.zero (F.mul u (F.add c (F.mul u F.zero))))) = _
  exact (Core.RingNF.ring_eq F.toCRing [u, c] (E.a E.z (E.m (E.v 0) (E.a E.z (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 0) E.z)))))) (E.m (E.v 1) (E.m (E.v 0) (E.v 0))) (by decide +kernel))

theorem der2_quad {α : Type} (F : OField α) (u c : α) :
    evalK F.toCRing u (derivK F.toOrderedRing (derivK F.toOrderedRing [F.zero, F.zero, c])) =
      F.add c c := by
  show F.add (F.mul (F.add F.zero F.one) (F.mul (F.add (F.add F.zero F.one) F.one) c)) (F.mul u F.zero) = _
  exact (Core.RingNF.ring_eq F.toCRing [c, u] (E.a (E.m (E.a E.z E.o) (E.m (E.a (E.a E.z E.o) E.o) (E.v 0))) (E.m (E.v 1) E.z)) (E.a (E.v 0) (E.v 0)) (by decide +kernel))

/-- Second differences of a function of jumps whose second derivative is at least `κ` away
    from the points of `BS`. -/
theorem second_diff_strong {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (hD : 3 ≤ D + 2)
    (l : List (α × List α)) (BS : List α) (a b : α)
    (hlen : All (fun j => j.2.length ≤ D + 2) l) (hbs : All (fun j => Mem j.1 BS) l)
    (h0 : All (fun j => Lt F a j.1 → F.le j.1 b → evalK F.toCRing F.zero j.2 = F.zero) l)
    (h1 : All (fun j => Lt F a j.1 → F.le j.1 b →
      F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing j.2))) l)
    (κ : α)
    (h2 : ∀ r, Lt F a r → Lt F r b → All (fun x => r = x → False) BS →
      F.le κ (evalJ F (derJ F (derJ F l)) r))
    (y ε : α) (hε : F.le F.zero ε) (hya : F.le a (F.sub y ε)) (hyb : F.le (F.add y ε) b) :
    F.le (F.add (F.add (evalJ F l y) (evalJ F l y)) (F.mul κ (F.mul ε ε)))
      (F.add (evalJ F l (F.add y ε)) (evalJ F l (F.sub y ε))) := by
  have hy1 : F.le (F.sub y ε) y := by
    have t := F.add_le_add_left (F.sub y ε) hε
    have e : F.add (F.sub y ε) ε = y := (Core.RingNF.ring_eq F.toCRing [y, ε] (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
    rw [F.add_zero, e] at t
    exact t
  have hy2 : F.le y (F.add y ε) := by
    have t := F.add_le_add_left y hε
    rw [F.add_zero] at t
    exact t
  have hay : F.le a y := F.le_trans hya hy1
  have hay2 : F.le a (F.add y ε) := F.le_trans hay hy2
  -- the list with the quadratic `-κ (x - a)^2` added to twice the function
  have ev : ∀ x, F.le a x →
      evalJ F (app l (app l [(a, [F.zero, F.zero, F.neg κ])])) x =
        F.add (F.add (evalJ F l x) (evalJ F l x)) (F.mul (F.neg κ) (F.mul (F.sub x a) (F.sub x a))) :=
    fun x hx => by
      rw [evalJ_app, evalJ_app]
      show F.add (evalJ F l x) (F.add (evalJ F l x)
        (F.add (gate F (F.leB a x) (evalK F.toCRing (F.sub x a) [F.zero, F.zero, F.neg κ])) F.zero)) = _
      rw [F.le_leB a x hx, gate_true, eval_quad, F.add_zero, F.add_assoc]
  have dv : ∀ r, F.le a r →
      evalJ F (derJ F (derJ F (app l (app l [(a, [F.zero, F.zero, F.neg κ])])))) r =
        F.sub (F.add (evalJ F (derJ F (derJ F l)) r) (evalJ F (derJ F (derJ F l)) r)) (F.add κ κ) :=
    fun r hr => by
      rw [derJ_app, derJ_app, derJ_app, derJ_app, evalJ_app, evalJ_app]
      show F.add (evalJ F (derJ F (derJ F l)) r) (F.add (evalJ F (derJ F (derJ F l)) r)
        (F.add (gate F (F.leB a r) (evalK F.toCRing (F.sub r a)
          (derivK F.toOrderedRing (derivK F.toOrderedRing [F.zero, F.zero, F.neg κ])))) F.zero)) = _
      rw [F.le_leB a r hr, gate_true, der2_quad]
      exact (Core.RingNF.ring_eq F.toCRing [evalJ F (derJ F (derJ F l)) r, κ] (E.a (E.v 0) (E.a (E.v 0) (E.a (E.a (E.g (E.v 1)) (E.g (E.v 1))) E.z))) (E.s (E.a (E.v 0) (E.v 0)) (E.a (E.v 1) (E.v 1))) (by decide +kernel))
  have key := second_diff F D Q (app l (app l [(a, [F.zero, F.zero, F.neg κ])])) (a :: BS) a b
    (All_app _ _ hlen (All_app _ _ hlen ⟨hD, True.intro⟩))
    (All_app _ _ (All_mono (fun _ hj => Or.inr hj) l hbs)
      (All_app _ _ (All_mono (fun _ hj => Or.inr hj) l hbs) ⟨Or.inl rfl, True.intro⟩))
    (All_app _ _ h0 (All_app _ _ h0
      ⟨fun hlt _ => False.elim (lt_irrefl F a hlt), True.intro⟩))
    (All_app _ _ h1 (All_app _ _ h1
      ⟨fun hlt _ => False.elim (lt_irrefl F a hlt), True.intro⟩))
    (fun r har hrb hn => by
      rw [dv r (lt_le F har)]
      have t := h2 r har hrb hn.2
      exact F.nonneg_sub_of_le (add_le_add F.toOrderedRing t t))
    y ε hε hya hyb
  rw [ev y hay, ev (F.add y ε) hay2, ev (F.sub y ε) hya] at key
  have t := F.nonneg_sub_of_le key
  have e : F.sub
      (F.add (F.add (F.add (evalJ F l (F.add y ε)) (evalJ F l (F.add y ε)))
          (F.mul (F.neg κ) (F.mul (F.sub (F.add y ε) a) (F.sub (F.add y ε) a))))
        (F.add (F.add (evalJ F l (F.sub y ε)) (evalJ F l (F.sub y ε)))
          (F.mul (F.neg κ) (F.mul (F.sub (F.sub y ε) a) (F.sub (F.sub y ε) a)))))
      (F.add (F.add (F.add (evalJ F l y) (evalJ F l y)) (F.mul (F.neg κ) (F.mul (F.sub y a) (F.sub y a))))
        (F.add (F.add (evalJ F l y) (evalJ F l y)) (F.mul (F.neg κ) (F.mul (F.sub y a) (F.sub y a))))) =
      F.add
        (F.sub (F.add (evalJ F l (F.add y ε)) (evalJ F l (F.sub y ε)))
          (F.add (F.add (evalJ F l y) (evalJ F l y)) (F.mul κ (F.mul ε ε))))
        (F.sub (F.add (evalJ F l (F.add y ε)) (evalJ F l (F.sub y ε)))
          (F.add (F.add (evalJ F l y) (evalJ F l y)) (F.mul κ (F.mul ε ε)))) :=
    (Core.RingNF.ring_eq F.toCRing [evalJ F l y, evalJ F l (F.add y ε), evalJ F l (F.sub y ε), κ, y, ε, a] (E.s (E.a (E.a (E.a (E.v 1) (E.v 1)) (E.m (E.g (E.v 3)) (E.m (E.s (E.a (E.v 4) (E.v 5)) (E.v 6)) (E.s (E.a (E.v 4) (E.v 5)) (E.v 6))))) (E.a (E.a (E.v 2) (E.v 2)) (E.m (E.g (E.v 3)) (E.m (E.s (E.s (E.v 4) (E.v 5)) (E.v 6)) (E.s (E.s (E.v 4) (E.v 5)) (E.v 6)))))) (E.a (E.a (E.a (E.v 0) (E.v 0)) (E.m (E.g (E.v 3)) (E.m (E.s (E.v 4) (E.v 6)) (E.s (E.v 4) (E.v 6))))) (E.a (E.a (E.v 0) (E.v 0)) (E.m (E.g (E.v 3)) (E.m (E.s (E.v 4) (E.v 6)) (E.s (E.v 4) (E.v 6))))))) (E.a (E.s (E.a (E.v 1) (E.v 2)) (E.a (E.a (E.v 0) (E.v 0)) (E.m (E.v 3) (E.m (E.v 5) (E.v 5))))) (E.s (E.a (E.v 1) (E.v 2)) (E.a (E.a (E.v 0) (E.v 0)) (E.m (E.v 3) (E.m (E.v 5) (E.v 5)))))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing (nonneg_of_double F.toOrderedRing (fLinear F) t)

/-! ## 6. The far end of the pieces -/

theorem lt_of_sub_pos {α : Type} (F : OField α) {a b : α} (h : Lt F F.zero (F.sub b a)) : Lt F a b :=
  fun hle => h (by
    have t := neg_le_neg F.toOrderedRing (F.nonneg_sub_of_le hle)
    rw [neg_zero, neg_sub] at t
    exact t)

theorem add_pos_nonneg {α : Type} (F : OField α) {a b : α} (ha : Lt F F.zero a) (hb : F.le F.zero b) :
    Lt F F.zero (F.add a b) := fun hle => ha (by
  have t := F.add_le_add_left a hb
  rw [F.add_zero] at t
  exact F.le_trans t hle)

/-- With the far end `3 N`, jumps in `[0, N]` and a lag strictly between `-N` and `N`, all
    products of pieces end at the common far end. -/
theorem far_ok {α : Type} (F : OField α) (N t : α) (n : Nat) (hN : Lt F F.zero N)
    (h1 : Lt F (F.neg N) t) (h2 : Lt F t N) : ∀ l : List (α × List α),
    All (fun j => F.le F.zero j.1 ∧ F.le j.1 N ∧ j.2.length ≤ n) l →
      All (fun j => Lt F (F.sub j.1 t) (minF F (F.add (F.add N N) N) (F.sub (F.add (F.add N N) N) t)) ∧
          j.2.length ≤ n) l ∧
        All (fun i => Lt F i.1 (minF F (F.add (F.add N N) N) (F.sub (F.add (F.add N N) N) t)) ∧
          i.2.length ≤ n) l
  | [], _ => ⟨True.intro, True.intro⟩
  | j :: js, h => by
    have ih := far_ok F N t n hN h1 h2 js h.2
    have hs := F.nonneg_sub_of_le h.1.2.1
    have p2 : Lt F F.zero (F.add N N) := add_pos_nonneg F hN (lt_le F hN)
    have pa : Lt F j.1 (F.add (F.add N N) N) := lt_of_sub_pos F (by
      have e : F.sub (F.add (F.add N N) N) j.1 = F.add (F.add N N) (F.sub N j.1) :=
        (Core.RingNF.ring_eq F.toCRing [N, j.1] (E.s (E.a (E.a (E.v 0) (E.v 0)) (E.v 0)) (E.v 1)) (E.a (E.a (E.v 0) (E.v 0)) (E.s (E.v 0) (E.v 1))) (by decide +kernel))
      rw [e]
      exact add_pos_nonneg F p2 hs)
    have pb : Lt F (F.sub j.1 t) (F.sub (F.add (F.add N N) N) t) := lt_sub_right F t pa
    have pc : Lt F j.1 (F.sub (F.add (F.add N N) N) t) := lt_of_sub_pos F (by
      have e : F.sub (F.sub (F.add (F.add N N) N) t) j.1 = F.add (F.add N (F.sub N t)) (F.sub N j.1) :=
        (Core.RingNF.ring_eq F.toCRing [N, t, j.1] (E.s (E.s (E.a (E.a (E.v 0) (E.v 0)) (E.v 0)) (E.v 1)) (E.v 2)) (E.a (E.a (E.v 0) (E.s (E.v 0) (E.v 1))) (E.s (E.v 0) (E.v 2))) (by decide +kernel))
      rw [e]
      exact add_pos_nonneg F (add_pos_nonneg F hN (lt_le F (sub_pos F h2))) hs)
    have pd : Lt F (F.sub j.1 t) (F.add (F.add N N) N) := lt_of_sub_pos F (by
      have e : F.sub (F.add (F.add N N) N) (F.sub j.1 t) =
          F.add (F.add N (F.sub t (F.neg N))) (F.sub N j.1) :=
        (Core.RingNF.ring_eq F.toCRing [N, t, j.1] (E.s (E.a (E.a (E.v 0) (E.v 0)) (E.v 0)) (E.s (E.v 2) (E.v 1))) (E.a (E.a (E.v 0) (E.s (E.v 1) (E.g (E.v 0)))) (E.s (E.v 0) (E.v 2))) (by decide +kernel))
      rw [e]
      exact add_pos_nonneg F (add_pos_nonneg F hN (lt_le F (sub_pos F h1))) hs)
    exact ⟨⟨⟨minF_lt F pd pb, h.1.2.2⟩, ih.1⟩, ⟨⟨minF_lt F pa pc, h.1.2.2⟩, ih.2⟩⟩

end Core.PairCalc

-- [trism-project] module Core.AcorrSem

/-!
# Core.AcorrSem — L0 the density of a witness: its jumps, its pieces and its mass

The density `b` of a witness is the function of the jumps `(S_i, J_i)`: the breakpoints with the
jump polynomials of the list program. This module proves, in every ordered field,

* `seg_eval`: at every point the function of the jumps is the piece that contains the point
  (zero before the first breakpoint and after the closing one);
* `tot_zero`: all jump polynomials together add up to zero;
* `dens_nonneg`: the certificates of the pieces make the density nonnegative everywhere;
* `mass_top` and `mh_cast`: the antiderivatives of the jumps add up to the sum of the integrals
  of the pieces, which is the mass that the integer program computes.
-/

namespace Core.AcorrSem

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.Kron
open Core.AcorrList
open Core.JumpCalc
open Core.ChebSem
open Core.PairCalc
open Core.AcorrCert

/-! ## 1. The jumps in the field -/

/-- Jump polynomials with their breakpoints. -/
noncomputable def zipJ : List (List Int) → List Int → List (Int × List Int)
  | [] => fun _ => []
  | j :: js' => fun ss =>
    match ss with
    | [] => []
    | s :: ss' => (s, j) :: zipJ js' ss'

/-- The images of the jumps in the field. -/
noncomputable def castJ {α : Type} (F : OField α) : List (Int × List Int) → List (α × List α)
  | [] => []
  | e :: es => (intCast F.toOrderedRing e.1, cK F e.2) :: castJ F es

theorem sumL_castJ {α : Type} (F : OField α) (f : α × List α → α) : ∀ l : List (Int × List Int),
    sumL F.toCRing (castJ F l) f = sumL F.toCRing l (fun e => f (intCast F.toOrderedRing e.1, cK F e.2))
  | [] => rfl
  | e :: es => by
    show F.add (f (intCast F.toOrderedRing e.1, cK F e.2)) (sumL F.toCRing (castJ F es) f) =
      F.add (f (intCast F.toOrderedRing e.1, cK F e.2))
        (sumL F.toCRing es (fun e => f (intCast F.toOrderedRing e.1, cK F e.2)))
    rw [sumL_castJ F f es]

theorem all_castJ {α : Type} (F : OField α) {P : α × List α → Prop} : ∀ l : List (Int × List Int),
    All (fun e => P (intCast F.toOrderedRing e.1, cK F e.2)) l → All P (castJ F l)
  | [], _ => True.intro
  | _ :: es, h => ⟨h.1, all_castJ F es h.2⟩

theorem all_zip_pts {A : Int → Prop} : ∀ (js : List (List Int)) (ss : List Int),
    All A ss → All (fun e => A e.1) (zipJ js ss)
  | [], _, _ => True.intro
  | _ :: _, [], _ => True.intro
  | _ :: js', _ :: ss', h => ⟨h.1, all_zip_pts js' ss' h.2⟩

theorem all_zip_pol {B : List Int → Prop} : ∀ (js : List (List Int)) (ss : List Int),
    All B js → All (fun e => B e.2) (zipJ js ss)
  | [], _, _ => True.intro
  | _ :: _, [], _ => True.intro
  | _ :: js', _ :: ss', h => ⟨h.1, all_zip_pol js' ss' h.2⟩

theorem all_and {β : Type} {P Qp : β → Prop} : ∀ l : List β, All P l → All Qp l →
    All (fun x => P x ∧ Qp x) l
  | [], _, _ => True.intro
  | _ :: xs, h1, h2 => ⟨⟨h1.1, h2.1⟩, all_and xs h1.2 h2.2⟩

theorem short_all (n : Nat) : ∀ ps : List (List Int), allShort n ps = true →
    All (fun p => p.length ≤ n) ps
  | [], _ => True.intro
  | p :: ps, h => by
    have c := both h
    have t : p.length ≤ n := by
      rw [← lenL_eq]
      exact Nat.le_of_ble_eq_true c.1
    exact ⟨t, short_all n ps c.2⟩

/-- The jump polynomials are as short as the pieces. -/
theorem len_jumps (m : Nat) : ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int),
    All (fun p => p.length ≤ m) ps → pPrev.length ≤ m →
      All (fun j => j.length ≤ m) (jumpsL ss ps sPrev pPrev)
  | [], _, _, _, _, _ => True.intro
  | s :: _, [], sPrev, pPrev, _, hp => by
    refine ⟨?_, True.intro⟩
    show (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)).length ≤ m
    rw [len_negK, len_shiftK]
    exact hp
  | s :: ss, p :: ps', sPrev, pPrev, h, hp => by
    refine ⟨?_, len_jumps m ss ps' s p h.2 h.1⟩
    show (addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))).length ≤ m
    exact len_addK_le intRing m p _ h.1 (by
      rw [len_negK, len_shiftK]
      exact hp)

theorem eval_cK {α : Type} (F : OField α) (x : Int) (p : List Int) :
    evalK F.toCRing (intCast F.toOrderedRing x) (cK F p) = intCast F.toOrderedRing (evalK intRing x p) :=
  eval_mapK (intHom F.toOrderedRing) x p

/-- A jump at `s` is the piece that starts there minus the piece that ends there. -/
theorem jump_val {α : Type} (F : OField α) (y : α) (s sPrev : Int) (p pPrev : List Int) :
    evalK F.toCRing (F.sub y (intCast F.toOrderedRing s))
        (cK F (addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)))) =
      F.add (evalK F.toCRing (F.sub y (intCast F.toOrderedRing s)) (cK F p))
        (F.neg (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev))) := by
  have e : F.add (F.sub y (intCast F.toOrderedRing s)) (intCast F.toOrderedRing (Int.sub s sPrev)) =
      F.sub y (intCast F.toOrderedRing sPrev) := by
    rw [cast_isub]
    exact (Core.RingNF.ring_eq F.toCRing [y, intCast F.toOrderedRing s, intCast F.toOrderedRing sPrev] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  rw [cK_add, cK_neg, cK_shift, eval_addK, eval_negK, eval_shiftK, e]

/-- The closing jump is minus the last piece. -/
theorem close_val {α : Type} (F : OField α) (y : α) (s sPrev : Int) (pPrev : List Int) :
    evalK F.toCRing (F.sub y (intCast F.toOrderedRing s))
        (cK F (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))) =
      F.neg (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) := by
  have e : F.add (F.sub y (intCast F.toOrderedRing s)) (intCast F.toOrderedRing (Int.sub s sPrev)) =
      F.sub y (intCast F.toOrderedRing sPrev) := by
    rw [cast_isub]
    exact (Core.RingNF.ring_eq F.toCRing [y, intCast F.toOrderedRing s, intCast F.toOrderedRing sPrev] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  rw [cK_neg, cK_shift, eval_negK, eval_shiftK, e]

/-! ## 2. The function of the jumps is the piece that contains the point -/

/-- Every breakpoint is at most every later one. -/
def SortedS {α : Type} (F : OField α) : List Int → Prop
  | [] => True
  | s :: ss => All (fun s' => F.le (intCast F.toOrderedRing s) (intCast F.toOrderedRing s')) ss ∧ SortedS F ss

theorem sorted_of_incr {α : Type} (F : OField α) : ∀ ss : List Int, incr ss = true → SortedS F ss
  | [], _ => True.intro
  | [_], _ => ⟨True.intro, True.intro⟩
  | a :: b :: rest, h => by
    have c := both h
    have ih := sorted_of_incr F (b :: rest) c.2
    exact ⟨⟨lt_le F (leI_lt F a b c.1),
      All_mono (fun _ hx => F.le_trans (lt_le F (leI_lt F a b c.1)) hx) rest ih.1⟩, ih⟩

/-- The value at `y` of the piece that contains `y`; zero after the closing breakpoint. -/
noncomputable def segVal {α : Type} (F : OField α) (y : α) :
    List Int → List (List Int) → Int → List Int → α
  | [] => fun _ sPrev pPrev => evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)
  | s :: ss => fun ps sPrev pPrev =>
    bsel (F.leB (intCast F.toOrderedRing s) y)
      (match ps with
       | [] => F.zero
       | p :: ps' => segVal F y ss ps' s p)
      (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev))

theorem zip_above {α : Type} (F : OField α) (y : α) : ∀ (js : List (List Int)) (ss : List Int),
    All (fun s => Lt F y (intCast F.toOrderedRing s)) ss →
      All (fun j => Lt F y j.1) (castJ F (zipJ js ss))
  | [], _, _ => True.intro
  | _ :: _, [], _ => True.intro
  | _ :: js', _ :: ss', h => ⟨h.1, zip_above F y js' ss' h.2⟩

/-- The jumps up to `y`, together with the piece before the first of them, give the piece
    that contains `y`. -/
theorem seg_eval {α : Type} (F : OField α) (y : α) :
    ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int), SortedS F ss →
      F.add (evalJ F (castJ F (zipJ (jumpsL ss ps sPrev pPrev) ss)) y)
          (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) =
        segVal F y ss ps sPrev pPrev
  | [], _, _, _, _ => F.zero_add _
  | s :: _, [], sPrev, pPrev, _ => by
    show F.add (F.add (gate F (F.leB (intCast F.toOrderedRing s) y)
          (evalK F.toCRing (F.sub y (intCast F.toOrderedRing s))
            (cK F (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))))) F.zero)
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) =
      bsel (F.leB (intCast F.toOrderedRing s) y) F.zero
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev))
    rw [close_val]
    cases F.leB (intCast F.toOrderedRing s) y with
    | true =>
      exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)] (E.a (E.a (E.g (E.v 0)) E.z) (E.v 0)) E.z (by decide +kernel))
    | false =>
      exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)] (E.a (E.a E.z E.z) (E.v 0)) (E.v 0) (by decide +kernel))
  | s :: ss, p :: ps', sPrev, pPrev, hs => by
    show F.add (F.add (gate F (F.leB (intCast F.toOrderedRing s) y)
          (evalK F.toCRing (F.sub y (intCast F.toOrderedRing s))
            (cK F (addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))))))
          (evalJ F (castJ F (zipJ (jumpsL ss ps' s p) ss)) y))
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) =
      bsel (F.leB (intCast F.toOrderedRing s) y) (segVal F y ss ps' s p)
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev))
    rw [jump_val]
    cases hb : F.leB (intCast F.toOrderedRing s) y with
    | true =>
      have ih := seg_eval F y ss ps' s p hs.2
      show F.add (F.add (F.add (evalK F.toCRing (F.sub y (intCast F.toOrderedRing s)) (cK F p))
            (F.neg (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev))))
          (evalJ F (castJ F (zipJ (jumpsL ss ps' s p) ss)) y))
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) =
        segVal F y ss ps' s p
      exact ((Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub y (intCast F.toOrderedRing s)) (cK F p), evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev), evalJ F (castJ F (zipJ (jumpsL ss ps' s p) ss)) y] (E.a (E.a (E.a (E.v 0) (E.g (E.v 1))) (E.v 2)) (E.v 1)) (E.a (E.v 2) (E.v 0)) (by decide +kernel))).trans ih
    | false =>
      have hy : Lt F y (intCast F.toOrderedRing s) := lt_of_leB_false F hb
      have hz := evalJ_none F y _ (zip_above F y (jumpsL ss ps' s p) ss
        (All_mono (fun _ hx => lt_of_lt_of_le F hy hx) ss hs.1))
      show F.add (F.add F.zero (evalJ F (castJ F (zipJ (jumpsL ss ps' s p) ss)) y))
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) =
        evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)
      rw [hz]
      exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)] (E.a (E.a E.z E.z) (E.v 0)) (E.v 0) (by decide +kernel))

/-- The list of breakpoints ends with the closing one: one breakpoint more than pieces. -/
noncomputable def closeB : List Int → List (List Int) → Bool
  | [] => fun _ => false
  | _ :: ss => fun ps =>
    match ps with
    | [] => true
    | _ :: ps' => closeB ss ps'

/-- All jump polynomials together, with the piece before the first of them, add up to zero. -/
theorem tot_zero {α : Type} (F : OField α) (y : α) :
    ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int), closeB ss ps = true →
      F.add (sumJ F (castJ F (zipJ (jumpsL ss ps sPrev pPrev) ss)) y)
          (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) = F.zero
  | [], _, _, _, h => Bool.noConfusion h
  | s :: _, [], sPrev, pPrev, _ => by
    show F.add (F.add (evalK F.toCRing (F.sub y (intCast F.toOrderedRing s))
          (cK F (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)))) F.zero)
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) = F.zero
    rw [close_val]
    exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)] (E.a (E.a (E.g (E.v 0)) E.z) (E.v 0)) E.z (by decide +kernel))
  | s :: ss, p :: ps', sPrev, pPrev, h => by
    have ih := tot_zero F y ss ps' s p h
    show F.add (F.add (evalK F.toCRing (F.sub y (intCast F.toOrderedRing s))
          (cK F (addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)))))
          (sumJ F (castJ F (zipJ (jumpsL ss ps' s p) ss)) y))
        (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)) = F.zero
    rw [jump_val]
    exact ((Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub y (intCast F.toOrderedRing s)) (cK F p), evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev), sumJ F (castJ F (zipJ (jumpsL ss ps' s p) ss)) y] (E.a (E.a (E.a (E.v 0) (E.g (E.v 1))) (E.v 2)) (E.v 1)) (E.a (E.v 2) (E.v 0)) (by decide +kernel))).trans ih

/-! ## 3. The certificates of the pieces -/

/-- The polynomial behind a certificate is nonnegative wherever the certificate is read. -/
def NN {α : Type} (F : OField α) (c : List Int) : Prop :=
  ∀ z, F.le (F.mul z z) F.one → F.le F.zero (chebSum F.toOrderedRing z c)

/-- From the breakpoint `sPrev` on: every piece is nonnegative on its interval and the list
    closes. -/
def PosFrom {α : Type} (F : OField α) : List Int → List (List Int) → Int → List Int → Prop
  | [] => fun _ _ _ => False
  | s :: ss => fun ps sPrev pPrev =>
    (∀ y, F.le (intCast F.toOrderedRing sPrev) y → F.le y (intCast F.toOrderedRing s) →
      F.le F.zero (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev))) ∧
    (match ps with
     | [] => True
     | p :: ps' => PosFrom F ss ps' s p)

theorem seg_nonneg {α : Type} (F : OField α) (y : α) :
    ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int),
      PosFrom F ss ps sPrev pPrev → F.le (intCast F.toOrderedRing sPrev) y →
      F.le F.zero (segVal F y ss ps sPrev pPrev)
  | [], _, _, _, h, _ => False.elim h
  | s :: _, [], sPrev, pPrev, h, hy => by
    show F.le F.zero (bsel (F.leB (intCast F.toOrderedRing s) y) F.zero
      (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)))
    cases hb : F.leB (intCast F.toOrderedRing s) y with
    | true => exact F.le_refl _
    | false => exact h.1 y hy (lt_le F (lt_of_leB_false F hb))
  | s :: ss, p :: ps', sPrev, pPrev, h, hy => by
    show F.le F.zero (bsel (F.leB (intCast F.toOrderedRing s) y) (segVal F y ss ps' s p)
      (evalK F.toCRing (F.sub y (intCast F.toOrderedRing sPrev)) (cK F pPrev)))
    cases hb : F.leB (intCast F.toOrderedRing s) y with
    | true => exact seg_nonneg F y ss ps' s p h.2 (F.leB_le _ _ hb)
    | false => exact h.1 y hy (lt_le F (lt_of_leB_false F hb))

/-- The certificates of the pieces after the first one. -/
theorem pos_tail {α : Type} (F : OField α) :
    ∀ (ss : List Int) (ps' : List (List Int)) (s : Int) (p : List Int),
      closeB ss ps' = true → incr (s :: ss) = true →
      All (NN F) (pieceCertsL (s :: ss) (p :: ps') false) → PosFrom F ss ps' s p
  | [], _, _, _, h, _, _ => Bool.noConfusion h
  | s' :: ss2, ps', s, p, hc, hi, hn => by
    have ci := both hi
    have hw : Lt F F.zero (intCast F.toOrderedRing (Int.sub s' s)) := by
      rw [cast_isub]
      exact sub_pos F (leI_lt F s s' ci.1)
    have hn' : NN F (chebL (Int.sub s' s) (Int.ofNat 2) p) ∧
        All (NN F) (pieceCertsL (s' :: ss2) ps' false) := hn
    refine ⟨fun y h1 h2 => ?_, ?_⟩
    · exact cert_right F (Int.sub s' s) p hw hn'.1 (F.sub y (intCast F.toOrderedRing s))
        (F.nonneg_sub_of_le h1) (by
          rw [cast_isub]
          exact le_sub_right F (intCast F.toOrderedRing s) h2)
    · cases ps' with
      | nil => exact True.intro
      | cons p1 ps'' => exact pos_tail F ss2 ps'' s' p1 hc ci.2 hn'.2

noncomputable def headP : List (List Int) → List Int
  | [] => []
  | p :: _ => p

/-- The density is nonnegative everywhere: the first piece vanishes at its breakpoint and is
    certified after division by the distance to it, the others are certified as they are. -/
theorem dens_nonneg {α : Type} (F : OField α) : ∀ (ss : List Int) (ps : List (List Int)),
    closeB ss ps = true → incr ss = true → eqI (headI (headP ps)) (Int.ofNat 0) = true →
    All (NN F) (pieceCertsL ss ps true) → ∀ y : α, F.le F.zero (segVal F y ss ps (Int.ofNat 0) [])
  | [], _, hc, _, _, _, _ => Bool.noConfusion hc
  | s0 :: _, [], _, _, _, _, y => by
    show F.le F.zero (bsel (F.leB (intCast F.toOrderedRing s0) y) F.zero F.zero)
    cases F.leB (intCast F.toOrderedRing s0) y with
    | true => exact F.le_refl _
    | false => exact F.le_refl _
  | _ :: [], _ :: _, hc, _, _, _, _ => Bool.noConfusion hc
  | s0 :: s1 :: ss2, p0 :: ps1, hc, hi, h0, hn, y => by
    have ci := both hi
    have hp0 : headI p0 = Int.ofNat 0 := eqI_eq _ _ h0
    have hn' : NN F (chebL (Int.sub s1 s0) (Int.ofNat 2) (tailK p0)) ∧
        All (NN F) (pieceCertsL (s1 :: ss2) ps1 false) := hn
    have hw : Lt F F.zero (intCast F.toOrderedRing (Int.sub s1 s0)) := by
      rw [cast_isub]
      exact sub_pos F (leI_lt F s0 s1 ci.1)
    have pos : PosFrom F (s1 :: ss2) ps1 s0 p0 := by
      refine ⟨fun x h1 h2 => ?_, ?_⟩
      · have t := cert_right F (Int.sub s1 s0) (tailK p0) hw hn'.1 (F.sub x (intCast F.toOrderedRing s0))
          (F.nonneg_sub_of_le h1) (by
            rw [cast_isub]
            exact le_sub_right F (intCast F.toOrderedRing s0) h2)
        have t2 := F.mul_nonneg (F.nonneg_sub_of_le h1) t
        rw [eval_cK_split, hp0]
        show F.le F.zero (F.add F.zero (F.mul (F.sub x (intCast F.toOrderedRing s0))
          (evalK F.toCRing (F.sub x (intCast F.toOrderedRing s0)) (cK F (tailK p0)))))
        rw [F.zero_add]
        exact t2
      · cases ps1 with
        | nil => exact True.intro
        | cons p1 ps2 => exact pos_tail F ss2 ps2 s1 p1 hc ci.2 hn'.2
    show F.le F.zero (bsel (F.leB (intCast F.toOrderedRing s0) y) (segVal F y (s1 :: ss2) ps1 s0 p0) F.zero)
    cases hb : F.leB (intCast F.toOrderedRing s0) y with
    | true => exact seg_nonneg F y (s1 :: ss2) ps1 s0 p0 pos (F.leB_le _ _ hb)
    | false => exact F.le_refl _

/-! ## 4. The mass -/

/-- The mass weights are exact quotients: `(f / (k + 1)) (k + 1) = f`. -/
noncomputable def mwB (f : Nat) : Nat → Nat → Bool
  | 0 => fun _ => true
  | len + 1 => fun k => Nat.beq ((f / (k + 1)) * (k + 1)) f && mwB f len (k + 1)

theorem antiFrom_addK {α : Type} (F : OField α) : ∀ (a b : List α) (k : Nat),
    antiFrom F k (addK F.toCRing a b) = addK F.toCRing (antiFrom F k a) (antiFrom F k b)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, k => by
    show F.mul (F.inv (natCast F.toOrderedRing k)) (F.add a b) :: antiFrom F (k + 1) (addK F.toCRing as bs) =
      F.add (F.mul (F.inv (natCast F.toOrderedRing k)) a) (F.mul (F.inv (natCast F.toOrderedRing k)) b) ::
        addK F.toCRing (antiFrom F (k + 1) as) (antiFrom F (k + 1) bs)
    rw [antiFrom_addK F as bs (k + 1), F.left_distrib]

theorem anti_add {α : Type} (F : OField α) (z : α) (a b : List α) :
    evalK F.toCRing z (antiK F (addK F.toCRing a b)) =
      F.add (evalK F.toCRing z (antiK F a)) (evalK F.toCRing z (antiK F b)) := by
  show F.add F.zero (F.mul z (evalK F.toCRing z (antiFrom F 1 (addK F.toCRing a b)))) =
    F.add (F.add F.zero (F.mul z (evalK F.toCRing z (antiFrom F 1 a))))
      (F.add F.zero (F.mul z (evalK F.toCRing z (antiFrom F 1 b))))
  rw [antiFrom_addK, eval_addK]
  exact (Core.RingNF.ring_eq F.toCRing [z, evalK F.toCRing z (antiFrom F 1 a), evalK F.toCRing z (antiFrom F 1 b)] (E.a E.z (E.m (E.v 0) (E.a (E.v 1) (E.v 2)))) (E.a (E.a E.z (E.m (E.v 0) (E.v 1))) (E.a E.z (E.m (E.v 0) (E.v 2)))) (by decide +kernel))

/-- The weighted list of a piece has `f` times the value of its antiderivative, up to the
    factor `Λ`. -/
theorem mw_eval {α : Type} (F : OField α) (f : Nat) (lam : α) : ∀ (c : List Int) (len k : Nat),
    mwB f len k = true → c.length ≤ len →
      evalK F.toCRing lam (cK F (zipMul (massWeights f len k) c)) =
        F.mul (natCast F.toOrderedRing f) (evalK F.toCRing lam (antiFrom F (k + 1) (cK F c)))
  | [], len, _, _, _ => by
    cases len with
    | zero => exact (F.mul_zero _).symm
    | succ _ => exact (F.mul_zero _).symm
  | _ :: _, 0, _, _, hl => absurd hl (Nat.not_succ_le_zero _)
  | c0 :: cs, len + 1, k, hb, hl => by
    have cb := both hb
    have ih := mw_eval F f lam cs len (k + 1) cb.2 (Nat.le_of_succ_le_succ hl)
    have hq : natCast F.toOrderedRing (f / (k + 1)) =
        F.mul (natCast F.toOrderedRing f) (F.inv (natCast F.toOrderedRing (k + 1))) := by
      have t := congrArg (natCast F.toOrderedRing) (Nat.eq_of_beq_eq_true cb.1)
      rw [cast_mul] at t
      rw [← t, F.mul_assoc, F.mul_inv _ (cast_ne F k), F.mul_one]
    show F.add (intCast F.toOrderedRing (Int.mul (Int.ofNat (f / (k + 1))) c0))
        (F.mul lam (evalK F.toCRing lam (cK F (zipMul (massWeights f len (k + 1)) cs)))) =
      F.mul (natCast F.toOrderedRing f)
        (F.add (F.mul (F.inv (natCast F.toOrderedRing (k + 1))) (intCast F.toOrderedRing c0))
          (F.mul lam (evalK F.toCRing lam (antiFrom F (k + 1 + 1) (cK F cs)))))
    rw [ih, cast_imul]
    show F.add (F.mul (natCast F.toOrderedRing (f / (k + 1))) (intCast F.toOrderedRing c0)) _ = _
    rw [hq]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing f, F.inv (natCast F.toOrderedRing (k + 1)), intCast F.toOrderedRing c0, lam, evalK F.toCRing lam (antiFrom F (k + 1 + 1) (cK F cs))] (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 3) (E.m (E.v 0) (E.v 4)))) (E.m (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4)))) (by decide +kernel))

/-- The sum of the integrals of the pieces over their intervals. -/
noncomputable def pieceMass {α : Type} (F : OField α) : List Int → List (List Int) → α
  | [] => fun _ => F.zero
  | s :: ss => fun ps =>
    match ss with
    | [] => F.zero
    | s' :: _ =>
      match ps with
      | [] => F.zero
      | p :: ps' =>
        F.add (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s' s)) (antiK F (cK F p)))
          (pieceMass F ss ps')

/-- The integer mass of the program is `f` times the sum of the integrals of the pieces. -/
theorem bulk_cast {α : Type} (F : OField α) (f len : Nat) (hb : mwB f len 0 = true) :
    ∀ (ss : List Int) (ps : List (List Int)), All (fun p => p.length ≤ len) ps →
      intCast F.toOrderedRing (bulkMass (massWeights f len 0) ss ps) =
        F.mul (natCast F.toOrderedRing f) (pieceMass F ss ps)
  | [], _, _ => (F.mul_zero _).symm
  | [_], _, _ => (F.mul_zero _).symm
  | _ :: _ :: _, [], _ => (F.mul_zero _).symm
  | s :: s' :: ss2, p :: ps', h => by
    have ih := bulk_cast F f len hb (s' :: ss2) ps' h.2
    show intCast F.toOrderedRing (Int.add
        (Int.mul (Int.sub s' s) (horner (Int.sub s' s) (zipMul (massWeights f len 0) p)))
        (bulkMass (massWeights f len 0) (s' :: ss2) ps')) =
      F.mul (natCast F.toOrderedRing f)
        (F.add (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s' s)) (antiK F (cK F p)))
          (pieceMass F (s' :: ss2) ps'))
    rw [cast_iadd, cast_imul, ih, horner_eq, ← eval_cK, mw_eval F f _ p len 0 hb h.1]
    show F.add (F.mul (intCast F.toOrderedRing (Int.sub s' s)) (F.mul (natCast F.toOrderedRing f)
          (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s' s)) (antiFrom F 1 (cK F p)))))
        (F.mul (natCast F.toOrderedRing f) (pieceMass F (s' :: ss2) ps')) =
      F.mul (natCast F.toOrderedRing f)
        (F.add (F.add F.zero (F.mul (intCast F.toOrderedRing (Int.sub s' s))
            (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s' s)) (antiFrom F 1 (cK F p)))))
          (pieceMass F (s' :: ss2) ps'))
    exact (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing (Int.sub s' s), natCast F.toOrderedRing f, evalK F.toCRing (intCast F.toOrderedRing (Int.sub s' s)) (antiFrom F 1 (cK F p)), pieceMass F (s' :: ss2) ps'] (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.v 3))) (E.m (E.v 1) (E.a (E.a E.z (E.m (E.v 0) (E.v 2))) (E.v 3))) (by decide +kernel))

/-- The antiderivative of a jump at `s`. -/
theorem jump_mass {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (x : α) (s sPrev : Int)
    (p pPrev : List Int) (hp : pPrev.length ≤ D + 1) :
    evalK F.toCRing (F.sub x (intCast F.toOrderedRing s))
        (antiK F (cK F (addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))))) =
      F.add (evalK F.toCRing (F.sub x (intCast F.toOrderedRing s)) (antiK F (cK F p)))
        (F.add (F.neg (evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev))))
          (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev)))) := by
  have e : F.add (F.sub x (intCast F.toOrderedRing s)) (intCast F.toOrderedRing (Int.sub s sPrev)) =
      F.sub x (intCast F.toOrderedRing sPrev) := by
    rw [cast_isub]
    exact (Core.RingNF.ring_eq F.toCRing [x, intCast F.toOrderedRing s, intCast F.toOrderedRing sPrev] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  have hl : (cK F pPrev).length ≤ D + 1 := by
    rw [len_cK]
    exact hp
  rw [cK_add, anti_add, cK_neg, eval_anti_neg, cK_shift, integral_shift F D Q (cK F pPrev) hl, e]
  exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub x (intCast F.toOrderedRing s)) (antiK F (cK F p)), evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev)), evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev))] (E.a (E.v 0) (E.g (E.s (E.v 1) (E.v 2)))) (E.a (E.v 0) (E.a (E.g (E.v 1)) (E.v 2))) (by decide +kernel))

theorem close_mass {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (x : α) (s sPrev : Int)
    (pPrev : List Int) (hp : pPrev.length ≤ D + 1) :
    evalK F.toCRing (F.sub x (intCast F.toOrderedRing s))
        (antiK F (cK F (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev)))) =
      F.add (F.neg (evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev))))
        (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev))) := by
  have e : F.add (F.sub x (intCast F.toOrderedRing s)) (intCast F.toOrderedRing (Int.sub s sPrev)) =
      F.sub x (intCast F.toOrderedRing sPrev) := by
    rw [cast_isub]
    exact (Core.RingNF.ring_eq F.toCRing [x, intCast F.toOrderedRing s, intCast F.toOrderedRing sPrev] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  have hl : (cK F pPrev).length ≤ D + 1 := by
    rw [len_cK]
    exact hp
  rw [cK_neg, eval_anti_neg, cK_shift, integral_shift F D Q (cK F pPrev) hl, e]
  exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev)), evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev))] (E.g (E.s (E.v 0) (E.v 1))) (E.a (E.g (E.v 0)) (E.v 1)) (by decide +kernel))

/-- The antiderivatives of the jumps add up, at every point, to the integrals of the pieces. -/
theorem mass_tel {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (x : α) :
    ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int),
      closeB ss ps = true → All (fun p => p.length ≤ D + 1) ps → pPrev.length ≤ D + 1 →
      F.add (sumJ F (antiJ F (castJ F (zipJ (jumpsL ss ps sPrev pPrev) ss))) x)
          (evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev))) =
        pieceMass F (sPrev :: ss) (pPrev :: ps)
  | [], _, _, _, h, _, _ => Bool.noConfusion h
  | s :: ss, [], sPrev, pPrev, _, _, hp => by
    have e0 : pieceMass F (s :: ss) [] = F.zero := by
      cases ss with
      | nil => rfl
      | cons _ _ => rfl
    show F.add (F.add (evalK F.toCRing (F.sub x (intCast F.toOrderedRing s))
          (antiK F (cK F (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))))) F.zero)
        (evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev))) =
      F.add (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev)))
        (pieceMass F (s :: ss) [])
    rw [close_mass F D Q x s sPrev pPrev hp, e0]
    exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev)), evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev))] (E.a (E.a (E.a (E.g (E.v 0)) (E.v 1)) E.z) (E.v 0)) (E.a (E.v 1) E.z) (by decide +kernel))
  | s :: ss, p :: ps', sPrev, pPrev, h, hl, hp => by
    have ih := mass_tel F D Q x ss ps' s p h hl.2 hl.1
    show F.add (F.add (evalK F.toCRing (F.sub x (intCast F.toOrderedRing s))
          (antiK F (cK F (addK intRing p (negK intRing (shiftK intRing (Int.sub s sPrev) pPrev))))))
          (sumJ F (antiJ F (castJ F (zipJ (jumpsL ss ps' s p) ss))) x))
        (evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev))) =
      F.add (evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev)))
        (pieceMass F (s :: ss) (p :: ps'))
    rw [jump_mass F D Q x s sPrev p pPrev hp, ← ih]
    exact (Core.RingNF.ring_eq F.toCRing [evalK F.toCRing (F.sub x (intCast F.toOrderedRing s)) (antiK F (cK F p)), evalK F.toCRing (F.sub x (intCast F.toOrderedRing sPrev)) (antiK F (cK F pPrev)), evalK F.toCRing (intCast F.toOrderedRing (Int.sub s sPrev)) (antiK F (cK F pPrev)), sumJ F (antiJ F (castJ F (zipJ (jumpsL ss ps' s p) ss))) x] (E.a (E.a (E.a (E.v 0) (E.a (E.g (E.v 1)) (E.v 2))) (E.v 3)) (E.v 1)) (E.a (E.v 2) (E.a (E.v 3) (E.v 0))) (by decide +kernel))

theorem mass_top {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (x : α) :
    ∀ (ss : List Int) (ps : List (List Int)), closeB ss ps = true →
      All (fun p => p.length ≤ D + 1) ps →
      sumJ F (antiJ F (castJ F (zipJ (jumpsL ss ps (Int.ofNat 0) []) ss))) x = pieceMass F ss ps
  | [], _, h, _ => Bool.noConfusion h
  | s0 :: ss1, ps, h, hl => by
    have t : F.add (sumJ F (antiJ F (castJ F (zipJ (jumpsL (s0 :: ss1) ps (Int.ofNat 0) []) (s0 :: ss1)))) x)
        (F.add F.zero (F.mul (F.sub x (intCast F.toOrderedRing (Int.ofNat 0))) F.zero)) =
        F.add (F.add F.zero (F.mul (intCast F.toOrderedRing (Int.sub s0 (Int.ofNat 0))) F.zero))
          (pieceMass F (s0 :: ss1) ps) :=
      mass_tel F D Q x (s0 :: ss1) ps (Int.ofNat 0) [] h hl (Nat.zero_le _)
    exact ((Core.RingNF.ring_eq F.toCRing [sumJ F (antiJ F (castJ F (zipJ (jumpsL (s0 :: ss1) ps (Int.ofNat 0) []) (s0 :: ss1)))) x, F.sub x (intCast F.toOrderedRing (Int.ofNat 0))] (E.v 0) (E.a (E.v 0) (E.a E.z (E.m (E.v 1) E.z))) (by decide +kernel))).trans
      (t.trans (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing (Int.sub s0 (Int.ofNat 0)), pieceMass F (s0 :: ss1) ps] (E.a (E.a E.z (E.m (E.v 0) E.z)) (E.v 1)) (E.v 1) (by decide +kernel)))

/-! ## 5. The measure of a witness in the field -/

/-- The jumps of the density of a witness. -/
noncomputable def bJ {α : Type} (F : OField α) (w : Witness) : List (α × List α) :=
  castJ F (zipJ (jsLOf w) (ssOf w))

/-- The length of the interval in the units of the program. -/
noncomputable def NF {α : Type} (F : OField α) (w : Witness) : α := intCast F.toOrderedRing (pow2 w.qb)

/-- The mass of the point at the origin in the units of the program. -/
noncomputable def aHat {α : Type} (F : OField α) (w : Witness) : α :=
  intCast F.toOrderedRing (Int.mul w.spike (pow2 (w.qb * w.deg + w.qb)))

/-- The total mass in the units of the program. -/
noncomputable def mHat {α : Type} (F : OField α) (w : Witness) : α :=
  F.add (aHat F w) (pieceMass F (ssOf w) (psOf w))

theorem dens_seg {α : Type} (F : OField α) (w : Witness) (hi : incr (ssOf w) = true) (y : α) :
    evalJ F (bJ F w) y = segVal F y (ssOf w) (psOf w) (Int.ofNat 0) [] :=
  (F.add_zero _).symm.trans (seg_eval F y (ssOf w) (psOf w) (Int.ofNat 0) [] (sorted_of_incr F _ hi))

theorem dens_zero {α : Type} (F : OField α) (w : Witness) (hc : closeB (ssOf w) (psOf w) = true)
    (y : α) : sumJ F (bJ F w) y = F.zero :=
  (F.add_zero _).symm.trans (tot_zero F y (ssOf w) (psOf w) (Int.ofNat 0) [] hc)

theorem dens_mass {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness)
    (hc : closeB (ssOf w) (psOf w) = true) (hl : All (fun p => p.length ≤ D + 1) (psOf w)) (x : α) :
    sumJ F (antiJ F (bJ F w)) x = pieceMass F (ssOf w) (psOf w) :=
  mass_top F D Q x (ssOf w) (psOf w) hc hl

/-- The integer mass of the program is `f` times the mass. -/
theorem mh_cast {α : Type} (F : OField α) (w : Witness)
    (hb : mwB (fact (w.deg + 1)) (w.deg + 1) 0 = true)
    (hl : All (fun p => p.length ≤ w.deg + 1) (psOf w)) :
    intCast F.toOrderedRing (mhOf w) = F.mul (natCast F.toOrderedRing (fact (w.deg + 1))) (mHat F w) := by
  show intCast F.toOrderedRing (Int.add
      (Int.mul (Int.mul (Int.ofNat (fact (w.deg + 1))) w.spike) (pow2 (w.qb * w.deg + w.qb)))
      (bulkMass (massWeights (fact (w.deg + 1)) (w.deg + 1) 0) (ssOf w) (psOf w))) =
    F.mul (natCast F.toOrderedRing (fact (w.deg + 1)))
      (F.add (intCast F.toOrderedRing (Int.mul w.spike (pow2 (w.qb * w.deg + w.qb))))
        (pieceMass F (ssOf w) (psOf w)))
  rw [cast_iadd, cast_imul, cast_imul, cast_imul,
    bulk_cast F (fact (w.deg + 1)) (w.deg + 1) hb (ssOf w) (psOf w) hl]
  exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (fact (w.deg + 1)), intCast F.toOrderedRing w.spike, intCast F.toOrderedRing (pow2 (w.qb * w.deg + w.qb)), pieceMass F (ssOf w) (psOf w)] (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 0) (E.v 3))) (E.m (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.v 3))) (by decide +kernel))

end Core.AcorrSem

-- [trism-project] module Core.AcorrInt

/-!
# Core.AcorrInt — L0 the certificates of the intervals are statements about integrals

For a witness with the point mass `a` at the origin and the density `b`, the list program forms
on every interval between consecutive differences of breakpoints the polynomial

    sc (n! A(t) + aterm b(t)) - kc,        A(t) = ∫ b(x) b(x + t) dx,

and certifies it. This module proves that this is what the lists are: with the formal integral
of `Core.Piecewise` for `A`,

* `corr_table`: the sum of the kernels of the table over the pairs with difference at least `t`
  is the integral `A(t)`;
* `inv_step`: the running list of the program is that sum around the current difference;
* `pointwise`: if the certificates are nonnegative where they are read, then
  `kc ≤ sc (n! A(t) + aterm b(t))` at every `t` strictly between `0` and the end of the interval
  that is not a difference of breakpoints;
* `phi_norm`: the same inequality without the common positive factors.

The conditions on the witness that the proofs use (order of the breakpoints, exact weights,
gaps between the differences) are Boolean tests on its integers.
-/

namespace Core.AcorrInt

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.Kron
open Core.AcorrList
open Core.JumpCalc
open Core.ChebSem
open Core.PairCalc
open Core.AcorrSem
open Core.AcorrCert

/-! ## 1. Lists of the program in the field -/

theorem cast_zip_facts {α : Type} (F : OField α) : ∀ (j : List Int) (len k : Nat), j.length ≤ len →
    cK F (zipMul (facts len k) j) = dpFrom F k (cK F j)
  | [], len, _, _ => by
    cases len with
    | zero => rfl
    | succ _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | c :: cs, len + 1, k, h => by
    show intCast F.toOrderedRing (Int.mul (Int.ofNat (fact k)) c) :: cK F (zipMul (facts len (k + 1)) cs) =
      F.mul (intCast F.toOrderedRing (Int.ofNat (fact k))) (intCast F.toOrderedRing c) ::
        dpFrom F (k + 1) (cK F cs)
    rw [cast_imul, cast_zip_facts F cs len (k + 1) (Nat.le_of_succ_le_succ h)]

theorem cast_altP {α : Type} (F : OField α) : ∀ (j : List Int) (ng : Bool),
    cK F (altP j ng) = altK F.toCRing (cK F j) ng
  | [], _ => rfl
  | c :: cs, false => by
    show intCast F.toOrderedRing c :: cK F (altP cs true) =
      intCast F.toOrderedRing c :: altK F.toCRing (cK F cs) true
    rw [cast_altP F cs true]
  | c :: cs, true => by
    show intCast F.toOrderedRing (Int.neg c) :: cK F (altP cs false) =
      F.neg (intCast F.toOrderedRing c) :: altK F.toCRing (cK F cs) false
    rw [cast_altP F cs false, cast_ineg]

/-- The value at `v` of the overlap kernel whose list of products is `c`. -/
noncomputable def kv {α : Type} (F : OField α) (v : α) (c : List Int) : α :=
  F.mul v (hK F 1 v (cK F c))

/-- The product list of a pair of jumps gives the overlap kernel of the pair. -/
theorem pair_ker {α : Type} (F : OField α) (m : Nat) (v : α) (jb jx : List Int)
    (hb : jb.length ≤ m) (hx : jx.length ≤ m) :
    kv F v (mulK intRing (zipMul (facts m 0) jb) (zipMul (facts m 0) (altP jx false))) =
      evalK F.toCRing v (kerK F (cK F jb) (cK F jx)) := by
  show F.mul v (hK F 1 v (cK F (mulK intRing (zipMul (facts m 0) jb)
    (zipMul (facts m 0) (altP jx false))))) = _
  rw [eval_kerK, cK_mul, cast_zip_facts F jb m 0 hb,
    cast_zip_facts F (altP jx false) m 0 (by
      rw [len_altP]
      exact hx), cast_altP]

theorem hK_add {α : Type} (F : OField α) (m : Nat) (z : α) (a b : List α) :
    hK F m z (addK F.toCRing a b) = F.add (hK F m z a) (hK F m z b) := by
  show evalK F.toCRing z (undpFrom F m (addK F.toCRing a b)) =
    F.add (evalK F.toCRing z (undpFrom F m a)) (evalK F.toCRing z (undpFrom F m b))
  rw [undp_addK, eval_addK]

theorem hK_pad {α : Type} (F : OField α) (z : α) : ∀ (n m : Nat) (c : List Int),
    hK F m z (cK F (padTo n c)) = hK F m z (cK F c)
  | 0, _, _ => rfl
  | n + 1, m, c => by
    have ih := hK_pad F z n (m + 1) (tailK c)
    show F.add (F.mul (intCast F.toOrderedRing (headI c)) (F.inv (natCast F.toOrderedRing (fact m))))
        (F.mul z (hK F (m + 1) z (cK F (padTo n (tailK c))))) = hK F m z (cK F c)
    rw [ih]
    cases c with
    | nil =>
      show F.add (F.mul F.zero (F.inv (natCast F.toOrderedRing (fact m)))) (F.mul z F.zero) = F.zero
      rw [F.zero_mul, F.mul_zero, F.add_zero]
    | cons _ _ => rfl

/-- The weights are exact quotients: `(n! / (k + 1)!) (k + 1)! = n!`. -/
noncomputable def wtsB (n : Nat) : Nat → Nat → Bool
  | 0 => fun _ => true
  | len + 1 => fun k => Nat.beq ((fact n / fact (k + 1)) * fact (k + 1)) (fact n) && wtsB n len (k + 1)

theorem wts_eval {α : Type} (F : OField α) (n : Nat) (u : α) : ∀ (c : List Int) (len k : Nat),
    wtsB n len k = true → c.length ≤ len →
      evalK F.toCRing u (cK F (zipMul (weights n len k) c)) =
        F.mul (natCast F.toOrderedRing (fact n)) (hK F (k + 1) u (cK F c))
  | [], len, _, _, _ => by
    cases len with
    | zero => exact (F.mul_zero _).symm
    | succ _ => exact (F.mul_zero _).symm
  | _ :: _, 0, _, _, hl => absurd hl (Nat.not_succ_le_zero _)
  | c0 :: cs, len + 1, k, hb, hl => by
    have cb := both hb
    have ih := wts_eval F n u cs len (k + 1) cb.2 (Nat.le_of_succ_le_succ hl)
    have hq : natCast F.toOrderedRing (fact n / fact (k + 1)) =
        F.mul (natCast F.toOrderedRing (fact n)) (F.inv (natCast F.toOrderedRing (fact (k + 1)))) := by
      have t := congrArg (natCast F.toOrderedRing) (Nat.eq_of_beq_eq_true cb.1)
      rw [cast_mul] at t
      rw [← t, F.mul_assoc, F.mul_inv _ (cast_fact_ne F (k + 1)), F.mul_one]
    show F.add (intCast F.toOrderedRing (Int.mul (Int.ofNat (fact n / fact (k + 1))) c0))
        (F.mul u (evalK F.toCRing u (cK F (zipMul (weights n len (k + 1)) cs)))) =
      F.mul (natCast F.toOrderedRing (fact n))
        (F.add (F.mul (intCast F.toOrderedRing c0) (F.inv (natCast F.toOrderedRing (fact (k + 1)))))
          (F.mul u (hK F (k + 1 + 1) u (cK F cs))))
    rw [ih, cast_imul]
    show F.add (F.mul (natCast F.toOrderedRing (fact n / fact (k + 1))) (intCast F.toOrderedRing c0)) _ = _
    rw [hq]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (fact n), F.inv (natCast F.toOrderedRing (fact (k + 1))), intCast F.toOrderedRing c0, u, hK F (k + 1 + 1) u (cK F cs)] (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 3) (E.m (E.v 0) (E.v 4)))) (E.m (E.v 0) (E.a (E.m (E.v 2) (E.v 1)) (E.m (E.v 3) (E.v 4)))) (by decide +kernel))

theorem wts_eval0 {α : Type} (F : OField α) (n : Nat) (u : α) (c : List Int)
    (hb : wtsB n n 0 = true) (hl : c.length ≤ n) :
    evalK F.toCRing u (cK F (zipMul (weights n n 0) c)) =
      F.mul (natCast F.toOrderedRing (fact n)) (hK F 1 u (cK F c)) :=
  wts_eval F n u c n 0 hb hl

theorem hK_pick {α : Type} (F : OField α) (u : α) (x : Int) : ∀ table : List (Int × List Int),
    hK F 1 u (cK F (pickL x table)) =
      sumL F.toCRing table (fun e => gate F (eqI e.1 x) (hK F 1 u (cK F e.2)))
  | [] => rfl
  | e :: rest => by
    show hK F 1 u (cK F (bsel (eqI e.1 x) (addK intRing e.2 (pickL x rest)) (pickL x rest))) =
      F.add (gate F (eqI e.1 x) (hK F 1 u (cK F e.2)))
        (sumL F.toCRing rest (fun e => gate F (eqI e.1 x) (hK F 1 u (cK F e.2))))
    cases eqI e.1 x with
    | true =>
      show hK F 1 u (cK F (addK intRing e.2 (pickL x rest))) = F.add (hK F 1 u (cK F e.2)) _
      rw [cK_add, hK_add, hK_pick F u x rest]
    | false =>
      show hK F 1 u (cK F (pickL x rest)) = F.add F.zero _
      rw [hK_pick F u x rest, F.zero_add]

theorem len_pairsWith (d : Nat) (s : Int) (a : List Int) (ha : a.length ≤ d + 1) :
    ∀ E : List (Int × List Int), All (fun e => e.2.length ≤ d + 1) E →
      All (fun e => e.2.length ≤ 2 * d + 1) (pairsWithL s a E)
  | [], _ => True.intro
  | e :: rest, h => by
    refine ⟨?_, len_pairsWith d s a ha rest h.2⟩
    show (mulK intRing a e.2).length ≤ 2 * d + 1
    have e2 : 2 * d + 1 = (d + 1) + d := (Core.RingNF.semi_eq natCSemi [d] (SE.a (SE.m (SE.n 2) (SE.v 0)) (SE.n 1)) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 0)) (by decide +kernel))
    rw [e2]
    exact Nat.le_trans (len_mulK_sharp a e.2) (Nat.add_le_add ha (pred_le h.1))

/-- Every list of the table has at most `2 d + 1` entries. -/
theorem len_table (d : Nat) (fs : List Int) :
    ∀ (ss : List Int) (js : List (List Int)) (E : List (Int × List Int)),
      All (fun j => j.length ≤ d + 1) js → All (fun e => e.2.length ≤ d + 1) E →
      All (fun e => e.2.length ≤ 2 * d + 1) (pairTableL fs ss js E)
  | [], _, _, _, _ => True.intro
  | _ :: _, [], _, _, _ => True.intro
  | s :: ss, j :: js', E, hj, hE => by
    have l1 : (zipMul fs j).length ≤ d + 1 := Nat.le_trans (len_zipMul fs j) hj.1
    have l2 : (zipMul fs (altP j false)).length ≤ d + 1 := by
      have t := len_zipMul fs (altP j false)
      rw [len_altP] at t
      exact Nat.le_trans t hj.1
    exact All_app _ _ (len_pairsWith d s (zipMul fs j) l1 E hE)
      (len_table d fs ss js' ((s, zipMul fs (altP j false)) :: E) hj.2 ⟨l2, hE⟩)

theorem len_pick (n : Nat) (x : Int) : ∀ table : List (Int × List Int),
    All (fun e => e.2.length ≤ n) table → (pickL x table).length ≤ n
  | [], _ => Nat.zero_le _
  | e :: rest, h => by
    show (bsel (eqI e.1 x) (addK intRing e.2 (pickL x rest)) (pickL x rest)).length ≤ n
    cases eqI e.1 x with
    | true => exact len_addK_le intRing n _ _ h.1 (len_pick n x rest h.2)
    | false => exact len_pick n x rest h.2

/-- The kernel list of a difference: `n!` times the kernels of the pairs with that difference. -/
theorem kernel_eval {α : Type} (F : OField α) (n : Nat) (hw : wtsB n n 0 = true)
    (table : List (Int × List Int)) (ht : All (fun e => e.2.length ≤ n) table) (x : Int) (u : α) :
    evalK F.toCRing u (cK F (kernelAtL n (weights n n 0) table x)) =
      F.mul (natCast F.toOrderedRing (fact n))
        (sumL F.toCRing table (fun e => gate F (eqI e.1 x) (kv F u e.2))) := by
  have e : sumL F.toCRing table (fun e => gate F (eqI e.1 x) (kv F u e.2)) =
      F.mul u (sumL F.toCRing table (fun e => gate F (eqI e.1 x) (hK F 1 u (cK F e.2)))) :=
    (sumL_congr_all F.toCRing (fun e => gate_scale F (eqI e.1 x) u (hK F 1 u (cK F e.2))) table).trans
      (sumL_smul F.toCRing u (fun e => gate F (eqI e.1 x) (hK F 1 u (cK F e.2))) table)
  show F.add F.zero (F.mul u (evalK F.toCRing u
    (cK F (zipMul (weights n n 0) (padTo n (pickL x table)))))) = _
  rw [wts_eval0 F n u _ hw (Nat.le_of_eq (len_padTo n _ (len_pick n x table ht))), hK_pad, hK_pick, e]
  exact (Core.RingNF.ring_eq F.toCRing [u, natCast F.toOrderedRing (fact n), sumL F.toCRing table (fun e => gate F (eqI e.1 x) (hK F 1 u (cK F e.2)))] (E.a E.z (E.m (E.v 0) (E.m (E.v 1) (E.v 2)))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))

/-! ## 2. The running list -/

/-- The kernels of the pairs with difference at least `p`, around `p`. -/
noncomputable def runSum {α : Type} (F : OField α) (table : List (Int × List Int)) (p : Int) (u : α) : α :=
  sumL F.toCRing table (fun e => gate F (leI p e.1)
    (kv F (F.add u (F.sub (intCast F.toOrderedRing p) (intCast F.toOrderedRing e.1))) e.2))

/-- The running list is `n!` times the kernels of the pairs with difference at least the
    previous difference. -/
def RunInv {α : Type} (F : OField α) (n : Nat) (table : List (Int × List Int)) :
    Option Int → List Int → Prop
  | none => fun run => run = []
  | some p => fun run => ∀ u : α, evalK F.toCRing u (cK F run) =
      F.mul (natCast F.toOrderedRing (fact n)) (runSum F table p u)

/-- One entry at one step: its difference is at least the previous one, or equal to the
    current one, or below it; and then it is at least the current one or not. -/
noncomputable def stepE (prev : Option Int) (hi d : Int) : Bool :=
  bsel (psel prev false (fun p => leI p d)) (bsel (eqI d hi) false (leI hi d))
    (bsel (eqI d hi) (leI hi d) (!(leI hi d)))

noncomputable def allE (prev : Option Int) (hi : Int) : List (Int × List Int) → Bool
  | [] => true
  | e :: rest => stepE prev hi e.1 && allE prev hi rest

theorem gate3 {α : Type} (F : OField α) : ∀ (b1 b2 b3 : Bool) (x y z : α),
    bsel b1 (bsel b2 false b3) (bsel b2 b3 (!b3)) = true → (b1 = true → x = z) → (b2 = true → y = z) →
    F.add (gate F b1 x) (gate F b2 y) = gate F b3 z
  | true, true, _, _, _, _, h, _, _ => Bool.noConfusion h
  | true, false, true, x, _, _, _, hx, _ => by
    show F.add x F.zero = _
    rw [F.add_zero]
    exact hx rfl
  | true, false, false, _, _, _, h, _, _ => Bool.noConfusion h
  | false, true, true, _, y, _, _, _, hy => by
    show F.add F.zero y = _
    rw [F.zero_add]
    exact hy rfl
  | false, true, false, _, _, _, h, _, _ => Bool.noConfusion h
  | false, false, true, _, _, _, h, _, _ => Bool.noConfusion h
  | false, false, false, _, _, _, _, _, _ => F.add_zero _

theorem run_step_none {α : Type} (F : OField α) (hi : Int) (u : α) :
    ∀ table : List (Int × List Int), allE none hi table = true →
      sumL F.toCRing table (fun e => gate F (eqI e.1 hi) (kv F u e.2)) = runSum F table hi u
  | [], _ => rfl
  | e :: rest, h => by
    have c := both h
    have g := gate3 F false (eqI e.1 hi) (leI hi e.1) F.zero (kv F u e.2)
      (kv F (F.add u (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing e.1))) e.2) c.1
      (fun hf => Bool.noConfusion hf)
      (fun he => by
        rw [eqI_eq _ _ he]
        exact congrArg (fun v => kv F v e.2)
          (Core.RingNF.ring_eq F.toCRing [u, intCast F.toOrderedRing hi] (E.v 0) (E.a (E.v 0) (E.s (E.v 1) (E.v 1))) (by decide +kernel)))
    show F.add (gate F (eqI e.1 hi) (kv F u e.2))
        (sumL F.toCRing rest (fun e => gate F (eqI e.1 hi) (kv F u e.2))) =
      F.add (gate F (leI hi e.1)
          (kv F (F.add u (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing e.1))) e.2))
        (runSum F rest hi u)
    rw [run_step_none F hi u rest c.2, ← g]
    show _ = F.add (F.add F.zero (gate F (eqI e.1 hi) (kv F u e.2))) (runSum F rest hi u)
    rw [F.zero_add]

theorem run_step_some {α : Type} (F : OField α) (p hi : Int) (u : α) :
    ∀ table : List (Int × List Int), allE (some p) hi table = true →
      F.add (runSum F table p (F.add u (intCast F.toOrderedRing (Int.sub hi p))))
          (sumL F.toCRing table (fun e => gate F (eqI e.1 hi) (kv F u e.2))) = runSum F table hi u
  | [], _ => F.add_zero _
  | e :: rest, h => by
    have c := both h
    have ih := run_step_some F p hi u rest c.2
    have g := gate3 F (leI p e.1) (eqI e.1 hi) (leI hi e.1)
      (kv F (F.add (F.add u (intCast F.toOrderedRing (Int.sub hi p)))
        (F.sub (intCast F.toOrderedRing p) (intCast F.toOrderedRing e.1))) e.2)
      (kv F u e.2)
      (kv F (F.add u (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing e.1))) e.2) c.1
      (fun _ => congrArg (fun v => kv F v e.2) (by
        rw [cast_isub]
        exact (Core.RingNF.ring_eq F.toCRing [u, intCast F.toOrderedRing hi, intCast F.toOrderedRing p, intCast F.toOrderedRing e.1] (E.a (E.a (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.v 2) (E.v 3))) (E.a (E.v 0) (E.s (E.v 1) (E.v 3))) (by decide +kernel))))
      (fun he => by
        rw [eqI_eq _ _ he]
        exact congrArg (fun v => kv F v e.2)
          (Core.RingNF.ring_eq F.toCRing [u, intCast F.toOrderedRing hi] (E.v 0) (E.a (E.v 0) (E.s (E.v 1) (E.v 1))) (by decide +kernel)))
    show F.add (F.add (gate F (leI p e.1)
          (kv F (F.add (F.add u (intCast F.toOrderedRing (Int.sub hi p)))
            (F.sub (intCast F.toOrderedRing p) (intCast F.toOrderedRing e.1))) e.2))
          (runSum F rest p (F.add u (intCast F.toOrderedRing (Int.sub hi p)))))
        (F.add (gate F (eqI e.1 hi) (kv F u e.2))
          (sumL F.toCRing rest (fun e => gate F (eqI e.1 hi) (kv F u e.2)))) =
      F.add (gate F (leI hi e.1)
          (kv F (F.add u (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing e.1))) e.2))
        (runSum F rest hi u)
    rw [← g, ← ih]
    exact add4R F.toCRing _ _ _ _

/-- One step of the program keeps the invariant. -/
theorem inv_step {α : Type} (F : OField α) (n : Nat) (hw : wtsB n n 0 = true)
    (table : List (Int × List Int)) (ht : All (fun e => e.2.length ≤ n) table) (hi : Int) :
    ∀ (prev : Option Int) (run : List Int), RunInv F n table prev run → allE prev hi table = true →
      ∀ u : α, evalK F.toCRing u (cK F (run2L n (weights n n 0) table hi prev run)) =
        F.mul (natCast F.toOrderedRing (fact n)) (runSum F table hi u)
  | none, run, hr, ha, u => by
    have hr' : run = [] := hr
    show evalK F.toCRing u (cK F (padTo (n + 1)
      (addK intRing run (kernelAtL n (weights n n 0) table hi)))) = _
    rw [eval_cK_pad, hr', cK_add, eval_addK, kernel_eval F n hw table ht hi u,
      run_step_none F hi u table ha]
    show F.add F.zero _ = _
    rw [F.zero_add]
  | some p, run, hr, ha, u => by
    have hr' : ∀ v : α, evalK F.toCRing v (cK F run) =
        F.mul (natCast F.toOrderedRing (fact n)) (runSum F table p v) := hr
    show evalK F.toCRing u (cK F (padTo (n + 1)
      (addK intRing (shiftK intRing (Int.sub hi p) run) (kernelAtL n (weights n n 0) table hi)))) = _
    rw [eval_cK_pad, cK_add, eval_addK, cK_shift, eval_shiftK, hr', kernel_eval F n hw table ht hi u,
      ← F.left_distrib, run_step_some F p hi u table ha]

/-! ## 3. The table and the integral -/

/-- Each entry of a list against the later ones, in the order of the table. -/
noncomputable def triS {α : Type} (R : CRing α) (φ : Int → List Int → α) (fs : List Int) :
    List (Int × List Int) → α
  | [] => R.zero
  | x :: xs => R.add (sumL R xs (fun b => φ (Int.sub b.1 x.1)
      (mulK intRing (zipMul fs b.2) (zipMul fs (altP x.2 false))))) (triS R φ fs xs)

theorem sum_pairsWith {α : Type} (R : CRing α) (φ : Int → List Int → α) (s : Int) (a : List Int) :
    ∀ E : List (Int × List Int), sumL R (pairsWithL s a E) (fun e => φ e.1 e.2) =
      sumL R E (fun e' => φ (Int.sub s e'.1) (mulK intRing a e'.2))
  | [] => rfl
  | e :: rest => by
    show R.add (φ (Int.sub s e.1) (mulK intRing a e.2))
        (sumL R (pairsWithL s a rest) (fun e => φ e.1 e.2)) =
      R.add (φ (Int.sub s e.1) (mulK intRing a e.2))
        (sumL R rest (fun e' => φ (Int.sub s e'.1) (mulK intRing a e'.2)))
    rw [sum_pairsWith R φ s a rest]

theorem sum_pairTable {α : Type} (R : CRing α) (φ : Int → List Int → α) (fs : List Int) :
    ∀ (ss : List Int) (js : List (List Int)) (Ep : List (Int × List Int)),
      sumL R (pairTableL fs ss js Ep) (fun e => φ e.1 e.2) =
        R.add (sumL R (zipJ js ss) (fun b => sumL R Ep (fun e' =>
            φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2))))
          (triS R φ fs (zipJ js ss))
  | [], js, _ => by
    cases js with
    | nil => exact (R.add_zero _).symm
    | cons _ _ => exact (R.add_zero _).symm
  | _ :: _, [], _ => (R.add_zero _).symm
  | s :: ss, j :: js', Ep => by
    have ih := sum_pairTable R φ fs ss js' ((s, zipMul fs (altP j false)) :: Ep)
    have e : sumL R (zipJ js' ss) (fun b => sumL R ((s, zipMul fs (altP j false)) :: Ep) (fun e' =>
          φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2))) =
        R.add (sumL R (zipJ js' ss) (fun b => φ (Int.sub b.1 s)
            (mulK intRing (zipMul fs b.2) (zipMul fs (altP j false)))))
          (sumL R (zipJ js' ss) (fun b => sumL R Ep (fun e' =>
            φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2)))) :=
      sumL_add R
        (fun (b : Int × List Int) => φ (Int.sub b.1 s) (mulK intRing (zipMul fs b.2) (zipMul fs (altP j false))))
        (fun (b : Int × List Int) => sumL R Ep (fun e' => φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2)))
        (zipJ js' ss)
    show sumL R (app (pairsWithL s (zipMul fs j) Ep)
        (pairTableL fs ss js' ((s, zipMul fs (altP j false)) :: Ep))) (fun e => φ e.1 e.2) =
      R.add (R.add (sumL R Ep (fun e' => φ (Int.sub s e'.1) (mulK intRing (zipMul fs j) e'.2)))
          (sumL R (zipJ js' ss) (fun b => sumL R Ep (fun e' =>
            φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2)))))
        (R.add (sumL R (zipJ js' ss) (fun b => φ (Int.sub b.1 s)
            (mulK intRing (zipMul fs b.2) (zipMul fs (altP j false)))))
          (triS R φ fs (zipJ js' ss)))
    rw [sumL_app, sum_pairsWith R φ s (zipMul fs j) Ep, ih, e]
    exact (Core.RingNF.ring_eq R [sumL R Ep (fun e' => φ (Int.sub s e'.1) (mulK intRing (zipMul fs j) e'.2)), sumL R (zipJ js' ss) (fun b => φ (Int.sub b.1 s)
          (mulK intRing (zipMul fs b.2) (zipMul fs (altP j false)))), sumL R (zipJ js' ss) (fun b => sumL R Ep (fun e' =>
          φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2))), triS R φ fs (zipJ js' ss)] (E.a (E.v 0) (E.a (E.a (E.v 1) (E.v 2)) (E.v 3))) (E.a (E.a (E.v 0) (E.v 2)) (E.a (E.v 1) (E.v 3))) (by decide +kernel))

/-- A sum over the table is a sum over the pairs of jumps, each jump with the later ones. -/
theorem sum_table {α : Type} (R : CRing α) (φ : Int → List Int → α) (fs : List Int) (ss : List Int)
    (js : List (List Int)) :
    sumL R (pairTableL fs ss js []) (fun e => φ e.1 e.2) = triS R φ fs (zipJ js ss) := by
  have e : sumL R (zipJ js ss) (fun b => sumL R ([] : List (Int × List Int)) (fun e' =>
      φ (Int.sub b.1 e'.1) (mulK intRing (zipMul fs b.2) e'.2))) = R.zero := sumL_zero R (zipJ js ss)
  rw [sum_pairTable R φ fs ss js [], e, R.zero_add]

/-- The term of a table entry in the correlation at the lag `t`. -/
noncomputable def phiT {α : Type} (F : OField α) (t : α) (d : Int) (c : List Int) : α :=
  gate F (F.leB t (intCast F.toOrderedRing d)) (kv F (F.sub t (intCast F.toOrderedRing d)) c)

/-- The term of the pair `x` before `b` in the correlation at the lag `t`. -/
noncomputable def gT {α : Type} (F : OField α) (t : α) (x b : Int × List Int) : α :=
  gate F (F.leB t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing x.1)))
    (evalK F.toCRing (F.sub t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing x.1)))
      (kerK F (cK F b.2) (cK F x.2)))

noncomputable def triG {α : Type} (F : OField α) (t : α) : List (Int × List Int) → α
  | [] => F.zero
  | x :: xs => F.add (sumL F.toCRing xs (fun b => gT F t x b)) (triG F t xs)

theorem tri_eq {α : Type} (F : OField α) (t : α) (m : Nat) : ∀ Z : List (Int × List Int),
    All (fun e => e.2.length ≤ m) Z → triS F.toCRing (phiT F t) (facts m 0) Z = triG F t Z
  | [], _ => rfl
  | x :: xs, h => by
    show F.add (sumL F.toCRing xs (fun b => phiT F t (Int.sub b.1 x.1)
        (mulK intRing (zipMul (facts m 0) b.2) (zipMul (facts m 0) (altP x.2 false)))))
        (triS F.toCRing (phiT F t) (facts m 0) xs) =
      F.add (sumL F.toCRing xs (fun b => gT F t x b)) (triG F t xs)
    rw [tri_eq F t m xs h.2]
    exact congrArg (fun v => F.add v (triG F t xs)) (sumL_congr F.toCRing xs (All_mono (fun b hb => by
      show gate F (F.leB t (intCast F.toOrderedRing (Int.sub b.1 x.1)))
          (kv F (F.sub t (intCast F.toOrderedRing (Int.sub b.1 x.1)))
            (mulK intRing (zipMul (facts m 0) b.2) (zipMul (facts m 0) (altP x.2 false)))) =
        gate F (F.leB t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing x.1)))
          (evalK F.toCRing (F.sub t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing x.1)))
            (kerK F (cK F b.2) (cK F x.2)))
      rw [pair_ker F m _ b.2 x.2 hb h.1, cast_isub]) xs h.2))

/-- Sorted by breakpoints. -/
def SortedZ {α : Type} (F : OField α) : List (Int × List Int) → Prop
  | [] => True
  | x :: xs => All (fun a => F.le (intCast F.toOrderedRing x.1) (intCast F.toOrderedRing a.1)) xs ∧
      SortedZ F xs

theorem sortedZ_of {α : Type} (F : OField α) : ∀ (js : List (List Int)) (ss : List Int),
    SortedS F ss → SortedZ F (zipJ js ss)
  | [], _, _ => True.intro
  | _ :: _, [], _ => True.intro
  | _ :: js', _ :: ss', h => ⟨all_zip_pts js' ss' h.1, sortedZ_of F js' ss' h.2⟩

/-- A pair in the wrong order does not contribute at a positive lag. -/
theorem gT_zero {α : Type} (F : OField α) (t : α) (ht : Lt F F.zero t) (a x : Int × List Int)
    (h : F.le (intCast F.toOrderedRing x.1) (intCast F.toOrderedRing a.1)) : gT F t a x = F.zero := by
  have h1 : F.le (F.sub (intCast F.toOrderedRing x.1) (intCast F.toOrderedRing a.1)) F.zero := by
    have t1 := le_sub_right F (intCast F.toOrderedRing a.1) h
    rw [F.sub_self] at t1
    exact t1
  show gate F (F.leB t (F.sub (intCast F.toOrderedRing x.1) (intCast F.toOrderedRing a.1)))
    (evalK F.toCRing (F.sub t (F.sub (intCast F.toOrderedRing x.1) (intCast F.toOrderedRing a.1)))
      (kerK F (cK F x.2) (cK F a.2))) = F.zero
  rw [leB_false_of_lt F (lt_of_le_of_lt F h1 ht), gate_false]

/-- At a positive lag the sum over all ordered pairs is the sum over the pairs in order. -/
theorem tri_full {α : Type} (F : OField α) (t : α) (ht : Lt F F.zero t) :
    ∀ Z : List (Int × List Int), SortedZ F Z →
      sumL F.toCRing Z (fun a => sumL F.toCRing Z (fun b => gT F t a b)) = triG F t Z
  | [], _ => rfl
  | x :: xs, hs => by
    have ih := tri_full F t ht xs hs.2
    have e : sumL F.toCRing xs (fun a => gT F t a x) = F.zero :=
      (sumL_congr F.toCRing xs (All_mono (fun a ha => gT_zero F t ht a x ha) xs hs.1)).trans
        (sumL_zero F.toCRing xs)
    show F.add (F.add (gT F t x x) (sumL F.toCRing xs (fun b => gT F t x b)))
        (sumL F.toCRing xs (fun a => F.add (gT F t a x) (sumL F.toCRing xs (fun b => gT F t a b)))) =
      F.add (sumL F.toCRing xs (fun b => gT F t x b)) (triG F t xs)
    rw [sumL_add F.toCRing (fun a => gT F t a x) (fun a => sumL F.toCRing xs (fun b => gT F t a b)) xs,
      ih, gT_zero F t ht x x (F.le_refl _), e]
    exact (Core.RingNF.ring_eq F.toCRing [sumL F.toCRing xs (fun b => gT F t x b), triG F t xs] (E.a (E.a E.z (E.v 0)) (E.a E.z (E.v 1))) (E.a (E.v 0) (E.v 1)) (by decide +kernel))

theorem neg_double {α β γ : Type} (R : CRing α) (f : β → γ → α) (l : List β) (m : List γ) :
    R.neg (sumL R l (fun a => sumL R m (fun b => f a b))) =
      sumL R l (fun a => sumL R m (fun b => R.neg (f a b))) :=
  (sumL_neg R (fun a => sumL R m (fun b => f a b)) l).symm.trans
    (sumL_congr_all R (fun a => (sumL_neg R (fun b => f a b) m).symm) l)

/-- A pair term of the correlation, read from the later jump. -/
theorem pt_reflect {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (t : α) (m : Nat)
    (hm : m + m ≤ D + 1) (a b : Int × List Int) (ha : a.2.length ≤ m) (hb : b.2.length ≤ m) :
    F.neg (pairTerm F (F.neg t) (intCast F.toOrderedRing a.1, cK F a.2)
      (intCast F.toOrderedRing b.1, cK F b.2)) = gT F t a b := by
  have la : (cK F a.2).length ≤ m := by
    rw [len_cK]
    exact ha
  have lb : (cK F b.2).length ≤ m := by
    rw [len_cK]
    exact hb
  have hab : (cK F a.2).length + (cK F b.2).length ≤ D + 1 := Nat.le_trans (Nat.add_le_add la lb) hm
  have hba : (cK F b.2).length + (cK F a.2).length ≤ D + 1 := Nat.le_trans (Nat.add_le_add lb la) hm
  have e1 : F.leB (F.sub (intCast F.toOrderedRing a.1) (intCast F.toOrderedRing b.1)) (F.neg t) =
      F.leB t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1)) := by
    have t1 := leB_sub F t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1))
      (F.add t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1)))
    have ea : F.sub t (F.add t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1))) =
        F.sub (intCast F.toOrderedRing a.1) (intCast F.toOrderedRing b.1) :=
      (Core.RingNF.ring_eq F.toCRing [t, intCast F.toOrderedRing b.1, intCast F.toOrderedRing a.1] (E.s (E.v 0) (E.a (E.v 0) (E.s (E.v 1) (E.v 2)))) (E.s (E.v 2) (E.v 1)) (by decide +kernel))
    have eb : F.sub (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1))
        (F.add t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1))) = F.neg t :=
      (Core.RingNF.ring_eq F.toCRing [t, intCast F.toOrderedRing b.1, intCast F.toOrderedRing a.1] (E.s (E.s (E.v 1) (E.v 2)) (E.a (E.v 0) (E.s (E.v 1) (E.v 2)))) (E.g (E.v 0)) (by decide +kernel))
    rw [ea, eb] at t1
    exact t1
  have r := corr_reflect F D Q (cK F a.2) (cK F b.2) hab
    (F.sub (F.neg t) (F.sub (intCast F.toOrderedRing a.1) (intCast F.toOrderedRing b.1)))
  have e2 : F.neg (F.sub (F.neg t) (F.sub (intCast F.toOrderedRing a.1) (intCast F.toOrderedRing b.1))) =
      F.sub t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1)) :=
    (Core.RingNF.ring_eq F.toCRing [t, intCast F.toOrderedRing a.1, intCast F.toOrderedRing b.1] (E.g (E.s (E.g (E.v 0)) (E.s (E.v 1) (E.v 2)))) (E.s (E.v 0) (E.s (E.v 2) (E.v 1))) (by decide +kernel))
  rw [corr_eq_ker F D Q (cK F b.2) (cK F a.2) hba, corr_eq_ker F D Q (cK F a.2) (cK F b.2) hab, e2] at r
  show F.neg (gate F (F.leB (F.sub (intCast F.toOrderedRing a.1) (intCast F.toOrderedRing b.1)) (F.neg t))
      (evalK F.toCRing (F.sub (F.neg t) (F.sub (intCast F.toOrderedRing a.1) (intCast F.toOrderedRing b.1)))
        (kerK F (cK F a.2) (cK F b.2)))) =
    gate F (F.leB t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1)))
      (evalK F.toCRing (F.sub t (F.sub (intCast F.toOrderedRing b.1) (intCast F.toOrderedRing a.1)))
        (kerK F (cK F b.2) (cK F a.2)))
  rw [e1, r, ← gate_neg]

/-- The correlation of a function of jumps with itself as a sum over all ordered pairs. -/
theorem corr_full {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (L t : α) (m : Nat)
    (hm : m + m ≤ D + 1) (Z : List (Int × List Int)) (hlen : All (fun e => e.2.length ≤ m) Z)
    (hB : All (fun j => Lt F (F.sub j.1 t) (minF F L (F.sub L t)) ∧ j.2.length ≤ m) (castJ F Z))
    (hA : All (fun i => Lt F i.1 (minF F L (F.sub L t)) ∧ i.2.length ≤ m) (castJ F Z))
    (hz : ∀ y, sumJ F (castJ F Z) y = F.zero) :
    integ F (mulPW F (fwd L (castJ F Z)) (shiftPW F t (fwd L (castJ F Z)))) =
      sumL F.toCRing Z (fun a => sumL F.toCRing Z (fun b => gT F t a b)) := by
  have s1 : sumL F.toCRing (castJ F Z) (fun a => sumL F.toCRing (castJ F Z) (fun b =>
        pairTerm F (F.neg t) a b)) =
      sumL F.toCRing Z (fun a => sumL F.toCRing Z (fun b =>
        pairTerm F (F.neg t) (intCast F.toOrderedRing a.1, cK F a.2)
          (intCast F.toOrderedRing b.1, cK F b.2))) :=
    (sumL_castJ F (fun a => sumL F.toCRing (castJ F Z) (fun b => pairTerm F (F.neg t) a b)) Z).trans
      (sumL_congr_all F.toCRing (fun a =>
        sumL_castJ F (fun b => pairTerm F (F.neg t) (intCast F.toOrderedRing a.1, cK F a.2) b) Z) Z)
  rw [corr_pair F D Q L t m m hm (castJ F Z) hB hz (castJ F Z) hA, evalJ_pairJ]
  exact (congrArg F.neg s1).trans
    ((neg_double F.toCRing (fun a b => pairTerm F (F.neg t) (intCast F.toOrderedRing a.1, cK F a.2)
        (intCast F.toOrderedRing b.1, cK F b.2)) Z Z).trans
      (sumL_congr F.toCRing Z (All_mono (fun a ha =>
        sumL_congr F.toCRing Z (All_mono (fun b hb => pt_reflect F D Q t m hm a b ha hb) Z hlen))
        Z hlen)))

/-! ## 4. The static conditions on a witness -/

/-- The conditions on a witness that do not depend on the interval. -/
structure Base {α : Type} (F : OField α) (D : Nat) (w : Witness) : Prop where
  hD : (w.deg + 1) + (w.deg + 1) ≤ D + 1
  inc : incr (ssOf w) = true
  cls : closeB (ssOf w) (psOf w) = true
  len : All (fun p => p.length ≤ w.deg + 1) (psOf w)
  wts : wtsB (2 * w.deg + 1) (2 * w.deg + 1) 0 = true
  rng : All (fun s => F.le F.zero (intCast F.toOrderedRing s) ∧
    F.le (intCast F.toOrderedRing s) (intCast F.toOrderedRing (pow2 w.qb))) (ssOf w)
  npos : Lt F F.zero (intCast F.toOrderedRing (pow2 w.qb))

theorem base_jlen {α : Type} (F : OField α) (D : Nat) (w : Witness) (hb : Base F D w) :
    All (fun j => j.length ≤ w.deg + 1) (jsLOf w) :=
  len_jumps (w.deg + 1) (ssOf w) (psOf w) (Int.ofNat 0) [] hb.len (Nat.zero_le _)

theorem base_tlen {α : Type} (F : OField α) (D : Nat) (w : Witness) (hb : Base F D w) :
    All (fun e => e.2.length ≤ 2 * w.deg + 1) (tableLOf w) :=
  len_table w.deg (fsOf w) (ssOf w) (jsLOf w) [] (base_jlen F D w hb) True.intro

/-- The jumps of the density lie in `[0, N]` and are as short as the pieces. -/
theorem base_bj {α : Type} (F : OField α) (D : Nat) (w : Witness) (hb : Base F D w) :
    All (fun j => F.le F.zero j.1 ∧ F.le j.1 (NF F w) ∧ j.2.length ≤ w.deg + 1) (bJ F w) :=
  all_castJ F _ (All_mono (fun e he =>
      ⟨he.1.1, he.1.2, Nat.le_trans (Nat.le_of_eq (len_cK F e.2)) he.2⟩) _
    (all_and _ (all_zip_pts (jsLOf w) (ssOf w) hb.rng)
      (all_zip_pol (jsLOf w) (ssOf w) (base_jlen F D w hb))))

/-- The correlation of the density with itself at the lag `t`: the formal integral of the
    product with the moved copy. -/
noncomputable def corrB {α : Type} (F : OField α) (w : Witness) (t : α) : α :=
  integ F (mulPW F (fwd (F.add (F.add (NF F w) (NF F w)) (NF F w)) (bJ F w))
    (shiftPW F t (fwd (F.add (F.add (NF F w) (NF F w)) (NF F w)) (bJ F w))))

/-- The table read at the lag `t` is the integral. -/
theorem corr_table {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (hb : Base F D w)
    (t : α) (ht0 : Lt F F.zero t) (htN : Lt F t (NF F w)) :
    sumL F.toCRing (tableLOf w) (fun e => phiT F t e.1 e.2) = corrB F w t := by
  have hneg : Lt F (F.neg (NF F w)) t := by
    have t1 := neg_le_neg F.toOrderedRing (lt_le F hb.npos)
    rw [neg_zero] at t1
    exact lt_of_le_of_lt F t1 ht0
  have fo := far_ok F (NF F w) t (w.deg + 1) hb.npos hneg htN (bJ F w) (base_bj F D w hb)
  have zl : All (fun e => e.2.length ≤ w.deg + 1) (zipJ (jsLOf w) (ssOf w)) :=
    all_zip_pol (jsLOf w) (ssOf w) (base_jlen F D w hb)
  have c := corr_full F D Q (F.add (F.add (NF F w) (NF F w)) (NF F w)) t (w.deg + 1) hb.hD
    (zipJ (jsLOf w) (ssOf w)) zl fo.1 fo.2 (dens_zero F w hb.cls)
  exact (sum_table F.toCRing (phiT F t) (fsOf w) (ssOf w) (jsLOf w)).trans
    ((tri_eq F t (w.deg + 1) (zipJ (jsLOf w) (ssOf w)) zl).trans
      ((tri_full F t ht0 (zipJ (jsLOf w) (ssOf w))
        (sortedZ_of F (jsLOf w) (ssOf w) (sorted_of_incr F _ hb.inc))).symm.trans c.symm))

/-! ## 5. One interval -/

/-- Every difference of the table is at least `hi` or at most `lo`. -/
noncomputable def gapB (hi lo : Int) : List (Int × List Int) → Bool
  | [] => true
  | e :: rest => (leI hi e.1 || leI e.1 lo) && gapB hi lo rest

/-- The breakpoints up to the piece of the interval are at most `lo`, the next one is at least
    `hi`. -/
noncomputable def scanB (lo hi : Int) : List Int → List (List Int) → Bool
  | [] => fun _ => true
  | s :: ss => fun ps =>
    match ps with
    | [] => leI hi s
    | _ :: ps' => bsel (leI s lo) (scanB lo hi ss ps') (leI hi s)

/-- The value at `t` of a piece with its breakpoint. -/
noncomputable def pv {α : Type} (F : OField α) (t : α) (o : Option (Int × List Int)) : α :=
  osel o F.zero (fun sp => evalK F.toCRing (F.sub t (intCast F.toOrderedRing sp.1)) (cK F sp.2))

/-- Between `lo` and `hi` the piece that contains the point is the piece the program takes. -/
theorem seg_scan {α : Type} (F : OField α) (t : α) (lo hi : Int)
    (h1 : Lt F (intCast F.toOrderedRing lo) t) (h2 : Lt F t (intCast F.toOrderedRing hi)) :
    ∀ (ss : List Int) (ps : List (List Int)) (sPrev : Int) (pPrev : List Int)
      (best : Option (Int × List Int)),
      pv F t best = evalK F.toCRing (F.sub t (intCast F.toOrderedRing sPrev)) (cK F pPrev) →
      scanB lo hi ss ps = true → segVal F t ss ps sPrev pPrev = pv F t (pieceAt lo ss ps best)
  | [], _, _, _, _, hb, _ => hb.symm
  | s :: _, [], sPrev, pPrev, best, hb, hs => by
    have hf : F.leB (intCast F.toOrderedRing s) t = false :=
      leB_false_of_lt F (lt_of_lt_of_le F h2 (leI_le F hi s hs))
    show bsel (F.leB (intCast F.toOrderedRing s) t) F.zero
      (evalK F.toCRing (F.sub t (intCast F.toOrderedRing sPrev)) (cK F pPrev)) = pv F t best
    rw [hf]
    exact hb.symm
  | s :: ss, p :: ps', sPrev, pPrev, best, hb, hs => by
    have hs' : bsel (leI s lo) (scanB lo hi ss ps') (leI hi s) = true := hs
    show bsel (F.leB (intCast F.toOrderedRing s) t) (segVal F t ss ps' s p)
        (evalK F.toCRing (F.sub t (intCast F.toOrderedRing sPrev)) (cK F pPrev)) =
      pv F t (bsel (leI s lo) (pieceAt lo ss ps' (some (s, p))) best)
    cases hl : leI s lo with
    | true =>
      rw [hl] at hs'
      rw [F.le_leB _ _ (F.le_trans (leI_le F s lo hl) (lt_le F h1))]
      exact seg_scan F t lo hi h1 h2 ss ps' s p (some (s, p)) rfl hs'
    | false =>
      rw [hl] at hs'
      rw [leB_false_of_lt F (lt_of_lt_of_le F h2 (leI_le F hi s hs'))]
      exact hb.symm

/-- The density strictly between `lo` and `hi` is the piece the program takes. -/
theorem dens_piece {α : Type} (F : OField α) (w : Witness) (hi' : incr (ssOf w) = true) (t : α)
    (lo hi : Int) (h1 : Lt F (intCast F.toOrderedRing lo) t) (h2 : Lt F t (intCast F.toOrderedRing hi))
    (hs : scanB lo hi (ssOf w) (psOf w) = true) :
    evalJ F (bJ F w) t = pv F t (pieceAt lo (ssOf w) (psOf w) none) :=
  (dens_seg F w hi' t).trans
    (seg_scan F t lo hi h1 h2 (ssOf w) (psOf w) (Int.ofNat 0) [] none rfl hs)

theorem phi_eval {α : Type} (F : OField α) (aterm hi : Int) (t : α) (run2 : List Int) :
    ∀ o : Option (Int × List Int),
      evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi)) (cK F (phiL aterm hi o run2)) =
        F.add (evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi)) (cK F run2))
          (F.mul (intCast F.toOrderedRing aterm) (pv F t o))
  | none => by
    show evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi)) (cK F run2) =
      F.add (evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi)) (cK F run2))
        (F.mul (intCast F.toOrderedRing aterm) F.zero)
    rw [F.mul_zero, F.add_zero]
  | some sp => by
    have e : F.add (F.sub t (intCast F.toOrderedRing hi)) (intCast F.toOrderedRing (Int.sub hi sp.1)) =
        F.sub t (intCast F.toOrderedRing sp.1) := by
      rw [cast_isub]
      exact (Core.RingNF.ring_eq F.toCRing [t, intCast F.toOrderedRing hi, intCast F.toOrderedRing sp.1] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
    show evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi))
        (cK F (addK intRing run2 (scaleK intRing aterm (shiftK intRing (Int.sub hi sp.1) sp.2)))) =
      F.add (evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi)) (cK F run2))
        (F.mul (intCast F.toOrderedRing aterm)
          (evalK F.toCRing (F.sub t (intCast F.toOrderedRing sp.1)) (cK F sp.2)))
    rw [cK_add, eval_addK, cK_scale, eval_scaleK, cK_shift, eval_shiftK, e]

theorem r_eval {α : Type} (F : OField α) (n : Nat) (sc kc : Int) (phi : List Int) (u : α) :
    evalK F.toCRing u (cK F (rL n sc kc phi)) =
      F.sub (F.mul (intCast F.toOrderedRing sc) (evalK F.toCRing u (cK F phi)))
        (intCast F.toOrderedRing kc) := by
  show evalK F.toCRing u (cK F (padTo (n + 1) (addK intRing (scaleK intRing sc phi) [Int.neg kc]))) = _
  rw [eval_cK_pad, cK_add, eval_addK, cK_scale, eval_scaleK]
  show F.add (F.mul (intCast F.toOrderedRing sc) (evalK F.toCRing u (cK F phi)))
    (F.add (intCast F.toOrderedRing (Int.neg kc)) (F.mul u F.zero)) = _
  rw [cast_ineg]
  exact (Core.RingNF.ring_eq F.toCRing [F.mul (intCast F.toOrderedRing sc) (evalK F.toCRing u (cK F phi)), intCast F.toOrderedRing kc, u] (E.a (E.v 0) (E.a (E.g (E.v 1)) (E.m (E.v 2) E.z))) (E.s (E.v 0) (E.v 1)) (by decide +kernel))

/-- Strictly between `lo` and `hi` the running sum around `hi` is the table read at `t`. -/
theorem run_gap {α : Type} (F : OField α) (t : α) (hi lo : Int)
    (h1 : Lt F (intCast F.toOrderedRing lo) t) (h2 : Lt F t (intCast F.toOrderedRing hi)) :
    ∀ table : List (Int × List Int), gapB hi lo table = true →
      runSum F table hi (F.sub t (intCast F.toOrderedRing hi)) =
        sumL F.toCRing table (fun e => phiT F t e.1 e.2)
  | [], _ => rfl
  | e :: rest, h => by
    have c := both h
    have ea : F.add (F.sub t (intCast F.toOrderedRing hi))
        (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing e.1)) =
        F.sub t (intCast F.toOrderedRing e.1) :=
      (Core.RingNF.ring_eq F.toCRing [t, intCast F.toOrderedRing hi, intCast F.toOrderedRing e.1] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
    have eb : F.leB t (intCast F.toOrderedRing e.1) = leI hi e.1 := by
      cases hb : leI hi e.1 with
      | true => exact F.le_leB _ _ (F.le_trans (lt_le F h2) (leI_le F hi e.1 hb))
      | false =>
        have c1 := c.1
        rw [hb] at c1
        exact leB_false_of_lt F (lt_of_le_of_lt F (leI_le F e.1 lo c1) h1)
    show F.add (gate F (leI hi e.1)
          (kv F (F.add (F.sub t (intCast F.toOrderedRing hi))
            (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing e.1))) e.2))
        (runSum F rest hi (F.sub t (intCast F.toOrderedRing hi))) =
      F.add (gate F (F.leB t (intCast F.toOrderedRing e.1)) (kv F (F.sub t (intCast F.toOrderedRing e.1)) e.2))
        (sumL F.toCRing rest (fun e => phiT F t e.1 e.2))
    rw [ea, run_gap F t hi lo h1 h2 rest c.2, eb]

/-- The inequality that the certificate of an interval proves at the lag `t`. -/
def PhiOK {α : Type} (F : OField α) (w : Witness) (t : α) : Prop :=
  F.le (intCast F.toOrderedRing (kcOf w))
    (F.mul (intCast F.toOrderedRing (scOf w))
      (F.add (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (corrB F w t))
        (F.mul (intCast F.toOrderedRing (atermOf w)) (evalJ F (bJ F w) t))))

/-- One interval: from the invariant after the step, the gaps and the nonnegative polynomial. -/
theorem step_sem {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (hb : Base F D w)
    (hi lo : Int) (run2 : List Int)
    (inv : ∀ u : α, evalK F.toCRing u (cK F run2) =
      F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (runSum F (tableLOf w) hi u))
    (hG : gapB hi lo (tableLOf w) = true) (hS : scanB lo hi (ssOf w) (psOf w) = true)
    (t : α) (ht0 : Lt F F.zero t) (htN : Lt F t (NF F w))
    (h1 : Lt F (intCast F.toOrderedRing lo) t) (h2 : Lt F t (intCast F.toOrderedRing hi))
    (nn : F.le F.zero (evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi))
      (cK F (rL (2 * w.deg + 1) (scOf w) (kcOf w)
        (phiL (atermOf w) hi (pieceAt lo (ssOf w) (psOf w) none) run2))))) :
    PhiOK F w t := by
  have e1 : evalK F.toCRing (F.sub t (intCast F.toOrderedRing hi)) (cK F run2) =
      F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (corrB F w t) :=
    (inv _).trans (congrArg (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))))
      ((run_gap F t hi lo h1 h2 (tableLOf w) hG).trans (corr_table F D Q w hb t ht0 htN)))
  have e2 := dens_piece F w hb.inc t lo hi h1 h2 hS
  have nn' := nn
  rw [r_eval, phi_eval, e1, ← e2] at nn'
  exact le_of_sub_nonneg F.toOrderedRing nn'

/-- The certificate of an interval: nonnegative on `[-w, 0]`, split at the first breakpoint. -/
theorem cert_step {α : Type} (F : OField α) (hi lo : Int) (r0 : Int) (q : List Int)
    (tl : List (List Int)) (hw : Lt F F.zero (intCast F.toOrderedRing (Int.sub hi lo))) :
    ∀ b : Bool, All (NN F) (bsel b (asmT chebL (negK intRing) hi lo (r0 :: q) tl)
        (chebL (Int.sub hi lo) (Int.negSucc 1) (r0 :: q) :: tl)) →
      (∀ z : α, F.le (F.neg (intCast F.toOrderedRing (Int.sub hi lo))) z → F.le z F.zero →
        F.le F.zero (evalK F.toCRing z (cK F (r0 :: q)))) ∧ All (NN F) tl
  | false, h => by
    have h' : NN F (chebL (Int.sub hi lo) (Int.negSucc 1) (r0 :: q)) ∧ All (NN F) tl := h
    exact ⟨fun z z1 z2 => cert_left F (Int.sub hi lo) (r0 :: q) hw h'.1 z z1 z2, h'.2⟩
  | true, h => by
    have h' : NN F [r0] ∧ NN F (chebL (Int.sub hi lo) (Int.negSucc 1) (negK intRing q)) ∧
        All (NN F) tl := h
    have p0 : F.le F.zero (intCast F.toOrderedRing r0) := by
      have t0 : F.le F.zero (F.add (F.mul (intCast F.toOrderedRing r0) F.one) F.zero) :=
        h'.1 F.zero (by
          rw [F.mul_zero]
          exact f01 F)
      rw [F.add_zero, F.mul_one] at t0
      exact t0
    refine ⟨fun z z1 z2 => ?_, h'.2.2⟩
    have t1 := cert_left F (Int.sub hi lo) (negK intRing q) hw h'.2.1 z z1 z2
    rw [cK_neg, eval_negK] at t1
    have nz : F.le F.zero (F.neg z) := by
      have t2 := neg_le_neg F.toOrderedRing z2
      rw [neg_zero] at t2
      exact t2
    have t3 := add_le_add F.toOrderedRing p0 (F.mul_nonneg nz t1)
    rw [F.add_zero] at t3
    show F.le F.zero (F.add (intCast F.toOrderedRing r0) (F.mul z (evalK F.toCRing z (cK F q))))
    have e : F.add (intCast F.toOrderedRing r0) (F.mul (F.neg z) (F.neg (evalK F.toCRing z (cK F q)))) =
        F.add (intCast F.toOrderedRing r0) (F.mul z (evalK F.toCRing z (cK F q))) :=
      (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing r0, z, evalK F.toCRing z (cK F q)] (E.a (E.v 0) (E.m (E.g (E.v 1)) (E.g (E.v 2)))) (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (by decide +kernel))
    rw [← e]
    exact t3

/-! ## 6. All intervals -/

/-- The tests of the intervals, from the largest difference down. -/
noncomputable def stepsB (w : Witness) : List Int → Option Int → Bool
  | [] => fun _ => true
  | hi :: rest => fun prev =>
    allE prev hi (tableLOf w) && gapB hi (headI rest) (tableLOf w) &&
      scanB (headI rest) hi (ssOf w) (psOf w) && leI (Int.add (headI rest) (Int.ofNat 1)) hi &&
      stepsB w rest (some hi)

theorem lt_top {α : Type} (F : OField α) : ∀ (ds : List Int) (t : α), Lt F F.zero t →
    F.le t (intCast F.toOrderedRing (headI ds)) →
    All (fun d => t = intCast F.toOrderedRing d → False) ds → Lt F t (intCast F.toOrderedRing (headI ds))
  | [], _, h0, hle, _ => False.elim (h0 hle)
  | _ :: _, _, _, hle, hn => fun h => hn.1 (F.le_antisymm hle h)

/-- Below the largest difference: every point that is not a difference lies strictly inside
    an interval, whose certificate gives the inequality. -/
theorem intervals_sem {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (hb : Base F D w) :
    ∀ (ds : List Int) (prev : Option Int) (run : List Int),
      RunInv F (2 * w.deg + 1) (tableLOf w) prev run → stepsB w ds prev = true →
      All (NN F) (intervalCertsL (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableLOf w)
        (scOf w) (atermOf w) (kcOf w) ds prev run) →
      ∀ t : α, Lt F F.zero t → Lt F t (NF F w) → Lt F t (intCast F.toOrderedRing (headI ds)) →
        All (fun d => t = intCast F.toOrderedRing d → False) ds → PhiOK F w t
  | [], _, _, _, _, _, _, ht0, _, htop, _ => False.elim (ht0 (lt_le F htop))
  | hi :: rest, prev, run, hr, hs, hc, t, ht0, htN, htop, hn => by
    have c4 := both hs
    have c3 := both c4.1
    have c2 := both c3.1
    have c1 := both c2.1
    have hw : Lt F F.zero (intCast F.toOrderedRing (Int.sub hi (headI rest))) := by
      rw [cast_isub]
      exact sub_pos F (leI_lt F _ _ c3.2)
    have inv := inv_step F (2 * w.deg + 1) hb.wts (tableLOf w) (base_tlen F D w hb) hi prev run hr c1.1
    have cs := cert_step F hi (headI rest)
      (headI (addK intRing (scaleK intRing (scOf w) (phiL (atermOf w) hi
        (pieceAt (headI rest) (ssOf w) (psOf w) none)
        (run2L (2 * w.deg + 1) (wtsOf w) (tableLOf w) hi prev run))) [Int.neg (kcOf w)]))
      (padTo (2 * w.deg + 1) (tailK (addK intRing (scaleK intRing (scOf w) (phiL (atermOf w) hi
        (pieceAt (headI rest) (ssOf w) (psOf w) none)
        (run2L (2 * w.deg + 1) (wtsOf w) (tableLOf w) hi prev run))) [Int.neg (kcOf w)])))
      (intervalCertsL (2 * w.deg + 1) (headI (ssOf w)) (ssOf w) (psOf w) (wtsOf w) (tableLOf w)
        (scOf w) (atermOf w) (kcOf w) rest (some hi)
        (run2L (2 * w.deg + 1) (wtsOf w) (tableLOf w) hi prev run))
      hw (eqI hi (headI (ssOf w))) hc
    exact Or.elim (le_or_lt F t (intCast F.toOrderedRing (headI rest)))
      (fun hle => intervals_sem F D Q w hb rest (some hi)
        (run2L (2 * w.deg + 1) (wtsOf w) (tableLOf w) hi prev run) inv c4.2 cs.2 t ht0 htN
        (lt_top F rest t ht0 hle hn.2) hn.2)
      (fun hlt => step_sem F D Q w hb hi (headI rest)
        (run2L (2 * w.deg + 1) (wtsOf w) (tableLOf w) hi prev run) inv c1.2 c2.2 t ht0 htN hlt htop
        (cs.1 (F.sub t (intCast F.toOrderedRing hi)) (by
          rw [cast_isub, neg_sub]
          exact le_sub_right F (intCast F.toOrderedRing hi) (lt_le F hlt)) (by
          have t1 : F.le (F.sub t (intCast F.toOrderedRing hi))
              (F.sub (intCast F.toOrderedRing hi) (intCast F.toOrderedRing hi)) :=
            le_sub_right F (intCast F.toOrderedRing hi) (lt_le F htop)
          rw [F.sub_self] at t1
          exact t1)))

/-! ## 7. The plateau and the whole interval -/

/-- Every difference of the table is at most the largest one. -/
noncomputable def topB (dmax : Int) : List (Int × List Int) → Bool
  | [] => true
  | e :: rest => leI e.1 dmax && topB dmax rest

/-- Above the largest difference: no pair is left, and the density is a constant piece whose
    value is the one in the plateau certificate. -/
noncomputable def platB (w : Witness) : Bool :=
  topB (headI (dsOf w)) (tableLOf w) && scanB (headI (dsOf w)) (pow2 w.qb) (ssOf w) (psOf w) &&
    osel (pieceAt (headI (dsOf w)) (ssOf w) (psOf w) none) false
      (fun sp => allZero (tailK sp.2) && eqI (headI sp.2) (headI (lastP (psOf w))))

theorem top_zero {α : Type} (F : OField α) (t : α) (dmax : Int)
    (h1 : Lt F (intCast F.toOrderedRing dmax) t) : ∀ table : List (Int × List Int),
    topB dmax table = true → sumL F.toCRing table (fun e => phiT F t e.1 e.2) = F.zero
  | [], _ => rfl
  | e :: rest, h => by
    have c := both h
    show F.add (gate F (F.leB t (intCast F.toOrderedRing e.1)) (kv F (F.sub t (intCast F.toOrderedRing e.1)) e.2))
      (sumL F.toCRing rest (fun e => phiT F t e.1 e.2)) = F.zero
    rw [leB_false_of_lt F (lt_of_le_of_lt F (leI_le F e.1 dmax c.1) h1), gate_false,
      top_zero F t dmax h1 rest c.2, F.add_zero]

theorem zero_eval {α : Type} (F : OField α) (x : α) : ∀ q : List Int, allZero q = true →
    evalK F.toCRing x (cK F q) = F.zero
  | [], _ => rfl
  | a :: as, h => by
    have c := both h
    have ha : a = Int.ofNat 0 := eqI_eq _ _ c.1
    show F.add (intCast F.toOrderedRing a) (F.mul x (evalK F.toCRing x (cK F as))) = F.zero
    rw [zero_eval F x as c.2, ha, F.mul_zero]
    exact F.add_zero _

theorem const_eval {α : Type} (F : OField α) (x : α) (p : List Int) (h : allZero (tailK p) = true) :
    evalK F.toCRing x (cK F p) = intCast F.toOrderedRing (headI p) := by
  rw [eval_cK_split, zero_eval F x _ h, F.mul_zero, F.add_zero]

theorem single_nn {α : Type} (F : OField α) (c : Int) (h : NN F [c]) :
    F.le F.zero (intCast F.toOrderedRing c) := by
  have t0 : F.le F.zero (F.add (F.mul (intCast F.toOrderedRing c) F.one) F.zero) :=
    h F.zero (by
      rw [F.mul_zero]
      exact f01 F)
  rw [F.add_zero, F.mul_one] at t0
  exact t0

/-- Above the largest difference the inequality is the plateau certificate. -/
theorem plateau_sem {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (hb : Base F D w)
    (hp : platB w = true) (hc : NN F (plateauOf w)) (t : α) (ht0 : Lt F F.zero t)
    (h1 : Lt F (intCast F.toOrderedRing (headI (dsOf w))) t) (htN : Lt F t (NF F w)) : PhiOK F w t := by
  have c2 := both hp
  have c1 := both c2.1
  have ec : corrB F w t = F.zero :=
    (corr_table F D Q w hb t ht0 htN).symm.trans (top_zero F t _ h1 (tableLOf w) c1.1)
  have key : ∀ o : Option (Int × List Int),
      osel o false (fun sp => allZero (tailK sp.2) && eqI (headI sp.2) (headI (lastP (psOf w)))) = true →
      pv F t o = intCast F.toOrderedRing (headI (lastP (psOf w))) := fun o =>
    match o with
    | none => fun h => Bool.noConfusion h
    | some sp => fun h => by
      have c := both h
      show evalK F.toCRing (F.sub t (intCast F.toOrderedRing sp.1)) (cK F sp.2) = _
      rw [const_eval F _ sp.2 c.1, eqI_eq _ _ c.2]
  have eb : evalJ F (bJ F w) t = intCast F.toOrderedRing (headI (lastP (psOf w))) :=
    (dens_piece F w hb.inc t (headI (dsOf w)) (pow2 w.qb) h1 htN c1.2).trans (key _ c2.2)
  have pc := single_nn F _ hc
  rw [cast_isub, cast_imul, cast_imul] at pc
  show F.le (intCast F.toOrderedRing (kcOf w))
    (F.mul (intCast F.toOrderedRing (scOf w))
      (F.add (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (corrB F w t))
        (F.mul (intCast F.toOrderedRing (atermOf w)) (evalJ F (bJ F w) t))))
  rw [ec, eb]
  have e : F.mul (intCast F.toOrderedRing (scOf w))
      (F.add (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) F.zero)
        (F.mul (intCast F.toOrderedRing (atermOf w)) (intCast F.toOrderedRing (headI (lastP (psOf w)))))) =
      F.mul (F.mul (intCast F.toOrderedRing (scOf w)) (intCast F.toOrderedRing (atermOf w)))
        (intCast F.toOrderedRing (headI (lastP (psOf w)))) :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing (scOf w), natCast F.toOrderedRing (fact (2 * w.deg + 1)), intCast F.toOrderedRing (atermOf w), intCast F.toOrderedRing (headI (lastP (psOf w)))] (E.m (E.v 0) (E.a (E.m (E.v 1) E.z) (E.m (E.v 2) (E.v 3)))) (E.m (E.m (E.v 0) (E.v 2)) (E.v 3)) (by decide +kernel))
  rw [e]
  exact le_of_sub_nonneg F.toOrderedRing pc

theorem all_append {β : Type} {P : β → Prop} : ∀ (l m : List β), All P (l ++ m) → All P l ∧ All P m
  | [], _, h => ⟨True.intro, h⟩
  | _ :: xs, m, h => ⟨⟨h.1, (all_append xs m h.2).1⟩, (all_append xs m h.2).2⟩

/-- Bridge 2. For a witness that passes the tests and whose certificates are nonnegative where
    they are read: at every `t` strictly between `0` and the end of the interval that is not a
    difference of breakpoints, `kc ≤ sc (n! ∫ b(x) b(x + t) dx + aterm b(t))`. -/
theorem pointwise {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (hb : Base F D w)
    (hs : stepsB w (dsOf w) none = true) (hp : platB w = true) (hc : All (NN F) (certsOfList w))
    (t : α) (ht0 : Lt F F.zero t) (htN : Lt F t (NF F w))
    (hn : All (fun d => t = intCast F.toOrderedRing d → False) (dsOf w)) : PhiOK F w t := by
  have sp := all_append _ _ hc
  exact Or.elim (le_or_lt F t (intCast F.toOrderedRing (headI (dsOf w))))
    (fun hle => intervals_sem F D Q w hb (dsOf w) none [] rfl hs sp.1 t ht0 htN
      (lt_top F (dsOf w) t ht0 hle hn) hn)
    (fun hlt => plateau_sem F D Q w hb hp sp.2.1 t ht0 hlt htN)

/-! ## 8. Without the common factors -/

theorem cast_ofNat_mul {α : Type} (O : OrderedRing α) (a b : Nat) :
    intCast O (Int.ofNat (a * b)) = O.mul (natCast O a) (natCast O b) := cast_mul O a b

theorem fact_pos {α : Type} (F : OField α) (k : Nat) : Lt F F.zero (natCast F.toOrderedRing (fact k)) :=
  fun hle => cast_fact_ne F k (F.le_antisymm hle (cast_nonneg F.toOrderedRing (f01 F) (fact k)))

/-- The inequality of an interval without the factors `n!` and `f^2`:
    `cnum m^2 ≤ cden N (∫ b(x) b(x + t) dx + a b(t))`. -/
theorem phi_norm {α : Type} (F : OField α) (w : Witness)
    (hm : mwB (fact (w.deg + 1)) (w.deg + 1) 0 = true)
    (hl : All (fun p => p.length ≤ w.deg + 1) (psOf w)) (t : α) (h : PhiOK F w t) :
    F.le (F.mul (intCast F.toOrderedRing w.cnum) (F.mul (mHat F w) (mHat F w)))
      (F.mul (F.mul (intCast F.toOrderedRing w.cden) (NF F w))
        (F.add (corrB F w t) (F.mul (aHat F w) (evalJ F (bJ F w) t)))) := by
  have ek : intCast F.toOrderedRing (kcOf w) =
      F.mul (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1)))
          (F.mul (natCast F.toOrderedRing (fact (w.deg + 1))) (natCast F.toOrderedRing (fact (w.deg + 1)))))
        (F.mul (intCast F.toOrderedRing w.cnum) (F.mul (mHat F w) (mHat F w))) := by
    show intCast F.toOrderedRing (Int.mul (Int.mul w.cnum (Int.ofNat (fact (2 * w.deg + 1))))
      (Int.mul (mhOf w) (mhOf w))) = _
    rw [cast_imul, cast_imul, cast_imul, mh_cast F w hm hl]
    exact (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing w.cnum, natCast F.toOrderedRing (fact (2 * w.deg + 1)), natCast F.toOrderedRing (fact (w.deg + 1)), mHat F w] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.m (E.v 2) (E.v 3)) (E.m (E.v 2) (E.v 3)))) (E.m (E.m (E.v 1) (E.m (E.v 2) (E.v 2))) (E.m (E.v 0) (E.m (E.v 3) (E.v 3)))) (by decide +kernel))
  have es : F.mul (intCast F.toOrderedRing (scOf w))
      (F.add (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (corrB F w t))
        (F.mul (intCast F.toOrderedRing (atermOf w)) (evalJ F (bJ F w) t))) =
      F.mul (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1)))
          (F.mul (natCast F.toOrderedRing (fact (w.deg + 1))) (natCast F.toOrderedRing (fact (w.deg + 1)))))
        (F.mul (F.mul (intCast F.toOrderedRing w.cden) (NF F w))
          (F.add (corrB F w t) (F.mul (aHat F w) (evalJ F (bJ F w) t)))) := by
    show F.mul (intCast F.toOrderedRing (Int.mul (Int.mul w.cden
          (Int.ofNat (fact (w.deg + 1) * fact (w.deg + 1)))) (pow2 w.qb)))
        (F.add (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (corrB F w t))
          (F.mul (intCast F.toOrderedRing (Int.mul (Int.mul (Int.ofNat (fact (2 * w.deg + 1))) w.spike)
            (pow2 (w.qb * w.deg + w.qb)))) (evalJ F (bJ F w) t))) =
      F.mul (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1)))
          (F.mul (natCast F.toOrderedRing (fact (w.deg + 1))) (natCast F.toOrderedRing (fact (w.deg + 1)))))
        (F.mul (F.mul (intCast F.toOrderedRing w.cden) (intCast F.toOrderedRing (pow2 w.qb)))
          (F.add (corrB F w t)
            (F.mul (intCast F.toOrderedRing (Int.mul w.spike (pow2 (w.qb * w.deg + w.qb))))
              (evalJ F (bJ F w) t))))
    rw [cast_imul, cast_imul, cast_imul, cast_imul, cast_imul, cast_ofNat_mul]
    exact (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing w.cden, natCast F.toOrderedRing (fact (w.deg + 1)), intCast F.toOrderedRing (pow2 w.qb), natCast F.toOrderedRing (fact (2 * w.deg + 1)), corrB F w t, intCast F.toOrderedRing w.spike, intCast F.toOrderedRing (pow2 (w.qb * w.deg + w.qb)), evalJ F (bJ F w) t] (E.m (E.m (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.v 2)) (E.a (E.m (E.v 3) (E.v 4)) (E.m (E.m (E.m (E.v 3) (E.v 5)) (E.v 6)) (E.v 7)))) (E.m (E.m (E.v 3) (E.m (E.v 1) (E.v 1))) (E.m (E.m (E.v 0) (E.v 2)) (E.a (E.v 4) (E.m (E.m (E.v 5) (E.v 6)) (E.v 7))))) (by decide +kernel))
  have h' : F.le (intCast F.toOrderedRing (kcOf w))
      (F.mul (intCast F.toOrderedRing (scOf w))
        (F.add (F.mul (natCast F.toOrderedRing (fact (2 * w.deg + 1))) (corrB F w t))
          (F.mul (intCast F.toOrderedRing (atermOf w)) (evalJ F (bJ F w) t)))) := h
  rw [ek, es] at h'
  exact le_of_pos_mul F (mul_pos F (fact_pos F _) (mul_pos F (fact_pos F _) (fact_pos F _))) h'

end Core.AcorrInt

-- [trism-project] module Core.Dilate

/-!
# Core.Dilate — L0 dilations of functions of jumps, and functions of jumps as pieces

For `ρ > 0` the list `dilJ ρ l` has the jumps of `x ↦ Ψ(ρ x)`. The module proves what a dilation
does to values, to sums of antiderivatives and to the pair jumps of a correlation:

    Ψ_ρ(x) = Ψ(ρ x),      N_ρ(y) = N(ρ y) / ρ .

It also reads a list of jumps as a list of pieces with a common far end: the value of the pieces
before the far end is the function of the jumps, and their formal integral is the sum of the
antiderivatives at the far end.
-/

namespace Core.Dilate

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.JumpCalc
open Core.PairCalc
open Core.AcorrCert

/-! ## 1. Dilations -/

/-- `σ / ρ ≤ x` exactly when `σ ≤ ρ x`. -/
theorem leB_dil {α : Type} (F : OField α) (ρ : α) (hρ : Lt F F.zero ρ) (σ x : α) :
    F.leB (F.mul (F.inv ρ) σ) x = F.leB σ (F.mul ρ x) :=
  bool_ext
    (fun h => by
      have t := mul_le_mul_left F.toOrderedRing (lt_le F hρ) (F.leB_le _ _ h)
      rw [← F.mul_assoc ρ (F.inv ρ) σ, F.mul_inv ρ (ne_of_pos F hρ), F.one_mul] at t
      exact F.le_leB _ _ t)
    (fun h => by
      have t := mul_le_mul_left F.toOrderedRing (inv_nonneg F hρ) (F.leB_le _ _ h)
      rw [← F.mul_assoc (F.inv ρ) ρ x, inv_mul F ρ (ne_of_pos F hρ), F.one_mul] at t
      exact F.le_leB _ _ t)

theorem dil_arg0 {α : Type} (F : OField α) (ρ : α) (hρ : Lt F F.zero ρ) (σ x : α) :
    F.mul ρ (F.sub x (F.mul (F.inv ρ) σ)) = F.sub (F.mul ρ x) σ := by
  have e : F.mul ρ (F.sub x (F.mul (F.inv ρ) σ)) = F.sub (F.mul ρ x) (F.mul (F.mul ρ (F.inv ρ)) σ) :=
    (Core.RingNF.ring_eq F.toCRing [ρ, x, F.inv ρ, σ] (E.m (E.v 0) (E.s (E.v 1) (E.m (E.v 2) (E.v 3)))) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.m (E.v 0) (E.v 2)) (E.v 3))) (by decide +kernel))
  rw [F.mul_inv ρ (ne_of_pos F hρ), F.one_mul] at e
  exact e

theorem dil_arg {α : Type} (F : OField α) (ρ : α) (hρ : Lt F F.zero ρ) (σ x : α) :
    F.add F.zero (F.mul ρ (F.sub x (F.mul (F.inv ρ) σ))) = F.sub (F.mul ρ x) σ :=
  (F.zero_add _).trans (dil_arg0 F ρ hρ σ x)

/-- The jumps of `x ↦ Ψ(ρ x)`. -/
def dilJ {α : Type} (F : OField α) (ρ : α) : List (α × List α) → List (α × List α)
  | [] => []
  | j :: js => (F.mul (F.inv ρ) j.1, compAff F.toCRing F.zero ρ j.2) :: dilJ F ρ js

theorem evalJ_dilJ {α : Type} (F : OField α) (ρ : α) (hρ : Lt F F.zero ρ) (x : α) :
    ∀ l : List (α × List α), evalJ F (dilJ F ρ l) x = evalJ F l (F.mul ρ x)
  | [] => rfl
  | j :: js => by
    show F.add (gate F (F.leB (F.mul (F.inv ρ) j.1) x)
          (evalK F.toCRing (F.sub x (F.mul (F.inv ρ) j.1)) (compAff F.toCRing F.zero ρ j.2)))
        (evalJ F (dilJ F ρ js) x) =
      F.add (gate F (F.leB j.1 (F.mul ρ x)) (evalK F.toCRing (F.sub (F.mul ρ x) j.1) j.2))
        (evalJ F js (F.mul ρ x))
    rw [leB_dil F ρ hρ, eval_compAff, dil_arg F ρ hρ, evalJ_dilJ F ρ hρ x js]

theorem sumJ_dilJ {α : Type} (F : OField α) (ρ : α) (hρ : Lt F F.zero ρ) (x : α) :
    ∀ l : List (α × List α), sumJ F (dilJ F ρ l) x = sumJ F l (F.mul ρ x)
  | [] => rfl
  | j :: js => by
    show F.add (evalK F.toCRing (F.sub x (F.mul (F.inv ρ) j.1)) (compAff F.toCRing F.zero ρ j.2))
        (sumJ F (dilJ F ρ js) x) =
      F.add (evalK F.toCRing (F.sub (F.mul ρ x) j.1) j.2) (sumJ F js (F.mul ρ x))
    rw [eval_compAff, dil_arg F ρ hρ, sumJ_dilJ F ρ hρ x js]

/-- The antiderivative of a dilated polynomial. -/
theorem anti_dil {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (ρ : α) (hρ : Lt F F.zero ρ)
    (p : List α) (hp : p.length ≤ D + 1) (b : α) :
    evalK F.toCRing b (antiK F (compAff F.toCRing F.zero ρ p)) =
      F.mul (F.inv ρ) (evalK F.toCRing (F.mul ρ b) (antiK F p)) := by
  have hl : (compAff F.toCRing F.zero ρ p).length ≤ D + 1 := by
    rw [len_compAff]
    exact hp
  have eq : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul b x) (compAff F.toCRing F.zero ρ p)) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ b) x) p) :=
    quad_congr F.toCRing (fun x => by
      rw [eval_compAff]
      exact congrArg (fun u => evalK F.toCRing u p)
        (Core.RingNF.ring_eq F.toCRing [ρ, b, x] (E.a E.z (E.m (E.v 0) (E.m (E.v 1) (E.v 2)))) (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (by decide +kernel))) Q.pts
  have e : F.mul (F.inv ρ) (F.mul (F.mul ρ b)
      (quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ b) x) p))) =
      F.mul (F.mul (F.inv ρ) ρ) (F.mul b
        (quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ b) x) p))) :=
    (Core.RingNF.ring_eq F.toCRing [F.inv ρ, ρ, b, quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ b) x) p)] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 2)) (E.v 3))) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (by decide +kernel))
  rw [integral_values_zero F D Q (compAff F.toCRing F.zero ρ p) hl b,
    integral_values_zero F D Q p hp (F.mul ρ b), eq, e, inv_mul F ρ (ne_of_pos F hρ), F.one_mul]

theorem sumJ_anti_dil {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (ρ : α) (hρ : Lt F F.zero ρ)
    (x : α) : ∀ l : List (α × List α), All (fun j => j.2.length ≤ D + 1) l →
      sumJ F (antiJ F (dilJ F ρ l)) x = F.mul (F.inv ρ) (sumJ F (antiJ F l) (F.mul ρ x))
  | [], _ => (F.mul_zero _).symm
  | j :: js, h => by
    show F.add (evalK F.toCRing (F.sub x (F.mul (F.inv ρ) j.1)) (antiK F (compAff F.toCRing F.zero ρ j.2)))
        (sumJ F (antiJ F (dilJ F ρ js)) x) =
      F.mul (F.inv ρ) (F.add (evalK F.toCRing (F.sub (F.mul ρ x) j.1) (antiK F j.2))
        (sumJ F (antiJ F js) (F.mul ρ x)))
    rw [anti_dil F D Q ρ hρ j.2 h.1, sumJ_anti_dil F D Q ρ hρ x js h.2, dil_arg0 F ρ hρ,
      F.left_distrib (F.inv ρ)]

/-- The overlap kernel of two dilated polynomials. -/
theorem ker_dil {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (ρ : α) (hρ : Lt F F.zero ρ)
    (P Qp : List α) (hlen : P.length + Qp.length ≤ D + 1) (z : α) :
    evalK F.toCRing z (kerK F (compAff F.toCRing F.zero ρ P) (compAff F.toCRing F.zero ρ Qp)) =
      F.mul (F.inv ρ) (evalK F.toCRing (F.mul ρ z) (kerK F P Qp)) := by
  have hl' : (compAff F.toCRing F.zero ρ P).length + (compAff F.toCRing F.zero ρ Qp).length ≤ D + 1 := by
    rw [len_compAff, len_compAff]
    exact hlen
  have l1 : (mulK F.toCRing (compAff F.toCRing F.zero ρ P)
      (shiftK F.toCRing (F.neg z) (compAff F.toCRing F.zero ρ Qp))).length ≤ D + 1 := by
    have t := len_mulK_le F.toCRing (compAff F.toCRing F.zero ρ P)
      (shiftK F.toCRing (F.neg z) (compAff F.toCRing F.zero ρ Qp))
    rw [len_shiftK] at t
    exact Nat.le_trans t hl'
  have l2 : (mulK F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp)).length ≤ D + 1 := by
    have t := len_mulK_le F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp)
    rw [len_shiftK] at t
    exact Nat.le_trans t hlen
  have eq : quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul z x)
        (mulK F.toCRing (compAff F.toCRing F.zero ρ P)
          (shiftK F.toCRing (F.neg z) (compAff F.toCRing F.zero ρ Qp)))) =
      quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ z) x)
        (mulK F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp))) :=
    quad_congr F.toCRing (fun x => by
      have e1 : F.add F.zero (F.mul ρ (F.mul z x)) = F.mul (F.mul ρ z) x :=
        (Core.RingNF.ring_eq F.toCRing [ρ, z, x] (E.a E.z (E.m (E.v 0) (E.m (E.v 1) (E.v 2)))) (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (by decide +kernel))
      have e2 : F.add F.zero (F.mul ρ (F.add (F.mul z x) (F.neg z))) =
          F.add (F.mul (F.mul ρ z) x) (F.neg (F.mul ρ z)) :=
        (Core.RingNF.ring_eq F.toCRing [ρ, z, x] (E.a E.z (E.m (E.v 0) (E.a (E.m (E.v 1) (E.v 2)) (E.g (E.v 1))))) (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.g (E.m (E.v 0) (E.v 1)))) (by decide +kernel))
      rw [eval_mulK, eval_mulK, eval_shiftK, eval_shiftK, eval_compAff, eval_compAff, e1, e2]) Q.pts
  have e : F.mul (F.inv ρ) (F.mul (F.mul ρ z)
      (quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ z) x)
        (mulK F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp))))) =
      F.mul (F.mul (F.inv ρ) ρ) (F.mul z
        (quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ z) x)
          (mulK F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp))))) :=
    (Core.RingNF.ring_eq F.toCRing [F.inv ρ, ρ, z, quad F.toCRing Q.pts (fun x => evalK F.toCRing (F.mul (F.mul ρ z) x)
          (mulK F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp)))] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 2)) (E.v 3))) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (by decide +kernel))
  rw [← corr_eq_ker F D Q (compAff F.toCRing F.zero ρ P) (compAff F.toCRing F.zero ρ Qp) hl',
    ← corr_eq_ker F D Q P Qp hlen]
  show evalK F.toCRing z (antiK F (mulK F.toCRing (compAff F.toCRing F.zero ρ P)
      (shiftK F.toCRing (F.neg z) (compAff F.toCRing F.zero ρ Qp)))) =
    F.mul (F.inv ρ) (evalK F.toCRing (F.mul ρ z)
      (antiK F (mulK F.toCRing P (shiftK F.toCRing (F.neg (F.mul ρ z)) Qp))))
  rw [integral_values_zero F D Q _ l1 z, integral_values_zero F D Q _ l2 (F.mul ρ z), eq, e,
    inv_mul F ρ (ne_of_pos F hρ), F.one_mul]

theorem sumL_dilJ {α : Type} (F : OField α) (ρ : α) (f : α × List α → α) : ∀ l : List (α × List α),
    sumL F.toCRing (dilJ F ρ l) f =
      sumL F.toCRing l (fun j => f (F.mul (F.inv ρ) j.1, compAff F.toCRing F.zero ρ j.2))
  | [] => rfl
  | j :: js => by
    show F.add (f (F.mul (F.inv ρ) j.1, compAff F.toCRing F.zero ρ j.2)) (sumL F.toCRing (dilJ F ρ js) f) =
      F.add (f (F.mul (F.inv ρ) j.1, compAff F.toCRing F.zero ρ j.2))
        (sumL F.toCRing js (fun j => f (F.mul (F.inv ρ) j.1, compAff F.toCRing F.zero ρ j.2)))
    rw [sumL_dilJ F ρ f js]

theorem pt_dil {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (ρ : α) (hρ : Lt F F.zero ρ) (y : α)
    (a b : α × List α) (hlen : a.2.length + b.2.length ≤ D + 1) :
    pairTerm F y (F.mul (F.inv ρ) a.1, compAff F.toCRing F.zero ρ a.2)
        (F.mul (F.inv ρ) b.1, compAff F.toCRing F.zero ρ b.2) =
      F.mul (F.inv ρ) (pairTerm F (F.mul ρ y) a b) := by
  have e1 : F.sub (F.mul (F.inv ρ) a.1) (F.mul (F.inv ρ) b.1) = F.mul (F.inv ρ) (F.sub a.1 b.1) :=
    (Core.RingNF.ring_eq F.toCRing [F.inv ρ, a.1, b.1] (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 2))) (E.m (E.v 0) (E.s (E.v 1) (E.v 2))) (by decide +kernel))
  show gate F (F.leB (F.sub (F.mul (F.inv ρ) a.1) (F.mul (F.inv ρ) b.1)) y)
      (evalK F.toCRing (F.sub y (F.sub (F.mul (F.inv ρ) a.1) (F.mul (F.inv ρ) b.1)))
        (kerK F (compAff F.toCRing F.zero ρ a.2) (compAff F.toCRing F.zero ρ b.2))) =
    F.mul (F.inv ρ) (gate F (F.leB (F.sub a.1 b.1) (F.mul ρ y))
      (evalK F.toCRing (F.sub (F.mul ρ y) (F.sub a.1 b.1)) (kerK F a.2 b.2)))
  rw [e1, leB_dil F ρ hρ, ker_dil F D Q ρ hρ a.2 b.2 hlen, dil_arg0 F ρ hρ, gate_scale]

/-- The pair jumps of two dilated lists: `N(ρ y) / ρ`. -/
theorem pair_dil {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (ρ : α) (hρ : Lt F F.zero ρ)
    (n1 n2 : Nat) (hn : n1 + n2 ≤ D + 1) (y : α) (A B : List (α × List α))
    (hA : All (fun a => a.2.length ≤ n1) A) (hB : All (fun b => b.2.length ≤ n2) B) :
    evalJ F (pairJ F (dilJ F ρ A) (dilJ F ρ B)) y =
      F.mul (F.inv ρ) (evalJ F (pairJ F A B) (F.mul ρ y)) := by
  rw [evalJ_pairJ, evalJ_pairJ, sumL_dilJ]
  exact (sumL_congr F.toCRing A (All_mono (fun a ha =>
      ((sumL_dilJ F ρ (fun b => pairTerm F y
          (F.mul (F.inv ρ) a.1, compAff F.toCRing F.zero ρ a.2) b) B).trans
        (sumL_congr F.toCRing B (All_mono (fun b hb =>
          pt_dil F D Q ρ hρ y a b (Nat.le_trans (Nat.add_le_add ha hb) hn)) B hB))).trans
        (sumL_smul F.toCRing (F.inv ρ) (fun b => pairTerm F (F.mul ρ y) a b) B)) A hA)).trans
    (sumL_smul F.toCRing (F.inv ρ)
      (fun a => sumL F.toCRing B (fun b => pairTerm F (F.mul ρ y) a b)) A)

/-! ## 2. Jumps as pieces with a common far end -/

/-- Before the far end the pieces have the value of the function of the jumps. -/
theorem evalPW_fwd {α : Type} (F : OField α) (L x : α) (hx : Lt F x L) : ∀ l : List (α × List α),
    evalPW F (fwd L l) x = evalJ F l x
  | [] => rfl
  | j :: js => by
    have ei : inB F j.1 L x = F.leB j.1 x :=
      bool_ext (fun h => F.le_leB _ _ (inB_true F h).1) (fun h => inB_intro F (F.leB_le _ _ h) hx)
    have e : evalB F ⟨j.1, L, j.2⟩ x = gate F (F.leB j.1 x) (evalK F.toCRing (F.sub x j.1) j.2) := by
      show (match inB F j.1 L x with
        | true => evalK F.toCRing (F.sub x j.1) j.2
        | false => F.zero) = _
      rw [ei]
      cases F.leB j.1 x with
      | true => rfl
      | false => rfl
    show F.add (evalB F ⟨j.1, L, j.2⟩ x) (evalPW F (fwd L js) x) =
      F.add (gate F (F.leB j.1 x) (evalK F.toCRing (F.sub x j.1) j.2)) (evalJ F js x)
    rw [evalPW_fwd F L x hx js, e]

/-- From the far end on the pieces vanish. -/
theorem evalPW_far {α : Type} (F : OField α) (L x : α) (hx : F.le L x) : ∀ l : List (α × List α),
    evalPW F (fwd L l) x = F.zero
  | [] => rfl
  | j :: js => by
    have e : evalB F ⟨j.1, L, j.2⟩ x = F.zero := by
      show (match inB F j.1 L x with
        | true => evalK F.toCRing (F.sub x j.1) j.2
        | false => F.zero) = F.zero
      cases h : inB F j.1 L x with
      | false => rfl
      | true => exact False.elim ((inB_true F h).2 hx)
    show F.add (evalB F ⟨j.1, L, j.2⟩ x) (evalPW F (fwd L js) x) = F.zero
    rw [evalPW_far F L x hx js, e, F.add_zero]

/-- The formal integral of the pieces is the sum of the antiderivatives at the far end. -/
theorem integ_fwd {α : Type} (F : OField α) (L : α) : ∀ l : List (α × List α),
    All (fun j => Lt F j.1 L) l → integ F (fwd L l) = sumJ F (antiJ F l) L
  | [], _ => rfl
  | j :: js, h => by
    have e : integB F ⟨j.1, L, j.2⟩ = evalK F.toCRing (F.sub L j.1) (antiK F j.2) := by
      show (match F.leB L j.1 with
        | true => F.zero
        | false => evalK F.toCRing (F.sub L j.1) (antiK F j.2)) = _
      cases hb : F.leB L j.1 with
      | false => rfl
      | true => exact False.elim (h.1 (F.leB_le _ _ hb))
    show F.add (integB F ⟨j.1, L, j.2⟩) (integ F (fwd L js)) =
      F.add (evalK F.toCRing (F.sub L j.1) (antiK F j.2)) (sumJ F (antiJ F js) L)
    rw [integ_fwd F L js h.2, e]

/-! ## 3. Where the jumps are and how long their polynomials are -/

/-- Points between `lo` and `hi`, polynomials with at most `n` coefficients. -/
def Bnd {α : Type} (F : OField α) (lo hi : α) (n : Nat) (l : List (α × List α)) : Prop :=
  All (fun j => F.le lo j.1 ∧ F.le j.1 hi ∧ j.2.length ≤ n) l

theorem all_antiJ {α : Type} (F : OField α) {P : α × List α → Prop} : ∀ l : List (α × List α),
    All (fun j => P (j.1, antiK F j.2)) l → All P (antiJ F l)
  | [], _ => True.intro
  | _ :: js, h => ⟨h.1, all_antiJ F js h.2⟩

theorem all_dilJ {α : Type} (F : OField α) (ρ : α) {P : α × List α → Prop} : ∀ l : List (α × List α),
    All (fun j => P (F.mul (F.inv ρ) j.1, compAff F.toCRing F.zero ρ j.2)) l → All P (dilJ F ρ l)
  | [], _ => True.intro
  | _ :: js, h => ⟨h.1, all_dilJ F ρ js h.2⟩

theorem bnd_len {α : Type} (F : OField α) (lo hi : α) (n m : Nat) (hnm : n ≤ m) (l : List (α × List α))
    (h : Bnd F lo hi n l) : All (fun j => j.2.length ≤ m) l :=
  All_mono (fun _ hj => Nat.le_trans hj.2.2 hnm) l h

theorem bnd_anti {α : Type} (F : OField α) (lo hi : α) (n : Nat) (l : List (α × List α))
    (h : Bnd F lo hi n l) : Bnd F lo hi (n + 1) (antiJ F l) :=
  all_antiJ F l (All_mono (fun j hj =>
    ⟨hj.1, hj.2.1, Nat.le_trans (Nat.le_of_eq (len_antiK F j.2)) (Nat.succ_le_succ hj.2.2)⟩) l h)

theorem bnd_diff_elem {α : Type} (F : OField α) (lo hi η σ : α) (hη : F.le F.zero η)
    (h1 : F.le lo σ) (h2 : F.le σ hi) :
    F.le lo (F.sub σ (F.neg η)) ∧ F.le (F.sub σ (F.neg η)) (F.add hi η) := by
  have e : F.sub σ (F.neg η) = F.add σ η := (Core.RingNF.ring_eq F.toCRing [σ, η] (E.s (E.v 0) (E.g (E.v 1))) (E.a (E.v 0) (E.v 1)) (by decide +kernel))
  rw [e]
  have t := F.add_le_add_left σ hη
  rw [F.add_zero] at t
  exact ⟨F.le_trans h1 t, le_add_right F η h2⟩

theorem bnd_diff {α : Type} (F : OField α) (lo hi η : α) (hη : F.le F.zero η) (n : Nat)
    (l : List (α × List α)) (h : Bnd F lo hi n l) : Bnd F lo (F.add hi η) n (diffJ F η l) :=
  All_app _ _
    (All_mono (fun j hj => by
      have t := F.add_le_add_left hi hη
      rw [F.add_zero] at t
      exact ⟨hj.1, F.le_trans hj.2.1 t, hj.2.2⟩) l h)
    (all_negJ F _ (all_shiftJ F (F.neg η) l (All_mono (fun j hj =>
      ⟨(bnd_diff_elem F lo hi η j.1 hη hj.1 hj.2.1).1, (bnd_diff_elem F lo hi η j.1 hη hj.1 hj.2.1).2,
        Nat.le_trans (Nat.le_of_eq (len_negK F.toCRing j.2)) hj.2.2⟩) l h)))

theorem bnd_dil {α : Type} (F : OField α) (ρ : α) (hρ : Lt F F.zero ρ) (lo hi : α) (n : Nat)
    (l : List (α × List α)) (h : Bnd F lo hi n l) :
    Bnd F (F.mul (F.inv ρ) lo) (F.mul (F.inv ρ) hi) n (dilJ F ρ l) :=
  all_dilJ F ρ l (All_mono (fun j hj =>
    ⟨mul_le_mul_left F.toOrderedRing (inv_nonneg F hρ) hj.1,
      mul_le_mul_left F.toOrderedRing (inv_nonneg F hρ) hj.2.1,
      Nat.le_trans (Nat.le_of_eq (len_compAff F.toCRing F.zero ρ j.2)) hj.2.2⟩) l h)

end Core.Dilate

-- [trism-project] module Core.Mollify

/-!
# Core.Mollify — L0 from a measure with a point mass to a continuous function

Let `μ = a δ_0 + b(x) dx` be a measure on `[0, N]` with `a ≥ 0` and `b ≥ 0` whose autocorrelation
`∫ b(x) b(x + T) dx + a b(T)` is at least `κ` at every `T` of `(0, N)` outside a finite list. For
`η > 0` the function

    g(y) = ∫_(y-η)^y (H(s) - H(s - η)) ds,        H(y) = μ([0, y]),

is `η^2` times the average of `μ` against a tent of width `2 η`. It is a continuous piecewise
polynomial with integral `η^2 μ([0, N])`. For `ρ = N - 2 η > 0` and `f(x) = g(ρ x)` the module
proves (`mollified`, `tent_cont`):

* `f ≥ 0` everywhere, and `f` has no jump: every jump polynomial vanishes at its breakpoint and
  the jumps add up to zero; more precisely (`mollified_reg`) `f ≤ η μ([0, N])`,
  `|f(y) - f(x)| ≤ ρ μ([0, N]) |y - x|`, and `f` vanishes outside a bounded interval;
* `∫ f = η^2 μ([0, N]) / ρ`;
* `∫ f(x) f(x + t) dx ≥ κ η^4 / ρ` for every `t` of `[0, 1]`, both ends included.

The proof is a convexity argument on functions of jumps. Let `M` be the function of the pair
jumps of `H` with itself. Away from finitely many points of `(-N, N)`,
`M''(y) = ∫ b(x) b(x + |y|) dx + a b(|y|) ≥ κ`, and `M'` only jumps upwards; so the second
differences of `M` with step `η` are at least `κ η^2`. They are the second derivative of the
function of the pair jumps of `G(y) = ∫ (H(s) - H(s - η)) ds` with itself, whose second differences
are therefore at least `κ η^4`; and those are the correlation of `g`.
-/

namespace Core.Mollify

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.JumpCalc
open Core.PairCalc
open Core.Dilate
open Core.AcorrCert

/-! ## 1. Lists -/

theorem all_intro {β : Type} {P : β → Prop} (h : ∀ x, P x) : ∀ l : List β, All P l
  | [] => True.intro
  | x :: xs => ⟨h x, all_intro h xs⟩

theorem all_split {β : Type} {P : β → Prop} : ∀ (a b : List β), All P (app a b) → All P a ∧ All P b
  | [], _, h => ⟨True.intro, h⟩
  | _ :: xs, b, h => ⟨⟨h.1, (all_split xs b h.2).1⟩, (all_split xs b h.2).2⟩

theorem all_mapK {β γ : Type} (f : β → γ) {P : γ → Prop} : ∀ l : List β,
    All P (mapK f l) → All (fun x => P (f x)) l
  | [], _ => True.intro
  | _ :: xs, h => ⟨h.1, all_mapK f xs h.2⟩

theorem all_fwd {α : Type} (L : α) {P : Bump α → Prop} : ∀ l : List (α × List α),
    All (fun j => P ⟨j.1, L, j.2⟩) l → All P (fwd L l)
  | [], _ => True.intro
  | _ :: js, h => ⟨h.1, all_fwd L js h.2⟩

theorem sumL_antiJ {α : Type} (F : OField α) (f : α × List α → α) : ∀ l : List (α × List α),
    sumL F.toCRing (antiJ F l) f = sumL F.toCRing l (fun j => f (j.1, antiK F j.2))
  | [] => rfl
  | j :: js => by
    show F.add (f (j.1, antiK F j.2)) (sumL F.toCRing (antiJ F js) f) =
      F.add (f (j.1, antiK F j.2)) (sumL F.toCRing js (fun j => f (j.1, antiK F j.2)))
    rw [sumL_antiJ F f js]

/-! ## 2. Order -/

theorem inv_one {α : Type} (F : OField α) : F.inv F.one = F.one := by
  have t := F.mul_inv F.one (fun h => F.zero_ne_one h.symm)
  rw [F.one_mul] at t
  exact t

theorem lt01 {α : Type} (F : OField α) : Lt F F.zero F.one :=
  fun hle => F.zero_ne_one (F.le_antisymm (f01 F) hle)

theorem lt_add_pos {α : Type} (F : OField α) (x : α) {c : α} (hc : Lt F F.zero c) :
    Lt F x (F.add x c) :=
  fun hle => hc (le_cancel_left F.toOrderedRing x (by
    rw [F.add_zero]
    exact hle))

theorem three_le (d : Nat) : 3 ≤ (d + 1) + (d + 1) + 1 :=
  Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le d)) (Nat.le_add_right (d + 1) d)))

theorem lt_neg_of {α : Type} (F : OField α) {a b : α} (h : Lt F a b) : Lt F (F.neg b) (F.neg a) :=
  fun hle => h (by
    have t := neg_le_neg F.toOrderedRing hle
    rw [neg_neg, neg_neg] at t
    exact t)

/-- From `A + K ≤ B` to `K ≤ -(A - B)`. -/
theorem diff_ge {α : Type} (F : OField α) (A K B : α) (h : F.le (F.add A K) B) :
    F.le K (F.neg (F.sub A B)) := by
  have t := le_sub_right F A h
  have e1 : F.sub (F.add A K) A = K := (Core.RingNF.ring_eq F.toCRing [A, K] (E.s (E.a (E.v 0) (E.v 1)) (E.v 0)) (E.v 1) (by decide +kernel))
  have e2 : F.sub B A = F.neg (F.sub A B) := (Core.RingNF.ring_eq F.toCRing [B, A] (E.s (E.v 0) (E.v 1)) (E.g (E.s (E.v 1) (E.v 0))) (by decide +kernel))
  rw [e1, e2] at t
  exact t

/-! ## 3. Gates and the kernel of two constants -/

theorem gate_zero {α : Type} (F : OField α) : ∀ b : Bool, gate F b F.zero = F.zero
  | true => rfl
  | false => rfl

theorem gate_not {α : Type} (F : OField α) : ∀ (b : Bool) (v : α),
    gate F (!b) v = F.sub v (gate F b v)
  | true, v => (F.sub_self v).symm
  | false, v => (Core.RingNF.ring_eq F.toCRing [v] (E.v 0) (E.s (E.v 0) E.z) (by decide +kernel))

/-- Off the reflected point, `-σ ≤ y` holds exactly when `σ ≤ -y` fails. -/
theorem leB_reflect {α : Type} (F : OField α) (σ y : α) (h : y = F.neg σ → False) :
    F.leB (F.sub F.zero σ) y = !(F.leB σ (F.neg y)) := by
  have e : F.sub F.zero σ = F.neg σ := (Core.RingNF.ring_eq F.toCRing [σ] (E.s E.z (E.v 0)) (E.g (E.v 0)) (by decide +kernel))
  cases hb : F.leB σ (F.neg y) with
  | true =>
    show F.leB (F.sub F.zero σ) y = false
    exact leB_false_of_lt F (fun hle => h (by
      have t1 := neg_le_neg F.toOrderedRing (F.leB_le _ _ hb)
      rw [neg_neg] at t1
      have t2 : F.le (F.neg σ) y := by
        rw [← e]
        exact hle
      exact F.le_antisymm t1 t2))
  | false =>
    show F.leB (F.sub F.zero σ) y = true
    have t1 := neg_le_neg F.toOrderedRing (lt_le F (lt_of_leB_false F hb))
    rw [neg_neg] at t1
    rw [e]
    exact F.le_leB _ _ t1

theorem der2_const {α : Type} (F : OField α) (a b u : α) :
    evalK F.toCRing u (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F [a] [b]))) = F.zero := by
  rw [deriv2_kerK]
  rfl

theorem der1_const {α : Type} (F : OField α) (a b : α) :
    evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F [a] [b])) = F.mul a b := by
  rw [deriv_kerK]
  show F.add (F.mul (F.add (F.mul (F.mul (natCast F.toOrderedRing (fact 0)) a)
      (F.mul (natCast F.toOrderedRing (fact 0)) b)) F.zero) (F.inv (natCast F.toOrderedRing (fact 0))))
    (F.mul F.zero F.zero) = F.mul a b
  rw [cast_fact_zero, inv_one]
  exact (Core.RingNF.ring_eq F.toCRing [a, b] (E.a (E.m (E.a (E.m (E.m E.o (E.v 0)) (E.m E.o (E.v 1))) E.z) E.o) (E.m E.z E.z)) (E.m (E.v 0) (E.v 1)) (by decide +kernel))

/-! ## 4. Second derivatives of pair jumps as double sums -/

/-- The contribution of one pair to the second derivative at `y`. -/
noncomputable def pairTerm2 {α : Type} (F : OField α) (y : α) (a b : α × List α) : α :=
  gate F (F.leB (F.sub a.1 b.1) y) (evalK F.toCRing (F.sub y (F.sub a.1 b.1))
    (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F a.2 b.2))))

theorem der2_pairRow {α : Type} (F : OField α) (y : α) (a : α × List α) :
    ∀ B : List (α × List α),
      evalJ F (derJ F (derJ F (pairRow F a B))) y = sumL F.toCRing B (fun b => pairTerm2 F y a b)
  | [] => rfl
  | b :: bs => by
    show F.add (pairTerm2 F y a b) (evalJ F (derJ F (derJ F (pairRow F a bs))) y) =
      F.add (pairTerm2 F y a b) (sumL F.toCRing bs (fun b => pairTerm2 F y a b))
    rw [der2_pairRow F y a bs]

theorem der2_pairJ {α : Type} (F : OField α) (y : α) (B : List (α × List α)) :
    ∀ A : List (α × List α), evalJ F (derJ F (derJ F (pairJ F A B))) y =
      sumL F.toCRing A (fun a => sumL F.toCRing B (fun b => pairTerm2 F y a b))
  | [] => rfl
  | a :: as => by
    show evalJ F (derJ F (derJ F (app (pairRow F a B) (pairJ F as B)))) y =
      F.add (sumL F.toCRing B (fun b => pairTerm2 F y a b))
        (sumL F.toCRing as (fun a => sumL F.toCRing B (fun b => pairTerm2 F y a b)))
    rw [derJ_app, derJ_app, evalJ_app, der2_pairRow, der2_pairJ F y B as]

/-- A constant against antiderivatives: `a B(-y) - a ΣB(-y)` off the reflected points. -/
theorem cross_left {α : Type} (F : OField α) (a y : α) : ∀ B : List (α × List α),
    All (fun j => y = F.neg j.1 → False) B →
    sumL F.toCRing B (fun b => pairTerm2 F y (F.zero, [a]) (b.1, antiK F b.2)) =
      F.sub (F.mul a (evalJ F B (F.neg y))) (F.mul a (sumJ F B (F.neg y)))
  | [], _ => by
    show F.zero = F.sub (F.mul a F.zero) (F.mul a F.zero)
    rw [F.sub_self]
  | b :: bs, h => by
    have ih := cross_left F a y bs h.2
    have e1 : F.neg (F.sub y (F.sub F.zero b.1)) = F.sub (F.neg y) b.1 :=
      (Core.RingNF.ring_eq F.toCRing [y, b.1] (E.g (E.s (E.v 0) (E.s E.z (E.v 1)))) (E.s (E.g (E.v 0)) (E.v 1)) (by decide +kernel))
    show F.add (gate F (F.leB (F.sub F.zero b.1) y)
          (evalK F.toCRing (F.sub y (F.sub F.zero b.1))
            (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F [a] (antiK F b.2))))))
        (sumL F.toCRing bs (fun b => pairTerm2 F y (F.zero, [a]) (b.1, antiK F b.2))) =
      F.sub (F.mul a (F.add (gate F (F.leB b.1 (F.neg y)) (evalK F.toCRing (F.sub (F.neg y) b.1) b.2))
          (evalJ F bs (F.neg y))))
        (F.mul a (F.add (evalK F.toCRing (F.sub (F.neg y) b.1) b.2) (sumJ F bs (F.neg y))))
    rw [ih, deriv2_kerK_const_anti, e1, leB_reflect F b.1 y h.1, gate_not, gate_neg, gate_scale]
    exact (Core.RingNF.ring_eq F.toCRing [a, evalK F.toCRing (F.sub (F.neg y) b.1) b.2, gate F (F.leB b.1 (F.neg y)) (evalK F.toCRing (F.sub (F.neg y) b.1) b.2), evalJ F bs (F.neg y), sumJ F bs (F.neg y)] (E.a (E.s (E.g (E.m (E.v 0) (E.v 1))) (E.g (E.m (E.v 0) (E.v 2)))) (E.s (E.m (E.v 0) (E.v 3)) (E.m (E.v 0) (E.v 4)))) (E.s (E.m (E.v 0) (E.a (E.v 2) (E.v 3))) (E.m (E.v 0) (E.a (E.v 1) (E.v 4)))) (by decide +kernel))

/-- Antiderivatives against a constant: `a A(y)`. -/
theorem cross_right {α : Type} (F : OField α) (a y : α) : ∀ A : List (α × List α),
    sumL F.toCRing A (fun x => pairTerm2 F y (x.1, antiK F x.2) (F.zero, [a])) =
      F.mul a (evalJ F A y)
  | [] => (F.mul_zero a).symm
  | x :: xs => by
    have e : F.sub x.1 F.zero = x.1 := (Core.RingNF.ring_eq F.toCRing [x.1] (E.s (E.v 0) E.z) (E.v 0) (by decide +kernel))
    show F.add (gate F (F.leB (F.sub x.1 F.zero) y)
          (evalK F.toCRing (F.sub y (F.sub x.1 F.zero))
            (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F (antiK F x.2) [a])))))
        (sumL F.toCRing xs (fun x => pairTerm2 F y (x.1, antiK F x.2) (F.zero, [a]))) =
      F.mul a (F.add (gate F (F.leB x.1 y) (evalK F.toCRing (F.sub y x.1) x.2)) (evalJ F xs y))
    rw [cross_right F a y xs, deriv2_kerK_anti_const, e, gate_scale, F.left_distrib]

/-! ## 5. The distribution function and its pair jumps -/

/-- The jumps of the distribution function `H(y) = a [0 ≤ y] + ∫_0^y b`. -/
noncomputable def cdfJ {α : Type} (F : OField α) (a : α) (bJ : List (α × List α)) :
    List (α × List α) :=
  (F.zero, [a]) :: antiJ F bJ

theorem bnd_cdf {α : Type} (F : OField α) (a N : α) (hN : F.le F.zero N) (d : Nat)
    (bJ : List (α × List α)) (hb : Bnd F F.zero N d bJ) : Bnd F F.zero N (d + 1) (cdfJ F a bJ) :=
  ⟨⟨F.le_refl _, hN, Nat.succ_le_succ (Nat.zero_le d)⟩, bnd_anti F F.zero N d bJ hb⟩

/-- The second derivative of the pair function of `H`, off the reflected breakpoints. -/
theorem cdf_der2 {α : Type} (F : OField α) (a : α) (bJ : List (α × List α)) (y : α)
    (hy : All (fun j => y = F.neg j.1 → False) bJ) :
    evalJ F (derJ F (derJ F (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)))) y =
      F.add (F.add (F.sub (F.mul a (evalJ F bJ (F.neg y))) (F.mul a (sumJ F bJ (F.neg y))))
          (F.mul a (evalJ F bJ y)))
        (F.neg (evalJ F (pairJ F bJ bJ) y)) := by
  have e0 : pairTerm2 F y (F.zero, [a]) (F.zero, [a]) = F.zero := by
    show gate F (F.leB (F.sub F.zero F.zero) y) (evalK F.toCRing (F.sub y (F.sub F.zero F.zero))
      (derivK F.toOrderedRing (derivK F.toOrderedRing (kerK F [a] [a])))) = F.zero
    rw [der2_const]
    exact gate_zero F _
  rw [der2_pairJ]
  show F.add (F.add (pairTerm2 F y (F.zero, [a]) (F.zero, [a]))
        (sumL F.toCRing (antiJ F bJ) (fun b => pairTerm2 F y (F.zero, [a]) b)))
      (sumL F.toCRing (antiJ F bJ) (fun x => F.add (pairTerm2 F y x (F.zero, [a]))
        (sumL F.toCRing (antiJ F bJ) (fun b => pairTerm2 F y x b)))) = _
  rw [sumL_add F.toCRing (fun x => pairTerm2 F y x (F.zero, [a]))
      (fun x => sumL F.toCRing (antiJ F bJ) (fun b => pairTerm2 F y x b)) (antiJ F bJ),
    ← der2_pairJ F y (antiJ F bJ) (antiJ F bJ), pair_anti, sumL_antiJ, sumL_antiJ,
    cross_left F a y bJ hy, cross_right F a y bJ, e0]
  exact (Core.RingNF.ring_eq F.toCRing [F.sub (F.mul a (evalJ F bJ (F.neg y))) (F.mul a (sumJ F bJ (F.neg y))), F.mul a (evalJ F bJ y), F.neg (evalJ F (pairJ F bJ bJ) y)] (E.a (E.a E.z (E.v 0)) (E.a (E.v 1) (E.v 2))) (E.a (E.a (E.v 0) (E.v 1)) (E.v 2)) (by decide +kernel))

/-- The same with the correlation integral: for `-N < y < N` off the reflected breakpoints,
    `M''(y) = a b(-y) + a b(y) + ∫ b(x) b(x - y) dx`. -/
theorem cdf_curv {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (a N : α) (d : Nat)
    (bJ : List (α × List α)) (hd : d + d ≤ D + 1) (hN : Lt F F.zero N)
    (hb : Bnd F F.zero N d bJ) (hz : ∀ y, sumJ F bJ y = F.zero) (y : α)
    (h1 : Lt F (F.neg N) y) (h2 : Lt F y N) (hy : All (fun j => y = F.neg j.1 → False) bJ) :
    evalJ F (derJ F (derJ F (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)))) y =
      F.add (F.add (F.mul a (evalJ F bJ (F.neg y))) (F.mul a (evalJ F bJ y)))
        (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
          (shiftPW F (F.neg y) (fwd (F.add (F.add N N) N) bJ)))) := by
  have h1' : Lt F (F.neg y) N := fun hle => h1 (by
    have t := neg_le_neg F.toOrderedRing hle
    rw [neg_neg] at t
    exact t)
  have fo := far_ok F N (F.neg y) d hN (lt_neg_of F h2) h1' bJ hb
  rw [cdf_der2 F a bJ y hy, hz,
    corr_pair F D Q (F.add (F.add N N) N) (F.neg y) d d hd bJ fo.1 hz bJ fo.2, neg_neg]
  exact (Core.RingNF.ring_eq F.toCRing [F.mul a (evalJ F bJ (F.neg y)), a, F.mul a (evalJ F bJ y), F.neg (evalJ F (pairJ F bJ bJ) y)] (E.a (E.a (E.s (E.v 0) (E.m (E.v 1) E.z)) (E.v 2)) (E.v 3)) (E.a (E.a (E.v 0) (E.v 2)) (E.v 3)) (by decide +kernel))

theorem pair_len {α : Type} (F : OField α) (n1 n2 m : Nat) (h : n1 + n2 + 1 ≤ m)
    (A B : List (α × List α)) (hA : All (fun a => a.2.length ≤ n1) A)
    (hB : All (fun b => b.2.length ≤ n2) B) : All (fun j => j.2.length ≤ m) (pairJ F A B) :=
  all_pairJ F B A (All_mono (fun a ha => All_mono (fun b hb =>
    Nat.le_trans (len_kerK F a.2 b.2) (Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add ha hb)) h))
    B hB) A hA)

/-- The pair function of `H` is continuous and its derivative only jumps upwards. -/
theorem cdf_kink {α : Type} (F : OField α) (a : α) (ha : F.le F.zero a) (lo hi : α)
    (bJ : List (α × List α)) :
    All (fun j => Lt F lo j.1 → F.le j.1 hi →
        F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing j.2)))
      (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)) :=
  all_pairJ F (cdfJ F a bJ) (cdfJ F a bJ)
    ⟨⟨fun _ _ => by
        show F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F [a] [a])))
        rw [der1_const]
        exact F.mul_nonneg ha ha,
      all_antiJ F bJ (all_intro (fun b _ _ => by
        show F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F [a] (antiK F b.2))))
        rw [deriv_kerK_zero_right]
        exact F.le_refl _) bJ)⟩,
    all_antiJ F bJ (all_intro (fun x => all_intro (fun b _ _ => by
      show F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F (antiK F x.2) b.2)))
      rw [deriv_kerK_zero_left]
      exact F.le_refl _) (cdfJ F a bJ)) bJ)⟩

theorem pair_cont {α : Type} (F : OField α) (lo hi : α) (A B : List (α × List α)) :
    All (fun j => Lt F lo j.1 → F.le j.1 hi → evalK F.toCRing F.zero j.2 = F.zero) (pairJ F A B) :=
  all_pairJ F B A (all_intro (fun a => all_intro (fun b _ _ => eval_kerK_zero F a.2 b.2) B) A)

/-- Second differences of the pair function of `H`: at least `κ ε^2` inside `[-N, N]`. -/
theorem cdf_convex {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (a N κ : α) (d : Nat)
    (bJ : List (α × List α)) (BP : List α) (hd : d + d ≤ D + 1)
    (hl : (d + 1) + (d + 1) + 1 ≤ D + 2) (ha : F.le F.zero a) (hN : Lt F F.zero N)
    (hb : Bnd F F.zero N d bJ) (hz : ∀ y, sumJ F bJ y = F.zero)
    (hk : ∀ T, Lt F F.zero T → Lt F T N → All (fun x => T = x → False) BP →
      F.le κ (F.add (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
        (shiftPW F T (fwd (F.add (F.add N N) N) bJ)))) (F.mul a (evalJ F bJ T))))
    (y ε : α) (hε : F.le F.zero ε) (hya : F.le (F.neg N) (F.sub y ε)) (hyb : F.le (F.add y ε) N) :
    F.le (F.add (F.add (evalJ F (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)) y)
          (evalJ F (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)) y)) (F.mul κ (F.mul ε ε)))
      (F.add (evalJ F (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)) (F.add y ε))
        (evalJ F (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)) (F.sub y ε))) := by
  have hc := bnd_len F F.zero N (d + 1) (d + 1) (Nat.le_refl _) (cdfJ F a bJ)
    (bnd_cdf F a N (lt_le F hN) d bJ hb)
  have hbl : All (fun b => b.p.length ≤ d) (fwd (F.add (F.add N N) N) bJ) :=
    all_fwd _ bJ (bnd_len F F.zero N d d (Nat.le_refl _) bJ hb)
  exact second_diff_strong F D Q
    (Nat.le_trans (three_le d) hl)
    (pairJ F (cdfJ F a bJ) (cdfJ F a bJ))
    (app (ptsJ (pairJ F (cdfJ F a bJ) (cdfJ F a bJ)))
      (app (mapK (fun j => F.neg j.1) bJ) (app BP (app (mapK F.neg BP) [F.zero]))))
    (F.neg N) N
    (pair_len F (d + 1) (d + 1) (D + 2) hl _ _ hc hc)
    (All_mono (fun j hj => mem_app_left j.1 _ _ hj) _ (all_mem_pts _))
    (pair_cont F (F.neg N) N _ _) (cdf_kink F a ha (F.neg N) N bJ) κ
    (fun r r1 r2 hr => by
      have s1 := all_split _ _ hr
      have s2 := all_split _ _ s1.2
      have s3 := all_split _ _ s2.2
      have s4 := all_split _ _ s3.2
      rw [cdf_curv F D Q a N d bJ hd hN hb hz r r1 r2 (all_mapK (fun j => F.neg j.1) bJ s2.1)]
      exact Or.elim (le_or_lt F r F.zero)
        (fun hle => by
          have r0 : Lt F r F.zero := fun h0 => s4.2.1 (F.le_antisymm hle h0)
          have p0 : Lt F F.zero (F.neg r) := fun h0 => r0 (by
            have t := neg_le_neg F.toOrderedRing h0
            rw [neg_neg, neg_zero] at t
            exact t)
          have pN : Lt F (F.neg r) N := fun h0 => r1 (by
            have t := neg_le_neg F.toOrderedRing h0
            rw [neg_neg] at t
            exact t)
          have ez : evalJ F bJ r = F.zero :=
            evalJ_none F r bJ (All_mono (fun j hj => lt_of_lt_of_le F r0 hj.1) bJ hb)
          have hx : All (fun x => F.neg r = x → False) BP :=
            All_mono (fun x hx e => hx (by
              rw [← e, neg_neg])) BP (all_mapK F.neg BP s4.1)
          have e : F.add (F.add (F.mul a (evalJ F bJ (F.neg r))) (F.mul a F.zero))
              (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
                (shiftPW F (F.neg r) (fwd (F.add (F.add N N) N) bJ)))) =
              F.add (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
                (shiftPW F (F.neg r) (fwd (F.add (F.add N N) N) bJ))))
                (F.mul a (evalJ F bJ (F.neg r))) :=
            (Core.RingNF.ring_eq F.toCRing [F.mul a (evalJ F bJ (F.neg r)), a, integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
                  (shiftPW F (F.neg r) (fwd (F.add (F.add N N) N) bJ)))] (E.a (E.a (E.v 0) (E.m (E.v 1) E.z)) (E.v 2)) (E.a (E.v 2) (E.v 0)) (by decide +kernel))
          rw [ez, e]
          exact hk (F.neg r) p0 pN hx)
        (fun hlt => by
          have n0 : Lt F (F.neg r) F.zero := fun h0 => hlt (by
            have t := neg_le_neg F.toOrderedRing h0
            rw [neg_neg, neg_zero] at t
            exact t)
          have ez : evalJ F bJ (F.neg r) = F.zero :=
            evalJ_none F (F.neg r) bJ (All_mono (fun j hj => lt_of_lt_of_le F n0 hj.1) bJ hb)
          have er := integ_reflect F D Q d d hd r (fwd (F.add (F.add N N) N) bJ)
            (fwd (F.add (F.add N N) N) bJ) hbl hbl
          have e : F.add (F.add (F.mul a F.zero) (F.mul a (evalJ F bJ r)))
              (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
                (shiftPW F r (fwd (F.add (F.add N N) N) bJ)))) =
              F.add (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
                (shiftPW F r (fwd (F.add (F.add N N) N) bJ))))
                (F.mul a (evalJ F bJ r)) :=
            (Core.RingNF.ring_eq F.toCRing [a, F.mul a (evalJ F bJ r), integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
                  (shiftPW F r (fwd (F.add (F.add N N) N) bJ)))] (E.a (E.a (E.m (E.v 0) E.z) (E.v 1)) (E.v 2)) (E.a (E.v 2) (E.v 1)) (by decide +kernel))
          rw [ez, er, e]
          exact hk r hlt r2 s3.1))
    y ε hε hya hyb

/-! ## 6. Monotone functions of jumps -/

/-- Nondecreasing. -/
def Mono {α : Type} (F : OField α) (l : List (α × List α)) : Prop :=
  ∀ u v, F.le u v → F.le (evalJ F l u) (evalJ F l v)

/-- The distribution function is nondecreasing. -/
theorem cdf_mono {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (a : α) (ha : F.le F.zero a)
    (bJ : List (α × List α)) (hlen : All (fun j => j.2.length ≤ D + 2) (cdfJ F a bJ))
    (hpos : ∀ y, F.le F.zero (evalJ F bJ y)) : Mono F (cdfJ F a bJ) := fun u v huv =>
  jump_mono F D Q (cdfJ F a bJ) (ptsJ (cdfJ F a bJ)) hlen (all_mem_pts _) (ptsJ (cdfJ F a bJ)) u v huv
    (All_mono (fun _ hb _ _ => hb) _ (all_mem_self _))
    ⟨fun _ _ => by
        show F.le F.zero (F.add a (F.mul F.zero F.zero))
        rw [F.mul_zero, F.add_zero]
        exact ha,
      all_antiJ F bJ (all_intro (fun j _ _ => by
        show F.le F.zero (evalK F.toCRing F.zero (antiK F j.2))
        rw [eval_antiK_zero]
        exact F.le_refl _) bJ)⟩
    (fun s _ _ _ => by
      have e : evalJ F (derJ F (cdfJ F a bJ)) s = evalJ F bJ s := by
        show F.add (gate F (F.leB F.zero s) F.zero) (evalJ F (derJ F (antiJ F bJ)) s) = evalJ F bJ s
        rw [derJ_antiJ, gate_zero, F.zero_add]
      rw [e]
      exact hpos s)

/-- The difference `Ψ(y) - Ψ(y - η)` of a nondecreasing function is nonnegative. -/
theorem diff_nonneg {α : Type} (F : OField α) (η : α) (hη : F.le F.zero η) (l : List (α × List α))
    (hm : Mono F l) (y : α) : F.le F.zero (evalJ F (diffJ F η l) y) := by
  have t : F.le (F.add y (F.neg η)) y := by
    have t1 := neg_le_neg F.toOrderedRing hη
    rw [neg_zero] at t1
    have t2 := F.add_le_add_left y t1
    rw [F.add_zero] at t2
    exact t2
  rw [evalJ_diffJ]
  exact F.nonneg_sub_of_le (hm _ _ t)

theorem len_diff_anti {α : Type} (F : OField α) (η : α) (n : Nat) (l : List (α × List α))
    (hlen : All (fun j => j.2.length ≤ n) l) :
    All (fun j => j.2.length ≤ n + 1) (antiJ F (diffJ F η l)) :=
  all_antiJ F _ (All_app _ _
    (All_mono (fun j hj => Nat.le_trans (Nat.le_of_eq (len_antiK F j.2)) (Nat.succ_le_succ hj)) l hlen)
    (all_negJ F _ (all_shiftJ F (F.neg η) l (All_mono (fun j hj =>
      Nat.le_trans (Nat.le_of_eq (len_antiK F (negK F.toCRing j.2)))
        (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq (len_negK F.toCRing j.2)) hj))) l hlen))))

/-- The antiderivative of `Ψ(y) - Ψ(y - η)` for a nondecreasing `Ψ` is nondecreasing. -/
theorem anti_diff_mono {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (η : α) (hη : F.le F.zero η)
    (l : List (α × List α)) (hlen : All (fun j => j.2.length ≤ D + 1) l) (hm : Mono F l) :
    Mono F (antiJ F (diffJ F η l)) := fun u v huv =>
  jump_mono F D Q (antiJ F (diffJ F η l)) (ptsJ (antiJ F (diffJ F η l)))
    (len_diff_anti F η (D + 1) l hlen) (all_mem_pts _) (ptsJ (antiJ F (diffJ F η l))) u v huv
    (All_mono (fun _ hb _ _ => hb) _ (all_mem_self _))
    (all_antiJ F _ (all_intro (fun j _ _ => by
      show F.le F.zero (evalK F.toCRing F.zero (antiK F j.2))
      rw [eval_antiK_zero]
      exact F.le_refl _) _))
    (fun s _ _ _ => by
      rw [derJ_antiJ]
      exact diff_nonneg F η hη l hm s)

/-! ## 7. The tent average -/

/-- The jumps of `g(y) = ∫_(y-η)^y (Ψ(s) - Ψ(s - η)) ds`. -/
noncomputable def tentJ {α : Type} (F : OField α) (η : α) (l : List (α × List α)) :
    List (α × List α) :=
  diffJ F η (antiJ F (diffJ F η l))

/-- If the second differences of the pair function of `Ψ` with step `η` are at least `κ η^2` on
    `[lo, hi]`, then minus the pair function of `g` is at least `κ η^4` on `[lo + 2 η, hi - 2 η]`. -/
theorem tent_curv {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (l : List (α × List α))
    (n : Nat) (hn : (n + 1) + (n + 1) + 1 ≤ D + 2) (hl : All (fun j => j.2.length ≤ n) l)
    (η κ lo hi : α) (hη : F.le F.zero η)
    (hin : ∀ r, F.le lo (F.sub r η) → F.le (F.add r η) hi →
      F.le (F.add (F.add (evalJ F (pairJ F l l) r) (evalJ F (pairJ F l l) r)) (F.mul κ (F.mul η η)))
        (F.add (evalJ F (pairJ F l l) (F.add r η)) (evalJ F (pairJ F l l) (F.sub r η))))
    (y : α) (hya : F.le (F.add lo η) (F.sub y η)) (hyb : F.le (F.add y η) (F.sub hi η)) :
    F.le (F.mul (F.mul κ (F.mul η η)) (F.mul η η))
      (F.neg (evalJ F (pairJ F (tentJ F η l) (tentJ F η l)) y)) := by
  have hg := len_diff_anti F η n l hl
  have sd := second_diff_strong F D Q
    (Nat.le_trans (three_le n) hn)
    (pairJ F (antiJ F (diffJ F η l)) (antiJ F (diffJ F η l)))
    (ptsJ (pairJ F (antiJ F (diffJ F η l)) (antiJ F (diffJ F η l))))
    (F.add lo η) (F.sub hi η)
    (pair_len F (n + 1) (n + 1) (D + 2) hn _ _ hg hg) (all_mem_pts _)
    (pair_cont F (F.add lo η) (F.sub hi η) _ _)
    (all_pairJ F _ _ (all_antiJ F _ (all_intro (fun x => all_intro (fun b _ _ => by
      show F.le F.zero (evalK F.toCRing F.zero (derivK F.toOrderedRing (kerK F (antiK F x.2) b.2)))
      rw [deriv_kerK_zero_left]
      exact F.le_refl _) (antiJ F (diffJ F η l))) (diffJ F η l))))
    (F.mul κ (F.mul η η))
    (fun r r1 r2 _ => by
      have a1 : F.le lo (F.sub r η) := by
        have t := le_sub_right F η (lt_le F r1)
        have e : F.sub (F.add lo η) η = lo := (Core.RingNF.ring_eq F.toCRing [lo, η] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
        rw [e] at t
        exact t
      have a2 : F.le (F.add r η) hi := by
        have t := le_add_right F η (lt_le F r2)
        rw [F.sub_add_cancel] at t
        exact t
      rw [pair_anti, pair_diff]
      exact diff_ge F _ _ _ (hin r a1 a2))
    y η hη hya hyb
  show F.le (F.mul (F.mul κ (F.mul η η)) (F.mul η η))
    (F.neg (evalJ F (pairJ F (diffJ F η (antiJ F (diffJ F η l))) (diffJ F η (antiJ F (diffJ F η l)))) y))
  rw [pair_diff]
  exact diff_ge F _ _ _ sd

/-! ## 8. The measure, the function and the theorem -/

/-- A measure `a δ_0 + b(x) dx` on `[0, N]`, the density `b` given by its jumps, whose
    autocorrelation is at least `κ` on `(0, N)` outside the finite list `BP`. -/
structure Meas {α : Type} (F : OField α) (D : Nat) where
  a : α
  N : α
  κ : α
  mb : α
  d : Nat
  bJ : List (α × List α)
  BP : List α
  hd : (d + 2) + (d + 2) ≤ D + 1
  ha : F.le F.zero a
  hN : Lt F F.zero N
  bnd : Bnd F F.zero N d bJ
  tot : ∀ y, sumJ F bJ y = F.zero
  mass : ∀ y, sumJ F (antiJ F bJ) y = mb
  pos : ∀ y, F.le F.zero (evalJ F bJ y)
  low : ∀ T, Lt F F.zero T → Lt F T N → All (fun x => T = x → False) BP →
    F.le κ (F.add (integ F (mulPW F (fwd (F.add (F.add N N) N) bJ)
      (shiftPW F T (fwd (F.add (F.add N N) N) bJ)))) (F.mul a (evalJ F bJ T)))

/-- The jumps of the tent average `g` of the measure `a δ_0 + b(x) dx`. -/
noncomputable def tentG {α : Type} (F : OField α) (a η : α) (bJ : List (α × List α)) :
    List (α × List α) :=
  tentJ F η (cdfJ F a bJ)

/-- The jumps of `f(x) = g(ρ x)`, `ρ = N - 2 η`. -/
noncomputable def dilG {α : Type} (F : OField α) (a N η : α) (bJ : List (α × List α)) :
    List (α × List α) :=
  dilJ F (F.sub N (F.add η η)) (tentG F a η bJ)

/-- A point beyond all jumps of `f` and of its translates by `t` in `[0, 1]`. -/
noncomputable def farG {α : Type} (F : OField α) (N η : α) : α :=
  F.add (F.mul (F.inv (F.sub N (F.add η η))) (F.add (F.add N η) η)) (F.add F.one F.one)

/-- The function `f` as a list of pieces: each jump `(σ, P)` of `f` is the piece `P(x - σ)` on
    `σ ≤ x < farG`. -/
noncomputable def tentFn {α : Type} (F : OField α) (a N η : α) (bJ : List (α × List α)) :
    List (Bump α) :=
  fwd (farG F N η) (dilG F a N η bJ)

theorem le_d {α : Type} (F : OField α) (D : Nat) (M : Meas F D) : M.d + 2 ≤ D + 1 :=
  Nat.le_trans (Nat.le_add_left (M.d + 2) (M.d + 2)) M.hd

theorem cdf_len {α : Type} (F : OField α) (D : Nat) (M : Meas F D) :
    All (fun j => j.2.length ≤ M.d + 1) (cdfJ F M.a M.bJ) :=
  bnd_len F F.zero M.N (M.d + 1) (M.d + 1) (Nat.le_refl _) _
    (bnd_cdf F M.a M.N (lt_le F M.hN) M.d M.bJ M.bnd)

theorem tent_bnd {α : Type} (F : OField α) (D : Nat) (M : Meas F D) (η : α) (hη : F.le F.zero η) :
    Bnd F F.zero (F.add (F.add M.N η) η) (M.d + 2) (tentG F M.a η M.bJ) :=
  bnd_diff F F.zero (F.add M.N η) η hη (M.d + 2) _
    (bnd_anti F F.zero (F.add M.N η) (M.d + 1) _
      (bnd_diff F F.zero M.N η hη (M.d + 1) _ (bnd_cdf F M.a M.N (lt_le F M.hN) M.d M.bJ M.bnd)))

/-- The jumps of the distribution function add up to the total mass. -/
theorem cdf_total {α : Type} (F : OField α) (D : Nat) (M : Meas F D) (y : α) :
    sumJ F (cdfJ F M.a M.bJ) y = F.add M.a M.mb := by
  show F.add (F.add M.a (F.mul (F.sub y F.zero) F.zero)) (sumJ F (antiJ F M.bJ) y) = F.add M.a M.mb
  rw [M.mass, F.mul_zero, F.add_zero]

/-- The jumps of the inner antiderivative add up to `η` times the mass. -/
theorem inner_total {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η y : α) :
    sumJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) y = F.mul η (F.add M.a M.mb) :=
  sumJ_const_diff F D Q (cdfJ F M.a M.bJ)
    (All_mono (fun _ hj => Nat.le_trans hj (Nat.le_trans (Nat.le_succ _) (le_d F D M))) _
      (cdf_len F D M))
    (F.add M.a M.mb) η (cdf_total F D M) y

/-- The jumps of the tent average add up to zero. -/
theorem tent_total {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η y : α) :
    sumJ F (tentG F M.a η M.bJ) y = F.zero := by
  show sumJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))) y = F.zero
  rw [sumJ_diffJ, inner_total F D Q M η, inner_total F D Q M η]
  exact F.sub_self _

/-- Continuity: every jump polynomial of `f` vanishes at its breakpoint, and the jumps add up
    to zero. -/
theorem tent_cont {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hρ : Lt F F.zero (F.sub M.N (F.add η η))) :
    All (fun j => evalK F.toCRing F.zero j.2 = F.zero) (dilG F M.a M.N η M.bJ) ∧
      ∀ y, sumJ F (dilG F M.a M.N η M.bJ) y = F.zero := by
  have z0 : ∀ p : List α, evalK F.toCRing F.zero
      (compAff F.toCRing F.zero (F.sub M.N (F.add η η)) (antiK F p)) = F.zero := fun p => by
    have e : F.add F.zero (F.mul (F.sub M.N (F.add η η)) F.zero) = F.zero :=
      (Core.RingNF.ring_eq F.toCRing [F.sub M.N (F.add η η)] (E.a E.z (E.m (E.v 0) E.z)) E.z (by decide +kernel))
    rw [eval_compAff, e, eval_antiK_zero]
  have z1 : ∀ p : List α, evalK F.toCRing F.zero
      (compAff F.toCRing F.zero (F.sub M.N (F.add η η)) (negK F.toCRing (antiK F p))) = F.zero :=
    fun p => by
      have e : F.add F.zero (F.mul (F.sub M.N (F.add η η)) F.zero) = F.zero :=
        (Core.RingNF.ring_eq F.toCRing [F.sub M.N (F.add η η)] (E.a E.z (E.m (E.v 0) E.z)) E.z (by decide +kernel))
      rw [eval_compAff, e, eval_negK, eval_antiK_zero, neg_zero]
  refine ⟨all_dilJ F _ _ (All_app _ _ (all_antiJ F _ (all_intro (fun (j : α × List α) => z0 j.2) _))
    (all_negJ F _ (all_shiftJ F (F.neg η) _ (all_antiJ F _ (all_intro (fun (j : α × List α) => z1 j.2) _))))), ?_⟩
  intro y
  show sumJ F (dilJ F (F.sub M.N (F.add η η)) (tentG F M.a η M.bJ)) y = F.zero
  rw [sumJ_dilJ F _ hρ, tent_total F D Q M η]

/-- A point at most `hi` and its translates by `t` in `[0, 1]` stay before `hi + 2`. -/
theorem far_unit {α : Type} (F : OField α) (lo hi t : α) (n : Nat) (ht0 : F.le F.zero t)
    (ht1 : F.le t F.one) : ∀ l : List (α × List α), Bnd F lo hi n l →
      All (fun j => Lt F (F.sub j.1 t) (minF F (F.add hi (F.add F.one F.one))
          (F.sub (F.add hi (F.add F.one F.one)) t)) ∧ j.2.length ≤ n) l ∧
        All (fun i => Lt F i.1 (minF F (F.add hi (F.add F.one F.one))
          (F.sub (F.add hi (F.add F.one F.one)) t)) ∧ i.2.length ≤ n) l
  | [], _ => ⟨True.intro, True.intro⟩
  | j :: js, h => by
    have ih := far_unit F lo hi t n ht0 ht1 js h.2
    have p2 : Lt F F.zero (F.add F.one F.one) := add_pos_nonneg F (lt01 F) (f01 F)
    have pa : Lt F j.1 (F.add hi (F.add F.one F.one)) :=
      lt_of_le_of_lt F h.1.2.1 (lt_add_pos F hi p2)
    have pb : Lt F (F.sub j.1 t) (F.sub (F.add hi (F.add F.one F.one)) t) := lt_sub_right F t pa
    have pc : Lt F j.1 (F.sub (F.add hi (F.add F.one F.one)) t) := lt_of_sub_pos F (by
      have e : F.sub (F.sub (F.add hi (F.add F.one F.one)) t) j.1 =
          F.add (F.add F.one (F.sub F.one t)) (F.sub hi j.1) :=
        (Core.RingNF.ring_eq F.toCRing [hi, t, j.1] (E.s (E.s (E.a (E.v 0) (E.a E.o E.o)) (E.v 1)) (E.v 2)) (E.a (E.a E.o (E.s E.o (E.v 1))) (E.s (E.v 0) (E.v 2))) (by decide +kernel))
      rw [e]
      exact add_pos_nonneg F (add_pos_nonneg F (lt01 F) (F.nonneg_sub_of_le ht1))
        (F.nonneg_sub_of_le h.1.2.1))
    have pd : Lt F (F.sub j.1 t) (F.add hi (F.add F.one F.one)) := lt_of_sub_pos F (by
      have e : F.sub (F.add hi (F.add F.one F.one)) (F.sub j.1 t) =
          F.add (F.add (F.add F.one F.one) t) (F.sub hi j.1) :=
        (Core.RingNF.ring_eq F.toCRing [hi, t, j.1] (E.s (E.a (E.v 0) (E.a E.o E.o)) (E.s (E.v 2) (E.v 1))) (E.a (E.a (E.a E.o E.o) (E.v 1)) (E.s (E.v 0) (E.v 2))) (by decide +kernel))
      rw [e]
      exact add_pos_nonneg F (add_pos_nonneg F p2 ht0) (F.nonneg_sub_of_le h.1.2.1))
    exact ⟨⟨⟨minF_lt F pd pb, h.1.2.2⟩, ih.1⟩, ⟨⟨minF_lt F pa pc, h.1.2.2⟩, ih.2⟩⟩

/-- The tent average is nonnegative. -/
theorem tent_nonneg {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) (y : α) : F.le F.zero (evalJ F (tentG F M.a η M.bJ) y) :=
  diff_nonneg F η hη _
    (anti_diff_mono F D Q η hη (cdfJ F M.a M.bJ)
      (All_mono (fun _ hj => Nat.le_trans hj (Nat.le_trans (Nat.le_succ _) (le_d F D M))) _
        (cdf_len F D M))
      (cdf_mono F D Q M.a M.ha M.bJ
        (All_mono (fun _ hj => Nat.le_trans hj
          (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (le_d F D M) (Nat.le_succ _)))) _
          (cdf_len F D M))
        M.pos)) y

/-- Minus the pair function of the tent average is at least `κ η^4` on `[-ρ, 0]`. -/
theorem tent_low {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) (y : α) (hya : F.le (F.add (F.neg M.N) η) (F.sub y η))
    (hyb : F.le (F.add y η) (F.sub M.N η)) :
    F.le (F.mul (F.mul M.κ (F.mul η η)) (F.mul η η))
      (F.neg (evalJ F (pairJ F (tentG F M.a η M.bJ) (tentG F M.a η M.bJ)) y)) :=
  tent_curv F D Q (cdfJ F M.a M.bJ) (M.d + 1) (Nat.succ_le_succ M.hd) (cdf_len F D M) η M.κ
    (F.neg M.N) M.N hη
    (fun r a1 a2 => cdf_convex F D Q M.a M.N M.κ M.d M.bJ M.BP
      (Nat.le_trans (Nat.add_le_add (Nat.le_add_right M.d 2) (Nat.le_add_right M.d 2)) M.hd)
      (Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.le_succ (M.d + 1)) (Nat.le_succ (M.d + 1))))
        (Nat.succ_le_succ M.hd))
      M.ha M.hN M.bnd M.tot M.low r η hη a1 a2)
    y hya hyb

/-- The theorem of the module. For `η > 0` with `ρ = N - 2 η > 0` the function `f(x) = g(ρ x)`
    is nonnegative, its integral is `η^2 (a + ∫ b) / ρ`, and its autocorrelation at every `t` of
    `[0, 1]` is at least `κ η^4 / ρ`. -/
theorem mollified {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) (hρ : Lt F F.zero (F.sub M.N (F.add η η))) :
    (∀ x, F.le F.zero (evalPW F (tentFn F M.a M.N η M.bJ) x)) ∧
      integ F (tentFn F M.a M.N η M.bJ) =
        F.mul (F.inv (F.sub M.N (F.add η η))) (F.mul η (F.mul η (F.add M.a M.mb))) ∧
      ∀ t, F.le F.zero t → F.le t F.one →
        F.le (F.mul (F.inv (F.sub M.N (F.add η η))) (F.mul (F.mul M.κ (F.mul η η)) (F.mul η η)))
          (integ F (mulPW F (tentFn F M.a M.N η M.bJ) (shiftPW F t (tentFn F M.a M.N η M.bJ)))) := by
  have hb := tent_bnd F D M η hη
  have hbd := bnd_dil F (F.sub M.N (F.add η η)) hρ F.zero (F.add (F.add M.N η) η) (M.d + 2) _ hb
  have hlen := bnd_len F F.zero (F.add (F.add M.N η) η) (M.d + 2) (M.d + 2) (Nat.le_refl _) _ hb
  have p2 : Lt F F.zero (F.add F.one F.one) := add_pos_nonneg F (lt01 F) (f01 F)
  refine ⟨fun x => ?_, ?_, fun t ht0 ht1 => ?_⟩
  · exact Or.elim (le_or_lt F (farG F M.N η) x)
      (fun hle => by
        show F.le F.zero (evalPW F (fwd (farG F M.N η) (dilG F M.a M.N η M.bJ)) x)
        rw [evalPW_far F _ x hle]
        exact F.le_refl _)
      (fun hlt => by
        show F.le F.zero (evalPW F (fwd (farG F M.N η) (dilG F M.a M.N η M.bJ)) x)
        rw [evalPW_fwd F _ x hlt]
        show F.le F.zero (evalJ F (dilJ F (F.sub M.N (F.add η η)) (tentG F M.a η M.bJ)) x)
        rw [evalJ_dilJ F _ hρ]
        exact tent_nonneg F D Q M η hη _)
  · show integ F (fwd (farG F M.N η) (dilJ F (F.sub M.N (F.add η η)) (tentG F M.a η M.bJ))) = _
    rw [integ_fwd F (farG F M.N η) _
        (All_mono (fun j hj => lt_of_le_of_lt F hj.2.1 (lt_add_pos F _ p2)) _ hbd),
      sumJ_anti_dil F D Q _ hρ _ _
        (All_mono (fun _ hj => Nat.le_trans hj (le_d F D M)) _ hlen)]
    show F.mul (F.inv (F.sub M.N (F.add η η)))
        (sumJ F (antiJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))))
          (F.mul (F.sub M.N (F.add η η)) (farG F M.N η))) = _
    rw [sumJ_const_diff F D Q (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))
      (All_mono (fun _ hj => Nat.le_trans hj (le_d F D M)) _
        (len_diff_anti F η (M.d + 1) _ (cdf_len F D M)))
      (F.mul η (F.add M.a M.mb)) η (inner_total F D Q M η)]
  · have fu := far_unit F (F.mul (F.inv (F.sub M.N (F.add η η))) F.zero)
      (F.mul (F.inv (F.sub M.N (F.add η η))) (F.add (F.add M.N η) η)) t (M.d + 2) ht0 ht1 _ hbd
    have nt0 : F.le (F.neg t) F.zero := by
      have t1 := neg_le_neg F.toOrderedRing ht0
      rw [neg_zero] at t1
      exact t1
    have lowv := tent_low F D Q M η hη (F.mul (F.sub M.N (F.add η η)) (F.neg t))
      (by
        have t1 := le_sub_right F η (mul_le_mul_left F.toOrderedRing (lt_le F hρ)
          (neg_le_neg F.toOrderedRing ht1))
        have e : F.sub (F.mul (F.sub M.N (F.add η η)) (F.neg F.one)) η = F.add (F.neg M.N) η :=
          (Core.RingNF.ring_eq F.toCRing [M.N, η] (E.s (E.m (E.s (E.v 0) (E.a (E.v 1) (E.v 1))) (E.g E.o)) (E.v 1)) (E.a (E.g (E.v 0)) (E.v 1)) (by decide +kernel))
        rw [e] at t1
        exact t1)
      (by
        have t1 := le_add_right F η (mul_le_mul_left F.toOrderedRing (lt_le F hρ) nt0)
        have e : F.sub (F.sub M.N η) (F.add (F.mul (F.sub M.N (F.add η η)) F.zero) η) =
            F.sub M.N (F.add η η) :=
          (Core.RingNF.ring_eq F.toCRing [M.N, η] (E.s (E.s (E.v 0) (E.v 1)) (E.a (E.m (E.s (E.v 0) (E.a (E.v 1) (E.v 1))) E.z) (E.v 1))) (E.s (E.v 0) (E.a (E.v 1) (E.v 1))) (by decide +kernel))
        exact F.le_trans t1 (le_of_sub_nonneg F.toOrderedRing (by
          rw [e]
          exact lt_le F hρ)))
    have sc := mul_le_mul_left F.toOrderedRing (inv_nonneg F hρ) lowv
    show F.le _ (integ F (mulPW F (fwd (farG F M.N η) (dilG F M.a M.N η M.bJ))
      (shiftPW F t (fwd (farG F M.N η) (dilG F M.a M.N η M.bJ)))))
    rw [corr_pair F D Q (farG F M.N η) t (M.d + 2) (M.d + 2) M.hd (dilG F M.a M.N η M.bJ) fu.1
        (tent_cont F D Q M η hρ).2 (dilG F M.a M.N η M.bJ) fu.2]
    show F.le _ (F.neg (evalJ F (pairJ F (dilJ F (F.sub M.N (F.add η η)) (tentG F M.a η M.bJ))
      (dilJ F (F.sub M.N (F.add η η)) (tentG F M.a η M.bJ))) (F.neg t)))
    rw [pair_dil F D Q _ hρ (M.d + 2) (M.d + 2) M.hd (F.neg t) _ _ hlen hlen, ← F.mul_neg]
    exact sc

/-! ## 9. Bounds and continuity -/

/-- The jumps of `y ↦ m (y - u) - Ψ(y)` from `u` on. -/
def slopeJ {α : Type} (F : OField α) (m u : α) (l : List (α × List α)) : List (α × List α) :=
  (u, [F.zero, m]) :: negJ F l

theorem slope_eval {α : Type} (F : OField α) (m u y : α) (h : F.le u y) (l : List (α × List α)) :
    evalJ F (slopeJ F m u l) y = F.sub (F.mul m (F.sub y u)) (evalJ F l y) := by
  show F.add (gate F (F.leB u y) (F.add F.zero (F.mul (F.sub y u) (F.add m (F.mul (F.sub y u) F.zero)))))
    (evalJ F (negJ F l) y) = _
  rw [F.le_leB u y h, gate_true, evalJ_negJ]
  exact (Core.RingNF.ring_eq F.toCRing [F.sub y u, m, evalJ F l y] (E.a (E.a E.z (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 0) E.z)))) (E.g (E.v 2))) (E.s (E.m (E.v 1) (E.v 0)) (E.v 2)) (by decide +kernel))

theorem slope_der {α : Type} (F : OField α) (m u s : α) (h : Lt F u s) (l : List (α × List α)) :
    evalJ F (derJ F (slopeJ F m u l)) s = F.sub m (evalJ F (derJ F l) s) := by
  show F.add (gate F (F.leB u s) (F.add (F.mul (natCast F.toOrderedRing 1) m) (F.mul (F.sub s u) F.zero)))
    (evalJ F (derJ F (negJ F l)) s) = _
  rw [F.le_leB u s (lt_le F h), gate_true, derJ_negJ, evalJ_negJ]
  exact (Core.RingNF.ring_eq F.toCRing [m, F.sub s u, evalJ F (derJ F l) s] (E.a (E.a (E.m (E.a E.z E.o) (E.v 0)) (E.m (E.v 1) E.z)) (E.g (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))

/-- A function of jumps without jumps whose derivative is at most `m` grows at most with
    slope `m`. -/
theorem lip_of_deriv {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (l : List (α × List α))
    (hlen : All (fun j => j.2.length ≤ D + 2) l)
    (hc : All (fun j => evalK F.toCRing F.zero j.2 = F.zero) l) (m : α)
    (hd : ∀ s, F.le (evalJ F (derJ F l) s) m) (u v : α) (huv : F.le u v) :
    F.le (evalJ F l v) (F.add (evalJ F l u) (F.mul m (F.sub v u))) := by
  have jm := jump_mono F D Q (slopeJ F m u l) (ptsJ (slopeJ F m u l))
    ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le D)),
      all_negJ F l (All_mono (fun j hj => Nat.le_trans (Nat.le_of_eq (len_negK F.toCRing j.2)) hj) l hlen)⟩
    (all_mem_pts _) (ptsJ (slopeJ F m u l)) u v huv
    (All_mono (fun _ hb _ _ => hb) _ (all_mem_self _))
    ⟨fun h _ => False.elim (lt_irrefl F u h),
      all_negJ F l (All_mono (fun j hj _ _ => by
        show F.le F.zero (evalK F.toCRing F.zero (negK F.toCRing j.2))
        rw [eval_negK, hj, neg_zero]
        exact F.le_refl _) l hc)⟩
    (fun s hs _ _ => by
      rw [slope_der F m u s hs l]
      exact F.nonneg_sub_of_le (hd s))
  rw [slope_eval F m u u (F.le_refl u) l, slope_eval F m u v huv l] at jm
  have t := add_le_add F.toOrderedRing jm (F.le_refl (F.add (evalJ F l u) (evalJ F l v)))
  have e1 : F.add (F.sub (F.mul m (F.sub u u)) (evalJ F l u)) (F.add (evalJ F l u) (evalJ F l v)) =
      evalJ F l v :=
    (Core.RingNF.ring_eq F.toCRing [m, u, evalJ F l u, evalJ F l v] (E.a (E.s (E.m (E.v 0) (E.s (E.v 1) (E.v 1))) (E.v 2)) (E.a (E.v 2) (E.v 3))) (E.v 3) (by decide +kernel))
  have e2 : F.add (F.sub (F.mul m (F.sub v u)) (evalJ F l v)) (F.add (evalJ F l u) (evalJ F l v)) =
      F.add (evalJ F l u) (F.mul m (F.sub v u)) :=
    (Core.RingNF.ring_eq F.toCRing [F.mul m (F.sub v u), evalJ F l u, evalJ F l v] (E.a (E.s (E.v 0) (E.v 2)) (E.a (E.v 1) (E.v 2))) (E.a (E.v 1) (E.v 0)) (by decide +kernel))
  rw [e1, e2] at t
  exact t

/-- The distribution function stays between `0` and the total mass. -/
theorem cdf_range {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (y : α) :
    F.le F.zero (evalJ F (cdfJ F M.a M.bJ) y) ∧
      F.le (evalJ F (cdfJ F M.a M.bJ) y) (F.add M.a M.mb) := by
  have hb := bnd_cdf F M.a M.N (lt_le F M.hN) M.d M.bJ M.bnd
  have mono := cdf_mono F D Q M.a M.ha M.bJ
    (All_mono (fun _ hj => Nat.le_trans hj
      (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (le_d F D M) (Nat.le_succ _)))) _ (cdf_len F D M))
    M.pos
  have n1 : Lt F (F.neg F.one) F.zero := by
    have t := lt_neg_of F (lt01 F)
    rw [neg_zero] at t
    exact t
  have z : evalJ F (cdfJ F M.a M.bJ) (F.neg F.one) = F.zero :=
    evalJ_none F _ _ (All_mono (fun j hj => lt_of_lt_of_le F n1 hj.1) _ hb)
  have top : evalJ F (cdfJ F M.a M.bJ) M.N = F.add M.a M.mb :=
    (evalJ_all F M.N _ (All_mono (fun j hj => hj.2.1) _ hb)).trans (cdf_total F D M M.N)
  refine ⟨?_, ?_⟩
  · exact Or.elim (le_or_lt F F.zero y)
      (fun h0 => by
        have t := mono (F.neg F.one) y (F.le_trans (lt_le F n1) h0)
        rw [z] at t
        exact t)
      (fun h0 => by
        rw [evalJ_none F y _ (All_mono (fun j hj => lt_of_lt_of_le F h0 hj.1) _ hb)]
        exact F.le_refl _)
  · exact Or.elim (le_or_lt F y M.N)
      (fun h1 => by
        have t := mono y M.N h1
        rw [top] at t
        exact t)
      (fun h1 => by
        rw [evalJ_all F y _ (All_mono (fun j hj => F.le_trans hj.2.1 (lt_le F h1)) _ hb),
          cdf_total F D M y]
        exact F.le_refl _)

/-- `H(s) - H(s - η)` is at most the total mass. -/
theorem inner_le {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η s : α) :
    F.le (evalJ F (diffJ F η (cdfJ F M.a M.bJ)) s) (F.add M.a M.mb) := by
  have r1 := (cdf_range F D Q M s).2
  have r2 := neg_le_neg F.toOrderedRing (cdf_range F D Q M (F.add s (F.neg η))).1
  have t := add_le_add F.toOrderedRing r1 r2
  rw [neg_zero, F.add_zero] at t
  rw [evalJ_diffJ]
  exact t

/-- The inner antiderivative `G` is nondecreasing and grows at most with slope the total mass. -/
theorem inner_lip {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) (u v : α) (huv : F.le u v) :
    F.le (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u)
        (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) v) ∧
      F.le (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) v)
        (F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u)
          (F.mul (F.add M.a M.mb) (F.sub v u))) :=
  ⟨anti_diff_mono F D Q η hη (cdfJ F M.a M.bJ)
      (All_mono (fun _ hj => Nat.le_trans hj (Nat.le_trans (Nat.le_succ _) (le_d F D M))) _
        (cdf_len F D M))
      (cdf_mono F D Q M.a M.ha M.bJ
        (All_mono (fun _ hj => Nat.le_trans hj
          (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (le_d F D M) (Nat.le_succ _)))) _
          (cdf_len F D M))
        M.pos) u v huv,
    lip_of_deriv F D Q (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))
      (All_mono (fun _ hj => Nat.le_trans hj (Nat.le_trans (le_d F D M) (Nat.le_succ _))) _
        (len_diff_anti F η (M.d + 1) _ (cdf_len F D M)))
      (all_antiJ F _ (all_intro (fun (j : α × List α) => eval_antiK_zero F j.2) _))
      (F.add M.a M.mb)
      (fun s => by
        rw [derJ_antiJ]
        exact inner_le F D Q M η s) u v huv⟩

/-- The tent average is at most `η` times the total mass, and it changes between `u ≤ v` by at
    most the total mass times `v - u`, in both directions. -/
theorem tent_reg {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) :
    (∀ y, F.le (evalJ F (tentG F M.a η M.bJ) y) (F.mul (F.add M.a M.mb) η)) ∧
      ∀ u v, F.le u v →
        F.le (evalJ F (tentG F M.a η M.bJ) v)
            (F.add (evalJ F (tentG F M.a η M.bJ) u) (F.mul (F.add M.a M.mb) (F.sub v u))) ∧
          F.le (evalJ F (tentG F M.a η M.bJ) u)
            (F.add (evalJ F (tentG F M.a η M.bJ) v) (F.mul (F.add M.a M.mb) (F.sub v u))) := by
  have back : ∀ y : α, F.le (F.add y (F.neg η)) y := fun y => by
    have t1 := neg_le_neg F.toOrderedRing hη
    rw [neg_zero] at t1
    have t2 := F.add_le_add_left y t1
    rw [F.add_zero] at t2
    exact t2
  refine ⟨fun y => ?_, fun u v huv => ?_⟩
  · have l := (inner_lip F D Q M η hη (F.add y (F.neg η)) y (back y)).2
    have t := le_sub_right F (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add y (F.neg η))) l
    have e : F.sub (F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add y (F.neg η)))
          (F.mul (F.add M.a M.mb) (F.sub y (F.add y (F.neg η)))))
        (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add y (F.neg η))) =
        F.mul (F.add M.a M.mb) η :=
      (Core.RingNF.ring_eq F.toCRing [evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add y (F.neg η)), F.add M.a M.mb, y, η] (E.s (E.a (E.v 0) (E.m (E.v 1) (E.s (E.v 2) (E.a (E.v 2) (E.g (E.v 3)))))) (E.v 0)) (E.m (E.v 1) (E.v 3)) (by decide +kernel))
    rw [e] at t
    show F.le (evalJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))) y) _
    rw [evalJ_diffJ]
    exact t
  · have huv' : F.le (F.add u (F.neg η)) (F.add v (F.neg η)) := le_add_right F (F.neg η) huv
    have a := inner_lip F D Q M η hη u v huv
    have b := inner_lip F D Q M η hη (F.add u (F.neg η)) (F.add v (F.neg η)) huv'
    have ew : F.sub (F.add v (F.neg η)) (F.add u (F.neg η)) = F.sub v u :=
      (Core.RingNF.ring_eq F.toCRing [v, η, u] (E.s (E.a (E.v 0) (E.g (E.v 1))) (E.a (E.v 2) (E.g (E.v 1)))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
    refine ⟨?_, ?_⟩
    · have t := add_le_add F.toOrderedRing a.2 (neg_le_neg F.toOrderedRing b.1)
      have e : F.add (F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u)
            (F.mul (F.add M.a M.mb) (F.sub v u)))
          (F.neg (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add u (F.neg η)))) =
          F.add (F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u)
            (F.neg (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add u (F.neg η)))))
            (F.mul (F.add M.a M.mb) (F.sub v u)) :=
        (Core.RingNF.ring_eq F.toCRing [evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u, F.mul (F.add M.a M.mb) (F.sub v u), evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add u (F.neg η))] (E.a (E.a (E.v 0) (E.v 1)) (E.g (E.v 2))) (E.a (E.a (E.v 0) (E.g (E.v 2))) (E.v 1)) (by decide +kernel))
      rw [e] at t
      show F.le (evalJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))) v)
        (F.add (evalJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))) u) _)
      rw [evalJ_diffJ, evalJ_diffJ]
      exact t
    · have b2 := b.2
      rw [ew] at b2
      have t := add_le_add F.toOrderedRing a.1 (neg_le_neg F.toOrderedRing b2)
      have t2 := le_add_right F (F.mul (F.add M.a M.mb) (F.sub v u)) t
      have e : F.add (F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u)
            (F.neg (F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add u (F.neg η)))
              (F.mul (F.add M.a M.mb) (F.sub v u)))))
          (F.mul (F.add M.a M.mb) (F.sub v u)) =
          F.add (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u)
            (F.neg (evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add u (F.neg η)))) :=
        (Core.RingNF.ring_eq F.toCRing [evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) u, evalJ F (antiJ F (diffJ F η (cdfJ F M.a M.bJ))) (F.add u (F.neg η)), F.mul (F.add M.a M.mb) (F.sub v u)] (E.a (E.a (E.v 0) (E.g (E.a (E.v 1) (E.v 2)))) (E.v 2)) (E.a (E.v 0) (E.g (E.v 1))) (by decide +kernel))
      rw [e] at t2
      show F.le (evalJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))) u)
        (F.add (evalJ F (diffJ F η (antiJ F (diffJ F η (cdfJ F M.a M.bJ)))) v) _)
      rw [evalJ_diffJ, evalJ_diffJ]
      exact t2

/-- Everywhere, the pieces of `f` have the value of the function of its jumps. -/
theorem fn_jumps {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) (hρ : Lt F F.zero (F.sub M.N (F.add η η))) (x : α) :
    evalPW F (tentFn F M.a M.N η M.bJ) x = evalJ F (dilG F M.a M.N η M.bJ) x := by
  have hbd := bnd_dil F (F.sub M.N (F.add η η)) hρ F.zero (F.add (F.add M.N η) η) (M.d + 2) _
    (tent_bnd F D M η hη)
  have p2 : Lt F F.zero (F.add F.one F.one) := add_pos_nonneg F (lt01 F) (f01 F)
  exact Or.elim (le_or_lt F (farG F M.N η) x)
    (fun hle => by
      show evalPW F (fwd (farG F M.N η) (dilG F M.a M.N η M.bJ)) x = _
      rw [evalPW_far F _ x hle,
        evalJ_all F x (dilG F M.a M.N η M.bJ) (All_mono (fun j hj =>
          F.le_trans hj.2.1 (F.le_trans (lt_le F (lt_add_pos F _ p2)) hle)) _ hbd),
        (tent_cont F D Q M η hρ).2 x])
    (fun hlt => evalPW_fwd F _ x hlt _)

/-- The regularity of `f`: it is at most `η` times the total mass, it changes between `x ≤ y` by
    at most `ρ` times the total mass times `y - x`, and it vanishes before `0` and from `farG`
    on. -/
theorem mollified_reg {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (M : Meas F D) (η : α)
    (hη : F.le F.zero η) (hρ : Lt F F.zero (F.sub M.N (F.add η η))) :
    (∀ x, F.le (evalPW F (tentFn F M.a M.N η M.bJ) x) (F.mul (F.add M.a M.mb) η)) ∧
      (∀ x y, F.le x y →
        F.le (evalPW F (tentFn F M.a M.N η M.bJ) y)
            (F.add (evalPW F (tentFn F M.a M.N η M.bJ) x)
              (F.mul (F.mul (F.add M.a M.mb) (F.sub M.N (F.add η η))) (F.sub y x))) ∧
          F.le (evalPW F (tentFn F M.a M.N η M.bJ) x)
            (F.add (evalPW F (tentFn F M.a M.N η M.bJ) y)
              (F.mul (F.mul (F.add M.a M.mb) (F.sub M.N (F.add η η))) (F.sub y x)))) ∧
      (∀ x, Lt F x F.zero → evalPW F (tentFn F M.a M.N η M.bJ) x = F.zero) ∧
      ∀ x, F.le (farG F M.N η) x → evalPW F (tentFn F M.a M.N η M.bJ) x = F.zero := by
  have tr := tent_reg F D Q M η hη
  have ej : ∀ x : α, evalPW F (tentFn F M.a M.N η M.bJ) x =
      evalJ F (tentG F M.a η M.bJ) (F.mul (F.sub M.N (F.add η η)) x) := fun x =>
    (fn_jumps F D Q M η hη hρ x).trans (evalJ_dilJ F _ hρ x _)
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => evalPW_far F _ x hx _⟩
  · rw [ej x]
    exact tr.1 _
  · have t := tr.2 (F.mul (F.sub M.N (F.add η η)) x) (F.mul (F.sub M.N (F.add η η)) y)
      (mul_le_mul_left F.toOrderedRing (lt_le F hρ) hxy)
    have e : F.mul (F.add M.a M.mb)
        (F.sub (F.mul (F.sub M.N (F.add η η)) y) (F.mul (F.sub M.N (F.add η η)) x)) =
        F.mul (F.mul (F.add M.a M.mb) (F.sub M.N (F.add η η))) (F.sub y x) :=
      (Core.RingNF.ring_eq F.toCRing [F.add M.a M.mb, F.sub M.N (F.add η η), y, x] (E.m (E.v 0) (E.s (E.m (E.v 1) (E.v 2)) (E.m (E.v 1) (E.v 3)))) (E.m (E.m (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (by decide +kernel))
    rw [e] at t
    rw [ej x, ej y]
    exact t
  · have hb := bnd_dil F (F.sub M.N (F.add η η)) hρ F.zero (F.add (F.add M.N η) η) (M.d + 2) _
      (tent_bnd F D M η hη)
    rw [fn_jumps F D Q M η hη hρ x]
    exact evalJ_none F x _ (All_mono (fun j hj => lt_of_lt_of_le F hx (by
      have t := hj.1
      rw [F.mul_zero] at t
      exact t)) _ hb)

end Core.Mollify

-- [trism-project] module Core.Complete

/-!
# Core.Complete — L0 from the tests of a witness to a continuous function

A witness is a measure `μ = a δ_0 + b(x) dx` on the unit interval, written in the units of the
certificate program, with a claimed bound `cnum / cden`. `Tests` lists the evaluations on integers
that the kernel performs for a witness and its leading words. From them alone this module
proves (`complete`), in every ordered field with a quadrature rule exact up to the degree needed:
for every `k > 0` the function `fnOf w k`, the tent average of width `1 / (k + 1)` of `μ`
stretched by `1 - 1 / (k + 1)`, is nonnegative, bounded and Lipschitz continuous (`complete_reg`),
has a positive integral, and

    cnum k (∫ f)^2 ≤ cden (k + 1) ∫ f(x) f(x + t) dx        for every t with 0 ≤ t ≤ 1.

The three bridges are used in this order: the digit program equals the list program
(`Core.AcorrList.kron_bridge`), the lists are the formal integrals (`Core.AcorrInt.pointwise`),
and the tent average passes from the measure to a function (`Core.Mollify.mollified`).
-/

namespace Core.Complete

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.StepConv
open Core.ChebBound
open Core.RingNF
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.Kron
open Core.AcorrList
open Core.JumpCalc
open Core.ChebSem
open Core.PairCalc
open Core.AcorrSem
open Core.AcorrInt
open Core.Dilate
open Core.Mollify
open Core.AcorrCert

/-! ## 1. From tests on integers to statements in the field -/

theorem all_nth {P : List Int → Prop} : ∀ cs : List (List Int), (∀ r, P (nthC cs r)) → All P cs
  | [], _ => True.intro
  | _ :: cs, h => ⟨h 0, all_nth cs (fun r => h (r + 1))⟩

/-- Every breakpoint lies between `0` and `n`. -/
noncomputable def rngB (n : Int) : List Int → Bool
  | [] => true
  | s :: ss => leI (Int.ofNat 0) s && leI s n && rngB n ss

theorem rng_all {α : Type} (F : OField α) (n : Int) : ∀ ss : List Int, rngB n ss = true →
    All (fun s => F.le F.zero (intCast F.toOrderedRing s) ∧
      F.le (intCast F.toOrderedRing s) (intCast F.toOrderedRing n)) ss
  | [], _ => True.intro
  | s :: ss, h => by
    have c := both h
    have c1 := both c.1
    exact ⟨⟨leI_le F (Int.ofNat 0) s c1.1, leI_le F s n c1.2⟩, rng_all F n ss c.2⟩

theorem pos_of_mul_pos {α : Type} (F : OField α) {p x : α} (hp : F.le F.zero p)
    (h : Lt F F.zero (F.mul p x)) : Lt F F.zero x := fun hle => h (by
  have t := mul_le_mul_left F.toOrderedRing hp hle
  rw [F.mul_zero] at t
  exact t)

theorem inv_pos {α : Type} (F : OField α) {u : α} (hu : Lt F F.zero u) : Lt F F.zero (F.inv u) :=
  pos_of_mul_pos F (lt_le F hu) (by
    rw [F.mul_inv u (ne_of_pos F hu)]
    exact lt01 F)

/-- The tests of a witness and its leading words. All are evaluations on integers. -/
structure Tests (D : Nat) (w : Witness) (leads : List Lead) : Prop where
  deg : ((w.deg + 1) + 2) + ((w.deg + 1) + 2) ≤ D + 1
  kron : (chkC w && matchAll (certsC w) leads) = true
  lead : allLeadOk leads = true
  inc : incr (ssOf w) = true
  cls : closeB (ssOf w) (psOf w) = true
  short : allShort (w.deg + 1) (psOf w) = true
  wts : wtsB (2 * w.deg + 1) (2 * w.deg + 1) 0 = true
  mw : mwB (fact (w.deg + 1)) (w.deg + 1) 0 = true
  rng : rngB (pow2 w.qb) (ssOf w) = true
  npos : leI (Int.add (Int.ofNat 0) (Int.ofNat 1)) (pow2 w.qb) = true
  steps : stepsB w (dsOf w) none = true
  plat : platB w = true
  first : eqI (headI (headP (psOf w))) (Int.ofNat 0) = true
  spike : leI (Int.ofNat 0) (Int.mul w.spike (pow2 (w.qb * w.deg + w.qb))) = true
  cden : leI (Int.add (Int.ofNat 0) (Int.ofNat 1)) w.cden = true
  mpos : leI (Int.add (Int.ofNat 0) (Int.ofNat 1)) (mhOf w) = true

/-- Bridge 1 at work: the certificates of the list program are nonnegative polynomials. -/
theorem certs_nn {α : Type} (F : OField α) (D : Nat) (w : Witness) (leads : List Lead)
    (h : Tests D w leads) : All (NN F) (certsOfList w) := by
  have c := both h.kron
  have hm : matchAll (certsOfList w) leads = true := by
    rw [← kron_bridge w c.1, ← certsC_eq w]
    exact c.2
  exact all_nth (certsOfList w) (fun r z hz =>
    matched_nonneg F.toOrderedRing (f01 F) (fLinear F) (certsOfList w) leads h.lead hm r z hz)

theorem base_of {α : Type} (F : OField α) (D : Nat) (w : Witness) (leads : List Lead)
    (h : Tests D w leads) : Base F D w where
  hD := Nat.le_trans (Nat.add_le_add (Nat.le_add_right _ 2) (Nat.le_add_right _ 2)) h.deg
  inc := h.inc
  cls := h.cls
  len := short_all (w.deg + 1) (psOf w) h.short
  wts := h.wts
  rng := rng_all F (pow2 w.qb) (ssOf w) h.rng
  npos := leI_lt F (Int.ofNat 0) (pow2 w.qb) h.npos

/-- The bound of the certificates in the units of the program: `cnum m^2 / (cden N)`. -/
noncomputable def kappa {α : Type} (F : OField α) (w : Witness) : α :=
  F.mul (F.inv (F.mul (intCast F.toOrderedRing w.cden) (NF F w)))
    (F.mul (intCast F.toOrderedRing w.cnum) (F.mul (mHat F w) (mHat F w)))

/-- Bridge 2 at work: the autocorrelation of the measure is at least `kappa` at every point of
    `(0, N)` that is not a difference of breakpoints. -/
theorem low_of {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (leads : List Lead)
    (h : Tests D w leads) (T : α) (h0 : Lt F F.zero T) (hN : Lt F T (NF F w))
    (hx : All (fun x => T = x → False) (mapK (intCast F.toOrderedRing) (dsOf w))) :
    F.le (kappa F w) (F.add (corrB F w T) (F.mul (aHat F w) (evalJ F (bJ F w) T))) := by
  have hb := base_of F D w leads h
  have pw := pointwise F D Q w hb h.steps h.plat (certs_nn F D w leads h) T h0 hN
    (all_mapK (intCast F.toOrderedRing) (dsOf w) hx)
  have pn := phi_norm F w h.mw hb.len T pw
  have hp : Lt F F.zero (F.mul (intCast F.toOrderedRing w.cden) (NF F w)) :=
    mul_pos F (leI_lt F (Int.ofNat 0) w.cden h.cden) hb.npos
  have t := mul_le_mul_left F.toOrderedRing (inv_nonneg F hp) pn
  have e : F.mul (F.inv (F.mul (intCast F.toOrderedRing w.cden) (NF F w)))
      (F.mul (F.mul (intCast F.toOrderedRing w.cden) (NF F w))
        (F.add (corrB F w T) (F.mul (aHat F w) (evalJ F (bJ F w) T)))) =
      F.add (corrB F w T) (F.mul (aHat F w) (evalJ F (bJ F w) T)) := by
    rw [← F.mul_assoc, inv_mul F _ (ne_of_pos F hp), F.one_mul]
  rw [e] at t
  exact t

/-- The measure of a witness that passes the tests. -/
noncomputable def measOf {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness)
    (leads : List Lead) (h : Tests D w leads) : Meas F D where
  a := aHat F w
  N := NF F w
  κ := kappa F w
  mb := pieceMass F (ssOf w) (psOf w)
  d := w.deg + 1
  bJ := bJ F w
  BP := mapK (intCast F.toOrderedRing) (dsOf w)
  hd := h.deg
  ha := leI_le F (Int.ofNat 0) _ h.spike
  hN := (base_of F D w leads h).npos
  bnd := base_bj F D w (base_of F D w leads h)
  tot := dens_zero F w h.cls
  mass := dens_mass F D Q w h.cls
    (All_mono (fun _ hp => Nat.le_trans hp (Nat.le_trans (Nat.le_trans (Nat.le_add_right (w.deg + 1) 2)
      (Nat.le_add_right ((w.deg + 1) + 2) ((w.deg + 1) + 2))) h.deg)) _
      (short_all (w.deg + 1) (psOf w) h.short))
  pos := fun y => by
    rw [dens_seg F w h.inc y]
    exact dens_nonneg F (ssOf w) (psOf w) h.cls h.inc h.first
      (all_append _ _ (certs_nn F D w leads h)).2.2 y
  low := low_of F D Q w leads h

/-! ## 2. The function of a witness -/

/-- Half the width of the tent in the units of the program: `N / (2 (k + 1))`. -/
noncomputable def etaOf {α : Type} (F : OField α) (w : Witness) (k : Nat) : α :=
  F.mul (NF F w) (F.inv (natCast F.toOrderedRing ((k + 1) + (k + 1))))

/-- The function of a witness: the tent average of width `1 / (k + 1)` of its measure, stretched
    by `1 - 1 / (k + 1)`, as a list of polynomial pieces. -/
noncomputable def fnOf {α : Type} (F : OField α) (w : Witness) (k : Nat) : List (Bump α) :=
  tentFn F (aHat F w) (NF F w) (etaOf F w k) (bJ F w)

theorem eta_scale {α : Type} (F : OField α) (N : α) (k : Nat) :
    F.mul (F.add (F.add (natCast F.toOrderedRing k) F.one) (F.add (natCast F.toOrderedRing k) F.one))
      (F.mul N (F.inv (natCast F.toOrderedRing ((k + 1) + (k + 1))))) = N := by
  have e : natCast F.toOrderedRing ((k + 1) + (k + 1)) =
      F.add (F.add (natCast F.toOrderedRing k) F.one) (F.add (natCast F.toOrderedRing k) F.one) :=
    cast_add F.toOrderedRing (k + 1) (k + 1)
  have t : F.mul (natCast F.toOrderedRing ((k + 1) + (k + 1)))
      (F.mul N (F.inv (natCast F.toOrderedRing ((k + 1) + (k + 1))))) =
      F.mul N (F.mul (natCast F.toOrderedRing ((k + 1) + (k + 1)))
        (F.inv (natCast F.toOrderedRing ((k + 1) + (k + 1))))) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing ((k + 1) + (k + 1)), N, F.inv (natCast F.toOrderedRing ((k + 1) + (k + 1)))] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
  rw [← e, t, F.mul_inv (natCast F.toOrderedRing ((k + 1) + (k + 1))) (cast_ne F ((k + 1) + k)),
    F.mul_one]

/-- `(x + 1) (N - 2 η) = x N` when `2 (x + 1) η = N`. -/
theorem rho_scale {α : Type} (F : OField α) (x N η : α)
    (h : F.mul (F.add (F.add x F.one) (F.add x F.one)) η = N) :
    F.mul (F.add x F.one) (F.sub N (F.add η η)) = F.mul x N := by
  have e1 : F.mul (F.add x F.one) (F.sub N (F.add η η)) =
      F.sub (F.mul (F.add x F.one) N) (F.mul (F.add (F.add x F.one) (F.add x F.one)) η) :=
    (Core.RingNF.ring_eq F.toCRing [x, N, η] (E.m (E.a (E.v 0) E.o) (E.s (E.v 1) (E.a (E.v 2) (E.v 2)))) (E.s (E.m (E.a (E.v 0) E.o) (E.v 1)) (E.m (E.a (E.a (E.v 0) E.o) (E.a (E.v 0) E.o)) (E.v 2))) (by decide +kernel))
  rw [e1, h]
  exact (Core.RingNF.ring_eq F.toCRing [x, N] (E.s (E.m (E.a (E.v 0) E.o) (E.v 1)) (E.v 1)) (E.m (E.v 0) (E.v 1)) (by decide +kernel))

/-- The last step: from `κ η^4 / ρ ≤ R` with `κ = cn m^2 / (cd N)`, `I = η^2 m / ρ` and
    `(x + 1) ρ = x N` to `cn x I^2 ≤ cd (x + 1) R`. -/
theorem final_alg {α : Type} (F : OField α) (cn cd x N η m iρ ic ρ R : α)
    (h1 : F.mul (F.add x F.one) ρ = F.mul x N) (h2 : F.mul ρ iρ = F.one)
    (h3 : F.mul (F.mul cd N) ic = F.one) (hN : Lt F F.zero N)
    (hc : F.le F.zero (F.mul N (F.mul cd (F.add x F.one))))
    (hK : F.le (F.mul iρ (F.mul (F.mul (F.mul ic (F.mul cn (F.mul m m))) (F.mul η η)) (F.mul η η)))
      R) :
    F.le (F.mul (F.mul cn x) (F.mul (F.mul iρ (F.mul η (F.mul η m))) (F.mul iρ (F.mul η (F.mul η m)))))
      (F.mul (F.mul cd (F.add x F.one)) R) := by
  have t := mul_le_mul_left F.toOrderedRing hc hK
  have a1 : F.mul N (F.mul (F.mul cn x)
      (F.mul (F.mul iρ (F.mul η (F.mul η m))) (F.mul iρ (F.mul η (F.mul η m))))) =
      F.mul (F.mul x N) (F.mul cn (F.mul (F.mul iρ iρ)
        (F.mul (F.mul η η) (F.mul (F.mul η η) (F.mul m m))))) :=
    (Core.RingNF.ring_eq F.toCRing [cn, x, N, η, m, iρ] (E.m (E.v 2) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.m (E.v 5) (E.m (E.v 3) (E.m (E.v 3) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 3) (E.m (E.v 3) (E.v 4))))))) (E.m (E.m (E.v 1) (E.v 2)) (E.m (E.v 0) (E.m (E.m (E.v 5) (E.v 5)) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.v 4) (E.v 4))))))) (by decide +kernel))
  have a2 : F.mul (F.mul (F.add x F.one) ρ) (F.mul cn (F.mul (F.mul iρ iρ)
        (F.mul (F.mul η η) (F.mul (F.mul η η) (F.mul m m))))) =
      F.mul (F.mul ρ iρ) (F.mul (F.add x F.one) (F.mul cn (F.mul iρ
        (F.mul (F.mul η η) (F.mul (F.mul η η) (F.mul m m)))))) :=
    (Core.RingNF.ring_eq F.toCRing [cn, x, ρ, η, m, iρ] (E.m (E.m (E.a (E.v 1) E.o) (E.v 2)) (E.m (E.v 0) (E.m (E.m (E.v 5) (E.v 5)) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.v 4) (E.v 4))))))) (E.m (E.m (E.v 2) (E.v 5)) (E.m (E.a (E.v 1) E.o) (E.m (E.v 0) (E.m (E.v 5) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.v 4) (E.v 4)))))))) (by decide +kernel))
  have a3 : F.mul (F.mul N (F.mul cd (F.add x F.one)))
      (F.mul iρ (F.mul (F.mul (F.mul ic (F.mul cn (F.mul m m))) (F.mul η η)) (F.mul η η))) =
      F.mul (F.mul (F.mul cd N) ic) (F.mul (F.add x F.one) (F.mul cn (F.mul iρ
        (F.mul (F.mul η η) (F.mul (F.mul η η) (F.mul m m)))))) :=
    (Core.RingNF.ring_eq F.toCRing [cn, x, N, η, m, iρ, ic, cd] (E.m (E.m (E.v 2) (E.m (E.v 7) (E.a (E.v 1) E.o))) (E.m (E.v 5) (E.m (E.m (E.m (E.v 6) (E.m (E.v 0) (E.m (E.v 4) (E.v 4)))) (E.m (E.v 3) (E.v 3))) (E.m (E.v 3) (E.v 3))))) (E.m (E.m (E.m (E.v 7) (E.v 2)) (E.v 6)) (E.m (E.a (E.v 1) E.o) (E.m (E.v 0) (E.m (E.v 5) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.m (E.v 3) (E.v 3)) (E.m (E.v 4) (E.v 4)))))))) (by decide +kernel))
  have eL : F.mul N (F.mul (F.mul cn x)
      (F.mul (F.mul iρ (F.mul η (F.mul η m))) (F.mul iρ (F.mul η (F.mul η m))))) =
      F.mul (F.mul N (F.mul cd (F.add x F.one)))
        (F.mul iρ (F.mul (F.mul (F.mul ic (F.mul cn (F.mul m m))) (F.mul η η)) (F.mul η η))) := by
    rw [a1, ← h1, a2, h2, a3, h3]
  have eR : F.mul (F.mul N (F.mul cd (F.add x F.one))) R =
      F.mul N (F.mul (F.mul cd (F.add x F.one)) R) := F.mul_assoc _ _ _
  rw [← eL, eR] at t
  exact le_of_pos_mul F hN t

/-- For `k > 0`: `η > 0`, `ρ = N - 2 η > 0` and `(k + 1) ρ = k N`. -/
theorem eta_rho {α : Type} (F : OField α) (w : Witness) (hN : Lt F F.zero (NF F w)) (k : Nat)
    (hk : 0 < k) :
    Lt F F.zero (etaOf F w k) ∧
      Lt F F.zero (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k))) ∧
      F.mul (F.add (natCast F.toOrderedRing k) F.one)
          (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k))) =
        F.mul (natCast F.toOrderedRing k) (NF F w) := by
  have he : F.mul
      (F.add (F.add (natCast F.toOrderedRing k) F.one) (F.add (natCast F.toOrderedRing k) F.one))
      (etaOf F w k) = NF F w := eta_scale F (NF F w) k
  have h1 := rho_scale F (natCast F.toOrderedRing k) (NF F w) (etaOf F w k) he
  have x1 : F.le F.zero (F.add (natCast F.toOrderedRing k) F.one) :=
    cast_nonneg F.toOrderedRing (f01 F) (k + 1)
  have x2 : F.le F.zero
      (F.add (F.add (natCast F.toOrderedRing k) F.one) (F.add (natCast F.toOrderedRing k) F.one)) := by
    have t := add_le_add F.toOrderedRing x1 x1
    rw [F.add_zero] at t
    exact t
  exact ⟨pos_of_mul_pos F x2 (by
      rw [he]
      exact hN),
    pos_of_mul_pos F x1 (by
      rw [h1]
      exact mul_pos F (cast_lt F hk) hN), h1⟩

/-! ## 3. The theorem -/

/-- For a witness that passes the tests and every `k > 0`: the function `f = fnOf w k` is
    nonnegative everywhere, its integral is positive, and for every `t` with `0 ≤ t ≤ 1`

        cnum k (∫ f)^2 ≤ cden (k + 1) ∫ f(x) f(x + t) dx,

    that is, `∫ f(x) f(x + t) dx ≥ (1 - 1 / (k + 1)) (cnum / cden) (∫ f)^2`. -/
theorem complete {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness) (leads : List Lead)
    (h : Tests D w leads) (k : Nat) (hk : 0 < k) :
    (∀ x, F.le F.zero (evalPW F (fnOf F w k) x)) ∧
      Lt F F.zero (integ F (fnOf F w k)) ∧
      ∀ t, F.le F.zero t → F.le t F.one →
        F.le (F.mul (F.mul (intCast F.toOrderedRing w.cnum) (natCast F.toOrderedRing k))
            (F.mul (integ F (fnOf F w k)) (integ F (fnOf F w k))))
          (F.mul (F.mul (intCast F.toOrderedRing w.cden) (natCast F.toOrderedRing (k + 1)))
            (integ F (mulPW F (fnOf F w k) (shiftPW F t (fnOf F w k))))) := by
  have hb := base_of F D w leads h
  have hN : Lt F F.zero (NF F w) := hb.npos
  have er := eta_rho F w hN k hk
  have hη := er.1
  have hρ := er.2.1
  have h1 := er.2.2
  have x1 : F.le F.zero (F.add (natCast F.toOrderedRing k) F.one) :=
    cast_nonneg F.toOrderedRing (f01 F) (k + 1)
  have hm : Lt F F.zero (mHat F w) :=
    pos_of_mul_pos F (cast_nonneg F.toOrderedRing (f01 F) (fact (w.deg + 1))) (by
      rw [← mh_cast F w h.mw hb.len]
      exact leI_lt F (Int.ofNat 0) (mhOf w) h.mpos)
  have hcd : Lt F F.zero (intCast F.toOrderedRing w.cden) := leI_lt F (Int.ofNat 0) w.cden h.cden
  have mo := mollified F D Q (measOf F D Q w leads h) (etaOf F w k) (lt_le F hη) hρ
  have eI : integ F (fnOf F w k) =
      F.mul (F.inv (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k))))
        (F.mul (etaOf F w k) (F.mul (etaOf F w k) (mHat F w))) := mo.2.1
  refine ⟨mo.1, ?_, fun t ht0 ht1 => ?_⟩
  · rw [eI]
    exact mul_pos F (inv_pos F hρ) (mul_pos F hη (mul_pos F hη hm))
  · have hK : F.le (F.mul (F.inv (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k))))
          (F.mul (F.mul (F.mul (F.inv (F.mul (intCast F.toOrderedRing w.cden) (NF F w)))
            (F.mul (intCast F.toOrderedRing w.cnum) (F.mul (mHat F w) (mHat F w))))
            (F.mul (etaOf F w k) (etaOf F w k))) (F.mul (etaOf F w k) (etaOf F w k))))
        (integ F (mulPW F (fnOf F w k) (shiftPW F t (fnOf F w k)))) := mo.2.2 t ht0 ht1
    rw [eI]
    exact final_alg F (intCast F.toOrderedRing w.cnum) (intCast F.toOrderedRing w.cden)
      (natCast F.toOrderedRing k) (NF F w) (etaOf F w k) (mHat F w)
      (F.inv (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k))))
      (F.inv (F.mul (intCast F.toOrderedRing w.cden) (NF F w)))
      (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k))) _ h1
      (F.mul_inv _ (ne_of_pos F hρ)) (F.mul_inv _ (ne_of_pos F (mul_pos F hcd hN))) hN
      (F.mul_nonneg (lt_le F hN) (F.mul_nonneg (lt_le F hcd) x1)) hK

/-- The largest value the function can take: `η` times the total mass. -/
noncomputable def topOf {α : Type} (F : OField α) (w : Witness) (k : Nat) : α :=
  F.mul (mHat F w) (etaOf F w k)

/-- A Lipschitz constant of the function: `ρ` times the total mass. -/
noncomputable def lipOf {α : Type} (F : OField α) (w : Witness) (k : Nat) : α :=
  F.mul (mHat F w) (F.sub (NF F w) (F.add (etaOf F w k) (etaOf F w k)))

/-- The function is bounded, Lipschitz continuous and vanishes outside a bounded interval:
    `f ≤ topOf`, between `x ≤ y` it changes by at most `lipOf (y - x)` in both directions, and
    it is zero before `0` and from `farG` on. -/
theorem complete_reg {α : Type} (F : OField α) (D : Nat) (Q : Rule F D) (w : Witness)
    (leads : List Lead) (h : Tests D w leads) (k : Nat) (hk : 0 < k) :
    (∀ x, F.le (evalPW F (fnOf F w k) x) (topOf F w k)) ∧
      (∀ x y, F.le x y →
        F.le (evalPW F (fnOf F w k) y)
            (F.add (evalPW F (fnOf F w k) x) (F.mul (lipOf F w k) (F.sub y x))) ∧
          F.le (evalPW F (fnOf F w k) x)
            (F.add (evalPW F (fnOf F w k) y) (F.mul (lipOf F w k) (F.sub y x)))) ∧
      (∀ x, Lt F x F.zero → evalPW F (fnOf F w k) x = F.zero) ∧
      ∀ x, F.le (farG F (NF F w) (etaOf F w k)) x → evalPW F (fnOf F w k) x = F.zero := by
  have er := eta_rho F w (base_of F D w leads h).npos k hk
  exact mollified_reg F D Q (measOf F D Q w leads h) (etaOf F w k) (lt_le F er.1) er.2.1

end Core.Complete

-- [trism-project] entry BarnardSteinerbergerComplete.lean

/-!
# BarnardSteinerbergerComplete — a continuous nonnegative function whose autocorrelation stays above a bound on all of `[0, 1]`

The constant in question is the least `C` with
`min_(0 ≤ t ≤ 1) ∫ f(x) f(x + t) dx ≤ C (∫ f)^2` for all nonnegative integrable `f`. One function
`f` with `∫ f(x) f(x + t) dx ≥ c (∫ f)^2` for all `t` of `[0, 1]` shows `C ≥ c`.

This file defines one such function, `bsFn`, and proves with no hypothesis left, in every ordered
field `F` whose order is decided by a Boolean test (`Core.PolyK.OField`; the rational and the
real numbers are such fields, they are not constructed here):

* `barnard_steinerberger_complete`: `bsFn` is nonnegative everywhere, its integral is positive,
  and for every `t` with `0 ≤ t ≤ 1`, both ends included,

      lowNum (∫ f)^2 ≤ lowDen ∫ f(x) f(x + t) dx,        lowNum / lowDen = (1 - ε)(c + ε),

  where `c = boundNum / 10^79` and `ε = 10^(-80)`;
* `bound_improves`: `(1 - ε)(c + ε) > c`, and `bound_exceeds_record`:
  `c > 410378195722515456620959705443425185743805 / 10^42`. Hence `C > c`. (`wider_tent_falls_short`: a tent ten
  times wider would not reach `c`.)

The function. `wit` is a measure `μ = a δ_0 + b(x) dx` on `[0, 1]`: a point mass at the origin
and a density `b` that vanishes on `[0, t0)`, is a polynomial of degree at most 32 on each of
18 pieces between the points `m t0 + j` listed in `lat`, starts from zero at `t0` and is constant
on `[1 - t0, 1]`. All its numbers are binary fractions. `bsFn` is a positive multiple of

    f(x) = (μ * T)((1 - ε) x),        T = the tent of width ε (two rectangles of width ε / 2),

written as a list of polynomial pieces (`Core.Piecewise.Bump`) of degree at most 34. It has no
point mass: it is bounded, Lipschitz continuous and zero outside a bounded interval (`regular`).
Integrals are the formal integrals of piecewise polynomials (`Core.Piecewise.integ`: the
antiderivatives of the pieces over their intervals); `integrand` says that the pieces under the
last integral are the function `x ↦ f(x) f(x + t)`.

Nothing in the proofs is special to `wit`: `Core.AcorrList.kron_bridge`, `every_witness_integral`,
`every_witness` and `every_witness_regular` state the three steps for every witness and words
that pass the tests of `Core.Complete.Tests`, and `every_measure`, `every_measure_regular` state
the third step for every measure of the same kind. For `wit` they read:

1. `kronecker_bridge`. The certificate program of `Core.AcorrCert` packs polynomials into single
   integers with digits of 12096 bits. No digit overflows on `wit`: the packed program returns
   exactly the lists of the plain list program `Core.AcorrList.certsOfList`.
2. `integral_bridge` and `density_nonneg`. The lists are statements about integrals: at every `t`
   strictly between `0` and `1` that is not a difference of two breakpoints,
   `cnum m^2 ≤ cden (∫ b(x) b(x + t) dx + a b(t))` with `m = a + ∫ b` and
   `cnum / cden = c + ε`; and `b ≥ 0` everywhere. (Stated in the units of the program, see
   `Core.AcorrSem`: lengths times `2^158`, values times a power of two.)
3. `barnard_steinerberger_complete`. From the measure to the function: the tent average removes
   the point mass and the finitely many exceptional `t`, at the price of the factor `1 - ε`.

What the kernel evaluates: `checked` (the packed program on `wit` together with every comparison
that excludes an overflow, and its 52 lists against the leading words `leads`), `leads_pass`,
the tests on the integers of `wit` collected in `tests` (order and range of the breakpoints,
exact weights, the gaps between the differences of breakpoints, the plateau, signs), and the
moments of `rule`: 70 points with positive weights that integrate every polynomial of degree at
most 69 over `[0, 1]` exactly. The rule is a device of the proofs only; it turns the fundamental
theorem of calculus for polynomials into identities of finite sums.

Provenance. The measure was computed from the definition of the constant alone: a closed-form
start (spike mass 2/5, `t0 = 4/25`, a sine ramp), Newton steps in double precision, and then
steps whose residuals are evaluated exactly in rational arithmetic. The points of the rule were
placed in double precision and its weights then solved exactly. No published witness or program
for this constant was read.
-/

namespace BarnardSteinerbergerComplete

open Core.Algebra
open Core.StepConv
open Core.ChebBound
open Core.PolyK
open Core.Quad
open Core.Piecewise
open Core.Kernel
open Core.AcorrList
open Core.JumpCalc
open Core.AcorrSem
open Core.AcorrInt
open Core.Mollify
open Core.Complete
open Core.AcorrCert

/-! ## 1. The data -/

/-- Numerator of the bound `c`; the denominator is `10^79`. -/
noncomputable def boundNum : Nat := nat_lit 4103781957225154566209597054434251857438050263112890056497048678810129421334635

/-- The measure: a point mass at the origin and a piecewise polynomial on `[t0, 1]`, with the
    bound `c + ε = (10 boundNum + 1) / 10^80` that its certificates prove. -/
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
  cnum := Int.ofNat (10 * boundNum + 1)
  cden := Int.ofNat (10 ^ 80)

/-- Leading words of the certificates of `wit`, in the order of `certsOf wit`. -/
noncomputable def leads : List Lead := [
    ⟨11688, nat_lit 2347196164730056173,
      [nat_lit 50, nat_lit 7, nat_lit 53, nat_lit 1, nat_lit 54, nat_lit 5,
        nat_lit 50, nat_lit 5, nat_lit 51, nat_lit 3, nat_lit 47, nat_lit 1,
        nat_lit 41, nat_lit 8, nat_lit 37, nat_lit 8, nat_lit 32, nat_lit 3,
        nat_lit 29, nat_lit 7, nat_lit 18, nat_lit 0, nat_lit 13, nat_lit 4,
        nat_lit 11, nat_lit 2, nat_lit 0, nat_lit 6, nat_lit 1, nat_lit 3,
        nat_lit 0, nat_lit 13, nat_lit 3733056902723945, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056173,
      [nat_lit 38, nat_lit 5, nat_lit 41, nat_lit 0, nat_lit 41, nat_lit 4,
        nat_lit 38, nat_lit 4, nat_lit 39, nat_lit 3, nat_lit 36, nat_lit 1,
        nat_lit 31, nat_lit 6, nat_lit 28, nat_lit 6, nat_lit 24, nat_lit 2,
        nat_lit 22, nat_lit 5, nat_lit 13, nat_lit 0, nat_lit 9, nat_lit 3,
        nat_lit 8, nat_lit 2, nat_lit 0, nat_lit 5, nat_lit 1, nat_lit 2,
        nat_lit 0, nat_lit 10, nat_lit 2853031288915114, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056196,
      [nat_lit 2293, nat_lit 335, nat_lit 2443, nat_lit 56, nat_lit 2473, nat_lit 242,
        nat_lit 2310, nat_lit 259, nat_lit 2356, nat_lit 181, nat_lit 2165, nat_lit 62,
        nat_lit 1899, nat_lit 387, nat_lit 1691, nat_lit 369, nat_lit 1462, nat_lit 152,
        nat_lit 1331, nat_lit 319, nat_lit 826, nat_lit 6, nat_lit 593, nat_lit 220,
        nat_lit 507, nat_lit 133, nat_lit 3, nat_lit 308, nat_lit 59, nat_lit 148,
        nat_lit 22, nat_lit 599, nat_lit 169734234170437169, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056172,
      [nat_lit 47, nat_lit 7, nat_lit 51, nat_lit 1, nat_lit 51, nat_lit 5,
        nat_lit 48, nat_lit 5, nat_lit 49, nat_lit 3, nat_lit 45, nat_lit 1,
        nat_lit 39, nat_lit 8, nat_lit 35, nat_lit 7, nat_lit 30, nat_lit 3,
        nat_lit 27, nat_lit 6, nat_lit 17, nat_lit 0, nat_lit 12, nat_lit 4,
        nat_lit 10, nat_lit 2, nat_lit 0, nat_lit 6, nat_lit 1, nat_lit 3,
        nat_lit 0, nat_lit 12, nat_lit 3544936925729045, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056171,
      [nat_lit 85, nat_lit 12, nat_lit 91, nat_lit 2, nat_lit 92, nat_lit 9,
        nat_lit 86, nat_lit 9, nat_lit 88, nat_lit 6, nat_lit 80, nat_lit 2,
        nat_lit 71, nat_lit 14, nat_lit 63, nat_lit 13, nat_lit 54, nat_lit 5,
        nat_lit 49, nat_lit 11, nat_lit 30, nat_lit 0, nat_lit 22, nat_lit 8,
        nat_lit 18, nat_lit 5, nat_lit 0, nat_lit 13, nat_lit 4695, nat_lit 2582141,
        nat_lit 3914259583, nat_lit 2317146924051, nat_lit 6344946347965776, nat_lit 2317146924029, nat_lit 3914259584, nat_lit 2582146,
        nat_lit 4697, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056171,
      [nat_lit 56, nat_lit 8, nat_lit 60, nat_lit 1, nat_lit 61, nat_lit 6,
        nat_lit 57, nat_lit 6, nat_lit 58, nat_lit 4, nat_lit 53, nat_lit 1,
        nat_lit 46, nat_lit 9, nat_lit 41, nat_lit 9, nat_lit 36, nat_lit 3,
        nat_lit 32, nat_lit 7, nat_lit 20, nat_lit 0, nat_lit 14, nat_lit 5,
        nat_lit 12, nat_lit 3, nat_lit 0, nat_lit 10, nat_lit 3951, nat_lit 3284083,
        nat_lit 2941967398, nat_lit 3027305800507, nat_lit 4194155888234074, nat_lit 3027305800493, nat_lit 2941967398, nat_lit 3284086,
        nat_lit 3953, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2344580998173140983,
      [nat_lit 5568539521335915, nat_lit 6582988195832842, nat_lit 8270777263323905, nat_lit 10618992806442110, nat_lit 13592271103127990, nat_lit 17114983684874445,
        nat_lit 21048248490112552, nat_lit 25162992451243778, nat_lit 29112172591240625, nat_lit 32408253899471100, nat_lit 34416255241190269, nat_lit 34377837012511478,
        nat_lit 31486943027634412, nat_lit 25039945110873068, nat_lit 14678473144898863, nat_lit 723925947969320, nat_lit 15440281759114966, nat_lit 31057703287320450,
        nat_lit 41984129049187912, nat_lit 43304079488139663, nat_lit 30946346563094793, nat_lit 4456793743123660, nat_lit 29620131295046123, nat_lit 55740376938080735,
        nat_lit 52726030076269614, nat_lit 7492209922954482, nat_lit 60368936329608869, nat_lit 81064958243942311, nat_lit 20283411271010545, nat_lit 142848872180335521,
        nat_lit 130183664674528761, nat_lit 43362566354764576, nat_lit 5161564760278124, nat_lit 2394692334952, nat_lit 3613059133, nat_lit 2599485,
        nat_lit 4498, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11687, nat_lit 4607827491483950824,
      [nat_lit 175787753087808931, nat_lit 176135916350824356, nat_lit 151033089968649708, nat_lit 68937909614044456, nat_lit 74941455820440284, nat_lit 192486885041049053,
        nat_lit 107229352821873872, nat_lit 166852250631079746, nat_lit 132776105851674632, nat_lit 268298547422299328, nat_lit 186851884340144075, nat_lit 79344950289527255,
        nat_lit 23722388742235087, nat_lit 5339625983669479, nat_lit 940743449041858, nat_lit 133040678877852, nat_lit 15366042586192, nat_lit 1467198284989,
        nat_lit 116806492841, nat_lit 7797935333, nat_lit 438022200, nat_lit 20728893, nat_lit 825842, nat_lit 27619,
        nat_lit 771, nat_lit 17, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347540744392038300,
      [nat_lit 687281393024318, nat_lit 681074029060247, nat_lit 668817307240348, nat_lit 647658236614829, nat_lit 613670101051653, nat_lit 562015897475351,
        nat_lit 487299656707081, nat_lit 384212588960799, nat_lit 248592401198654, nat_lit 78996788994332, nat_lit 121180970958720, nat_lit 341192077578286,
        nat_lit 560444530996164, nat_lit 746942068961492, nat_lit 858131157038433, nat_lit 846198630859110, nat_lit 670015281273547, nat_lit 314952933526059,
        nat_lit 181330787422508, nat_lit 705399858126771, nat_lit 1064679942512538, nat_lit 1031522969883411, nat_lit 460895319061866, nat_lit 524466309889769,
        nat_lit 1377559464695481, nat_lit 1243283655358386, nat_lit 320907499754534, nat_lit 2064111435389427, nat_lit 822195312354813, nat_lit 3416300664998929,
        nat_lit 2300738077921853, nat_lit 642066528726454, nat_lit 66788265747248, nat_lit 16358732401, nat_lit 35557022, nat_lit 13371,
        nat_lit 31, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2346911546601997844,
      [nat_lit 426048552144413, nat_lit 21297962279504, nat_lit 769691944247182, nat_lit 1622036527503360, nat_lit 1979760874673174, nat_lit 1003396180928215,
        nat_lit 1211941544237765, nat_lit 2130855346201650, nat_lit 747880537343405, nat_lit 2304425478719672, nat_lit 2778387543633591, nat_lit 1623679662801772,
        nat_lit 622075829701084, nat_lit 173365299525283, nat_lit 37063218788571, nat_lit 6277096761886, nat_lit 860249534145, nat_lit 96800414622,
        nat_lit 9034702342, nat_lit 704204807, nat_lit 46030837, nat_lit 2528020, nat_lit 116618, nat_lit 4507,
        nat_lit 145, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056173,
      [nat_lit 92, nat_lit 13, nat_lit 98, nat_lit 2, nat_lit 100, nat_lit 9,
        nat_lit 93, nat_lit 10, nat_lit 95, nat_lit 7, nat_lit 87, nat_lit 2,
        nat_lit 76, nat_lit 15, nat_lit 68, nat_lit 14, nat_lit 59, nat_lit 6,
        nat_lit 53, nat_lit 13, nat_lit 33, nat_lit 0, nat_lit 24, nat_lit 8,
        nat_lit 20, nat_lit 5, nat_lit 0, nat_lit 19, nat_lit 8644, nat_lit 6749230,
        nat_lit 5813903116, nat_lit 5491240074077, nat_lit 6871116520961242, nat_lit 5491240074053, nat_lit 5813903117, nat_lit 6749236,
        nat_lit 8646, nat_lit 7, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056171,
      [nat_lit 50, nat_lit 7, nat_lit 53, nat_lit 1, nat_lit 54, nat_lit 5,
        nat_lit 50, nat_lit 5, nat_lit 51, nat_lit 4, nat_lit 47, nat_lit 1,
        nat_lit 41, nat_lit 8, nat_lit 36, nat_lit 7, nat_lit 31, nat_lit 3,
        nat_lit 29, nat_lit 7, nat_lit 18, nat_lit 0, nat_lit 12, nat_lit 4,
        nat_lit 11, nat_lit 2, nat_lit 0, nat_lit 16, nat_lit 6252, nat_lit 7921942,
        nat_lit 3608715819, nat_lit 6305817491669, nat_lit 3711910658582883, nat_lit 6305817491655, nat_lit 3608715820, nat_lit 7921945,
        nat_lit 6253, nat_lit 9, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2389798541028120039,
      [nat_lit 86512178637166514, nat_lit 86681329440646492, nat_lit 74324202772369557, nat_lit 33921327016152177, nat_lit 36879281043554731, nat_lit 94711495491132399,
        nat_lit 52754077021489835, nat_lit 82085644373217137, nat_lit 65309791478272002, nat_lit 131959576554064611, nat_lit 91889108555211418, nat_lit 39013903988669746,
        nat_lit 11662236116214009, nat_lit 2624498800693164, nat_lit 462281317307448, nat_lit 65358920370049, nat_lit 7546596526324, nat_lit 720322709046,
        nat_lit 57323315598, nat_lit 3825093198, nat_lit 214744660, nat_lit 10156021, nat_lit 404307, nat_lit 13509,
        nat_lit 376, nat_lit 8, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347185224892315846,
      [nat_lit 11831139715520982, nat_lit 27919435923974, nat_lit 18362977102250357, nat_lit 45800710573151, nat_lit 31169253886053387, nat_lit 73871464563610,
        nat_lit 48720736459797568, nat_lit 106270175079460, nat_lit 66207579304149510, nat_lit 128981931794936, nat_lit 73282881416095560, nat_lit 118209014105756,
        nat_lit 54556955192778303, nat_lit 49934025042320, nat_lit 554669422077793, nat_lit 67591354952794, nat_lit 72543543319310213, nat_lit 147873668177471,
        nat_lit 87377788348955661, nat_lit 54105978351061, nat_lit 28863660945166724, nat_lit 148386492940513, nat_lit 131612238814330339, nat_lit 2207328052861,
        nat_lit 129225057238945465, nat_lit 70313599924873, nat_lit 53182841627201078, nat_lit 38586821440745, nat_lit 11452272841866102, nat_lit 9412430947650,
        nat_lit 1272996284598291, nat_lit 1123572853555, nat_lit 57885205371659, nat_lit 53524621891, nat_lit 43436818, nat_lit 50936,
        nat_lit 51, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11687, nat_lit 4608872555859517313,
      [nat_lit 173666115195114974, nat_lit 174011819753284806, nat_lit 149214368671681248, nat_lit 68110462823001441, nat_lit 74038874643182710, nat_lit 190178789826801011,
        nat_lit 105949286190060176, nat_lit 164861510124554642, nat_lit 131201101306458711, nat_lit 265124597609869148, nat_lit 184650858191672321, nat_lit 78415044153112457,
        nat_lit 23446002895519671, nat_lit 5277836417249367, nat_lit 929942103476031, nat_lit 131526846684005, nat_lit 15193007427749, nat_lit 1450874771269,
        nat_lit 115525159559, nat_lit 7713804415, nat_lit 433388987, nat_lit 20514796, nat_lit 817558, nat_lit 27352,
        nat_lit 764, nat_lit 17, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347563620075336355,
      [nat_lit 732907870810289, nat_lit 726287761749348, nat_lit 713216258983137, nat_lit 690650985795713, nat_lit 654404595380413, nat_lit 599319090938080,
        nat_lit 519640510419726, nat_lit 409708013381407, nat_lit 265083563393824, nat_lit 84229893317607, nat_lit 129233501033395, nat_lit 363843283625323,
        nat_lit 597639783209010, nat_lit 796502845613816, nat_lit 915055818589677, nat_lit 902315721460031, nat_lit 714430215461858, nat_lit 335809612655295,
        nat_lit 193379613781056, nat_lit 752169243119679, nat_lit 1135216535162585, nat_lit 1099804025323718, nat_lit 491338657076697, nat_lit 559235897908224,
        nat_lit 1468645415896736, nat_lit 1325289301780235, nat_lit 342279849447631, nat_lit 2200029446912951, nat_lit 875655925270059, nat_lit 3639374778726183,
        nat_lit 2450235334357041, nat_lit 683322430429401, nat_lit 70930642308412, nat_lit 42695838753, nat_lit 53719299, nat_lit 40133,
        nat_lit 60, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2346892643233641731,
      [nat_lit 454350131106789, nat_lit 22695552872192, nat_lit 820785566010051, nat_lit 1729749206418151, nat_lit 2111268234013689, nat_lit 1070078239844061,
        nat_lit 1292471913386197, nat_lit 2272527639117416, nat_lit 797603647139801, nat_lit 2457775355623669, nat_lit 2963358027728524, nat_lit 1731835765687630,
        nat_lit 663540215959717, nat_lit 184929538718790, nat_lit 39537603295336, nat_lit 6696570190277, nat_lit 917800434055, nat_lit 103284633066,
        nat_lit 9640783520, nat_lit 751525718, nat_lit 49130132, nat_lit 2698631, nat_lit 124510, nat_lit 4813,
        nat_lit 155, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056170,
      [nat_lit 73, nat_lit 10, nat_lit 77, nat_lit 2, nat_lit 78, nat_lit 7,
        nat_lit 73, nat_lit 8, nat_lit 75, nat_lit 6, nat_lit 69, nat_lit 1,
        nat_lit 60, nat_lit 12, nat_lit 53, nat_lit 11, nat_lit 46, nat_lit 5,
        nat_lit 42, nat_lit 10, nat_lit 26, nat_lit 0, nat_lit 18, nat_lit 7,
        nat_lit 16, nat_lit 4, nat_lit 0, nat_lit 23, nat_lit 9346, nat_lit 10756976,
        nat_lit 5429975508, nat_lit 8263894532638, nat_lit 5408907881400179, nat_lit 8263894532619, nat_lit 5429975508, nat_lit 10756981,
        nat_lit 9348, nat_lit 13, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056168,
      [nat_lit 27, nat_lit 3, nat_lit 28, nat_lit 0, nat_lit 29, nat_lit 3,
        nat_lit 27, nat_lit 3, nat_lit 27, nat_lit 2, nat_lit 25, nat_lit 0,
        nat_lit 22, nat_lit 4, nat_lit 19, nat_lit 4, nat_lit 17, nat_lit 1,
        nat_lit 15, nat_lit 3, nat_lit 9, nat_lit 0, nat_lit 6, nat_lit 2,
        nat_lit 5, nat_lit 1, nat_lit 0, nat_lit 20, nat_lit 5118, nat_lit 11811829,
        nat_lit 2230541025, nat_lit 8530702941474, nat_lit 1994865529497428, nat_lit 8530702941467, nat_lit 2230541025, nat_lit 11811830,
        nat_lit 5118, nat_lit 16, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2375477368746202630,
      [nat_lit 57429925435749022, nat_lit 57540996363616575, nat_lit 49336209875268677, nat_lit 22515005109286610, nat_lit 24480471701561785, nat_lit 62862390938548318,
        nat_lit 35010210344755710, nat_lit 54475331128407271, nat_lit 43335792600536015, nat_lit 87554691882858911, nat_lit 60961501449447376, nat_lit 25879472139918981,
        nat_lit 7734880429277597, nat_lit 1740381876317087, nat_lit 306492877068366, nat_lit 43323420840866, nat_lit 5001023119337, nat_lit 477208621067,
        nat_lit 37963511170, nat_lit 2532254700, nat_lit 142098370, nat_lit 6716695, nat_lit 267216, nat_lit 8921,
        nat_lit 248, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347180225316605203,
      [nat_lit 7871310413998288, nat_lit 40678796967560, nat_lit 12216971545401347, nat_lit 66731930028038, nat_lit 20737045852267594, nat_lit 107631201014843,
        nat_lit 32414127455418534, nat_lit 154836333857349, nat_lit 44048204480564264, nat_lit 187927513806216, nat_lit 48755436606680088, nat_lit 172231306607691,
        nat_lit 36296993771929341, nat_lit 72754204732745, nat_lit 369022479215168, nat_lit 98481046840933, nat_lit 48263554598585935, nat_lit 215452916688287,
        nat_lit 58132852299116288, nat_lit 78832776481056, nat_lit 19203126126036296, nat_lit 216200131505413, nat_lit 87562255445520454, nat_lit 3216080358341,
        nat_lit 85974060284802382, nat_lit 102447396691359, nat_lit 35382809850727433, nat_lit 56221271611410, nat_lit 7619256557565798, nat_lit 13713981423917,
        nat_lit 846931555025799, nat_lit 1637054646667, nat_lit 38511422661743, nat_lit 77985902253, nat_lit 34416753, nat_lit 82130,
        nat_lit 47, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2318685466892860750,
      [nat_lit 57897448156325589, nat_lit 58013912154345425, nat_lit 49748515834129397, nat_lit 22710104668066000, nat_lit 24684680302658743, nat_lit 63412992805903806,
        nat_lit 35331576502093043, nat_lit 54978159578604246, nat_lit 43759430517476767, nat_lit 88432861914476700, nat_lit 61597223136339994, nat_lit 26161574858392218,
        nat_lit 7823415876889050, nat_lit 1761391037323785, nat_lit 310411835366113, nat_lit 43912783894972, nat_lit 5073738156085, nat_lit 484660730735,
        nat_lit 38603521176, nat_lit 2578600566, nat_lit 144939285, nat_lit 6864400, nat_lit 273731, nat_lit 9164,
        nat_lit 256, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347475898577863691,
      [nat_lit 557942694873065, nat_lit 552902058900175, nat_lit 542949535525210, nat_lit 525769068470314, nat_lit 498173018431558, nat_lit 456234912952550,
        nat_lit 395574741262145, nat_lit 311883601834544, nat_lit 201783755509792, nat_lit 64106034505722, nat_lit 98392796996067, nat_lit 276984666476841,
        nat_lit 454951384890112, nat_lit 606318553124682, nat_lit 696544821678696, nat_lit 686824386437406, nat_lit 543783983491466, nat_lit 255569170003618,
        nat_lit 147229891167929, nat_lit 572521248320277, nat_lit 864005700518455, nat_lit 836970434443419, nat_lit 373825236192668, nat_lit 425663008401630,
        nat_lit 1117522994215529, nat_lit 1008155592278553, nat_lit 260664324985438, nat_lit 1673252992889890, nat_lit 665030863523373, nat_lit 2765305825531559,
        nat_lit 1860726703648350, nat_lit 518265345543375, nat_lit 53587068386278, nat_lit 67974313315, nat_lit 50110342, nat_lit 71213,
        nat_lit 64, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2346965090189448961,
      [nat_lit 345909075021477, nat_lit 17254469172229, nat_lit 624836160251103, nat_lit 1316854064964970, nat_lit 1607359666913911, nat_lit 814719678389546,
        nat_lit 984027009266995, nat_lit 1730311581353850, nat_lit 607297784409060, nat_lit 1871554197304531, nat_lit 2256660352536359, nat_lit 1318914625791031,
        nat_lit 505370402119353, nat_lit 140859541641410, nat_lit 30118486050511, nat_lit 5101808520321, nat_lit 699320063498, nat_lit 78709602949,
        nat_lit 7348157468, nat_lit 572922554, nat_lit 37462815, nat_lit 2058327, nat_lit 94998, nat_lit 3673,
        nat_lit 118, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11688, nat_lit 2347196164730056168,
      [nat_lit 41, nat_lit 5, nat_lit 44, nat_lit 1, nat_lit 45, nat_lit 4,
        nat_lit 42, nat_lit 4, nat_lit 43, nat_lit 3, nat_lit 39, nat_lit 0,
        nat_lit 34, nat_lit 6, nat_lit 30, nat_lit 6, nat_lit 26, nat_lit 2,
        nat_lit 24, nat_lit 5, nat_lit 15, nat_lit 0, nat_lit 10, nat_lit 4,
        nat_lit 9, nat_lit 2, nat_lit 0, nat_lit 24, nat_lit 7386, nat_lit 13161687,
        nat_lit 3579377233, nat_lit 9439725367706, nat_lit 3098725810386566, nat_lit 9439725367695, nat_lit 3579377234, nat_lit 13161690,
        nat_lit 7387, nat_lit 19, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11558, nat_lit 2350313762806114691,
      []⟩,
    ⟨11789, nat_lit 4062251460451552056,
      [nat_lit 72918373934559321, nat_lit 624289671095443, nat_lit 2911021795887, nat_lit 62366094585, nat_lit 25800749, nat_lit 2491338,
        nat_lit 3232, nat_lit 54, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11945, nat_lit 2628031118225644641,
      [nat_lit 150555825776649082, nat_lit 195928322219196, nat_lit 186985449305, nat_lit 150772761, nat_lit 315985, nat_lit 45,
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
    ⟨11945, nat_lit 3779561266616660624,
      [nat_lit 991562067114638713, nat_lit 9666160949507015, nat_lit 57403084660630, nat_lit 391985054736, nat_lit 4769357535, nat_lit 7312825,
        nat_lit 154073, nat_lit 48, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11946, nat_lit 2449644195336835873,
      [nat_lit 68837893033129435, nat_lit 106301625347885, nat_lit 82444018019, nat_lit 99813432, nat_lit 151447, nat_lit 46,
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
    ⟨11946, nat_lit 2973321401404621063,
      [nat_lit 449769971852586574, nat_lit 5200589420869769, nat_lit 24617316050629, nat_lit 249209549768, nat_lit 2250147768, nat_lit 6130001,
        nat_lit 76857, nat_lit 34, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11946, nat_lit 3479888311571152607,
      [nat_lit 61908510199979843, nat_lit 113451917121004, nat_lit 68397005580, nat_lit 122861161, nat_lit 140479, nat_lit 69,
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
    ⟨11946, nat_lit 4004151062967649333,
      [nat_lit 455252055731410529, nat_lit 7245134165761227, nat_lit 28913474359956, nat_lit 519063053907, nat_lit 4008394165, nat_lit 19682221,
        nat_lit 192094, nat_lit 295, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨11558, nat_lit 2347196164730056170,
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

/-- The points of the rule are `x / ruleN`. -/
noncomputable def ruleN : Nat := 4096

noncomputable def ruleW : Nat := nat_lit 0x238fa0cebb18f4a1877059b3dab0b8d27860228a9aec77a238fc36e2e9c1537ea940f7572a5a0d2af8b93829fb5cf6a29bee820e421d0f190dfa373fb306f6a16c80a5e5be6a759991e9f11ad7d37388a152a4d3921e25fb1ce161c16fbd2fc3b64b87923e20f9613e075c60dd6c3a1f95f8a9b075747061ff2fd396e26d0ac559fba477c63489479041005032168a94e57d86aaeafae2e61f64ec350328c4237586fea1e22c177df8c15289eae3636ab9327c633e9df3dc8464236bbd8fe80cb1f7ba3e172c201835aa9ca373671a60f9b244702e563c85a95e8995e4d9033d250b065227b92f4381f7fe993aad41ba3096471131ad25f6a2fedebe6ad525d384e348b3af5b953e68a4b3eb2ce360ed2d4b229196f6df16bbd17421deadf0a240faab3bdf3ece10aadac3cbe7739e36b57c5088ed620364b643f5b0b91081876163f5f16ac36a2b05b11929afd027c277367dde4415d6ee5d311c6f1e015e067970ba4184eb7f3c759d1b06ddf311f452d02f4d451b373d72ba564f9e55a185ad29edf37611930d3004b3be28c6d4e6ef377deed000

noncomputable def ruleXs : List Nat := [1, 6, 15, 29, 46, 67, 92, 121, 154, 190, 231, 274, 322, 373,
    427, 484, 545, 608, 674, 743, 815, 889, 965, 1044, 1124, 1207, 1291, 1376,
    1463, 1551, 1640, 1730, 1820, 1911, 2002, 2094, 2185, 2276, 2366, 2456, 2545, 2633,
    2720, 2805, 2889, 2972, 3052, 3131, 3207, 3281, 3353, 3422, 3488, 3551, 3612, 3669,
    3723, 3774, 3822, 3865, 3906, 3942, 3975, 4004, 4029, 4050, 4067, 4081, 4090, 4095]

noncomputable def ruleWs : List Nat := [nat_lit 0x6296a84f2214d7ce4dffec5bab23dfa50ac34cf8499956b463d7cbe72eade4f91c222e41b67158db67483935cde6f9be19fafaf0a3e4794a16adec1096920bb6cfb483268b5bc4a595e95d0b0019be308fb84bb57984625cdd890b93c9354c63c5fff36d635a71af5d0a0ac881b78ed97fb22de9aef515da6913a01fa32e637adaf36cb63f76aa248b0542083083569660b18bbbacabbba30a413a8218954571653b947678bca2a2a8f271c7f271bcb5ecb318ef8da500e13e261b97084f46750ae75596042bcafeec2c16cd655544a227245c3230da511ac13760d54e6d1ce943cf20653d6b6361f13527bc1b54ea1cbcfb17f1998c60edb10aed9e03635f7ff5cdff1e986d0e20a36f39a688728e38e22bc0ed2a08b0f6d5deb0d8d17c816accad347ee9ad7d152a5b81b4b575df0d770999f89982f47324f1d1dc7c74d4a76c5a36d3035165ec30cccbd2dcbbd85499ca28b0d03180dc09278c88d75611f09513eba22805fd322edf873cdb7e0dc47248bb68a52dd857982e9cc9984536853ed2cde2b171268b4a47dd54a8c2e1809b40e5300,
    nat_lit 0xf9a836dac0e4e5afe803351be81a6f6d9d5be78b05a1d51612b93b6fdc4fcd84256498ce2e36ce47905be3a365a276212519e687aeaa66ac73063481060a8e3e76defb9de57f357f0acfa34d06374e7006b3c97edd92310ab80ba0a55cb8cf0e21611166ff12a73e7a72fedc784c671c01bb3e73904493743fa06abc013c66fa83ab220830c189e2c946d3fd458fc9f8e71e3b76feb28918c971dba9dbab0f3e06090bc8fc2fa9e41cec57f6ca5f3c6e0cba9542c5869e94d83b4d67ffb847d0370302f51591f0f2f9168bdda56127184b8a01b16dd8410ec05699a3722297693c5ec8ab4ac16b5a45eecacfd67f4ffe7194880aa980ae9806dc14ed1d71352134c1089afb224220293e0d609887b6c17f75cb157c0418a958b34bf5015c70e7daa4a50b66eb6d77046a8f7619453b8681bf52244d6498bedbcf703188a046e36b30cf0533ee259e5fca507f5f1b78d801e1fce58db35f14f31df4083f7905a00c000751b23ccc698489de180c852e86af96fb396b48823fcde2e1114bce8a8a783910ee6f904b4160b2534f821835d890f268000,
    nat_lit 0x194cf82b44ee690c3312b992036b835244b6532f76d373f598ee1c63cbb587aad15a29f278589dba3ae9012501a53c5e93a9ef0c0e26ce109a385e3ab487f85dc2ee4cfadb598957511bfbbc4e554e6ce9288445ded9eb42927456ba101772a4065c2de36cd1768664bae3fface8756197a5ed2a397f8d24f72a9fe8421627b81309849c582045dd7d40300f918b356c018a35e9749e2da3fe9386aba7e9a766e1bb829cee4d595cef6382792e780adafcb63ed53be194abf1db3602507c9acf0a19d8a339640ce143d7acca5d98787fa20488b119889f97cf87aafb84e58d29bbb1fb721d144509b03b1e3420b352c53ce7215d12c0aa5ef3d0873a245a6200b8ab8faa8552b3834bd5e0c60d83e824d567c70fbcfd3d25ccca9bcaf849f1784e0e336af3519332ba25b7ded20b06edce460b5a7206bf72b51f9a9056fe34486a0f41208df0d93803387b3fee34abfb727cd68db5e5095de900662e2ca6253ad8885af9f86a1f1024e93d5e1e4d7e77cb26f8e52e27c04b25eb8ed8e79139f8d5e792fe728e421bff21e7db99b2f88e82a94c9d68,
    nat_lit 0x23a73b99ed04c075525549a730f7edf05ae84122aefa3cb2296a5adfddb968a4d1f2a8194713e856d4a8e5cf6f691a8a0c12d5e7d192b51e3e1fb02b5db6f0ea7cd28a8272b7c5dff868bceda67e738c113858d4d73817be9c5ce2f58fb8b21631ac70cfc3e2b7ca4ce683e84fd3b00f68e9c8883d9f2305eb067d1ff60bebee254c36bc79933ff228f2bb5972b2ed60b13b59f4874013524a3ff9595f8fd6f3f8fa95c486f5beef3143dfecb707a10d228be1acaeea8614581f02d05503096963bd7e479c3be97e66ecb29230a20088b0b25ac09cca5eb314397d42fe3eaea6a3b0a6ef0f7f5e94c27a279fb3b5030daf8bf79f343b3905552e070ca51f49290f2e42b480ab743b307a662fbd1361279af1f7942b0a1541704dce1fe6ea47bc3225347a763e605767af09df43dd9a3d16cc253369eb8a2b0b7369cfe0ab5dc94074c6e3403a3705ac650c1e3e29a73fcc77d54c2bd4e631a468575b2e625f13273b3febd398c8c8eab1f6712867d11b6b9c4d28d21e6e4a186e3e7164e14bd5116f7915af406e6dc38918feb583db763b0ace0000,
    nat_lit 0x28aaa3f6c81051e516a7ffd80e20f9e340aa1bc0c0fdd1ff2ede7adc3c9905313ff604852fc5992851b8b244c7d55ba9fef0c93f709885cd71420e1900c616c08b31812c70eafd34d47e8a3473c15e1d3d95e939f6beeaa02196061665f279e8b7152734331fd109e4b05cd7bc3c238ff1036dcf03216acd6243ab3ede92ae60b841a0ea57a34b69597ca4e788b7cd277c26e0ea516b4d091ffae191e93fb7b69c33d5a30314771db0166896f25c8e5571f246a69d1c107b2ba8e38177ddd529a0b4bb1edbf1a1ee805efc1c9227acf278370248c63263461a6b21fec7d2b03891e49a2d61b75a3c6f0e74eb345be658ac258c325d7dc0bfb2d3eb201609d1e28621855612563453ac18d6474b303d205fa5f7f7278fa88db3fc66f67295b27d6f40281857f8ccd046c8d6a0a595c91cbe3f510694b11bdc08d25a202288cb8eb11089c6ad49234ab9a99c255b5c0d71f2922775441e6ce5eb4cdc751bbc6fb48a101046e893aa0e20b98b7b0391d31c4b7b2955236b8485599924080ebc261bef05f18a942c16f6adad883e23c032beb6baa0c394,
    nat_lit 0x34824514bf1b9c4694844e3fddd9390bc084f24955b9034cd222e77310e899dec7000552cc2e87864caacf22dd359e7690f6b234cdfb40d5a89e6322a33ee7f29cc8baf3678724eefa0ec7a61938236dc512e13bbf703ef3f60c6ba656b586b18fdd929621d556c46d587810384157c2d1b09a0c1d9470e9085840c948065f984cf2ade077748764f817ee933e94cebb896c2fa59bba344c07a3f9d34f5988ec838dd838f320780c2cc4bf0d92fb658f33732681c2d6bfb0ef53af0e52235c66a275c81595b0ddafcecd8dff513a19ad5c80349557edf455ffb3731476a8be783547995cb4b15f7733332695af684134244f5e192af8d8b693e576fb209a3bfade9b3c81c3db02cb62e8491b1a231e8b6b47496c161a3ef0f48e518ec123627dd236387a6d5ce9a8ffa690112003b01e78b589b35736742925807f2dcb7ae0552472cc4a932bc8beae0982e5b2d5614fa85e4feafa50c1031cc5fa9e48df8ed6df53caf906a9b6d12ac2060f31373d1fad255ec0ee9dc4eb8bb84487d7dd31cd4bd45d05d2201471f96e220db3dc8d8dc285a20000,
    nat_lit 0x3a953b928f3398e8409126dc0e8ccc634b993970163431e4def2840f94a4725bd171f7c5b1c01be6d129a6ea95d0706883e97f859433fe8027dfe3a39abf577148f33a944dd50a6d243e3440864b6b769de895ea545b504aa9357ed35142da19618252e42e0d6b07c75229affa0480128ceaab10c62ccc024ed99968d32e08d48acbe89dc2499d6a24541ae0cac3381ff2f2cd03244729ffe9f8ef1f1c24be543b1986a5bf87bdb6b3f589791f3dc4d70bc2ad41edc9d1d23435337ef8304eb27c0d0d727e595385c46ce424cd44bdc6df7275f5b99b411dade289ab8ef9d3b343169b25708e7fc850314569ad0666e1a55e5ac89b0095feb60863f1f68d62a8b698b26d664bd4350b2afbf9913ae9b040b468df1872f3aa2430e767959ed91843fc8fccb0b056aeeac5efc218445469f0b3cfc56587df5e61c9d35f9d5b9bf2891195d9948fe6cc714db91580044e89731c16900545572ff18949733701466a05de2c18ea26e600333b0b145964b6e56a0eeadb4bb4096382a7442d314c0d2578780ba44baa4601e4a0be560c5ce701fb7e6c9e80,
    nat_lit 0x469928d8d99b90457ed659a332a72fc66d210a7918cdf1b35bb5f0db929d37ce3fa8a309f9c0920f47f48a40db983f63a4b2499db0174f8c566cbc9851e09aa28f665f2862c8b72a5a97e51e3993eec58b2e03eca92cb27ef0eeb0f08a88a7d24f2d4a736ece5d6864200ac4c22b8e6133bf8c527084ee1820dba6eccfe0b7af8c82778b5fe2787082284243703abd684b26a09347ab69b7886c58f887ee6fea3a98dfb1f7e1c77de7af8bc68ae12ee9647b6f37a775fc6e6420eb8baf7f6f939eba919f56331ea920ab5de0385834b45ef01edea8d93779b40d02f36c1e5cdd69482c7236031fb9a4557e5d2ad6ede1c8f14d229dd8625ef6dc1cf13ab0b9d60b62954b866189e7e6136a4bc06c3b643d22133f186f29094f78738d5cf03ecdc678a71d42bd62830a1b50e5910a3b8f11b1ac27512c0db29565b1411103cd2ea8cb62e3245c4362c49aa741db36f713bd9d64450b555483b74981e98677c72d2cd9b573d6c12a996f9e5d10a9e7297b279b903560c65a672617a24cb6251027619a76259b6794f52f65b6637841971ae3bbdfcaf6,
    nat_lit 0x4b0f3145a8e536365181aa0863cb0bb4f52d9e4b683b0cca2b529be4cfcac52eaee86b7ace0c96adcf4c31ef958163b05abbd411cfc64bddd02c10adb57b66d5a5e717833d707808dc460ff7578c923f2fa8d36121a804f70baa65fdc5c168a7c89a371c80b81e2ad2fb37cf88a18b13f7c14852e53dcf3abde77d320c2a71619ce227bd7eb291c303f5c7498c917505008414fead2961090c4da70c9e9672fe95a2ca0829106b8d9ffd233881bb7a81791ef2f3e1bf689b3acd9dd27fe29be46ed906b1f326b0006fc0bb6c6c4d66235044f80578bfc9eabdf19bc4b20179ded12779243c71b62742cfd82d39377ef88dc891aeb1d1fadcaada04d0ff331d161a62ca9d2f77dc34e2779e81e6780ae947f37f57491ce40fc0a8aa1ae29497fcf9c0762fa1a86c84cc340af9d799be87b846a3a4185da4329513bd2658c331c084ced2eb0f62788d12315da0b41614f157b77e9670f9d5d5b1a7efbd2769703e884ea7a3e0e39a255093d0adc170e7c55fab21ee75d93810b68cc4b92ef23f3c89ea14e37b91027eedfe32fd460928053c99db8000,
    nat_lit 0x56bf23b917da4ca623b95c78a1085b8fa5168bd0c46eb9d05d8aef3eb77f59981f889cc07e4b4e3f1bcc1e3698866b9ce253b2230c33706cf07ef42028e943c8e54b36c4dc79d4a5969b2d6fe98fe57da5ae1b593c07a394492e0c828d0930f04e26697caad6d1e580890a2ba76e5b8bf387807dc390de2ad4f5712e70fe64ada6a391943db96c0b4dd3360bd56683014d882f7318ca6d89eb1cfbc551e59396a4a7a53a5339acabdd6cd4129c7786e4d2ffc2adbcb3a4190fc2cca8873edbf0adcc3174c9bb4325ccfbeae04ae4264aaf890042085745508dc45a3ceb777b4fe55cfd3ba0cda7e36a165e3b8aee9a05b7965ef3d33e90eca379157c3517510c145da4d010c2bb05f9c3aa5da9857ddc217329f2733860b38cccb477dbed8f9096cb82052aff067c60e3cc0d3c6d48134146b4c010e40e971dcb6ba80dcd86ee48e608d69e18cde1c7b8342b17a210a3b69943b1edaa9f321603fb1895c20577cb2194f68f4c69d48be9dcf24294e2fbf4a3d44a2788bfc138d40c1cc5e4f99115d3765de8e9c43aa115fd77ba6f82e84b780cdae4,
    nat_lit 0x5d1748ff996701a178fae0f46cae91cfaacf0de9531db75dc162b987d14851a65291ba4a49a836a8a1cad34a58b022934b5e8ef68a08d6b7a70705b1ec3faa3a61cc36050774ea056a49dab890bcaf9373fc3980fbd82baeaa91dcef6fef62ab52910f43a74b25a74712cb7301d93ee59d69f033202e914ad4f2de47cd34c09100417cc940db553dbe5d30084f85da89c233538a90a063213ff40d96f7944fa13944485b83262ad65368e81629f5c6f6b420c350d2ab199bf0e46462de741cdbd9081a5430d1663d44adb81c1cdde1c1b8074f253ea7a6eab5fdae4239d349ce8c1f424a4663742111eb8761c541c0ea1fc10e1cf3292fc10c617ea34d11805c7a1c911328cc83b515ab46f4130e5ce4465f1fba040086111c50324953792b7d4b174bb641fe66289125b1af76b219e46103a057261e2f85b5f511cab584acee9d4af7253da12b77eb6097ff4aef86d19113a29703d5318b825fb98e4cb405a56ce572a785e96bcf489ff4fedfbc3e65e6a9e2bcd7e05de838e64d24eb26a32d44a72a89ecbeb8acbcf49b39094cda0374f3813e9d,
    nat_lit 0x6480e833784502c79d356f5b3ea047835ce6de2eb8d31387cff0aea24513ea6df254100dd448deeb16f10697684e39d17be70768bd12e5d9af854e2da33e94f0dc5164b1d212e05553299c1a36f65a650513336b0832ee40fc0e295fb570fcac3fa5d84c397fccf82b1e7a86bbdcad1c5f74fe71e7d77673a9aaca3a85ccb36e8a09b931aa79e7011f579cac3a6f41950839986546db289f62501ee5a216ea07db61867aa7577b3be83d405bbad1d5784440e10e4c0e7ecbd066e762209e0bc699099a9f4a6234e7ec086edaa30984d86fed3793191a45eeda3684c2540b788b72d93fdd01eb8d736371b25a8a91df3bdd94cb80aa3545f99b9006c14ba6f525d8781dbb563ac6724db19b4496bd0f71384b20fca96fa6c48bb2b4f053afac0a7f7b0b2e731b4e0343add4d4cb0f83714e1e5a5d84253b80e0e06e1bc145127fb00e65c2be8b8f77f837d4b8233b9d063ba1ebc654b3f9a8d981d51115b2fc8d8a865ed4e660f7acd061db14250298b0c960eca2f0d8865cc3eb2ba340e80c3a12da1793d63ce2b10f2ec937fde298627ff14e6b80,
    nat_lit 0x6f1ef916719efae80306c2232d2585794695bd246124354e9c0aed69974e3800241d4864a2dc9258b4a1cf816bc0f29bb6a6997e55cb3b878cbdb15cc98e2bc9a0a967f04095a6c99be7c80613cb41d1cd33f36e70431c9b4d3b5e1a449c458c103c9b73ba79ce6d0215c5a64bc491c167b3854b2bf14ff645dee6eff11fe9588ebecca237f83e2aaf8bb0171cabfba5c3f49fd19d2950933a4bdac689e9886da6e46e27b00b41d032b64a91b02e396d78a2fa960dce7d1a83c1351a6f46e38fc9e50632d9ae4556eb4628b0a4ca50ed1580326181bb144d80c9c901fbff103c9ba66924b48a8657003d04792a6bce3f9ada0d75b0033de2f6ed904a3687f0f116244b69d3be59a3f0a499e0174a68bce53dee8ba4a199d1e4c7adf8ae7fc2a7e2be73bea137c6a55ec70bae66ceef7c77f688a04f11bbe14d43c78db5a6661a7040394f9ff3a0ce222089b9e3ebe36621a8472712b7d08f5f7cf9d015b79fd098cb8d97d69900f89912ab3537c4a44fcc42ad22b8de3cd3eb046d8303652b3ba1e51063e60e88eabad35057935db8af08be540eac,
    nat_lit 0x742a26fdfb8152fdd8f3dfebcde69c24dd919ddf24849181d413c359f17d75521d4d17d7248f99d6fae9733b8666c282a9f58b7d8ab8b454d988e4e25c65de61368c9fb284d161913ed88a9cad9cf97f0ad58f8131025079e5e45d32597efc2df917bf3356139d48209a6aab4f6d35cb34035e43a5f233dd060222c23e55b05268556945f0af96eb231e737bf5d9e5718b7949e5f06f165096fb6b2fa990bbd4e7b7c6864d0eb3a39d601ee4285d2c2eb9225a8d95f04d3728a6050cdf55f6a4ef2418b8ddf308f11553b4f5f3d5bba8bfa4209e7d0b3e04c29917b584e960d418c899cc4e0296cf709310796396917b69e43b8ed7aefe06a93fc6cc0e33c2b48672b444d76c62aedf0860a570838843a53c84714ed1a1881bf11d4e21f76c0589b1365171d26bdae36c177dcfe5c248d4f7050c27968197f308b49a4a1b72ea54dadafea47b9387efafffda56bab21af3e0bb8b0d3e3b9e190f9db98007aa07a835b48c0f4b88ce1b43faa5f20d393fb8a06a2cb299e8fd1f82f4beb754ea2a8f067a8219271b098c39a79369207f52ba5de59000,
    nat_lit 0x7b6828d2d79bc32efa9fb1ab78935278d14dd670958bc8fa25ccf580a974d435b559cf28bac52e2cd01e55f68604c5c9865ca4f50aa923b21a64e2b4587d18117f1af2a1a3cf66f487ed774b5815b6d1d6ee7ec5c692b9faa9c1c923fc624059068f94ceabbe71d34a57b27fe5fb53c8136323819dd932c798ad950b249c4a3e3ce16bdb52103b537b630bf2c6c0d5c36e2bad1271b213ae2c36987f9740177947745f0056592cb3cc9d33d0d086b0238a8a67533dc7b033a96d515eec48d0dc548e7d0f5e0721ccd747d50c41ba407a3dfc1619131d1d1f2fe786308f5be6ef260a37d28ed2df0a919b4976cbd2fc787371b086df6c697d51b0fa733b66dd9117bd0833160fcddd0e82f205a0573c8db72f4b449017199ffec36e888906db8250efc14ec046f0a26a76ebbeaaa0189e1165973e0511985194a9789a70cc86fe371be50cdce4d472dab33c4c186bb4e6c47fe9c063037f288dbdb50a44104910fc1bd5c46173dba0124125ba44c10e742fb6c3c3c296d38f2d859a4c763c359038170a2afc592e0885b608493efa3f14dd66b6c000,
    nat_lit 0x82f018a42199859d11f3b4d6d82ba542c35c9a2d87f949886e587d2f7919d09519f3914ce58941c649afdd963fcdff67e9dbc5a5c26630235f9f81478907725fc5b21edee2811144db13b4f7a2645db40826d228eca0f89dc1853da20093debe64d23edb3da82fd0a1b20a172f55a27e9bc796359932db6b818f1e34bd127246d2fdfcd0f6672fe0c271fd14b9231967ddd1dd34c0e508777d00aa7ed7fe79cbfb7ba279ef6c356e12292b9a7b0370ec731f318eed5a2270737198d8baacd95697dcdf4d92b2f79d0eedf570ba6942f57512083da617823e448b4cbee3b70954fc5f8071e4888ef1912ce94bcf8c710b290fb068e4c712d9ea4700195b6d333042eca2741cb80ea6cac0fdf6069ec32e99989f6ce3226760b4ed6d11c0ce893d4bcd7ebbe62d70955495572e270ffdf75b93fea93ef046b4360ab44447bc452455ce179085687cb47f98c68cac8821d5b573bc37d4647e76ea1f6cd11db98bf8f6c66d77a31bc5df8963e39aa7783e243d5a5f4d05f49725d2932ea55b09ac8c3e0b111bfe1cc95eb51017dbde671479c97d9713b0,
    nat_lit 0x8acd03a3564491065b187646ed3a4c282f813eea6ea71a14b2efbc2006df490ab92852b40772799b0ba6674719b6f8016eb66affce3642e83da8df5b8e764483f4d101f7b1aadb2a4fc4606a712c5a439dc170239be3ef1e6968d2802e52b7b0f431798256ae937dff08038d66b27d6c4ebedb122a4e50b4867bbd38e198ea94b7a6c1f9b4d1509adab1223065abdd20b3b1a4c7570ab79e76aeb3806a6c4470fcedf9bcd68db3ee5fd881265459f7700a1fa079b50e0d6b600b79718ebee84aa7ae623acf072c14adc6e85d9e9d54e912d0765a2bea5fff5b5e30830766d9ea844950cd92c6470b7e77059434f4921cc33598239a38b3a08d4c0356d8208f98e818d4b24775e3f07d7066592a690948bb3b4d8407a7c66de11fea4441fe1d4bde2fda167b5fa5b92930de8317d6d7a877df90dc2e3e32345a988c79a46c5ebe0a9763fb2af3d6706a282b463d480ff6f49f6c0fa2a2ccb43a0ef32fa26c28fb3b849c4c1a79c92804e01fbe0874ab390e12cbfc228355ada39ae2e11f3c394c2814eaa88487a17ff4dfc86adeb572272cd19f6700,
    nat_lit 0x8e211e42536cd5fcc05cea2c25bbb10d00e05eea41b11f32f24acffb977ee7b54579f713fbbba4464420696fd729a43e460ff9a4c38515a48022141fd3a083b9cf946bf22e685b17a9707ff994ee63bf3ba489c781478052bc9dc1a6610cb2a38aa64ae235d900a25b3767daf2ffceb2153c60395bf2e73ea96291f31780f11ab9b03331fe7eb40a323e218f66493b4194d41456b691dabcf2bfa6cf98d0a47bf0cbe9774231c6784a0367d6eef4c132be88792d087be38822d3f7e9c277274239cfa0fced37fa9a28eb0da903266c6c865dbca32c4cbf35e7fdc58b0347ee85014cd6d85e1c4a221ad02ae31bd7bdf07078463ed02f8c128aa41fc8411b2ed184366885520325340474ddf7516d11f2a7620fb255077f5413207d189b665433d6cbd7a6702ea6c791dc2810b9064daa8bb1f8a1fe7d530c99401966c6b825b6a9828f69e82643c35c24bf3e20fe62ec9dc3c930c717416871b6c0da0bb635aa4dae8298a75bf572e13a798ac395fbf3b25604e05502dfd71f0322ebc20d996f0d377b83d57639e775d64c906715ad4520fa554c80,
    nat_lit 0x96f5eb3aaecb82b46b92d1c3622d28db9dff7ec5086d02dd19091d447a0b82acf6cbd14242da4d117a14249ed47f2aa3dfd19405063c7e53b1d83a32ad9b558768709e16f6710125091be8c83a53e92ace4a47bcd5c2dc7b284f95f29c515453dc2e42907832c6a2cf1fb93487b571d0b73d7e7be89fbc9086932e063ce552b7cf6e69f87b03c1fda14dccc38a671e3c1f1c31a7a0db94f4471170aeb1bcb38ccdd806234ef236c2f2b24f74cf818836d7f9f8dc9a8868bcf7ac6a6965e140308a1301b9bf3e58a72bf5cef24093c4c02ad7a530bc38f3d46ca766d96a48759e89b534ecc48f9d756bace2e0f0bf4969ee55972759016c99af23735f748efad022411a658cf1d8768dee44b804566232ba0a651c67bb5248b4784de63b941ca67f8c344fc9d76d4e8f2421f36eb7eb45cff3b27ba0dad1e5719fe58279431f97885568e819406eeba61cbc26bac58e45da667a62f7cbffc737444643fac5162e9b1b5d4afb5834afba4b1ad2fee9252efadca17db67f26b66159f097188b73bf449bde96eb88ad9f4dede62b6d061eb5e94a9b2700,
    nat_lit 0x9bf0fc9edad345e002fafe2df3a78c6567e1af9ab38df7c5ba3d7e59d817050a04e545e99ae973aee53d477464299e1c8afd3d14d95a9db5a8dc3c571dca7da6345887f6af9c0d5cc8c994076483b43c87dd663b9ff7b3e5025f3798dd973c5845164c6e5d5b055f777172c4964414b7d25918f249e3b109cc2eaa168fce45f4ec838b806e6e4f26c6364bc03969021c9d895a2828d0c5128f7726ea01d10927c4c83a9753790bf5ca7ac9e5e7acecb8b5bddc4f1d5105d2218c7134e36477a3622755182e3424da01819735404c88deeea04e54fc37c5aff34b4e24f14ca535a059bcb141685c091d4dc355d20398729311678ec5b6d00e81c07dd6380cac47fb29b38c5a0b2c00ae6320a5433ccae53c5b41682377b331e7d128d362495c7c672a7f30e8f46ecf71419362d3eec0ad1e6cae0fa628e044de7a647194945d3b08c5fb28ba9499350c984e2a3b7fae80bb47a2893aebcc98cf3c2a7b4d5d2cdcda6c9b3ca18942660aadc471587fc098ef7c6c33d9c2334a3fcb7fac37d42bcc6941802d187e3e9bf30bf5521c394b0778ff4e9fa3,
    nat_lit 0xa39f10658b9b6255df95b8b89b34a57d7211874f6126b47d83e15dce583ed82428889942815320df1c2b9637ddda8518af52a70b919598a2757fe1fb5aebadab5e96e5dd11c3cfafb29f29221c651737c4caa748661b11f42a2c999c815f56facb5c5de3bb9c5f71095394e3da5f5d510851d730a0bb98c969a146cf8a8e0e6378219ea8f053792b7dc95d6077983957531858c7fa4c1302d78d2884e99f4c87b08fff8f10384ea819d8b9557a347886a50ffa7b24a8a71be7cfadb68df854c1cdcab5160e9fa5bfc6042b5441aaf9245fa08f912059d2b44664b90b61f56d44ffc9c8a48f64fd6cafc85d7d7c3f8aa9acfe6b55553cfaefe063730366d1923921b11cbb6ed46785b9e044c1ba561951fcd025a1bf13a5d4b70cd12f5341479e9a375372b27c38c87a2bda8b32868ba1aecfb36caba9b3bca40bd654727630be12618bb28f0d6ebb3995cff499bbc4d9a5dc0778f64dd3fb64d991285bf3099e9b1b43f78fcdd6b4eb68ac8100ce22dcbbaca0384adc94ab84fcb9270ad187b40da25adc8b88541db20dd460b25068d6203eb26b80,
    nat_lit 0xa52ed4207771fe10aaeec140f1ad3dbd0825900e4c43e714b6fa4a11c6f22b6d55797ff178fe4d8734473eb6d2d75798ecc87a3d69010eab10f14b9007395c00ee560bd35c587b22ce6d2a884ff00aea7554c44ee89d81064d30d531dcee8553086638d3f5e60939db8c6a0346944ff22dca6c0e585334ea393b8272673e4e36537bee130b7f0187d836e8749cc6b796fbbf9ae01cf0512285e8a027e6f6186f97fe23267d68dcd64095e8087bcd0c5966dc78db6ae0a9ad627e603ae48df6194968985ecdfb6e37c3db386a774a54a2a1a21b1d52a34ec6c65129bde8bfc33ba8a247bfdd72f1cc40c0067311afd9049489e9a6870fe8767c1f83fa4aeda17659488082decbd6e41558fd624c5dedf3a692a17adfccb26087fa89f4dffdc097feaf9bbd85c940e3b5f2155cf742e6088e3feee16dcceac8f86a9d9471f747ed32136316422791a3494999daaae1746c07e962527c9558e717b46e118992f9db3e1ae1019e7f1627c0fe625876fd97d7a902d20dbbe2af06803d8b07a5db2a5bd52305bb611aee92a248af996775b70b1bbfb611ca,
    nat_lit 0xad828426ae5d4174e86ceb9f8ca588787a5fa359d5ebe9e4de2b6c7a6d45b5255b12b0420905457185cebe00feceadbcdcdd7d57670c4cfb1273618d7c978ff82099b0765575e52884dd21ecfd00eb20381417736574fe074e980289c8f6cef1f721e5b8a69cef96ecc0fc0fe410c2f08089014320665d7f62f1bdc861361f782a265e111be3efd94c487542f4b0050aa54232e999d8e117abd9006d2733fb343cca5d3b0852c31487ef66178f4e0856001918538ff5c740828def1253ae72cc4fa5e239bec50d345e7e4b7059d64d38de48a951e3613261439724a5c93ac55f57d2defd82911ed4f8bdd4b55328a68739dda74f6029e5f3b200b5803aa9642fac8584c79c41c7ff551f533b1ee3363730c46123f5e499fbcab68cd402e3f2ba8a8fed91817caaf6ba0f52bb028a12dc5335a55a664a28a1bf465b01adf8c8b89426facff2a67c3dede65c202ec29013177c0e169f1e656afa054964f1a2d45f0dc332b06a8a5a0ffd5e63aba3dcb9a275b9a6b3388fc80a1473ae858e9d36e9e3dda4a89e7c889cc012380c07c18bc520d7c90000,
    nat_lit 0xb021e13d599eef012e1ee92c8ce4708b43015c4572bc1614e5d6a30074635e270e6ff97af49c7b27be57df75d66318fa732cf7c3169d35ac427bff175369b98fb6ac9f841144a957803ab0a32593915ef8dccd42a6e9314ab757f0670911f8251c38f53781bd8aab1c80e55e368841ced224ec9a8964824d4ff7fd9dccc83dd0d7c935e926f3d7963e537f352f3bffb3398dc60a65c42760dd42df06ba5c0993db26b91d102860d97b96502e572ef882a5b06395961756e5be0bf4e33047cd0495f013446dc373424182351099efc3da872534f0ab8fc10689ec96076583917f81c754af7c9f75372094d57ee089a11cb003fb6c1bef56c53dbc35aa0b6c0b34bb48341a860e8787f8507c01199509d2c0bdb8ef5873cb11612a4cd2fcffaf62b5a25964366c916c2ed56aa9a1831f5063bd0ef72fe65ab1c36aa32c37b33d8a79871f88036a2bc688275f49b09472fb114fe14f29a252524ad6f83476a3e74c0fbdbb05b39269cb7e3dbbb3372f9af90606131c7a370caddef73be20af79486452e9234f4fd75d062ddb380e65d0921945290e000,
    nat_lit 0xb51817751df885028efcb390bb4f6d12bb7f27c77db4d4a79568f1f66adc0f69840d319c520a4d11884b208a6b36af0f689fa07f61576da35b1381c766065a5923e9982edae937a4024c48abc74905e0a88368d5d6871c232e4cbcbc8f27f1d4f1c6d3a2f8d8f284235411bf81d71c3368ffd4c678b79fa3c8363471511d024e082904b8f56497bb5fb853c16c169f86759aefb145b1df635dc0c794b79a1b01f5646281e247848b7e74cbd327a37135c1512939011e55ddbd69063d959449b78dbe84beefca11e72a80a07b7cb6964dfc3c28f0f617b4b659552c93dc0f95bb37f293ad235a0b911a3cbb12f6c95d0aaa9ed697acb7f58683414d6515e94fd5056c35ac2cf95ec870f21cd35c3e3f65da60571bbbef60de43782a09df79c9272714d823c3958b6a0c40ebf8918a78c4360d852b7a34e95e92435e4893c4765cd7ce1f8f7cfa1e4d1b964425bd25517162581cef243d9f55955cb93145c990098adcfabb0d34df273043c97a26c1bdddfdeaaac159cf90afc47f514bab1e49862be31e1e728445ad3875cd8956989878d689442320,
    nat_lit 0xba70e3ce7c39c81c62197533b2236757bfa6c904ffd467046b847aa477fc2b783478f2e4c9d39ec78f266a0b55f3fa9bc9b8d899831b4c584f83d42f304dd2b72a56e387405a40abea217dc05aab39b0cececf66246636723c4a2dae4742a7f7bd1c858e920db0539b03c1585e0e6425d803917ea2cb282a105dbe372bdea0abdd4fe078ca960a135f9f87f1422171a3d71e4150c0d275b4fe713dc00438247e58df29fa61df6f11019c985c0bcd2a19d2cd866954a1031e006b67069c7f085f5b9b487c8a5f707d86d7e7030d154687dcc371a650104821eec94fbf135f8260ad993b339e56cebf2dbf6b9e74d7070197fc683f362db583c85368bf6b5c0a52c1d98c62e160be939e089e786088dc7389114ab7a17066334343bc77c7e33880c71cea93e713ce5ee2941552667be31cc9f496fa79d1d7304793e409db8e258b66316e4805417088fa40536bb985c7150872a6fdb946bdc0361dcd117331213baf255e932f13d6c9bc57850bb2b8fdae4a048d5e80dc927655f3edbc3f4c1ac838cb20241047d3dd28439dec1e256abda8d0b78372,
    nat_lit 0xbb341653ae8f326f58e76b1b88d3780734119eaf16a633a0120e0e9d4597f0f103a1ee5edeb0df9efacc687466a47af21962b67fb6832c5d30f6fdd2a28612e55c1490e19510628bc3e292938a8be2a0562186d5d914ea6c219fa804e307c0fab97e353671b7289d6771ca058a6eb0e40888030f12aac9b6979ffc836ef2c915f6a77d622cb691ac7cf74d461bc9bcf0150eff1b20cc2f322b8c33ed3937d4b96ce0cfa573253c4949a2dc2d562352768135d45635e5f4d0e439d6da0631b35d7cf050ce37933d676538dafb9b7640a8a75c19baa41604d81a3572657dfe258e97856546f8704096cfe9ed685817360746976f42c757a7c2e02023a598ccfab6f4a1af170e9c00e10b4e7ba30982eb362ecce04cd1d0ac78fcc3f3aa0ff23e1f1a3455ffe4a6e0664516faf37830dfe389d0582262ce7fdca9f0ded363fe3906950da36314418335c78c049132391c522fc8f50556de6cbc02e20abe70e1daf7dbf8b1956dd9a71d57cd40483019990c5c3ceb3ac6b94390e2c9923459881688c733e1852db693995e7e98ada81be3306efb2ab000,
    nat_lit 0xbf15e6480f0010709b8d5434fa8c4fa0cc967337a86e8edc9cb146c446ba77db2e0bd3db22740ed8fc2d027b52bbe327acc008ba5ce7a7e57bff3a91fea04d6d595acb80ac1be04ecf326e3de9e026e18afc7d4a32e89f62c03b46c230961caa7f296f2e1722bfc4ca6205e4c4c8378f9c98a7223e516727168e616b0ad11109d6b41ba528f29db6add66fe2bc2cc0a2a1c755cd22aae0304e939fcdb13be3f3844ccc882912c0969e39ee6d5e0180de6b302c47dab89a2f8ddcb3c9964fc271dbe22ab4572297164b7708db28691fc32954ecf2a3b34c99f3ac3f6f0a2d59a63b0c8f361e6be4fafd0b3f5230e323f216e82af6a3ffc3b02e7ee4492657c526cc41af739f1b9c463b95e28137e742aafa85aa351d786eb0e4bf7785a0b7740f391e4abefd54874e175b861e2381b57755407bdddfe689bb4c5e3aa3bfa711319d7ae10d09c777033b472be81ab28576d77a96a5fb17268b073daa3a363f23739d7bd4687b98dac8702b1e914184a1363ba40fefb2a4afd52cb01fb2027b3a810f31e551a80405eedff9f2a0d97e2b94c4699a1b80,
    nat_lit 0xc32365c9aa7b6cac7c9e9dbe5a080990efadd886a4d9e25b6e714ce0beb016fd926559012efa7d2e550e78e73c423070db8a3626e47bbfb57f482d81ce99b55f53369fc369f764d1c231705378a4822ee042d28f72f076f9653c46ff471b5ce11173ff9d17d69e438cb3b93d1d4823bb74113df1c064952f0542ecbaf5099078fe45df74210bba136491c018537f602d6d42f4b593672ad7dbbebcd5ee2fdedc47058c6802eb4bcbd89137a1b545d6ecac75fba1f7b5b7210c1923200e814e3df0fe0e57f99b65c78473d161479c47b9ba88cf5b0c429f3a95b1813304c95cb3edfed5780e93b17426eb964067c44cd1a90a751b62b9e85ad685d29916221e68d90d1c4cb0a2012a3e4d0a5269b9ab1fa553641be9b7fdd4fb1e624a125d7e2d317d3030497a0f382ab77b8b9a83b9b10a07d838d98f794223bc939e9bd73771a0f724a64dbf0c6caf12a20ec834b7dce77212e9c77145ad9bacf6f839ca878d317ef2aff7b3084c13ddb34674a89c06ad5273ddb51a5d4745efe725a0e6d3a9197e358631cda71dc0e6fd3710553e94578140dfd6,
    nat_lit 0xc404285c4228fa35d3c6b65137a36d39c4c537edbba74d818dd4248d6845e26b58316c4169db4762d960ab498715cb983b1ea6ab60b9d81e73c22907fb90710145f933fd3e2eb5c31005a5d810d594f8ec1018ac4d0cb0140459ad88c2134e9e7d65bc76fd86deaca5759a9663c9cca9bf4d409eee2a251cf0ab2e46ec77932bccb2303f1aa9a2d82e6bbf4eaf8414b682987326c109a134eaad7cfe4aa91092a03ab1286969b389c9b2e19ba35946ca5a9c787e3d9f46d7dd13deecf18449ade6b39177dcfb9b62de18070b9c33b6133d7efcaa6b43af2f60210258c7088a2e325495277ecd8e2f1a3036dd92c7b39ca5e6fcdfb36a5cbd0f299289f78038a1657533dd9d9ba91434fc28e6d6b3eca697341f43d8721e0828b444263b6ac56060daf7570eebc606e2c12a2ce46ef7a1344e75b54bbb866bf83a34eea72c659a0a81d303bb79d62f67c53d6edd420566eb332e66af88d4914249f05a39efc996823ca5f2ade50b383305dbcf93defcc3cd72e69ebb022b758cd8d9bfaf368bec4b7916f59dc20528225cedc4cf3f5b796e723c7d18,
    nat_lit 0xc7d2ae579d7975cf447051910be91dcff8e3bd4218331737e1ec477b6f11953799e6008eb774cde1a9294ad22a5e9b501dab8c2e3de2de866ade3e99640eeefc8adc3dd9bdb28ed70fcca71507dadfe7f2a3b6e096e904036d419e4a76ed7d256a124ca7efff11d99794018c81e75ac84d50707fb00ccc54214950b30a22617a84987eadbe0ede773e121637597e712fc9f93d023b4d48b42eb45cca4ff319cce47e9154feb5905972a42b885ecb1ae9f13126f19be1ee42b926600e8e5c2a2689c467e58857a540aaabd59453e893795f25615d75559810ba071aa60a1c146d6f1d6fbc8c593a6aea7b20a31e8af693f71e0a9146c88f7c0caeed8098255efaa26dd54ce62642b42a5fc0c8646b7d97e2fd770028e6edd343f3a0bbd408d3795a52868c4b36a4979cd0a4a4417d1f2b13cb4a032d8aca2f97e88c62b2e88f8e3ee6748d346e3227d3259d0a465168f25c0bdefaa52327031f6a835c1be04459312db1a0e11aec50099a044f41da26fd4f107e95221da0045840b023e30b9460721f9d77f4a1a288cc376934efe3678ed2b1080000,
    nat_lit 0xc76e79d2381017d7d2998fdc571c1959a9b5fd7b0dc65659d5285393d9c8c64edef0f88368c3802e29774a74e5822aead127e7cba521b8b021d8c1bb556bf24f2862ae4d46acc4c727e610f3dadf0ae3933b6c6c36b186664452cc33ba5e95625ba45613511c9fe74de890655fddaf38912e093d242b753483212c3200620b16984f9983ffdeab4077612203d54808cf0d917a3ea0e10300d896bf15252e6cb1fafbb51a12211dd34fa401c5b7b2d8445e357e550a9990b787dc32dd40245894d6f55b9396fc98d495a3341628915b297679141fa2c42f1fafc92b003196cfea27c8c0d595465bbb812222d01d9f7cf21b42489c048d7084bec7fd90f1503d4e9546168513b89eadd69d0859479bba0f3b11126ba09492a358ea7454545a5a6ccf80f5549a47784856fe7c4b87772911c5e86334d61b3b2be45109c3b060f221832edfe8cd1a43657032fddd8c932b0cda720f7b7f3bce160f9dc7448b57a738f1d206c591a5523bf411d5c6c8f5b53813bbd4d2035be11ba87e1f7726106652020301926979113293434ecd8c5ad9be33d9bd8f70,
    nat_lit 0xc9946561a28191122942ae1e86fe0de313cdfb9b5454f5461067779c2fb514a84eee24a0108f9fce5fe01ed15b87fb263a503ecd8ef8a991cf2ac708deff9ddb0bb27c7cb48d7585e434245b89278714e780e3b92e5f434c66e8cd3f37e0b184e76a9eda2ad2cd46b80db56701e591ebb1991ff8f2bb9c8a3ecf2049c2f5b4b1993ceaca8473ff1805a158f49f0cef7385cedcdc3db05ffecac9cd3e9ccf1f60fd9a39d329415214a8d03bf6d8cadcf94633159f102d871a99ddc5adbb3144ed05f43edb813a6e50087f31ace7e7d207ef8f5b7b13fbcb96aeaece5b048d4c43dd3f1b6c73d45c9fa388e2f3c1e392e421dd3a12cbd067d33132230ef2efad1ce15b246e5f49063e38e3136444b165b7dc9e46e9858c89c3e51e844fc1ac28a9a06451129dcf44324f7b51e2f2860e863330f56d971d34b20431da9d4e1b5ee27ec81313fd452aa1f75d79f7b7ba29307fd79ff2b6a4763bf720a0ec1bd3f9b455b7e5ffdc9d4a781e56b0a22bb2da135a90903012e86c21799aebce34dc8319ad63df4a80cdb72259d6aec7f3df4e9cb3d2274ab0,
    nat_lit 0xc9e8b1b6fcd693bb23b1bb2dbcd8402e218f05296fcf1d80447c58154ead2dbb87539f6c0c13c5a2ee4f39abc2d3f902be3c95f1a155e510a8c0b6ceeaaa08941dc6ea17314e3b5f520c5d58ecc8300a8893fcf3e098c1729fe9174113dc138c3d4b558239c63a8cc2758473c13af7290009674a4fc2fa8552e7315de3068af00e563657a3e2c3b4f990240f86bcc719186367293e9cd9519d747d84e46b6c56ae1af974a8a33109cfc20db8899003ea4c210330c6aea4d8aed9c3f6109661a87328fbf070882bebcd4de86ba8f94e6ecaf50db5fda4519a99ee6b8356b3223c3f6e450b4c67cb5471a09c7bd57ddd09056886c8d5d95851e58d274685065b6638f037fcf10fb885be603026385e0d94ff7149408e74937e5daf0b86fde3a8d0d878c9f1acb312692938a2b4b1f104049fe882b9b95a0a7c9470b02f700e6279e5ec9770fc3bcca1bea9735bee32e3074fea515e31a6c797c85b7646f95980a22be9d5d0c5ab68139011427a7c4e53dd72735b80a49b0b18cdf49c7a45a1637b44271c99b25af1e2c6640350c66aeffea537b8a1b8,
    nat_lit 0xcbb4f7809bf9ec4fabd5709b49196331db28d80f10568c2c8af17e7fba0ef354e73ba82b2a3dc7ac5784e2acd1334cddd3a6d9531c245fa4e95e8fc36d060483c78837408e1a5a3d95030bceb6964808bef113c7182d2e18406f9fb856da6632d1e9f6b596bdcbaa11633f59127e1fcdcd4723ead0972aa6ee0c07722accb873412d882e445f652946232ff989321d3683f48c06bb1c4cd6cb65d9c985ad0039a96a2929817e29fee92cb770b9d4da033f6aa40879b6d9b7346a84ddcaa1f956e993141f44d1e9357af4deb771965c98d0ffb751e7afeebca7d44af24a5673b0408cdce6a462e1ae7642e83f323ac1cd7fdd3b4d68da43265dbd3d58d173047472a7aa8f6992d288442e2a8bab37064ad1b4be01689e95e67b72d725b8303da8371d8a79f93672acb06cb151c873e0944d6e13b7024bd0e1631068fc03b9672f0b673e6d7394cc441ddb478f9aaeab1c12cc795bda89b95520be62b486bc22f49266e028698762b75549e24a90b18530e9068a88b13ab10f8220d06e1f1cc60e0a41a2e9ceeef645b7b0c359705e9ccc92505530ec,
    nat_lit 0xcbb4f7809bf9ec4fabd5709b49196331db28d80f10568c2c8af17e7fba0ef354e73ba82b2a3dc7ac5784e2acd1334cddd3a6d9531c245fa4e95e8fc36d060483c78837408e1a5a3d95030bceb6964808bef113c7182d2e18406f9fb856da6632d1e9f6b596bdcbaa11633f59127e1fcdcd4723ead0972aa6ee0c07722accb873412d882e445f652946232ff989321d3683f48c06bb1c4cd6cb65d9c985ad0039a96a2929817e29fee92cb770b9d4da033f6aa40879b6d9b7346a84ddcaa1f956e993141f44d1e9357af4deb771965c98d0ffb751e7afeebca7d44af24a5673b0408cdce6a462e1ae7642e83f323ac1cd7fdd3b4d68da43265dbd3d58d173047472a7aa8f6992d288442e2a8bab37064ad1b4be01689e95e67b72d725b8303da8371d8a79f93672acb06cb151c873e0944d6e13b7024bd0e1631068fc03b9672f0b673e6d7394cc441ddb478f9aaeab1c12cc795bda89b95520be62b486bc22f49266e028698762b75549e24a90b18530e9068a88b13ab10f8220d06e1f1cc60e0a41a2e9ceeef645b7b0c359705e9ccc92505530ec,
    nat_lit 0xc9e8b1b6fcd693bb23b1bb2dbcd8402e218f05296fcf1d80447c58154ead2dbb87539f6c0c13c5a2ee4f39abc2d3f902be3c95f1a155e510a8c0b6ceeaaa08941dc6ea17314e3b5f520c5d58ecc8300a8893fcf3e098c1729fe9174113dc138c3d4b558239c63a8cc2758473c13af7290009674a4fc2fa8552e7315de3068af00e563657a3e2c3b4f990240f86bcc719186367293e9cd9519d747d84e46b6c56ae1af974a8a33109cfc20db8899003ea4c210330c6aea4d8aed9c3f6109661a87328fbf070882bebcd4de86ba8f94e6ecaf50db5fda4519a99ee6b8356b3223c3f6e450b4c67cb5471a09c7bd57ddd09056886c8d5d95851e58d274685065b6638f037fcf10fb885be603026385e0d94ff7149408e74937e5daf0b86fde3a8d0d878c9f1acb312692938a2b4b1f104049fe882b9b95a0a7c9470b02f700e6279e5ec9770fc3bcca1bea9735bee32e3074fea515e31a6c797c85b7646f95980a22be9d5d0c5ab68139011427a7c4e53dd72735b80a49b0b18cdf49c7a45a1637b44271c99b25af1e2c6640350c66aeffea537b8a1b8,
    nat_lit 0xc9946561a28191122942ae1e86fe0de313cdfb9b5454f5461067779c2fb514a84eee24a0108f9fce5fe01ed15b87fb263a503ecd8ef8a991cf2ac708deff9ddb0bb27c7cb48d7585e434245b89278714e780e3b92e5f434c66e8cd3f37e0b184e76a9eda2ad2cd46b80db56701e591ebb1991ff8f2bb9c8a3ecf2049c2f5b4b1993ceaca8473ff1805a158f49f0cef7385cedcdc3db05ffecac9cd3e9ccf1f60fd9a39d329415214a8d03bf6d8cadcf94633159f102d871a99ddc5adbb3144ed05f43edb813a6e50087f31ace7e7d207ef8f5b7b13fbcb96aeaece5b048d4c43dd3f1b6c73d45c9fa388e2f3c1e392e421dd3a12cbd067d33132230ef2efad1ce15b246e5f49063e38e3136444b165b7dc9e46e9858c89c3e51e844fc1ac28a9a06451129dcf44324f7b51e2f2860e863330f56d971d34b20431da9d4e1b5ee27ec81313fd452aa1f75d79f7b7ba29307fd79ff2b6a4763bf720a0ec1bd3f9b455b7e5ffdc9d4a781e56b0a22bb2da135a90903012e86c21799aebce34dc8319ad63df4a80cdb72259d6aec7f3df4e9cb3d2274ab0,
    nat_lit 0xc76e79d2381017d7d2998fdc571c1959a9b5fd7b0dc65659d5285393d9c8c64edef0f88368c3802e29774a74e5822aead127e7cba521b8b021d8c1bb556bf24f2862ae4d46acc4c727e610f3dadf0ae3933b6c6c36b186664452cc33ba5e95625ba45613511c9fe74de890655fddaf38912e093d242b753483212c3200620b16984f9983ffdeab4077612203d54808cf0d917a3ea0e10300d896bf15252e6cb1fafbb51a12211dd34fa401c5b7b2d8445e357e550a9990b787dc32dd40245894d6f55b9396fc98d495a3341628915b297679141fa2c42f1fafc92b003196cfea27c8c0d595465bbb812222d01d9f7cf21b42489c048d7084bec7fd90f1503d4e9546168513b89eadd69d0859479bba0f3b11126ba09492a358ea7454545a5a6ccf80f5549a47784856fe7c4b87772911c5e86334d61b3b2be45109c3b060f221832edfe8cd1a43657032fddd8c932b0cda720f7b7f3bce160f9dc7448b57a738f1d206c591a5523bf411d5c6c8f5b53813bbd4d2035be11ba87e1f7726106652020301926979113293434ecd8c5ad9be33d9bd8f70,
    nat_lit 0xc7d2ae579d7975cf447051910be91dcff8e3bd4218331737e1ec477b6f11953799e6008eb774cde1a9294ad22a5e9b501dab8c2e3de2de866ade3e99640eeefc8adc3dd9bdb28ed70fcca71507dadfe7f2a3b6e096e904036d419e4a76ed7d256a124ca7efff11d99794018c81e75ac84d50707fb00ccc54214950b30a22617a84987eadbe0ede773e121637597e712fc9f93d023b4d48b42eb45cca4ff319cce47e9154feb5905972a42b885ecb1ae9f13126f19be1ee42b926600e8e5c2a2689c467e58857a540aaabd59453e893795f25615d75559810ba071aa60a1c146d6f1d6fbc8c593a6aea7b20a31e8af693f71e0a9146c88f7c0caeed8098255efaa26dd54ce62642b42a5fc0c8646b7d97e2fd770028e6edd343f3a0bbd408d3795a52868c4b36a4979cd0a4a4417d1f2b13cb4a032d8aca2f97e88c62b2e88f8e3ee6748d346e3227d3259d0a465168f25c0bdefaa52327031f6a835c1be04459312db1a0e11aec50099a044f41da26fd4f107e95221da0045840b023e30b9460721f9d77f4a1a288cc376934efe3678ed2b1080000,
    nat_lit 0xc404285c4228fa35d3c6b65137a36d39c4c537edbba74d818dd4248d6845e26b58316c4169db4762d960ab498715cb983b1ea6ab60b9d81e73c22907fb90710145f933fd3e2eb5c31005a5d810d594f8ec1018ac4d0cb0140459ad88c2134e9e7d65bc76fd86deaca5759a9663c9cca9bf4d409eee2a251cf0ab2e46ec77932bccb2303f1aa9a2d82e6bbf4eaf8414b682987326c109a134eaad7cfe4aa91092a03ab1286969b389c9b2e19ba35946ca5a9c787e3d9f46d7dd13deecf18449ade6b39177dcfb9b62de18070b9c33b6133d7efcaa6b43af2f60210258c7088a2e325495277ecd8e2f1a3036dd92c7b39ca5e6fcdfb36a5cbd0f299289f78038a1657533dd9d9ba91434fc28e6d6b3eca697341f43d8721e0828b444263b6ac56060daf7570eebc606e2c12a2ce46ef7a1344e75b54bbb866bf83a34eea72c659a0a81d303bb79d62f67c53d6edd420566eb332e66af88d4914249f05a39efc996823ca5f2ade50b383305dbcf93defcc3cd72e69ebb022b758cd8d9bfaf368bec4b7916f59dc20528225cedc4cf3f5b796e723c7d18,
    nat_lit 0xc32365c9aa7b6cac7c9e9dbe5a080990efadd886a4d9e25b6e714ce0beb016fd926559012efa7d2e550e78e73c423070db8a3626e47bbfb57f482d81ce99b55f53369fc369f764d1c231705378a4822ee042d28f72f076f9653c46ff471b5ce11173ff9d17d69e438cb3b93d1d4823bb74113df1c064952f0542ecbaf5099078fe45df74210bba136491c018537f602d6d42f4b593672ad7dbbebcd5ee2fdedc47058c6802eb4bcbd89137a1b545d6ecac75fba1f7b5b7210c1923200e814e3df0fe0e57f99b65c78473d161479c47b9ba88cf5b0c429f3a95b1813304c95cb3edfed5780e93b17426eb964067c44cd1a90a751b62b9e85ad685d29916221e68d90d1c4cb0a2012a3e4d0a5269b9ab1fa553641be9b7fdd4fb1e624a125d7e2d317d3030497a0f382ab77b8b9a83b9b10a07d838d98f794223bc939e9bd73771a0f724a64dbf0c6caf12a20ec834b7dce77212e9c77145ad9bacf6f839ca878d317ef2aff7b3084c13ddb34674a89c06ad5273ddb51a5d4745efe725a0e6d3a9197e358631cda71dc0e6fd3710553e94578140dfd6,
    nat_lit 0xbf15e6480f0010709b8d5434fa8c4fa0cc967337a86e8edc9cb146c446ba77db2e0bd3db22740ed8fc2d027b52bbe327acc008ba5ce7a7e57bff3a91fea04d6d595acb80ac1be04ecf326e3de9e026e18afc7d4a32e89f62c03b46c230961caa7f296f2e1722bfc4ca6205e4c4c8378f9c98a7223e516727168e616b0ad11109d6b41ba528f29db6add66fe2bc2cc0a2a1c755cd22aae0304e939fcdb13be3f3844ccc882912c0969e39ee6d5e0180de6b302c47dab89a2f8ddcb3c9964fc271dbe22ab4572297164b7708db28691fc32954ecf2a3b34c99f3ac3f6f0a2d59a63b0c8f361e6be4fafd0b3f5230e323f216e82af6a3ffc3b02e7ee4492657c526cc41af739f1b9c463b95e28137e742aafa85aa351d786eb0e4bf7785a0b7740f391e4abefd54874e175b861e2381b57755407bdddfe689bb4c5e3aa3bfa711319d7ae10d09c777033b472be81ab28576d77a96a5fb17268b073daa3a363f23739d7bd4687b98dac8702b1e914184a1363ba40fefb2a4afd52cb01fb2027b3a810f31e551a80405eedff9f2a0d97e2b94c4699a1b80,
    nat_lit 0xbb341653ae8f326f58e76b1b88d3780734119eaf16a633a0120e0e9d4597f0f103a1ee5edeb0df9efacc687466a47af21962b67fb6832c5d30f6fdd2a28612e55c1490e19510628bc3e292938a8be2a0562186d5d914ea6c219fa804e307c0fab97e353671b7289d6771ca058a6eb0e40888030f12aac9b6979ffc836ef2c915f6a77d622cb691ac7cf74d461bc9bcf0150eff1b20cc2f322b8c33ed3937d4b96ce0cfa573253c4949a2dc2d562352768135d45635e5f4d0e439d6da0631b35d7cf050ce37933d676538dafb9b7640a8a75c19baa41604d81a3572657dfe258e97856546f8704096cfe9ed685817360746976f42c757a7c2e02023a598ccfab6f4a1af170e9c00e10b4e7ba30982eb362ecce04cd1d0ac78fcc3f3aa0ff23e1f1a3455ffe4a6e0664516faf37830dfe389d0582262ce7fdca9f0ded363fe3906950da36314418335c78c049132391c522fc8f50556de6cbc02e20abe70e1daf7dbf8b1956dd9a71d57cd40483019990c5c3ceb3ac6b94390e2c9923459881688c733e1852db693995e7e98ada81be3306efb2ab000,
    nat_lit 0xba70e3ce7c39c81c62197533b2236757bfa6c904ffd467046b847aa477fc2b783478f2e4c9d39ec78f266a0b55f3fa9bc9b8d899831b4c584f83d42f304dd2b72a56e387405a40abea217dc05aab39b0cececf66246636723c4a2dae4742a7f7bd1c858e920db0539b03c1585e0e6425d803917ea2cb282a105dbe372bdea0abdd4fe078ca960a135f9f87f1422171a3d71e4150c0d275b4fe713dc00438247e58df29fa61df6f11019c985c0bcd2a19d2cd866954a1031e006b67069c7f085f5b9b487c8a5f707d86d7e7030d154687dcc371a650104821eec94fbf135f8260ad993b339e56cebf2dbf6b9e74d7070197fc683f362db583c85368bf6b5c0a52c1d98c62e160be939e089e786088dc7389114ab7a17066334343bc77c7e33880c71cea93e713ce5ee2941552667be31cc9f496fa79d1d7304793e409db8e258b66316e4805417088fa40536bb985c7150872a6fdb946bdc0361dcd117331213baf255e932f13d6c9bc57850bb2b8fdae4a048d5e80dc927655f3edbc3f4c1ac838cb20241047d3dd28439dec1e256abda8d0b78372,
    nat_lit 0xb51817751df885028efcb390bb4f6d12bb7f27c77db4d4a79568f1f66adc0f69840d319c520a4d11884b208a6b36af0f689fa07f61576da35b1381c766065a5923e9982edae937a4024c48abc74905e0a88368d5d6871c232e4cbcbc8f27f1d4f1c6d3a2f8d8f284235411bf81d71c3368ffd4c678b79fa3c8363471511d024e082904b8f56497bb5fb853c16c169f86759aefb145b1df635dc0c794b79a1b01f5646281e247848b7e74cbd327a37135c1512939011e55ddbd69063d959449b78dbe84beefca11e72a80a07b7cb6964dfc3c28f0f617b4b659552c93dc0f95bb37f293ad235a0b911a3cbb12f6c95d0aaa9ed697acb7f58683414d6515e94fd5056c35ac2cf95ec870f21cd35c3e3f65da60571bbbef60de43782a09df79c9272714d823c3958b6a0c40ebf8918a78c4360d852b7a34e95e92435e4893c4765cd7ce1f8f7cfa1e4d1b964425bd25517162581cef243d9f55955cb93145c990098adcfabb0d34df273043c97a26c1bdddfdeaaac159cf90afc47f514bab1e49862be31e1e728445ad3875cd8956989878d689442320,
    nat_lit 0xb021e13d599eef012e1ee92c8ce4708b43015c4572bc1614e5d6a30074635e270e6ff97af49c7b27be57df75d66318fa732cf7c3169d35ac427bff175369b98fb6ac9f841144a957803ab0a32593915ef8dccd42a6e9314ab757f0670911f8251c38f53781bd8aab1c80e55e368841ced224ec9a8964824d4ff7fd9dccc83dd0d7c935e926f3d7963e537f352f3bffb3398dc60a65c42760dd42df06ba5c0993db26b91d102860d97b96502e572ef882a5b06395961756e5be0bf4e33047cd0495f013446dc373424182351099efc3da872534f0ab8fc10689ec96076583917f81c754af7c9f75372094d57ee089a11cb003fb6c1bef56c53dbc35aa0b6c0b34bb48341a860e8787f8507c01199509d2c0bdb8ef5873cb11612a4cd2fcffaf62b5a25964366c916c2ed56aa9a1831f5063bd0ef72fe65ab1c36aa32c37b33d8a79871f88036a2bc688275f49b09472fb114fe14f29a252524ad6f83476a3e74c0fbdbb05b39269cb7e3dbbb3372f9af90606131c7a370caddef73be20af79486452e9234f4fd75d062ddb380e65d0921945290e000,
    nat_lit 0xad828426ae5d4174e86ceb9f8ca588787a5fa359d5ebe9e4de2b6c7a6d45b5255b12b0420905457185cebe00feceadbcdcdd7d57670c4cfb1273618d7c978ff82099b0765575e52884dd21ecfd00eb20381417736574fe074e980289c8f6cef1f721e5b8a69cef96ecc0fc0fe410c2f08089014320665d7f62f1bdc861361f782a265e111be3efd94c487542f4b0050aa54232e999d8e117abd9006d2733fb343cca5d3b0852c31487ef66178f4e0856001918538ff5c740828def1253ae72cc4fa5e239bec50d345e7e4b7059d64d38de48a951e3613261439724a5c93ac55f57d2defd82911ed4f8bdd4b55328a68739dda74f6029e5f3b200b5803aa9642fac8584c79c41c7ff551f533b1ee3363730c46123f5e499fbcab68cd402e3f2ba8a8fed91817caaf6ba0f52bb028a12dc5335a55a664a28a1bf465b01adf8c8b89426facff2a67c3dede65c202ec29013177c0e169f1e656afa054964f1a2d45f0dc332b06a8a5a0ffd5e63aba3dcb9a275b9a6b3388fc80a1473ae858e9d36e9e3dda4a89e7c889cc012380c07c18bc520d7c90000,
    nat_lit 0xa52ed4207771fe10aaeec140f1ad3dbd0825900e4c43e714b6fa4a11c6f22b6d55797ff178fe4d8734473eb6d2d75798ecc87a3d69010eab10f14b9007395c00ee560bd35c587b22ce6d2a884ff00aea7554c44ee89d81064d30d531dcee8553086638d3f5e60939db8c6a0346944ff22dca6c0e585334ea393b8272673e4e36537bee130b7f0187d836e8749cc6b796fbbf9ae01cf0512285e8a027e6f6186f97fe23267d68dcd64095e8087bcd0c5966dc78db6ae0a9ad627e603ae48df6194968985ecdfb6e37c3db386a774a54a2a1a21b1d52a34ec6c65129bde8bfc33ba8a247bfdd72f1cc40c0067311afd9049489e9a6870fe8767c1f83fa4aeda17659488082decbd6e41558fd624c5dedf3a692a17adfccb26087fa89f4dffdc097feaf9bbd85c940e3b5f2155cf742e6088e3feee16dcceac8f86a9d9471f747ed32136316422791a3494999daaae1746c07e962527c9558e717b46e118992f9db3e1ae1019e7f1627c0fe625876fd97d7a902d20dbbe2af06803d8b07a5db2a5bd52305bb611aee92a248af996775b70b1bbfb611ca,
    nat_lit 0xa39f10658b9b6255df95b8b89b34a57d7211874f6126b47d83e15dce583ed82428889942815320df1c2b9637ddda8518af52a70b919598a2757fe1fb5aebadab5e96e5dd11c3cfafb29f29221c651737c4caa748661b11f42a2c999c815f56facb5c5de3bb9c5f71095394e3da5f5d510851d730a0bb98c969a146cf8a8e0e6378219ea8f053792b7dc95d6077983957531858c7fa4c1302d78d2884e99f4c87b08fff8f10384ea819d8b9557a347886a50ffa7b24a8a71be7cfadb68df854c1cdcab5160e9fa5bfc6042b5441aaf9245fa08f912059d2b44664b90b61f56d44ffc9c8a48f64fd6cafc85d7d7c3f8aa9acfe6b55553cfaefe063730366d1923921b11cbb6ed46785b9e044c1ba561951fcd025a1bf13a5d4b70cd12f5341479e9a375372b27c38c87a2bda8b32868ba1aecfb36caba9b3bca40bd654727630be12618bb28f0d6ebb3995cff499bbc4d9a5dc0778f64dd3fb64d991285bf3099e9b1b43f78fcdd6b4eb68ac8100ce22dcbbaca0384adc94ab84fcb9270ad187b40da25adc8b88541db20dd460b25068d6203eb26b80,
    nat_lit 0x9bf0fc9edad345e002fafe2df3a78c6567e1af9ab38df7c5ba3d7e59d817050a04e545e99ae973aee53d477464299e1c8afd3d14d95a9db5a8dc3c571dca7da6345887f6af9c0d5cc8c994076483b43c87dd663b9ff7b3e5025f3798dd973c5845164c6e5d5b055f777172c4964414b7d25918f249e3b109cc2eaa168fce45f4ec838b806e6e4f26c6364bc03969021c9d895a2828d0c5128f7726ea01d10927c4c83a9753790bf5ca7ac9e5e7acecb8b5bddc4f1d5105d2218c7134e36477a3622755182e3424da01819735404c88deeea04e54fc37c5aff34b4e24f14ca535a059bcb141685c091d4dc355d20398729311678ec5b6d00e81c07dd6380cac47fb29b38c5a0b2c00ae6320a5433ccae53c5b41682377b331e7d128d362495c7c672a7f30e8f46ecf71419362d3eec0ad1e6cae0fa628e044de7a647194945d3b08c5fb28ba9499350c984e2a3b7fae80bb47a2893aebcc98cf3c2a7b4d5d2cdcda6c9b3ca18942660aadc471587fc098ef7c6c33d9c2334a3fcb7fac37d42bcc6941802d187e3e9bf30bf5521c394b0778ff4e9fa3,
    nat_lit 0x96f5eb3aaecb82b46b92d1c3622d28db9dff7ec5086d02dd19091d447a0b82acf6cbd14242da4d117a14249ed47f2aa3dfd19405063c7e53b1d83a32ad9b558768709e16f6710125091be8c83a53e92ace4a47bcd5c2dc7b284f95f29c515453dc2e42907832c6a2cf1fb93487b571d0b73d7e7be89fbc9086932e063ce552b7cf6e69f87b03c1fda14dccc38a671e3c1f1c31a7a0db94f4471170aeb1bcb38ccdd806234ef236c2f2b24f74cf818836d7f9f8dc9a8868bcf7ac6a6965e140308a1301b9bf3e58a72bf5cef24093c4c02ad7a530bc38f3d46ca766d96a48759e89b534ecc48f9d756bace2e0f0bf4969ee55972759016c99af23735f748efad022411a658cf1d8768dee44b804566232ba0a651c67bb5248b4784de63b941ca67f8c344fc9d76d4e8f2421f36eb7eb45cff3b27ba0dad1e5719fe58279431f97885568e819406eeba61cbc26bac58e45da667a62f7cbffc737444643fac5162e9b1b5d4afb5834afba4b1ad2fee9252efadca17db67f26b66159f097188b73bf449bde96eb88ad9f4dede62b6d061eb5e94a9b2700,
    nat_lit 0x8e211e42536cd5fcc05cea2c25bbb10d00e05eea41b11f32f24acffb977ee7b54579f713fbbba4464420696fd729a43e460ff9a4c38515a48022141fd3a083b9cf946bf22e685b17a9707ff994ee63bf3ba489c781478052bc9dc1a6610cb2a38aa64ae235d900a25b3767daf2ffceb2153c60395bf2e73ea96291f31780f11ab9b03331fe7eb40a323e218f66493b4194d41456b691dabcf2bfa6cf98d0a47bf0cbe9774231c6784a0367d6eef4c132be88792d087be38822d3f7e9c277274239cfa0fced37fa9a28eb0da903266c6c865dbca32c4cbf35e7fdc58b0347ee85014cd6d85e1c4a221ad02ae31bd7bdf07078463ed02f8c128aa41fc8411b2ed184366885520325340474ddf7516d11f2a7620fb255077f5413207d189b665433d6cbd7a6702ea6c791dc2810b9064daa8bb1f8a1fe7d530c99401966c6b825b6a9828f69e82643c35c24bf3e20fe62ec9dc3c930c717416871b6c0da0bb635aa4dae8298a75bf572e13a798ac395fbf3b25604e05502dfd71f0322ebc20d996f0d377b83d57639e775d64c906715ad4520fa554c80,
    nat_lit 0x8acd03a3564491065b187646ed3a4c282f813eea6ea71a14b2efbc2006df490ab92852b40772799b0ba6674719b6f8016eb66affce3642e83da8df5b8e764483f4d101f7b1aadb2a4fc4606a712c5a439dc170239be3ef1e6968d2802e52b7b0f431798256ae937dff08038d66b27d6c4ebedb122a4e50b4867bbd38e198ea94b7a6c1f9b4d1509adab1223065abdd20b3b1a4c7570ab79e76aeb3806a6c4470fcedf9bcd68db3ee5fd881265459f7700a1fa079b50e0d6b600b79718ebee84aa7ae623acf072c14adc6e85d9e9d54e912d0765a2bea5fff5b5e30830766d9ea844950cd92c6470b7e77059434f4921cc33598239a38b3a08d4c0356d8208f98e818d4b24775e3f07d7066592a690948bb3b4d8407a7c66de11fea4441fe1d4bde2fda167b5fa5b92930de8317d6d7a877df90dc2e3e32345a988c79a46c5ebe0a9763fb2af3d6706a282b463d480ff6f49f6c0fa2a2ccb43a0ef32fa26c28fb3b849c4c1a79c92804e01fbe0874ab390e12cbfc228355ada39ae2e11f3c394c2814eaa88487a17ff4dfc86adeb572272cd19f6700,
    nat_lit 0x82f018a42199859d11f3b4d6d82ba542c35c9a2d87f949886e587d2f7919d09519f3914ce58941c649afdd963fcdff67e9dbc5a5c26630235f9f81478907725fc5b21edee2811144db13b4f7a2645db40826d228eca0f89dc1853da20093debe64d23edb3da82fd0a1b20a172f55a27e9bc796359932db6b818f1e34bd127246d2fdfcd0f6672fe0c271fd14b9231967ddd1dd34c0e508777d00aa7ed7fe79cbfb7ba279ef6c356e12292b9a7b0370ec731f318eed5a2270737198d8baacd95697dcdf4d92b2f79d0eedf570ba6942f57512083da617823e448b4cbee3b70954fc5f8071e4888ef1912ce94bcf8c710b290fb068e4c712d9ea4700195b6d333042eca2741cb80ea6cac0fdf6069ec32e99989f6ce3226760b4ed6d11c0ce893d4bcd7ebbe62d70955495572e270ffdf75b93fea93ef046b4360ab44447bc452455ce179085687cb47f98c68cac8821d5b573bc37d4647e76ea1f6cd11db98bf8f6c66d77a31bc5df8963e39aa7783e243d5a5f4d05f49725d2932ea55b09ac8c3e0b111bfe1cc95eb51017dbde671479c97d9713b0,
    nat_lit 0x7b6828d2d79bc32efa9fb1ab78935278d14dd670958bc8fa25ccf580a974d435b559cf28bac52e2cd01e55f68604c5c9865ca4f50aa923b21a64e2b4587d18117f1af2a1a3cf66f487ed774b5815b6d1d6ee7ec5c692b9faa9c1c923fc624059068f94ceabbe71d34a57b27fe5fb53c8136323819dd932c798ad950b249c4a3e3ce16bdb52103b537b630bf2c6c0d5c36e2bad1271b213ae2c36987f9740177947745f0056592cb3cc9d33d0d086b0238a8a67533dc7b033a96d515eec48d0dc548e7d0f5e0721ccd747d50c41ba407a3dfc1619131d1d1f2fe786308f5be6ef260a37d28ed2df0a919b4976cbd2fc787371b086df6c697d51b0fa733b66dd9117bd0833160fcddd0e82f205a0573c8db72f4b449017199ffec36e888906db8250efc14ec046f0a26a76ebbeaaa0189e1165973e0511985194a9789a70cc86fe371be50cdce4d472dab33c4c186bb4e6c47fe9c063037f288dbdb50a44104910fc1bd5c46173dba0124125ba44c10e742fb6c3c3c296d38f2d859a4c763c359038170a2afc592e0885b608493efa3f14dd66b6c000,
    nat_lit 0x742a26fdfb8152fdd8f3dfebcde69c24dd919ddf24849181d413c359f17d75521d4d17d7248f99d6fae9733b8666c282a9f58b7d8ab8b454d988e4e25c65de61368c9fb284d161913ed88a9cad9cf97f0ad58f8131025079e5e45d32597efc2df917bf3356139d48209a6aab4f6d35cb34035e43a5f233dd060222c23e55b05268556945f0af96eb231e737bf5d9e5718b7949e5f06f165096fb6b2fa990bbd4e7b7c6864d0eb3a39d601ee4285d2c2eb9225a8d95f04d3728a6050cdf55f6a4ef2418b8ddf308f11553b4f5f3d5bba8bfa4209e7d0b3e04c29917b584e960d418c899cc4e0296cf709310796396917b69e43b8ed7aefe06a93fc6cc0e33c2b48672b444d76c62aedf0860a570838843a53c84714ed1a1881bf11d4e21f76c0589b1365171d26bdae36c177dcfe5c248d4f7050c27968197f308b49a4a1b72ea54dadafea47b9387efafffda56bab21af3e0bb8b0d3e3b9e190f9db98007aa07a835b48c0f4b88ce1b43faa5f20d393fb8a06a2cb299e8fd1f82f4beb754ea2a8f067a8219271b098c39a79369207f52ba5de59000,
    nat_lit 0x6f1ef916719efae80306c2232d2585794695bd246124354e9c0aed69974e3800241d4864a2dc9258b4a1cf816bc0f29bb6a6997e55cb3b878cbdb15cc98e2bc9a0a967f04095a6c99be7c80613cb41d1cd33f36e70431c9b4d3b5e1a449c458c103c9b73ba79ce6d0215c5a64bc491c167b3854b2bf14ff645dee6eff11fe9588ebecca237f83e2aaf8bb0171cabfba5c3f49fd19d2950933a4bdac689e9886da6e46e27b00b41d032b64a91b02e396d78a2fa960dce7d1a83c1351a6f46e38fc9e50632d9ae4556eb4628b0a4ca50ed1580326181bb144d80c9c901fbff103c9ba66924b48a8657003d04792a6bce3f9ada0d75b0033de2f6ed904a3687f0f116244b69d3be59a3f0a499e0174a68bce53dee8ba4a199d1e4c7adf8ae7fc2a7e2be73bea137c6a55ec70bae66ceef7c77f688a04f11bbe14d43c78db5a6661a7040394f9ff3a0ce222089b9e3ebe36621a8472712b7d08f5f7cf9d015b79fd098cb8d97d69900f89912ab3537c4a44fcc42ad22b8de3cd3eb046d8303652b3ba1e51063e60e88eabad35057935db8af08be540eac,
    nat_lit 0x6480e833784502c79d356f5b3ea047835ce6de2eb8d31387cff0aea24513ea6df254100dd448deeb16f10697684e39d17be70768bd12e5d9af854e2da33e94f0dc5164b1d212e05553299c1a36f65a650513336b0832ee40fc0e295fb570fcac3fa5d84c397fccf82b1e7a86bbdcad1c5f74fe71e7d77673a9aaca3a85ccb36e8a09b931aa79e7011f579cac3a6f41950839986546db289f62501ee5a216ea07db61867aa7577b3be83d405bbad1d5784440e10e4c0e7ecbd066e762209e0bc699099a9f4a6234e7ec086edaa30984d86fed3793191a45eeda3684c2540b788b72d93fdd01eb8d736371b25a8a91df3bdd94cb80aa3545f99b9006c14ba6f525d8781dbb563ac6724db19b4496bd0f71384b20fca96fa6c48bb2b4f053afac0a7f7b0b2e731b4e0343add4d4cb0f83714e1e5a5d84253b80e0e06e1bc145127fb00e65c2be8b8f77f837d4b8233b9d063ba1ebc654b3f9a8d981d51115b2fc8d8a865ed4e660f7acd061db14250298b0c960eca2f0d8865cc3eb2ba340e80c3a12da1793d63ce2b10f2ec937fde298627ff14e6b80,
    nat_lit 0x5d1748ff996701a178fae0f46cae91cfaacf0de9531db75dc162b987d14851a65291ba4a49a836a8a1cad34a58b022934b5e8ef68a08d6b7a70705b1ec3faa3a61cc36050774ea056a49dab890bcaf9373fc3980fbd82baeaa91dcef6fef62ab52910f43a74b25a74712cb7301d93ee59d69f033202e914ad4f2de47cd34c09100417cc940db553dbe5d30084f85da89c233538a90a063213ff40d96f7944fa13944485b83262ad65368e81629f5c6f6b420c350d2ab199bf0e46462de741cdbd9081a5430d1663d44adb81c1cdde1c1b8074f253ea7a6eab5fdae4239d349ce8c1f424a4663742111eb8761c541c0ea1fc10e1cf3292fc10c617ea34d11805c7a1c911328cc83b515ab46f4130e5ce4465f1fba040086111c50324953792b7d4b174bb641fe66289125b1af76b219e46103a057261e2f85b5f511cab584acee9d4af7253da12b77eb6097ff4aef86d19113a29703d5318b825fb98e4cb405a56ce572a785e96bcf489ff4fedfbc3e65e6a9e2bcd7e05de838e64d24eb26a32d44a72a89ecbeb8acbcf49b39094cda0374f3813e9d,
    nat_lit 0x56bf23b917da4ca623b95c78a1085b8fa5168bd0c46eb9d05d8aef3eb77f59981f889cc07e4b4e3f1bcc1e3698866b9ce253b2230c33706cf07ef42028e943c8e54b36c4dc79d4a5969b2d6fe98fe57da5ae1b593c07a394492e0c828d0930f04e26697caad6d1e580890a2ba76e5b8bf387807dc390de2ad4f5712e70fe64ada6a391943db96c0b4dd3360bd56683014d882f7318ca6d89eb1cfbc551e59396a4a7a53a5339acabdd6cd4129c7786e4d2ffc2adbcb3a4190fc2cca8873edbf0adcc3174c9bb4325ccfbeae04ae4264aaf890042085745508dc45a3ceb777b4fe55cfd3ba0cda7e36a165e3b8aee9a05b7965ef3d33e90eca379157c3517510c145da4d010c2bb05f9c3aa5da9857ddc217329f2733860b38cccb477dbed8f9096cb82052aff067c60e3cc0d3c6d48134146b4c010e40e971dcb6ba80dcd86ee48e608d69e18cde1c7b8342b17a210a3b69943b1edaa9f321603fb1895c20577cb2194f68f4c69d48be9dcf24294e2fbf4a3d44a2788bfc138d40c1cc5e4f99115d3765de8e9c43aa115fd77ba6f82e84b780cdae4,
    nat_lit 0x4b0f3145a8e536365181aa0863cb0bb4f52d9e4b683b0cca2b529be4cfcac52eaee86b7ace0c96adcf4c31ef958163b05abbd411cfc64bddd02c10adb57b66d5a5e717833d707808dc460ff7578c923f2fa8d36121a804f70baa65fdc5c168a7c89a371c80b81e2ad2fb37cf88a18b13f7c14852e53dcf3abde77d320c2a71619ce227bd7eb291c303f5c7498c917505008414fead2961090c4da70c9e9672fe95a2ca0829106b8d9ffd233881bb7a81791ef2f3e1bf689b3acd9dd27fe29be46ed906b1f326b0006fc0bb6c6c4d66235044f80578bfc9eabdf19bc4b20179ded12779243c71b62742cfd82d39377ef88dc891aeb1d1fadcaada04d0ff331d161a62ca9d2f77dc34e2779e81e6780ae947f37f57491ce40fc0a8aa1ae29497fcf9c0762fa1a86c84cc340af9d799be87b846a3a4185da4329513bd2658c331c084ced2eb0f62788d12315da0b41614f157b77e9670f9d5d5b1a7efbd2769703e884ea7a3e0e39a255093d0adc170e7c55fab21ee75d93810b68cc4b92ef23f3c89ea14e37b91027eedfe32fd460928053c99db8000,
    nat_lit 0x469928d8d99b90457ed659a332a72fc66d210a7918cdf1b35bb5f0db929d37ce3fa8a309f9c0920f47f48a40db983f63a4b2499db0174f8c566cbc9851e09aa28f665f2862c8b72a5a97e51e3993eec58b2e03eca92cb27ef0eeb0f08a88a7d24f2d4a736ece5d6864200ac4c22b8e6133bf8c527084ee1820dba6eccfe0b7af8c82778b5fe2787082284243703abd684b26a09347ab69b7886c58f887ee6fea3a98dfb1f7e1c77de7af8bc68ae12ee9647b6f37a775fc6e6420eb8baf7f6f939eba919f56331ea920ab5de0385834b45ef01edea8d93779b40d02f36c1e5cdd69482c7236031fb9a4557e5d2ad6ede1c8f14d229dd8625ef6dc1cf13ab0b9d60b62954b866189e7e6136a4bc06c3b643d22133f186f29094f78738d5cf03ecdc678a71d42bd62830a1b50e5910a3b8f11b1ac27512c0db29565b1411103cd2ea8cb62e3245c4362c49aa741db36f713bd9d64450b555483b74981e98677c72d2cd9b573d6c12a996f9e5d10a9e7297b279b903560c65a672617a24cb6251027619a76259b6794f52f65b6637841971ae3bbdfcaf6,
    nat_lit 0x3a953b928f3398e8409126dc0e8ccc634b993970163431e4def2840f94a4725bd171f7c5b1c01be6d129a6ea95d0706883e97f859433fe8027dfe3a39abf577148f33a944dd50a6d243e3440864b6b769de895ea545b504aa9357ed35142da19618252e42e0d6b07c75229affa0480128ceaab10c62ccc024ed99968d32e08d48acbe89dc2499d6a24541ae0cac3381ff2f2cd03244729ffe9f8ef1f1c24be543b1986a5bf87bdb6b3f589791f3dc4d70bc2ad41edc9d1d23435337ef8304eb27c0d0d727e595385c46ce424cd44bdc6df7275f5b99b411dade289ab8ef9d3b343169b25708e7fc850314569ad0666e1a55e5ac89b0095feb60863f1f68d62a8b698b26d664bd4350b2afbf9913ae9b040b468df1872f3aa2430e767959ed91843fc8fccb0b056aeeac5efc218445469f0b3cfc56587df5e61c9d35f9d5b9bf2891195d9948fe6cc714db91580044e89731c16900545572ff18949733701466a05de2c18ea26e600333b0b145964b6e56a0eeadb4bb4096382a7442d314c0d2578780ba44baa4601e4a0be560c5ce701fb7e6c9e80,
    nat_lit 0x34824514bf1b9c4694844e3fddd9390bc084f24955b9034cd222e77310e899dec7000552cc2e87864caacf22dd359e7690f6b234cdfb40d5a89e6322a33ee7f29cc8baf3678724eefa0ec7a61938236dc512e13bbf703ef3f60c6ba656b586b18fdd929621d556c46d587810384157c2d1b09a0c1d9470e9085840c948065f984cf2ade077748764f817ee933e94cebb896c2fa59bba344c07a3f9d34f5988ec838dd838f320780c2cc4bf0d92fb658f33732681c2d6bfb0ef53af0e52235c66a275c81595b0ddafcecd8dff513a19ad5c80349557edf455ffb3731476a8be783547995cb4b15f7733332695af684134244f5e192af8d8b693e576fb209a3bfade9b3c81c3db02cb62e8491b1a231e8b6b47496c161a3ef0f48e518ec123627dd236387a6d5ce9a8ffa690112003b01e78b589b35736742925807f2dcb7ae0552472cc4a932bc8beae0982e5b2d5614fa85e4feafa50c1031cc5fa9e48df8ed6df53caf906a9b6d12ac2060f31373d1fad255ec0ee9dc4eb8bb84487d7dd31cd4bd45d05d2201471f96e220db3dc8d8dc285a20000,
    nat_lit 0x28aaa3f6c81051e516a7ffd80e20f9e340aa1bc0c0fdd1ff2ede7adc3c9905313ff604852fc5992851b8b244c7d55ba9fef0c93f709885cd71420e1900c616c08b31812c70eafd34d47e8a3473c15e1d3d95e939f6beeaa02196061665f279e8b7152734331fd109e4b05cd7bc3c238ff1036dcf03216acd6243ab3ede92ae60b841a0ea57a34b69597ca4e788b7cd277c26e0ea516b4d091ffae191e93fb7b69c33d5a30314771db0166896f25c8e5571f246a69d1c107b2ba8e38177ddd529a0b4bb1edbf1a1ee805efc1c9227acf278370248c63263461a6b21fec7d2b03891e49a2d61b75a3c6f0e74eb345be658ac258c325d7dc0bfb2d3eb201609d1e28621855612563453ac18d6474b303d205fa5f7f7278fa88db3fc66f67295b27d6f40281857f8ccd046c8d6a0a595c91cbe3f510694b11bdc08d25a202288cb8eb11089c6ad49234ab9a99c255b5c0d71f2922775441e6ce5eb4cdc751bbc6fb48a101046e893aa0e20b98b7b0391d31c4b7b2955236b8485599924080ebc261bef05f18a942c16f6adad883e23c032beb6baa0c394,
    nat_lit 0x23a73b99ed04c075525549a730f7edf05ae84122aefa3cb2296a5adfddb968a4d1f2a8194713e856d4a8e5cf6f691a8a0c12d5e7d192b51e3e1fb02b5db6f0ea7cd28a8272b7c5dff868bceda67e738c113858d4d73817be9c5ce2f58fb8b21631ac70cfc3e2b7ca4ce683e84fd3b00f68e9c8883d9f2305eb067d1ff60bebee254c36bc79933ff228f2bb5972b2ed60b13b59f4874013524a3ff9595f8fd6f3f8fa95c486f5beef3143dfecb707a10d228be1acaeea8614581f02d05503096963bd7e479c3be97e66ecb29230a20088b0b25ac09cca5eb314397d42fe3eaea6a3b0a6ef0f7f5e94c27a279fb3b5030daf8bf79f343b3905552e070ca51f49290f2e42b480ab743b307a662fbd1361279af1f7942b0a1541704dce1fe6ea47bc3225347a763e605767af09df43dd9a3d16cc253369eb8a2b0b7369cfe0ab5dc94074c6e3403a3705ac650c1e3e29a73fcc77d54c2bd4e631a468575b2e625f13273b3febd398c8c8eab1f6712867d11b6b9c4d28d21e6e4a186e3e7164e14bd5116f7915af406e6dc38918feb583db763b0ace0000,
    nat_lit 0x194cf82b44ee690c3312b992036b835244b6532f76d373f598ee1c63cbb587aad15a29f278589dba3ae9012501a53c5e93a9ef0c0e26ce109a385e3ab487f85dc2ee4cfadb598957511bfbbc4e554e6ce9288445ded9eb42927456ba101772a4065c2de36cd1768664bae3fface8756197a5ed2a397f8d24f72a9fe8421627b81309849c582045dd7d40300f918b356c018a35e9749e2da3fe9386aba7e9a766e1bb829cee4d595cef6382792e780adafcb63ed53be194abf1db3602507c9acf0a19d8a339640ce143d7acca5d98787fa20488b119889f97cf87aafb84e58d29bbb1fb721d144509b03b1e3420b352c53ce7215d12c0aa5ef3d0873a245a6200b8ab8faa8552b3834bd5e0c60d83e824d567c70fbcfd3d25ccca9bcaf849f1784e0e336af3519332ba25b7ded20b06edce460b5a7206bf72b51f9a9056fe34486a0f41208df0d93803387b3fee34abfb727cd68db5e5095de900662e2ca6253ad8885af9f86a1f1024e93d5e1e4d7e77cb26f8e52e27c04b25eb8ed8e79139f8d5e792fe728e421bff21e7db99b2f88e82a94c9d68,
    nat_lit 0xf9a836dac0e4e5afe803351be81a6f6d9d5be78b05a1d51612b93b6fdc4fcd84256498ce2e36ce47905be3a365a276212519e687aeaa66ac73063481060a8e3e76defb9de57f357f0acfa34d06374e7006b3c97edd92310ab80ba0a55cb8cf0e21611166ff12a73e7a72fedc784c671c01bb3e73904493743fa06abc013c66fa83ab220830c189e2c946d3fd458fc9f8e71e3b76feb28918c971dba9dbab0f3e06090bc8fc2fa9e41cec57f6ca5f3c6e0cba9542c5869e94d83b4d67ffb847d0370302f51591f0f2f9168bdda56127184b8a01b16dd8410ec05699a3722297693c5ec8ab4ac16b5a45eecacfd67f4ffe7194880aa980ae9806dc14ed1d71352134c1089afb224220293e0d609887b6c17f75cb157c0418a958b34bf5015c70e7daa4a50b66eb6d77046a8f7619453b8681bf52244d6498bedbcf703188a046e36b30cf0533ee259e5fca507f5f1b78d801e1fce58db35f14f31df4083f7905a00c000751b23ccc698489de180c852e86af96fb396b48823fcde2e1114bce8a8a783910ee6f904b4160b2534f821835d890f268000,
    nat_lit 0x6296a84f2214d7ce4dffec5bab23dfa50ac34cf8499956b463d7cbe72eade4f91c222e41b67158db67483935cde6f9be19fafaf0a3e4794a16adec1096920bb6cfb483268b5bc4a595e95d0b0019be308fb84bb57984625cdd890b93c9354c63c5fff36d635a71af5d0a0ac881b78ed97fb22de9aef515da6913a01fa32e637adaf36cb63f76aa248b0542083083569660b18bbbacabbba30a413a8218954571653b947678bca2a2a8f271c7f271bcb5ecb318ef8da500e13e261b97084f46750ae75596042bcafeec2c16cd655544a227245c3230da511ac13760d54e6d1ce943cf20653d6b6361f13527bc1b54ea1cbcfb17f1998c60edb10aed9e03635f7ff5cdff1e986d0e20a36f39a688728e38e22bc0ed2a08b0f6d5deb0d8d17c816accad347ee9ad7d152a5b81b4b575df0d770999f89982f47324f1d1dc7c74d4a76c5a36d3035165ec30cccbd2dcbbd85499ca28b0d03180dc09278c88d75611f09513eba22805fd322edf873cdb7e0dc47248bb68a52dd857982e9cc9984536853ed2cde2b171268b4a47dd54a8c2e1809b40e5300]

/-! ## 2. What the kernel evaluates -/

/-- M6. Every entry of `leads` passes the word test. -/
theorem leads_pass : allLeadOk leads = true := by decide +kernel

/-- M6. The packed program on `wit`: every comparison that excludes a digit overflow holds, and
    the lists it returns lie under `leads`, entry by entry. -/
theorem checked : (chkC wit && matchAll (certsC wit) leads) = true := by decide +kernel

/-- The tests on the integers of the witness. -/
theorem tests : Tests 69 wit leads where
  deg := by decide +kernel
  kron := checked
  lead := leads_pass
  inc := by decide +kernel
  cls := by decide +kernel
  short := by decide +kernel
  wts := by decide +kernel
  mw := by decide +kernel
  rng := by decide +kernel
  npos := by decide +kernel
  steps := by decide +kernel
  plat := by decide +kernel
  first := by decide +kernel
  spike := by decide +kernel
  cden := by decide +kernel
  mpos := by decide +kernel

theorem rule_inside : inside ruleN ruleXs = true := by decide +kernel

theorem rule_moments : momOk ruleN ruleW ruleXs ruleWs (69 + 1) = true := by decide +kernel

/-- 70 points and positive weights that integrate polynomials of degree at most 69 over `[0, 1]`
    exactly, in every ordered field. -/
noncomputable def rule {α : Type} (F : OField α) : Rule F 69 :=
  ruleOf F 69 ruleN ruleW ruleXs ruleWs (by decide +kernel) (by decide +kernel) rule_inside rule_moments

/-! ## 3. The theorems for every witness -/

/-- M1/M3. Bridge 2 for every witness and words that pass the tests: at every `t` strictly
    between `0` and `N` that is not a difference of two breakpoints,
    `cnum m^2 ≤ cden N (∫ b(x) b(x + t) dx + a b(t))`, in the units of the program. -/
theorem every_witness_integral {α : Type} (F : OField α) (w : Witness) (ls : List Lead)
    (h : Tests 69 w ls) (t : α) (h0 : Lt F F.zero t) (h1 : Lt F t (NF F w))
    (hx : All (fun d => t = intCast F.toOrderedRing d → False) (dsOf w)) :
    F.le (F.mul (intCast F.toOrderedRing w.cnum) (F.mul (mHat F w) (mHat F w)))
      (F.mul (F.mul (intCast F.toOrderedRing w.cden) (NF F w))
        (F.add (corrB F w t) (F.mul (aHat F w) (evalJ F (bJ F w) t)))) :=
  phi_norm F w h.mw (base_of F 69 w ls h).len t
    (pointwise F 69 (rule F) w (base_of F 69 w ls h) h.steps h.plat (certs_nn F 69 w ls h) t h0 h1 hx)

/-- M1. Bridge 3 for every measure. Let `M` be a measure `a δ_0 + b(x) dx` on `[0, N]` with
    `a ≥ 0` and a nonnegative piecewise polynomial `b` of degree at most 32 given by its jumps,
    whose autocorrelation `∫ b(x) b(x + T) dx + a b(T)` is at least `κ` at every `T` of `(0, N)`
    outside a finite list (`Core.Mollify.Meas`). For `η ≥ 0` with `ρ = N - 2 η > 0` the function
    `f(x) = g(ρ x)`, where `g` is `η^2` times the tent average of half-width `η` of the measure, is
    nonnegative, its integral is `η^2 (a + ∫ b) / ρ`, and its autocorrelation is at least
    `κ η^4 / ρ` at every `t` with `0 ≤ t ≤ 1`. -/
theorem every_measure {α : Type} (F : OField α) (M : Meas F 69) (η : α) (hη : F.le F.zero η)
    (hρ : Lt F F.zero (F.sub M.N (F.add η η))) :
    (∀ x, F.le F.zero (evalPW F (tentFn F M.a M.N η M.bJ) x)) ∧
      integ F (tentFn F M.a M.N η M.bJ) =
        F.mul (F.inv (F.sub M.N (F.add η η))) (F.mul η (F.mul η (F.add M.a M.mb))) ∧
      ∀ t, F.le F.zero t → F.le t F.one →
        F.le (F.mul (F.inv (F.sub M.N (F.add η η))) (F.mul (F.mul M.κ (F.mul η η)) (F.mul η η)))
          (integ F (mulPW F (tentFn F M.a M.N η M.bJ) (shiftPW F t (tentFn F M.a M.N η M.bJ)))) :=
  mollified F 69 (rule F) M η hη hρ

/-- M1. For every such measure the function is at most `η (a + ∫ b)`, changes between `x ≤ y`
    by at most `ρ (a + ∫ b) (y - x)` in both directions, and is zero before `0` and from `farG`
    on. -/
theorem every_measure_regular {α : Type} (F : OField α) (M : Meas F 69) (η : α)
    (hη : F.le F.zero η) (hρ : Lt F F.zero (F.sub M.N (F.add η η))) :
    (∀ x, F.le (evalPW F (tentFn F M.a M.N η M.bJ) x) (F.mul (F.add M.a M.mb) η)) ∧
      (∀ x y, F.le x y →
        F.le (evalPW F (tentFn F M.a M.N η M.bJ) y)
            (F.add (evalPW F (tentFn F M.a M.N η M.bJ) x)
              (F.mul (F.mul (F.add M.a M.mb) (F.sub M.N (F.add η η))) (F.sub y x))) ∧
          F.le (evalPW F (tentFn F M.a M.N η M.bJ) x)
            (F.add (evalPW F (tentFn F M.a M.N η M.bJ) y)
              (F.mul (F.mul (F.add M.a M.mb) (F.sub M.N (F.add η η))) (F.sub y x)))) ∧
      (∀ x, Lt F x F.zero → evalPW F (tentFn F M.a M.N η M.bJ) x = F.zero) ∧
      ∀ x, F.le (farG F M.N η) x → evalPW F (tentFn F M.a M.N η M.bJ) x = F.zero :=
  mollified_reg F 69 (rule F) M η hη hρ

/-- M1/M3. Bridge 3 for every witness and words that pass the tests and every `k > 0`: the
    function `f = fnOf w k`, the tent average of width `1 / (k + 1)` of the measure stretched by
    `1 - 1 / (k + 1)`, is nonnegative, has a positive integral, and
    `cnum k (∫ f)^2 ≤ cden (k + 1) ∫ f(x) f(x + t) dx` for every `t` with `0 ≤ t ≤ 1`. -/
theorem every_witness {α : Type} (F : OField α) (w : Witness) (ls : List Lead) (h : Tests 69 w ls)
    (k : Nat) (hk : 0 < k) :
    (∀ x, F.le F.zero (evalPW F (fnOf F w k) x)) ∧
      Lt F F.zero (integ F (fnOf F w k)) ∧
      ∀ t, F.le F.zero t → F.le t F.one →
        F.le (F.mul (F.mul (intCast F.toOrderedRing w.cnum) (natCast F.toOrderedRing k))
            (F.mul (integ F (fnOf F w k)) (integ F (fnOf F w k))))
          (F.mul (F.mul (intCast F.toOrderedRing w.cden) (natCast F.toOrderedRing (k + 1)))
            (integ F (mulPW F (fnOf F w k) (shiftPW F t (fnOf F w k))))) :=
  complete F 69 (rule F) w ls h k hk

/-- M1/M3. For every such witness the function is bounded by `topOf`, changes between `x ≤ y`
    by at most `lipOf (y - x)` in both directions, and is zero before `0` and from `farG` on. -/
theorem every_witness_regular {α : Type} (F : OField α) (w : Witness) (ls : List Lead)
    (h : Tests 69 w ls) (k : Nat) (hk : 0 < k) :
    (∀ x, F.le (evalPW F (fnOf F w k) x) (topOf F w k)) ∧
      (∀ x y, F.le x y →
        F.le (evalPW F (fnOf F w k) y)
            (F.add (evalPW F (fnOf F w k) x) (F.mul (lipOf F w k) (F.sub y x))) ∧
          F.le (evalPW F (fnOf F w k) x)
            (F.add (evalPW F (fnOf F w k) y) (F.mul (lipOf F w k) (F.sub y x)))) ∧
      (∀ x, Lt F x F.zero → evalPW F (fnOf F w k) x = F.zero) ∧
      ∀ x, F.le (farG F (NF F w) (etaOf F w k)) x → evalPW F (fnOf F w k) x = F.zero :=
  complete_reg F 69 (rule F) w ls h k hk

/-- The formal integral is additive over a split interval: for a polynomial `p` of degree at
    most 69 written around `lo`, the integral over `[lo, hi)` is the sum of the integrals over
    `[lo, mid)` and over `[mid, hi)`, the latter with `p` rewritten around `mid`. -/
theorem integral_additive {α : Type} (F : OField α) (lo mid hi : α) (p : List α)
    (hlen : p.length ≤ 69 + 1) (h1 : Lt F lo mid) (h2 : Lt F mid hi) :
    integB F ⟨lo, hi, p⟩ =
      F.add (integB F ⟨lo, mid, p⟩) (integB F ⟨mid, hi, shiftK F.toCRing (F.sub mid lo) p⟩) :=
  integB_split F 69 (rule F) lo mid hi p hlen h1 h2

/-- The overlap integral of two polynomials: `∫_0^z P(u) Q(u - z) du`, formed with the formal
    antiderivative of the product, is the polynomial `kerK P Q`, whose coefficients come from
    `∫_0^z u^k (u - z)^l du = (-1)^l k! l! / (k + l + 1)! z^(k + l + 1)`. -/
theorem overlap_integral {α : Type} (F : OField α) (P Qp : List α)
    (hlen : P.length + Qp.length ≤ 69 + 1) (z : α) :
    corrK F P Qp z = evalK F.toCRing z (kerK F P Qp) :=
  corr_eq_ker F 69 (rule F) P Qp hlen z

/-! ## 4. The three bridges for `wit` -/

/-- Bridge 1. On `wit` the packed program returns exactly the lists of the list program. -/
theorem kronecker_bridge : certsOf wit = certsOfList wit := kron_bridge wit (both checked).1

/-- Bridge 2, the autocorrelation. In the units of the program (`N = 2^158` for the length
    one): at every `t` strictly between `0` and `N` that is not a difference of two breakpoints,
    `cnum m^2 ≤ cden N (∫ b(x) b(x + t) dx + a b(t))`, the integral being the formal integral of
    the product of the pieces of `b` with their translates. -/
theorem integral_bridge {α : Type} (F : OField α) (t : α) (h0 : Lt F F.zero t)
    (h1 : Lt F t (NF F wit))
    (hx : All (fun d => t = intCast F.toOrderedRing d → False) (dsOf wit)) :
    F.le (F.mul (intCast F.toOrderedRing wit.cnum) (F.mul (mHat F wit) (mHat F wit)))
      (F.mul (F.mul (intCast F.toOrderedRing wit.cden) (NF F wit))
        (F.add (corrB F wit t) (F.mul (aHat F wit) (evalJ F (bJ F wit) t)))) :=
  every_witness_integral F wit leads tests t h0 h1 hx

/-- Bridge 2, the density: `b ≥ 0` everywhere. -/
theorem density_nonneg {α : Type} (F : OField α) (y : α) : F.le F.zero (evalJ F (bJ F wit) y) :=
  (measOf F 69 (rule F) wit leads tests).pos y

/-! ## 5. The function and the theorem -/

/-- `1 / ε - 1` for `ε = 10^(-80)`. -/
noncomputable def epsK : Nat := 10 ^ 80 - 1

theorem epsK_pos : 0 < epsK := by decide +kernel

theorem epsK_succ : epsK + 1 = 10 ^ 80 := by decide +kernel

/-- Numerator of `(1 - ε)(c + ε)`. -/
noncomputable def lowNum : Nat := (10 * boundNum + 1) * (10 ^ 80 - 1)

/-- Denominator of `(1 - ε)(c + ε)`. -/
noncomputable def lowDen : Nat := 10 ^ 80 * 10 ^ 80

/-- The function: a positive multiple of `x ↦ (μ * T)((1 - ε) x)` for the measure `μ` of `wit`
    and the tent `T` of width `ε = 10^(-80)`, as a list of polynomial pieces. -/
noncomputable def bsFn {α : Type} (F : OField α) : List (Bump α) := fnOf F wit epsK

/-- An upper bound of the function. -/
noncomputable def bsTop {α : Type} (F : OField α) : α := topOf F wit epsK

/-- A Lipschitz constant of the function. -/
noncomputable def bsLip {α : Type} (F : OField α) : α := lipOf F wit epsK

/-- A point from which on the function vanishes. -/
noncomputable def bsFar {α : Type} (F : OField α) : α := farG F (NF F wit) (etaOf F wit epsK)

/-- The theorem. In every ordered field: `f = bsFn` is nonnegative everywhere, its integral is
    positive, and for every `t` with `0 ≤ t ≤ 1`

        lowNum (∫ f)^2 ≤ lowDen ∫ f(x) f(x + t) dx,

    that is `∫ f(x) f(x + t) dx ≥ (1 - ε)(c + ε) (∫ f)^2` with `c = boundNum / 10^79` and
    `ε = 10^(-80)`. -/
theorem barnard_steinerberger_complete {α : Type} (F : OField α) :
    (∀ x, F.le F.zero (evalPW F (bsFn F) x)) ∧
      Lt F F.zero (integ F (bsFn F)) ∧
      ∀ t, F.le F.zero t → F.le t F.one →
        F.le (F.mul (natCast F.toOrderedRing lowNum) (F.mul (integ F (bsFn F)) (integ F (bsFn F))))
          (F.mul (natCast F.toOrderedRing lowDen)
            (integ F (mulPW F (bsFn F) (shiftPW F t (bsFn F))))) := by
  have c := every_witness F wit leads tests epsK epsK_pos
  have e1 : natCast F.toOrderedRing lowNum =
      F.mul (intCast F.toOrderedRing wit.cnum) (natCast F.toOrderedRing epsK) :=
    cast_mul F.toOrderedRing (10 * boundNum + 1) (10 ^ 80 - 1)
  have e2 : natCast F.toOrderedRing lowDen =
      F.mul (intCast F.toOrderedRing wit.cden) (natCast F.toOrderedRing (epsK + 1)) := by
    rw [congrArg (natCast F.toOrderedRing) epsK_succ]
    exact cast_mul F.toOrderedRing (10 ^ 80) (10 ^ 80)
  refine ⟨c.1, c.2.1, fun t h0 h1 => ?_⟩
  rw [e1, e2]
  exact c.2.2 t h0 h1

/-- The pieces under the integral of the theorem are the function `x ↦ f(x) f(x + t)`. -/
theorem integrand {α : Type} (F : OField α) (t x : α) :
    evalPW F (mulPW F (bsFn F) (shiftPW F t (bsFn F))) x =
      F.mul (evalPW F (bsFn F) x) (evalPW F (bsFn F) (F.add x t)) := by
  rw [eval_mulPW, eval_shiftPW]

/-- The function is an ordinary one: it is bounded by `bsTop`, between `x ≤ y` it changes by at
    most `bsLip (y - x)` in both directions (so it is Lipschitz continuous), and it is zero
    before `0` and from `bsFar` on. -/
theorem regular {α : Type} (F : OField α) :
    (∀ x, F.le (evalPW F (bsFn F) x) (bsTop F)) ∧
      (∀ x y, F.le x y →
        F.le (evalPW F (bsFn F) y) (F.add (evalPW F (bsFn F) x) (F.mul (bsLip F) (F.sub y x))) ∧
          F.le (evalPW F (bsFn F) x) (F.add (evalPW F (bsFn F) y) (F.mul (bsLip F) (F.sub y x)))) ∧
      (∀ x, Lt F x F.zero → evalPW F (bsFn F) x = F.zero) ∧
      ∀ x, F.le (bsFar F) x → evalPW F (bsFn F) x = F.zero :=
  every_witness_regular F wit leads tests epsK epsK_pos

/-- `(1 - ε)(c + ε) > c`: the bound of the theorem is larger than `boundNum / 10^79`. -/
theorem bound_improves : boundNum * lowDen < lowNum * 10 ^ 79 := by decide +kernel

/-- M2. The width of the tent is at the scale the measure allows: with `ε = 10^(-79)` in the
    stretch factor the same measure would give less than `c`:
    `(1 - 10^(-79))(c + 10^(-80)) < c`. -/
theorem wider_tent_falls_short :
    (10 * boundNum + 1) * (10 ^ 79 - 1) * 10 ^ 79 < boundNum * (10 ^ 80 * 10 ^ 79) := by
  decide +kernel

/-- `c` is larger than the reference value `410378195722515456620959705443425185743805 / 10^42`, the earlier record that this bound
    is measured against. -/
theorem bound_exceeds_record : 410378195722515456620959705443425185743805 * 10 ^ 79 < boundNum * 10 ^ 42 := by
  decide +kernel

end BarnardSteinerbergerComplete
