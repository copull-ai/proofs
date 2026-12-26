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

theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ n =>
    change (if m ≤ n + 1 then Nat.modCore (n + 1) m else n + 1) = n + 1
    exact ite_f (Nat.not_le_of_gt h) _ _

theorem quot_quot (n a c : Nat) (ha : 0 < a) (hc : 0 < c) : n / a / c = n / (a * c) := by
  have e := Nat.add_lt_add_left (rem_lt n a ha) (a * (n / a % c))
  rw [← Nat.mul_succ] at e
  exact (components n (a * c) (n / a / c) (a * (n / a % c) + n % a) (Nat.mul_pos ha hc)
    (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left a (rem_lt _ c hc)))
    (by rw [mulA, ← Nat.add_assoc, ← Nat.mul_add, division _ _ hc, division _ _ ha])).1.symm

/-! ## 2. Unboxed UInt8 / UInt32 / UInt64 Non-Overflow & M5 Scalar Bridges -/

def noWrap64 (n : Nat) : Prop := n < 2 ^ 64

theorem u64_add_noWrap (a b : UInt64) (h : noWrap64 (a.toNat + b.toNat)) :
    (a + b).toNat = a.toNat + b.toNat := by
  change (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat
  exact modSmall h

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

/-! ## 6. From the words of a checker to every shift (M7) -/

/-- The integers a list of words stands for. -/
noncomputable def natsOf : List UInt64 → List Nat
  | [] => []
  | a :: as => a.toNat :: natsOf as

end Core.StepConv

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
def insV (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: insV x ys

/-- Product of two monomials. -/
def mulM : List Nat → List Nat → List Nat
  | [] => fun b => b
  | x :: xs => fun b => insV x (mulM xs b)

def eqM : List Nat → List Nat → Bool
  | [] => fun b =>
    match b with
    | [] => true
    | _ :: _ => false
  | x :: xs => fun b =>
    match b with
    | [] => false
    | y :: ys => Nat.beq x y && eqM xs ys

/-- Lexicographic order, a proper prefix first. -/
def ltM : List Nat → List Nat → Bool
  | [] => fun b =>
    match b with
    | [] => false
    | _ :: _ => true
  | x :: xs => fun b =>
    match b with
    | [] => false
    | y :: ys => Nat.blt x y || (Nat.beq x y && ltM xs ys)

/-- Add the term `c m` to a sorted polynomial. -/
def addT (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [(m, c)]
  | t :: p =>
    match eqM m t.1 with
    | true => (t.1, c + t.2) :: p
    | false =>
      match ltM m t.1 with
      | true => (m, c) :: t :: p
      | false => t :: addT m c p

def addQ : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => fun q => q
  | t :: p => fun q => addT t.1 t.2 (addQ p q)

/-- The polynomial times the term `c m`. -/
def mulT (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | t :: q => addT (mulM m t.1) (c * t.2) (mulT m c q)

def mulQ : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => fun _ => []
  | t :: p => fun q => addQ (mulT t.1 t.2 q) (mulQ p q)

/-- The normal form of an expression. -/
def norm : SE → List (List Nat × Nat)
  | SE.v i => [([i], 1)]
  | SE.n k =>
    match k with
    | 0 => []
    | k + 1 => [([], k + 1)]
  | SE.a x y => addQ (norm x) (norm y)
  | SE.m x y => mulQ (norm x) (norm y)

def eqQ : List (List Nat × Nat) → List (List Nat × Nat) → Bool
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

theorem andb {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem eqM_sound : ∀ (a b : List Nat), eqM a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    have s := andb h
    rw [Nat.eq_of_beq_eq_true s.1, eqM_sound xs ys s.2]

theorem eqQ_sound : ∀ (p q : List (List Nat × Nat)), eqQ p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (m1, c1) :: p, (m2, c2) :: q, h => by
    have s := andb h
    have s1 := andb s.1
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

end Core.PolyK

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

/-- Coefficient `k` times `2^(e - k qb)`: the piece as an integer polynomial in `U = 2^qb u`. -/
noncomputable def scaleUp (qb : Nat) : List Int → Nat → List Int
  | [] => fun _ => []
  | c :: cs => fun e => Int.mul c (pow2 e) :: scaleUp qb cs (e - qb)

noncomputable def headI : List Int → Int
  | [] => Int.ofNat 0
  | a :: _ => a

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

/-! ## 2. Weighted sums over the points of a rule -/

/-- `x^k`. -/
def pw {α : Type} (R : CRing α) (x : α) : Nat → α
  | 0 => R.one
  | k + 1 => R.mul x (pw R x k)

/-! ## 5. Rules given by natural numbers -/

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

end Core.Quad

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
open Core.AcorrCert

/-! ## 4. The overlap integral as a list -/

theorem pw_add {α : Type} (R : CRing α) (z : α) (k : Nat) : ∀ l, pw R z (k + l) = R.mul (pw R z k) (pw R z l)
  | 0 => (R.mul_one _).symm
  | l + 1 => by
    show R.mul z (pw R z (k + l)) = R.mul (pw R z k) (R.mul z (pw R z l))
    rw [pw_add R z k l]
    exact (Core.RingNF.ring_eq R [z, pw R z k, pw R z l] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))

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
open Core.Kernel
open Core.AcorrCert

/-! ## 1. Lists of integers -/

theorem succ_ne (n : Nat) (h : n + 1 = 0) : False :=
  Nat.lt_irrefl 0 (Eq.subst (motive := fun x => 0 < x) h (Nat.succ_pos n))

theorem lenL_eq : ∀ c : List Int, lenL c = c.length
  | [] => rfl
  | _ :: t => congrArg (· + 1) (lenL_eq t)

theorem scaleP_eq (c : Int) : ∀ a : List Int, scaleP c a = scaleK intRing c a
  | [] => rfl
  | a :: as => congrArg (Int.mul c a :: ·) (scaleP_eq c as)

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

theorem takePad_self : ∀ c : List Int, takePad c.length c = c
  | [] => rfl
  | a :: as => congrArg (a :: ·) (takePad_self as)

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

theorem cK_shift {α : Type} (F : OField α) (h : Int) (p : List Int) :
    cK F (shiftK intRing h p) = shiftK F.toCRing (intCast F.toOrderedRing h) (cK F p) :=
  map_shiftK (intHom F.toOrderedRing) h p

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

-- [trism-project] entry SignUncertaintyHermiteFull.lean

/-!
# SignUncertaintyHermiteFull — a Hermite combination, negative at the origin, nonnegative from a threshold on

The sign uncertainty constant in dimension one is the infimum of `A(f) A(f^)` over nonzero, even,
continuous, integrable real functions `f` with integrable Fourier transform `f^`, `f(0) ≤ 0` and
`f^(0) ≤ 0`, where `A(g)` is the least radius from which `g` is nonnegative. Any admissible
function gives an upper bound.

Here `f(x) = P(y) exp(-y^2 / 2)`, `y = sqrt(2 π) x`, with `P = Σ_j a_j H_(4j)` a combination of
the Hermite polynomials of degree divisible by four; such an `f` is its own Fourier transform.
As a polynomial in `t = y^2 = 2 π x^2`, `P` has degree 48; `poly` lists the integer
coefficients of `2^(28 · 48) P` as a polynomial in `τ = 2^28 t`.

The main theorem is about the polynomial itself:

* `nonneg_beyond_threshold`: in every ordered field, `poly` is nonnegative at every `x` with
  `firstCut ≤ x`.

It is assembled, with every integer computation done by the kernel, from

* `block_match_*`, `leads_pass_*`: on each of the 183 intervals between consecutive cut points
  the program `chainCerts` (shift to the left end, then the Chebyshev form on the interval, both
  by digit arithmetic from `Core.AcorrCert`) gives a list under leading words that pass the word
  test, hence a Chebyshev sum that is nonnegative wherever `z z ≤ 1`;
* `block_small_*`: the bounds under which the digit programs return the lists of the list
  programs (`Core.Kron.shiftP_eq`, `chebH_eq`), and the cut points increase;
* `interval_nonneg`, `chain_nonneg`: such a certificate makes the polynomial nonnegative on its
  interval (`Core.ChebSem.cert_right`), and a chain of intervals covers the segment between its
  first and last cut point;
* `tail_coefficients`, `tail_small`, `tail_nonneg`: around `tailCut` all coefficients are natural
  numbers, so the polynomial is nonnegative from `tailCut` on.

Next to it:

* `poly_is_hermite`: `poly` is the Hermite combination of `coeffs`, by the three-term rule
  `q_(m+1) = (4 t - (8 m + 2)) q_m - 8 m (2 m - 1) q_(m-1)` for `q_m = H_(2m)` in the variable `t`;
* `origin_negative`: `P(0) < 0`;
* `below_threshold`: `P < 0` at the grid point `lowPoint < firstCut`, so the threshold of this
  polynomial cannot be moved below `lowPoint`;
* `bound_decimal`: `firstCut / (2^28 · 2 · 3.14159265358979323846) ≤ boundNum / 10^10`.

Read with the first paragraph and `π > 3.14159265358979323846`, these give the bound
`boundNum / 10^10` for the constant. Not theorems of this file: that the Hermite functions of
degree divisible by four are fixed by the Fourier transform, and the lower bound for `π`.
The digit width is 1984; the largest number the smallness tests bound has 1929 bits.

Provenance. The coefficients come from a linear programme in the orthonormal Hermite basis
solved in double precision from the definition of the constant alone, then rounded to
integers; the cut points were found by bisection with exact integers. No published witness or
program for this constant was read.
-/

namespace SignUncertaintyHermiteFull

open Core.Algebra
open Core.StepConv
open Core.ChebBound
open Core.AcorrCert
open Core.IntRing
open Core.PolyK
open Core.Quad
open Core.Kron
open Core.ChebSem

/-! ## 1. Hermite polynomials of even degree in the variable `t = y^2` -/

/-- `q_(m+1) = (4 t - (8 m + 2)) q_m - 8 m (2 m - 1) q_(m-1)` on coefficient lists, where
    `q_m(t) = H_(2m)(y)` and `t = y^2`. -/
noncomputable def hermNext (m : Nat) (qc qm : List Int) : List Int :=
  addP (addP (Int.ofNat 0 :: scaleP (Int.ofNat 4) qc) (scaleP (Int.neg (Int.ofNat (8 * m + 2))) qc))
    (scaleP (Int.neg (Int.ofNat (8 * m * (2 * m - 1)))) qm)

/-- `a_0 q_m + a_1 q_(m+2) + a_2 q_(m+4) + ...`, started with `q_m` and `q_(m-1)`. -/
noncomputable def hermSum : List Int → Nat → List Int → List Int → List Int
  | [] => fun _ _ _ => []
  | a :: as => fun m qc qm =>
    addP (scaleP a qc)
      (hermSum as (m + 2) (hermNext (m + 1) (hermNext m qc qm) qc) (hermNext m qc qm))

/-- Are two lists equal, entry by entry? -/
noncomputable def sameL : List Int → List Int → Bool
  | [] => fun q =>
    match q with
    | [] => true
    | _ :: _ => false
  | a :: as => fun q =>
    match q with
    | [] => false
    | b :: bs => eqI a b && sameL as bs

/-! ## 2. Certificates along a chain of cut points -/

/-- For consecutive cut points `lo < hi`: the Chebyshev form on `[lo, hi]` of the polynomial,
    written around `lo`. -/
noncomputable def chainCerts (wd : Nat) (p : List Int) : List Int → List (List Int)
  | [] => []
  | lo :: rest =>
    match rest with
    | [] => []
    | hi :: _ => chebH wd (Int.sub hi lo) (Int.ofNat 2) (shiftP wd lo p) :: chainCerts wd p rest

/-- The tests for one interval: `lo < hi`, and the two bounds under which the digit programs
    return the shifted list and its Chebyshev coefficients. -/
noncomputable def pairOk (wd : Nat) (p : List Int) (lo hi : Int) : Bool :=
  leI (Int.add lo (Int.ofNat 1)) hi &&
    (Nat.blt (ahN (1 + absI lo) p) (2 ^ (wd - 1)) &&
      Nat.blt (lcB (Int.sub hi lo) (Int.ofNat 2) (shiftP wd lo p)).1 (2 ^ (wd - 1)))

/-- The bound under which the digit program returns the list of the polynomial around `h`. -/
noncomputable def shiftOk (wd : Nat) (p : List Int) (h : Int) : Bool :=
  Nat.blt (ahN (1 + absI h) p) (2 ^ (wd - 1))

/-- The tests along a chain of at least two cut points. -/
noncomputable def chainOk (wd : Nat) (p : List Int) : List Int → Bool
  | [] => false
  | lo :: rest =>
    match rest with
    | [] => false
    | hi :: more =>
      pairOk wd p lo hi &&
        (match more with
         | [] => true
         | _ :: _ => chainOk wd p rest)

/-- The last entry of a list. -/
noncomputable def lastI : List Int → Int
  | [] => Int.ofNat 0
  | a :: t =>
    match t with
    | [] => a
    | _ :: _ => lastI t

/-- Every entry is a natural number. -/
noncomputable def allNat : List Int → Bool
  | [] => true
  | c :: cs =>
    match c with
    | Int.ofNat _ => allNat cs
    | Int.negSucc _ => false

/-- M1. A polynomial whose coefficients are natural numbers is nonnegative at every nonnegative
    argument of an ordered field. -/
theorem eval_nonneg {α : Type} (F : OField α) (y : α) (hy : F.le F.zero y) :
    ∀ cs : List Int, allNat cs = true → F.le F.zero (evalK F.toCRing y (cK F cs))
  | [], _ => F.le_refl _
  | c :: cs, h => by
    cases c with
    | negSucc k => exact Bool.noConfusion h
    | ofNat q =>
      have t := F.add_le_add_left (natCast F.toOrderedRing q)
        (F.mul_nonneg hy (eval_nonneg F y hy cs h))
      rw [F.add_zero] at t
      exact F.le_trans (cast_nonneg F.toOrderedRing (f01 F) q) t

/-- M2. For a list of length one the test `allNat` is necessary and sufficient. -/
theorem allNat_one_iff (c : Int) : allNat [c] = true ↔ leI (Int.ofNat 0) c = true := by
  cases c with
  | ofNat p => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | negSucc k => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- M3. One interval, for every polynomial, every pair of cut points and every ordered field:
    if the tests pass and the Chebyshev sum of the certificate is nonnegative wherever
    `z z ≤ 1`, the polynomial is nonnegative on `[lo, hi]`. -/
theorem interval_nonneg {α : Type} (F : OField α) (wd : Nat)
    (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (p : List Int) (lo hi : Int)
    (hok : pairOk wd p lo hi = true)
    (hc : ∀ z, F.le (F.mul z z) F.one → F.le F.zero
      (chebSum F.toOrderedRing z (chebH wd (Int.sub hi lo) (Int.ofNat 2) (shiftP wd lo p))))
    (x : α) (h1 : F.le (intCast F.toOrderedRing lo) x) (h2 : F.le x (intCast F.toOrderedRing hi)) :
    F.le F.zero (evalK F.toCRing x (cK F p)) := by
  have s1 := both hok
  have s2 := both s1.2
  have e1 : shiftP wd lo p = shiftK intRing lo p :=
    shiftP_eq wd hw lo p (Nat.le_of_ble_eq_true s2.1)
  have hb : (lcB (Int.sub hi lo) (Int.ofNat 2) (shiftK intRing lo p)).1 < 2 ^ (wd - 1) := by
    rw [← e1]
    exact Nat.le_of_ble_eq_true s2.2
  have e2 := chebH_eq wd hw (Int.sub hi lo) (Int.ofNat 2) (shiftK intRing lo p) hb
  have hc' : ∀ z, F.le (F.mul z z) F.one → F.le F.zero
      (chebSum F.toOrderedRing z (chebL (Int.sub hi lo) (Int.ofNat 2) (shiftK intRing lo p))) := by
    intro z hz
    have t := hc z hz
    rw [e1, e2] at t
    exact t
  have hpos : Lt F F.zero (intCast F.toOrderedRing (Int.sub hi lo)) := by
    rw [cast_isub]
    exact sub_pos F (leI_lt F lo hi s1.1)
  have hle : F.le (CRing.sub F.toCRing x (intCast F.toOrderedRing lo))
      (intCast F.toOrderedRing (Int.sub hi lo)) := by
    rw [cast_isub]
    have t := F.add_le_add_left (F.neg (intCast F.toOrderedRing lo)) h2
    rw [F.add_comm (F.neg (intCast F.toOrderedRing lo)) x,
      F.add_comm (F.neg (intCast F.toOrderedRing lo)) (intCast F.toOrderedRing hi)] at t
    exact t
  have r := cert_right F (Int.sub hi lo) (shiftK intRing lo p) hpos hc'
    (CRing.sub F.toCRing x (intCast F.toOrderedRing lo))
    (OrderedRing.nonneg_sub_of_le F.toOrderedRing h1) hle
  rw [cK_shift, eval_shiftK, CRing.sub_add_cancel F.toCRing] at r
  exact r

/-- M3. Beyond a point: if the digit bound holds at `t` and all coefficients of the polynomial
    around `t` are natural numbers, the polynomial is nonnegative from `t` on. -/
theorem shifted_nonneg {α : Type} (F : OField α) (wd : Nat)
    (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (p : List Int) (t : Int)
    (hs : shiftOk wd p t = true) (hn : allNat (shiftP wd t p) = true)
    (x : α) (h : F.le (intCast F.toOrderedRing t) x) :
    F.le F.zero (evalK F.toCRing x (cK F p)) := by
  have e : shiftP wd t p = shiftK intRing t p := shiftP_eq wd hw t p (Nat.le_of_ble_eq_true hs)
  have hn' : allNat (shiftK intRing t p) = true := by
    rw [← e]
    exact hn
  have r := eval_nonneg F (CRing.sub F.toCRing x (intCast F.toOrderedRing t))
    (OrderedRing.nonneg_sub_of_le F.toOrderedRing h) (shiftK intRing t p) hn'
  rw [cK_shift, eval_shiftK, CRing.sub_add_cancel F.toCRing] at r
  exact r

/-- M3. A chain of intervals: if the tests pass along the chain and every certificate has a
    nonnegative Chebyshev sum wherever `z z ≤ 1`, the polynomial is nonnegative between the
    first and the last cut point. -/
theorem chain_nonneg {α : Type} (F : OField α) (wd : Nat)
    (hw : 2 ^ (wd - 1) + 2 ^ (wd - 1) = 2 ^ wd) (p : List Int) :
    ∀ (cuts : List Int), chainOk wd p cuts = true →
      (∀ (r : Nat) (z : α), F.le (F.mul z z) F.one →
        F.le F.zero (chebSum F.toOrderedRing z (nthC (chainCerts wd p cuts) r))) →
      ∀ x, F.le (intCast F.toOrderedRing (headI cuts)) x →
        F.le x (intCast F.toOrderedRing (lastI cuts)) →
        F.le F.zero (evalK F.toCRing x (cK F p))
  | [], hk, _, _, _, _ => Bool.noConfusion hk
  | lo :: rest, hk, hc, x, h1, h2 =>
    have ih := chain_nonneg F wd hw p rest
    match rest, ih, hk, hc, h2 with
    | [], _, hk, _, _ => Bool.noConfusion hk
    | hi :: more, ih, hk, hc, h2 =>
      have sk := both hk
      have first : ∀ y, F.le (intCast F.toOrderedRing lo) y → F.le y (intCast F.toOrderedRing hi) →
          F.le F.zero (evalK F.toCRing y (cK F p)) :=
        fun y a b => interval_nonneg F wd hw p lo hi sk.1 (fun z hz => hc 0 z hz) y a b
      match more, ih, sk.2, hc, h2 with
      | [], _, _, _, h2 => first x h1 h2
      | _ :: _, ih, hk2, hc, h2 =>
        Or.elim (F.total x (intCast F.toOrderedRing hi))
          (fun a => first x h1 a)
          (fun a => ih hk2 (fun r z hz => hc (r + 1) z hz) x a h2)

/-! ## 3. The witness -/

/-- The coefficients `a_j` of `H_(4j)`, `j = 0, ..., 24`. -/
noncomputable def coeffs : List Int := [Int.negSucc (nat_lit 1569128730707309337790891821746769765392539825330809661091206947856576205314564884289087815484784253356827145528668099646), Int.ofNat (nat_lit 44438479135424048366779305451150256409251375562534322205846793452088991433688836422990059432747836544345281010383885973),
    Int.ofNat (nat_lit 345490511845998283918017270219784160796074187287076574191656591120474961186494308147986268736411059435314145966088178), Int.ofNat (nat_lit 309155565322527207464530926003198629648324390903262418711194534982822950253946311585166533821154352991259284888815),
    Int.negSucc (nat_lit 88015579277816019860330600047617323431272938113748304929484351470244744915427034160232892069560074834633204077), Int.ofNat (nat_lit 14091624814123361840498460535132223533706871910526622790333537196353290196482095932048111517212681374984022),
    Int.ofNat (nat_lit 492987596894330891337078494743866742808739328174939829667452944874462637515306137171825745027652283391), Int.ofNat (nat_lit 1845226959054460657975320490292387969156817583787235398116981501573813874042928379598957943964862519),
    Int.ofNat (nat_lit 2272303873343170719957167011860011790265115945581474946020820074918606318366980938735779391300855), Int.ofNat (nat_lit 1160701424618252150434563651720115984556548116051355481409384351929003604107213922837142744449),
    Int.ofNat (nat_lit 240192528245266250970294681758988178206038162569811610579370295245338245482195279497609398), Int.ofNat (nat_lit 12143588616041028710608289438541360572407918399249465531495016803605603075617409010151),
    Int.negSucc (nat_lit 600697734742080905204300364329541569869849090837704724785898273876961125445043115), Int.negSucc (nat_lit 15475156464218123512111021338398584118473268324546316693735279786753466246846),
    Int.ofNat (nat_lit 1286844634937996750217940115465942554087683667733763282482501267228863953), Int.negSucc (nat_lit 2353197527746469617065601916204881435172504400218899099529709850602),
    Int.negSucc (nat_lit 791984320855663110168763021790038204225892115826574047070390239), Int.ofNat (nat_lit 85847243025975837857225391075022636763092045338963497518133),
    Int.ofNat (nat_lit 6518989382344916654457510396540523657290770117012904087), Int.ofNat (nat_lit 1117626809089901356231167486633770876802726812425708),
    Int.ofNat (nat_lit 115403465823851837433459660362275823526926217111), Int.ofNat (nat_lit 7641243961941927145315871026583137091848576),
    Int.ofNat (nat_lit 321311246828869341573915918271666865807), Int.ofNat (nat_lit 7436363928958059174433091424554607),
    Int.ofNat (nat_lit 79228162514264337593543950336)]

/-- Grid exponent: `τ = 2^grid t`. -/
noncomputable def grid : Nat := 28

/-- Degree of `P` in `t`. -/
noncomputable def degree : Nat := 48

/-- Digit width of the value arithmetic. -/
noncomputable def width : Nat := 1984

/-- Coefficients of `2^(grid degree) P` in the variable `τ`, lowest first. -/
noncomputable def poly : List Int := [Int.negSucc (nat_lit 2554131056958082496858747765384565081463004021700609324617727979936173258369592550301394932807263505596485357204587260187648276776336048939325449815756342762425111818185237868106695552262152700627547405203397146257206853625143404219087063363924372329092878376830795561099661810129917683998249106946027303906726193100656612210060925213803596079533814457492400171792946174383013568422416713586551238823000816539632970046142055600943082768037786909968817450298005815190321988718731130989889093617768948201766457005543675396095),
    Int.negSucc (nat_lit 32917018308581281475003390812241138631853275977880172071374790079310513158431671335046492384776562165150672758194836858252404601440885719364704677669528426385210041545010507609716379677818812360143416735300535315474656088282790476491823809854036061658260156353986824579508978597802148684468398121844675153834621834632737512420298701939288131748400176858440179873755767951323930724991380112796341812939000763055617077237703281638530244874502422828443956340941317181521885085912127527615115011798594598771350484721598463),
    Int.ofNat (nat_lit 797392580998034443257876623513816753285441803341386976992591611276172922346823657632832782887533225544597498292622148128748136111835419166717686696165223585911400496544561639014891142894274371225457092507473451085148297320649507132636775185895069469335845654469171349087903822187643079264780919920074132965521530409270241943030115310324377181386961869054162901762092731214076371797523605916734691638502261838666095771653737392838745699790757945149294585542221530219310663117348194962206735630342253522848841728),
    Int.negSucc (nat_lit 12750780800108119540612718715845581227631185296959258940712825443583790651973402999822110203143070003562054795669644848487445376476393747626133409728475581056865403088212340206005434314385126163661987891863715111086478317383487394100532258401416023899186599365220021578585298960260496344459829178852294946206752458287088594476586178217463538441494806235690553664001960137726018724635412102566389672039332629212150182538962354990325582005161644078950894247478796417513195347746608263793291316334126170111),
    Int.ofNat (nat_lit 125023285082737694671810810745904760801017084567847833856440640479590559283369603586646756746646998015225963231446687499621714422957966099750461950851359150323953749472250208308241297857402965762052529683003690184484951813165162931609761429703068541810462921893047080865985537619544115367594035492854460622765370300739912983001391116979350871750055782570083075061588746738280360583451410867366246648408538185621382139635913699869889943294395261012196415935359549556457754943526810067646994710528),
    Int.negSucc (nat_lit 793558132918958292630363048559380650121900298042396399237055783208900701916284797481086170080771083195982209929527473943135554234448826034633827289485146233924638628216296007593916879008541303788786273500193009638643695225540144181918846648211832120855055366603248364024895863379179558326512687524172288354813114311595514129738193398823750525231404050872129053314038864148597388464456208436160624131580363824582765793140896281599983730301076259060079890098501938524015196372996026531839),
    Int.ofNat (nat_lit 3450983985661109579389026544845230460144058511639093156534900257639710577787758046050966485711492901120595819744710219574236663447522362044070975580966744990193685622873389817697632577401034964634285620054541953155931207050081414768429889550963288435025427808091746404724908169955863275667778100595732560452443992449796231544050944700932195842426644453553029472307790395398078313699812416419196057477470614260107694155386110972232042423126034148924243921597106431241710731264000),
    Int.negSucc (nat_lit 10766857627882028174316260041337923542667076865534428154691812435985229658211899716681786287760383121981311059775374550251919335757853205239800134044074468846542984939153289841500030828109870210988993764746046143219806783218069872192597957648892890981901960790272133519825830049773715293610616200231180617124247891564832862430248668872543326935070335962428132206231986870144022971112603076286354354856349657269094650389944210892734144210604990450845995587712584651898879),
    Int.ofNat (nat_lit 25021584531125109009574768875780117558751060896066215204411295228209705871677649621560514880927196983890351034034504927168366009178281274453365077384168968513748817737630782058651265187221744909304990768867723089334902133819397277652137007423461397665253144576237108629960410412200960805879584809430232764991075179339754937606075109759517918003075544665817835701252643466911602821002482400311602692682980965594841134869240139416064949749036791502856739830628352),
    Int.negSucc (nat_lit 44654816816660674913668191996639800425241808656687949278588379326951756411148760436876725316978764629018368389771215762238049914960105486605302612148525802525955439193371978129396050548022180233341898901713796538111059621781883680807194112398276541783676048716665097767874943955451887029452652259711497830920818255624934251808161324497510905363641183603087753471942128310331077680554908502931353249299906483617029211967325035188515364650599515391262719),
    Int.ofNat (nat_lit 62734097281394154912687040392015573006372516792369534464422775711104524887908006715264113616404285491963845123920985214441393801070691760477145666276617424041861827756861600983976601161582904897930124248625125817400588916049089461080214401091233535732922979341562541217215532919361529940161114621632583008399404259066382993724933225635009175115936520691903354126994111043552623986485094141186654184663169226292942142117924864213660504344756224),
    Int.negSucc (nat_lit 70792984077465031947676682253820275116759652936314646636601170582924614864908872707437575527624880561789577993817003827970279250729124280401552436292807440490957603658988460299974235399057275640513525588792780741855965788427094317369447315858671005090649662423515284897247573816901413031564746632387453989204802711909436162559141136808847393818101933286164301480797701523148159073538432823194210603726670260148483111373397907690487807),
    Int.ofNat (nat_lit 65244021880673010366405608464615941216749785850020559872778255633059419044802753243518181327455216772312002335285684968632614657334896191968229925441990498640936897687396762920206738107035687512479520980944396973838883442131683645094473585013262368647860806236007881653648010885522538703218194713459066822951234414946110596119798069833564756611894347929176860916181534044779908580109089201576017998851521662866256000540737536),
    Int.negSucc (nat_lit 49790701987858436907638692270527144553510794731085181415020182939875632290284037240012343755073261310482395114897160253138862781788815312181797210335543697852334920060950206776326439510299740891071554803803361404846233397124764979642437026361605195819184622620347244545632493096322191213212441399955549021679792760377150323363040714486406492788581065881073229084059281798444177047350417314926286962868784503231348735),
    Int.ofNat (nat_lit 31830436239173929693021681521587724211400032412881451729913411679741516321451592211888871051680702460268433173094132568282882118835085895135039591622222313198495119733679781352405017392761002865875302279226337700337722536596950135132542613432005916110304819062358456528218998443703892619691665964366243361291481635719582958378258821115668549662173481636379786055034293862124736147668697327983973918251679744),
    Int.negSucc (nat_lit 17214038684262873790556111570852091271245732672322575492929285117147890426336459288164236022154815415118756782333941971764484502406448055271763715814364956229145346349015732576002993477929385668448539599693579051621755441276644028776284170219457358830895869613127509291529006918027401664769838456253393136142625978062481084174941307243400091288317819976147002417077689125301281989024898531542958079),
    Int.ofNat (nat_lit 7941483844387961463903718678463913672985805005848744439716725556512779010088718390810258728149867113403535971611498903750438835915973934176480611945124296325686580272293195968792502173016530968155509191702299149977430774417540951601122375661876852892488616637979508338237062393133070327424724179851409543824237245637957682588802725762065625359477814030174197642069810022562891420569436160),
    Int.negSucc (nat_lit 3147859411694974188871993945586882726723398175819443398689004555299535644917584958928414524843566708878453324413718260045892197912233559546398900519501462355633692923710799970486157769029346057269342379477358572637439351412262623650873703314168548274769786174365757567632178122216822454137289956323098928103153296689826667951964791639776547180075392840052850268824778244871946239),
    Int.ofNat (nat_lit 1078715037430836180601086270893866351471571508768836473434549145613947450925091973295586003367150710546810658293958915621483907163691072587166720537016998970724606319708060373090756732857652580332401375909005693678916963143663189255551079100118031745804989811487677204136282699073580751212112044720604349761051167861586620565047815827420264608801986640959339753608577024),
    Int.negSucc (nat_lit 321284846487389063954818444628934051309374429269706865029558918621108916810260158221801589480288079445801012091511802350571003043802231666958295344683438340672294451529995359684667715778710831672357924119969693460586275535433093646145126280571723115653005819648901548052279453980639101626710803347833574208082639221080092972514218918136506056201831462752747519),
    Int.ofNat (nat_lit 83552980051456281365260066722688713595493378041715061714053176322907742055741757914885721589664360105080184712429514882122532354986775169742908914546957906134389829805394627308433453754083881222306212207066201015633810650049825100133000717469852804747382769447373883120434675814774148978728318205017336607765011550731808690227013609983517460675952640),
    Int.negSucc (nat_lit 19047546057526578124906956641444084964007301155494765857495780301886485318547523031910220287112313519966705337543388229051929312201430436201428743795948905511755874038244807430566443789457915497653665518115178210051074224218012050295161944978623987768798508701776676320131371564362645137167186957997789053391146160315316565756499305208741887),
    Int.ofNat (nat_lit 3819360859415958919099923094038932175185125678450616396990520376352831073183277966628850430579157694925074274035835416581307367523449802046660644546229883212930829938929709676063375534516488435748204298295991802632187300029794619450406717492063124976480281256861248642645391402314947686437905457770431981056931518555922960310337536),
    Int.negSucc (nat_lit 675557332488458903765568642060781068954861042599647121943375755916423962741714437273534471639391630564827716802984039883898994789511715995228470308751973341595314209687208960210269522834105954756078934853693652260103896192877668106607498359356540292116341308655687232807272671354024970810927036717376120664874184192557055),
    Int.ofNat (nat_lit 105655845602523562071915925409973440985878503897240745201240318705865284196632117089900687275749476834807728510030272230765801958116223585187132974686854253140832684931395078001405452994038994783461430608181245308224825172970250805617531040104946347225758211124121597281936066281859757806851102362603844779638784),
    Int.negSucc (nat_lit 14639731851110053476519401311959493893756841065706581336111077145416734318718811774680317492921594626746050457455390960134863562159727050425173716551254454468748038467821441995219463463168197182542919167906550177909069453064370768228350889993453568295319156991067631409114821949459887482518807368433663),
    Int.ofNat (nat_lit 1799897588882028132324356301789579655196655425234705831756340914986217652519792656975460831126057009972909200307094372135069604333750530982419083476755619616635005858383078114575365218175125065371756347310764328393528686628714753293021562786427521371768140782075199355160014005405982348279808),
    Int.negSucc (nat_lit 196575226186788349761740833562927141789944306719927360311987790328222349791041417022205622349587765609616583451272165785094159399287743271574192583485712253838963792152194301475611329315423994797964347474477431987228118686278203717830695263533564262656559665419438989009877739765759),
    Int.ofNat (nat_lit 19085094922882137157751497624719066096733368994487982232907802893992435014049597864183738764512359591296844444425200036352399513573766824423263128056313364813766545854156944268345453565921222383041234355030502157351029068578026789751530480158146445139244625323684274372608),
    Int.negSucc (nat_lit 1647740104993782240030870288606819932760526099989549090142406659520843827840427327370063523038084857865526181203379199793924370754092835053756067041647083890535568238855546638192260851627664724957044578683464409735771557004237253882525874678378523304576113704959),
    Int.ofNat (nat_lit 126496255107831153914188941091694457695649161465271504827982003125729643646570808736665620301953112597699806581803677634418838728167151286132536086349673246398916614388610350924259742423837842359823841685398810010623240781166045463178963967128478154752),
    Int.negSucc (nat_lit 8630572699046012894815133499666474933883900710653788475117963391259813235855825223764936421475785076399787052311316877149655394854178170858646504486802519375486359909485683383875031300584266275189432683259698308360467231214059463075912744959),
    Int.ofNat (nat_lit 522820030446624296101519115871109123306529859915284807524219240119530927639252939957075966668086025857654592143889322833497070568300405426001126848546365967244409904795622260140089181991254055960353557813761830871104060469354168320),
    Int.negSucc (nat_lit 28078454840497532377056045222954138195924851449249345813354020415808600093322416401469539524751736239936407024957063287131346732041549336017484935655991228757788177624650218165763359740782265699779660259545855764780285951),
    Int.ofNat (nat_lit 1334178692905244890773794127820450317108457333188850951728656235748610503009946664815002023547378278985509653588808621255861712557457338020863162775738830284539180602458379707553932825828208186533863181221101568),
    Int.negSucc (nat_lit 55937627607493710558272949234696380577193782392230655114776257869842755486970778451505193884135656984960770878014201664775723588633505717183727200129559623690509044764395758668717646128015620331012095),
    Int.ofNat (nat_lit 2062256242866890852344386987072194160890682689357452861007252887884579588751741084376254232026877159980403916567017341106771180951980566312231144295162175414195265030649164046442098140905472),
    Int.negSucc (nat_lit 66563100608712935367695371267535188587497277971222981823714738018698697418992198615634856703824443971820788858957547308492766316321490153374841488654306591390993274840794372505599),
    Int.ofNat (nat_lit 1870661805322614518435771635577000344600698324923354412029919093985307070805268949464619738578408644721151449999097624212024803663075106916249128204093512615958778216448),
    Int.negSucc (nat_lit 45460614440648340137000930222659285406090816956278264245652531732231824238768763817243591013696992274818918592732246741135329604510210456489057341332908933119),
    Int.ofNat (nat_lit 947042979604440176434748987618358194525563354219026657698991723405384086350711969244251167463521249032801875426795064664923613502640979460875091968),
    Int.negSucc (nat_lit 16724608702763951545349872915971023674719680254900179969059439201836655870991875280220595717931478074420884484974318376109201473759346687),
    Int.ofNat (nat_lit 246763594578129867132166001102636490851908457197664710522772375152984773326712369349271944818692117595349733593486745619398656),
    Int.negSucc (nat_lit 2983268721994110946828341359663260168489659429575616697802937138832806297268874057055593790605643505171242059563007),
    Int.ofNat (nat_lit 28763059929437695672555025128077458411009846791983540230462696608249083945101596917892642807997007921152),
    Int.negSucc (nat_lit 212539346939899455477074438075966140678463435859642294931039959156822453999007261650484985855),
    Int.ofNat (nat_lit 1129577276174682512769561549072463772697706945947121643041806050465018783320768512),
    Int.negSucc (nat_lit 3841792400068966170740049649900297370993293080212031578557264460513279),
    Int.ofNat (nat_lit 6277101735386680763835789423207666416102355444464034512896)]

/-- The threshold. -/
noncomputable def firstCut : Nat := 538795616

noncomputable def tailCut : Int := Int.ofNat (nat_lit 38694891011)

/-- A grid point below the threshold at which `P` is negative. -/
noncomputable def lowPoint : Int := Int.ofNat (nat_lit 538795188)

/-- Numerator of the claimed bound; the denominator is `10^10`. -/
noncomputable def boundNum : Nat := 3194510401

/-- The cut points of block 0 (intervals 0 to 45). -/
noncomputable def cuts0 : List Int := [Int.ofNat (nat_lit 538795616), Int.ofNat (nat_lit 543453342), Int.ofNat (nat_lit 548111068), Int.ofNat (nat_lit 557426521), Int.ofNat (nat_lit 576057427), Int.ofNat (nat_lit 613319239),
    Int.ofNat (nat_lit 687842863), Int.ofNat (nat_lit 762366487), Int.ofNat (nat_lit 799628299), Int.ofNat (nat_lit 818259205), Int.ofNat (nat_lit 836890111), Int.ofNat (nat_lit 841547837),
    Int.ofNat (nat_lit 846205563), Int.ofNat (nat_lit 848534426), Int.ofNat (nat_lit 849698857), Int.ofNat (nat_lit 850863289), Int.ofNat (nat_lit 852027720), Int.ofNat (nat_lit 853192152),
    Int.ofNat (nat_lit 855521016), Int.ofNat (nat_lit 864836469), Int.ofNat (nat_lit 874151922), Int.ofNat (nat_lit 911413734), Int.ofNat (nat_lit 985937358), Int.ofNat (nat_lit 1134984606),
    Int.ofNat (nat_lit 1172246417), Int.ofNat (nat_lit 1209508229), Int.ofNat (nat_lit 1218823682), Int.ofNat (nat_lit 1223481408), Int.ofNat (nat_lit 1225810271), Int.ofNat (nat_lit 1228139135),
    Int.ofNat (nat_lit 1230467998), Int.ofNat (nat_lit 1232796861), Int.ofNat (nat_lit 1237454588), Int.ofNat (nat_lit 1246770041), Int.ofNat (nat_lit 1284031853), Int.ofNat (nat_lit 1433079101),
    Int.ofNat (nat_lit 1582126349), Int.ofNat (nat_lit 1600757255), Int.ofNat (nat_lit 1619388161), Int.ofNat (nat_lit 1624045887), Int.ofNat (nat_lit 1628703614), Int.ofNat (nat_lit 1631032477),
    Int.ofNat (nat_lit 1633361340), Int.ofNat (nat_lit 1635690203), Int.ofNat (nat_lit 1638019067), Int.ofNat (nat_lit 1647334520), Int.ofNat (nat_lit 1656649973)]

/-- Leading words of the certificates of block 0. -/
noncomputable def leads0 : List Lead := [
    ⟨1772, nat_lit 3159840699473852523,
      [nat_lit 3139850368294004369, nat_lit 19440404458008638, nat_lit 40206153670520, nat_lit 403537712142, nat_lit 75563454, nat_lit 4004719,
        nat_lit 4226, nat_lit 17, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1774, nat_lit 2320641975067242669,
      [nat_lit 745626770161074181, nat_lit 4971026403268002, nat_lit 8435660227082, nat_lit 101024439710, nat_lit 4766795, nat_lit 969672,
        nat_lit 1191, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1774, nat_lit 4451837008957092262,
      [nat_lit 1370197876863360885, nat_lit 20399495011447431, nat_lit 48140308967686, nat_lit 1605612712609, nat_lit 1238339509, nat_lit 58602970,
        nat_lit 175466, nat_lit 881, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1775, nat_lit 4064075686725981247,
      [nat_lit 1121525739129645948, nat_lit 41809252958114521, nat_lit 41384626641639, nat_lit 12298551671924, nat_lit 51218596792, nat_lit 1613735520,
        nat_lit 13480459, nat_lit 75756, nat_lit 1336, nat_lit 3, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1776, nat_lit 3280425796991322096,
      [nat_lit 627875101490423081, nat_lit 79840572787010797, nat_lit 909989027632276, nat_lit 79846659727344, nat_lit 1569460309697, nat_lit 31817040345,
        nat_lit 988936803, nat_lit 1287404, nat_lit 276933, nat_lit 2612, nat_lit 19, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1776, nat_lit 3737383165225376005,
      [nat_lit 308122082736385753, nat_lit 199380796768686168, nat_lit 17108775268429126, nat_lit 369340469695592, nat_lit 63226794043396, nat_lit 417682678321,
        nat_lit 97532626887, nat_lit 2300677336, nat_lit 54076785, nat_lit 2837414, nat_lit 21199, nat_lit 1050,
        nat_lit 30, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1775, nat_lit 4376859552908207918,
      [nat_lit 2140217127331242235, nat_lit 7113827479754062, nat_lit 28419270584525541, nat_lit 1243416932025644, nat_lit 59649496270696, nat_lit 3934809778789,
        nat_lit 24341597663, nat_lit 5052192134, nat_lit 62060676, nat_lit 2570914, nat_lit 80227, nat_lit 219,
        nat_lit 27, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1774, nat_lit 2924730441247200344,
      [nat_lit 1525182295999644675, nat_lit 94616318472690260, nat_lit 2572422325908789, nat_lit 203341811365272, nat_lit 575149817165, nat_lit 105229392444,
        nat_lit 1112873365, nat_lit 20939804, nat_lit 400781, nat_lit 414, nat_lit 57, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1772, nat_lit 4053841436280476928,
      [nat_lit 1824817436675768777, nat_lit 107639108389828153, nat_lit 115300974656131, nat_lit 45511479273424, nat_lit 279863881079, nat_lit 4847736776,
        nat_lit 46510214, nat_lit 159071, nat_lit 3029, nat_lit 4, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1771, nat_lit 2522535183281880204,
      [nat_lit 1940170035714391255, nat_lit 209715146259886088, nat_lit 1124469746496728, nat_lit 77717560688181, nat_lit 760212476986, nat_lit 6980568987,
        nat_lit 99797118, nat_lit 108436, nat_lit 5549, nat_lit 15, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1768, nat_lit 4401678364890235868,
      [nat_lit 1825745803830548393, nat_lit 99376941033488317, nat_lit 231999751407970, nat_lit 2113949745336, nat_lit 6659495611, nat_lit 10199838,
        nat_lit 49214, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1767, nat_lit 3071974284831343503,
      [nat_lit 2084862102880121130, nat_lit 192788883824925746, nat_lit 529489191617565, nat_lit 3956846883268, nat_lit 13775532038, nat_lit 17646632,
        nat_lit 98158, nat_lit 13, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1765, nat_lit 2646164683868377309,
      [nat_lit 1883193895812517253, nat_lit 187825005800051517, nat_lit 287887399503755, nat_lit 936999121340, nat_lit 1759394643, nat_lit 974335,
        nat_lit 3054, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1762, nat_lit 4179562461704630617,
      [nat_lit 3053821791248458917, nat_lit 370372993689152494, nat_lit 298978784030631, nat_lit 455241075366, nat_lit 444092047, nat_lit 113785,
        nat_lit 190, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1760, nat_lit 4093820851601151893,
      [nat_lit 421243220687850425, nat_lit 1466969868163378751, nat_lit 1224768927469710, nat_lit 1785335546315, nat_lit 1787043717, nat_lit 433853,
        nat_lit 759, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1762, nat_lit 3735049747012573654,
      [nat_lit 2813807319298362697, nat_lit 363024985614240313, nat_lit 313261142597613, nat_lit 437371568605, nat_lit 449298367, nat_lit 103152,
        nat_lit 189, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1764, nat_lit 3063720584054785859,
      [nat_lit 1425714629495587582, nat_lit 89806194135716903, nat_lit 80046973776759, nat_lit 107090685413, nat_lit 112928092, nat_lit 24463,
        nat_lit 47, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1765, nat_lit 4606475126290837952,
      [nat_lit 2493906407915976505, nat_lit 176682441088103743, nat_lit 330298740645600, nat_lit 829516688569, nat_lit 1820354396, nat_lit 719506,
        nat_lit 3009, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1768, nat_lit 3528691797600357709,
      [nat_lit 2954468028306371458, nat_lit 332499625163042385, nat_lit 2892048363128231, nat_lit 23599293774515, nat_lit 237686603068, nat_lit 261493911,
        nat_lit 6052455, nat_lit 6280, nat_lit 65, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1770, nat_lit 2995858834317299221,
      [nat_lit 1367397728744692642, nat_lit 73921833479636091, nat_lit 807830850578404, nat_lit 4699100924563, nat_lit 60488418430, nat_lit 23795949,
        nat_lit 1453774, nat_lit 2128, nat_lit 14, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1772, nat_lit 3450490353584675188,
      [nat_lit 2545667260892528765, nat_lit 189497414689726038, nat_lit 14894569926545951, nat_lit 108457700139425, nat_lit 15070761668288, nat_lit 72182750790,
        nat_lit 5059147052, nat_lit 52880204, nat_lit 652965, nat_lit 12264, nat_lit 3, nat_lit 1,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1774, nat_lit 3135976970327270941,
      [nat_lit 1551131456097355812, nat_lit 68082155977337165, nat_lit 24910861682726346, nat_lit 1070652111554490, nat_lit 74652985777117, nat_lit 3538232243316,
        nat_lit 63547274323, nat_lit 4401441595, nat_lit 3364167, nat_lit 2502800, nat_lit 32187, nat_lit 510,
        nat_lit 16, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1774, nat_lit 4207448248521828117,
      [nat_lit 1183116815001732911, nat_lit 733201122324516684, nat_lit 83626423171920466, nat_lit 20076345329936447, nat_lit 1605063403066357, nat_lit 150447672305178,
        nat_lit 11784693381844, nat_lit 382330797820, nat_lit 39855841051, nat_lit 35169993, nat_lit 66580857, nat_lit 1386669,
        nat_lit 41272, nat_lit 2213, nat_lit 21, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1773, nat_lit 3325014845154486910,
      [nat_lit 1424909938313238142, nat_lit 41474280519743437, nat_lit 5167199171739495, nat_lit 56904330981059, nat_lit 4395903345944, nat_lit 36651288335,
        nat_lit 1386791468, nat_lit 11997572, nat_lit 179914, nat_lit 2169, nat_lit 7, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1771, nat_lit 3952983744660876530,
      [nat_lit 3467509042257818846, nat_lit 381221673659532871, nat_lit 14454119862024729, nat_lit 532512974638012, nat_lit 12396267769006, nat_lit 277020855036,
        nat_lit 3665889524, nat_lit 67429302, nat_lit 356834, nat_lit 9205, nat_lit 5, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1768, nat_lit 4098726628339684646,
      [nat_lit 2712073225710368202, nat_lit 235128562232975299, nat_lit 1060868245504108, nat_lit 20671493925397, nat_lit 61223316999, nat_lit 643601704,
        nat_lit 1101310, nat_lit 8908, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1766, nat_lit 3694114224141939058,
      [nat_lit 2553975422483572308, nat_lit 243608051444275561, nat_lit 403923919127190, nat_lit 5376232260764, nat_lit 6181085986, nat_lit 41533116,
        nat_lit 27701, nat_lit 140, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1764, nat_lit 3124120587568373004,
      [nat_lit 2165664066151413500, nat_lit 246967738300977410, nat_lit 169448225775091, nat_lit 1365876259101, nat_lit 678574735, nat_lit 2630016,
        nat_lit 760, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1762, nat_lit 3098842463318306001,
      [nat_lit 728643291026599205, nat_lit 995479081040895519, nat_lit 589957022245694, nat_lit 5515268950459, nat_lit 2460832670, nat_lit 10601294,
        nat_lit 2759, nat_lit 8, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1764, nat_lit 2406685394066671631,
      [nat_lit 1815499662525155463, nat_lit 250506664596992325, nat_lit 125333052225322, nat_lit 1390481409384, nat_lit 551375421, nat_lit 2668644,
        nat_lit 619, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1765, nat_lit 4023116590613048466,
      [nat_lit 1912594969705682455, nat_lit 125938411194368906, nat_lit 51500307636670, nat_lit 700433539775, nat_lit 243563903, nat_lit 1342500,
        nat_lit 274, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1767, nat_lit 3103345402963192290,
      [nat_lit 1714553360974541744, nat_lit 126705187523191402, nat_lit 69210348408799, nat_lit 2827959110816, nat_lit 1560282411, nat_lit 21646318,
        nat_lit 7094, nat_lit 70, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1769, nat_lit 2728866290839470613,
      [nat_lit 1619988320551645914, nat_lit 127302777925019932, nat_lit 1721151429543, nat_lit 11450544736599, nat_lit 6211392588, nat_lit 349951512,
        nat_lit 119541, nat_lit 4458, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1772, nat_lit 2366509944090999937,
      [nat_lit 2049870609881506326, nat_lit 239604427567775728, nat_lit 3634935346429918, nat_lit 358527678108811, nat_lit 1890038925967, nat_lit 176921335696,
        nat_lit 463944531, nat_lit 34110849, nat_lit 149219, nat_lit 3263, nat_lit 24, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1775, nat_lit 2546211990497579039,
      [nat_lit 1974739202487177039, nat_lit 85002779444130997, nat_lit 97198608875457495, nat_lit 974692488935332, nat_lit 1233086737764126, nat_lit 33727642751529,
        nat_lit 4728129506965, nat_lit 85404565863, nat_lit 10505140841, nat_lit 30738086, nat_lit 13792603, nat_lit 160759,
        nat_lit 9267, nat_lit 262, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1775, nat_lit 3209731836024101981,
      [nat_lit 1706718446529538042, nat_lit 515484863095409532, nat_lit 82260226256440190, nat_lit 20890850665904233, nat_lit 476940770898550, nat_lit 84345124967935,
        nat_lit 2170376112337, nat_lit 198534203546, nat_lit 3034609432, nat_lit 303352457, nat_lit 461457, nat_lit 284564,
        nat_lit 3243, nat_lit 136, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1773, nat_lit 3119330843026176069,
      [nat_lit 1208867649201080025, nat_lit 38222543452003226, nat_lit 2159644795001730, nat_lit 19436237250655, nat_lit 93691512996, nat_lit 1383677125,
        nat_lit 3001444, nat_lit 46673, nat_lit 99, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1771, nat_lit 4372291934140271974,
      [nat_lit 3177166697867404941, nat_lit 263746256013174706, nat_lit 9815444797828725, nat_lit 68951956423222, nat_lit 502904192733, nat_lit 5117246219,
        nat_lit 17724927, nat_lit 169976, nat_lit 528, nat_lit 3, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1769, nat_lit 4091766292985859908,
      [nat_lit 1699002450892180142, nat_lit 84906467575055070, nat_lit 654661795285655, nat_lit 972238684416, nat_lit 2255174874, nat_lit 4667208,
        nat_lit 5128, nat_lit 9, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1768, nat_lit 2796148987156982289,
      [nat_lit 1976132187771178487, nat_lit 185708553545823946, nat_lit 1339702365377139, nat_lit 1852055312063, nat_lit 4730865865, nat_lit 9038745,
        nat_lit 10860, nat_lit 18, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1765, nat_lit 4347967581559283763,
      [nat_lit 3314210063571383814, nat_lit 395718198293297903, nat_lit 1361513706762813, nat_lit 889960400431, nat_lit 1222884127, nat_lit 1100769,
        nat_lit 706, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1763, nat_lit 3748800811334422495,
      [nat_lit 331486472590129984, nat_lit 1648563948952709255, nat_lit 5502223932262904, nat_lit 3460960581532, nat_lit 4996253143, nat_lit 4322983,
        nat_lit 2896, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1765, nat_lit 4121020860601046250,
      [nat_lit 3280516404566676913, nat_lit 428729893161002847, nat_lit 1389198572901891, nat_lit 840001152983, nat_lit 1274755935, nat_lit 1060228,
        nat_lit 741, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1767, nat_lit 3541211413142714983,
      [nat_lit 1694316823492691815, nat_lit 111370114134408386, nat_lit 350608766084514, nat_lit 203563666039, nat_lit 324988283, nat_lit 259807,
        nat_lit 189, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1770, nat_lit 2449147322418640261,
      [nat_lit 2021916726326546615, nat_lit 244036687321053779, nat_lit 2867162563644159, nat_lit 5981084573806, nat_lit 43539151741, nat_lit 126030695,
        nat_lit 409414, nat_lit 1021, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1771, nat_lit 4277665266261017662,
      [nat_lit 2056696827663837889, nat_lit 139493782408585240, nat_lit 1477866635713652, nat_lit 2540500712254, nat_lit 23211361725, nat_lit 57062246,
        nat_lit 220246, nat_lit 459, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩]

/-- The cut points of block 1 (intervals 46 to 91). -/
noncomputable def cuts1 : List Int := [Int.ofNat (nat_lit 1656649973), Int.ofNat (nat_lit 1693911785), Int.ofNat (nat_lit 1731173597), Int.ofNat (nat_lit 1805697220), Int.ofNat (nat_lit 1880220844), Int.ofNat (nat_lit 2029268092),
    Int.ofNat (nat_lit 2327362587), Int.ofNat (nat_lit 2923551578), Int.ofNat (nat_lit 3519740568), Int.ofNat (nat_lit 4115929559), Int.ofNat (nat_lit 4712118549), Int.ofNat (nat_lit 5308307540),
    Int.ofNat (nat_lit 6500685521), Int.ofNat (nat_lit 7693063502), Int.ofNat (nat_lit 7991157997), Int.ofNat (nat_lit 8140205244), Int.ofNat (nat_lit 8214728868), Int.ofNat (nat_lit 8251990680),
    Int.ofNat (nat_lit 8270621586), Int.ofNat (nat_lit 8289252492), Int.ofNat (nat_lit 8298567944), Int.ofNat (nat_lit 8307883397), Int.ofNat (nat_lit 8317198850), Int.ofNat (nat_lit 8326514303),
    Int.ofNat (nat_lit 8363776115), Int.ofNat (nat_lit 8438299739), Int.ofNat (nat_lit 8587346987), Int.ofNat (nat_lit 8885441483), Int.ofNat (nat_lit 9481630473), Int.ofNat (nat_lit 9779724968),
    Int.ofNat (nat_lit 9854248592), Int.ofNat (nat_lit 9891510404), Int.ofNat (nat_lit 9910141310), Int.ofNat (nat_lit 9919456763), Int.ofNat (nat_lit 9928772216), Int.ofNat (nat_lit 9938087669),
    Int.ofNat (nat_lit 9947403122), Int.ofNat (nat_lit 9966034028), Int.ofNat (nat_lit 10003295840), Int.ofNat (nat_lit 10077819464), Int.ofNat (nat_lit 10226866711), Int.ofNat (nat_lit 10375913959),
    Int.ofNat (nat_lit 10674008454), Int.ofNat (nat_lit 11270197445), Int.ofNat (nat_lit 11419244692), Int.ofNat (nat_lit 11456506504), Int.ofNat (nat_lit 11475137410)]

/-- Leading words of the certificates of block 1. -/
noncomputable def leads1 : List Lead := [
    ⟨1774, nat_lit 3135861889451414237,
      [nat_lit 2684444938816302145, nat_lit 370381208653922060, nat_lit 12426008462142345, nat_lit 41559268646014, nat_lit 3343649178862, nat_lit 20707304760,
        nat_lit 514897926, nat_lit 2642149, nat_lit 51913, nat_lit 127, nat_lit 3, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1776, nat_lit 2986130878249338009,
      [nat_lit 1562503578190149828, nat_lit 130300620583588150, nat_lit 3133505470301345, nat_lit 7268433753413, nat_lit 914954835506, nat_lit 1348177254,
        nat_lit 142215086, nat_lit 179566, nat_lit 13495, nat_lit 5, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1778, nat_lit 2730775674983801624,
      [nat_lit 1737611510253306858, nat_lit 182716455828812641, nat_lit 5235299222070326, nat_lit 137115942300006, nat_lit 6825545449454, nat_lit 72837762359,
        nat_lit 4272176283, nat_lit 32730861, nat_lit 1493253, nat_lit 13392, nat_lit 303, nat_lit 3,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1779, nat_lit 3917005852040709087,
      [nat_lit 1701887739599630366, nat_lit 114142212430677739, nat_lit 1041142011402379, nat_lit 123631800303385, nat_lit 1902867348717, nat_lit 85292640629,
        nat_lit 1245362007, nat_lit 37078668, nat_lit 374648, nat_lit 11141, nat_lit 47, nat_lit 2,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1781, nat_lit 2850436817715139714,
      [nat_lit 1523153626669814130, nat_lit 102373398617792431, nat_lit 4351195381679476, nat_lit 508622221846627, nat_lit 12838606447434, nat_lit 1529867287712,
        nat_lit 22902998080, nat_lit 2473892321, nat_lit 36513284, nat_lit 2404928, nat_lit 44851, nat_lit 1365,
        nat_lit 36, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1782, nat_lit 4190488272713097820,
      [nat_lit 1925118880377806222, nat_lit 59290934485385926, nat_lit 27225283234464475, nat_lit 2741206680508295, nat_lit 464595485112258, nat_lit 24826074307194,
        nat_lit 3513401564154, nat_lit 161048726756, nat_lit 15703111280, nat_lit 728867029, nat_lit 41459314, nat_lit 2300470,
        nat_lit 58059, nat_lit 4860, nat_lit 12, nat_lit 6, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1784, nat_lit 2430878016550726210,
      [nat_lit 1105049095344224643, nat_lit 257473532738670866, nat_lit 71778077187672974, nat_lit 6250644173262147, nat_lit 2443143340543938, nat_lit 433305801393551,
        nat_lit 73682853583320, nat_lit 10735705710053, nat_lit 1236914693476, nat_lit 156826073238, nat_lit 11946619490, nat_lit 1523111753,
        nat_lit 63181288, nat_lit 10229948, nat_lit 114195, nat_lit 46326, nat_lit 696, nat_lit 128,
        nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1785, nat_lit 4146313220341683272,
      [nat_lit 2565060701782184088, nat_lit 384882920285530327, nat_lit 43572574741445939, nat_lit 5122739600469158, nat_lit 1112746674360689, nat_lit 287883707503414,
        nat_lit 27992377349744, nat_lit 7383481851585, nat_lit 292253232763, nat_lit 89735739802, nat_lit 2185675192, nat_lit 649931434,
        nat_lit 15377852, nat_lit 3075266, nat_lit 93509, nat_lit 9616, nat_lit 416, nat_lit 18,
        nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1787, nat_lit 3440046049444650280,
      [nat_lit 1831245586909903870, nat_lit 182726005780337197, nat_lit 9312731954906123, nat_lit 4912780545517988, nat_lit 1269610473126174, nat_lit 16230290489020,
        nat_lit 25146683280829, nat_lit 1424455645800, nat_lit 247604693734, nat_lit 17978793566, nat_lit 1564008070, nat_lit 117802006,
        nat_lit 7270220, nat_lit 479152, nat_lit 26576, nat_lit 1265, nat_lit 76, nat_lit 2,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1789, nat_lit 2630023108159426320,
      [nat_lit 1500987410081405354, nat_lit 265431430945273539, nat_lit 25352959624173271, nat_lit 2463615714272622, nat_lit 728063565238146, nat_lit 8185559488990,
        nat_lit 11525049999827, nat_lit 299290935362, nat_lit 99665408425, nat_lit 4153467445, nat_lit 548437644, nat_lit 26320997,
        nat_lit 2121587, nat_lit 100556, nat_lit 6198, nat_lit 251, nat_lit 14, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1790, nat_lit 3924792890132260875,
      [nat_lit 1802306009691708930, nat_lit 69135613515420616, nat_lit 16984346559042129, nat_lit 1330857703780901, nat_lit 634090528780530, nat_lit 621525160671,
        nat_lit 8870639352575, nat_lit 221881803784, nat_lit 69896233839, nat_lit 2740392365, nat_lit 343368963, nat_lit 16429800,
        nat_lit 1133318, nat_lit 59346, nat_lit 2728, nat_lit 141, nat_lit 5, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1792, nat_lit 3013806071276752822,
      [nat_lit 1831388923266011603, nat_lit 284754874216225444, nat_lit 4663898098452838, nat_lit 18772575674583043, nat_lit 24021395775648, nat_lit 1684134960306957,
        nat_lit 71964049910813, nat_lit 79103761531896, nat_lit 7238110591089, nat_lit 1736490585433, nat_lit 226757259734, nat_lit 20288709369,
        nat_lit 3659016197, nat_lit 135331556, nat_lit 36717133, nat_lit 509452, nat_lit 253548, nat_lit 948,
        nat_lit 1282, nat_lit 1, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1793, nat_lit 3747560365372604055,
      [nat_lit 958540853318668446, nat_lit 388424192153027858, nat_lit 205247251816081392, nat_lit 47223479589926587, nat_lit 3598572168598674, nat_lit 4332691739476837,
        nat_lit 539643609799549, nat_lit 92052116443934, nat_lit 23040929668605, nat_lit 253258318212, nat_lit 396211363106, nat_lit 15822637964,
        nat_lit 3716472145, nat_lit 270462341, nat_lit 21008960, nat_lit 2272355, nat_lit 73375, nat_lit 12224,
        nat_lit 148, nat_lit 46, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1793, nat_lit 3041978963045156421,
      [nat_lit 1118505569539696319, nat_lit 77817679212366094, nat_lit 10269031514622666, nat_lit 1176462677352301, nat_lit 8168260831364, nat_lit 3468113876263,
        nat_lit 119622899352, nat_lit 3381835858, nat_lit 232989432, nat_lit 122519, nat_lit 205592, nat_lit 2554,
        nat_lit 98, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1792, nat_lit 2459834112946146533,
      [nat_lit 1223784159754330003, nat_lit 36280161268903161, nat_lit 5786647506440011, nat_lit 95607260778116, nat_lit 4337882392722, nat_lit 145949590803,
        nat_lit 476918054, nat_lit 68641969, nat_lit 500635, nat_lit 14234, nat_lit 207, nat_lit 1,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1790, nat_lit 3312744781264001704,
      [nat_lit 1711280221086002560, nat_lit 92047719855893589, nat_lit 3245083307572251, nat_lit 3065226438903, nat_lit 847100504459, nat_lit 7388615397,
        nat_lit 69834038, nat_lit 1182447, nat_lit 143, nat_lit 78, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1788, nat_lit 4510065814227298317,
      [nat_lit 2157378483538738976, nat_lit 121199195045289450, nat_lit 1602681866593891, nat_lit 2634690665432, nat_lit 120700222728, nat_lit 352046875,
        nat_lit 3060021, nat_lit 17912, nat_lit 20, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1787, nat_lit 3492830413026521959,
      [nat_lit 1390803343834728039, nat_lit 67729822562451672, nat_lit 390122549137679, nat_lit 561047589850, nat_lit 7903108400, nat_lit 8857147,
        nat_lit 54412, nat_lit 134, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1786, nat_lit 2535542553998395410,
      [nat_lit 1660807142152660268, nat_lit 144704361111373987, nat_lit 759740534693845, nat_lit 1442219135559, nat_lit 16193829572, nat_lit 14547963,
        nat_lit 117290, nat_lit 259, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1784, nat_lit 2381864643426094175,
      [nat_lit 1547833972575477736, nat_lit 151464538984600328, nat_lit 370515051795504, nat_lit 421730212879, nat_lit 2054221068, nat_lit 751351,
        nat_lit 3857, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1781, nat_lit 4095276376708332429,
      [nat_lit 2547605955607116822, nat_lit 1246951266762499706, nat_lit 2907502934982374, nat_lit 3703890711663, nat_lit 16567556453, nat_lit 5132892,
        nat_lit 31848, nat_lit 30, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1782, nat_lit 4542715968474290728,
      [nat_lit 3783265818220065236, nat_lit 640737386519293901, nat_lit 1422791743225571, nat_lit 2018200466791, nat_lit 8339967411, nat_lit 2113770,
        nat_lit 16407, nat_lit 14, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1784, nat_lit 4322204230342596752,
      [nat_lit 2244224317410835699, nat_lit 164402906828810111, nat_lit 347290885444086, nat_lit 546367407845, nat_lit 2096282893, nat_lit 411939,
        nat_lit 4219, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1787, nat_lit 3319485715686661400,
      [nat_lit 2824349644899709615, nat_lit 348867184954488219, nat_lit 2585398245704515, nat_lit 20853074651367, nat_lit 270268009889, nat_lit 54466636,
        nat_lit 9205947, nat_lit 26974, nat_lit 123, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1790, nat_lit 2440824994763371901,
      [nat_lit 1821856928400898783, nat_lit 194980907508815558, nat_lit 1983859497558148, nat_lit 57823505120958, nat_lit 1058986493746, nat_lit 2859204756,
        nat_lit 165099149, nat_lit 614281, nat_lit 10458, nat_lit 81, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1792, nat_lit 3060432386954200867,
      [nat_lit 2159680311893913256, nat_lit 214930204305736320, nat_lit 445798813615262, nat_lit 346260669140588, nat_lit 6575326336050, nat_lit 163185793193,
        nat_lit 5716605636, nat_lit 4667717, nat_lit 1874678, nat_lit 14030, nat_lit 285, nat_lit 4,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1794, nat_lit 3389622878631322705,
      [nat_lit 2180764472526902881, nat_lit 133146273966520266, nat_lit 18431701407926686, nat_lit 1631683302097175, nat_lit 26337751496889, nat_lit 5744794360057,
        nat_lit 89356349765, nat_lit 7400700793, nat_lit 251337886, nat_lit 3285830, nat_lit 249051, nat_lit 941,
        nat_lit 125, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1795, nat_lit 4100896993808931242,
      [nat_lit 654902465499551281, nat_lit 700110924979564140, nat_lit 82291325272019780, nat_lit 16350121472783265, nat_lit 2768638373973475, nat_lit 29491390279636,
        nat_lit 25285575803375, nat_lit 920942102741, nat_lit 89223954768, nat_lit 6547158055, nat_lit 85488666, nat_lit 18821220,
        nat_lit 248479, nat_lit 28150, nat_lit 872, nat_lit 21, nat_lit 1, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1795, nat_lit 2406956516258670873,
      [nat_lit 1639232770107133847, nat_lit 21756503570003673, nat_lit 33946729471949413, nat_lit 1900909157155571, nat_lit 81412339077557, nat_lit 8053273727557,
        nat_lit 33563158221, nat_lit 11828438158, nat_lit 269762646, nat_lit 6435037, nat_lit 297293, nat_lit 0,
        nat_lit 149, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1792, nat_lit 3848324639595388884,
      [nat_lit 2269282654116287740, nat_lit 141962077813726317, nat_lit 5773501681105364, nat_lit 5761004255722, nat_lit 1534773639980, nat_lit 12494113703,
        nat_lit 120817939, nat_lit 1887899, nat_lit 412, nat_lit 106, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1790, nat_lit 4166915351948755801,
      [nat_lit 2549231736369616657, nat_lit 193836728938535351, nat_lit 2852224078118521, nat_lit 4694098656805, nat_lit 216850918997, nat_lit 593331376,
        nat_lit 5185073, nat_lit 28985, nat_lit 23, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1788, nat_lit 4407387016116402842,
      [nat_lit 2632259331936498622, nat_lit 219214713545238978, nat_lit 1388456745467251, nat_lit 2004907441464, nat_lit 28317186504, nat_lit 29835689,
        nat_lit 183497, nat_lit 440, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1787, nat_lit 2593194707666553663,
      [nat_lit 1282802848520393850, nat_lit 115800873949504654, nat_lit 340485329635598, nat_lit 304174586831, nat_lit 1801243328, nat_lit 808581,
        nat_lit 3030, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1785, nat_lit 3867496936618942241,
      [nat_lit 1360552164741971885, nat_lit 479425219952454852, nat_lit 1341317247979596, nat_lit 1361546305803, nat_lit 7278475272, nat_lit 2888875,
        nat_lit 12551, nat_lit 13, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1786, nat_lit 2516247848601806734,
      [nat_lit 1269425697512627472, nat_lit 247692751407557642, nat_lit 659182152148483, nat_lit 753890214122, nat_lit 3671771655, nat_lit 1265764,
        nat_lit 6486, nat_lit 6, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1787, nat_lit 3530770872033325002,
      [nat_lit 1641198901214890825, nat_lit 127764067613319181, nat_lit 323265418436027, nat_lit 413807299303, nat_lit 1849973581, nat_lit 540623,
        nat_lit 3346, nat_lit 3, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1789, nat_lit 2798014395092548352,
      [nat_lit 1605856849357844769, nat_lit 133483766018383196, nat_lit 625275706030697, nat_lit 1878319407555, nat_lit 14934352269, nat_lit 6348849,
        nat_lit 111923, nat_lit 198, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1791, nat_lit 2630675849031624330,
      [nat_lit 1639295162927354391, nat_lit 144272249731397588, nat_lit 1149142424743450, nat_lit 9315742322122, nat_lit 120587146776, nat_lit 23183896,
        nat_lit 3873930, nat_lit 11670, nat_lit 41, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1793, nat_lit 2689870946697173425,
      [nat_lit 1746739378540447982, nat_lit 162525803274498825, nat_lit 1760927171126579, nat_lit 51650724702189, nat_lit 946134584738, nat_lit 2410950487,
        nat_lit 139927835, nat_lit 578104, nat_lit 7202, nat_lit 63, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1795, nat_lit 2889058146783202008,
      [nat_lit 1918308157389893157, nat_lit 180138451559642668, nat_lit 373550113006444, nat_lit 309866614764959, nat_lit 5956524365938, nat_lit 139593551855,
        nat_lit 5006293873, nat_lit 5687845, nat_lit 1373802, nat_lit 13280, nat_lit 143, nat_lit 2,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1796, nat_lit 4058201472513744596,
      [nat_lit 1642713592405053865, nat_lit 75830983268699448, nat_lit 2653959156533752, nat_lit 192120121620192, nat_lit 476304767632, nat_lit 137117798217,
        nat_lit 2154638099, nat_lit 25718389, nat_lit 869022, nat_lit 1978, nat_lit 138, nat_lit 1,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1798, nat_lit 2463497399244930213,
      [nat_lit 1020090733539886799, nat_lit 12765557048189075, nat_lit 13339590057499987, nat_lit 463717800301941, nat_lit 45022563705190, nat_lit 2947318468208,
        nat_lit 6683701365, nat_lit 4476640655, nat_lit 84440265, nat_lit 2385852, nat_lit 96421, nat_lit 2,
        nat_lit 45, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1798, nat_lit 3172327065394729550,
      [nat_lit 1002744418891476317, nat_lit 720566074832502896, nat_lit 25452133894052401, nat_lit 30696907368699903, nat_lit 2554578406402676, nat_lit 156691474849660,
        nat_lit 28940906068996, nat_lit 530134796264, nat_lit 102994633885, nat_lit 5615307807, nat_lit 94440051, nat_lit 15017285,
        nat_lit 214677, nat_lit 17758, nat_lit 639, nat_lit 7, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1796, nat_lit 3266360767969828808,
      [nat_lit 2608518006725927678, nat_lit 180375011511633897, nat_lit 25680142942376385, nat_lit 550497796486270, nat_lit 12991620348299, nat_lit 585913292939,
        nat_lit 2358653423, nat_lit 173196848, nat_lit 2480482, nat_lit 12060, nat_lit 502, nat_lit 2,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1793, nat_lit 4175099398486405074,
      [nat_lit 2549283701281619793, nat_lit 194870114800533075, nat_lit 3785206651380765, nat_lit 10492118604899, nat_lit 171349979633, nat_lit 1162857400,
        nat_lit 789369, nat_lit 27407, nat_lit 61, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1791, nat_lit 4499515604551926370,
      [nat_lit 2570925909506247393, nat_lit 229429754819292145, nat_lit 1947882500700899, nat_lit 1942735481720, nat_lit 24012147127, nat_lit 71213197,
        nat_lit 45809, nat_lit 452, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩]

/-- The cut points of block 2 (intervals 92 to 137). -/
noncomputable def cuts2 : List Int := [Int.ofNat (nat_lit 11475137410), Int.ofNat (nat_lit 11493768316), Int.ofNat (nat_lit 11512399222), Int.ofNat (nat_lit 11531030128), Int.ofNat (nat_lit 11568291940), Int.ofNat (nat_lit 11642815563),
    Int.ofNat (nat_lit 11717339187), Int.ofNat (nat_lit 11866386435), Int.ofNat (nat_lit 12462575426), Int.ofNat (nat_lit 13058764416), Int.ofNat (nat_lit 13207811663), Int.ofNat (nat_lit 13282335287),
    Int.ofNat (nat_lit 13319597099), Int.ofNat (nat_lit 13338228005), Int.ofNat (nat_lit 13356858911), Int.ofNat (nat_lit 13394120723), Int.ofNat (nat_lit 13431382535), Int.ofNat (nat_lit 13505906159),
    Int.ofNat (nat_lit 13654953407), Int.ofNat (nat_lit 13953047902), Int.ofNat (nat_lit 14251142397), Int.ofNat (nat_lit 14847331388), Int.ofNat (nat_lit 14996378635), Int.ofNat (nat_lit 15070902259),
    Int.ofNat (nat_lit 15145425883), Int.ofNat (nat_lit 15182687694), Int.ofNat (nat_lit 15219949506), Int.ofNat (nat_lit 15294473130), Int.ofNat (nat_lit 15443520378), Int.ofNat (nat_lit 15592567625),
    Int.ofNat (nat_lit 15741614873), Int.ofNat (nat_lit 16039709369), Int.ofNat (nat_lit 16337803864), Int.ofNat (nat_lit 16635898359), Int.ofNat (nat_lit 16933992854), Int.ofNat (nat_lit 17232087350),
    Int.ofNat (nat_lit 17828276340), Int.ofNat (nat_lit 18424465331), Int.ofNat (nat_lit 19020654322), Int.ofNat (nat_lit 19616843313), Int.ofNat (nat_lit 20213032303), Int.ofNat (nat_lit 20809221294),
    Int.ofNat (nat_lit 21405410284), Int.ofNat (nat_lit 22001599275), Int.ofNat (nat_lit 23193977256), Int.ofNat (nat_lit 24386355237), Int.ofNat (nat_lit 25578733218)]

/-- Leading words of the certificates of block 2. -/
noncomputable def leads2 : List Lead := [
    ⟨1790, nat_lit 2534939851118674496,
      [nat_lit 1282996372727370231, nat_lit 505949399750386015, nat_lit 3950063857198208, nat_lit 2891027576266, nat_lit 51408441586, nat_lit 139450888,
        nat_lit 121071, nat_lit 934, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1790, nat_lit 4167147555802931449,
      [nat_lit 2954908933633280229, nat_lit 553593189368500402, nat_lit 3987914317544457, nat_lit 1829682698151, nat_lit 54711177436, nat_lit 135638009,
        nat_lit 151416, nat_lit 961, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1792, nat_lit 3664386860328152338,
      [nat_lit 1893871926703481551, nat_lit 150396783123951939, nat_lit 1002065021166929, nat_lit 175816874648, nat_lit 14478028877, nat_lit 32741023,
        nat_lit 45639, nat_lit 246, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1794, nat_lit 3168938484919971513,
      [nat_lit 1907957911073702687, nat_lit 168436252123755505, nat_lit 2001395764039466, nat_lit 1105538188133, nat_lit 124943836263, nat_lit 489079023,
        nat_lit 1844313, nat_lit 16204, nat_lit 14, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1796, nat_lit 3192223294569565225,
      [nat_lit 2080397390443571812, nat_lit 203878080939392507, nat_lit 3851464533294641, nat_lit 20438123572938, nat_lit 1127217548454, nat_lit 6314717734,
        nat_lit 84359736, nat_lit 1067714, nat_lit 415, nat_lit 51, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1797, nat_lit 4562656872912812813,
      [nat_lit 1944485316090368065, nat_lit 123682663552694941, nat_lit 1668369043034756, nat_lit 22143361217471, nat_lit 623282968751, nat_lit 1737496858,
        nat_lit 59175513, nat_lit 521712, nat_lit 912, nat_lit 30, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1799, nat_lit 3309457980340276396,
      [nat_lit 1796429679520253736, nat_lit 147046201581672561, nat_lit 1796929877549053, nat_lit 165042733531522, nat_lit 5065991787635, nat_lit 20138031084,
        nat_lit 2628422012, nat_lit 26860983, nat_lit 367381, nat_lit 8790, nat_lit 16, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1802, nat_lit 2516620196198967664,
      [nat_lit 2005311215782616440, nat_lit 88333753350141892, nat_lit 65837773264810650, nat_lit 8421495846191715, nat_lit 349147989568096, nat_lit 115241235428918,
        nat_lit 4698451032221, nat_lit 351751749205, nat_lit 34284107353, nat_lit 267588541, nat_lit 74091258, nat_lit 2760109,
        nat_lit 47033, nat_lit 4884, nat_lit 47, nat_lit 4, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1802, nat_lit 4131425178712303296,
      [nat_lit 1151625551458197495, nat_lit 756374419132980047, nat_lit 13560892466657275, nat_lit 25804511921986017, nat_lit 2399457467963574, nat_lit 65404359112739,
        nat_lit 20332167909217, nat_lit 766739949221, nat_lit 40181439410, nat_lit 3804203715, nat_lit 40940156, nat_lit 5652854,
        nat_lit 199604, nat_lit 3435, nat_lit 330, nat_lit 4, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1801, nat_lit 2820571321257923047,
      [nat_lit 1663813558658225926, nat_lit 57120796227467587, nat_lit 11609069600541308, nat_lit 307953081603047, nat_lit 2892299533216, nat_lit 232995579683,
        nat_lit 2499952030, nat_lit 35374302, nat_lit 970067, nat_lit 3879, nat_lit 90, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1799, nat_lit 2721409559582073817,
      [nat_lit 2012804771571516051, nat_lit 176364063490357329, nat_lit 7467544704212979, nat_lit 58046347167367, nat_lit 935839891230, nat_lit 17167071949,
        nat_lit 41676836, nat_lit 979573, nat_lit 8105, nat_lit 1, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1796, nat_lit 3596465158035026357,
      [nat_lit 3058956675031341136, nat_lit 492579777477675976, nat_lit 8074873651947471, nat_lit 20868604427164, nat_lit 312762612183, nat_lit 2223002590,
        nat_lit 974790, nat_lit 37438, nat_lit 125, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1794, nat_lit 3787052805619097255,
      [nat_lit 196414038920709901, nat_lit 566240583126862491, nat_lit 4148614394485783, nat_lit 3971600862878, nat_lit 44112731390, nat_lit 139624781,
        nat_lit 1144, nat_lit 637, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1795, nat_lit 4434085248452462999,
      [nat_lit 2463242118084275398, nat_lit 308187762718350253, nat_lit 2102459965772118, nat_lit 1527922870979, nat_lit 23730886672, nat_lit 69683001,
        nat_lit 9905, nat_lit 336, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1798, nat_lit 2332150898868969887,
      [nat_lit 1602229291056452789, nat_lit 173159010693699397, nat_lit 2129890663369124, nat_lit 1554467680338, nat_lit 104909072014, nat_lit 551288216,
        nat_lit 426499, nat_lit 11561, nat_lit 29, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1799, nat_lit 3501503911550865370,
      [nat_lit 1544997417304872487, nat_lit 99397685927185952, nat_lit 1068631319878375, nat_lit 337417725684, nat_lit 58976954881, nat_lit 267004671,
        nat_lit 406571, nat_lit 6297, nat_lit 13, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1801, nat_lit 2601320945691129557,
      [nat_lit 1430895058485025942, nat_lit 118398665055620910, nat_lit 2074275089547332, nat_lit 9006400517156, nat_lit 545502191287, nat_lit 3890666326,
        nat_lit 23249309, nat_lit 448345, nat_lit 1569, nat_lit 8, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1803, nat_lit 2428561214183868108,
      [nat_lit 1539209132241879851, nat_lit 152194031374938343, nat_lit 3272330802575167, nat_lit 109185736175157, nat_lit 5290597492489, nat_lit 38779769336,
        nat_lit 1490978362, nat_lit 33117511, nat_lit 123542, nat_lit 3013, nat_lit 23, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1805, nat_lit 2642288476151023530,
      [nat_lit 1785454469409221180, nat_lit 172172335283145462, nat_lit 2825907527770538, nat_lit 1093169592377921, nat_lit 40617064079960, nat_lit 950427095480,
        nat_lit 100901737944, nat_lit 2194517524, nat_lit 10046958, nat_lit 821261, nat_lit 11854, nat_lit 936,
        nat_lit 14, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1806, nat_lit 3620458206827670314,
      [nat_lit 1340744761794958274, nat_lit 6739788552369545, nat_lit 12239421373017352, nat_lit 704833892631392, nat_lit 11756028692792, nat_lit 2334744128001,
        nat_lit 80456855169, nat_lit 752952403, nat_lit 8402542, nat_lit 461233, nat_lit 35852, nat_lit 731,
        nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1807, nat_lit 2589288825261784321,
      [nat_lit 358666519489602891, nat_lit 514167831816952776, nat_lit 32538917576699043, nat_lit 13682728481714227, nat_lit 2707906999138003, nat_lit 213769466123295,
        nat_lit 9028268796359, nat_lit 373841844259, nat_lit 32272050896, nat_lit 2258821029, nat_lit 77971652, nat_lit 287532,
        nat_lit 71440, nat_lit 1804, nat_lit 34, nat_lit 2, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1805, nat_lit 4338878581225541465,
      [nat_lit 2450131414585415877, nat_lit 32416586082551377, nat_lit 20400301709438732, nat_lit 1120115626261604, nat_lit 29274922819021, nat_lit 478048092687,
        nat_lit 6868680958, nat_lit 115609544, nat_lit 1735091, nat_lit 15921, nat_lit 43, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1803, nat_lit 4236068756419222679,
      [nat_lit 3272000032087661234, nat_lit 280694417672820543, nat_lit 18309669746435734, nat_lit 407058218549134, nat_lit 4915190447047, nat_lit 40917440119,
        nat_lit 320111071, nat_lit 2639778, nat_lit 17422, nat_lit 66, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1801, nat_lit 2866798688899896104,
      [nat_lit 116108447313579542, nat_lit 2171654645092473704, nat_lit 102662459397363065, nat_lit 2063840332949674, nat_lit 24059638570987, nat_lit 204644475738,
        nat_lit 1660530837, nat_lit 13259665, nat_lit 80357, nat_lit 267, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1803, nat_lit 3017241414410063999,
      [nat_lit 1956884447871416145, nat_lit 200429045973050608, nat_lit 4050258523175819, nat_lit 38327437520465, nat_lit 219279671842, nat_lit 949034982,
        nat_lit 3916161, nat_lit 15171, nat_lit 43, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1804, nat_lit 4347968191188267660,
      [nat_lit 1882747975615617557, nat_lit 126430217091033950, nat_lit 2349929243842839, nat_lit 21474987779192, nat_lit 121714343360, nat_lit 532860704,
        nat_lit 2213493, nat_lit 8385, nat_lit 22, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1806, nat_lit 3271593813400992125,
      [nat_lit 1849938147717487837, nat_lit 173950601066769875, nat_lit 5827430239390379, nat_lit 101772864140331, nat_lit 1141855922835, nat_lit 10158981417,
        nat_lit 84706689, nat_lit 618938, nat_lit 3164, nat_lit 7, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1808, nat_lit 3409253535671072113,
      [nat_lit 2372210395569579031, nat_lit 305259143065304990, nat_lit 17506536591304660, nat_lit 569913151304169, nat_lit 12657340255354, nat_lit 230711789642,
        nat_lit 3801958707, nat_lit 51339856, nat_lit 461368, nat_lit 1740, nat_lit 9, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1810, nat_lit 2846112724644385463,
      [nat_lit 1457750330829787277, nat_lit 144871245444002905, nat_lit 7247726174029535, nat_lit 222019961851605, nat_lit 4918332813826, nat_lit 90688622867,
        nat_lit 1430781927, nat_lit 17272694, nat_lit 130377, nat_lit 311, nat_lit 3, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1811, nat_lit 3622040470387123345,
      [nat_lit 1516658585903951059, nat_lit 128413546783861646, nat_lit 5860019051592347, nat_lit 172869199403759, nat_lit 3821238602271, nat_lit 69604961657,
        nat_lit 1030374556, nat_lit 11079226, nat_lit 70097, nat_lit 91, nat_lit 1, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1813, nat_lit 3046219943138442349,
      [nat_lit 1990765218592793708, nat_lit 285244451088335243, nat_lit 23700624245916669, nat_lit 1345131794009269, nat_lit 58296587755678, nat_lit 2011282474080,
        nat_lit 53023483527, nat_lit 958922001, nat_lit 9495758, nat_lit 17871, nat_lit 510, nat_lit 51,
        nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1815, nat_lit 2634856808176123111,
      [nat_lit 1471162681457564682, nat_lit 186823591937348266, nat_lit 14436043521408480, nat_lit 783328347035165, nat_lit 32043380554903, nat_lit 994603503977,
        nat_lit 22352979949, nat_lit 331777618, nat_lit 2895958, nat_lit 28566, nat_lit 1077, nat_lit 26,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1816, nat_lit 3904426587670045764,
      [nat_lit 1965013886809655598, nat_lit 230620882399085045, nat_lit 16814458786175081, nat_lit 860121885379350, nat_lit 32365559563780, nat_lit 893510767782,
        nat_lit 17487460858, nat_lit 235831558, nat_lit 2695373, nat_lit 53320, nat_lit 1250, nat_lit 14,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1818, nat_lit 2630313973134894222,
      [nat_lit 1227171732634607975, nat_lit 135149051168780654, nat_lit 9275793677907644, nat_lit 441596933837174, nat_lit 15161407904684, nat_lit 376753899619,
        nat_lit 6779377971, nat_lit 96563778, nat_lit 1528360, nat_lit 30316, nat_lit 435, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1819, nat_lit 3310265358390763386,
      [nat_lit 1450151144074536045, nat_lit 150321444769871474, nat_lit 9665009749761861, nat_lit 426337724657633, nat_lit 13445339844505, nat_lit 309996529972,
        nat_lit 5510455686, nat_lit 88973393, nat_lit 1555078, nat_lit 23888, nat_lit 147, nat_lit 3,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1821, nat_lit 3329468893961901339,
      [nat_lit 2515524164145963322, nat_lit 465951510890795686, nat_lit 53696911980472982, nat_lit 4244455999667757, nat_lit 243376311734996, nat_lit 10743144746059,
        nat_lit 400966877921, nat_lit 13698243951, nat_lit 383374982, nat_lit 4612935, nat_lit 211345, nat_lit 11755,
        nat_lit 147, nat_lit 6, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1823, nat_lit 3814697132151429657,
      [nat_lit 2614797887844528392, nat_lit 434184362872096595, nat_lit 44859201598104687, nat_lit 3228115559452895, nat_lit 174712910894684, nat_lit 7569718875341,
        nat_lit 266766919276, nat_lit 6746968941, nat_lit 52219836, nat_lit 4289022, nat_lit 175117, nat_lit 308,
        nat_lit 173, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1825, nat_lit 3766609311476823384,
      [nat_lit 2365920259107894749, nat_lit 359423578916522768, nat_lit 34330085971778720, nat_lit 2318031252784242, nat_lit 117653738371877, nat_lit 4506666547115,
        nat_lit 116482754765, nat_lit 985466006, nat_lit 58932504, nat_lit 1991783, nat_lit 30985, nat_lit 3438,
        nat_lit 66, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1827, nat_lit 3317208127954404713,
      [nat_lit 1935584030683859353, nat_lit 273430881294607623, nat_lit 24315828523861460, nat_lit 1506342207004518, nat_lit 66532643617867, nat_lit 1953104828202,
        nat_lit 26154198462, nat_lit 435674621, nat_lit 14069101, nat_lit 860688, nat_lit 49929, nat_lit 248,
        nat_lit 58, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1829, nat_lit 2666702069094758928,
      [nat_lit 1454675473671204658, nat_lit 190649103755067065, nat_lit 15456795299533078, nat_lit 839031846195098, nat_lit 30122767499154, nat_lit 621216611440,
        nat_lit 3664003948, nat_lit 31486450, nat_lit 12904659, nat_lit 397978, nat_lit 17395, nat_lit 1580,
        nat_lit 44, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1830, nat_lit 3941659430065787833,
      [nat_lit 2000631659181720771, nat_lit 239648133663104746, nat_lit 17277017297078729, nat_lit 800747507682282, nat_lit 23424748668114, nat_lit 406504305733,
        nat_lit 6009109935, nat_lit 168612861, nat_lit 8214821, nat_lit 1375661, nat_lit 68019, nat_lit 1347,
        nat_lit 18, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1832, nat_lit 2674050670935499682,
      [nat_lit 1251066964501361770, nat_lit 135296667368530194, nat_lit 8606674534957102, nat_lit 345130434441157, nat_lit 8748557311412, nat_lit 122929683848,
        nat_lit 2667026448, nat_lit 489766349, nat_lit 33519298, nat_lit 1215388, nat_lit 13388, nat_lit 844,
        nat_lit 45, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1833, nat_lit 3330554916124465179,
      [nat_lit 1427229952691314374, nat_lit 138909242418284859, nat_lit 7806949517136027, nat_lit 264205644010101, nat_lit 3785769959095, nat_lit 210480114718,
        nat_lit 23537412331, nat_lit 1266538835, nat_lit 36009080, nat_lit 51584, nat_lit 49449, nat_lit 1984,
        nat_lit 28, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1835, nat_lit 3059240082913167430,
      [nat_lit 2141456129882884010, nat_lit 332842888766448723, nat_lit 24289410653405934, nat_lit 447590480187197, nat_lit 344795838713213, nat_lit 45310791629839,
        nat_lit 2880143769296, nat_lit 18337524740, nat_lit 21932744258, nat_lit 2025182015, nat_lit 70408047, nat_lit 2655533,
        nat_lit 428901, nat_lit 20251, nat_lit 149, nat_lit 35, nat_lit 2, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1837, nat_lit 2551062171421986439,
      [nat_lit 1215051783966528514, nat_lit 30745085016689810, nat_lit 26987309968719648, nat_lit 4768894240804010, nat_lit 249505878456053, nat_lit 29486065654263,
        nat_lit 6344474230787, nat_lit 464127103867, nat_lit 3355756799, nat_lit 2311116197, nat_lit 207834948, nat_lit 6729190,
        nat_lit 221584, nat_lit 33763, nat_lit 1524, nat_lit 16, nat_lit 1, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1837, nat_lit 3434790797522195732,
      [nat_lit 863529893426266229, nat_lit 570233019587020376, nat_lit 22905515775057623, nat_lit 16944493415836100, nat_lit 3251313307667150, nat_lit 192553701922662,
        nat_lit 13716217998344, nat_lit 3232817687904, nat_lit 223803841718, nat_lit 1442229211, nat_lit 974505991, nat_lit 83454294,
        nat_lit 2888271, nat_lit 34832, nat_lit 8772, nat_lit 427, nat_lit 7, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩]

/-- The cut points of block 3 (intervals 138 to 182). -/
noncomputable def cuts3 : List Int := [Int.ofNat (nat_lit 25578733218), Int.ofNat (nat_lit 25876827713), Int.ofNat (nat_lit 26025874960), Int.ofNat (nat_lit 26063136772), Int.ofNat (nat_lit 26100398584), Int.ofNat (nat_lit 26137660396),
    Int.ofNat (nat_lit 26174922208), Int.ofNat (nat_lit 26249445831), Int.ofNat (nat_lit 26323969455), Int.ofNat (nat_lit 26473016703), Int.ofNat (nat_lit 26771111199), Int.ofNat (nat_lit 27963489180),
    Int.ofNat (nat_lit 28261583675), Int.ofNat (nat_lit 28410630923), Int.ofNat (nat_lit 28559678171), Int.ofNat (nat_lit 28634201794), Int.ofNat (nat_lit 28671463606), Int.ofNat (nat_lit 28708725418),
    Int.ofNat (nat_lit 28783249042), Int.ofNat (nat_lit 28857772666), Int.ofNat (nat_lit 29006819914), Int.ofNat (nat_lit 29155867162), Int.ofNat (nat_lit 29453961657), Int.ofNat (nat_lit 29752056152),
    Int.ofNat (nat_lit 30348245143), Int.ofNat (nat_lit 31540623124), Int.ofNat (nat_lit 32136812114), Int.ofNat (nat_lit 32285859361), Int.ofNat (nat_lit 32434906609), Int.ofNat (nat_lit 32509430233),
    Int.ofNat (nat_lit 32583953857), Int.ofNat (nat_lit 32733001105), Int.ofNat (nat_lit 33031095600), Int.ofNat (nat_lit 33329190095), Int.ofNat (nat_lit 33925379086), Int.ofNat (nat_lit 35117757067),
    Int.ofNat (nat_lit 36310135048), Int.ofNat (nat_lit 36608229543), Int.ofNat (nat_lit 36757276790), Int.ofNat (nat_lit 36906324038), Int.ofNat (nat_lit 37204418533), Int.ofNat (nat_lit 37502513029),
    Int.ofNat (nat_lit 38098702020), Int.ofNat (nat_lit 38396796515), Int.ofNat (nat_lit 38545843763), Int.ofNat (nat_lit 38694891011)]

/-- Leading words of the certificates of block 3. -/
noncomputable def leads3 : List Lead := [
    ⟨1836, nat_lit 2520682085391688066,
      [nat_lit 1452955537642909912, nat_lit 34046105698108504, nat_lit 11160698290239390, nat_lit 466735705878960, nat_lit 2270430471244, nat_lit 397532406694,
        nat_lit 13839874586, nat_lit 145899961, nat_lit 2918905, nat_lit 127619, nat_lit 1954, nat_lit 8,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1834, nat_lit 2445839442251478486,
      [nat_lit 1857650818406306668, nat_lit 158371070221433047, nat_lit 8363505827111511, nat_lit 109054582885762, nat_lit 950029803201, nat_lit 44730469340,
        nat_lit 499229817, nat_lit 122489, nat_lit 60403, nat_lit 761, nat_lit 3, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1831, nat_lit 4073521920620074161,
      [nat_lit 1855576597855267743, nat_lit 112322027543146655, nat_lit 1173391733195565, nat_lit 2906406021912, nat_lit 13149074771, nat_lit 104320104,
        nat_lit 237925, nat_lit 177, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1830, nat_lit 2612156244443627105,
      [nat_lit 1799815826934114166, nat_lit 253345236246636482, nat_lit 2435304183448146, nat_lit 5235703511771, nat_lit 31463950095, nat_lit 221777710,
        nat_lit 461558, nat_lit 541, nat_lit 5, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1828, nat_lit 4531202284402130600,
      [nat_lit 1380860197724223243, nat_lit 1132199196291943826, nat_lit 10054990612262393, nat_lit 18208647824052, nat_lit 147758215434, nat_lit 937713013,
        nat_lit 1763850, nat_lit 2995, nat_lit 24, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1830, nat_lit 4183987211533540736,
      [nat_lit 2731453362581351544, nat_lit 313626396779701023, nat_lit 2580362074662545, nat_lit 3756122855006, nat_lit 42711082928, nat_lit 246406278,
        nat_lit 413412, nat_lit 976, nat_lit 6, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1833, nat_lit 2426335958698125623,
      [nat_lit 1700138007850560253, nat_lit 180406819036747852, nat_lit 2653262492921534, nat_lit 4667915589088, nat_lit 207555057662, nat_lit 2101023004,
        nat_lit 5717701, nat_lit 43496, nat_lit 482, nat_lit 1, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1834, nat_lit 3685683726109212104,
      [nat_lit 1635842673399744750, nat_lit 106274046126366345, nat_lit 1345974657842808, nat_lit 242070621, nat_lit 129863441216, nat_lit 1119454744,
        nat_lit 2016112, nat_lit 31165, nat_lit 282, nat_lit 1, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1836, nat_lit 2763323811249890213,
      [nat_lit 1533576921835827839, nat_lit 130139876763039680, nat_lit 2583411999962223, nat_lit 18133244041075, nat_lit 1370105897714, nat_lit 18658217187,
        nat_lit 3772953, nat_lit 3080698, nat_lit 44200, nat_lit 269, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1838, nat_lit 2622985179584912951,
      [nat_lit 1680751649830429322, nat_lit 168519372214493645, nat_lit 3090402687667840, nat_lit 277092851222957, nat_lit 15959961184001, nat_lit 235087687145,
        nat_lit 6713164729, nat_lit 377059247, nat_lit 7552560, nat_lit 52833, nat_lit 956, nat_lit 30,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1840, nat_lit 4242778269258180520,
      [nat_lit 2971483315895888557, nat_lit 459367584827510078, nat_lit 351684720435644777, nat_lit 41071558122876329, nat_lit 5645801337525851, nat_lit 2115480763466077,
        nat_lit 261448478631489, nat_lit 14466014546983, nat_lit 191356870607, nat_lit 95394500594, nat_lit 7340117953, nat_lit 227990867,
        nat_lit 6050054, nat_lit 1005268, nat_lit 49897, nat_lit 1019, nat_lit 25, nat_lit 2,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1841, nat_lit 2617119254460093564,
      [nat_lit 652165879477513077, nat_lit 81680672799176180, nat_lit 3187902398163424, nat_lit 707919345338800, nat_lit 38133537422486, nat_lit 975675090441,
        nat_lit 7937680477, nat_lit 270822759, nat_lit 10297381, nat_lit 151125, nat_lit 405, nat_lit 26,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1840, nat_lit 2798114401714673544,
      [nat_lit 983344711054863533, nat_lit 3350298754249247, nat_lit 3866590172708615, nat_lit 176566790482252, nat_lit 3541930164091, nat_lit 32857568920,
        nat_lit 35894253, nat_lit 4761666, nat_lit 57982, nat_lit 281, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1838, nat_lit 3956705391130188435,
      [nat_lit 3083462181620043533, nat_lit 249895698710732629, nat_lit 29202147936277007, nat_lit 1020449425852097, nat_lit 17196916934918, nat_lit 117562432333,
        nat_lit 894924526, nat_lit 28150838, nat_lit 271890, nat_lit 827, nat_lit 10, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1836, nat_lit 2544771199973914984,
      [nat_lit 1520914179342430613, nat_lit 569002033472216645, nat_lit 21492958155948360, nat_lit 323204468176485, nat_lit 2388299247642, nat_lit 5703271255,
        nat_lit 51845959, nat_lit 558947, nat_lit 2273, nat_lit 1, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1836, nat_lit 2650939522623658326,
      [nat_lit 1227962045211636269, nat_lit 194875236359131467, nat_lit 3197508470935887, nat_lit 22482826791036, nat_lit 77519461316, nat_lit 69877127,
        nat_lit 515514, nat_lit 2425, nat_lit 4, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1837, nat_lit 3395882780342460446,
      [nat_lit 1473339034072156090, nat_lit 117727566797117024, nat_lit 1784861432900255, nat_lit 12024385693537, nat_lit 39507190454, nat_lit 27165974,
        nat_lit 297854, nat_lit 1293, nat_lit 2, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1839, nat_lit 2652905441142999175,
      [nat_lit 1554292699658805947, nat_lit 152698021732748262, nat_lit 4176753405833563, nat_lit 52888496317315, nat_lit 321890290467, nat_lit 212438491,
        nat_lit 11613120, nat_lit 90512, nat_lit 283, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1840, nat_lit 3576134776794485240,
      [nat_lit 1495618603902131609, nat_lit 104054693331888206, nat_lit 2537316123984158, nat_lit 29674608804553, nat_lit 161375085155, nat_lit 77397433,
        nat_lit 7335107, nat_lit 50230, nat_lit 133, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1842, nat_lit 2681956126881127298,
      [nat_lit 1537779799841724112, nat_lit 156899447373377327, nat_lit 6618366029785217, nat_lit 137622483882051, nat_lit 1217630676477, nat_lit 7036897951,
        nat_lit 317218501, nat_lit 3636372, nat_lit 13810, nat_lit 149, nat_lit 2, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1843, nat_lit 3645902762788735507,
      [nat_lit 1574932736496179839, nat_lit 125148338832266031, nat_lit 4501354322393245, nat_lit 79748526670500, nat_lit 464299149118, nat_lit 8806622730,
        nat_lit 220070950, nat_lit 1997818, nat_lit 2622, nat_lit 143, nat_lit 1, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1845, nat_lit 2972697147938920253,
      [nat_lit 1847574063331826331, nat_lit 225235769259663606, nat_lit 13064400101835185, nat_lit 346806415976099, nat_lit 400670137150, nat_lit 321738843264,
        nat_lit 10065213887, nat_lit 117011159, nat_lit 1292094, nat_lit 73397, nat_lit 1302, nat_lit 10,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1846, nat_lit 4515170143304484616,
      [nat_lit 2183521962507502463, nat_lit 206700012090305555, nat_lit 9013493661211168, nat_lit 118413320358650, nat_lit 5930629160457, nat_lit 322131615557,
        nat_lit 6189200541, nat_lit 1305809, nat_lit 2752567, nat_lit 69986, nat_lit 834, nat_lit 1,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1848, nat_lit 4249997962815691197,
      [nat_lit 2875477362357950729, nat_lit 370526036076216202, nat_lit 15437619437396067, nat_lit 1144449211069254, nat_lit 172910631271531, nat_lit 8063665953352,
        nat_lit 8914259097, nat_lit 18781965036, nat_lit 1092991704, nat_lit 30018594, nat_lit 192406, nat_lit 18064,
        nat_lit 805, nat_lit 16, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1851, nat_lit 2337825374375559818,
      [nat_lit 1388733365650101152, nat_lit 91277604786454424, nat_lit 94665369576509419, nat_lit 13754737997482711, nat_lit 241376904113980, nat_lit 325315486063261,
        nat_lit 48174069626390, nat_lit 3485179705273, nat_lit 80747090066, nat_lit 9547757182, nat_lit 1165385735, nat_lit 60505580,
        nat_lit 1066038, nat_lit 80601, nat_lit 7758, nat_lit 332, nat_lit 6, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1851, nat_lit 2764502611362892569,
      [nat_lit 1015191277789400461, nat_lit 247532243103433704, nat_lit 9831597566977744, nat_lit 5733173714069158, nat_lit 615443714642034, nat_lit 32387743042919,
        nat_lit 698222885452, nat_lit 20811388314, nat_lit 2162523911, nat_lit 76495485, nat_lit 1057033, nat_lit 26013,
        nat_lit 1830, nat_lit 49, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1849, nat_lit 4292484847564789453,
      [nat_lit 1759177126181547338, nat_lit 27032396548149907, nat_lit 6978871900542779, nat_lit 258479674191172, nat_lit 4541791278375, nat_lit 37170381218,
        nat_lit 79274970, nat_lit 5622647, nat_lit 65513, nat_lit 327, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1848, nat_lit 2619921963249836973,
      [nat_lit 2260825073006199666, nat_lit 277488990109496126, nat_lit 23777108931448329, nat_lit 715883920591852, nat_lit 10769290943949, nat_lit 64119439897,
        nat_lit 598725250, nat_lit 16407582, nat_lit 154835, nat_lit 512, nat_lit 4, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1845, nat_lit 4511922743065440659,
      [nat_lit 251600231882665369, nat_lit 1061281846102278740, nat_lit 33326359715742083, nat_lit 442591686366506, nat_lit 2947214614533, nat_lit 5896545198,
        nat_lit 65191552, nat_lit 648983, nat_lit 2613, nat_lit 2, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1847, nat_lit 3714934959732623570,
      [nat_lit 2616607917728776330, nat_lit 376413808348664921, nat_lit 10221601541969906, nat_lit 125697698956743, nat_lit 766098276344, nat_lit 941545410,
        nat_lit 21869842, nat_lit 186091, nat_lit 668, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1850, nat_lit 2676575494917365797,
      [nat_lit 2119070462170037502, nat_lit 295517024944026100, nat_lit 13528844424604184, nat_lit 298003396103751, nat_lit 3121697650418, nat_lit 1456513272,
        nat_lit 506966522, nat_lit 7104102, nat_lit 41799, nat_lit 91, nat_lit 4, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1852, nat_lit 4508019370182153410,
      [nat_lit 3804414328705228886, nat_lit 614741229554990789, nat_lit 43620022527193352, nat_lit 1543048054105024, nat_lit 20593805627498, nat_lit 493535900211,
        nat_lit 28751997055, nat_lit 577974625, nat_lit 3355467, nat_lit 116990, nat_lit 3676, nat_lit 51,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1855, nat_lit 2375710486102139049,
      [nat_lit 1407677525900066661, nat_lit 162122570538695542, nat_lit 8830983111474219, nat_lit 220017053466743, nat_lit 384043530982, nat_lit 195898968034,
        nat_lit 5989406031, nat_lit 71081179, nat_lit 665498, nat_lit 42072, nat_lit 793, nat_lit 7,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1857, nat_lit 2950535205875741863,
      [nat_lit 2300086244857265345, nat_lit 363168802289001289, nat_lit 25243871913069962, nat_lit 171907086862020, nat_lit 102074815536905, nat_lit 7849551623892,
        nat_lit 221668130677, nat_lit 4384922450, nat_lit 649051051, nat_lit 27230708, nat_lit 520549, nat_lit 4671,
        nat_lit 669, nat_lit 24, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1860, nat_lit 2459174876920704855,
      [nat_lit 1972693980320412515, nat_lit 181257128426250499, nat_lit 50433254264090479, nat_lit 14510177980474619, nat_lit 1171593873599947, nat_lit 78789054531782,
        nat_lit 27151754595893, nat_lit 2773888955622, nat_lit 115808230031, nat_lit 5286116102, nat_lit 1192827393, nat_lit 94183504,
        nat_lit 4154288, nat_lit 48310, nat_lit 8676, nat_lit 886, nat_lit 53, nat_lit 2,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1860, nat_lit 3642929678533907458,
      [nat_lit 2000950267048130580, nat_lit 1097793225570787249, nat_lit 74310192025689717, nat_lit 91832705123760207, nat_lit 17848686965048362, nat_lit 1316854813199092,
        nat_lit 65136790428764, nat_lit 25427075507667, nat_lit 2830454696259, nat_lit 158519568257, nat_lit 28074691, nat_lit 945362308,
        nat_lit 110596773, nat_lit 8292254, nat_lit 479296, nat_lit 22768, nat_lit 917, nat_lit 31,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1857, nat_lit 3863237674028907022,
      [nat_lit 294281760595638086, nat_lit 2528251049027250736, nat_lit 272031666638111323, nat_lit 10023587321662616, nat_lit 25083536281028, nat_lit 16032200238313,
        nat_lit 662127444705, nat_lit 12283261061, nat_lit 19152203, nat_lit 8474470, nat_lit 300551, nat_lit 6844,
        nat_lit 119, nat_lit 1, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1859, nat_lit 4299521399541701434,
      [nat_lit 2887184473557634097, nat_lit 341389153536483122, nat_lit 11891601519532748, nat_lit 108104251317925, nat_lit 3530785959920, nat_lit 127947915029,
        nat_lit 1789586132, nat_lit 6675181, nat_lit 227402, nat_lit 5718, nat_lit 79, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1861, nat_lit 3318341882892843547,
      [nat_lit 1552990564641664980, nat_lit 122887066388892227, nat_lit 3218035658836670, nat_lit 658983362572, nat_lit 1804412552743, nat_lit 44864602647,
        nat_lit 455131960, nat_lit 1644886, nat_lit 134586, nat_lit 2543, nat_lit 31, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1863, nat_lit 2769952650446496818,
      [nat_lit 1690703766838745011, nat_lit 175035618910526219, nat_lit 4626624000059155, nat_lit 327596580205624, nat_lit 29742471663800, nat_lit 939104833287,
        nat_lit 3518365009, nat_lit 931391127, nat_lit 47213966, nat_lit 1418739, nat_lit 31548, nat_lit 559,
        nat_lit 8, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1864, nat_lit 3814919413712977180,
      [nat_lit 1585479452901966061, nat_lit 87808072894099368, nat_lit 3273328865117364, nat_lit 565034831088046, nat_lit 24028089117006, nat_lit 134198640532,
        nat_lit 33846206463, nat_lit 2035947787, nat_lit 70704770, nat_lit 1790089, nat_lit 35786, nat_lit 588,
        nat_lit 8, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1865, nat_lit 4379485894887976066,
      [nat_lit 1426642933360990600, nat_lit 294503627218013682, nat_lit 90132232989103863, nat_lit 5755770597266309, nat_lit 703003064690801, nat_lit 177167568719983,
        nat_lit 19034689298710, nat_lit 1369382463417, nat_lit 74257360440, nat_lit 3210304996, nat_lit 114417190, nat_lit 3438624,
        nat_lit 88580, nat_lit 1980, nat_lit 38, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1865, nat_lit 4385504568265238476,
      [nat_lit 1269855948471578813, nat_lit 234928398589685125, nat_lit 6848410377700555, nat_lit 3355805848537170, nat_lit 318718592015005, nat_lit 17728025419729,
        nat_lit 693500138813, nat_lit 20665919647, nat_lit 491232970, nat_lit 9601735, nat_lit 157713, nat_lit 2212,
        nat_lit 26, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1864, nat_lit 3690032326985540250,
      [nat_lit 2064511479777495614, nat_lit 47946740199061606, nat_lit 21314977141295626, nat_lit 1396405655106443, nat_lit 49962633718873, nat_lit 1205836838218,
        nat_lit 21547071903, nat_lit 300812038, nat_lit 3399160, nat_lit 31880, nat_lit 252, nat_lit 1,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩,
    ⟨1862, nat_lit 4319321789770784708,
      [nat_lit 762936285762241939, nat_lit 1905844547266564303, nat_lit 213800547585590271, nat_lit 10960252724945303, nat_lit 349410825271215, nat_lit 7856812725338,
        nat_lit 133601577871, nat_lit 1796214626, nat_lit 19693013, nat_lit 180106, nat_lit 1398, nat_lit 9,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
        nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0]⟩]

/-! ## 4. What the kernel computes, and what follows -/

theorem width_ok : 2 ^ (width - 1) + 2 ^ (width - 1) = 2 ^ width := half_double width (by decide +kernel)

/-- `poly` is the Hermite combination of `coeffs` on the grid. -/
theorem poly_is_hermite :
    sameL (scaleUp grid (hermSum coeffs 0 [Int.ofNat 1] []) (grid * degree)) poly = true := by
  decide +kernel

/-- `P(0) < 0`. -/
theorem origin_negative : leI (headI poly) (Int.negSucc 0) = true := by decide +kernel

/-- M2. `P` is negative at `lowPoint`, which lies below the threshold. -/
theorem below_threshold :
    (leI (horner lowPoint poly) (Int.negSucc 0) && leI (Int.add lowPoint (Int.ofNat 1)) (Int.ofNat firstCut)) = true := by
  decide +kernel

/-- All coefficients of `P` around `tailCut` are natural numbers. -/
theorem tail_coefficients : allNat (shiftP width tailCut poly) = true := by decide +kernel

/-- The bound under which the digit program returns the list of `P` around `tailCut`. -/
theorem tail_small : shiftOk width poly tailCut = true := by decide +kernel

/-- M4. `P` is nonnegative from `tailCut` on, in every ordered field. -/
theorem tail_nonneg {α : Type} (F : OField α) (x : α) (h : F.le (intCast F.toOrderedRing tailCut) x) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  shifted_nonneg F width width_ok poly tailCut tail_small tail_coefficients x h

/-- The threshold, read with `π > 3.14159265358979323846`, is at most `boundNum / 10^10`. -/
theorem bound_decimal :
    firstCut * 10 ^ 20 * 10 ^ 10 ≤ boundNum * (2 ^ (grid + 1) * 314159265358979323846) := by
  decide +kernel

/-- M6. The words of block 0 pass the word test. -/
theorem leads_pass_0 : allLeadOk leads0 = true := by decide +kernel

/-- M6. The lists the program computes on block 0 lie under their words. -/
theorem block_match_0 : matchAll (chainCerts width poly cuts0) leads0 = true := by decide +kernel

/-- The tests of block 0: increasing cut points and the two digit bounds of every interval. -/
theorem block_small_0 : chainOk width poly cuts0 = true := by decide +kernel

/-- Block 0 ends where the next part starts. -/
theorem block_end_0 : eqI (lastI cuts0) (headI cuts1) = true := by decide +kernel

/-- M4. `P` is nonnegative between the first and the last cut point of block 0. -/
theorem block_nonneg_0 {α : Type} (F : OField α) (x : α)
    (h1 : F.le (intCast F.toOrderedRing (headI cuts0)) x)
    (h2 : F.le x (intCast F.toOrderedRing (lastI cuts0))) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  chain_nonneg F width width_ok poly cuts0 block_small_0
    (fun r z hz => matched_nonneg F.toOrderedRing (f01 F) (fLinear F) (chainCerts width poly cuts0)
      leads0 leads_pass_0 block_match_0 r z hz) x h1 h2

/-- M6. The words of block 1 pass the word test. -/
theorem leads_pass_1 : allLeadOk leads1 = true := by decide +kernel

/-- M6. The lists the program computes on block 1 lie under their words. -/
theorem block_match_1 : matchAll (chainCerts width poly cuts1) leads1 = true := by decide +kernel

/-- The tests of block 1: increasing cut points and the two digit bounds of every interval. -/
theorem block_small_1 : chainOk width poly cuts1 = true := by decide +kernel

/-- Block 1 ends where the next part starts. -/
theorem block_end_1 : eqI (lastI cuts1) (headI cuts2) = true := by decide +kernel

/-- M4. `P` is nonnegative between the first and the last cut point of block 1. -/
theorem block_nonneg_1 {α : Type} (F : OField α) (x : α)
    (h1 : F.le (intCast F.toOrderedRing (headI cuts1)) x)
    (h2 : F.le x (intCast F.toOrderedRing (lastI cuts1))) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  chain_nonneg F width width_ok poly cuts1 block_small_1
    (fun r z hz => matched_nonneg F.toOrderedRing (f01 F) (fLinear F) (chainCerts width poly cuts1)
      leads1 leads_pass_1 block_match_1 r z hz) x h1 h2

/-- M6. The words of block 2 pass the word test. -/
theorem leads_pass_2 : allLeadOk leads2 = true := by decide +kernel

/-- M6. The lists the program computes on block 2 lie under their words. -/
theorem block_match_2 : matchAll (chainCerts width poly cuts2) leads2 = true := by decide +kernel

/-- The tests of block 2: increasing cut points and the two digit bounds of every interval. -/
theorem block_small_2 : chainOk width poly cuts2 = true := by decide +kernel

/-- Block 2 ends where the next part starts. -/
theorem block_end_2 : eqI (lastI cuts2) (headI cuts3) = true := by decide +kernel

/-- M4. `P` is nonnegative between the first and the last cut point of block 2. -/
theorem block_nonneg_2 {α : Type} (F : OField α) (x : α)
    (h1 : F.le (intCast F.toOrderedRing (headI cuts2)) x)
    (h2 : F.le x (intCast F.toOrderedRing (lastI cuts2))) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  chain_nonneg F width width_ok poly cuts2 block_small_2
    (fun r z hz => matched_nonneg F.toOrderedRing (f01 F) (fLinear F) (chainCerts width poly cuts2)
      leads2 leads_pass_2 block_match_2 r z hz) x h1 h2

/-- M6. The words of block 3 pass the word test. -/
theorem leads_pass_3 : allLeadOk leads3 = true := by decide +kernel

/-- M6. The lists the program computes on block 3 lie under their words. -/
theorem block_match_3 : matchAll (chainCerts width poly cuts3) leads3 = true := by decide +kernel

/-- The tests of block 3: increasing cut points and the two digit bounds of every interval. -/
theorem block_small_3 : chainOk width poly cuts3 = true := by decide +kernel

/-- Block 3 ends where the next part starts. -/
theorem block_end_3 : eqI (lastI cuts3) (tailCut) = true := by decide +kernel

/-- M4. `P` is nonnegative between the first and the last cut point of block 3. -/
theorem block_nonneg_3 {α : Type} (F : OField α) (x : α)
    (h1 : F.le (intCast F.toOrderedRing (headI cuts3)) x)
    (h2 : F.le x (intCast F.toOrderedRing (lastI cuts3))) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  chain_nonneg F width width_ok poly cuts3 block_small_3
    (fun r z hz => matched_nonneg F.toOrderedRing (f01 F) (fLinear F) (chainCerts width poly cuts3)
      leads3 leads_pass_3 block_match_3 r z hz) x h1 h2

/-- The first block starts at the threshold. -/
theorem block_start : eqI (headI cuts0) (Int.ofNat firstCut) = true := by decide +kernel

/-- `P` is nonnegative from the first cut point of block 3 on. -/
theorem from_block_3 {α : Type} (F : OField α) (x : α)
    (h : F.le (intCast F.toOrderedRing (headI cuts3)) x) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  Or.elim (F.total x (intCast F.toOrderedRing (lastI cuts3)))
    (fun a => block_nonneg_3 F x h a)
    (fun a => tail_nonneg F x (eqI_eq _ _ block_end_3 ▸ a))

/-- `P` is nonnegative from the first cut point of block 2 on. -/
theorem from_block_2 {α : Type} (F : OField α) (x : α)
    (h : F.le (intCast F.toOrderedRing (headI cuts2)) x) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  Or.elim (F.total x (intCast F.toOrderedRing (lastI cuts2)))
    (fun a => block_nonneg_2 F x h a)
    (fun a => from_block_3 F x (eqI_eq _ _ block_end_2 ▸ a))

/-- `P` is nonnegative from the first cut point of block 1 on. -/
theorem from_block_1 {α : Type} (F : OField α) (x : α)
    (h : F.le (intCast F.toOrderedRing (headI cuts1)) x) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  Or.elim (F.total x (intCast F.toOrderedRing (lastI cuts1)))
    (fun a => block_nonneg_1 F x h a)
    (fun a => from_block_2 F x (eqI_eq _ _ block_end_1 ▸ a))

/-- `P` is nonnegative from the first cut point of block 0 on. -/
theorem from_block_0 {α : Type} (F : OField α) (x : α)
    (h : F.le (intCast F.toOrderedRing (headI cuts0)) x) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  Or.elim (F.total x (intCast F.toOrderedRing (lastI cuts0)))
    (fun a => block_nonneg_0 F x h a)
    (fun a => from_block_1 F x (eqI_eq _ _ block_end_0 ▸ a))

/-- M4/M7. In every ordered field the polynomial is nonnegative at every `x` with
    `firstCut ≤ x`. -/
theorem nonneg_beyond_threshold {α : Type} (F : OField α) (x : α)
    (h : F.le (intCast F.toOrderedRing (Int.ofNat firstCut)) x) :
    F.le F.zero (evalK F.toCRing x (cK F poly)) :=
  from_block_0 F x ((eqI_eq _ _ block_start).symm ▸ h)

end SignUncertaintyHermiteFull
