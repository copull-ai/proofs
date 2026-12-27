-- SPDX-License-Identifier: MIT
/- Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai -/
/- Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs -/
set_option genInjectivity false
set_option autoImplicit false


/-!
# Core.Word — L0 Root Module (Zero Imports, Zero Axioms)

Arithmetic for natural numbers and for the unboxed machine-word types
`UInt8`, `UInt32` and `UInt64`.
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

theorem add_mul_mod (m q u : Nat) (hm : 0 < m) : (m * q + u) % m = u % m :=
  (components (m * q + u) m (q + u / m) (u % m) hm (rem_lt u m hm)
    (by rw [Nat.mul_add, Nat.add_assoc, division u m hm])).2

/-! ## 2. Unboxed UInt8 / UInt32 / UInt64 Non-Overflow & M5 Scalar Bridges -/

noncomputable def noWrap64 (n : Nat) : Prop := n < 2 ^ 64

theorem u64_add_noWrap (a b : UInt64) (h : noWrap64 (a.toNat + b.toNat)) :
    (a + b).toNat = a.toNat + b.toNat := by
  change (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat
  exact modSmall h

theorem u64_sub_noWrap (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat
  have h1 : 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 * 1 + (a.toNat - b.toNat) := by
    apply cancelR b.toNat
    rw [Nat.add_right_comm, putBack (Nat.le_of_lt b.toNat_lt), Nat.mul_one,
        Nat.add_assoc, putBack h]
  have h2 : a.toNat - b.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le a.toNat b.toNat) a.toNat_lt
  rw [h1, add_mul_mod (2 ^ 64) 1 _ (pow2_pos 64), modSmall h2]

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

noncomputable def natSemi : Semi Nat where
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

noncomputable def CRing.sub {α : Type} (R : CRing α) (a b : α) : α := R.add a (R.neg b)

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

noncomputable def repEq (x y : Rep) : Prop := x.1 + y.2 = y.1 + x.2
noncomputable def repZero : Rep := (0, 0)
noncomputable def repOne  : Rep := (1, 0)
noncomputable def repNeg (x : Rep) : Rep := (x.2, x.1)
noncomputable def repAdd (x y : Rep) : Rep := (x.1 + y.1, x.2 + y.2)
noncomputable def repMul (x y : Rep) : Rep := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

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

theorem le_sub_of_add_le {α : Type} (O : OrderedRing α) {a c d : α}
    (h : O.le (O.add c d) a) : O.le d (O.sub a c) := by
  have t := O.add_le_add_left (O.neg c) h
  rw [← O.add_assoc, O.neg_add, O.zero_add, O.add_comm (O.neg c) a] at t
  exact t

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
noncomputable def natCast {α : Type} (O : OrderedRing α) : Nat → α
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
noncomputable def natCSemi : CSemi Nat where
  toSemi := natSemi
  mul_comm := Nat.mul_comm

/-- A commutative ring, with its difference forgotten. -/
noncomputable def ringCSemi {α : Type} (R : CRing α) : CSemi α where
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
noncomputable def nth {α : Type} (d : α) : List α → Nat → α
  | [] => fun _ => d
  | x :: xs => fun i =>
    match i with
    | 0 => x
    | i + 1 => nth d xs i

/-- The image of a natural number in a semiring. -/
noncomputable def ncS {α : Type} (C : CSemi α) : Nat → α
  | 0 => C.zero
  | k + 1 => C.add (ncS C k) C.one

/-- Semiring expressions: atom, natural number, sum, product. -/
inductive SE where
  | v : Nat → SE
  | n : Nat → SE
  | a : SE → SE → SE
  | m : SE → SE → SE

noncomputable def denS {α : Type} (C : CSemi α) (env : List α) : SE → α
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

noncomputable def denM {α : Type} (C : CSemi α) (env : List α) : List Nat → α
  | [] => C.one
  | i :: m => C.mul (nth C.zero env i) (denM C env m)

noncomputable def denQ {α : Type} (C : CSemi α) (env : List α) : List (List Nat × Nat) → α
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
noncomputable def ncR {α : Type} (R : CRing α) : Nat → α
  | 0 => R.zero
  | k + 1 => R.add (ncR R k) R.one

noncomputable def den {α : Type} (R : CRing α) (env : List α) : E → α
  | E.v i => nth R.zero env i
  | E.z => R.zero
  | E.o => R.one
  | E.n k => ncR R k
  | E.a x y => R.add (den R env x) (den R env y)
  | E.m x y => R.mul (den R env x) (den R env y)
  | E.g x => R.neg (den R env x)
  | E.s x y => R.sub (den R env x) (den R env y)

/-- Positive and negative part of a ring expression. -/
noncomputable def split : E → SE × SE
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
noncomputable def Linear {α : Type} (O : OrderedRing α) : Prop :=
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

/-! ## 3. Integer coefficients in the ring -/

/-- The image of an integer. -/
noncomputable def intCast {α : Type} (O : OrderedRing α) : Int → α
  | Int.ofNat n => natCast O n
  | Int.negSucc n => O.neg (natCast O (n + 1))

/-- The absolute value of an integer as a natural number. -/
noncomputable def absI : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

/-- `|c_0| + |c_1| + ...`. -/
noncomputable def absSum : List Int → Nat
  | [] => 0
  | c :: cs => absI c + absSum cs

end Core.ChebBound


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
noncomputable def toRep : Int → Rep
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

/-- The integer of a pair. -/
noncomputable def ofRep (x : Rep) : Int := Int.subNatNat x.1 x.2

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

theorem repNeg_congr {x x' : Rep} (h : repEq x x') : repEq (repNeg x) (repNeg x') := by
  have a : x.1 + x'.2 = x'.1 + x.2 := h
  show x.2 + x'.1 = x'.2 + x.1
  rw [Nat.add_comm x.2, Nat.add_comm x'.2, a]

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
noncomputable def intRing : CRing Int where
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
noncomputable def repCast {α : Type} (O : OrderedRing α) (x : Rep) : α :=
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
noncomputable def evalK {α : Type} (R : CRing α) (x : α) : List α → α
  | [] => R.zero
  | c :: cs => R.add c (R.mul x (evalK R x cs))

/-- Coefficientwise sum; the longer list keeps its tail. -/
noncomputable def addK {α : Type} (R : CRing α) : List α → List α → List α
  | [] => fun q => q
  | a :: as => fun q =>
    match q with
    | [] => a :: as
    | b :: bs => R.add a b :: addK R as bs

noncomputable def scaleK {α : Type} (R : CRing α) (c : α) : List α → List α
  | [] => []
  | a :: as => R.mul c a :: scaleK R c as

noncomputable def negK {α : Type} (R : CRing α) : List α → List α
  | [] => []
  | a :: as => R.neg a :: negK R as

/-- Schoolbook product. -/
noncomputable def mulK {α : Type} (R : CRing α) : List α → List α → List α
  | [] => fun _ => []
  | a :: as => fun b => addK R (scaleK R a b) (R.zero :: mulK R as b)

noncomputable def tailK {α : Type} : List α → List α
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

noncomputable def mapK {α β : Type} (f : α → β) : List α → List β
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

/-- The coefficients of `p(a + d x)`. -/
noncomputable def compAff {α : Type} (R : CRing α) (a d : α) : List α → List α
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

end Core.PolyK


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

noncomputable def natOf : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

/-! ## 4. The witness and the quantities derived from it -/

noncomputable def headI : List Int → Int
  | [] => Int.ofNat 0
  | a :: _ => a

end Core.AcorrCert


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
noncomputable def Lt {α : Type} (F : OField α) (a b : α) : Prop := F.le b a → False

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

/-! ## 2. Weighted sums over the points of a rule -/

/-- `x^k`. -/
noncomputable def pw {α : Type} (R : CRing α) (x : α) : Nat → α
  | 0 => R.one
  | k + 1 => R.mul x (pw R x k)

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

end Core.Piecewise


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
open Core.AcorrCert

/-! ## 1. Lists of integers -/

theorem lenL_eq : ∀ c : List Int, lenL c = c.length
  | [] => rfl
  | _ :: t => congrArg (· + 1) (lenL_eq t)

theorem horner_eq (x : Int) : ∀ c : List Int, horner x c = evalK intRing x c
  | [] => rfl
  | c :: cs => congrArg (fun t => Int.add c (Int.mul x t)) (horner_eq x cs)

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

theorem takePad_padTo : ∀ (n : Nat) (c : List Int), c.length ≤ n → takePad n c = padTo n c
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, [], _ => congrArg (Int.ofNat 0 :: ·) (takePad_padTo n [] (Nat.zero_le n))
  | n + 1, a :: as, h => congrArg (a :: ·) (takePad_padTo n as (Nat.le_of_succ_le_succ h))

theorem absSum_padTo : ∀ (n : Nat) (c : List Int), absSum (padTo n c) = absSum c
  | 0, _ => rfl
  | n + 1, [] => (congrArg (fun t => 0 + t) (absSum_padTo n [])).trans (Nat.zero_add 0)
  | n + 1, a :: as => congrArg (absI a + ·) (absSum_padTo n as)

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

theorem absSum_negK : ∀ a : List Int, absSum (negK intRing a) = absSum a
  | [] => rfl
  | a :: as => by
    show absI (Int.neg a) + absSum (negK intRing as) = absI a + absSum as
    rw [abs_neg, absSum_negK as]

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

/-- Every entry is below `2^(wd-1)` in absolute value. -/
noncomputable def Small (wd : Nat) : List Int → Prop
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

/-! ## 3. Shifts and powers of two -/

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

/-! ## 5. Half lists: the lower half of a palindromic polynomial -/

theorem len_revI : ∀ (t acc : List Int), (revI t acc).length = t.length + acc.length
  | [], acc => (Nat.zero_add _).symm
  | _ :: as, acc => (len_revI as (_ :: acc)).trans
      (Core.RingNF.semi_eq natCSemi [as.length, acc.length] (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.n 1))) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (by decide +kernel))

end Core.Kron


/-!
# Core.TrigBase — L0 two-sided bounds, images of integers, and pairs standing for `x + i y`

Three tools for estimates in an ordered field that never mention a limit:

* `Bd F e x` says `-e ≤ x ≤ e`. Sums, differences and products of bounded elements are bounded
  by the sums and products of the bounds.
* The value of a polynomial with integer coefficients at a bounded point is bounded by the
  value of the absolute coefficients at the bound (`bd_eval`).
* `cx R` is the commutative ring of pairs `(x, y)` with the product of `x + i y`. Its unit
  circle is where the pair of a cosine and a sine lives, and a product of two pairs bounded by
  `e` and `d` is bounded by `2 e d` in each component.
-/

namespace Core.TrigBase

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
open Core.Kron

/-! ## 1. Two-sided bounds -/

/-- `-e ≤ x ≤ e`. -/
noncomputable def Bd {α : Type} (F : OField α) (e x : α) : Prop := F.le (F.neg e) x ∧ F.le x e

theorem nonneg_add_of_neg_le {α : Type} (F : OField α) {e x : α} (h : F.le (F.neg e) x) :
    F.le F.zero (F.add e x) := by
  have t := F.add_le_add_left e h
  rw [F.add_neg] at t
  exact t

theorem neg_nonpos {α : Type} (F : OField α) {e : α} (h : F.le F.zero e) : F.le (F.neg e) F.zero := by
  have t := neg_le_neg F.toOrderedRing h
  rw [neg_zero] at t
  exact t

theorem bd_zero {α : Type} (F : OField α) {e : α} (h : F.le F.zero e) : Bd F e F.zero :=
  ⟨neg_nonpos F h, h⟩

theorem bd_self {α : Type} (F : OField α) {x : α} (h : F.le F.zero x) : Bd F x x :=
  ⟨F.le_trans (neg_nonpos F h) h, F.le_refl x⟩

theorem bd_of_le {α : Type} (F : OField α) {e x : α} (h0 : F.le F.zero x) (h : F.le x e) : Bd F e x :=
  ⟨F.le_trans (neg_nonpos F (F.le_trans h0 h)) h0, h⟩

theorem bd_mono {α : Type} (F : OField α) {e d x : α} (h : Bd F e x) (hed : F.le e d) : Bd F d x :=
  ⟨F.le_trans (neg_le_neg F.toOrderedRing hed) h.1, F.le_trans h.2 hed⟩

theorem bd_add {α : Type} (F : OField α) {e d x y : α} (hx : Bd F e x) (hy : Bd F d y) :
    Bd F (F.add e d) (F.add x y) := by
  refine ⟨?_, add_le_add F.toOrderedRing hx.2 hy.2⟩
  rw [neg_add_distrib]
  exact add_le_add F.toOrderedRing hx.1 hy.1

theorem bd_neg {α : Type} (F : OField α) {e x : α} (h : Bd F e x) : Bd F e (F.neg x) := by
  refine ⟨neg_le_neg F.toOrderedRing h.2, ?_⟩
  have t := neg_le_neg F.toOrderedRing h.1
  rw [neg_neg] at t
  exact t

/-- The product of two bounded elements is bounded by the product of the bounds. -/
theorem bd_mul {α : Type} (F : OField α) {e d x y : α} (hx : Bd F e x) (hy : Bd F d y) :
    Bd F (F.mul e d) (F.mul x y) := by
  have a1 : F.le F.zero (F.sub e x) := F.nonneg_sub_of_le hx.2
  have a2 : F.le F.zero (F.add e x) := nonneg_add_of_neg_le F hx.1
  have b1 : F.le F.zero (F.sub d y) := F.nonneg_sub_of_le hy.2
  have b2 : F.le F.zero (F.add d y) := nonneg_add_of_neg_le F hy.1
  constructor
  · have s := add_le_add F.toOrderedRing (F.mul_nonneg a1 b1) (F.mul_nonneg a2 b2)
    rw [F.zero_add] at s
    have e1 : F.add (F.mul (F.sub e x) (F.sub d y)) (F.mul (F.add e x) (F.add d y)) =
        F.add (F.sub (F.mul x y) (F.neg (F.mul e d))) (F.sub (F.mul x y) (F.neg (F.mul e d))) :=
      (Core.RingNF.ring_eq F.toCRing [e, x, d, y] (E.a (E.m (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.m (E.a (E.v 0) (E.v 1)) (E.a (E.v 2) (E.v 3)))) (E.a (E.s (E.m (E.v 1) (E.v 3)) (E.g (E.m (E.v 0) (E.v 2)))) (E.s (E.m (E.v 1) (E.v 3)) (E.g (E.m (E.v 0) (E.v 2))))) (by decide +kernel))
    rw [e1] at s
    exact le_of_sub_nonneg F.toOrderedRing (nonneg_of_double F.toOrderedRing (fLinear F) s)
  · have s := add_le_add F.toOrderedRing (F.mul_nonneg a1 b2) (F.mul_nonneg a2 b1)
    rw [F.zero_add] at s
    have e1 : F.add (F.mul (F.sub e x) (F.add d y)) (F.mul (F.add e x) (F.sub d y)) =
        F.add (F.sub (F.mul e d) (F.mul x y)) (F.sub (F.mul e d) (F.mul x y)) :=
      (Core.RingNF.ring_eq F.toCRing [e, x, d, y] (E.a (E.m (E.s (E.v 0) (E.v 1)) (E.a (E.v 2) (E.v 3))) (E.m (E.a (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3)))) (E.a (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3)))) (by decide +kernel))
    rw [e1] at s
    exact le_of_sub_nonneg F.toOrderedRing (nonneg_of_double F.toOrderedRing (fLinear F) s)

/-- A bounded element has a square at most the square of the bound. -/
theorem sq_le_of_bd {α : Type} (F : OField α) {e x : α} (h : Bd F e x) :
    F.le (F.mul x x) (F.mul e e) := (bd_mul F h h).2

/-! ## 2. Positive elements and images of numbers -/

/-- A product with a positive factor is nonnegative only if the other factor is. -/
theorem nonneg_of_mul_nonneg {α : Type} (F : OField α) {s x : α} (hs : Lt F F.zero s)
    (h : F.le F.zero (F.mul s x)) : F.le F.zero x :=
  Or.elim (le_or_lt F F.zero x) id (fun hx => by
    have hn : Lt F F.zero (F.neg x) := fun hle => hx (by
      have t := neg_le_neg F.toOrderedRing hle
      rw [neg_neg, neg_zero] at t
      exact t)
    have p := mul_pos F hs hn
    rw [F.mul_neg] at p
    exact False.elim (p (neg_nonpos F h)))

/-- The image of a positive natural number is positive. -/
theorem cast_pos {α : Type} (F : OField α) (n : Nat) :
    Lt F F.zero (natCast F.toOrderedRing (n + 1)) := fun hle =>
  cast_ne F n (F.le_antisymm hle (cast_nonneg F.toOrderedRing (f01 F) (n + 1)))

theorem cast_pos_of {α : Type} (F : OField α) : ∀ n : Nat, 0 < n →
    Lt F F.zero (natCast F.toOrderedRing n)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => cast_pos F n

/-- The image of an integer is bounded by the image of its absolute value. -/
theorem bd_intCast {α : Type} (F : OField α) : ∀ c : Int,
    Bd F (natCast F.toOrderedRing (absI c)) (intCast F.toOrderedRing c)
  | Int.ofNat n => bd_self F (cast_nonneg F.toOrderedRing (f01 F) n)
  | Int.negSucc n => bd_neg F (bd_self F (cast_nonneg F.toOrderedRing (f01 F) (n + 1)))

/-- The image of the value of an integer polynomial at an integer. -/
theorem cast_eval {α : Type} (F : OField α) (x : Int) (c : List Int) :
    intCast F.toOrderedRing (evalK intRing x c) =
      evalK F.toCRing (intCast F.toOrderedRing x) (mapK (intCast F.toOrderedRing) c) :=
  (eval_mapK (intHom F.toOrderedRing) x c).symm

/-! ## 3. Pairs `(x, y)` with the product of `x + i y` -/

theorem pair_eq {α β : Type} {a c : α} {b d : β} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  rw [h1, h2]

/-- The commutative ring of pairs. -/
noncomputable def cx {α : Type} (R : CRing α) : CRing (α × α) where
  zero := (R.zero, R.zero)
  one := (R.one, R.zero)
  add := fun p q => (R.add p.1 q.1, R.add p.2 q.2)
  neg := fun p => (R.neg p.1, R.neg p.2)
  mul := fun p q => (R.sub (R.mul p.1 q.1) (R.mul p.2 q.2), R.add (R.mul p.1 q.2) (R.mul p.2 q.1))
  add_assoc := fun a b c => pair_eq (R.add_assoc a.1 b.1 c.1) (R.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => pair_eq (R.add_comm a.1 b.1) (R.add_comm a.2 b.2)
  zero_add := fun a => pair_eq (R.zero_add a.1) (R.zero_add a.2)
  add_neg := fun a => pair_eq (R.add_neg a.1) (R.add_neg a.2)
  mul_assoc := fun a b c => pair_eq
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2, c.1, c.2] (E.s (E.m (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.v 4)) (E.m (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 2))) (E.v 5))) (E.s (E.m (E.v 0) (E.s (E.m (E.v 2) (E.v 4)) (E.m (E.v 3) (E.v 5)))) (E.m (E.v 1) (E.a (E.m (E.v 2) (E.v 5)) (E.m (E.v 3) (E.v 4))))) (by decide +kernel))
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2, c.1, c.2] (E.a (E.m (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.v 5)) (E.m (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 2))) (E.v 4))) (E.a (E.m (E.v 0) (E.a (E.m (E.v 2) (E.v 5)) (E.m (E.v 3) (E.v 4)))) (E.m (E.v 1) (E.s (E.m (E.v 2) (E.v 4)) (E.m (E.v 3) (E.v 5))))) (by decide +kernel))
  mul_comm := fun a b => pair_eq
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2] (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.s (E.m (E.v 2) (E.v 0)) (E.m (E.v 3) (E.v 1))) (by decide +kernel))
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2] (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 2))) (E.a (E.m (E.v 2) (E.v 1)) (E.m (E.v 3) (E.v 0))) (by decide +kernel))
  one_mul := fun a => pair_eq
    (Core.RingNF.ring_eq R [a.1, a.2] (E.s (E.m E.o (E.v 0)) (E.m E.z (E.v 1))) (E.v 0) (by decide +kernel))
    (Core.RingNF.ring_eq R [a.1, a.2] (E.a (E.m E.o (E.v 1)) (E.m E.z (E.v 0))) (E.v 1) (by decide +kernel))
  left_distrib := fun a b c => pair_eq
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2, c.1, c.2] (E.s (E.m (E.v 0) (E.a (E.v 2) (E.v 4))) (E.m (E.v 1) (E.a (E.v 3) (E.v 5)))) (E.a (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.s (E.m (E.v 0) (E.v 4)) (E.m (E.v 1) (E.v 5)))) (by decide +kernel))
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2, c.1, c.2] (E.a (E.m (E.v 0) (E.a (E.v 3) (E.v 5))) (E.m (E.v 1) (E.a (E.v 2) (E.v 4)))) (E.a (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 2))) (E.a (E.m (E.v 0) (E.v 5)) (E.m (E.v 1) (E.v 4)))) (by decide +kernel))

/-- `(x, y) ↦ (x, -y)`. -/
noncomputable def conj {α : Type} (R : CRing α) (p : α × α) : α × α := (p.1, R.neg p.2)

/-- Conjugation is a ring map. -/
theorem conj_hom {α : Type} (R : CRing α) : RHom (cx R) (cx R) (conj R) where
  zero := pair_eq rfl (neg_zero R)
  one := pair_eq rfl (neg_zero R)
  add := fun a b => pair_eq rfl (neg_add_distrib R a.2 b.2)
  mul := fun a b => pair_eq
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2] (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.g (E.v 1)) (E.g (E.v 3)))) (by decide +kernel))
    (Core.RingNF.ring_eq R [a.1, a.2, b.1, b.2] (E.g (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 2)))) (E.a (E.m (E.v 0) (E.g (E.v 3))) (E.m (E.g (E.v 1)) (E.v 2))) (by decide +kernel))
  neg := fun a => pair_eq rfl rfl

/-- A pair times its conjugate is the sum of the two squares. -/
theorem mul_conj {α : Type} (R : CRing α) (p : α × α) :
    (cx R).mul p (conj R p) = (R.add (R.mul p.1 p.1) (R.mul p.2 p.2), R.zero) := pair_eq
  (Core.RingNF.ring_eq R [p.1, p.2] (E.s (E.m (E.v 0) (E.v 0)) (E.m (E.v 1) (E.g (E.v 1)))) (E.a (E.m (E.v 0) (E.v 0)) (E.m (E.v 1) (E.v 1))) (by decide +kernel))
  (Core.RingNF.ring_eq R [p.1, p.2] (E.a (E.m (E.v 0) (E.g (E.v 1))) (E.m (E.v 1) (E.v 0))) E.z (by decide +kernel))

/-! ## 4. Bounds on pairs -/

/-- Both components are bounded by `e`. -/
noncomputable def Bd2 {α : Type} (F : OField α) (e : α) (p : α × α) : Prop := Bd F e p.1 ∧ Bd F e p.2

theorem bd2_add {α : Type} (F : OField α) {e d : α} {p q : α × α} (hp : Bd2 F e p) (hq : Bd2 F d q) :
    Bd2 F (F.add e d) ((cx F.toCRing).add p q) := ⟨bd_add F hp.1 hq.1, bd_add F hp.2 hq.2⟩

end Core.TrigBase


/-!
# Core.TrigPair — L0 a cosine and a sine on an ordered field, by their laws

No function is built here. `TrigPair F` collects what the proofs use about a pair `cos, sin` on
an ordered field `F`: the addition formulas, `cos² + sin² = 1`, the alternating bounds by the
partial sums of the two power series, and a number `halfPi` in `[0, 2]` at which the cosine
vanishes. Over the real numbers the usual cosine and sine satisfy all of them, and they are the
only pair that does.

The partial sums are written in nested form

    1 + (y / d_1) (1 + (y / d_2) (1 + ...)),      y = -x²,

with `d_j = (2j - 1) 2j` for the cosine and `2j (2j + 1)` for the sine. Stopping after an even
number of denominators bounds the function from above, after an odd number from below, and the
two differ by one term `x^(2k) / (2k)!`, which `tm` computes. So a value is enclosed between two
polynomials whose distance is known (`cos_rem`, `sin_rem`).

For the integers: with `y = Y(η) / q` the nested sum times the product of all `q d_j` is a
polynomial in `η` with integer coefficients (`nestZ`, `nest_scaled`); `nestV` is its value at an
integer point and `nestB` bounds the sum of its absolute coefficients.
-/

namespace Core.TrigPair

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
open Core.Kron
open Core.TrigBase

/-! ## 1. Nested partial sums and their last term -/

/-- `1 + (y / d_1) (1 + (y / d_2) (1 + ...))`. -/
noncomputable def nest {α : Type} (F : OField α) (y : α) : List Nat → α
  | [] => F.one
  | d :: ds => F.add F.one (F.mul (F.mul y (F.inv (natCast F.toOrderedRing d))) (nest F y ds))

/-- `(u / d_1) (u / d_2) ...`. -/
noncomputable def tm {α : Type} (F : OField α) (u : α) : List Nat → α
  | [] => F.one
  | d :: ds => F.mul (F.mul u (F.inv (natCast F.toOrderedRing d))) (tm F u ds)

/-- `a (a + 1), (a + 2) (a + 3), ...`, `k` of them. -/
noncomputable def denFrom : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => (a * (a + 1)) :: denFrom (a + 2) k

/-- All entries are positive. -/
noncomputable def Pos : List Nat → Prop
  | [] => True
  | d :: ds => 0 < d ∧ Pos ds

theorem pos_denFrom : ∀ (k a : Nat), Pos (denFrom (a + 1) k)
  | 0, _ => True.intro
  | k + 1, a => ⟨Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos (a + 1)), pos_denFrom k (a + 2)⟩

/-- One more denominator after an even number of them subtracts the next term. -/
theorem nest_drop {α : Type} (F : OField α) (u : α) : ∀ (n a : Nat),
    nest F (F.neg u) (denFrom a (2 * n + 1)) =
      F.sub (nest F (F.neg u) (denFrom a (2 * n))) (tm F u (denFrom a (2 * n + 1)))
  | 0, a => by
    show F.add F.one (F.mul (F.mul (F.neg u) (F.inv (natCast F.toOrderedRing (a * (a + 1))))) F.one) =
      F.sub F.one (F.mul (F.mul u (F.inv (natCast F.toOrderedRing (a * (a + 1))))) F.one)
    exact (Core.RingNF.ring_eq F.toCRing [u, F.inv (natCast F.toOrderedRing (a * (a + 1)))] (E.a E.o (E.m (E.m (E.g (E.v 0)) (E.v 1)) E.o)) (E.s E.o (E.m (E.m (E.v 0) (E.v 1)) E.o)) (by decide +kernel))
  | n + 1, a => by
    have ih := nest_drop F u n (a + 2 + 2)
    show F.add F.one (F.mul (F.mul (F.neg u) (F.inv (natCast F.toOrderedRing (a * (a + 1)))))
        (F.add F.one (F.mul (F.mul (F.neg u) (F.inv (natCast F.toOrderedRing ((a + 2) * (a + 2 + 1)))))
          (nest F (F.neg u) (denFrom (a + 2 + 2) (2 * n + 1)))))) =
      F.sub (F.add F.one (F.mul (F.mul (F.neg u) (F.inv (natCast F.toOrderedRing (a * (a + 1)))))
        (F.add F.one (F.mul (F.mul (F.neg u) (F.inv (natCast F.toOrderedRing ((a + 2) * (a + 2 + 1)))))
          (nest F (F.neg u) (denFrom (a + 2 + 2) (2 * n)))))))
        (F.mul (F.mul u (F.inv (natCast F.toOrderedRing (a * (a + 1)))))
          (F.mul (F.mul u (F.inv (natCast F.toOrderedRing ((a + 2) * (a + 2 + 1)))))
            (tm F u (denFrom (a + 2 + 2) (2 * n + 1)))))
    rw [ih]
    exact (Core.RingNF.ring_eq F.toCRing [u, F.inv (natCast F.toOrderedRing (a * (a + 1))), F.inv (natCast F.toOrderedRing ((a + 2) * (a + 2 + 1))), nest F (F.neg u) (denFrom (a + 2 + 2) (2 * n)), tm F u (denFrom (a + 2 + 2) (2 * n + 1))] (E.a E.o (E.m (E.m (E.g (E.v 0)) (E.v 1)) (E.a E.o (E.m (E.m (E.g (E.v 0)) (E.v 2)) (E.s (E.v 3) (E.v 4)))))) (E.s (E.a E.o (E.m (E.m (E.g (E.v 0)) (E.v 1)) (E.a E.o (E.m (E.m (E.g (E.v 0)) (E.v 2)) (E.v 3))))) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.m (E.v 0) (E.v 2)) (E.v 4)))) (by decide +kernel))

theorem inv_cast_nonneg {α : Type} (F : OField α) (d : Nat) (h : 0 < d) :
    F.le F.zero (F.inv (natCast F.toOrderedRing d)) := inv_nonneg F (cast_pos_of F d h)

/-- Products of nonnegative elements are monotone. -/
theorem mul_le_mul_nn {α : Type} (F : OField α) {a b c d : α} (ha : F.le F.zero a) (hab : F.le a b)
    (hc : F.le F.zero c) (hcd : F.le c d) : F.le (F.mul a c) (F.mul b d) :=
  (bd_mul F (bd_of_le F ha hab) (bd_of_le F hc hcd)).2

theorem tm_nonneg {α : Type} (F : OField α) {u : α} (hu : F.le F.zero u) :
    ∀ ds, Pos ds → F.le F.zero (tm F u ds)
  | [], _ => f01 F
  | d :: ds, h => F.mul_nonneg (F.mul_nonneg hu (inv_cast_nonneg F d h.1)) (tm_nonneg F hu ds h.2)

theorem tm_mono {α : Type} (F : OField α) {u v : α} (hu : F.le F.zero u) (huv : F.le u v) :
    ∀ ds, Pos ds → F.le (tm F u ds) (tm F v ds)
  | [], _ => F.le_refl _
  | d :: ds, h =>
    mul_le_mul_nn F (F.mul_nonneg hu (inv_cast_nonneg F d h.1))
      (mul_le_mul_nn F hu huv (inv_cast_nonneg F d h.1) (F.le_refl _))
      (tm_nonneg F hu ds h.2) (tm_mono F hu huv ds h.2)

/-- The partial sum of the cosine series with `k` terms after the leading `1`. -/
noncomputable def cosP {α : Type} (F : OField α) (k : Nat) (x : α) : α :=
  nest F (F.neg (F.mul x x)) (denFrom 1 k)

/-- The partial sum of the sine series with `k` terms after the leading `x`. -/
noncomputable def sinP {α : Type} (F : OField α) (k : Nat) (x : α) : α :=
  F.mul x (nest F (F.neg (F.mul x x)) (denFrom 2 k))

theorem sinP_neg {α : Type} (F : OField α) (k : Nat) (x : α) :
    sinP F k (F.neg x) = F.neg (sinP F k x) := by
  show F.mul (F.neg x) (nest F (F.neg (F.mul (F.neg x) (F.neg x))) (denFrom 2 k)) =
    F.neg (F.mul x (nest F (F.neg (F.mul x x)) (denFrom 2 k)))
  rw [F.neg_mul x (F.neg x), F.mul_neg x x, neg_neg, F.neg_mul]

/-! ## 2. The laws -/

/-- A cosine and a sine on `F`. -/
structure TrigPair {α : Type} (F : OField α) where
  cos : α → α
  sin : α → α
  cos_add : ∀ a b, cos (F.add a b) = F.sub (F.mul (cos a) (cos b)) (F.mul (sin a) (sin b))
  sin_add : ∀ a b, sin (F.add a b) = F.add (F.mul (cos a) (sin b)) (F.mul (sin a) (cos b))
  norm_one : ∀ a, F.add (F.mul (cos a) (cos a)) (F.mul (sin a) (sin a)) = F.one
  cos_le : ∀ (n : Nat) (x : α), F.le (cos x) (cosP F (2 * n) x)
  cos_ge : ∀ (n : Nat) (x : α), F.le (cosP F (2 * n + 1) x) (cos x)
  sin_le : ∀ (n : Nat) (x : α), F.le F.zero x → F.le (sin x) (sinP F (2 * n) x)
  sin_ge : ∀ (n : Nat) (x : α), F.le F.zero x → F.le (sinP F (2 * n + 1) x) (sin x)
  halfPi : α
  halfPi_nonneg : F.le F.zero halfPi
  halfPi_le : F.le halfPi (F.add F.one F.one)
  cos_halfPi : cos halfPi = F.zero

/-- The point `(cos x, sin x)`. -/
noncomputable def E {α : Type} {F : OField α} (T : TrigPair F) (x : α) : α × α := (T.cos x, T.sin x)

theorem E_add {α : Type} {F : OField α} (T : TrigPair F) (a b : α) :
    E T (F.add a b) = (cx F.toCRing).mul (E T a) (E T b) := pair_eq (T.cos_add a b) (T.sin_add a b)

theorem cos_le_one {α : Type} {F : OField α} (T : TrigPair F) (x : α) : F.le (T.cos x) F.one :=
  T.cos_le 0 x

theorem cos_zero {α : Type} {F : OField α} (T : TrigPair F) : T.cos F.zero = F.one := by
  have h : F.le (F.add F.one (F.mul (F.mul (F.neg (F.mul F.zero F.zero))
      (F.inv (natCast F.toOrderedRing (1 * (1 + 1))))) F.one)) (T.cos F.zero) := T.cos_ge 0 F.zero
  rw [F.mul_zero, neg_zero, F.zero_mul, F.zero_mul, F.add_zero] at h
  exact F.le_antisymm (cos_le_one T F.zero) h

theorem sin_zero {α : Type} {F : OField α} (T : TrigPair F) : T.sin F.zero = F.zero := by
  have h1 : F.le (T.sin F.zero) (F.mul F.zero (nest F (F.neg (F.mul F.zero F.zero)) (denFrom 2 (2 * 0)))) :=
    T.sin_le 0 F.zero (F.le_refl _)
  have h2 : F.le (F.mul F.zero (nest F (F.neg (F.mul F.zero F.zero)) (denFrom 2 (2 * 0 + 1)))) (T.sin F.zero) :=
    T.sin_ge 0 F.zero (F.le_refl _)
  rw [F.zero_mul] at h1 h2
  exact F.le_antisymm h1 h2

theorem E_zero {α : Type} {F : OField α} (T : TrigPair F) : E T F.zero = (cx F.toCRing).one :=
  pair_eq (cos_zero T) (sin_zero T)

/-- Both coordinates of the point lie in `[-1, 1]`. -/
theorem bd2_E {α : Type} {F : OField α} (T : TrigPair F) (x : α) : Bd2 F F.one (E T x) := by
  have hc : F.le (F.mul (T.cos x) (T.cos x)) F.one := by
    have t := F.add_le_add_left (F.mul (T.cos x) (T.cos x))
      (sq_nonneg F.toOrderedRing (fLinear F) (T.sin x))
    rw [F.add_zero, T.norm_one] at t
    exact t
  have hs : F.le (F.mul (T.sin x) (T.sin x)) F.one := by
    have t := F.add_le_add_left (F.mul (T.sin x) (T.sin x))
      (sq_nonneg F.toOrderedRing (fLinear F) (T.cos x))
    rw [F.add_zero, F.add_comm, T.norm_one] at t
    exact t
  exact ⟨⟨neg_one_le_of_sq F.toOrderedRing (fLinear F) hc, le_one_of_sq F.toOrderedRing (fLinear F) hc⟩,
    ⟨neg_one_le_of_sq F.toOrderedRing (fLinear F) hs, le_one_of_sq F.toOrderedRing (fLinear F) hs⟩⟩

/-- In a commutative ring an element has at most one inverse. -/
theorem inv_unique {β : Type} (R : CRing β) {p q r : β} (h1 : R.mul p q = R.one)
    (h2 : R.mul p r = R.one) : q = r := by
  have e : q = R.mul (R.mul p q) r := by
    rw [R.mul_comm p q, R.mul_assoc, h2, R.mul_one]
  rw [e, h1, R.one_mul]

/-- The point of `-x` is the mirror image of the point of `x`. -/
theorem E_neg {α : Type} {F : OField α} (T : TrigPair F) (x : α) :
    E T (F.neg x) = conj F.toCRing (E T x) := by
  have h1 : (cx F.toCRing).mul (E T x) (E T (F.neg x)) = (cx F.toCRing).one := by
    rw [← E_add, F.add_neg, E_zero]
  have h2 : (cx F.toCRing).mul (E T x) (conj F.toCRing (E T x)) = (cx F.toCRing).one := by
    rw [mul_conj]
    exact pair_eq (T.norm_one x) rfl
  exact inv_unique (cx F.toCRing) h1 h2

theorem sin_neg {α : Type} {F : OField α} (T : TrigPair F) (x : α) :
    T.sin (F.neg x) = F.neg (T.sin x) := congrArg Prod.snd (E_neg T x)

/-- The point of `n x` is the `n`-th power of the point of `x`. -/
theorem E_nat {α : Type} {F : OField α} (T : TrigPair F) (x : α) : ∀ n : Nat,
    E T (F.mul (natCast F.toOrderedRing n) x) = pw (cx F.toCRing) (E T x) n
  | 0 => by
    show E T (F.mul F.zero x) = (cx F.toCRing).one
    rw [F.zero_mul]
    exact E_zero T
  | n + 1 => by
    have e : F.mul (F.add (natCast F.toOrderedRing n) F.one) x =
        F.add x (F.mul (natCast F.toOrderedRing n) x) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing n, x] (E.m (E.a (E.v 0) E.o) (E.v 1)) (E.a (E.v 1) (E.m (E.v 0) (E.v 1))) (by decide +kernel))
    show E T (F.mul (F.add (natCast F.toOrderedRing n) F.one) x) =
      (cx F.toCRing).mul (E T x) (pw (cx F.toCRing) (E T x) n)
    rw [e, E_add, E_nat T x n]

/-! ## 3. Enclosures by partial sums -/

/-- The cosine differs from its partial sum by at most the next term. -/
theorem cos_rem {α : Type} {F : OField α} (T : TrigPair F) (n : Nat) {b x : α} (hx : Bd F b x) :
    Bd F (tm F (F.mul b b) (denFrom 1 (2 * n + 1))) (F.sub (T.cos x) (cosP F (2 * n) x)) := by
  have h0 : F.le F.zero (F.mul x x) := sq_nonneg F.toOrderedRing (fLinear F) x
  have tle := tm_mono F h0 (sq_le_of_bd F hx) _ (pos_denFrom (2 * n + 1) 0)
  have lo : F.le (F.add (cosP F (2 * n) x) (F.neg (tm F (F.mul x x) (denFrom 1 (2 * n + 1)))))
      (T.cos x) := by
    have t := T.cos_ge n x
    rw [show cosP F (2 * n + 1) x =
      F.sub (cosP F (2 * n) x) (tm F (F.mul x x) (denFrom 1 (2 * n + 1))) from nest_drop F (F.mul x x) n 1] at t
    exact t
  have up : F.le (F.sub (T.cos x) (cosP F (2 * n) x)) F.zero := by
    have t := neg_nonpos F (F.nonneg_sub_of_le (T.cos_le n x))
    rw [neg_sub] at t
    exact t
  exact ⟨F.le_trans (neg_le_neg F.toOrderedRing tle) (le_sub_of_add_le F.toOrderedRing lo),
    F.le_trans up (tm_nonneg F (sq_nonneg F.toOrderedRing (fLinear F) b) _ (pos_denFrom (2 * n + 1) 0))⟩

theorem sin_rem_pos {α : Type} {F : OField α} (T : TrigPair F) (n : Nat) {b x : α} (h0x : F.le F.zero x)
    (hxb : F.le x b) :
    Bd F (F.mul b (tm F (F.mul b b) (denFrom 2 (2 * n + 1)))) (F.sub (T.sin x) (sinP F (2 * n) x)) := by
  have hx : Bd F b x := bd_of_le F h0x hxb
  have h0 : F.le F.zero (F.mul x x) := sq_nonneg F.toOrderedRing (fLinear F) x
  have tpos := tm_nonneg F h0 _ (pos_denFrom (2 * n + 1) 1)
  have tle := tm_mono F h0 (sq_le_of_bd F hx) _ (pos_denFrom (2 * n + 1) 1)
  have ple := mul_le_mul_nn F h0x hxb tpos tle
  have lo : F.le (F.add (sinP F (2 * n) x) (F.neg (F.mul x (tm F (F.mul x x) (denFrom 2 (2 * n + 1))))))
      (T.sin x) := by
    have t := T.sin_ge n x h0x
    have e : sinP F (2 * n + 1) x =
        F.add (sinP F (2 * n) x) (F.neg (F.mul x (tm F (F.mul x x) (denFrom 2 (2 * n + 1))))) := by
      show F.mul x (nest F (F.neg (F.mul x x)) (denFrom 2 (2 * n + 1))) = _
      rw [nest_drop F (F.mul x x) n 2]
      exact (Core.RingNF.ring_eq F.toCRing [x, nest F (F.neg (F.mul x x)) (denFrom 2 (2 * n)), tm F (F.mul x x) (denFrom 2 (2 * n + 1))] (E.m (E.v 0) (E.s (E.v 1) (E.v 2))) (E.a (E.m (E.v 0) (E.v 1)) (E.g (E.m (E.v 0) (E.v 2)))) (by decide +kernel))
    rw [e] at t
    exact t
  have up : F.le (F.sub (T.sin x) (sinP F (2 * n) x)) F.zero := by
    have t := neg_nonpos F (F.nonneg_sub_of_le (T.sin_le n x h0x))
    rw [neg_sub] at t
    exact t
  exact ⟨F.le_trans (neg_le_neg F.toOrderedRing ple) (le_sub_of_add_le F.toOrderedRing lo),
    F.le_trans up (F.mul_nonneg (F.le_trans h0x hxb)
      (tm_nonneg F (sq_nonneg F.toOrderedRing (fLinear F) b) _ (pos_denFrom (2 * n + 1) 1)))⟩

/-- The sine differs from its partial sum by at most the next term, for either sign of `x`. -/
theorem sin_rem {α : Type} {F : OField α} (T : TrigPair F) (n : Nat) {b x : α} (hx : Bd F b x) :
    Bd F (F.mul b (tm F (F.mul b b) (denFrom 2 (2 * n + 1)))) (F.sub (T.sin x) (sinP F (2 * n) x)) :=
  Or.elim (F.total F.zero x) (fun h => sin_rem_pos T n h hx.2) (fun h => by
    have hn : F.le F.zero (F.neg x) := nonneg_neg F.toOrderedRing h
    have hb : F.le (F.neg x) b := by
      have t := neg_le_neg F.toOrderedRing hx.1
      rw [neg_neg] at t
      exact t
    have t := bd_neg F (sin_rem_pos T n hn hb)
    rw [sin_neg, sinP_neg, neg_sub] at t
    have e : F.sub (T.sin x) (sinP F (2 * n) x) =
        F.sub (F.neg (sinP F (2 * n) x)) (F.neg (T.sin x)) :=
      (Core.RingNF.ring_eq F.toCRing [T.sin x, sinP F (2 * n) x] (E.s (E.v 0) (E.v 1)) (E.s (E.g (E.v 1)) (E.g (E.v 0))) (by decide +kernel))
    rw [e]
    exact t)

/-! ## 4. The same sums in integers -/

/-- Cancelling a positive factor. -/
theorem le_of_scaled {α : Type} (F : OField α) {s a b : α} (hs : Lt F F.zero s)
    (h : F.le (F.mul s a) (F.mul s b)) : F.le a b := by
  have t := F.nonneg_sub_of_le h
  have e : F.sub (F.mul s b) (F.mul s a) = F.mul s (F.sub b a) :=
    (Core.RingNF.ring_eq F.toCRing [s, a, b] (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 0) (E.v 1))) (E.m (E.v 0) (E.s (E.v 2) (E.v 1))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing (nonneg_of_mul_nonneg F hs t)

/-- The coefficient list of `(Π q d_j) nest (Y / q) ds` and the factor `Π q d_j`. -/
noncomputable def nestZ (q : Nat) (Y : List Int) : List Nat → List Int × Nat
  | [] => ([Int.ofNat 1], 1)
  | d :: ds =>
    (addK intRing [Int.ofNat (q * d * (nestZ q Y ds).2)] (mulK intRing Y (nestZ q Y ds).1),
      q * d * (nestZ q Y ds).2)

/-- The list of `nestZ` has the value of the nested sum times the factor. -/
theorem nest_scaled {α : Type} (F : OField α) (q : Nat) (Y : List Int) (y η : α)
    (hy : F.mul (natCast F.toOrderedRing q) y = evalK F.toCRing η (mapK (intCast F.toOrderedRing) Y)) :
    ∀ ds, Pos ds → evalK F.toCRing η (mapK (intCast F.toOrderedRing) (nestZ q Y ds).1) =
      F.mul (natCast F.toOrderedRing (nestZ q Y ds).2) (nest F y ds)
  | [], _ => by
    show F.add (F.add F.zero F.one) (F.mul η F.zero) = F.mul (F.add F.zero F.one) F.one
    exact (Core.RingNF.ring_eq F.toCRing [η] (E.a (E.a E.z E.o) (E.m (E.v 0) E.z)) (E.m (E.a E.z E.o) E.o) (by decide +kernel))
  | d :: ds, h => by
    have ih := nest_scaled F q Y y η hy ds h.2
    have hd : F.mul (natCast F.toOrderedRing d) (F.inv (natCast F.toOrderedRing d)) = F.one :=
      F.mul_inv _ (cast_ne_pos F d h.1)
    show evalK F.toCRing η (mapK (intCast F.toOrderedRing)
        (addK intRing [Int.ofNat (q * d * (nestZ q Y ds).2)] (mulK intRing Y (nestZ q Y ds).1))) =
      F.mul (natCast F.toOrderedRing (q * d * (nestZ q Y ds).2))
        (F.add F.one (F.mul (F.mul y (F.inv (natCast F.toOrderedRing d))) (nest F y ds)))
    rw [map_addK (intHom F.toOrderedRing), map_mulK (intHom F.toOrderedRing), eval_addK, eval_mulK, ih, ← hy]
    show F.add (F.add (natCast F.toOrderedRing (q * d * (nestZ q Y ds).2)) (F.mul η F.zero))
        (F.mul (F.mul (natCast F.toOrderedRing q) y)
          (F.mul (natCast F.toOrderedRing (nestZ q Y ds).2) (nest F y ds))) = _
    have e : F.mul (F.mul (natCast F.toOrderedRing q) y)
          (F.mul (natCast F.toOrderedRing (nestZ q Y ds).2) (nest F y ds)) =
        F.mul (F.mul (F.mul (natCast F.toOrderedRing q) y)
          (F.mul (natCast F.toOrderedRing (nestZ q Y ds).2) (nest F y ds)))
          (F.mul (natCast F.toOrderedRing d) (F.inv (natCast F.toOrderedRing d))) := by
      rw [hd, F.mul_one]
    rw [e, cast_mul, cast_mul]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing q, natCast F.toOrderedRing d, natCast F.toOrderedRing (nestZ q Y ds).2, η, y, nest F y ds, F.inv (natCast F.toOrderedRing d)] (E.a (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 3) E.z)) (E.m (E.m (E.m (E.v 0) (E.v 4)) (E.m (E.v 2) (E.v 5))) (E.m (E.v 1) (E.v 6)))) (E.m (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.a E.o (E.m (E.m (E.v 4) (E.v 6)) (E.v 5)))) (by decide +kernel))

/-- The value of the list of `nestZ` at a point where `Y` has the value `yv`, with the factor. -/
noncomputable def nestV (q : Nat) (yv : Int) : List Nat → Int × Nat
  | [] => (Int.ofNat 1, 1)
  | d :: ds =>
    (Int.add (Int.ofNat (q * d * (nestV q yv ds).2)) (Int.mul yv (nestV q yv ds).1),
      q * d * (nestV q yv ds).2)

theorem nestV_eq (q : Nat) (Y : List Int) (x : Int) : ∀ ds,
    nestV q (evalK intRing x Y) ds = (evalK intRing x (nestZ q Y ds).1, (nestZ q Y ds).2)
  | [] => pair_eq (Core.RingNF.ring_eq intRing [x] E.o (E.a E.o (E.m (E.v 0) E.z)) (by decide +kernel)) rfl
  | d :: ds => by
    have ih := nestV_eq q Y x ds
    show (Int.add (Int.ofNat (q * d * (nestV q (evalK intRing x Y) ds).2))
          (Int.mul (evalK intRing x Y) (nestV q (evalK intRing x Y) ds).1),
        q * d * (nestV q (evalK intRing x Y) ds).2) =
      (evalK intRing x (addK intRing [Int.ofNat (q * d * (nestZ q Y ds).2)]
          (mulK intRing Y (nestZ q Y ds).1)), q * d * (nestZ q Y ds).2)
    rw [ih, eval_addK, eval_mulK]
    exact pair_eq (Core.RingNF.ring_eq intRing [Int.ofNat (q * d * (nestZ q Y ds).2), x, evalK intRing x Y, evalK intRing x (nestZ q Y ds).1] (E.a (E.v 0) (E.m (E.v 2) (E.v 3))) (E.a (E.a (E.v 0) (E.m (E.v 1) E.z)) (E.m (E.v 2) (E.v 3))) (by decide +kernel)) rfl

/-- Numerator and denominator of the term `tm` at `u = v / q`. -/
noncomputable def tmNum (v : Nat) : List Nat → Nat
  | [] => 1
  | _ :: ds => v * tmNum v ds

noncomputable def tmDen (q : Nat) : List Nat → Nat
  | [] => 1
  | d :: ds => q * d * tmDen q ds

theorem tm_scaled {α : Type} (F : OField α) (q v : Nat) (u : α)
    (hu : F.mul (natCast F.toOrderedRing q) u = natCast F.toOrderedRing v) : ∀ ds, Pos ds →
    F.mul (natCast F.toOrderedRing (tmDen q ds)) (tm F u ds) = natCast F.toOrderedRing (tmNum v ds)
  | [], _ => F.mul_one _
  | d :: ds, h => by
    have ih := tm_scaled F q v u hu ds h.2
    have hd : F.mul (natCast F.toOrderedRing d) (F.inv (natCast F.toOrderedRing d)) = F.one :=
      F.mul_inv _ (cast_ne_pos F d h.1)
    show F.mul (natCast F.toOrderedRing (q * d * tmDen q ds))
        (F.mul (F.mul u (F.inv (natCast F.toOrderedRing d))) (tm F u ds)) =
      natCast F.toOrderedRing (v * tmNum v ds)
    rw [cast_mul, cast_mul, cast_mul, ← ih, ← hu]
    have e : F.mul (F.mul (F.mul (natCast F.toOrderedRing q) (natCast F.toOrderedRing d))
          (natCast F.toOrderedRing (tmDen q ds)))
          (F.mul (F.mul u (F.inv (natCast F.toOrderedRing d))) (tm F u ds)) =
        F.mul (F.mul (F.mul (natCast F.toOrderedRing q) u)
          (F.mul (natCast F.toOrderedRing (tmDen q ds)) (tm F u ds)))
          (F.mul (natCast F.toOrderedRing d) (F.inv (natCast F.toOrderedRing d))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing q, natCast F.toOrderedRing d, natCast F.toOrderedRing (tmDen q ds), u, F.inv (natCast F.toOrderedRing d), tm F u ds] (E.m (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.m (E.v 3) (E.v 4)) (E.v 5))) (E.m (E.m (E.m (E.v 0) (E.v 3)) (E.m (E.v 2) (E.v 5))) (E.m (E.v 1) (E.v 4))) (by decide +kernel))
    rw [e, hd, F.mul_one]

theorem tmDen_pos (q : Nat) (hq : 0 < q) : ∀ ds, Pos ds → 0 < tmDen q ds
  | [], _ => Nat.succ_pos 0
  | _ :: ds, h => Nat.mul_pos (Nat.mul_pos hq h.1) (tmDen_pos q hq ds h.2)

end Core.TrigPair


/-!
# Core.TrigRot — L0 the points `(cos k c, sin k c)` in integers, with a proved error

For a rational `c = cn / D` the point `(cos c, sin c)` is given by two integers `z1` at scale
`2^B`. `baseOk` tests them against the partial sums of the two series, computed exactly, and
against the next term of each series; if the test passes, both coordinates are within `2 / 2^B`
(`base_sound`). The points of the multiples `k c` follow by multiplying pairs and dropping `B`
binary digits (`rot1`, `rotG`); each product doubles the error and adds five units of `2^-B`
(`rotG_sound`), so after `k` steps the error is at most `5 · 2^k` units (`errZ_le`).
-/

namespace Core.TrigRot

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
open Core.Kron
open Core.TrigBase
open Core.TrigPair

/-! ## 2. Small helpers in the field -/

/-- An element with a positive multiple equal to one is nonnegative. -/
theorem unit_nonneg {α : Type} (F : OField α) {s u : α} (hs : Lt F F.zero s) (hu : F.mul s u = F.one) :
    F.le F.zero u := nonneg_of_mul_nonneg F hs (by rw [hu]; exact f01 F)

/-- Cancelling a positive factor in a two-sided bound. -/
theorem bd_of_scaled {α : Type} (F : OField α) {s e x : α} (hs : Lt F F.zero s)
    (h : Bd F (F.mul s e) (F.mul s x)) : Bd F e x := by
  refine ⟨le_of_scaled F hs ?_, le_of_scaled F hs h.2⟩
  rw [F.mul_neg]
  exact h.1

/-- The image of an integer of absolute value at most `n`. -/
theorem bd_cast_le {α : Type} (F : OField α) (v : Int) (n : Nat) (h : absI v ≤ n) :
    Bd F (natCast F.toOrderedRing n) (intCast F.toOrderedRing v) :=
  bd_mono F (bd_intCast F v) (cast_le F.toOrderedRing (f01 F) h)

/-! ## 3. Pairs of integers at scale `2^B` -/

/-- The pair of integers as a pair of field elements, `u` standing for `2^-B`. -/
noncomputable def rl {α : Type} (F : OField α) (u : α) (z : Int × Int) : α × α :=
  (F.mul (intCast F.toOrderedRing z.1) u, F.mul (intCast F.toOrderedRing z.2) u)

/-- A pair of integers of absolute value at most `2^B` lies in the unit square. -/
theorem bd2_rl_one {α : Type} (F : OField α) (B : Nat) (u : α)
    (hu : F.mul (natCast F.toOrderedRing (2 ^ B)) u = F.one) (z : Int × Int)
    (h1 : absI z.1 ≤ 2 ^ B) (h2 : absI z.2 ≤ 2 ^ B) : Bd2 F F.one (rl F u z) := by
  have hu0 : F.le F.zero u := unit_nonneg F (cast_pos_of F _ (pow2_pos B)) hu
  have t1 := bd_mul F (bd_cast_le F z.1 _ h1) (bd_self F hu0)
  have t2 := bd_mul F (bd_cast_le F z.2 _ h2) (bd_self F hu0)
  rw [hu] at t1 t2
  exact ⟨t1, t2⟩

/-! ## 4. The centre -/

/-- `X tm ≤ e / s` as soon as `M num s ≤ e D den`, where `D X = M`. -/
theorem xtm_le {α : Type} (F : OField α) (q v s e D M : Nat) (b t w : α) (hq : 0 < q) (hs : 0 < s)
    (hD : 0 < D)
    (ht : F.mul (natCast F.toOrderedRing q) t = natCast F.toOrderedRing v)
    (hw : F.mul (natCast F.toOrderedRing s) w = F.one)
    (hb : F.mul (natCast F.toOrderedRing D) b = natCast F.toOrderedRing M) (ds : List Nat) (hp : Pos ds)
    (hc : M * tmNum v ds * s ≤ e * (D * tmDen q ds)) :
    F.le (F.mul b (tm F t ds)) (F.mul (natCast F.toOrderedRing e) w) := by
  have hpos : Lt F F.zero (F.mul (F.mul (natCast F.toOrderedRing D) (natCast F.toOrderedRing (tmDen q ds)))
      (natCast F.toOrderedRing s)) :=
    mul_pos F (mul_pos F (cast_pos_of F D hD) (cast_pos_of F _ (tmDen_pos q hq ds hp))) (cast_pos_of F s hs)
  apply le_of_scaled F hpos
  have c := cast_le F.toOrderedRing (f01 F) hc
  rw [cast_mul, cast_mul, cast_mul, cast_mul, ← tm_scaled F q v t ht ds hp, ← hb] at c
  have e1 : F.mul (F.mul (F.mul (natCast F.toOrderedRing D) (natCast F.toOrderedRing (tmDen q ds)))
        (natCast F.toOrderedRing s)) (F.mul b (tm F t ds)) =
      F.mul (F.mul (F.mul (natCast F.toOrderedRing D) b)
        (F.mul (natCast F.toOrderedRing (tmDen q ds)) (tm F t ds))) (natCast F.toOrderedRing s) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing D, natCast F.toOrderedRing (tmDen q ds), natCast F.toOrderedRing s, b, tm F t ds] (E.m (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.m (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 4))) (E.v 2)) (by decide +kernel))
  have e2 : F.mul (F.mul (F.mul (natCast F.toOrderedRing D) (natCast F.toOrderedRing (tmDen q ds)))
        (natCast F.toOrderedRing s)) (F.mul (natCast F.toOrderedRing e) w) =
      F.mul (F.mul (natCast F.toOrderedRing e)
        (F.mul (natCast F.toOrderedRing D) (natCast F.toOrderedRing (tmDen q ds))))
        (F.mul (natCast F.toOrderedRing s) w) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing D, natCast F.toOrderedRing (tmDen q ds), natCast F.toOrderedRing s, natCast F.toOrderedRing e, w] (E.m (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.m (E.v 3) (E.m (E.v 0) (E.v 1))) (E.m (E.v 2) (E.v 4))) (by decide +kernel))
  rw [e1, e2, hw, F.mul_one]
  exact c

theorem tmDen_factor (q : Nat) (Y : List Int) : ∀ ds, tmDen q ds = (nestZ q Y ds).2
  | [] => rfl
  | d :: ds => congrArg (fun t => q * d * t) (tmDen_factor q Y ds)

/-- The nested sum at `c = cn / D` from the integer value computed by `nestV`. -/
theorem nest_at {α : Type} (F : OField α) (D cn : Nat) (c : α)
    (hc : F.mul (natCast F.toOrderedRing D) c = natCast F.toOrderedRing cn) (ds : List Nat) (hp : Pos ds) :
    intCast F.toOrderedRing (nestV (D * D) (Int.neg (Int.ofNat (cn * cn))) ds).1 =
      F.mul (natCast F.toOrderedRing (tmDen (D * D) ds)) (nest F (F.neg (F.mul c c)) ds) := by
  have ey : evalK intRing (Int.ofNat 0) [Int.neg (Int.ofNat (cn * cn))] = Int.neg (Int.ofNat (cn * cn)) :=
    (Core.RingNF.ring_eq intRing [Int.neg (Int.ofNat (cn * cn))] (E.a (E.v 0) (E.m E.z E.z)) (E.v 0) (by decide +kernel))
  have hy : F.mul (natCast F.toOrderedRing (D * D)) (F.neg (F.mul c c)) =
      evalK F.toCRing F.zero (mapK (intCast F.toOrderedRing) [Int.neg (Int.ofNat (cn * cn))]) := by
    show _ = F.add (intCast F.toOrderedRing (Int.neg (Int.ofNat (cn * cn)))) (F.mul F.zero F.zero)
    rw [cast_ineg]
    show _ = F.add (F.neg (natCast F.toOrderedRing (cn * cn))) (F.mul F.zero F.zero)
    rw [cast_mul, cast_mul, ← hc]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing D, c] (E.m (E.m (E.v 0) (E.v 0)) (E.g (E.m (E.v 1) (E.v 1)))) (E.a (E.g (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 1)))) (E.m E.z E.z)) (by decide +kernel))
  have t := nest_scaled F (D * D) [Int.neg (Int.ofNat (cn * cn))] (F.neg (F.mul c c)) F.zero hy ds hp
  rw [← ey, nestV_eq, tmDen_factor (D * D) [Int.neg (Int.ofNat (cn * cn))] ds]
  show intCast F.toOrderedRing (evalK intRing (Int.ofNat 0) (nestZ (D * D) [Int.neg (Int.ofNat (cn * cn))] ds).1) = _
  rw [cast_eval]
  exact t

/-- The test of the centre: the two integers of `z1` against the partial sums at `cn / D`. -/
noncomputable def baseOk (D B nb cn : Nat) (z1 : Int × Int) : Bool :=
  Nat.ble 1 D &&
  (Nat.ble (absI (Int.sub (Int.mul (nestV (D * D) (Int.neg (Int.ofNat (cn * cn))) (denFrom 1 (2 * nb))).1 (Int.ofNat (2 ^ B)))
      (Int.mul z1.1 (Int.ofNat (tmDen (D * D) (denFrom 1 (2 * nb)))))))
    (tmDen (D * D) (denFrom 1 (2 * nb))) &&
  (Nat.ble (absI (Int.sub (Int.mul (Int.mul (Int.ofNat cn)
        (nestV (D * D) (Int.neg (Int.ofNat (cn * cn))) (denFrom 2 (2 * nb))).1) (Int.ofNat (2 ^ B)))
      (Int.mul z1.2 (Int.ofNat (D * tmDen (D * D) (denFrom 2 (2 * nb)))))))
    (D * tmDen (D * D) (denFrom 2 (2 * nb))) &&
  (Nat.ble (1 * tmNum (cn * cn) (denFrom 1 (2 * nb + 1)) * 2 ^ B) (1 * (1 * tmDen (D * D) (denFrom 1 (2 * nb + 1)))) &&
  (Nat.ble (cn * tmNum (cn * cn) (denFrom 2 (2 * nb + 1)) * 2 ^ B) (1 * (D * tmDen (D * D) (denFrom 2 (2 * nb + 1)))) &&
  (Nat.ble (absI z1.1) (2 ^ B) && Nat.ble (absI z1.2) (2 ^ B))))))

/-- From an integer comparison to a bound on a partial sum: `|P s S - z P| ≤ P` gives
    `|s - z u| ≤ u`. -/
theorem round_bd {α : Type} (F : OField α) (B P : Nat) (hP : 0 < P) (u s : α) (v z : Int)
    (hu : F.mul (natCast F.toOrderedRing (2 ^ B)) u = F.one)
    (hv : intCast F.toOrderedRing v = F.mul (natCast F.toOrderedRing P) s)
    (h : absI (Int.sub (Int.mul v (Int.ofNat (2 ^ B))) (Int.mul z (Int.ofNat P))) ≤ P) :
    Bd F u (F.sub s (F.mul (intCast F.toOrderedRing z) u)) := by
  have t := bd_cast_le F _ P h
  rw [cast_isub, cast_imul, cast_imul, hv] at t
  have hpos : Lt F F.zero (F.mul (natCast F.toOrderedRing P) (natCast F.toOrderedRing (2 ^ B))) :=
    mul_pos F (cast_pos_of F P hP) (cast_pos_of F _ (pow2_pos B))
  apply bd_of_scaled F hpos
  have e1 : F.mul (F.mul (natCast F.toOrderedRing P) (natCast F.toOrderedRing (2 ^ B))) u =
      F.mul (natCast F.toOrderedRing P) (F.mul (natCast F.toOrderedRing (2 ^ B)) u) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing P, natCast F.toOrderedRing (2 ^ B), u] (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (by decide +kernel))
  have e2 : F.mul (F.mul (natCast F.toOrderedRing P) (natCast F.toOrderedRing (2 ^ B)))
        (F.sub s (F.mul (intCast F.toOrderedRing z) u)) =
      F.sub (F.mul (F.mul (natCast F.toOrderedRing P) s) (natCast F.toOrderedRing (2 ^ B)))
        (F.mul (F.mul (intCast F.toOrderedRing z) (natCast F.toOrderedRing P))
          (F.mul (natCast F.toOrderedRing (2 ^ B)) u)) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing P, natCast F.toOrderedRing (2 ^ B), s, intCast F.toOrderedRing z, u] (E.m (E.m (E.v 0) (E.v 1)) (E.s (E.v 2) (E.m (E.v 3) (E.v 4)))) (E.s (E.m (E.m (E.v 0) (E.v 2)) (E.v 1)) (E.m (E.m (E.v 3) (E.v 0)) (E.m (E.v 1) (E.v 4)))) (by decide +kernel))
  rw [e1, e2, hu, F.mul_one, F.mul_one]
  exact t

theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

/-- If the test passes, `z1 / 2^B` is within two units of the point of `c = cn / D`. -/
theorem base_sound {α : Type} {F : OField α} (T : TrigPair F) (D B nb cn : Nat) (z1 : Int × Int)
    (u c : α) (hu : F.mul (natCast F.toOrderedRing (2 ^ B)) u = F.one)
    (hc : F.mul (natCast F.toOrderedRing D) c = natCast F.toOrderedRing cn)
    (h : baseOk D B nb cn z1 = true) :
    Bd2 F (F.mul (natCast F.toOrderedRing 2) u) ((cx F.toCRing).sub (E T c) (rl F u z1)) ∧
      Bd2 F F.one (rl F u z1) := by
  have a0 := andb h
  have a1 := andb a0.2
  have a2 := andb a1.2
  have a3 := andb a2.2
  have a4 := andb a3.2
  have a5 := andb a4.2
  have hD : 0 < D := ble_le a0.1
  have hq : 0 < D * D := Nat.mul_pos hD hD
  have hc0 : F.le F.zero c := nonneg_of_mul_nonneg F (cast_pos_of F D hD) (by
    rw [hc]
    exact cast_nonneg F.toOrderedRing (f01 F) cn)
  have hcc : F.mul (natCast F.toOrderedRing (D * D)) (F.mul c c) = natCast F.toOrderedRing (cn * cn) := by
    rw [cast_mul, cast_mul, ← hc]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing D, c] (E.m (E.m (E.v 0) (E.v 0)) (E.m (E.v 1) (E.v 1))) (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 1))) (by decide +kernel))
  have h1 : F.mul (natCast F.toOrderedRing 1) F.one = natCast F.toOrderedRing 1 := F.mul_one _
  -- cosine
  have pc := pos_denFrom (2 * nb) 0
  have rc := cos_rem T nb (bd_self F hc0)
  have tc := xtm_le F (D * D) (cn * cn) (2 ^ B) 1 1 1 F.one (F.mul c c) u hq (pow2_pos B) (Nat.succ_pos 0)
    hcc hu h1 (denFrom 1 (2 * nb + 1)) (pos_denFrom (2 * nb + 1) 0) (ble_le a3.1)
  rw [F.one_mul] at tc
  have kc := round_bd F B (tmDen (D * D) (denFrom 1 (2 * nb))) (tmDen_pos (D * D) hq _ pc) u
    (cosP F (2 * nb) c) _ z1.1 hu (nest_at F D cn c hc _ pc) (ble_le a1.1)
  have bc := bd_add F (bd_mono F rc tc) kc
  -- sine
  have ps := pos_denFrom (2 * nb) 1
  have rs := sin_rem T nb (bd_self F hc0)
  have ts := xtm_le F (D * D) (cn * cn) (2 ^ B) 1 D cn c (F.mul c c) u hq (pow2_pos B) hD
    hcc hu hc (denFrom 2 (2 * nb + 1)) (pos_denFrom (2 * nb + 1) 1) (ble_le a4.1)
  have hvs : intCast F.toOrderedRing (Int.mul (Int.ofNat cn)
        (nestV (D * D) (Int.neg (Int.ofNat (cn * cn))) (denFrom 2 (2 * nb))).1) =
      F.mul (natCast F.toOrderedRing (D * tmDen (D * D) (denFrom 2 (2 * nb)))) (sinP F (2 * nb) c) := by
    rw [cast_imul, nest_at F D cn c hc _ ps, cast_mul]
    show F.mul (natCast F.toOrderedRing cn) _ = _
    rw [← hc]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing D, c, natCast F.toOrderedRing (tmDen (D * D) (denFrom 2 (2 * nb))), nest F (F.neg (F.mul c c)) (denFrom 2 (2 * nb))] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel))
  have ks := round_bd F B (D * tmDen (D * D) (denFrom 2 (2 * nb)))
    (Nat.mul_pos hD (tmDen_pos (D * D) hq _ ps)) u (sinP F (2 * nb) c) _ z1.2 hu hvs (ble_le a2.1)
  have bs := bd_add F (bd_mono F rs ts) ks
  have e2 : F.add (F.mul (natCast F.toOrderedRing 1) u) u = F.mul (natCast F.toOrderedRing 2) u :=
    (Core.RingNF.ring_eq F.toCRing [u] (E.a (E.m (E.a E.z E.o) (E.v 0)) (E.v 0)) (E.m (E.a (E.a E.z E.o) E.o) (E.v 0)) (by decide +kernel))
  have ec : F.add (F.sub (T.cos c) (cosP F (2 * nb) c)) (F.sub (cosP F (2 * nb) c) (F.mul (intCast F.toOrderedRing z1.1) u)) =
      F.sub (T.cos c) (F.mul (intCast F.toOrderedRing z1.1) u) :=
    (Core.RingNF.ring_eq F.toCRing [T.cos c, cosP F (2 * nb) c, F.mul (intCast F.toOrderedRing z1.1) u] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  have es : F.add (F.sub (T.sin c) (sinP F (2 * nb) c)) (F.sub (sinP F (2 * nb) c) (F.mul (intCast F.toOrderedRing z1.2) u)) =
      F.sub (T.sin c) (F.mul (intCast F.toOrderedRing z1.2) u) :=
    (Core.RingNF.ring_eq F.toCRing [T.sin c, sinP F (2 * nb) c, F.mul (intCast F.toOrderedRing z1.2) u] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.s (E.v 0) (E.v 2)) (by decide +kernel))
  rw [e2, ec] at bc
  rw [e2, es] at bs
  exact ⟨⟨bc, bs⟩, bd2_rl_one F B u hu z1 (ble_le a5.1) (ble_le a5.2)⟩

end Core.TrigRot


/-!
# Core.TrigTerm — L0 one knot of a trigonometric sum as an integer polynomial

A knot contributes `a(y) cos(m θ) - b(y) sin(m θ)` with integer lists `a, b`. Around a centre
`c = cn / D`, with `y = cn + ρ τ` and `θ = y / D`, the factor `cos(m θ) + i sin(m θ)` is the point
of `m c` times the point of `m ρ τ / D`. The first is a pair of integers `z` at scale `2^B`, the
second a pair of partial sums in `τ`. Multiplying everything out gives a list of integers `termL`
whose value at `τ` is, up to the factor `2^B · sT`, the contribution of the knot, with an error
bounded by the amplitudes times `2 εt + 4 εz` (`term_bd`).

The same list has a value `termV` at an integer point, computed without the list, and the sum of
its absolute coefficients has the bound of `termL_abs`.
-/

namespace Core.TrigTerm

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
open Core.Kron
open Core.TrigBase
open Core.TrigPair
open Core.TrigRot

/-! ## 4. The list of a knot, its value and its size -/

theorem map_compAff {α β : Type} {R : CRing α} {S : CRing β} {f : α → β} (hf : RHom R S f) (a d : α) :
    ∀ p, mapK f (compAff R a d p) = compAff S (f a) (f d) (mapK f p)
  | [] => rfl
  | c :: cs => by
    show mapK f (addK R [c] (addK R (scaleK R a (compAff R a d cs)) (R.zero :: scaleK R d (compAff R a d cs)))) =
      addK S [f c] (addK S (scaleK S (f a) (compAff S (f a) (f d) (mapK f cs)))
        (S.zero :: scaleK S (f d) (compAff S (f a) (f d) (mapK f cs))))
    rw [map_addK hf, map_addK hf, map_scaleK hf]
    show addK S [f c] (addK S (scaleK S (f a) (mapK f (compAff R a d cs)))
      (f R.zero :: mapK f (scaleK R d (compAff R a d cs)))) = _
    rw [hf.zero, map_scaleK hf, map_compAff hf a d cs]

/-! ## 5. Values as pairs of natural numbers

The kernel evaluates the lists at a long integer. A pair `(p, n)` stands for `p - n`
(`Core.IntRing.ofRep`); pairs are added and multiplied without any subtraction, so that no
intermediate result is ever stored through the predecessor of its absolute value. Each function
here is the pair form of a function above, and the lemma after it says so. -/

noncomputable def pAdd (x y : Nat × Nat) : Nat × Nat := (Nat.add x.1 y.1, Nat.add x.2 y.2)

noncomputable def pSub (x y : Nat × Nat) : Nat × Nat := (Nat.add x.1 y.2, Nat.add x.2 y.1)

noncomputable def pMul (x y : Nat × Nat) : Nat × Nat :=
  (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2), Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1))

/-- The product with a natural number. -/
noncomputable def pScale (c : Nat) (y : Nat × Nat) : Nat × Nat := (Nat.mul c y.1, Nat.mul c y.2)

theorem ofRep_nat (c : Nat) : ofRep (c, 0) = Int.ofNat c := subNatNat_zero c

theorem ofRep_radd (x y : Rep) : ofRep (repAdd x y) = Int.add (ofRep x) (ofRep y) :=
  ((add_ofRep (ofRep x) (ofRep y)).trans (ofRep_congr (repAdd_congr (to_of x) (to_of y)))).symm

theorem ofRep_rmul (x y : Rep) : ofRep (repMul x y) = Int.mul (ofRep x) (ofRep y) :=
  ((mul_ofRep (ofRep x) (ofRep y)).trans (ofRep_congr (repMul_congr (to_of x) (to_of y)))).symm

theorem ofRep_add (x y : Nat × Nat) : ofRep (pAdd x y) = Int.add (ofRep x) (ofRep y) := ofRep_radd x y

theorem ofRep_mul (x y : Nat × Nat) : ofRep (pMul x y) = Int.mul (ofRep x) (ofRep y) := ofRep_rmul x y

theorem ofRep_sub (x y : Nat × Nat) : ofRep (pSub x y) = Int.sub (ofRep x) (ofRep y) := by
  have h : Int.neg (ofRep y) = ofRep (repNeg y) :=
    (neg_ofRep (ofRep y)).trans (ofRep_congr (repNeg_congr (to_of y)))
  show ofRep (repAdd x (repNeg y)) = Int.add (ofRep x) (Int.neg (ofRep y))
  rw [h]
  exact ofRep_radd x (repNeg y)

theorem ofRep_scale (c : Nat) (y : Nat × Nat) : ofRep (pScale c y) = Int.mul (Int.ofNat c) (ofRep y) := by
  have e : repEq (pScale c y) (repMul (c, 0) y) :=
    (Core.RingNF.semi_eq natCSemi [c, y.1, y.2] (SE.a (SE.m (SE.v 0) (SE.v 1)) (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.n 0) (SE.v 1)))) (SE.a (SE.a (SE.m (SE.v 0) (SE.v 1)) (SE.m (SE.n 0) (SE.v 2))) (SE.m (SE.v 0) (SE.v 2))) (by decide +kernel))
  rw [ofRep_congr e, ← ofRep_nat c]
  exact ofRep_rmul (c, 0) y

/-- The value of a list at a natural number. -/
noncomputable def hornerP (x : Nat) : List Int → Nat × Nat
  | [] => (0, 0)
  | c :: cs => pAdd (toRep c) (pScale x (hornerP x cs))

theorem hornerP_eq (x : Nat) : ∀ c : List Int, ofRep (hornerP x c) = horner (Int.ofNat x) c
  | [] => ofRep_nat 0
  | c :: cs => by
    show ofRep (pAdd (toRep c) (pScale x (hornerP x cs))) =
      Int.add c (Int.mul (Int.ofNat x) (horner (Int.ofNat x) cs))
    rw [ofRep_add, ofRep_scale, hornerP_eq x cs, of_to]

end Core.TrigTerm


/-!
# Core.TrigInterval — L0 a trigonometric sum with polynomial amplitudes is nonnegative on an interval

The object is

    Ψ(θ, y) = Σ_i a_i(y) cos(m_i θ) - b_i(y) sin(m_i θ),

a finite sum over knots `m_i` (given by their gaps) with integer coefficient lists `a_i, b_i`
(`tsum`). For a centre `cn / D` and a half-width `ρ / D`, the theorem `iv_at` proves

    0 ≤ pp(D θ) + kt · r · Ψ(θ, D θ)        for every θ with |D θ - cn| ≤ ρ,

for an integer list `pp`, a natural number `kt` and any field element `r` within `er / 2^br` of
`rn / 2^br`, from one Boolean test `ivOk` on integers. `run_sound` does the same for a pure sum
on a run of intervals that follow each other. No limit, no real number and no value of a
transcendental function enters: the cosine and the sine are any pair with the laws of
`Core.TrigPair`.

How the test works. Write `D θ = cn + ρ τ` with `|τ| ≤ 1`. The points `(cos m_i c, sin m_i c)`
of the centre are integers at scale `2^B` with a proved error (`Core.TrigRot`); the factors
`cos(m_i ρ τ / D)`, `sin(m_i ρ τ / D)` are partial sums with a proved remainder
(`Core.TrigTerm`). Their combination is a polynomial `M` in `τ` with integer coefficients
(`mL`) which differs from `2^B sT 2^br (pp + kt r Ψ)` by at most `errN` (`model_err`). The
certificate consists of two integer lists `al, be` with

    M(τ) - slack = 4^sh (al(τ)² + (1 - τ²) be(τ)²) + R(τ).

The test never forms `M`: it computes the value of both sides at `τ = X = 2^wd + 1` (products
of long integers), reads the coefficients of `R` as the digits of the difference in base `X`,
and checks `errN + Σ |R_k| ≤ slack`. The digits are the coefficients because the sum of the
absolute coefficients of `R` is bounded beforehand below `2^(wd-1)` (`digitsX_eval`).
-/

namespace Core.TrigInterval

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
open Core.Kron
open Core.TrigBase
open Core.TrigPair
open Core.TrigRot
open Core.TrigTerm

/-! ## 1. The sum over the knots -/

/-- `Σ_i a_i(y) cos(m_i θ) - b_i(y) sin(m_i θ)`; an entry is `(gap, a, b)` and the index `m`
    advances by the gap. -/
noncomputable def tsum {α : Type} {F : OField α} (T : TrigPair F) (θ y : α) :
    Nat → List (Nat × List Int × List Int) → α
  | _, [] => F.zero
  | k, e :: rest =>
    F.add (F.sub
        (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) e.2.1))
          (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
        (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) e.2.2))
          (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
      (tsum T θ y (k + e.1) rest)

/-! ## 4. Reading the coefficients of a list from its value at an odd point

The lists are evaluated at `X = 2^wd + 1`. With digits `c_k + 2^(wd-1)` in base `X` the value
determines the list as soon as every `|c_k| < 2^(wd-1)`. An odd point is used, and not `2^wd`,
so that the long integers of the evaluation do not share their low binary digits. -/

/-- The point of evaluation. -/
noncomputable def xPt (wd : Nat) : Nat := 2 ^ wd + 1

/-- `2^(wd-1) (1 + X + ... + X^(n-1))`. -/
noncomputable def offX (wd : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ (wd - 1) + offX wd n * xPt wd

/-- The `n` lowest digits of `x` in base `X`, lowest first, each minus `2^(wd-1)`. -/
noncomputable def peelX (wd : Nat) : Nat → Nat → List Int
  | 0 => fun _ => []
  | n + 1 => fun x =>
    Int.sub (Int.ofNat (Nat.mod x (xPt wd))) (Int.ofNat (2 ^ (wd - 1))) :: peelX wd n (Nat.div x (xPt wd))

/-- The `n` lowest coefficients of the list with `m` small entries whose value at `X` is `v`. -/
noncomputable def digitsX (wd m n : Nat) (v : Int) : List Int :=
  peelX wd n (natOf (Int.add v (Int.ofNat (offX wd m))))

/-- The digits `c_k + 2^(wd-1)` of the first `m` entries, one above the other. -/
noncomputable def packX (wd : Nat) : Nat → List Int → Nat
  | 0 => fun _ => 0
  | m + 1 => fun c =>
    natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) + packX wd m (tailK c) * xPt wd

theorem packX_val (wd : Nat) : ∀ (m : Nat) (c : List Int), c.length ≤ m → Small wd c →
    Int.add (evalK intRing (Int.ofNat (xPt wd)) c) (Int.ofNat (offX wd m)) = Int.ofNat (packX wd m c)
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | m + 1, c, hl, hs => by
    have ih := packX_val wd m (tailK c) (len_tail_le c m hl) (small_tail wd c hs)
    have hb := bias_spec (2 ^ (wd - 1)) (headI c) (small_head wd c hs)
    rw [eval_head_tail]
    show Int.add (Int.add (headI c) (Int.mul (Int.ofNat (xPt wd)) (evalK intRing (Int.ofNat (xPt wd)) (tailK c))))
        (Int.add (Int.ofNat (2 ^ (wd - 1))) (Int.mul (Int.ofNat (offX wd m)) (Int.ofNat (xPt wd)))) =
      Int.add (Int.ofNat (natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1))))))
        (Int.mul (Int.ofNat (packX wd m (tailK c))) (Int.ofNat (xPt wd)))
    rw [← hb.1, ← ih]
    exact (Core.RingNF.ring_eq intRing [headI c, Int.ofNat (xPt wd), evalK intRing (Int.ofNat (xPt wd)) (tailK c), Int.ofNat (2 ^ (wd - 1)), Int.ofNat (offX wd m)] (E.a (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.a (E.v 3) (E.m (E.v 4) (E.v 1)))) (E.a (E.a (E.v 0) (E.v 3)) (E.m (E.a (E.v 2) (E.v 4)) (E.v 1))) (by decide +kernel))

theorem peelX_packX (wd : Nat) (hw : 1 ≤ wd) :
    ∀ (n m : Nat) (c : List Int), n ≤ m → Small wd c → peelX wd n (packX wd m c) = takePad n c
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, c, h, hs => by
    have hb := bias_spec (2 ^ (wd - 1)) (headI c) (small_head wd c hs)
    have hu : natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) < xPt wd := by
      have t := hb.2
      rw [half_double wd hw] at t
      exact Nat.lt_trans t (Nat.lt_succ_self _)
    have cmp := components (packX wd (m + 1) c) (xPt wd) (packX wd m (tailK c))
      (natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1))))) (Nat.succ_pos _) hu
      (Core.RingNF.semi_eq natCSemi [xPt wd, packX wd m (tailK c), natOf (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1))))] (SE.a (SE.m (SE.v 0) (SE.v 1)) (SE.v 2)) (SE.a (SE.v 2) (SE.m (SE.v 1) (SE.v 0))) (by decide +kernel))
    have e3 : Int.sub (Int.add (headI c) (Int.ofNat (2 ^ (wd - 1)))) (Int.ofNat (2 ^ (wd - 1))) = headI c :=
      (Core.RingNF.ring_eq intRing [headI c, Int.ofNat (2 ^ (wd - 1))] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))
    show Int.sub (Int.ofNat (packX wd (m + 1) c % xPt wd)) (Int.ofNat (2 ^ (wd - 1))) ::
        peelX wd n (packX wd (m + 1) c / xPt wd) = headI c :: takePad n (tailK c)
    rw [cmp.2, cmp.1, peelX_packX wd hw n m (tailK c) (Nat.le_of_succ_le_succ h) (small_tail wd c hs), ← hb.1,
      e3]

/-- The digits of the value of a small list are its entries. -/
theorem digitsX_eval (wd : Nat) (hw : 1 ≤ wd) (m n : Nat) (c : List Int) (hl : c.length ≤ m) (hn : n ≤ m)
    (hs : Small wd c) : digitsX wd m n (evalK intRing (Int.ofNat (xPt wd)) c) = takePad n c := by
  show peelX wd n (natOf (Int.add (evalK intRing (Int.ofNat (xPt wd)) c) (Int.ofNat (offX wd m)))) =
    takePad n c
  rw [packX_val wd m c hl hs]
  exact peelX_packX wd hw n m c hn hs

theorem natOf_sub (a b : Nat) : natOf (Int.subNatNat a b) = a - b :=
  Or.elim (subNatNat_cases a b)
    (fun ⟨k, hp, hv⟩ => by
      rw [hv, hp, Nat.add_comm, subTail]
      rfl)
    (fun ⟨k, hq, hv⟩ => by
      have hle : a ≤ b := by
        rw [hq]
        exact Nat.le_trans (Nat.le_add_right a k) (Nat.le_add_right _ 1)
      rw [hv, sub_eq_zero_of_le_w hle]
      rfl)

/-- The digits of a value given as a pair `(p, n)` standing for `p - n`. -/
noncomputable def digitsP (wd m n : Nat) (v : Nat × Nat) : List Int :=
  peelX wd n (Nat.sub (Nat.add v.1 (offX wd m)) v.2)

theorem digitsP_eq (wd m n : Nat) (v : Nat × Nat) : digitsP wd m n v = digitsX wd m n (ofRep v) := by
  have e : Int.add (ofRep v) (Int.ofNat (offX wd m)) = Int.subNatNat (v.1 + offX wd m) v.2 := by
    rw [← ofRep_nat (offX wd m), ← ofRep_add]
    exact ofRep_congr (show repEq (pAdd v (offX wd m, 0)) (v.1 + offX wd m, v.2) from
      (Core.RingNF.semi_eq natCSemi [v.1, v.2, offX wd m] (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.v 1)) (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.n 0))) (by decide +kernel)))
  show peelX wd n (v.1 + offX wd m - v.2) = peelX wd n (natOf (Int.add (ofRep v) (Int.ofNat (offX wd m))))
  rw [e, natOf_sub]

/-! ## 7. Soundness of the test -/

theorem four_nonneg {α : Type} (F : OField α) {a b c d : α} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (hc : F.le F.zero c) (hd : F.le F.zero d) : F.le F.zero (F.add (F.add a b) (F.add c d)) := by
  have t := add_le_add F.toOrderedRing (add_le_add F.toOrderedRing ha hb) (add_le_add F.toOrderedRing hc hd)
  rw [F.zero_add, F.zero_add] at t
  exact t

/-! ## 8. A pure sum on a run of intervals -/

theorem nil_of_len : ∀ l : List Int, Nat.beq (lenL l) 0 = true → l = []
  | [], _ => rfl
  | _ :: _, h => Bool.noConfusion h

end Core.TrigInterval


/-!
# Core.TrigFourier — L0 the cosine integral of a piecewise polynomial as a sum over its knots

For a polynomial `P` of degree at most 7 and a frequency `θ`, eight integrations by parts give a
primitive of `θ^8 P(y) cos(θ y)`:

    Φ(y) = A(y) cos(θ y) + B(y) sin(θ y),
    A = θ^6 P⁽¹⁾ - θ^4 P⁽³⁾ + θ^2 P⁽⁵⁾ - P⁽⁷⁾,   B = θ^7 P - θ^5 P⁽²⁾ + θ^3 P⁽⁴⁾ - θ P⁽⁶⁾

(`fourierCosPrim`). The derivative of `A cos(θ y) + B sin(θ y)` is
`(A⁽¹⁾ + θ B) cos(θ y) + (B⁽¹⁾ - θ A) sin(θ y)`; `deriv_fourierCosPrim` proves
`A⁽¹⁾ + θ B = θ^8 P` and `B⁽¹⁾ = θ A` for the formal derivatives. This is an identity of
polynomials; no limit enters. The integral over an interval is the difference of the primitive
at the end points divided by `θ^8` (`fourierCosIntegral`).

For pieces with integer coefficients on consecutive intervals with integer end points, the sum
of these differences (`fint`) is regrouped by knot: every knot `m` contributes
`a(θ) cos(m θ) - b(θ) sin(m θ)` with integer lists `a, b` made of the jumps of the derivatives
at the knot (`tabFrom`, `fint_eq_tsum`). The result is a sum `Core.TrigInterval.tsum`.
`tsum_hom` rewrites such a sum with the amplitudes taken at `D θ`.
-/

namespace Core.TrigFourier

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
open Core.Kron
open Core.TrigBase
open Core.TrigPair
open Core.TrigRot
open Core.TrigTerm
open Core.TrigInterval

/-! ## 4. The sum over the pieces, by knot -/

noncomputable def subL (a b : List Int) : List Int := addK intRing a (negK intRing b)

end Core.TrigFourier


/-!
# Core.TrigCircle — L0 a trigonometric sum with polynomial amplitudes is nonnegative on a half-line

For a table of knots as in `Core.TrigInterval` and a natural number `θ0`, `circle_sound` proves

    0 ≤ Σ_i a_i(θ) cos(m_i θ) - b_i(θ) sin(m_i θ)        for every θ ≥ θ0

from one Boolean test on integers. With `θ = θ0 + t`, `t ≥ 0`, the amplitudes are polynomials in
`t` (`shTab`), and the sum is `Σ_j t^j K_j(θ)`, where `K_j(θ) = Re p_j(z)` at the point
`z = (cos θ, sin θ)` of the unit circle, for the polynomial `p_j` whose coefficient of `z^(m_i)`
is the pair of the `j`-th coefficients of the two amplitudes of the knot `m_i` (`colR`, `colI`,
`hsum_col`). It suffices that every `K_j` is nonnegative on the circle.

The certificate of one column is a polynomial `h` with pairs of integers as coefficients and two
natural numbers `sh, c` with

    4^sh (p(z) + conj p(z)) = |h(z)|² + c + R(z),      |R(z)| ≤ c        on the circle.

After multiplication with `z^N` this is an identity between polynomials in `z` of degree `2 N`
(`qRe`, `qIm` are the two coordinates of `z^N R`). The test computes both sides at the integer
`X = 2^wd + 1`, reads the coefficients of `z^N R` as digits and adds their absolute values
(`colOk`, `col_sound`).
-/

namespace Core.TrigCircle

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
open Core.Kron
open Core.TrigBase
open Core.TrigPair
open Core.TrigRot
open Core.TrigTerm
open Core.TrigInterval
open Core.TrigFourier

/-! ## 1. Reversed lists -/

/-- `Σ f(t_i) z^(n-1-i)` for a list of `n` entries. -/
noncomputable def dscF {β : Type} (S : CRing β) (f : Int → β) (z : β) : List Int → β
  | [] => S.zero
  | a :: as => S.add (dscF S f z as) (S.mul (pw S z as.length) (f a))

theorem eval_rev {β : Type} (S : CRing β) (f : Int → β) (z : β) : ∀ (t acc : List Int),
    evalK S z (mapK f (revI t acc)) =
      S.add (dscF S f z t) (S.mul (pw S z t.length) (evalK S z (mapK f acc)))
  | [], acc => (Core.RingNF.ring_eq S [evalK S z (mapK f acc)] (E.v 0) (E.a E.z (E.m E.o (E.v 0))) (by decide +kernel))
  | a :: as, acc => by
    show evalK S z (mapK f (revI as (a :: acc))) =
      S.add (S.add (dscF S f z as) (S.mul (pw S z as.length) (f a)))
        (S.mul (S.mul z (pw S z as.length)) (evalK S z (mapK f acc)))
    rw [eval_rev S f z as (a :: acc)]
    exact (Core.RingNF.ring_eq S [dscF S f z as, pw S z as.length, f a, z, evalK S z (mapK f acc)] (E.a (E.v 0) (E.m (E.v 1) (E.a (E.v 2) (E.m (E.v 3) (E.v 4))))) (E.a (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.m (E.v 3) (E.v 1)) (E.v 4))) (by decide +kernel))

theorem dsc_inv {β : Type} (S : CRing β) (f : Int → β) (z w : β) (h : S.mul z w = S.one) :
    ∀ t : List Int, S.mul (dscF S f z t) (pw S w t.length) = S.mul w (evalK S w (mapK f t))
  | [] => (Core.RingNF.ring_eq S [w] (E.m E.z E.o) (E.m (E.v 0) E.z) (by decide +kernel))
  | a :: as => by
    have ih := dsc_inv S f z w h as
    have h1 : S.mul (pw S z as.length) (pw S w as.length) = S.one := by
      rw [← pw_mul, h, pw_one]
    have e1 : S.mul (S.add (dscF S f z as) (S.mul (pw S z as.length) (f a))) (S.mul w (pw S w as.length)) =
        S.add (S.mul w (S.mul (dscF S f z as) (pw S w as.length)))
          (S.mul (S.mul (pw S z as.length) (pw S w as.length)) (S.mul (f a) w)) :=
      (Core.RingNF.ring_eq S [dscF S f z as, pw S z as.length, f a, w, pw S w as.length] (E.m (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.v 4))) (E.a (E.m (E.v 3) (E.m (E.v 0) (E.v 4))) (E.m (E.m (E.v 1) (E.v 4)) (E.m (E.v 2) (E.v 3)))) (by decide +kernel))
    show S.mul (S.add (dscF S f z as) (S.mul (pw S z as.length) (f a))) (S.mul w (pw S w as.length)) =
      S.mul w (S.add (f a) (S.mul w (evalK S w (mapK f as))))
    rw [e1, ih, h1]
    exact (Core.RingNF.ring_eq S [w, evalK S w (mapK f as), f a] (E.a (E.m (E.v 0) (E.m (E.v 0) (E.v 1))) (E.m E.o (E.m (E.v 2) (E.v 0)))) (E.m (E.v 0) (E.a (E.v 2) (E.m (E.v 0) (E.v 1)))) (by decide +kernel))

/-- For a list of `N + 1` entries and `z w = 1`, the reversed list has the value `z^N t(w)` at
    `z`. -/
theorem rev_eval {β : Type} (S : CRing β) (f : Int → β) (z w : β) (h : S.mul z w = S.one) (N : Nat)
    (t : List Int) (hl : t.length = N + 1) :
    evalK S z (mapK f (revI t [])) = S.mul (pw S z N) (evalK S w (mapK f t)) := by
  have h1 : S.mul (S.mul z (pw S z N)) (S.mul w (pw S w N)) = S.one := by
    show S.mul (pw S z (N + 1)) (pw S w (N + 1)) = S.one
    rw [← pw_mul, h, pw_one]
  have d0 := dsc_inv S f z w h t
  rw [hl] at d0
  have d : S.mul (dscF S f z t) (S.mul w (pw S w N)) = S.mul w (evalK S w (mapK f t)) := d0
  have s : dscF S f z t = S.mul (pw S z N) (evalK S w (mapK f t)) := by
    have a0 : S.mul (S.mul (dscF S f z t) (S.mul w (pw S w N))) (S.mul z (pw S z N)) =
        S.mul (dscF S f z t) (S.mul (S.mul z (pw S z N)) (S.mul w (pw S w N))) :=
      (Core.RingNF.ring_eq S [dscF S f z t, w, pw S w N, z, pw S z N] (E.m (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.v 4))) (E.m (E.v 0) (E.m (E.m (E.v 3) (E.v 4)) (E.m (E.v 1) (E.v 2)))) (by decide +kernel))
    have a1 : dscF S f z t = S.mul (S.mul (dscF S f z t) (S.mul w (pw S w N))) (S.mul z (pw S z N)) := by
      rw [a0, h1, S.mul_one]
    have a2 : S.mul (S.mul w (evalK S w (mapK f t))) (S.mul z (pw S z N)) =
        S.mul (S.mul z w) (S.mul (pw S z N) (evalK S w (mapK f t))) :=
      (Core.RingNF.ring_eq S [w, evalK S w (mapK f t), z, pw S z N] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.m (E.v 2) (E.v 0)) (E.m (E.v 3) (E.v 1))) (by decide +kernel))
    rw [a1, d, a2, h, S.one_mul]
  rw [eval_rev S f z t [], s]
  exact (Core.RingNF.ring_eq S [pw S z N, evalK S w (mapK f t), pw S z t.length] (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) E.z)) (E.m (E.v 0) (E.v 1)) (by decide +kernel))

/-! ## 2. Integer lists at a point of the ring of pairs -/

/-- The image of an integer among the pairs. -/
noncomputable def lift {α : Type} (F : OField α) (c : Int) : α × α := (intCast F.toOrderedRing c, F.zero)

theorem liftHom {α : Type} (F : OField α) : RHom intRing (cx F.toCRing) (lift F) where
  zero := rfl
  one := pair_eq (F.zero_add F.one) rfl
  add := fun a b => pair_eq (cast_iadd F.toOrderedRing a b) (F.zero_add F.zero).symm
  mul := fun a b => pair_eq
    ((cast_imul F.toOrderedRing a b).trans
      (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing a, intCast F.toOrderedRing b] (E.m (E.v 0) (E.v 1)) (E.s (E.m (E.v 0) (E.v 1)) (E.m E.z E.z)) (by decide +kernel)))
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing a, intCast F.toOrderedRing b] E.z (E.a (E.m (E.v 0) E.z) (E.m E.z (E.v 1))) (by decide +kernel))
  neg := fun a => pair_eq (cast_ineg F.toOrderedRing a) (neg_zero F.toCRing).symm

/-- The pair `(0, 1)`. -/
noncomputable def iu {α : Type} (F : OField α) : α × α := (F.zero, F.one)

theorem iu_sq {α : Type} (F : OField α) :
    (cx F.toCRing).mul (iu F) (iu F) = (cx F.toCRing).neg (cx F.toCRing).one :=
  pair_eq (Core.RingNF.ring_eq F.toCRing [F.zero] (E.s (E.m E.z E.z) (E.m E.o E.o)) (E.g E.o) (by decide +kernel)) (Core.RingNF.ring_eq F.toCRing [F.zero] (E.a (E.m E.z E.o) (E.m E.o E.z)) (E.g E.z) (by decide +kernel))

theorem conj_lift {α : Type} (F : OField α) : ∀ a : List Int,
    mapK (conj F.toCRing) (mapK (lift F) a) = mapK (lift F) a
  | [] => rfl
  | c :: cs => by
    show conj F.toCRing (lift F c) :: mapK (conj F.toCRing) (mapK (lift F) cs) =
      lift F c :: mapK (lift F) cs
    rw [conj_lift F cs]
    exact congrArg (· :: mapK (lift F) cs) (pair_eq rfl (neg_zero F.toCRing))

/-- The mirror image of the value of an integer list is its value at the mirror image. -/
theorem conj_eval {α : Type} (F : OField α) (z : α × α) (a : List Int) :
    conj F.toCRing (evalK (cx F.toCRing) z (mapK (lift F) a)) =
      evalK (cx F.toCRing) (conj F.toCRing z) (mapK (lift F) a) := by
  have h := eval_mapK (conj_hom F.toCRing) z (mapK (lift F) a)
  rw [conj_lift] at h
  exact h.symm

theorem conj_val {α : Type} (F : OField α) (z : α × α) (a b : List Int) :
    conj F.toCRing ((cx F.toCRing).add (evalK (cx F.toCRing) z (mapK (lift F) a))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) z (mapK (lift F) b)))) =
      (cx F.toCRing).sub (evalK (cx F.toCRing) (conj F.toCRing z) (mapK (lift F) a))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (conj F.toCRing z) (mapK (lift F) b))) := by
  have ci : conj F.toCRing (iu F) = (cx F.toCRing).neg (iu F) := pair_eq (neg_zero F.toCRing).symm rfl
  rw [(conj_hom F.toCRing).add, (conj_hom F.toCRing).mul, conj_eval, conj_eval, ci]
  exact (Core.RingNF.ring_eq (cx F.toCRing) [evalK (cx F.toCRing) (conj F.toCRing z) (mapK (lift F) a), iu F, evalK (cx F.toCRing) (conj F.toCRing z) (mapK (lift F) b)] (E.a (E.v 0) (E.m (E.g (E.v 1)) (E.v 2))) (E.s (E.v 0) (E.m (E.v 1) (E.v 2))) (by decide +kernel))

theorem evC_add {α : Type} (F : OField α) (z : α × α) (a b : List Int) :
    evalK (cx F.toCRing) z (mapK (lift F) (addK intRing a b)) =
      (cx F.toCRing).add (evalK (cx F.toCRing) z (mapK (lift F) a)) (evalK (cx F.toCRing) z (mapK (lift F) b)) := by
  rw [map_addK (liftHom F), eval_addK]

theorem evC_mul {α : Type} (F : OField α) (z : α × α) (a b : List Int) :
    evalK (cx F.toCRing) z (mapK (lift F) (mulK intRing a b)) =
      (cx F.toCRing).mul (evalK (cx F.toCRing) z (mapK (lift F) a)) (evalK (cx F.toCRing) z (mapK (lift F) b)) := by
  rw [map_mulK (liftHom F), eval_mulK]

theorem evC_scale {α : Type} (F : OField α) (z : α × α) (k : Nat) (a : List Int) :
    evalK (cx F.toCRing) z (mapK (lift F) (scaleK intRing (Int.ofNat k) a)) =
      (cx F.toCRing).mul (natCast F.toOrderedRing k, F.zero) (evalK (cx F.toCRing) z (mapK (lift F) a)) := by
  rw [map_scaleK (liftHom F), eval_scaleK]
  rfl

theorem evC_sub {α : Type} (F : OField α) (z : α × α) (a b : List Int) :
    evalK (cx F.toCRing) z (mapK (lift F) (subL a b)) =
      (cx F.toCRing).sub (evalK (cx F.toCRing) z (mapK (lift F) a)) (evalK (cx F.toCRing) z (mapK (lift F) b)) := by
  show evalK (cx F.toCRing) z (mapK (lift F) (addK intRing a (negK intRing b))) =
    (cx F.toCRing).add (evalK (cx F.toCRing) z (mapK (lift F) a))
      ((cx F.toCRing).neg (evalK (cx F.toCRing) z (mapK (lift F) b)))
  rw [map_addK (liftHom F), map_negK (liftHom F), eval_addK, eval_negK]

/-- `n` zeros before the list: the product with the `n`-th power of the variable. -/
noncomputable def shZ : Nat → List Int → List Int
  | 0, a => a
  | n + 1, a => Int.ofNat 0 :: shZ n a

theorem evC_shZ {α : Type} (F : OField α) (z : α × α) : ∀ (n : Nat) (a : List Int),
    evalK (cx F.toCRing) z (mapK (lift F) (shZ n a)) =
      (cx F.toCRing).mul (pw (cx F.toCRing) z n) (evalK (cx F.toCRing) z (mapK (lift F) a))
  | 0, _ => ((cx F.toCRing).one_mul _).symm
  | n + 1, a => by
    show (cx F.toCRing).add (cx F.toCRing).zero
        ((cx F.toCRing).mul z (evalK (cx F.toCRing) z (mapK (lift F) (shZ n a)))) =
      (cx F.toCRing).mul ((cx F.toCRing).mul z (pw (cx F.toCRing) z n))
        (evalK (cx F.toCRing) z (mapK (lift F) a))
    rw [evC_shZ F z n a]
    exact (Core.RingNF.ring_eq (cx F.toCRing) [z, pw (cx F.toCRing) z n, evalK (cx F.toCRing) z (mapK (lift F) a)] (E.a E.z (E.m (E.v 0) (E.m (E.v 1) (E.v 2)))) (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (by decide +kernel))

theorem ev_const {α : Type} (F : OField α) (z : α × α) (c : Nat) :
    evalK (cx F.toCRing) z (mapK (lift F) [Int.ofNat c]) = (natCast F.toOrderedRing c, F.zero) :=
  pair_eq (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing c, z.1, z.2] (E.a (E.v 0) (E.s (E.m (E.v 1) E.z) (E.m (E.v 2) E.z))) (E.v 0) (by decide +kernel))
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing c, z.1, z.2] (E.a E.z (E.a (E.m (E.v 1) E.z) (E.m (E.v 2) E.z))) E.z (by decide +kernel))

/-- The product of an integer with a pair bounded by one. -/
theorem bd2_lift {α : Type} (F : OField α) (c : Int) {u : α × α} (hu : Bd2 F F.one u) :
    Bd2 F (natCast F.toOrderedRing (absI c)) ((cx F.toCRing).mul (lift F c) u) := by
  have e1 : ((cx F.toCRing).mul (lift F c) u).1 = F.mul (intCast F.toOrderedRing c) u.1 :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing c, u.1, u.2] (E.s (E.m (E.v 0) (E.v 1)) (E.m E.z (E.v 2))) (E.m (E.v 0) (E.v 1)) (by decide +kernel))
  have e2 : ((cx F.toCRing).mul (lift F c) u).2 = F.mul (intCast F.toOrderedRing c) u.2 :=
    (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing c, u.1, u.2] (E.a (E.m (E.v 0) (E.v 2)) (E.m E.z (E.v 1))) (E.m (E.v 0) (E.v 2)) (by decide +kernel))
  have b1 := bd_mul F (bd_intCast F c) hu.1
  have b2 := bd_mul F (bd_intCast F c) hu.2
  rw [F.mul_one] at b1 b2
  exact ⟨by rw [e1]; exact b1, by rw [e2]; exact b2⟩

/-- The value of an integer list at a point of the circle, times a point of the circle, has both
    coordinates bounded by the sum of the absolute coefficients. -/
theorem bd2_evalE {α : Type} {F : OField α} (T : TrigPair F) (θ : α) : ∀ (a : List Int) (φ : α),
    Bd2 F (natCast F.toOrderedRing (absSum a))
      ((cx F.toCRing).mul (E T φ) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) a)))
  | [], φ => by
    have e : (cx F.toCRing).mul (E T φ) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) [])) =
        (cx F.toCRing).zero := (cx F.toCRing).mul_zero (E T φ)
    rw [e]
    exact ⟨bd_zero F (F.le_refl _), bd_zero F (F.le_refl _)⟩
  | c :: cs, φ => by
    have ih := bd2_evalE T θ cs (F.add φ θ)
    have e : (cx F.toCRing).mul (E T φ) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (c :: cs))) =
        (cx F.toCRing).add ((cx F.toCRing).mul (lift F c) (E T φ))
          ((cx F.toCRing).mul (E T (F.add φ θ)) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) cs))) := by
      rw [E_add]
      exact (Core.RingNF.ring_eq (cx F.toCRing) [E T φ, lift F c, E T θ, evalK (cx F.toCRing) (E T θ) (mapK (lift F) cs)] (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 2) (E.v 3)))) (E.a (E.m (E.v 1) (E.v 0)) (E.m (E.m (E.v 0) (E.v 2)) (E.v 3))) (by decide +kernel))
    rw [e]
    show Bd2 F (natCast F.toOrderedRing (absI c + absSum cs)) _
    rw [cast_add]
    exact bd2_add F (bd2_lift F c (bd2_E T φ)) ih

/-! ## 3. The certificate of one column -/

/-- The first coordinates of the coefficients of `z^N R`. -/
noncomputable def qRe (N sh c : Nat) (pr hr hi : List Int) : List Int :=
  subL (subL (scaleK intRing (Int.ofNat (2 ^ (2 * sh))) (addK intRing (shZ N pr) (revI pr [])))
      (addK intRing (mulK intRing hr (revI hr [])) (mulK intRing hi (revI hi []))))
    (shZ N [Int.ofNat c])

/-- The second coordinates of the coefficients of `z^N R`. -/
noncomputable def qIm (N sh : Nat) (pi hr hi : List Int) : List Int :=
  subL (scaleK intRing (Int.ofNat (2 ^ (2 * sh))) (subL (shZ N pi) (revI pi [])))
    (subL (mulK intRing hi (revI hr [])) (mulK intRing hr (revI hi [])))

/-- The value of `qRe` at the natural number `x`, as a pair. -/
noncomputable def vRe (N sh c x : Nat) (pr hr hi : List Int) : Nat × Nat :=
  pSub (pSub (pScale (2 ^ (2 * sh)) (pAdd (hornerP x (shZ N pr)) (hornerP x (revI pr []))))
      (pAdd (pMul (hornerP x hr) (hornerP x (revI hr []))) (pMul (hornerP x hi) (hornerP x (revI hi [])))))
    (hornerP x (shZ N [Int.ofNat c]))

/-- The value of `qIm` at the natural number `x`, as a pair. -/
noncomputable def vIm (N sh x : Nat) (pi hr hi : List Int) : Nat × Nat :=
  pSub (pScale (2 ^ (2 * sh)) (pSub (hornerP x (shZ N pi)) (hornerP x (revI pi []))))
    (pSub (pMul (hornerP x hi) (hornerP x (revI hr []))) (pMul (hornerP x hr) (hornerP x (revI hi []))))

theorem hP (x : Nat) (a : List Int) : ofRep (hornerP x a) = evalK intRing (Int.ofNat x) a :=
  (hornerP_eq x a).trans (horner_eq (Int.ofNat x) a)

theorem vRe_eq (N sh c x : Nat) (pr hr hi : List Int) :
    ofRep (vRe N sh c x pr hr hi) = evalK intRing (Int.ofNat x) (qRe N sh c pr hr hi) := by
  show ofRep (pSub (pSub (pScale (2 ^ (2 * sh)) (pAdd (hornerP x (shZ N pr)) (hornerP x (revI pr []))))
        (pAdd (pMul (hornerP x hr) (hornerP x (revI hr []))) (pMul (hornerP x hi) (hornerP x (revI hi [])))))
      (hornerP x (shZ N [Int.ofNat c]))) =
    evalK intRing (Int.ofNat x) (addK intRing (addK intRing
        (scaleK intRing (Int.ofNat (2 ^ (2 * sh))) (addK intRing (shZ N pr) (revI pr [])))
        (negK intRing (addK intRing (mulK intRing hr (revI hr [])) (mulK intRing hi (revI hi [])))))
      (negK intRing (shZ N [Int.ofNat c])))
  rw [ofRep_sub, ofRep_sub, ofRep_scale, ofRep_add, ofRep_add, ofRep_mul, ofRep_mul, hP, hP, hP, hP, hP, hP, hP,
    eval_addK, eval_addK, eval_negK, eval_negK, eval_scaleK, eval_addK, eval_addK, eval_mulK, eval_mulK]
  rfl

theorem vIm_eq (N sh x : Nat) (pi hr hi : List Int) :
    ofRep (vIm N sh x pi hr hi) = evalK intRing (Int.ofNat x) (qIm N sh pi hr hi) := by
  show ofRep (pSub (pScale (2 ^ (2 * sh)) (pSub (hornerP x (shZ N pi)) (hornerP x (revI pi []))))
      (pSub (pMul (hornerP x hi) (hornerP x (revI hr []))) (pMul (hornerP x hr) (hornerP x (revI hi []))))) =
    evalK intRing (Int.ofNat x) (addK intRing
      (scaleK intRing (Int.ofNat (2 ^ (2 * sh))) (addK intRing (shZ N pi) (negK intRing (revI pi []))))
      (negK intRing (addK intRing (mulK intRing hi (revI hr [])) (negK intRing (mulK intRing hr (revI hi []))))))
  rw [ofRep_sub, ofRep_scale, ofRep_sub, ofRep_sub, ofRep_mul, ofRep_mul, hP, hP, hP, hP, hP, hP,
    eval_addK, eval_negK, eval_scaleK, eval_addK, eval_addK, eval_negK, eval_negK, eval_mulK, eval_mulK]
  rfl

theorem len_shZ : ∀ (n : Nat) (a : List Int), (shZ n a).length = a.length + n
  | 0, _ => rfl
  | n + 1, a => congrArg (· + 1) (len_shZ n a)

theorem absSum_shZ : ∀ (n : Nat) (a : List Int), absSum (shZ n a) = absSum a
  | 0, _ => rfl
  | n + 1, a => (Nat.zero_add _).trans (absSum_shZ n a)

theorem absSum_revI : ∀ (t acc : List Int), absSum (revI t acc) = absSum t + absSum acc
  | [], acc => (Nat.zero_add _).symm
  | a :: as, acc => (absSum_revI as (a :: acc)).trans
      (Core.RingNF.semi_eq natCSemi [absSum as, absI a, absSum acc] (SE.a (SE.v 0) (SE.a (SE.v 1) (SE.v 2))) (SE.a (SE.a (SE.v 1) (SE.v 0)) (SE.v 2)) (by decide +kernel))

theorem absSum_subL (a b : List Int) : absSum (subL a b) ≤ absSum a + absSum b := by
  have t := absSum_addK a (negK intRing b)
  rw [absSum_negK] at t
  exact t

theorem len_subL (n : Nat) (a b : List Int) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (subL a b).length ≤ n :=
  len_addK_le intRing n a (negK intRing b) ha (by
    rw [len_negK]
    exact hb)

theorem len_prod (N : Nat) (a b : List Int) (la : a.length = N + 1) (lb : b.length = N + 1) :
    (mulK intRing a (revI b [])).length ≤ N + 1 + N := by
  have t := len_mulK_sharp a (revI b [])
  rw [len_revI, la, lb] at t
  exact t

theorem len_rev (N : Nat) (a : List Int) (la : a.length = N + 1) : (revI a []).length ≤ N + 1 + N := by
  rw [len_revI, la]
  exact Nat.le_add_right (N + 1) N

theorem len_sh (N : Nat) (a : List Int) (la : a.length = N + 1) : (shZ N a).length ≤ N + 1 + N := by
  rw [len_shZ, la]
  exact Nat.le_refl _

theorem qRe_len (N sh c : Nat) (pr hr hi : List Int) (lp : pr.length = N + 1) (lr : hr.length = N + 1)
    (li : hi.length = N + 1) : (qRe N sh c pr hr hi).length ≤ N + 1 + N := by
  have s3 : (shZ N [Int.ofNat c]).length ≤ N + 1 + N := by
    rw [len_shZ]
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 N)) (Nat.le_add_right (N + 1) N)
  unfold qRe
  exact len_subL _ _ _ (len_subL _ _ _
    (by
      rw [len_scaleK]
      exact len_addK_le intRing _ _ _ (len_sh N pr lp) (len_rev N pr lp))
    (len_addK_le intRing _ _ _ (len_prod N hr hr lr lr) (len_prod N hi hi li li))) s3

theorem qIm_len (N sh : Nat) (pi hr hi : List Int) (lq : pi.length = N + 1) (lr : hr.length = N + 1)
    (li : hi.length = N + 1) : (qIm N sh pi hr hi).length ≤ N + 1 + N := by
  unfold qIm
  exact len_subL _ _ _
    (by
      rw [len_scaleK]
      exact len_subL _ _ _ (len_sh N pi lq) (len_rev N pi lq))
    (len_subL _ _ _ (len_prod N hi hr li lr) (len_prod N hr hi lr li))

/-- A bound for the sum of the absolute entries of `qRe`. -/
noncomputable def bRe (sh c : Nat) (pr hr hi : List Int) : Nat :=
  2 ^ (2 * sh) * (absSum pr + absSum pr) + (absSum hr * absSum hr + absSum hi * absSum hi) + c

/-- A bound for the sum of the absolute entries of `qIm`. -/
noncomputable def bIm (sh : Nat) (pi hr hi : List Int) : Nat :=
  2 ^ (2 * sh) * (absSum pi + absSum pi) + (absSum hi * absSum hr + absSum hr * absSum hi)

theorem qRe_abs (N sh c : Nat) (pr hr hi : List Int) : absSum (qRe N sh c pr hr hi) ≤ bRe sh c pr hr hi := by
  have rp : absSum (revI pr []) = absSum pr := absSum_revI pr []
  have rr : absSum (revI hr []) = absSum hr := absSum_revI hr []
  have ri : absSum (revI hi []) = absSum hi := absSum_revI hi []
  have tA : absSum (scaleK intRing (Int.ofNat (2 ^ (2 * sh))) (addK intRing (shZ N pr) (revI pr []))) ≤
      2 ^ (2 * sh) * (absSum pr + absSum pr) := by
    have u := absSum_addK (shZ N pr) (revI pr [])
    rw [absSum_shZ, rp] at u
    exact Nat.le_trans (absSum_scaleK _ _) (Nat.mul_le_mul_left _ u)
  have tB : absSum (addK intRing (mulK intRing hr (revI hr [])) (mulK intRing hi (revI hi []))) ≤
      absSum hr * absSum hr + absSum hi * absSum hi := by
    have u1 := absSum_mulK hr (revI hr [])
    have u2 := absSum_mulK hi (revI hi [])
    rw [rr] at u1
    rw [ri] at u2
    exact Nat.le_trans (absSum_addK _ _) (Nat.add_le_add u1 u2)
  have tC : absSum (shZ N [Int.ofNat c]) = c := absSum_shZ N [Int.ofNat c]
  unfold qRe bRe
  exact Nat.le_trans (absSum_subL _ _)
    (Nat.add_le_add (Nat.le_trans (absSum_subL _ _) (Nat.add_le_add tA tB)) (Nat.le_of_eq tC))

theorem qIm_abs (N sh : Nat) (pi hr hi : List Int) : absSum (qIm N sh pi hr hi) ≤ bIm sh pi hr hi := by
  have rp : absSum (revI pi []) = absSum pi := absSum_revI pi []
  have rr : absSum (revI hr []) = absSum hr := absSum_revI hr []
  have ri : absSum (revI hi []) = absSum hi := absSum_revI hi []
  have tA : absSum (scaleK intRing (Int.ofNat (2 ^ (2 * sh))) (subL (shZ N pi) (revI pi []))) ≤
      2 ^ (2 * sh) * (absSum pi + absSum pi) := by
    have u := absSum_subL (shZ N pi) (revI pi [])
    rw [absSum_shZ, rp] at u
    exact Nat.le_trans (absSum_scaleK _ _) (Nat.mul_le_mul_left _ u)
  have tB : absSum (subL (mulK intRing hi (revI hr [])) (mulK intRing hr (revI hi []))) ≤
      absSum hi * absSum hr + absSum hr * absSum hi := by
    have u1 := absSum_mulK hi (revI hr [])
    have u2 := absSum_mulK hr (revI hi [])
    rw [rr] at u1
    rw [ri] at u2
    exact Nat.le_trans (absSum_subL _ _) (Nat.add_le_add u1 u2)
  unfold qIm bIm
  exact Nat.le_trans (absSum_subL _ _) (Nat.add_le_add tA tB)

theorem qRe_eval {α : Type} (F : OField α) (z w : α × α)
    (hzw : (cx F.toCRing).mul z w = (cx F.toCRing).one) (N sh c : Nat) (pr hr hi : List Int)
    (lp : pr.length = N + 1) (lr : hr.length = N + 1) (li : hi.length = N + 1) :
    evalK (cx F.toCRing) z (mapK (lift F) (qRe N sh c pr hr hi)) =
      (cx F.toCRing).sub ((cx F.toCRing).sub
          ((cx F.toCRing).mul (natCast F.toOrderedRing (2 ^ (2 * sh)), F.zero)
            ((cx F.toCRing).add
              ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) z (mapK (lift F) pr)))
              ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) w (mapK (lift F) pr)))))
          ((cx F.toCRing).add
            ((cx F.toCRing).mul (evalK (cx F.toCRing) z (mapK (lift F) hr))
              ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) w (mapK (lift F) hr))))
            ((cx F.toCRing).mul (evalK (cx F.toCRing) z (mapK (lift F) hi))
              ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) w (mapK (lift F) hi))))))
        ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (natCast F.toOrderedRing c, F.zero)) := by
  unfold qRe
  rw [evC_sub, evC_sub, evC_scale, evC_add, evC_add, evC_mul, evC_mul, evC_shZ, evC_shZ, ev_const,
    rev_eval (cx F.toCRing) (lift F) z w hzw N pr lp, rev_eval (cx F.toCRing) (lift F) z w hzw N hr lr,
    rev_eval (cx F.toCRing) (lift F) z w hzw N hi li]

theorem qIm_eval {α : Type} (F : OField α) (z w : α × α)
    (hzw : (cx F.toCRing).mul z w = (cx F.toCRing).one) (N sh : Nat) (pi hr hi : List Int)
    (lq : pi.length = N + 1) (lr : hr.length = N + 1) (li : hi.length = N + 1) :
    evalK (cx F.toCRing) z (mapK (lift F) (qIm N sh pi hr hi)) =
      (cx F.toCRing).sub
        ((cx F.toCRing).mul (natCast F.toOrderedRing (2 ^ (2 * sh)), F.zero)
          ((cx F.toCRing).sub
            ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) z (mapK (lift F) pi)))
            ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) w (mapK (lift F) pi)))))
        ((cx F.toCRing).sub
          ((cx F.toCRing).mul (evalK (cx F.toCRing) z (mapK (lift F) hi))
            ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) w (mapK (lift F) hr))))
          ((cx F.toCRing).mul (evalK (cx F.toCRing) z (mapK (lift F) hr))
            ((cx F.toCRing).mul (pw (cx F.toCRing) z N) (evalK (cx F.toCRing) w (mapK (lift F) hi))))) := by
  unfold qIm
  rw [evC_sub, evC_scale, evC_sub, evC_sub, evC_mul, evC_mul, evC_shZ,
    rev_eval (cx F.toCRing) (lift F) z w hzw N pi lq, rev_eval (cx F.toCRing) (lift F) z w hzw N hr lr,
    rev_eval (cx F.toCRing) (lift F) z w hzw N hi li]

/-- The identity of the certificate in a commutative ring with a square root `i` of `-1`. -/
theorem circ_alg {β : Type} (S : CRing β) (i ZN K Pr Pi Pr' Pi' Hr Hi Hr' Hi' Cc : β)
    (hu : S.mul i i = S.neg S.one) :
    S.add (S.sub (S.sub (S.mul K (S.add (S.mul ZN Pr) (S.mul ZN Pr')))
          (S.add (S.mul Hr (S.mul ZN Hr')) (S.mul Hi (S.mul ZN Hi'))))
        (S.mul ZN Cc))
      (S.mul i (S.sub (S.mul K (S.sub (S.mul ZN Pi) (S.mul ZN Pi')))
        (S.sub (S.mul Hi (S.mul ZN Hr')) (S.mul Hr (S.mul ZN Hi'))))) =
    S.mul ZN (S.sub (S.sub (S.mul K (S.add (S.add Pr (S.mul i Pi)) (S.sub Pr' (S.mul i Pi'))))
        (S.mul (S.add Hr (S.mul i Hi)) (S.sub Hr' (S.mul i Hi')))) Cc) := by
  have e : S.mul ZN (S.sub (S.sub (S.mul K (S.add (S.add Pr (S.mul i Pi)) (S.sub Pr' (S.mul i Pi'))))
        (S.mul (S.add Hr (S.mul i Hi)) (S.sub Hr' (S.mul i Hi')))) Cc) =
      S.add (S.sub (S.sub (S.mul K (S.add (S.mul ZN Pr) (S.mul ZN Pr')))
          (S.add (S.mul Hr (S.mul ZN Hr')) (S.mul (S.neg (S.mul i i)) (S.mul Hi (S.mul ZN Hi')))))
        (S.mul ZN Cc))
      (S.mul i (S.sub (S.mul K (S.sub (S.mul ZN Pi) (S.mul ZN Pi')))
        (S.sub (S.mul Hi (S.mul ZN Hr')) (S.mul Hr (S.mul ZN Hi'))))) :=
    (Core.RingNF.ring_eq S [i, ZN, K, Pr, Pi, Pr', Pi', Hr, Hi, Hr', Hi', Cc] (E.m (E.v 1) (E.s (E.s (E.m (E.v 2) (E.a (E.a (E.v 3) (E.m (E.v 0) (E.v 4))) (E.s (E.v 5) (E.m (E.v 0) (E.v 6))))) (E.m (E.a (E.v 7) (E.m (E.v 0) (E.v 8))) (E.s (E.v 9) (E.m (E.v 0) (E.v 10))))) (E.v 11))) (E.a (E.s (E.s (E.m (E.v 2) (E.a (E.m (E.v 1) (E.v 3)) (E.m (E.v 1) (E.v 5)))) (E.a (E.m (E.v 7) (E.m (E.v 1) (E.v 9))) (E.m (E.g (E.m (E.v 0) (E.v 0))) (E.m (E.v 8) (E.m (E.v 1) (E.v 10)))))) (E.m (E.v 1) (E.v 11))) (E.m (E.v 0) (E.s (E.m (E.v 2) (E.s (E.m (E.v 1) (E.v 4)) (E.m (E.v 1) (E.v 6)))) (E.s (E.m (E.v 8) (E.m (E.v 1) (E.v 9))) (E.m (E.v 7) (E.m (E.v 1) (E.v 10))))))) (by decide +kernel))
  rw [e, hu]
  exact (Core.RingNF.ring_eq S [i, ZN, K, Pr, Pi, Pr', Pi', Hr, Hi, Hr', Hi', Cc] (E.a (E.s (E.s (E.m (E.v 2) (E.a (E.m (E.v 1) (E.v 3)) (E.m (E.v 1) (E.v 5)))) (E.a (E.m (E.v 7) (E.m (E.v 1) (E.v 9))) (E.m (E.v 8) (E.m (E.v 1) (E.v 10))))) (E.m (E.v 1) (E.v 11))) (E.m (E.v 0) (E.s (E.m (E.v 2) (E.s (E.m (E.v 1) (E.v 4)) (E.m (E.v 1) (E.v 6)))) (E.s (E.m (E.v 8) (E.m (E.v 1) (E.v 9))) (E.m (E.v 7) (E.m (E.v 1) (E.v 10))))))) (E.a (E.s (E.s (E.m (E.v 2) (E.a (E.m (E.v 1) (E.v 3)) (E.m (E.v 1) (E.v 5)))) (E.a (E.m (E.v 7) (E.m (E.v 1) (E.v 9))) (E.m (E.g (E.g E.o)) (E.m (E.v 8) (E.m (E.v 1) (E.v 10)))))) (E.m (E.v 1) (E.v 11))) (E.m (E.v 0) (E.s (E.m (E.v 2) (E.s (E.m (E.v 1) (E.v 4)) (E.m (E.v 1) (E.v 6)))) (E.s (E.m (E.v 8) (E.m (E.v 1) (E.v 9))) (E.m (E.v 7) (E.m (E.v 1) (E.v 10))))))) (by decide +kernel))

/-- `K (P + conj P) - H conj H - c` is real. -/
theorem circ_real {α : Type} (F : OField α) (K c : α) (P H : α × α) :
    (cx F.toCRing).sub ((cx F.toCRing).sub
        ((cx F.toCRing).mul (K, F.zero) ((cx F.toCRing).add P (conj F.toCRing P)))
        ((cx F.toCRing).mul H (conj F.toCRing H))) (c, F.zero) =
      (F.sub (F.sub (F.mul K (F.add P.1 P.1)) (F.add (F.mul H.1 H.1) (F.mul H.2 H.2))) c, F.zero) :=
  pair_eq
    (Core.RingNF.ring_eq F.toCRing [K, c, P.1, P.2, H.1, H.2] (E.a (E.a (E.s (E.m (E.v 0) (E.a (E.v 2) (E.v 2))) (E.m E.z (E.a (E.v 3) (E.g (E.v 3))))) (E.g (E.s (E.m (E.v 4) (E.v 4)) (E.m (E.v 5) (E.g (E.v 5)))))) (E.g (E.v 1))) (E.s (E.s (E.m (E.v 0) (E.a (E.v 2) (E.v 2))) (E.a (E.m (E.v 4) (E.v 4)) (E.m (E.v 5) (E.v 5)))) (E.v 1)) (by decide +kernel))
    (Core.RingNF.ring_eq F.toCRing [K, c, P.1, P.2, H.1, H.2] (E.a (E.a (E.a (E.m (E.v 0) (E.a (E.v 3) (E.g (E.v 3)))) (E.m E.z (E.a (E.v 2) (E.v 2)))) (E.g (E.a (E.m (E.v 4) (E.g (E.v 5))) (E.m (E.v 5) (E.v 4))))) (E.g E.z)) E.z (by decide +kernel))

/-- From the identity to the first coordinate. -/
theorem circ_chain {α : Type} (F : OField α) (ZN U P H Pc Hc QR QI : α × α) (K c : α)
    (hA : (cx F.toCRing).add QR ((cx F.toCRing).mul (iu F) QI) =
      (cx F.toCRing).mul ZN ((cx F.toCRing).sub ((cx F.toCRing).sub
        ((cx F.toCRing).mul (K, F.zero) ((cx F.toCRing).add P Pc)) ((cx F.toCRing).mul H Hc)) (c, F.zero)))
    (hP : Pc = conj F.toCRing P) (hH : Hc = conj F.toCRing H)
    (hU : (cx F.toCRing).mul U ZN = (cx F.toCRing).one) :
    F.sub (F.sub (F.mul K (F.add P.1 P.1)) (F.add (F.mul H.1 H.1) (F.mul H.2 H.2))) c =
      F.sub ((cx F.toCRing).mul U QR).1 ((cx F.toCRing).mul U QI).2 := by
  rw [hP, hH, circ_real] at hA
  have e2 : (cx F.toCRing).mul U ((cx F.toCRing).add QR ((cx F.toCRing).mul (iu F) QI)) =
      (F.sub (F.sub (F.mul K (F.add P.1 P.1)) (F.add (F.mul H.1 H.1) (F.mul H.2 H.2))) c, F.zero) := by
    rw [hA, ← (cx F.toCRing).mul_assoc, hU, (cx F.toCRing).one_mul]
  have e3 : ((cx F.toCRing).mul U ((cx F.toCRing).add QR ((cx F.toCRing).mul (iu F) QI))).1 =
      F.sub (F.sub (F.mul K (F.add P.1 P.1)) (F.add (F.mul H.1 H.1) (F.mul H.2 H.2))) c :=
    congrArg Prod.fst e2
  exact e3.symm.trans
    (Core.RingNF.ring_eq F.toCRing [U.1, U.2, QR.1, QR.2, QI.1, QI.2] (E.s (E.m (E.v 0) (E.a (E.v 2) (E.s (E.m E.z (E.v 4)) (E.m E.o (E.v 5))))) (E.m (E.v 1) (E.a (E.v 3) (E.a (E.m E.z (E.v 5)) (E.m E.o (E.v 4)))))) (E.s (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.a (E.m (E.v 0) (E.v 5)) (E.m (E.v 1) (E.v 4)))) (by decide +kernel))

/-- The last step. -/
theorem circ_final {α : Type} (F : OField α) {K p hs c x y aR aI : α} (hK : Lt F F.zero K)
    (hx : Bd F aR x) (hy : Bd F aI y) (hc : F.le (F.add aR aI) c) (hs0 : F.le F.zero hs)
    (hid : F.sub (F.sub (F.mul K (F.add p p)) hs) c = F.sub x y) : F.le F.zero p := by
  have t := four_nonneg F (F.nonneg_sub_of_le hc) hs0 (nonneg_add_of_neg_le F hx.1)
    (F.nonneg_sub_of_le hy.2)
  have e : F.add (F.add (F.sub c (F.add aR aI)) hs) (F.add (F.add aR x) (F.sub aI y)) =
      F.add (F.add (F.sub x y) c) hs :=
    (Core.RingNF.ring_eq F.toCRing [c, aR, aI, hs, x, y] (E.a (E.a (E.s (E.v 0) (E.a (E.v 1) (E.v 2))) (E.v 3)) (E.a (E.a (E.v 1) (E.v 4)) (E.s (E.v 2) (E.v 5)))) (E.a (E.a (E.s (E.v 4) (E.v 5)) (E.v 0)) (E.v 3)) (by decide +kernel))
  have e2 : F.mul K (F.add p p) = F.add (F.add (F.sub (F.sub (F.mul K (F.add p p)) hs) c) c) hs :=
    (Core.RingNF.ring_eq F.toCRing [F.mul K (F.add p p), hs, c] (E.v 0) (E.a (E.a (E.s (E.s (E.v 0) (E.v 1)) (E.v 2)) (E.v 2)) (E.v 1)) (by decide +kernel))
  rw [hid] at e2
  rw [e, ← e2] at t
  exact nonneg_of_double F.toOrderedRing (fLinear F) (nonneg_of_mul_nonneg F hK t)

/-- A column whose remainder has small coefficients is nonnegative on the circle. -/
theorem col_core {α : Type} {F : OField α} (T : TrigPair F) (θ : α) (N sh c : Nat) (pr pi hr hi : List Int)
    (lp : pr.length = N + 1) (lq : pi.length = N + 1) (lr : hr.length = N + 1) (li : hi.length = N + 1)
    (hb : absSum (qRe N sh c pr hr hi) + absSum (qIm N sh pi hr hi) ≤ c) :
    F.le F.zero ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pr))
      ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pi)))).1 := by
  have hzw : (cx F.toCRing).mul (E T θ) (E T (F.neg θ)) = (cx F.toCRing).one := by
    rw [← E_add, F.add_neg, E_zero]
  have hw : E T (F.neg θ) = conj F.toCRing (E T θ) := E_neg T θ
  have hU : (cx F.toCRing).mul (pw (cx F.toCRing) (E T (F.neg θ)) N) (pw (cx F.toCRing) (E T θ) N) =
      (cx F.toCRing).one := by
    rw [← pw_mul, (cx F.toCRing).mul_comm (E T (F.neg θ)) (E T θ), hzw, pw_one]
  have hP : (cx F.toCRing).sub (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) pr))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) pi))) =
      conj F.toCRing ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pr))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pi)))) := by
    rw [hw]
    exact (conj_val F (E T θ) pr pi).symm
  have hH : (cx F.toCRing).sub (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) hr))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) hi))) =
      conj F.toCRing ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hr))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hi)))) := by
    rw [hw]
    exact (conj_val F (E T θ) hr hi).symm
  have hA : (cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (qRe N sh c pr hr hi)))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (qIm N sh pi hr hi)))) =
      (cx F.toCRing).mul (pw (cx F.toCRing) (E T θ) N) ((cx F.toCRing).sub ((cx F.toCRing).sub
        ((cx F.toCRing).mul (natCast F.toOrderedRing (2 ^ (2 * sh)), F.zero)
          ((cx F.toCRing).add
            ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pr))
              ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pi))))
            ((cx F.toCRing).sub (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) pr))
              ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) pi))))))
        ((cx F.toCRing).mul
          ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hr))
            ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hi))))
          ((cx F.toCRing).sub (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) hr))
            ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) hi))))))
        (natCast F.toOrderedRing c, F.zero)) := by
    rw [qRe_eval F (E T θ) (E T (F.neg θ)) hzw N sh c pr hr hi lp lr li,
      qIm_eval F (E T θ) (E T (F.neg θ)) hzw N sh pi hr hi lq lr li]
    exact circ_alg (cx F.toCRing) (iu F) (pw (cx F.toCRing) (E T θ) N)
      (natCast F.toOrderedRing (2 ^ (2 * sh)), F.zero)
      (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pr)) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pi))
      (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) pr))
      (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) pi))
      (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hr)) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hi))
      (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) hr))
      (evalK (cx F.toCRing) (E T (F.neg θ)) (mapK (lift F) hi))
      (natCast F.toOrderedRing c, F.zero) (iu_sq F)
  have hid := circ_chain F (pw (cx F.toCRing) (E T θ) N) (pw (cx F.toCRing) (E T (F.neg θ)) N) _ _ _ _ _ _
    (natCast F.toOrderedRing (2 ^ (2 * sh))) (natCast F.toOrderedRing c) hA hP hH hU
  have bX := bd2_evalE T θ (qRe N sh c pr hr hi) (F.mul (natCast F.toOrderedRing N) (F.neg θ))
  have bY := bd2_evalE T θ (qIm N sh pi hr hi) (F.mul (natCast F.toOrderedRing N) (F.neg θ))
  rw [E_nat] at bX bY
  have hc := cast_le F.toOrderedRing (f01 F) hb
  rw [cast_add] at hc
  have hs0 := add_le_add F.toOrderedRing
    (sq_nonneg F.toOrderedRing (fLinear F)
      ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hr))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hi)))).1)
    (sq_nonneg F.toOrderedRing (fLinear F)
      ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hr))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) hi)))).2)
  rw [F.zero_add] at hs0
  exact circ_final F (cast_pos_of F _ (pow2_pos (2 * sh))) bX.1 bY.2 hc hs0 hid

/-- The test of one column `p = pr + i pi` of degree `N` with the certificate `hr + i hi`, `sh`,
    `c` and digits of `wd` bits. -/
noncomputable def colOk (N wd : Nat) (pr pi hr hi : List Int) (sh c : Nat) : Bool :=
  Nat.beq (lenL pr) (N + 1) &&
  (Nat.beq (lenL pi) (N + 1) &&
  (Nat.beq (lenL hr) (N + 1) &&
  (Nat.beq (lenL hi) (N + 1) &&
  (Nat.ble 1 wd &&
  (Nat.ble (bRe sh c pr hr hi + 1) (2 ^ (wd - 1)) &&
  (Nat.ble (bIm sh pi hr hi + 1) (2 ^ (wd - 1)) &&
   Nat.ble (absSum (digitsP wd (N + 1 + N) (N + 1 + N) (vRe N sh c (xPt wd) pr hr hi)) +
      absSum (digitsP wd (N + 1 + N) (N + 1 + N) (vIm N sh (xPt wd) pi hr hi))) c))))))

theorem col_sound {α : Type} {F : OField α} (T : TrigPair F) (N wd : Nat) (θ : α) (pr pi hr hi : List Int)
    (sh c : Nat) (h : colOk N wd pr pi hr hi sh c = true) :
    F.le F.zero ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pr))
      ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) pi)))).1 := by
  have a1 := andb h
  have a2 := andb a1.2
  have a3 := andb a2.2
  have a4 := andb a3.2
  have a5 := andb a4.2
  have a6 := andb a5.2
  have a7 := andb a6.2
  have lp : pr.length = N + 1 := by
    rw [← lenL_eq]
    exact Nat.eq_of_beq_eq_true a1.1
  have lq : pi.length = N + 1 := by
    rw [← lenL_eq]
    exact Nat.eq_of_beq_eq_true a2.1
  have lr : hr.length = N + 1 := by
    rw [← lenL_eq]
    exact Nat.eq_of_beq_eq_true a3.1
  have li : hi.length = N + 1 := by
    rw [← lenL_eq]
    exact Nat.eq_of_beq_eq_true a4.1
  have hw : 1 ≤ wd := ble_le a5.1
  have lR := qRe_len N sh c pr hr hi lp lr li
  have lI := qIm_len N sh pi hr hi lq lr li
  have sR : Small wd (qRe N sh c pr hr hi) :=
    small_of_sum wd _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (qRe_abs N sh c pr hr hi)) (ble_le a6.1))
  have sI : Small wd (qIm N sh pi hr hi) :=
    small_of_sum wd _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (qIm_abs N sh pi hr hi)) (ble_le a7.1))
  have dR : digitsP wd (N + 1 + N) (N + 1 + N) (vRe N sh c (xPt wd) pr hr hi) =
      padTo (N + 1 + N) (qRe N sh c pr hr hi) := by
    rw [digitsP_eq, vRe_eq, digitsX_eval wd hw (N + 1 + N) (N + 1 + N) _ lR (Nat.le_refl _) sR]
    exact takePad_padTo (N + 1 + N) _ lR
  have dI : digitsP wd (N + 1 + N) (N + 1 + N) (vIm N sh (xPt wd) pi hr hi) =
      padTo (N + 1 + N) (qIm N sh pi hr hi) := by
    rw [digitsP_eq, vIm_eq, digitsX_eval wd hw (N + 1 + N) (N + 1 + N) _ lI (Nat.le_refl _) sI]
    exact takePad_padTo (N + 1 + N) _ lI
  have hb := ble_le a7.2
  rw [dR, dI, absSum_padTo, absSum_padTo] at hb
  exact col_core T θ N sh c pr pi hr hi lp lq lr li hb

/-! ## 4. The columns of a table -/

/-- Every amplitude list without its first entry. -/
noncomputable def tailTab : List (Nat × List Int × List Int) → List (Nat × List Int × List Int)
  | [] => []
  | e :: rest => (e.1, tailK e.2.1, tailK e.2.2) :: tailTab rest

/-- Every amplitude list is empty. -/
noncomputable def allNil : List (Nat × List Int × List Int) → Bool
  | [] => true
  | e :: rest => Nat.beq (lenL e.2.1) 0 && (Nat.beq (lenL e.2.2) 0 && allNil rest)

/-- The sum with every amplitude replaced by its constant coefficient. -/
noncomputable def hsum {α : Type} {F : OField α} (T : TrigPair F) (θ : α) :
    Nat → List (Nat × List Int × List Int) → α
  | _, [] => F.zero
  | k, e :: rest =>
    F.add (F.sub
        (F.mul (intCast F.toOrderedRing (headI e.2.1)) (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
        (F.mul (intCast F.toOrderedRing (headI e.2.2)) (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
      (hsum T θ (k + e.1) rest)

theorem eval_ht {α : Type} (F : OField α) (y : α) : ∀ a : List Int,
    evalK F.toCRing y (mapK (intCast F.toOrderedRing) a) =
      F.add (intCast F.toOrderedRing (headI a))
        (F.mul y (evalK F.toCRing y (mapK (intCast F.toOrderedRing) (tailK a))))
  | [] => (Core.RingNF.ring_eq F.toCRing [y] E.z (E.a E.z (E.m (E.v 0) E.z)) (by decide +kernel))
  | _ :: _ => rfl

theorem tsum_nil {α : Type} {F : OField α} (T : TrigPair F) (θ y : α) :
    ∀ (tab : List (Nat × List Int × List Int)) (k : Nat), allNil tab = true → tsum T θ y k tab = F.zero
  | [], _, _ => rfl
  | e :: rest, k, h => by
    have h0 := andb h
    have h1 := andb h0.2
    have ea : e.2.1 = [] := nil_of_len e.2.1 h0.1
    have eb : e.2.2 = [] := nil_of_len e.2.2 h1.1
    show F.add (F.sub
        (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) e.2.1))
          (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
        (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) e.2.2))
          (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
      (tsum T θ y (k + e.1) rest) = F.zero
    rw [ea, eb, tsum_nil T θ y rest (k + e.1) h1.2]
    exact (Core.RingNF.ring_eq F.toCRing [T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ), T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ)] (E.a (E.s (E.m E.z (E.v 0)) (E.m E.z (E.v 1))) E.z) E.z (by decide +kernel))

/-- The sum is its part of degree zero in `y` plus `y` times the sum of the tails. -/
theorem tsum_split {α : Type} {F : OField α} (T : TrigPair F) (θ y : α) :
    ∀ (tab : List (Nat × List Int × List Int)) (k : Nat),
    tsum T θ y k tab = F.add (hsum T θ k tab) (F.mul y (tsum T θ y k (tailTab tab)))
  | [], _ => (Core.RingNF.ring_eq F.toCRing [y] E.z (E.a E.z (E.m (E.v 0) E.z)) (by decide +kernel))
  | e :: rest, k => by
    show F.add (F.sub
          (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) e.2.1))
            (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
          (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) e.2.2))
            (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
        (tsum T θ y (k + e.1) rest) =
      F.add (F.add (F.sub
            (F.mul (intCast F.toOrderedRing (headI e.2.1)) (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
            (F.mul (intCast F.toOrderedRing (headI e.2.2)) (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
          (hsum T θ (k + e.1) rest))
        (F.mul y (F.add (F.sub
            (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) (tailK e.2.1)))
              (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
            (F.mul (evalK F.toCRing y (mapK (intCast F.toOrderedRing) (tailK e.2.2)))
              (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
          (tsum T θ y (k + e.1) (tailTab rest))))
    rw [eval_ht F y e.2.1, eval_ht F y e.2.2, tsum_split T θ y rest (k + e.1)]
    exact (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing (headI e.2.1), evalK F.toCRing y (mapK (intCast F.toOrderedRing) (tailK e.2.1)), intCast F.toOrderedRing (headI e.2.2), evalK F.toCRing y (mapK (intCast F.toOrderedRing) (tailK e.2.2)), T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ), T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ), y, hsum T θ (k + e.1) rest, tsum T θ y (k + e.1) (tailTab rest)] (E.a (E.s (E.m (E.a (E.v 0) (E.m (E.v 6) (E.v 1))) (E.v 4)) (E.m (E.a (E.v 2) (E.m (E.v 6) (E.v 3))) (E.v 5))) (E.a (E.v 7) (E.m (E.v 6) (E.v 8)))) (E.a (E.a (E.s (E.m (E.v 0) (E.v 4)) (E.m (E.v 2) (E.v 5))) (E.v 7)) (E.m (E.v 6) (E.a (E.s (E.m (E.v 1) (E.v 4)) (E.m (E.v 3) (E.v 5))) (E.v 8)))) (by decide +kernel))

/-- The first coordinates of the column of the constant coefficients: entry `m` is the
    coefficient of the first amplitude of the knot `m`. -/
noncomputable def colR : List (Nat × List Int × List Int) → List Int
  | [] => []
  | e :: rest => shZ e.1 (addK intRing [headI e.2.1] (colR rest))

/-- The second coordinates, from the second amplitudes. -/
noncomputable def colI : List (Nat × List Int × List Int) → List Int
  | [] => []
  | e :: rest => shZ e.1 (addK intRing [headI e.2.2] (colI rest))

/-- The part of degree zero is the first coordinate of the value of the column at the point of
    the circle, turned by `k θ`. -/
theorem hsum_col {α : Type} {F : OField α} (T : TrigPair F) (θ : α) :
    ∀ (tab : List (Nat × List Int × List Int)) (k : Nat),
    hsum T θ k tab = ((cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing k) θ))
      ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colR tab)))
        ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colI tab)))))).1
  | [], k => (Core.RingNF.ring_eq F.toCRing [T.cos (F.mul (natCast F.toOrderedRing k) θ), T.sin (F.mul (natCast F.toOrderedRing k) θ)] E.z (E.s (E.m (E.v 0) (E.a E.z (E.s (E.m E.z E.z) (E.m E.o E.z)))) (E.m (E.v 1) (E.a E.z (E.a (E.m E.z E.z) (E.m E.o E.z))))) (by decide +kernel))
  | e :: rest, k => by
    have ih := hsum_col T θ rest (k + e.1)
    have s2 : (cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing k) θ)) (pw (cx F.toCRing) (E T θ) e.1) =
        E T (F.mul (natCast F.toOrderedRing (k + e.1)) θ) := by
      have e3 : F.add (F.mul (natCast F.toOrderedRing k) θ) (F.mul (natCast F.toOrderedRing e.1) θ) =
          F.mul (natCast F.toOrderedRing (k + e.1)) θ := by
        rw [cast_add]
        exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing k, natCast F.toOrderedRing e.1, θ] (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 2))) (E.m (E.a (E.v 0) (E.v 1)) (E.v 2)) (by decide +kernel))
      rw [← E_nat, ← E_add, e3]
    have s1 : (cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing k) θ))
          ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colR (e :: rest))))
            ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colI (e :: rest)))))) =
        (cx F.toCRing).add
          ((cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing (k + e.1)) θ))
            ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) [headI e.2.1]))
              ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) [headI e.2.2])))))
          ((cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing (k + e.1)) θ))
            ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colR rest)))
              ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colI rest)))))) := by
      show (cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing k) θ))
          ((cx F.toCRing).add
            (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (shZ e.1 (addK intRing [headI e.2.1] (colR rest)))))
            ((cx F.toCRing).mul (iu F)
              (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (shZ e.1 (addK intRing [headI e.2.2] (colI rest))))))) = _
      rw [evC_shZ, evC_shZ, evC_add, evC_add, ← s2]
      exact (Core.RingNF.ring_eq (cx F.toCRing) [E T (F.mul (natCast F.toOrderedRing k) θ), pw (cx F.toCRing) (E T θ) e.1, evalK (cx F.toCRing) (E T θ) (mapK (lift F) [headI e.2.1]), evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colR rest)), iu F, evalK (cx F.toCRing) (E T θ) (mapK (lift F) [headI e.2.2]), evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colI rest))] (E.m (E.v 0) (E.a (E.m (E.v 1) (E.a (E.v 2) (E.v 3))) (E.m (E.v 4) (E.m (E.v 1) (E.a (E.v 5) (E.v 6)))))) (E.a (E.m (E.m (E.v 0) (E.v 1)) (E.a (E.v 2) (E.m (E.v 4) (E.v 5)))) (E.m (E.m (E.v 0) (E.v 1)) (E.a (E.v 3) (E.m (E.v 4) (E.v 6))))) (by decide +kernel))
    show F.add (F.sub
          (F.mul (intCast F.toOrderedRing (headI e.2.1)) (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
          (F.mul (intCast F.toOrderedRing (headI e.2.2)) (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
        (hsum T θ (k + e.1) rest) = _
    rw [s1, ih]
    exact (Core.RingNF.ring_eq F.toCRing [T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ), T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ), intCast F.toOrderedRing (headI e.2.1), intCast F.toOrderedRing (headI e.2.2), T.cos θ, T.sin θ, ((cx F.toCRing).mul (E T (F.mul (natCast F.toOrderedRing (k + e.1)) θ)) ((cx F.toCRing).add (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colR rest))) ((cx F.toCRing).mul (iu F) (evalK (cx F.toCRing) (E T θ) (mapK (lift F) (colI rest)))))).1] (E.a (E.s (E.m (E.v 2) (E.v 0)) (E.m (E.v 3) (E.v 1))) (E.v 6)) (E.a (E.s (E.m (E.v 0) (E.a (E.a (E.v 2) (E.s (E.m (E.v 4) E.z) (E.m (E.v 5) E.z))) (E.s (E.m E.z (E.a (E.v 3) (E.s (E.m (E.v 4) E.z) (E.m (E.v 5) E.z)))) (E.m E.o (E.a E.z (E.a (E.m (E.v 4) E.z) (E.m (E.v 5) E.z))))))) (E.m (E.v 1) (E.a (E.a E.z (E.a (E.m (E.v 4) E.z) (E.m (E.v 5) E.z))) (E.a (E.m E.z (E.a E.z (E.a (E.m (E.v 4) E.z) (E.m (E.v 5) E.z)))) (E.m E.o (E.a (E.v 3) (E.s (E.m (E.v 4) E.z) (E.m (E.v 5) E.z)))))))) (E.v 6)) (by decide +kernel))

/-- The columns `0, 1, ..., n - 1` pass with the given certificates `(hr, hi, sh, c)`, and
    nothing is left after them. -/
noncomputable def colsOk (N wd : Nat) :
    Nat → List (Nat × List Int × List Int) → List (List Int × List Int × Nat × Nat) → Bool
  | 0, tab, _ => allNil tab
  | n + 1, tab, qs =>
    match qs with
    | [] => false
    | q :: rest =>
      colOk N wd (colR tab) (colI tab) q.1 q.2.1 q.2.2.1 q.2.2.2 && colsOk N wd n (tailTab tab) rest

theorem cols_sound {α : Type} {F : OField α} (T : TrigPair F) (N wd : Nat) (θ t : α) (ht : F.le F.zero t) :
    ∀ (n : Nat) (tab : List (Nat × List Int × List Int)) (qs : List (List Int × List Int × Nat × Nat)),
    colsOk N wd n tab qs = true → F.le F.zero (tsum T θ t 0 tab)
  | 0, tab, _, h => by
    rw [tsum_nil T θ t tab 0 h]
    exact F.le_refl _
  | _ + 1, _, [], h => Bool.noConfusion h
  | n + 1, tab, q :: rest, h => by
    have h0 := andb h
    have c0 := col_sound T N wd θ (colR tab) (colI tab) q.1 q.2.1 q.2.2.1 q.2.2.2 h0.1
    have ih := cols_sound T N wd θ t ht n (tailTab tab) rest h0.2
    have e0 : E T (F.mul (natCast F.toOrderedRing 0) θ) = (cx F.toCRing).one := by
      show E T (F.mul F.zero θ) = (cx F.toCRing).one
      rw [F.zero_mul]
      exact E_zero T
    rw [tsum_split T θ t tab 0, hsum_col T θ tab 0, e0, (cx F.toCRing).one_mul]
    have t2 := add_le_add F.toOrderedRing c0 (F.mul_nonneg ht ih)
    rw [F.zero_add] at t2
    exact t2

/-! ## 5. The half-line -/

/-- Every amplitude list `c` replaced by the coefficients of `c(θ0 + t)` in `t`. -/
noncomputable def shTab (c : Nat) : List (Nat × List Int × List Int) → List (Nat × List Int × List Int)
  | [] => []
  | e :: rest =>
    (e.1, compAff intRing (Int.ofNat c) (Int.ofNat 1) e.2.1, compAff intRing (Int.ofNat c) (Int.ofNat 1) e.2.2) ::
      shTab c rest

theorem eval_sh {α : Type} (F : OField α) (c : Nat) (t : α) (a : List Int) :
    evalK F.toCRing t (mapK (intCast F.toOrderedRing) (compAff intRing (Int.ofNat c) (Int.ofNat 1) a)) =
      evalK F.toCRing (F.add (natCast F.toOrderedRing c) t) (mapK (intCast F.toOrderedRing) a) := by
  have e : F.add (intCast F.toOrderedRing (Int.ofNat c)) (F.mul (intCast F.toOrderedRing (Int.ofNat 1)) t) =
      F.add (natCast F.toOrderedRing c) t :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing c, t] (E.a (E.v 0) (E.m (E.a E.z E.o) (E.v 1))) (E.a (E.v 0) (E.v 1)) (by decide +kernel))
  rw [map_compAff (intHom F.toOrderedRing), eval_compAff, e]

theorem tsum_sh {α : Type} {F : OField α} (T : TrigPair F) (c : Nat) (θ t : α) :
    ∀ (tab : List (Nat × List Int × List Int)) (k : Nat),
    tsum T θ t k (shTab c tab) = tsum T θ (F.add (natCast F.toOrderedRing c) t) k tab
  | [], _ => rfl
  | e :: rest, k => by
    show F.add (F.sub
          (F.mul (evalK F.toCRing t
              (mapK (intCast F.toOrderedRing) (compAff intRing (Int.ofNat c) (Int.ofNat 1) e.2.1)))
            (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
          (F.mul (evalK F.toCRing t
              (mapK (intCast F.toOrderedRing) (compAff intRing (Int.ofNat c) (Int.ofNat 1) e.2.2)))
            (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
        (tsum T θ t (k + e.1) (shTab c rest)) =
      F.add (F.sub
          (F.mul (evalK F.toCRing (F.add (natCast F.toOrderedRing c) t) (mapK (intCast F.toOrderedRing) e.2.1))
            (T.cos (F.mul (natCast F.toOrderedRing (k + e.1)) θ)))
          (F.mul (evalK F.toCRing (F.add (natCast F.toOrderedRing c) t) (mapK (intCast F.toOrderedRing) e.2.2))
            (T.sin (F.mul (natCast F.toOrderedRing (k + e.1)) θ))))
        (tsum T θ (F.add (natCast F.toOrderedRing c) t) (k + e.1) rest)
    rw [eval_sh, eval_sh, tsum_sh T c θ t rest (k + e.1)]

/-- If the columns of the table moved to `θ0` pass, the sum is nonnegative from `θ0` on. -/
theorem circle_sound {α : Type} {F : OField α} (T : TrigPair F) (N wd n θ0 : Nat)
    (tab : List (Nat × List Int × List Int)) (qs : List (List Int × List Int × Nat × Nat))
    (h : colsOk N wd n (shTab θ0 tab) qs = true) (θ : α) (hθ : F.le (natCast F.toOrderedRing θ0) θ) :
    F.le F.zero (tsum T θ θ 0 tab) := by
  have t := cols_sound T N wd θ (F.sub θ (natCast F.toOrderedRing θ0)) (F.nonneg_sub_of_le hθ) n
    (shTab θ0 tab) qs h
  have e : F.add (natCast F.toOrderedRing θ0) (F.sub θ (natCast F.toOrderedRing θ0)) = θ :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing θ0, θ] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
  rw [tsum_sh, e] at t
  exact t

end Core.TrigCircle


/-!
# Core.TrigPi — L0 rational bounds for the first zero of the cosine and for a square root

`TrigPair.halfPi` is a zero of the cosine in `[0, 2]`. The cosine does not increase on `[0, 2]`
(`cos_anti`: a difference of two cosines is twice a product of two sines, and the sine is
nonnegative on `[0, 2]`), so a point of `[0, 2]` with a positive cosine lies below `halfPi` and
a point with a negative cosine lies above it (`halfPi_gt`, `halfPi_lt`). The sign of the cosine
at a rational point `cn / D` comes from the integer test `Core.TrigRot.baseOk`
(`cos_pos_of`, `cos_neg_of`).

`root_lower`, `root_upper` bound a nonnegative `X` with `L y X² = M` between two natural
numbers when `y` lies strictly between two natural numbers; `below_of` bounds `Z` from above
when `L y Z = M`.
-/

namespace Core.TrigPi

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
open Core.Kron
open Core.TrigBase
open Core.TrigPair
open Core.TrigRot

/-! ## 1. The cosine on `[0, 2]` -/

theorem two_pos {α : Type} (F : OField α) : Lt F F.zero (F.add F.one F.one) := fun hle =>
  cast_pos F 1 (by
    show F.le (F.add (F.add F.zero F.one) F.one) F.zero
    rw [F.zero_add]
    exact hle)

theorem two_ne {α : Type} (F : OField α) : F.add F.one F.one = F.zero → False := fun h =>
  two_pos F (by
    rw [h]
    exact F.le_refl _)

/-- The sine is nonnegative on `[0, 2]`. -/
theorem sin_nonneg {α : Type} {F : OField α} (T : TrigPair F) {x : α} (h0 : F.le F.zero x)
    (h2 : F.le x (F.add F.one F.one)) : F.le F.zero (T.sin x) := by
  have hs := T.sin_ge 0 x h0
  have h6 : F.mul (natCast F.toOrderedRing 6) (F.inv (natCast F.toOrderedRing 6)) = F.one :=
    F.mul_inv _ (cast_ne F 5)
  have i6 : F.le F.zero (F.inv (natCast F.toOrderedRing 6)) := inv_cast_nonneg F 6 (Nat.succ_pos 5)
  have hxx : F.le (F.mul x x) (F.mul (F.add F.one F.one) (F.add F.one F.one)) :=
    mul_le_mul_nn F h0 h2 h0 h2
  have e4 : F.mul (F.add F.one F.one) (F.add F.one F.one) = natCast F.toOrderedRing 4 :=
    (Core.RingNF.ring_eq F.toCRing [F.zero] (E.m (E.a E.o E.o) (E.a E.o E.o)) (E.n 4) (by decide +kernel))
  rw [e4] at hxx
  have h46 : F.le (natCast F.toOrderedRing 4) (natCast F.toOrderedRing 6) :=
    cast_le F.toOrderedRing (f01 F) (ble_le (a := 4) (b := 6) rfl)
  have ht : F.le F.zero (F.sub (natCast F.toOrderedRing 6) (F.mul x x)) :=
    F.nonneg_sub_of_le (F.le_trans hxx h46)
  have e : sinP F (2 * 0 + 1) x =
      F.mul x (F.mul (F.sub (natCast F.toOrderedRing 6) (F.mul x x)) (F.inv (natCast F.toOrderedRing 6))) := by
    have e1 : F.mul x (F.mul (F.sub (natCast F.toOrderedRing 6) (F.mul x x)) (F.inv (natCast F.toOrderedRing 6))) =
        F.mul x (F.sub (F.mul (natCast F.toOrderedRing 6) (F.inv (natCast F.toOrderedRing 6)))
          (F.mul (F.mul x x) (F.inv (natCast F.toOrderedRing 6)))) :=
      (Core.RingNF.ring_eq F.toCRing [x, natCast F.toOrderedRing 6, F.inv (natCast F.toOrderedRing 6)] (E.m (E.v 0) (E.m (E.s (E.v 1) (E.m (E.v 0) (E.v 0))) (E.v 2))) (E.m (E.v 0) (E.s (E.m (E.v 1) (E.v 2)) (E.m (E.m (E.v 0) (E.v 0)) (E.v 2)))) (by decide +kernel))
    rw [e1, h6]
    show F.mul x (F.add F.one (F.mul (F.mul (F.neg (F.mul x x)) (F.inv (natCast F.toOrderedRing 6))) F.one)) =
      F.mul x (F.sub F.one (F.mul (F.mul x x) (F.inv (natCast F.toOrderedRing 6))))
    exact (Core.RingNF.ring_eq F.toCRing [x, F.inv (natCast F.toOrderedRing 6)] (E.m (E.v 0) (E.a E.o (E.m (E.m (E.g (E.m (E.v 0) (E.v 0))) (E.v 1)) E.o))) (E.m (E.v 0) (E.s E.o (E.m (E.m (E.v 0) (E.v 0)) (E.v 1)))) (by decide +kernel))
  rw [e] at hs
  exact F.le_trans (F.mul_nonneg h0 (F.mul_nonneg ht i6)) hs

/-- The cosine does not increase on `[0, 2]`. -/
theorem cos_anti {α : Type} {F : OField α} (T : TrigPair F) {a b : α} (h0 : F.le F.zero a)
    (hab : F.le a b) (hb : F.le b (F.add F.one F.one)) : F.le (T.cos b) (T.cos a) := by
  have h2 : F.mul (F.add F.one F.one) (F.inv (F.add F.one F.one)) = F.one := F.mul_inv _ (two_ne F)
  have i2 : F.le F.zero (F.inv (F.add F.one F.one)) := inv_nonneg F (two_pos F)
  have hb0 : F.le F.zero b := F.le_trans h0 hab
  have hs0 : F.le F.zero (F.add a b) := by
    have t := add_le_add F.toOrderedRing h0 hb0
    rw [F.zero_add] at t
    exact t
  have hd0 : F.le F.zero (F.sub b a) := F.nonneg_sub_of_le hab
  have ea : F.add (F.mul (F.add a b) (F.inv (F.add F.one F.one)))
      (F.neg (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))) = a := by
    have e : F.add (F.mul (F.add a b) (F.inv (F.add F.one F.one)))
        (F.neg (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))) =
        F.mul a (F.mul (F.add F.one F.one) (F.inv (F.add F.one F.one))) :=
      (Core.RingNF.ring_eq F.toCRing [a, b, F.inv (F.add F.one F.one)] (E.a (E.m (E.a (E.v 0) (E.v 1)) (E.v 2)) (E.g (E.m (E.s (E.v 1) (E.v 0)) (E.v 2)))) (E.m (E.v 0) (E.m (E.a E.o E.o) (E.v 2))) (by decide +kernel))
    rw [e, h2, F.mul_one]
  have eb : F.add (F.mul (F.add a b) (F.inv (F.add F.one F.one)))
      (F.mul (F.sub b a) (F.inv (F.add F.one F.one))) = b := by
    have e : F.add (F.mul (F.add a b) (F.inv (F.add F.one F.one)))
        (F.mul (F.sub b a) (F.inv (F.add F.one F.one))) =
        F.mul b (F.mul (F.add F.one F.one) (F.inv (F.add F.one F.one))) :=
      (Core.RingNF.ring_eq F.toCRing [a, b, F.inv (F.add F.one F.one)] (E.a (E.m (E.a (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.s (E.v 1) (E.v 0)) (E.v 2))) (E.m (E.v 1) (E.m (E.a E.o E.o) (E.v 2))) (by decide +kernel))
    rw [e, h2, F.mul_one]
  have hu0 : F.le F.zero (F.mul (F.add a b) (F.inv (F.add F.one F.one))) := F.mul_nonneg hs0 i2
  have hu2 : F.le (F.mul (F.add a b) (F.inv (F.add F.one F.one))) (F.add F.one F.one) := by
    have t := mul_le_mul_nn F hs0 (add_le_add F.toOrderedRing (F.le_trans hab hb) hb) i2 (F.le_refl _)
    have e : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.inv (F.add F.one F.one)) =
        F.mul (F.add F.one F.one) (F.mul (F.add F.one F.one) (F.inv (F.add F.one F.one))) :=
      (Core.RingNF.ring_eq F.toCRing [F.inv (F.add F.one F.one)] (E.m (E.a (E.a E.o E.o) (E.a E.o E.o)) (E.v 0)) (E.m (E.a E.o E.o) (E.m (E.a E.o E.o) (E.v 0))) (by decide +kernel))
    rw [e, h2, F.mul_one] at t
    exact t
  have hv0 : F.le F.zero (F.mul (F.sub b a) (F.inv (F.add F.one F.one))) := F.mul_nonneg hd0 i2
  have hds : F.le (F.sub b a) (F.add a b) := le_of_sub_nonneg F.toOrderedRing (by
    have e : F.sub (F.add a b) (F.sub b a) = F.add a a :=
      (Core.RingNF.ring_eq F.toCRing [a, b] (E.s (E.a (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 0))) (E.a (E.v 0) (E.v 0)) (by decide +kernel))
    rw [e]
    have t := add_le_add F.toOrderedRing h0 h0
    rw [F.zero_add] at t
    exact t)
  have hv2 : F.le (F.mul (F.sub b a) (F.inv (F.add F.one F.one))) (F.add F.one F.one) :=
    F.le_trans (mul_le_mul_nn F hd0 hds i2 (F.le_refl _)) hu2
  have su := sin_nonneg T hu0 hu2
  have sv := sin_nonneg T hv0 hv2
  have cn : T.cos (F.neg (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))) =
      T.cos (F.mul (F.sub b a) (F.inv (F.add F.one F.one))) :=
    congrArg Prod.fst (E_neg T (F.mul (F.sub b a) (F.inv (F.add F.one F.one))))
  have ca := T.cos_add (F.mul (F.add a b) (F.inv (F.add F.one F.one)))
    (F.neg (F.mul (F.sub b a) (F.inv (F.add F.one F.one))))
  rw [ea, sin_neg, cn] at ca
  have cb := T.cos_add (F.mul (F.add a b) (F.inv (F.add F.one F.one)))
    (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))
  rw [eb] at cb
  rw [ca, cb]
  exact le_of_sub_nonneg F.toOrderedRing (by
    have e : F.sub (F.sub (F.mul (T.cos (F.mul (F.add a b) (F.inv (F.add F.one F.one))))
            (T.cos (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))))
          (F.mul (T.sin (F.mul (F.add a b) (F.inv (F.add F.one F.one))))
            (F.neg (T.sin (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))))))
        (F.sub (F.mul (T.cos (F.mul (F.add a b) (F.inv (F.add F.one F.one))))
            (T.cos (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))))
          (F.mul (T.sin (F.mul (F.add a b) (F.inv (F.add F.one F.one))))
            (T.sin (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))))) =
        F.add (F.mul (T.sin (F.mul (F.add a b) (F.inv (F.add F.one F.one))))
            (T.sin (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))))
          (F.mul (T.sin (F.mul (F.add a b) (F.inv (F.add F.one F.one))))
            (T.sin (F.mul (F.sub b a) (F.inv (F.add F.one F.one))))) :=
      (Core.RingNF.ring_eq F.toCRing [T.cos (F.mul (F.add a b) (F.inv (F.add F.one F.one))), T.cos (F.mul (F.sub b a) (F.inv (F.add F.one F.one))), T.sin (F.mul (F.add a b) (F.inv (F.add F.one F.one))), T.sin (F.mul (F.sub b a) (F.inv (F.add F.one F.one)))] (E.s (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.g (E.v 3)))) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3)))) (E.a (E.m (E.v 2) (E.v 3)) (E.m (E.v 2) (E.v 3))) (by decide +kernel))
    rw [e]
    have t := add_le_add F.toOrderedRing (F.mul_nonneg su sv) (F.mul_nonneg su sv)
    rw [F.zero_add] at t
    exact t)

/-- A nonnegative point with a negative cosine lies above the zero. -/
theorem halfPi_lt {α : Type} {F : OField α} (T : TrigPair F) {c : α} (hc0 : F.le F.zero c)
    (hneg : Lt F (T.cos c) F.zero) : Lt F T.halfPi c := fun hle => by
  have t := cos_anti T hc0 hle T.halfPi_le
  rw [T.cos_halfPi] at t
  exact hneg t

/-! ## 2. The sign of the cosine at a rational point -/

theorem cast_ge3 {α : Type} (F : OField α) : ∀ z : Int, Nat.ble 3 (natOf z) = true →
    F.le (natCast F.toOrderedRing 3) (intCast F.toOrderedRing z)
  | Int.ofNat _, h => cast_le F.toOrderedRing (f01 F) (ble_le h)
  | Int.negSucc _, h => Bool.noConfusion h

theorem unit_pos {α : Type} (F : OField α) {s u : α} (hs : Lt F F.zero s) (hu : F.mul s u = F.one) :
    Lt F F.zero u := fun hle => by
  have u0 : u = F.zero := F.le_antisymm hle (unit_nonneg F hs hu)
  rw [u0, F.mul_zero] at hu
  exact F.zero_ne_one hu

/-- If the first coordinate is at most -3, the cosine is negative. -/
theorem cos_neg_of {α : Type} {F : OField α} (T : TrigPair F) (D B nb cn : Nat) (z1 : Int × Int)
    (hb : baseOk D B nb cn z1 = true) (hz : Nat.ble 3 (natOf (Int.neg z1.1)) = true) (c : α)
    (hc : F.mul (natCast F.toOrderedRing D) c = natCast F.toOrderedRing cn) : Lt F (T.cos c) F.zero := by
  have hu : F.mul (natCast F.toOrderedRing (2 ^ B)) (F.inv (natCast F.toOrderedRing (2 ^ B))) = F.one :=
    F.mul_inv _ (cast_ne_pos F _ (pow2_pos B))
  have hu0 := unit_nonneg F (cast_pos_of F _ (pow2_pos B)) hu
  have bs := (base_sound T D B nb cn z1 (F.inv (natCast F.toOrderedRing (2 ^ B))) c hu hc hb).1.1
  have hi : F.le (F.sub (T.cos c) (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B)))))
      (F.mul (natCast F.toOrderedRing 2) (F.inv (natCast F.toOrderedRing (2 ^ B)))) := bs.2
  have z3 := cast_ge3 F (Int.neg z1.1) hz
  rw [cast_ineg] at z3
  have l2 : F.le (T.cos c) (F.add (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B))))
      (F.mul (natCast F.toOrderedRing 2) (F.inv (natCast F.toOrderedRing (2 ^ B))))) := by
    have t := F.add_le_add_left (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B)))) hi
    have e : F.add (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B))))
        (F.sub (T.cos c) (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B))))) = T.cos c :=
      (Core.RingNF.ring_eq F.toCRing [F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B))), T.cos c] (E.a (E.v 0) (E.s (E.v 1) (E.v 0))) (E.v 1) (by decide +kernel))
    rw [e] at t
    exact t
  have l3 : F.le (F.add (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B))))
        (F.mul (natCast F.toOrderedRing 2) (F.inv (natCast F.toOrderedRing (2 ^ B)))))
      (F.neg (F.inv (natCast F.toOrderedRing (2 ^ B)))) :=
    le_of_sub_nonneg F.toOrderedRing (by
      have e : F.sub (F.neg (F.inv (natCast F.toOrderedRing (2 ^ B))))
          (F.add (F.mul (intCast F.toOrderedRing z1.1) (F.inv (natCast F.toOrderedRing (2 ^ B))))
            (F.mul (natCast F.toOrderedRing 2) (F.inv (natCast F.toOrderedRing (2 ^ B))))) =
          F.mul (F.sub (F.neg (intCast F.toOrderedRing z1.1)) (natCast F.toOrderedRing 3))
            (F.inv (natCast F.toOrderedRing (2 ^ B))) :=
        (Core.RingNF.ring_eq F.toCRing [intCast F.toOrderedRing z1.1, F.inv (natCast F.toOrderedRing (2 ^ B))] (E.s (E.g (E.v 1)) (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.n 2) (E.v 1)))) (E.m (E.s (E.g (E.v 0)) (E.n 3)) (E.v 1)) (by decide +kernel))
      rw [e]
      exact F.mul_nonneg (F.nonneg_sub_of_le z3) hu0)
  exact fun hle => unit_pos F (cast_pos_of F _ (pow2_pos B)) hu
    (nonpos_of_neg_nonneg F.toOrderedRing (F.le_trans (F.le_trans hle l2) l3))

/-! ## 4. The zero of the cosine between two rational points, and signs of integers -/

theorem rat_point {α : Type} (F : OField α) (D n : Nat) (hD : 0 < D) :
    F.mul (natCast F.toOrderedRing D) (F.mul (natCast F.toOrderedRing n) (F.inv (natCast F.toOrderedRing D))) =
      natCast F.toOrderedRing n := by
  have e : F.mul (natCast F.toOrderedRing D) (F.mul (natCast F.toOrderedRing n) (F.inv (natCast F.toOrderedRing D))) =
      F.mul (natCast F.toOrderedRing n) (F.mul (natCast F.toOrderedRing D) (F.inv (natCast F.toOrderedRing D))) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing D, natCast F.toOrderedRing n, F.inv (natCast F.toOrderedRing D)] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
  rw [e, F.mul_inv _ (cast_ne_pos F D hD), F.mul_one]

/-- `qn / D` lies above the zero when the integer point of `qn / D` has first coordinate at
    most -3. -/
theorem halfPi_upper {α : Type} {F : OField α} (T : TrigPair F) (D B nb qn : Nat) (z1 : Int × Int)
    (hD : 0 < D) (hb : baseOk D B nb qn z1 = true) (hz : Nat.ble 3 (natOf (Int.neg z1.1)) = true) :
    Lt F (F.mul (natCast F.toOrderedRing D) T.halfPi) (natCast F.toOrderedRing qn) := fun hle => by
  have hc := rat_point F D qn hD
  have hneg := cos_neg_of T D B nb qn z1 hb hz _ hc
  have hDp := cast_pos_of F D hD
  have hc0 : F.le F.zero (F.mul (natCast F.toOrderedRing qn) (F.inv (natCast F.toOrderedRing D))) :=
    F.mul_nonneg (cast_nonneg F.toOrderedRing (f01 F) qn) (inv_cast_nonneg F D hD)
  exact halfPi_lt T hc0 hneg (le_of_scaled F hDp (by
    rw [hc]
    exact hle))

end Core.TrigPi


/-!
# Two screening bounds for the indirect Coulomb energy

For a probability measure on `N` points of space with density `ρ`, the indirect energy is the
expected Coulomb energy of the pairs minus the direct energy `D(ρ, ρ) = ½ ∬ ρ ρ / |x - y|`. A
Lieb-Oxford inequality bounds it below by `-C ∫ ρ^(4/3)`. This file certifies the integer and
polynomial facts behind two such bounds; `c` denotes `(4π/3)^(1/3)`.

**Densities bounded by `ρ₀`**, for every `N`; for the uniform density on a set the bound reads
`-γ c ∫ ρ^(4/3)`. A radial `w ≤ 1/|x|` with a nonnegative Fourier transform gives, with
`h = 1/|x| - w`,

    indirect energy ≥ -N (w(0)/2 + (ρ₀/2) ∫ h) .

Such a `w` is `w(r) = (1/r) ∫_(-r)^r g` for an even `g` on the line with `∫ g = 1`, a nonnegative
cosine transform and nonnegative tails `∫_x^∞ g`; with the radius `R` of the ball of charge one
the bound is `-N γ / R = -γ c ρ₀^(1/3) N`, where `γ = g(0) + (3/4) ∫ x² g`. The ball of Lieb and
Narnhofer has `γ = 9/10`. The certificate is a piecewise linear `g` with 112 integer knots on the
grid `i/32`:

* `flat_fourier_nonneg`: the cosine transform of the comb of its knots is nonnegative at every
  frequency (the transform of `g` is this one times the square of a sine quotient);
* `flat_tail_nonneg`: its tails are nonnegative on the whole half-line, from one run of the word
  kernel `tailStepWord` over the knots;
* `flat_value_lt`: `γ < 9/10 - 77/50000`, and `flat_record`: `γ c < 1.448311`.

**All densities.** Every point `x` gets a radial cloud whose charge inside a ball depends only on
the charge `q` that the constant density `ρ(x)` has in that ball: `α(q) = q` up to `q = 1/8` and
`α(q) = 1 - 7/(64 q)` beyond. The function `p(q) = q (1 - α(q))` does not decrease, and the
rearrangement inequality `cloud_rearrange` bounds the interaction of the clouds with the density
by its value for a constant density, which gives

    indirect energy ≥ -(81/80) c ∫ ρ^(4/3) ,      (81/80) c < 1.632142      (`univ_record`).

`cloud_optimal` shows that no other junction of this family of clouds does better.

The passage from these statements to the two inequalities for measures (Newton's theorem, the
positivity of the Coulomb energy, Bochner's theorem and Fubini's theorem) is classical analysis
and is not part of this file, and neither are the closed forms of the two integrals `γ` and
`81/80`.
-/

namespace LiebOxford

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
open Core.TrigBase
open Core.TrigPair
open Core.TrigInterval
open Core.TrigCircle
open Core.TrigPi

/-! ## 1. The word kernel of a tail -/

/-- M5. One step of the tail sum of a comb, from its far end towards the origin: the tail `r`
    beyond a knot with positive part `p` and negative part `q` becomes `r + p - q`. The answer
    `2^64 - 1` says that the tail would be negative or that a word has 64 bits. -/
def tailStepWord (r p q : UInt64) : UInt64 :=
  if r < 9223372036854775808 then
    if p < 9223372036854775808 then
      if q ≤ r + p then r + p - q else 18446744073709551615
    else 18446744073709551615
  else 18446744073709551615

theorem top_big : (18446744073709551615 : UInt64).toNat < 2 ^ 63 → False := by decide

/-- M6. For all words: an answer below `2^63` is the exact tail, and the tail before it was
    below `2^63` too. -/
theorem tailStepWord_exact (r p q : UInt64) (h : (tailStepWord r p q).toNat < 2 ^ 63) :
    r.toNat < 2 ^ 63 ∧ (tailStepWord r p q).toNat + q.toNat = r.toNat + p.toNat := by
  cases Nat.lt_or_ge r.toNat (2 ^ 63) with
  | inr hge =>
    have hn : ¬ (r < 9223372036854775808) := fun hh => Nat.not_le_of_gt hh hge
    have e : tailStepWord r p q = 18446744073709551615 := ite_f hn _ _
    rw [e] at h
    exact False.elim (top_big h)
  | inl hr =>
    cases Nat.lt_or_ge p.toNat (2 ^ 63) with
    | inr hge =>
      have hn : ¬ (p < 9223372036854775808) := fun hh => Nat.not_le_of_gt hh hge
      have e : tailStepWord r p q = 18446744073709551615 := by
        unfold tailStepWord
        rw [ite_t (show r < 9223372036854775808 from hr), ite_f hn]
      rw [e] at h
      exact False.elim (top_big h)
    | inl hp =>
      have hsum : (r + p).toNat = r.toNat + p.toNat :=
        u64_add_noWrap r p (Nat.lt_of_lt_of_le (Nat.add_lt_add hr hp) (Nat.le_refl _))
      cases Nat.lt_or_ge (r + p).toNat q.toNat with
      | inl hlt =>
        have hn : ¬ (q ≤ r + p) := fun hh => Nat.not_le_of_gt hlt hh
        have e : tailStepWord r p q = 18446744073709551615 := by
          unfold tailStepWord
          rw [ite_t (show r < 9223372036854775808 from hr), ite_t (show p < 9223372036854775808 from hp),
            ite_f hn]
        rw [e] at h
        exact False.elim (top_big h)
      | inr hle =>
        have e : tailStepWord r p q = r + p - q := by
          unfold tailStepWord
          rw [ite_t (show r < 9223372036854775808 from hr), ite_t (show p < 9223372036854775808 from hp),
            ite_t (show q ≤ r + p from hle)]
        refine ⟨hr, ?_⟩
        rw [e, u64_sub_noWrap (r + p) q hle, hsum]
        exact putBack (hsum ▸ hle)

/-- The tail of a list of knots, innermost first: the word after all its steps. -/
noncomputable def tailWord : List (UInt64 × UInt64) → UInt64
  | [] => 0
  | w :: ws => tailStepWord (tailWord ws) w.1 w.2

/-- The sum of the positive parts. -/
noncomputable def posSum : List (UInt64 × UInt64) → Nat
  | [] => 0
  | w :: ws => w.1.toNat + posSum ws

/-- The sum of the negative parts. -/
noncomputable def negSum : List (UInt64 × UInt64) → Nat
  | [] => 0
  | w :: ws => w.2.toNat + negSum ws

/-- M3/M4. An accepted tail is the integer sum of the knots, for every list of words. -/
theorem tailWord_exact : ∀ l : List (UInt64 × UInt64), (tailWord l).toNat < 2 ^ 63 →
    (tailWord l).toNat + negSum l = posSum l
  | [], _ => rfl
  | w :: ws, h => by
    have s := tailStepWord_exact (tailWord ws) w.1 w.2 h
    have ih := tailWord_exact ws s.1
    show (tailStepWord (tailWord ws) w.1 w.2).toNat + (w.2.toNat + negSum ws) = w.1.toNat + posSum ws
    rw [← Nat.add_assoc, s.2, ← ih, Nat.add_right_comm]
    exact Nat.add_comm _ _

/-- The list without its first knot. -/
noncomputable def tlW : List (UInt64 × UInt64) → List (UInt64 × UInt64)
  | [] => []
  | _ :: ws => ws

theorem tailWord_tl : ∀ l : List (UInt64 × UInt64), (tailWord l).toNat < 2 ^ 63 →
    (tailWord (tlW l)).toNat < 2 ^ 63
  | [], h => h
  | w :: ws, h => (tailStepWord_exact (tailWord ws) w.1 w.2 h).1

/-! ## 2. The tail of the profile on a whole cell -/

/-- The knot of a pair of words in the field: positive part minus negative part. -/
noncomputable def knotF {α : Type} (F : OField α) (w : UInt64 × UInt64) : α :=
  F.sub (natCast F.toOrderedRing w.1.toNat) (natCast F.toOrderedRing w.2.toNat)

/-- The sum of the knots of a list. -/
noncomputable def sumF {α : Type} (F : OField α) : List (UInt64 × UInt64) → α
  | [] => F.zero
  | w :: ws => F.add (knotF F w) (sumF F ws)

/-- The first knot of a list, zero for the empty list. -/
noncomputable def headF {α : Type} (F : OField α) : List (UInt64 × UInt64) → α
  | [] => F.zero
  | w :: _ => knotF F w

/-- For a list `G_i, G_(i+1), ...` of knots of a piecewise linear even profile `g` on a grid of
    step `1 / K`, with `Z` the sum of all knots of the two-sided comb: the value at the point
    `(i + t) / K` of `2 Z ∫_x^∞ g`, a quadratic polynomial in `t` whose derivative is
    `-2 ((1 - t) G_i + t G_(i+1))`. -/
noncomputable def tailQ {α : Type} (F : OField α) (l : List (UInt64 × UInt64)) (t : α) : α :=
  F.add (F.sub (F.add (sumF F l) (sumF F (tlW l))) (F.mul (F.mul (natCast F.toOrderedRing 2) (headF F l)) t))
    (F.mul (F.sub (headF F l) (headF F (tlW l))) (F.mul t t))

/-- A quadratic with nonnegative Bernstein coefficients `A + B, 2 B, B + C` on the unit interval. -/
theorem bern_nonneg {α : Type} (F : OField α) {A B C t : α} (hA : F.le F.zero A) (hB : F.le F.zero B)
    (hC : F.le F.zero C) (h0 : F.le F.zero t) (h1 : F.le t F.one) :
    F.le F.zero (F.add (F.sub (F.add A B) (F.mul (F.mul (natCast F.toOrderedRing 2) (F.sub A B)) t))
      (F.mul (F.sub (F.sub A B) (F.sub B C)) (F.mul t t))) := by
  have hs : F.le F.zero (F.sub F.one t) := F.nonneg_sub_of_le h1
  have hAB : F.le F.zero (F.add A B) := by
    have u := add_le_add F.toOrderedRing hA hB
    rw [F.zero_add] at u
    exact u
  have hBC : F.le F.zero (F.add B C) := by
    have u := add_le_add F.toOrderedRing hB hC
    rw [F.zero_add] at u
    exact u
  have t1 := F.mul_nonneg (F.mul_nonneg hs hs) hAB
  have t2 := F.mul_nonneg (cast_nonneg F.toOrderedRing (f01 F) 4) (F.mul_nonneg (F.mul_nonneg h0 hs) hB)
  have t3 := F.mul_nonneg (F.mul_nonneg h0 h0) hBC
  have u := add_le_add F.toOrderedRing (add_le_add F.toOrderedRing t1 t2) t3
  rw [F.zero_add, F.zero_add] at u
  have e : F.add (F.sub (F.add A B) (F.mul (F.mul (natCast F.toOrderedRing 2) (F.sub A B)) t))
      (F.mul (F.sub (F.sub A B) (F.sub B C)) (F.mul t t)) =
      F.add (F.add (F.mul (F.mul (F.sub F.one t) (F.sub F.one t)) (F.add A B))
          (F.mul (natCast F.toOrderedRing 4) (F.mul (F.mul t (F.sub F.one t)) B)))
        (F.mul (F.mul t t) (F.add B C)) :=
    (Core.RingNF.ring_eq F.toCRing [A, B, C, t] (E.a (E.s (E.a (E.v 0) (E.v 1)) (E.m (E.m (E.n 2) (E.s (E.v 0) (E.v 1))) (E.v 3))) (E.m (E.s (E.s (E.v 0) (E.v 1)) (E.s (E.v 1) (E.v 2))) (E.m (E.v 3) (E.v 3)))) (E.a (E.a (E.m (E.m (E.s E.o (E.v 3)) (E.s E.o (E.v 3))) (E.a (E.v 0) (E.v 1))) (E.m (E.n 4) (E.m (E.m (E.v 3) (E.s E.o (E.v 3))) (E.v 1)))) (E.m (E.m (E.v 3) (E.v 3)) (E.a (E.v 1) (E.v 2)))) (by decide +kernel))
  rw [e]
  exact u

/-- An accepted tail is the sum of the knots in the field. -/
theorem sumF_cast {α : Type} (F : OField α) : ∀ l : List (UInt64 × UInt64), (tailWord l).toNat < 2 ^ 63 →
    sumF F l = natCast F.toOrderedRing (tailWord l).toNat
  | [], _ => rfl
  | w :: ws, h => by
    have s := tailStepWord_exact (tailWord ws) w.1 w.2 h
    have e := congrArg (natCast F.toOrderedRing) s.2
    rw [cast_add, cast_add] at e
    show F.add (F.sub (natCast F.toOrderedRing w.1.toNat) (natCast F.toOrderedRing w.2.toNat)) (sumF F ws) = _
    rw [sumF_cast F ws s.1]
    have e1 : F.add (F.sub (natCast F.toOrderedRing w.1.toNat) (natCast F.toOrderedRing w.2.toNat))
        (natCast F.toOrderedRing (tailWord ws).toNat) =
        F.sub (F.add (natCast F.toOrderedRing (tailWord ws).toNat) (natCast F.toOrderedRing w.1.toNat))
          (natCast F.toOrderedRing w.2.toNat) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing w.1.toNat, natCast F.toOrderedRing w.2.toNat, natCast F.toOrderedRing (tailWord ws).toNat] (E.a (E.s (E.v 0) (E.v 1)) (E.v 2)) (E.s (E.a (E.v 2) (E.v 0)) (E.v 1)) (by decide +kernel))
    rw [e1, ← e]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (tailStepWord (tailWord ws) w.1 w.2).toNat, natCast F.toOrderedRing w.2.toNat] (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (E.v 0) (by decide +kernel))

/-- The first knot is the difference of two tails. -/
theorem headF_cast {α : Type} (F : OField α) : ∀ l : List (UInt64 × UInt64), (tailWord l).toNat < 2 ^ 63 →
    headF F l = F.sub (natCast F.toOrderedRing (tailWord l).toNat)
      (natCast F.toOrderedRing (tailWord (tlW l)).toNat)
  | [], _ => (F.sub_self F.zero).symm
  | w :: ws, h => by
    have s := tailStepWord_exact (tailWord ws) w.1 w.2 h
    show knotF F w = F.sub (natCast F.toOrderedRing (tailWord (w :: ws)).toNat)
      (natCast F.toOrderedRing (tailWord ws).toNat)
    rw [← sumF_cast F (w :: ws) h, ← sumF_cast F ws s.1]
    exact (Core.RingNF.ring_eq F.toCRing [knotF F w, sumF F ws] (E.v 0) (E.s (E.a (E.v 0) (E.v 1)) (E.v 1)) (by decide +kernel))

/-- M7. From the word to the continuum: if the kernel accepts the tail of a list of knots, the
    tail integral of the profile is nonnegative at every point of the first cell. -/
theorem cell_nonneg {α : Type} (F : OField α) (l : List (UInt64 × UInt64))
    (h : (tailWord l).toNat < 2 ^ 63) (t : α) (h0 : F.le F.zero t) (h1 : F.le t F.one) :
    F.le F.zero (tailQ F l t) := by
  have h2 := tailWord_tl l h
  unfold tailQ
  rw [sumF_cast F l h, sumF_cast F (tlW l) h2, headF_cast F l h, headF_cast F (tlW l) h2]
  exact bern_nonneg F (cast_nonneg F.toOrderedRing (f01 F) _) (cast_nonneg F.toOrderedRing (f01 F) _)
    (cast_nonneg F.toOrderedRing (f01 F) _) h0 h1

/-- `2 Z ∫_x^∞ g` on the half-line: the point `x`, in units of the grid step, lies in the first cell
    when `x ≤ 1` and otherwise in a later one. -/
noncomputable def tailFn {α : Type} (F : OField α) : List (UInt64 × UInt64) → α → α
  | [], _ => F.zero
  | w :: ws, x =>
    match F.leB x F.one with
    | true => tailQ F (w :: ws) x
    | false => tailFn F ws (F.sub x F.one)

/-- M7. One run of the kernel over a list of knots gives the pair inequality on the whole
    half-line: the tail integral of the profile is nonnegative at every point. -/
theorem words_tail_nonneg {α : Type} (F : OField α) : ∀ l : List (UInt64 × UInt64),
    (tailWord l).toNat < 2 ^ 63 → ∀ x : α, F.le F.zero x → F.le F.zero (tailFn F l x)
  | [], _, _, _ => F.le_refl _
  | w :: ws, h, x, h0 => by
    show F.le F.zero (match F.leB x F.one with
      | true => tailQ F (w :: ws) x
      | false => tailFn F ws (F.sub x F.one))
    cases e : F.leB x F.one with
    | true => exact cell_nonneg F (w :: ws) h x h0 (F.leB_le x F.one e)
    | false =>
      have h1 : F.le F.one x := Or.elim (F.total x F.one)
        (fun hx => Bool.noConfusion ((F.le_leB x F.one hx).symm.trans e)) id
      exact words_tail_nonneg F ws (tailWord_tl (w :: ws) h) (F.sub x F.one) (F.nonneg_sub_of_le h1)

theorem sumF_tl {α : Type} (F : OField α) : ∀ l : List (UInt64 × UInt64),
    sumF F l = F.add (headF F l) (sumF F (tlW l))
  | [] => (F.zero_add F.zero).symm
  | _ :: _ => rfl

/-- M4. The pieces of the tail fit together: its value at the right end of a cell is its value at
    the left end of the next cell. -/
theorem tailQ_join {α : Type} (F : OField α) (l : List (UInt64 × UInt64)) :
    tailQ F l F.one = tailQ F (tlW l) F.zero := by
  unfold tailQ
  rw [sumF_tl F l, sumF_tl F (tlW l)]
  exact (Core.RingNF.ring_eq F.toCRing [headF F l, headF F (tlW l), sumF F (tlW (tlW l)), headF F (tlW (tlW l))] (E.a (E.s (E.a (E.a (E.v 0) (E.a (E.v 1) (E.v 2))) (E.a (E.v 1) (E.v 2))) (E.m (E.m (E.n 2) (E.v 0)) E.o)) (E.m (E.s (E.v 0) (E.v 1)) (E.m E.o E.o))) (E.a (E.s (E.a (E.a (E.v 1) (E.v 2)) (E.v 2)) (E.m (E.m (E.n 2) (E.v 1)) E.z)) (E.m (E.s (E.v 1) (E.v 3)) (E.m E.z E.z))) (by decide +kernel))

/-- M2. The test of the kernel cannot be dropped: the comb with the knots `1, -2` has a negative
    tail, and its tail integral is `-2` at the first grid point. -/
theorem negative_tail_fails {α : Type} (F : OField α) :
    tailQ F [(1, 0), (0, 2)] F.one = F.neg (natCast F.toOrderedRing 2) :=
  (Core.RingNF.ring_eq F.toCRing [] (E.a (E.s (E.a (E.a (E.s (E.a E.z E.o) E.z) (E.a (E.s E.z (E.n 2)) E.z)) (E.a (E.s E.z (E.n 2)) E.z)) (E.m (E.m (E.n 2) (E.s (E.a E.z E.o) E.z)) E.o)) (E.m (E.s (E.s (E.a E.z E.o) E.z) (E.s E.z (E.n 2))) (E.m E.o E.o))) (E.g (E.n 2)) (by decide +kernel))

/-- M2. The kernel rejects that comb. -/
theorem negative_tail_rejected : tailWord [(1, 0), (0, 2)] = 18446744073709551615 := by decide +kernel

/-! ## 3. The value of a comb -/

/-- The positive part of the first knot. -/
noncomputable def headP : List (UInt64 × UInt64) → Nat
  | [] => 0
  | w :: _ => w.1.toNat

/-- The negative part of the first knot. -/
noncomputable def headQ : List (UInt64 × UInt64) → Nat
  | [] => 0
  | w :: _ => w.2.toNat

/-- `Σ (k + j)² p_j`: the second moment of the positive parts, the first knot at `k`. -/
noncomputable def posMom : Nat → List (UInt64 × UInt64) → Nat
  | _, [] => 0
  | k, w :: ws => k * k * w.1.toNat + posMom (k + 1) ws

/-- The second moment of the negative parts. -/
noncomputable def negMom : Nat → List (UInt64 × UInt64) → Nat
  | _, [] => 0
  | k, w :: ws => k * k * w.2.toNat + negMom (k + 1) ws

/-- The second moment `Σ (k + j)² G_j` of the knots in the field. -/
noncomputable def momF {α : Type} (F : OField α) : Nat → List (UInt64 × UInt64) → α
  | _, [] => F.zero
  | k, w :: ws => F.add (F.mul (natCast F.toOrderedRing (k * k)) (knotF F w)) (momF F (k + 1) ws)

theorem sumF_split {α : Type} (F : OField α) : ∀ l : List (UInt64 × UInt64),
    sumF F l = F.sub (natCast F.toOrderedRing (posSum l)) (natCast F.toOrderedRing (negSum l))
  | [] => (F.sub_self F.zero).symm
  | w :: ws => by
    show F.add (F.sub (natCast F.toOrderedRing w.1.toNat) (natCast F.toOrderedRing w.2.toNat)) (sumF F ws) =
      F.sub (natCast F.toOrderedRing (w.1.toNat + posSum ws)) (natCast F.toOrderedRing (w.2.toNat + negSum ws))
    rw [sumF_split F ws, cast_add, cast_add]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing w.1.toNat, natCast F.toOrderedRing w.2.toNat, natCast F.toOrderedRing (posSum ws), natCast F.toOrderedRing (negSum ws)] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.s (E.a (E.v 0) (E.v 2)) (E.a (E.v 1) (E.v 3))) (by decide +kernel))

theorem headF_split {α : Type} (F : OField α) : ∀ l : List (UInt64 × UInt64),
    headF F l = F.sub (natCast F.toOrderedRing (headP l)) (natCast F.toOrderedRing (headQ l))
  | [] => (F.sub_self F.zero).symm
  | _ :: _ => rfl

theorem momF_split {α : Type} (F : OField α) : ∀ (l : List (UInt64 × UInt64)) (k : Nat),
    momF F k l = F.sub (natCast F.toOrderedRing (posMom k l)) (natCast F.toOrderedRing (negMom k l))
  | [], _ => (F.sub_self F.zero).symm
  | w :: ws, k => by
    show F.add (F.mul (natCast F.toOrderedRing (k * k))
        (F.sub (natCast F.toOrderedRing w.1.toNat) (natCast F.toOrderedRing w.2.toNat))) (momF F (k + 1) ws) =
      F.sub (natCast F.toOrderedRing (k * k * w.1.toNat + posMom (k + 1) ws))
        (natCast F.toOrderedRing (k * k * w.2.toNat + negMom (k + 1) ws))
    rw [momF_split F ws (k + 1), cast_add F.toOrderedRing (k * k * w.1.toNat) (posMom (k + 1) ws),
      cast_add F.toOrderedRing (k * k * w.2.toNat) (negMom (k + 1) ws),
      cast_mul F.toOrderedRing (k * k) w.1.toNat, cast_mul F.toOrderedRing (k * k) w.2.toNat]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (k * k), natCast F.toOrderedRing w.1.toNat, natCast F.toOrderedRing w.2.toNat, natCast F.toOrderedRing (posMom (k + 1) ws), natCast F.toOrderedRing (negMom (k + 1) ws)] (E.a (E.m (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.v 3) (E.v 4))) (E.s (E.a (E.m (E.v 0) (E.v 1)) (E.v 3)) (E.a (E.m (E.v 0) (E.v 2)) (E.v 4))) (by decide +kernel))

/-- For the profile `g` with the knots `K G_i / Z` on the grid `i / K`: the numerator of
    `g(0) + (3/4) ∫ x² g(x) dx = (8 K³ G_0 + Z + 12 Σ i² G_i) / (8 K² Z)`. -/
noncomputable def valNum {α : Type} (F : OField α) (K : Nat) (l : List (UInt64 × UInt64)) : α :=
  F.add (F.add (F.mul (natCast F.toOrderedRing (8 * K * K * K)) (headF F l)) (F.add (sumF F l) (sumF F (tlW l))))
    (F.mul (natCast F.toOrderedRing 12) (momF F 0 l))

/-- The denominator `8 K² Z`. -/
noncomputable def valDen {α : Type} (F : OField α) (K : Nat) (l : List (UInt64 × UInt64)) : α :=
  F.mul (natCast F.toOrderedRing (8 * K * K)) (F.add (sumF F l) (sumF F (tlW l)))

/-- The positive and the negative part of the numerator and of the denominator. -/
noncomputable def numP (K : Nat) (l : List (UInt64 × UInt64)) : Nat :=
  8 * K * K * K * headP l + (posSum l + posSum (tlW l)) + 12 * posMom 0 l

noncomputable def numQ (K : Nat) (l : List (UInt64 × UInt64)) : Nat :=
  8 * K * K * K * headQ l + (negSum l + negSum (tlW l)) + 12 * negMom 0 l

noncomputable def denP (K : Nat) (l : List (UInt64 × UInt64)) : Nat := 8 * K * K * (posSum l + posSum (tlW l))

noncomputable def denQ (K : Nat) (l : List (UInt64 × UInt64)) : Nat := 8 * K * K * (negSum l + negSum (tlW l))

theorem num_parts {α : Type} (F : OField α) (k hp hq sp sq tp tq mp mq : Nat) :
    F.add (F.add (F.mul (natCast F.toOrderedRing k) (F.sub (natCast F.toOrderedRing hp) (natCast F.toOrderedRing hq)))
        (F.add (F.sub (natCast F.toOrderedRing sp) (natCast F.toOrderedRing sq))
          (F.sub (natCast F.toOrderedRing tp) (natCast F.toOrderedRing tq))))
      (F.mul (natCast F.toOrderedRing 12) (F.sub (natCast F.toOrderedRing mp) (natCast F.toOrderedRing mq))) =
    F.sub (natCast F.toOrderedRing (k * hp + (sp + tp) + 12 * mp))
      (natCast F.toOrderedRing (k * hq + (sq + tq) + 12 * mq)) := by
  rw [cast_add F.toOrderedRing (k * hp + (sp + tp)) (12 * mp), cast_add F.toOrderedRing (k * hp) (sp + tp),
    cast_add F.toOrderedRing sp tp, cast_mul F.toOrderedRing k hp, cast_mul F.toOrderedRing 12 mp,
    cast_add F.toOrderedRing (k * hq + (sq + tq)) (12 * mq), cast_add F.toOrderedRing (k * hq) (sq + tq),
    cast_add F.toOrderedRing sq tq, cast_mul F.toOrderedRing k hq, cast_mul F.toOrderedRing 12 mq]
  exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing k, natCast F.toOrderedRing hp, natCast F.toOrderedRing hq, natCast F.toOrderedRing sp, natCast F.toOrderedRing sq, natCast F.toOrderedRing tp, natCast F.toOrderedRing tq, natCast F.toOrderedRing mp, natCast F.toOrderedRing mq] (E.a (E.a (E.m (E.v 0) (E.s (E.v 1) (E.v 2))) (E.a (E.s (E.v 3) (E.v 4)) (E.s (E.v 5) (E.v 6)))) (E.m (E.n 12) (E.s (E.v 7) (E.v 8)))) (E.s (E.a (E.a (E.m (E.v 0) (E.v 1)) (E.a (E.v 3) (E.v 5))) (E.m (E.n 12) (E.v 7))) (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.a (E.v 4) (E.v 6))) (E.m (E.n 12) (E.v 8)))) (by decide +kernel))

theorem valNum_split {α : Type} (F : OField α) (K : Nat) (l : List (UInt64 × UInt64)) :
    valNum F K l = F.sub (natCast F.toOrderedRing (numP K l)) (natCast F.toOrderedRing (numQ K l)) := by
  unfold valNum
  rw [headF_split F l, sumF_split F l, sumF_split F (tlW l), momF_split F l 0]
  exact num_parts F (8 * K * K * K) (headP l) (headQ l) (posSum l) (negSum l) (posSum (tlW l)) (negSum (tlW l))
    (posMom 0 l) (negMom 0 l)

theorem den_parts {α : Type} (F : OField α) (k sp sq tp tq : Nat) :
    F.mul (natCast F.toOrderedRing k) (F.add (F.sub (natCast F.toOrderedRing sp) (natCast F.toOrderedRing sq))
        (F.sub (natCast F.toOrderedRing tp) (natCast F.toOrderedRing tq))) =
    F.sub (natCast F.toOrderedRing (k * (sp + tp))) (natCast F.toOrderedRing (k * (sq + tq))) := by
  rw [cast_mul F.toOrderedRing k (sp + tp), cast_mul F.toOrderedRing k (sq + tq), cast_add F.toOrderedRing sp tp,
    cast_add F.toOrderedRing sq tq]
  exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing k, natCast F.toOrderedRing sp, natCast F.toOrderedRing sq, natCast F.toOrderedRing tp, natCast F.toOrderedRing tq] (E.m (E.v 0) (E.a (E.s (E.v 1) (E.v 2)) (E.s (E.v 3) (E.v 4)))) (E.s (E.m (E.v 0) (E.a (E.v 1) (E.v 3))) (E.m (E.v 0) (E.a (E.v 2) (E.v 4)))) (by decide +kernel))

theorem valDen_split {α : Type} (F : OField α) (K : Nat) (l : List (UInt64 × UInt64)) :
    valDen F K l = F.sub (natCast F.toOrderedRing (denP K l)) (natCast F.toOrderedRing (denQ K l)) := by
  unfold valDen
  rw [sumF_split F l, sumF_split F (tlW l)]
  exact den_parts F (8 * K * K) (posSum l) (negSum l) (posSum (tlW l)) (negSum (tlW l))

/-- A comparison of two differences of natural numbers, with natural factors, in the field. -/
theorem lt_parts {α : Type} (F : OField α) (a b c d m n : Nat) (h : m * a + n * d < n * c + m * b) :
    Lt F (F.mul (natCast F.toOrderedRing m) (F.sub (natCast F.toOrderedRing a) (natCast F.toOrderedRing b)))
      (F.mul (natCast F.toOrderedRing n) (F.sub (natCast F.toOrderedRing c) (natCast F.toOrderedRing d))) :=
  fun hle => by
    apply cast_lt F h
    rw [cast_add, cast_add, cast_mul, cast_mul, cast_mul, cast_mul]
    have u := F.add_le_add_left (F.add (F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing d))
      (F.mul (natCast F.toOrderedRing m) (natCast F.toOrderedRing b))) hle
    have e1 : F.add (F.add (F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing d))
          (F.mul (natCast F.toOrderedRing m) (natCast F.toOrderedRing b)))
        (F.mul (natCast F.toOrderedRing n) (F.sub (natCast F.toOrderedRing c) (natCast F.toOrderedRing d))) =
        F.add (F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing c))
          (F.mul (natCast F.toOrderedRing m) (natCast F.toOrderedRing b)) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing a, natCast F.toOrderedRing b, natCast F.toOrderedRing c, natCast F.toOrderedRing d, natCast F.toOrderedRing m, natCast F.toOrderedRing n] (E.a (E.a (E.m (E.v 5) (E.v 3)) (E.m (E.v 4) (E.v 1))) (E.m (E.v 5) (E.s (E.v 2) (E.v 3)))) (E.a (E.m (E.v 5) (E.v 2)) (E.m (E.v 4) (E.v 1))) (by decide +kernel))
    have e2 : F.add (F.add (F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing d))
          (F.mul (natCast F.toOrderedRing m) (natCast F.toOrderedRing b)))
        (F.mul (natCast F.toOrderedRing m) (F.sub (natCast F.toOrderedRing a) (natCast F.toOrderedRing b))) =
        F.add (F.mul (natCast F.toOrderedRing m) (natCast F.toOrderedRing a))
          (F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing d)) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing a, natCast F.toOrderedRing b, natCast F.toOrderedRing c, natCast F.toOrderedRing d, natCast F.toOrderedRing m, natCast F.toOrderedRing n] (E.a (E.a (E.m (E.v 5) (E.v 3)) (E.m (E.v 4) (E.v 1))) (E.m (E.v 4) (E.s (E.v 0) (E.v 1)))) (E.a (E.m (E.v 4) (E.v 0)) (E.m (E.v 5) (E.v 3))) (by decide +kernel))
    rw [e1, e2] at u
    exact u

/-- M7. One comparison of natural numbers bounds the value of a comb by `n / m`. -/
theorem words_value_lt {α : Type} (F : OField α) (K m n : Nat) (l : List (UInt64 × UInt64))
    (h : m * numP K l + n * denQ K l < n * denP K l + m * numQ K l) :
    Lt F (F.mul (natCast F.toOrderedRing m) (valNum F K l)) (F.mul (natCast F.toOrderedRing n) (valDen F K l)) := by
  rw [valNum_split, valDen_split]
  exact lt_parts F (numP K l) (numQ K l) (denP K l) (denQ K l) m n h

/-! ## 4. The cosine transform of a comb -/

/-- `Σ_j G_j cos((k + j) θ)`. -/
noncomputable def cosSum {α : Type} {F : OField α} (T : TrigPair F) (θ : α) :
    Nat → List (UInt64 × UInt64) → α
  | _, [] => F.zero
  | k, w :: ws =>
    F.add (F.mul (knotF F w) (T.cos (F.mul (natCast F.toOrderedRing k) θ))) (cosSum T θ (k + 1) ws)

/-- The cosine transform `G_0 + 2 Σ_(i ≥ 1) G_i cos(i θ)` of the two-sided comb. The transform of
    the piecewise linear profile with these knots at the frequency `K θ` is this sum times
    `(sin(θ/2) / (θ/2))² / Z`. -/
noncomputable def combHat {α : Type} {F : OField α} (T : TrigPair F) (θ : α) (l : List (UInt64 × UInt64)) : α :=
  F.add (headF F l) (F.mul (natCast F.toOrderedRing 2) (cosSum T θ 1 (tlW l)))

/-- The knot of a pair of words as an integer. -/
noncomputable def knotZ (w : UInt64 × UInt64) : Int := ofRep (w.1.toNat, w.2.toNat)

theorem knotZ_cast {α : Type} (F : OField α) (w : UInt64 × UInt64) :
    intCast F.toOrderedRing (knotZ w) = knotF F w := cast_ofRep F.toOrderedRing (w.1.toNat, w.2.toNat)

/-- The entries `2 G_i` of the table of a comb, for the knots after the first. -/
noncomputable def tabRest : List (UInt64 × UInt64) → List (Nat × List Int × List Int)
  | [] => []
  | w :: ws => (1, [Int.add (knotZ w) (knotZ w)], []) :: tabRest ws

/-- The table of `G_0 + 2 Σ G_i cos(i θ)`. -/
noncomputable def cosTab : List (UInt64 × UInt64) → List (Nat × List Int × List Int)
  | [] => []
  | w :: ws => (0, [knotZ w], []) :: tabRest ws

theorem tsum_rest {α : Type} {F : OField α} (T : TrigPair F) (θ y : α) :
    ∀ (ws : List (UInt64 × UInt64)) (k : Nat),
    tsum T θ y k (tabRest ws) = F.mul (natCast F.toOrderedRing 2) (cosSum T θ (k + 1) ws)
  | [], _ => (F.mul_zero _).symm
  | w :: ws, k => by
    show F.add (F.sub
        (F.mul (F.add (intCast F.toOrderedRing (Int.add (knotZ w) (knotZ w))) (F.mul y F.zero))
          (T.cos (F.mul (natCast F.toOrderedRing (k + 1)) θ)))
        (F.mul F.zero (T.sin (F.mul (natCast F.toOrderedRing (k + 1)) θ))))
      (tsum T θ y (k + 1) (tabRest ws)) = _
    rw [tsum_rest T θ y ws (k + 1), cast_iadd, knotZ_cast]
    exact (Core.RingNF.ring_eq F.toCRing [knotF F w, y, T.cos (F.mul (natCast F.toOrderedRing (k + 1)) θ), T.sin (F.mul (natCast F.toOrderedRing (k + 1)) θ), cosSum T θ (k + 1 + 1) ws] (E.a (E.s (E.m (E.a (E.a (E.v 0) (E.v 0)) (E.m (E.v 1) E.z)) (E.v 2)) (E.m E.z (E.v 3))) (E.m (E.n 2) (E.v 4))) (E.m (E.n 2) (E.a (E.m (E.v 0) (E.v 2)) (E.v 4))) (by decide +kernel))

/-- The table of a comb is its cosine transform. -/
theorem tsum_comb {α : Type} {F : OField α} (T : TrigPair F) (θ y : α) : ∀ l : List (UInt64 × UInt64),
    tsum T θ y 0 (cosTab l) = combHat T θ l
  | [] => (Core.RingNF.ring_eq F.toCRing [] E.z (E.a E.z (E.m (E.n 2) E.z)) (by decide +kernel))
  | w :: ws => by
    show F.add (F.sub
        (F.mul (F.add (intCast F.toOrderedRing (knotZ w)) (F.mul y F.zero))
          (T.cos (F.mul (natCast F.toOrderedRing 0) θ)))
        (F.mul F.zero (T.sin (F.mul (natCast F.toOrderedRing 0) θ))))
      (tsum T θ y 0 (tabRest ws)) = F.add (knotF F w) (F.mul (natCast F.toOrderedRing 2) (cosSum T θ 1 ws))
    have e0 : T.cos (F.mul (natCast F.toOrderedRing 0) θ) = F.one := by
      show T.cos (F.mul F.zero θ) = F.one
      rw [F.zero_mul]
      exact cos_zero T
    rw [tsum_rest T θ y ws 0, knotZ_cast, e0]
    exact (Core.RingNF.ring_eq F.toCRing [knotF F w, y, T.sin (F.mul (natCast F.toOrderedRing 0) θ), cosSum T θ 1 ws] (E.a (E.s (E.m (E.a (E.v 0) (E.m (E.v 1) E.z)) E.o) (E.m E.z (E.v 2))) (E.m (E.n 2) (E.v 3))) (E.a (E.v 0) (E.m (E.n 2) (E.v 3))) (by decide +kernel))

/-- A list of zeros. -/
noncomputable def zerosI : Nat → List Int
  | 0 => []
  | n + 1 => Int.ofNat 0 :: zerosI n

/-- M7. One integer test of a factor `h` gives the positive definiteness of a comb: its cosine
    transform is nonnegative at every frequency. -/
theorem words_fourier_nonneg {α : Type} {F : OField α} (T : TrigPair F) (N wd sh c : Nat) (h : List Int)
    (l : List (UInt64 × UInt64))
    (ok : colsOk N wd 1 (shTab 0 (cosTab l)) [(h, zerosI (N + 1), sh, c)] = true) (θ : α)
    (hθ : F.le F.zero θ) : F.le F.zero (combHat T θ l) := by
  rw [← tsum_comb T θ θ l]
  exact circle_sound T N wd 1 0 (cosTab l) [(h, zerosI (N + 1), sh, c)] ok θ hθ

/-! ## 5. The certificate of the flat density -/

/-- The knots `G_0, ..., G_111` of the profile on the grid `i / 32`, innermost first, each as
    its positive and its negative part. -/
noncomputable def flatW : List (UInt64 × UInt64) :=
  [(134217728, 0), (134077633, 0), (133665683, 0), (132982636, 0), (132033077, 0), (130823331, 0),
   (129361281, 0), (127656294, 0), (125718965, 0), (123561088, 0), (121195413, 0), (118635539, 0),
   (115895689, 0), (112990653, 0), (109935554, 0), (106745775, 0), (103436727, 0), (100023866, 0),
   (96522628, 0), (92948281, 0), (89315722, 0), (85639573, 0), (81933971, 0), (78212571, 0),
   (74488516, 0), (70774319, 0), (67081979, 0), (63422814, 0), (59807538, 0), (56246264, 0),
   (52748465, 0), (49323026, 0), (45978170, 0), (42721581, 0), (39560342, 0), (36500989, 0),
   (33549479, 0), (30711197, 0), (27991014, 0), (25393207, 0), (22921511, 0), (20579042, 0),
   (18368313, 0), (16291181, 0), (14348831, 0), (12541726, 0), (10869620, 0), (9331503, 0),
   (7925678, 0), (6649650, 0), (5500206, 0), (4473388, 0), (3564559, 0), (2768465, 0),
   (2079210, 0), (1490422, 0), (995352, 0), (586874, 0), (257603, 0), (0, 0),
   (0, 193600), (0, 330847), (0, 419190), (0, 465877), (0, 477841), (0, 461608),
   (0, 423279), (0, 368419), (0, 302119), (0, 228883), (0, 152646), (0, 76767),
   (0, 4046), (63271, 0), (123433, 0), (175199, 0), (217756, 0), (250735, 0),
   (274094, 0), (288135, 0), (293451, 0), (290840, 0), (281290, 0), (265869, 0),
   (245785, 0), (222253, 0), (196497, 0), (169652, 0), (142750, 0), (116768, 0),
   (92451, 0), (70443, 0), (51189, 0), (34952, 0), (21865, 0), (11813, 0),
   (4630, 0), (0, 0), (0, 2548), (0, 3533), (0, 3383), (0, 2524),
   (0, 1298), (0, 24), (1093, 0), (1903, 0), (2357, 0), (2422, 0),
   (2188, 0), (1726, 0), (1152, 0), (527, 0)]

/-- The integers `h_0, ..., h_111` of the factor: `4^32 · 2 T = |h|² + c + R` on the circle. -/
noncomputable def flatH : List Int :=
  [Int.ofNat 35730005627, Int.ofNat 37588087729, Int.ofNat 16799644995, Int.negSucc 9066372908,
   Int.negSucc 35049784843, Int.negSucc 54349536331, Int.negSucc 66676398833, Int.negSucc 65004227579,
   Int.negSucc 50909905377, Int.negSucc 23331581412, Int.ofNat 14816779749, Int.ofNat 63357682442,
   Int.ofNat 116122061801, Int.ofNat 170908422671, Int.ofNat 221720379766, Int.ofNat 269901789659,
   Int.ofNat 310259529897, Int.ofNat 332089017818, Int.ofNat 328637811345, Int.ofNat 305011068584,
   Int.ofNat 256990960406, Int.ofNat 189046068507, Int.ofNat 104520275466, Int.ofNat 5548457675,
   Int.negSucc 99648881960, Int.negSucc 212198532861, Int.negSucc 324062212845, Int.negSucc 431161538277,
   Int.negSucc 531947199608, Int.negSucc 621057196305, Int.negSucc 695871553922, Int.negSucc 748678296082,
   Int.negSucc 778968948348, Int.negSucc 783399714376, Int.negSucc 760668521988, Int.negSucc 707427246025,
   Int.negSucc 620036110165, Int.negSucc 499779161370, Int.negSucc 343878849965, Int.negSucc 152936095390,
   Int.ofNat 74691635629, Int.ofNat 337537408138, Int.ofNat 635734331603, Int.ofNat 968474756628,
   Int.ofNat 1334963565224, Int.ofNat 1733425572443, Int.ofNat 2163367922704, Int.ofNat 2617731284261,
   Int.ofNat 3095075204221, Int.ofNat 3590370946904, Int.ofNat 4100444668028, Int.ofNat 4620706709561,
   Int.ofNat 5143954043692, Int.ofNat 5668907084083, Int.ofNat 6189154718791, Int.ofNat 6694957919405,
   Int.ofNat 7182628422951, Int.ofNat 7649873066654, Int.ofNat 8093303656561, Int.ofNat 8515370057424,
   Int.ofNat 8917551637985, Int.ofNat 9293979399061, Int.ofNat 9644067654606, Int.ofNat 9967990913617,
   Int.ofNat 10264230107454, Int.ofNat 10534995833686, Int.ofNat 10778676797135, Int.ofNat 11000896947335,
   Int.ofNat 11202244083487, Int.ofNat 11384726784167, Int.ofNat 11548027940144, Int.ofNat 11693315487398,
   Int.ofNat 11820831524359, Int.ofNat 11932074790581, Int.ofNat 12025179166558, Int.ofNat 12101032510030,
   Int.ofNat 12155871948536, Int.ofNat 12189929426212, Int.ofNat 12199622537714, Int.ofNat 12180600255315,
   Int.ofNat 12131582834600, Int.ofNat 12049144709118, Int.ofNat 11934872745871, Int.ofNat 11783703453527,
   Int.ofNat 11595872640641, Int.ofNat 11370302708209, Int.ofNat 11108788658739, Int.ofNat 10813583709592,
   Int.ofNat 10481253412066, Int.ofNat 10118383683174, Int.ofNat 9723680631058, Int.ofNat 9300553007269,
   Int.ofNat 8852587269925, Int.ofNat 8379471898296, Int.ofNat 7890505196545, Int.ofNat 7384386594606,
   Int.ofNat 6865924155030, Int.ofNat 6344277241234, Int.ofNat 5825373548851, Int.ofNat 5304851073910,
   Int.ofNat 4785422763714, Int.ofNat 4268026823911, Int.ofNat 3760671413700, Int.ofNat 3266147640429,
   Int.ofNat 2791233628138, Int.ofNat 2339566439407, Int.ofNat 1919962585227, Int.ofNat 1532830377473,
   Int.ofNat 1184375135650, Int.ofNat 877206163231, Int.ofNat 617053769578, Int.ofNat 544160794617]

noncomputable def flatC : Nat := 4611700826650440193

theorem flat_fourier_nonneg {α : Type} {F : OField α} (T : TrigPair F) (θ : α) (hθ : F.le F.zero θ) :
    F.le F.zero (combHat T θ flatW) :=
  words_fourier_nonneg T 111 100 32 flatC flatH flatW (by decide +kernel) θ hθ

theorem flat_tail_nonneg {α : Type} (F : OField α) (x : α) (h0 : F.le F.zero x) :
    F.le F.zero (tailFn F flatW x) :=
  words_tail_nonneg F flatW (by decide +kernel) x h0

theorem flat_value_lt {α : Type} (F : OField α) :
    Lt F (F.mul (natCast F.toOrderedRing 50000) (valNum F 32 flatW))
      (F.mul (natCast F.toOrderedRing 44923) (valDen F 32 flatW)) :=
  words_value_lt F 32 50000 44923 flatW (by decide +kernel)

theorem flat_mass_pos {α : Type} (F : OField α) : Lt F F.zero (valDen F 32 flatW) := by
  rw [valDen_split]
  exact sub_pos F (cast_lt F (by decide +kernel))

/-! ## 6. The radius factor `(4π/3)^(1/3)` -/

theorem cube_le {α : Type} (F : OField α) {a b : α} (h0 : F.le F.zero a) (hab : F.le a b) :
    F.le (F.mul a (F.mul a a)) (F.mul b (F.mul b b)) :=
  mul_le_mul_nn F h0 hab (F.mul_nonneg h0 h0) (mul_le_mul_nn F h0 hab h0 hab)

/-- From an upper bound `D h < qn` for `h` to an upper bound `B c < b` for an element `c` with
    `3 c³ = 8 h`, when `8 B³ qn ≤ 3 D b³`. -/
theorem root3_lt {α : Type} (F : OField α) (D qn B b : Nat) (h c : α)
    (hc : F.mul (natCast F.toOrderedRing 3) (F.mul c (F.mul c c)) = F.mul (natCast F.toOrderedRing 8) h)
    (hpi : Lt F (F.mul (natCast F.toOrderedRing D) h) (natCast F.toOrderedRing qn))
    (hB : 0 < 8 * (B * B * B)) (hn : 8 * (B * B * B) * qn ≤ 3 * D * (b * b * b)) :
    Lt F (F.mul (natCast F.toOrderedRing B) c) (natCast F.toOrderedRing b) := fun hle => by
  apply hpi
  apply le_of_scaled F (cast_pos_of F (8 * (B * B * B)) hB)
  have h1 := cast_le F.toOrderedRing (f01 F) hn
  rw [cast_mul F.toOrderedRing (8 * (B * B * B)) qn] at h1
  have h4 := mul_le_mul_left F.toOrderedRing (cast_nonneg F.toOrderedRing (f01 F) (3 * D))
    (cube_le F (cast_nonneg F.toOrderedRing (f01 F) b) hle)
  have e2 : natCast F.toOrderedRing (3 * D * (b * b * b)) = F.mul (natCast F.toOrderedRing (3 * D))
      (F.mul (natCast F.toOrderedRing b) (F.mul (natCast F.toOrderedRing b) (natCast F.toOrderedRing b))) := by
    rw [cast_mul F.toOrderedRing (3 * D) (b * b * b), cast_mul F.toOrderedRing (b * b) b,
      cast_mul F.toOrderedRing b b]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing (3 * D), natCast F.toOrderedRing b] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 1)) (E.v 1))) (E.m (E.v 0) (E.m (E.v 1) (E.m (E.v 1) (E.v 1)))) (by decide +kernel))
  have e3 : F.mul (natCast F.toOrderedRing (3 * D)) (F.mul (F.mul (natCast F.toOrderedRing B) c)
        (F.mul (F.mul (natCast F.toOrderedRing B) c) (F.mul (natCast F.toOrderedRing B) c))) =
      F.mul (natCast F.toOrderedRing (8 * (B * B * B))) (F.mul (natCast F.toOrderedRing D) h) := by
    rw [cast_mul F.toOrderedRing 3 D, cast_mul F.toOrderedRing 8 (B * B * B), cast_mul F.toOrderedRing (B * B) B,
      cast_mul F.toOrderedRing B B]
    have a1 : F.mul (F.mul (natCast F.toOrderedRing 3) (natCast F.toOrderedRing D))
          (F.mul (F.mul (natCast F.toOrderedRing B) c)
            (F.mul (F.mul (natCast F.toOrderedRing B) c) (F.mul (natCast F.toOrderedRing B) c))) =
        F.mul (F.mul (natCast F.toOrderedRing D)
            (F.mul (F.mul (natCast F.toOrderedRing B) (natCast F.toOrderedRing B)) (natCast F.toOrderedRing B)))
          (F.mul (natCast F.toOrderedRing 3) (F.mul c (F.mul c c))) :=
      (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing 3, natCast F.toOrderedRing D, natCast F.toOrderedRing B, c] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.m (E.v 2) (E.v 3)) (E.m (E.m (E.v 2) (E.v 3)) (E.m (E.v 2) (E.v 3))))) (E.m (E.m (E.v 1) (E.m (E.m (E.v 2) (E.v 2)) (E.v 2))) (E.m (E.v 0) (E.m (E.v 3) (E.m (E.v 3) (E.v 3))))) (by decide +kernel))
    rw [a1, hc]
    exact (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing 8, natCast F.toOrderedRing D, natCast F.toOrderedRing B, h] (E.m (E.m (E.v 1) (E.m (E.m (E.v 2) (E.v 2)) (E.v 2))) (E.m (E.v 0) (E.v 3))) (E.m (E.m (E.v 0) (E.m (E.m (E.v 2) (E.v 2)) (E.v 2))) (E.m (E.v 1) (E.v 3))) (by decide +kernel))
  rw [e2] at h1
  rw [e3] at h4
  exact F.le_trans h1 h4

/-- From `B x < b` to `m x < n` when `m b < n B`. -/
theorem scale_lt {α : Type} (F : OField α) (x : α) (B b m n : Nat)
    (hx : Lt F (F.mul (natCast F.toOrderedRing B) x) (natCast F.toOrderedRing b)) (hn : m * b < n * B) :
    Lt F (F.mul (natCast F.toOrderedRing m) x) (natCast F.toOrderedRing n) := fun hle => by
  apply cast_lt F hn
  rw [cast_mul F.toOrderedRing n B, cast_mul F.toOrderedRing m b]
  have h1 := mul_le_mul_left F.toOrderedRing (cast_nonneg F.toOrderedRing (f01 F) B) hle
  have h2 := mul_le_mul_left F.toOrderedRing (cast_nonneg F.toOrderedRing (f01 F) m) (lt_le F hx)
  have e1 : F.mul (natCast F.toOrderedRing B) (natCast F.toOrderedRing n) =
      F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing B) := F.mul_comm _ _
  have e2 : F.mul (natCast F.toOrderedRing B) (F.mul (natCast F.toOrderedRing m) x) =
      F.mul (natCast F.toOrderedRing m) (F.mul (natCast F.toOrderedRing B) x) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing B, natCast F.toOrderedRing m, x] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
  rw [e1, e2] at h1
  exact F.le_trans h1 h2

/-- The radius factor `c = (4π/3)^(1/3)`, an element with `3 c³ = 8 · (π/2)`, lies below
    `1.611992`. -/
theorem ion_lt {α : Type} {F : OField α} (T : TrigPair F) (c : α)
    (hc : F.mul (natCast F.toOrderedRing 3) (F.mul c (F.mul c c)) = F.mul (natCast F.toOrderedRing 8) T.halfPi) :
    Lt F (F.mul (natCast F.toOrderedRing 10000000) c) (natCast F.toOrderedRing 16119920) :=
  root3_lt F 1000000000 1570796327 10000000 16119920 T.halfPi c hc
    (halfPi_upper T 1000000000 40 8 1570796327 (Int.negSucc 225, Int.ofNat 1099511627776)
      (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- From `m N < n D` and `n p c < q m` to `p N c < q D`, for `D > 0` and `c ≥ 0`. -/
theorem chain_lt {α : Type} (F : OField α) {N Dn c : α} (m n p q : Nat) (hD : Lt F F.zero Dn)
    (hc0 : F.le F.zero c)
    (h1 : Lt F (F.mul (natCast F.toOrderedRing m) N) (F.mul (natCast F.toOrderedRing n) Dn))
    (h2 : Lt F (F.mul (natCast F.toOrderedRing (n * p)) c) (natCast F.toOrderedRing (q * m))) :
    Lt F (F.mul (F.mul (natCast F.toOrderedRing p) N) c) (F.mul (natCast F.toOrderedRing q) Dn) := fun hle => by
  apply h2
  apply le_of_scaled F hD
  rw [cast_mul F.toOrderedRing q m, cast_mul F.toOrderedRing n p]
  have a1 := mul_le_mul_left F.toOrderedRing (cast_nonneg F.toOrderedRing (f01 F) m) hle
  have a2 := mul_le_mul_left F.toOrderedRing
    (F.mul_nonneg (cast_nonneg F.toOrderedRing (f01 F) p) hc0) (lt_le F h1)
  have e1 : F.mul (natCast F.toOrderedRing m) (F.mul (natCast F.toOrderedRing q) Dn) =
      F.mul Dn (F.mul (natCast F.toOrderedRing q) (natCast F.toOrderedRing m)) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing m, natCast F.toOrderedRing q, Dn] (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 2) (E.m (E.v 1) (E.v 0))) (by decide +kernel))
  have e2 : F.mul (natCast F.toOrderedRing m) (F.mul (F.mul (natCast F.toOrderedRing p) N) c) =
      F.mul (F.mul (natCast F.toOrderedRing p) c) (F.mul (natCast F.toOrderedRing m) N) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing m, natCast F.toOrderedRing p, N, c] (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 2)) (E.v 3))) (E.m (E.m (E.v 1) (E.v 3)) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
  have e3 : F.mul (F.mul (natCast F.toOrderedRing p) c) (F.mul (natCast F.toOrderedRing n) Dn) =
      F.mul Dn (F.mul (F.mul (natCast F.toOrderedRing n) (natCast F.toOrderedRing p)) c) :=
    (Core.RingNF.ring_eq F.toCRing [natCast F.toOrderedRing p, c, natCast F.toOrderedRing n, Dn] (E.m (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.v 3) (E.m (E.m (E.v 2) (E.v 0)) (E.v 1))) (by decide +kernel))
  rw [e1, e2] at a1
  rw [e3] at a2
  exact F.le_trans a1 a2

/-- The flat-density constant: the value of the certified profile times `(4π/3)^(1/3)` lies below
    `1.448311`. -/
theorem flat_record {α : Type} {F : OField α} (T : TrigPair F) (c : α) (hc0 : F.le F.zero c)
    (hc : F.mul (natCast F.toOrderedRing 3) (F.mul c (F.mul c c)) = F.mul (natCast F.toOrderedRing 8) T.halfPi) :
    Lt F (F.mul (F.mul (natCast F.toOrderedRing 1000000) (valNum F 32 flatW)) c)
      (F.mul (natCast F.toOrderedRing 1448311) (valDen F 32 flatW)) :=
  chain_lt F 50000 44923 1000000 1448311 (flat_mass_pos F) hc0 (flat_value_lt F)
    (scale_lt F c 10000000 16119920 (44923 * 1000000) (1448311 * 50000) (ion_lt T c hc) (by decide +kernel))

/-! ## 7. The cloud of the bound for all densities -/

/-- The smaller of two elements. -/
noncomputable def minF {α : Type} (F : OField α) (a b : α) : α :=
  match F.leB a b with
  | true => a
  | false => b

theorem minF_le_right {α : Type} (F : OField α) (a b : α) : F.le (minF F a b) b := by
  unfold minF
  cases e : F.leB a b with
  | true => exact F.leB_le a b e
  | false => exact F.le_refl b

theorem not_leB {α : Type} (F : OField α) {a b : α} (e : F.leB a b = false) : F.le b a :=
  Or.elim (F.total a b) (fun h => Bool.noConfusion ((F.le_leB a b h).symm.trans e)) id

theorem minF_le_left {α : Type} (F : OField α) (a b : α) : F.le (minF F a b) a := by
  unfold minF
  cases e : F.leB a b with
  | true => exact F.le_refl a
  | false => exact not_leB F e

theorem minF_mono {α : Type} (F : OField α) {a a' : α} (b : α) (h : F.le a a') :
    F.le (minF F a b) (minF F a' b) := by
  unfold minF
  cases e1 : F.leB a b with
  | true =>
    cases e2 : F.leB a' b with
    | true => exact h
    | false => exact F.leB_le a b e1
  | false =>
    cases e2 : F.leB a' b with
    | true => exact F.le_trans (not_leB F e1) h
    | false => exact F.le_refl b

/-- The cloud of the bound for all densities, in the variable `u = 8 q` where `q` is the charge
    of the density `ρ(x)` in a ball around `x`: the cloud of `x` carries the charge
    `α(q) = 1 - p(q) / q` inside that ball, with `64 p(q) = cloudP u = min(u, 1) (8 - min(u, 1))`.
    So `α(q) = q` up to `q = 1/8` and `α(q) = 1 - 7 / (64 q)` beyond. -/
noncomputable def cloudP {α : Type} (F : OField α) (u : α) : α :=
  F.mul (minF F u F.one) (F.sub (natCast F.toOrderedRing 8) (minF F u F.one))

/-- `p` does not decrease. -/
theorem cloudP_mono {α : Type} (F : OField α) {a b : α} (h : F.le a b) : F.le (cloudP F a) (cloudP F b) := by
  have d := F.nonneg_sub_of_le (minF_mono F F.one h)
  have sa := F.nonneg_sub_of_le (minF_le_right F a F.one)
  have sb := F.nonneg_sub_of_le (minF_le_right F b F.one)
  have s6 := cast_nonneg F.toOrderedRing (f01 F) 6
  have s := add_le_add F.toOrderedRing (add_le_add F.toOrderedRing sa sb) s6
  rw [F.zero_add, F.zero_add] at s
  have t := F.mul_nonneg d s
  have e : F.mul (F.sub (minF F b F.one) (minF F a F.one))
      (F.add (F.add (F.sub F.one (minF F a F.one)) (F.sub F.one (minF F b F.one))) (natCast F.toOrderedRing 6)) =
      F.sub (cloudP F b) (cloudP F a) :=
    (Core.RingNF.ring_eq F.toCRing [minF F a F.one, minF F b F.one] (E.m (E.s (E.v 1) (E.v 0)) (E.a (E.a (E.s E.o (E.v 0)) (E.s E.o (E.v 1))) (E.n 6))) (E.s (E.m (E.v 1) (E.s (E.n 8) (E.v 1))) (E.m (E.v 0) (E.s (E.n 8) (E.v 0)))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing t

/-- The rearrangement inequality of the cloud: for charges `a, b` of two points,
    `p(a) b + p(b) a ≤ p(a) a + p(b) b`. -/
theorem cloud_rearrange {α : Type} (F : OField α) (a b : α) :
    F.le (F.add (F.mul (cloudP F a) b) (F.mul (cloudP F b) a))
      (F.add (F.mul (cloudP F a) a) (F.mul (cloudP F b) b)) := by
  apply le_of_sub_nonneg F.toOrderedRing
  cases F.total a b with
  | inl h =>
    have t := F.mul_nonneg (F.nonneg_sub_of_le h) (F.nonneg_sub_of_le (cloudP_mono F h))
    have e : F.mul (F.sub b a) (F.sub (cloudP F b) (cloudP F a)) =
        F.sub (F.add (F.mul (cloudP F a) a) (F.mul (cloudP F b) b))
          (F.add (F.mul (cloudP F a) b) (F.mul (cloudP F b) a)) :=
      (Core.RingNF.ring_eq F.toCRing [a, b, cloudP F a, cloudP F b] (E.m (E.s (E.v 1) (E.v 0)) (E.s (E.v 3) (E.v 2))) (E.s (E.a (E.m (E.v 2) (E.v 0)) (E.m (E.v 3) (E.v 1))) (E.a (E.m (E.v 2) (E.v 1)) (E.m (E.v 3) (E.v 0)))) (by decide +kernel))
    rw [e] at t
    exact t
  | inr h =>
    have t := F.mul_nonneg (F.nonneg_sub_of_le h) (F.nonneg_sub_of_le (cloudP_mono F h))
    have e : F.mul (F.sub a b) (F.sub (cloudP F a) (cloudP F b)) =
        F.sub (F.add (F.mul (cloudP F a) a) (F.mul (cloudP F b) b))
          (F.add (F.mul (cloudP F a) b) (F.mul (cloudP F b) a)) :=
      (Core.RingNF.ring_eq F.toCRing [a, b, cloudP F a, cloudP F b] (E.m (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.s (E.a (E.m (E.v 2) (E.v 0)) (E.m (E.v 3) (E.v 1))) (E.a (E.m (E.v 2) (E.v 1)) (E.m (E.v 3) (E.v 0)))) (by decide +kernel))
    rw [e] at t
    exact t

theorem minF_nonneg {α : Type} (F : OField α) {a b : α} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (minF F a b) := by
  unfold minF
  cases F.leB a b with
  | true => exact ha
  | false => exact hb

theorem eight_sub_nonneg {α : Type} (F : OField α) (u : α) :
    F.le F.zero (F.sub (natCast F.toOrderedRing 8) (minF F u F.one)) := by
  have t := add_le_add F.toOrderedRing (F.nonneg_sub_of_le (minF_le_right F u F.one))
    (cast_nonneg F.toOrderedRing (f01 F) 7)
  rw [F.zero_add] at t
  have e : F.add (F.sub F.one (minF F u F.one)) (natCast F.toOrderedRing 7) =
      F.sub (natCast F.toOrderedRing 8) (minF F u F.one) :=
    (Core.RingNF.ring_eq F.toCRing [minF F u F.one] (E.a (E.s E.o (E.v 0)) (E.n 7)) (E.s (E.n 8) (E.v 0)) (by decide +kernel))
  rw [e] at t
  exact t

/-- The cloud has a nonnegative charge outside every ball: `α ≤ 1`. -/
theorem cloudP_nonneg {α : Type} (F : OField α) {u : α} (h : F.le F.zero u) : F.le F.zero (cloudP F u) :=
  F.mul_nonneg (minF_nonneg F h (f01 F)) (eight_sub_nonneg F u)

/-- The cloud has a nonnegative charge inside every ball: `α ≥ 0`, that is `p(q) ≤ q`. -/
theorem cloudP_le {α : Type} (F : OField α) (u : α) :
    F.le (cloudP F u) (F.mul (natCast F.toOrderedRing 8) u) := by
  have t := add_le_add F.toOrderedRing
    (F.mul_nonneg (cast_nonneg F.toOrderedRing (f01 F) 8) (F.nonneg_sub_of_le (minF_le_left F u F.one)))
    (sq_nonneg F.toOrderedRing (fLinear F) (minF F u F.one))
  rw [F.zero_add] at t
  have e : F.add (F.mul (natCast F.toOrderedRing 8) (F.sub u (minF F u F.one)))
      (F.mul (minF F u F.one) (minF F u F.one)) = F.sub (F.mul (natCast F.toOrderedRing 8) u) (cloudP F u) :=
    (Core.RingNF.ring_eq F.toCRing [u, minF F u F.one] (E.a (E.m (E.n 8) (E.s (E.v 0) (E.v 1))) (E.m (E.v 1) (E.v 1))) (E.s (E.m (E.n 8) (E.v 0)) (E.m (E.v 1) (E.s (E.n 8) (E.v 1)))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing t

theorem min_ratio {α : Type} (F : OField α) {a b : α} (h0 : F.le F.zero a) (h : F.le a b) :
    F.le (F.mul a (minF F b F.one)) (F.mul b (minF F a F.one)) := by
  unfold minF
  cases e : F.leB a F.one with
  | true =>
    have t := mul_le_mul_left F.toOrderedRing h0 (minF_le_left F b F.one)
    rw [F.mul_comm a b] at t
    exact t
  | false =>
    have t := mul_le_mul_left F.toOrderedRing h0 (minF_le_right F b F.one)
    rw [F.mul_one] at t
    exact F.le_trans t (by
      rw [F.mul_one]
      exact h)

/-- The charge of the cloud inside a ball does not decrease with the ball: `α(a) ≤ α(b)` for
    `0 ≤ a ≤ b`, that is `a p(b) ≤ b p(a)`. -/
theorem cloud_cdf_mono {α : Type} (F : OField α) {a b : α} (h0 : F.le F.zero a) (h : F.le a b) :
    F.le (F.mul a (cloudP F b)) (F.mul b (cloudP F a)) := by
  have t1 := F.mul_nonneg (F.nonneg_sub_of_le (min_ratio F h0 h)) (eight_sub_nonneg F b)
  have t2 := F.mul_nonneg (F.mul_nonneg (F.le_trans h0 h) (minF_nonneg F h0 (f01 F)))
    (F.nonneg_sub_of_le (minF_mono F F.one h))
  have t := add_le_add F.toOrderedRing t1 t2
  rw [F.zero_add] at t
  have e : F.add (F.mul (F.sub (F.mul b (minF F a F.one)) (F.mul a (minF F b F.one)))
        (F.sub (natCast F.toOrderedRing 8) (minF F b F.one)))
      (F.mul (F.mul b (minF F a F.one)) (F.sub (minF F b F.one) (minF F a F.one))) =
      F.sub (F.mul b (cloudP F a)) (F.mul a (cloudP F b)) :=
    (Core.RingNF.ring_eq F.toCRing [a, b, minF F a F.one, minF F b F.one] (E.a (E.m (E.s (E.m (E.v 1) (E.v 2)) (E.m (E.v 0) (E.v 3))) (E.s (E.n 8) (E.v 3))) (E.m (E.m (E.v 1) (E.v 2)) (E.s (E.v 3) (E.v 2)))) (E.s (E.m (E.v 1) (E.m (E.v 2) (E.s (E.n 8) (E.v 2)))) (E.m (E.v 0) (E.m (E.v 3) (E.s (E.n 8) (E.v 3))))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing t

/-- M2. The cloud is the best of its family. A cloud that copies the density up to the charge
    `x³` and keeps `p` constant beyond gives the constant
    `γ(x) = (45/28) x² - (36/35) x⁵ + (9/28) / x`, and
    `(560/9) x (γ(x) - 81/80) = 100 x³ + 20 - 64 x⁶ - 63 x ≥ 0` for `0 ≤ x`, `2 x³ ≤ 1`, with
    equality at `x = 1/2`. -/
theorem cloud_optimal {α : Type} (F : OField α) (x : α) (h0 : F.le F.zero x)
    (h3 : F.le (F.mul (natCast F.toOrderedRing 2) (F.mul x (F.mul x x))) F.one) :
    F.le (F.add (F.mul (natCast F.toOrderedRing 64) (F.mul (F.mul x (F.mul x x)) (F.mul x (F.mul x x))))
        (F.mul (natCast F.toOrderedRing 63) x))
      (F.add (F.mul (natCast F.toOrderedRing 100) (F.mul x (F.mul x x))) (natCast F.toOrderedRing 20)) := by
  have hx1 : F.le x F.one := Or.elim (le_or_lt F x F.one) id (fun hlt => False.elim (by
    have c1 := cube_le F (f01 F) (lt_le F hlt)
    rw [F.mul_one, F.mul_one] at c1
    have c2 := mul_le_mul_left F.toOrderedRing (cast_nonneg F.toOrderedRing (f01 F) 2) c1
    rw [F.mul_one] at c2
    have c3 := F.le_trans c2 h3
    exact cast_lt F (show 1 < 2 from Nat.lt_succ_self 1) (by
      show F.le (natCast F.toOrderedRing 2) (F.add F.zero F.one)
      rw [F.zero_add]
      exact c3)))
  have d1 := F.nonneg_sub_of_le hx1
  have d3 := F.nonneg_sub_of_le h3
  have k12 := cast_nonneg F.toOrderedRing (f01 F) 12
  have k8 := cast_nonneg F.toOrderedRing (f01 F) 8
  have k3 := cast_nonneg F.toOrderedRing (f01 F) 3
  have k9 := cast_nonneg F.toOrderedRing (f01 F) 9
  have s := add_le_add F.toOrderedRing (add_le_add F.toOrderedRing (add_le_add F.toOrderedRing
    (add_le_add F.toOrderedRing (F.mul_nonneg k12 (F.mul_nonneg h0 d1)) (F.mul_nonneg k8 d3))
    (F.mul_nonneg k8 (F.mul_nonneg h0 d3))) (F.mul_nonneg k3 d1)) k9
  rw [F.zero_add, F.zero_add, F.zero_add, F.zero_add] at s
  have t := F.mul_nonneg (sq_nonneg F.toOrderedRing (fLinear F) (F.sub (F.mul (natCast F.toOrderedRing 2) x) F.one)) s
  have e : F.mul (F.mul (F.sub (F.mul (natCast F.toOrderedRing 2) x) F.one)
        (F.sub (F.mul (natCast F.toOrderedRing 2) x) F.one))
      (F.add (F.add (F.add (F.add (F.mul (natCast F.toOrderedRing 12) (F.mul x (F.sub F.one x)))
            (F.mul (natCast F.toOrderedRing 8)
              (F.sub F.one (F.mul (natCast F.toOrderedRing 2) (F.mul x (F.mul x x))))))
          (F.mul (natCast F.toOrderedRing 8)
            (F.mul x (F.sub F.one (F.mul (natCast F.toOrderedRing 2) (F.mul x (F.mul x x)))))))
        (F.mul (natCast F.toOrderedRing 3) (F.sub F.one x))) (natCast F.toOrderedRing 9)) =
      F.sub (F.add (F.mul (natCast F.toOrderedRing 100) (F.mul x (F.mul x x))) (natCast F.toOrderedRing 20))
        (F.add (F.mul (natCast F.toOrderedRing 64) (F.mul (F.mul x (F.mul x x)) (F.mul x (F.mul x x))))
          (F.mul (natCast F.toOrderedRing 63) x)) :=
    (Core.RingNF.ring_eq F.toCRing [x] (E.m (E.m (E.s (E.m (E.n 2) (E.v 0)) E.o) (E.s (E.m (E.n 2) (E.v 0)) E.o)) (E.a (E.a (E.a (E.a (E.m (E.n 12) (E.m (E.v 0) (E.s E.o (E.v 0)))) (E.m (E.n 8) (E.s E.o (E.m (E.n 2) (E.m (E.v 0) (E.m (E.v 0) (E.v 0))))))) (E.m (E.n 8) (E.m (E.v 0) (E.s E.o (E.m (E.n 2) (E.m (E.v 0) (E.m (E.v 0) (E.v 0)))))))) (E.m (E.n 3) (E.s E.o (E.v 0)))) (E.n 9))) (E.s (E.a (E.m (E.n 100) (E.m (E.v 0) (E.m (E.v 0) (E.v 0)))) (E.n 20)) (E.a (E.m (E.n 64) (E.m (E.m (E.v 0) (E.m (E.v 0) (E.v 0))) (E.m (E.v 0) (E.m (E.v 0) (E.v 0))))) (E.m (E.n 63) (E.v 0)))) (by decide +kernel))
  rw [e] at t
  exact le_of_sub_nonneg F.toOrderedRing t

/-- The constant of the bound for all densities: `(81/80) (4π/3)^(1/3)` lies below `1.632142`. -/
theorem univ_record {α : Type} {F : OField α} (T : TrigPair F) (c : α)
    (hc : F.mul (natCast F.toOrderedRing 3) (F.mul c (F.mul c c)) = F.mul (natCast F.toOrderedRing 8) T.halfPi) :
    Lt F (F.mul (natCast F.toOrderedRing (81 * 1000000)) c) (natCast F.toOrderedRing (1632142 * 80)) :=
  scale_lt F c 10000000 16119920 (81 * 1000000) (1632142 * 80) (ion_lt T c hc) (by decide +kernel)

/-! ## 8. The bookkeeping of a screening bound -/

/-- `U` is the expected Coulomb energy of the pairs, `D` the direct energy of the density, `W` and
    `H` the energies `½ ∬ w ρ ρ` and `½ ∬ (1/|x| - w) ρ ρ` of a positive definite `w ≤ 1/|x|`,
    `N` the number of particles. From `W - N a ≤ U` (pair inequality, positive definiteness and
    the expectation), `W + H = D` and `H ≤ N b` follows `D - N (a + b) ≤ U`. -/
theorem screening_bound {α : Type} (F : OField α) (U D W H N a b : α) (h1 : F.le (F.sub W (F.mul N a)) U)
    (h2 : F.add W H = D) (h3 : F.le H (F.mul N b)) : F.le (F.sub D (F.mul N (F.add a b))) U := by
  have t := F.add_le_add_left (F.sub W (F.mul N (F.add a b))) h3
  have e1 : F.add (F.sub W (F.mul N (F.add a b))) H = F.sub D (F.mul N (F.add a b)) := by
    rw [← h2]
    exact (Core.RingNF.ring_eq F.toCRing [W, H, N, a, b] (E.a (E.s (E.v 0) (E.m (E.v 2) (E.a (E.v 3) (E.v 4)))) (E.v 1)) (E.s (E.a (E.v 0) (E.v 1)) (E.m (E.v 2) (E.a (E.v 3) (E.v 4)))) (by decide +kernel))
  have e2 : F.add (F.sub W (F.mul N (F.add a b))) (F.mul N b) = F.sub W (F.mul N a) :=
    (Core.RingNF.ring_eq F.toCRing [W, N, a, b] (E.a (E.s (E.v 0) (E.m (E.v 1) (E.a (E.v 2) (E.v 3)))) (E.m (E.v 1) (E.v 3))) (E.s (E.v 0) (E.m (E.v 1) (E.v 2))) (by decide +kernel))
  rw [e1, e2] at t
  exact F.le_trans t h1

end LiebOxford
