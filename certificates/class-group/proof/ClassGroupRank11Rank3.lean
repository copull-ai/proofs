-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 Natsuki Yamaguchi (Copull) | https://copull.ai | https://github.com/copull-ai/proofs
set_option genInjectivity false
set_option autoImplicit false


/-!
# Core.Word — L0 Root Module (Zero Imports, Zero Axioms)

Arithmetic for natural numbers and for the unboxed machine-word types
`UInt8`, `UInt32` and `UInt64`.
-/

namespace Core.Word

/-! ## 1. Structural Nat Arithmetic & Division Primitives (Zero Axioms) -/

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

theorem lt_trichotomy_w (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  cases Nat.lt_or_ge a b with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.lt_or_ge b a with
    | inl h2 => exact Or.inr (Or.inr h2)
    | inr h2 => exact Or.inr (Or.inl (Nat.le_antisymm h2 h))

theorem pow_add_w (b a : Nat) : (c : Nat) → b ^ a * b ^ c = b ^ (a + c)
  | 0 => Nat.mul_one _
  | c + 1 => by
    change b ^ a * (b ^ c * b) = b ^ (a + c) * b
    rw [← mulA, pow_add_w b a c]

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

theorem mod_mul (a c m : Nat) (hm : 0 < m) : ((a % m) * c) % m = (a * c) % m := by
  have e : a * c = m * ((a / m) * c) + (a % m) * c := by
    calc a * c = (m * (a / m) + a % m) * c := congrArg (· * c) (division a m hm).symm
         _ = m * ((a / m) * c) + (a % m) * c := by rw [rdistrib, mulA]
  rw [e, add_mul_mod m _ _ hm]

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

theorem CRing.mul_neg {α : Type} (R : CRing α) (a b : α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

theorem CRing.neg_mul {α : Type} (R : CRing α) (a b : α) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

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

end Core.IntRing


/-!
# ClassRank.QuadIdeal — L0 ideals of a quadratic order and their classes

The order is `Z[w]` with `w^2 = t w - n`; the element `x + y w` is the pair `(x, y)`. Its
discriminant is `t^2 - 4n = -D` with `D > 0`. A set of elements is a predicate; the product of
two sets is the set of finite sums of products; two sets are similar when nonzero multiples of
them coincide. The lattice `Lat a b` is `Z a + Z (w - b)`: it is the ideal of the binary
quadratic form `(a, 2b - t, c)` when `a c = b^2 - t b + n`.

Main results: similarity is an equivalence compatible with products; a product of two lattices
is similar to a third as soon as finitely many integer identities hold; and a lattice with
`1 < a` and `4a < D` is not similar to the whole order (it is not principal).
-/

namespace ClassRank

open Core.RingNF
open Core.IntRing

/-! ## 1. Integers: absolute values and cancellation -/

theorem succ_ne_zero (m : Nat) (h : Nat.succ m = 0) : False := Nat.noConfusion h

theorem natAbs_mul : ∀ x y : Int, Int.natAbs (x * y) = Int.natAbs x * Int.natAbs y
  | Int.ofNat _, Int.ofNat _ => rfl
  | Int.ofNat m, Int.negSucc n => by
      show Int.natAbs (Int.negOfNat (m * Nat.succ n)) = m * Nat.succ n
      cases (m * Nat.succ n) with
      | zero => rfl
      | succ k => rfl
  | Int.negSucc m, Int.ofNat n => by
      show Int.natAbs (Int.negOfNat (Nat.succ m * n)) = Nat.succ m * n
      cases (Nat.succ m * n) with
      | zero => rfl
      | succ k => rfl
  | Int.negSucc _, Int.negSucc _ => rfl

theorem natAbs_zero : ∀ {x : Int}, Int.natAbs x = 0 → x = 0
  | Int.ofNat _, h => congrArg Int.ofNat h
  | Int.negSucc m, h => (succ_ne_zero m h).elim

theorem sq_ofNat : ∀ x : Int, x * x = Int.ofNat (Int.natAbs x * Int.natAbs x)
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

theorem nat_mul_zero : ∀ {m n : Nat}, m * n = 0 → m = 0 ∨ n = 0
  | 0, _, _ => Or.inl rfl
  | _ + 1, 0, _ => Or.inr rfl
  | m + 1, n + 1, h => (succ_ne_zero ((m + 1) * n + m) h).elim

theorem nat_add_zero : ∀ {m n : Nat}, m + n = 0 → m = 0 ∧ n = 0
  | _, 0, h => ⟨h, rfl⟩
  | m, n + 1, h => (succ_ne_zero (m + n) h).elim

theorem nat_mul_one : ∀ {m n : Nat}, m * n = 1 → m = 1
  | 0, n, h => (succ_ne_zero 0 ((Nat.zero_mul n).symm.trans h).symm).elim
  | 1, _, _ => rfl
  | m + 2, 0, h => (succ_ne_zero 0 h.symm).elim
  | m + 2, n + 1, h => by
      have e : (m + 2) * (n + 1) = Nat.succ (Nat.succ ((m + 2) * n + m)) := rfl
      exact (succ_ne_zero _ (Nat.succ.inj (e.symm.trans h))).elim

theorem int_cancel {k x y : Int} (hk : k ≠ 0) (h : k * x = k * y) : x = y := by
  have e : k * (x - y) = 0 := by
    have e1 : k * (x - y) = k * x - k * y := (Core.RingNF.ring_eq Core.IntRing.intRing [k, x, y] (E.m (E.v 0) (E.s (E.v 1) (E.v 2))) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 2))) (by decide +kernel))
    rw [e1, h]
    exact (Core.RingNF.ring_eq Core.IntRing.intRing [k, y] (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 0) (E.v 1))) E.z (by decide +kernel))
  have a := congrArg Int.natAbs e
  rw [natAbs_mul] at a
  have z : x - y = 0 := Or.elim (nat_mul_zero a) (fun h0 => (hk (natAbs_zero h0)).elim) natAbs_zero
  have e2 : x = (x - y) + y := (Core.RingNF.ring_eq Core.IntRing.intRing [x, y] (E.v 0) (E.a (E.s (E.v 0) (E.v 1)) (E.v 1)) (by decide +kernel))
  rw [e2, z]
  exact (Core.RingNF.ring_eq Core.IntRing.intRing [y] (E.a E.z (E.v 0)) (E.v 0) (by decide +kernel))

theorem pair_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  rw [h1, h2]

theorem lin4 {A B C D A' B' C' D' : Int} (m1 m2 m3 m4 : Int)
    (h1 : A = A') (h2 : B = B') (h3 : C = C') (h4 : D = D') :
    m1 * A + m2 * B + m3 * C + m4 * D = m1 * A' + m2 * B' + m3 * C' + m4 * D' := by
  rw [h1, h2, h3, h4]

theorem lin2 {A B A' B' : Int} (m1 m2 : Int) (h1 : A = A') (h2 : B = B') :
    m1 * A + m2 * B = m1 * A' + m2 * B' := by
  rw [h1, h2]

/-! ## 2. The quadratic order -/

/-- Product of `x + y w` and `x' + y' w` with `w^2 = t w - n`. -/
def qmul (t n : Int) (u v : Int × Int) : Int × Int :=
  (u.1 * v.1 - n * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + t * (u.2 * v.2))

def qadd (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)

/-- The conjugate: `w` goes to `t - w`. -/
def qconj (t : Int) (u : Int × Int) : Int × Int := (u.1 + t * u.2, -u.2)

def qnorm (t n : Int) (u : Int × Int) : Int := u.1 * u.1 + t * (u.1 * u.2) + n * (u.2 * u.2)

theorem qmul_assoc (t n : Int) : ∀ u v w : Int × Int,
    qmul t n (qmul t n u v) w = qmul t n u (qmul t n v w)
  | (a, b), (c, d), (e, f) => pair_eq
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, c, n, b, d, e, t, f] (E.s (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.m (E.v 3) (E.v 4)))) (E.v 5)) (E.m (E.v 2) (E.m (E.a (E.a (E.m (E.v 0) (E.v 4)) (E.m (E.v 3) (E.v 1))) (E.m (E.v 6) (E.m (E.v 3) (E.v 4)))) (E.v 7)))) (E.s (E.m (E.v 0) (E.s (E.m (E.v 1) (E.v 5)) (E.m (E.v 2) (E.m (E.v 4) (E.v 7))))) (E.m (E.v 2) (E.m (E.v 3) (E.a (E.a (E.m (E.v 1) (E.v 7)) (E.m (E.v 4) (E.v 5))) (E.m (E.v 6) (E.m (E.v 4) (E.v 7))))))) (by decide +kernel))
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, c, n, b, d, f, t, e] (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.m (E.v 3) (E.v 4)))) (E.v 5)) (E.m (E.a (E.a (E.m (E.v 0) (E.v 4)) (E.m (E.v 3) (E.v 1))) (E.m (E.v 6) (E.m (E.v 3) (E.v 4)))) (E.v 7))) (E.m (E.v 6) (E.m (E.a (E.a (E.m (E.v 0) (E.v 4)) (E.m (E.v 3) (E.v 1))) (E.m (E.v 6) (E.m (E.v 3) (E.v 4)))) (E.v 5)))) (E.a (E.a (E.m (E.v 0) (E.a (E.a (E.m (E.v 1) (E.v 5)) (E.m (E.v 4) (E.v 7))) (E.m (E.v 6) (E.m (E.v 4) (E.v 5))))) (E.m (E.v 3) (E.s (E.m (E.v 1) (E.v 7)) (E.m (E.v 2) (E.m (E.v 4) (E.v 5)))))) (E.m (E.v 6) (E.m (E.v 3) (E.a (E.a (E.m (E.v 1) (E.v 5)) (E.m (E.v 4) (E.v 7))) (E.m (E.v 6) (E.m (E.v 4) (E.v 5))))))) (by decide +kernel))

theorem qmul_comm (t n : Int) : ∀ u v : Int × Int, qmul t n u v = qmul t n v u
  | (a, b), (c, d) => pair_eq
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, c, n, b, d] (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.m (E.v 3) (E.v 4)))) (E.s (E.m (E.v 1) (E.v 0)) (E.m (E.v 2) (E.m (E.v 4) (E.v 3)))) (by decide +kernel))
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, d, b, c, t] (E.a (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.v 4) (E.m (E.v 2) (E.v 1)))) (E.a (E.a (E.m (E.v 3) (E.v 2)) (E.m (E.v 1) (E.v 0))) (E.m (E.v 4) (E.m (E.v 1) (E.v 2)))) (by decide +kernel))

theorem qmul_zero (t n : Int) : ∀ u : Int × Int, qmul t n u (0, 0) = (0, 0)
  | (a, b) => pair_eq (Core.RingNF.ring_eq Core.IntRing.intRing [a, n, b] (E.s (E.m (E.v 0) E.z) (E.m (E.v 1) (E.m (E.v 2) E.z))) E.z (by decide +kernel)) (Core.RingNF.ring_eq Core.IntRing.intRing [a, b, t] (E.a (E.a (E.m (E.v 0) E.z) (E.m (E.v 1) E.z)) (E.m (E.v 2) (E.m (E.v 1) E.z))) E.z (by decide +kernel))

theorem qmul_one (t n : Int) : ∀ u : Int × Int, qmul t n u (1, 0) = u
  | (a, b) => pair_eq (Core.RingNF.ring_eq Core.IntRing.intRing [a, n, b] (E.s (E.m (E.v 0) E.o) (E.m (E.v 1) (E.m (E.v 2) E.z))) (E.v 0) (by decide +kernel)) (Core.RingNF.ring_eq Core.IntRing.intRing [a, b, t] (E.a (E.a (E.m (E.v 0) E.z) (E.m (E.v 1) E.o)) (E.m (E.v 2) (E.m (E.v 1) E.z))) (E.v 1) (by decide +kernel))

theorem qmul_add (t n : Int) : ∀ g z p : Int × Int,
    qmul t n g (qadd z p) = qadd (qmul t n g z) (qmul t n g p)
  | (a, b), (c, d), (e, f) => pair_eq
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, c, e, n, b, d, f] (E.s (E.m (E.v 0) (E.a (E.v 1) (E.v 2))) (E.m (E.v 3) (E.m (E.v 4) (E.a (E.v 5) (E.v 6))))) (E.a (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 3) (E.m (E.v 4) (E.v 5)))) (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.m (E.v 4) (E.v 6))))) (by decide +kernel))
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, d, f, b, c, e, t] (E.a (E.a (E.m (E.v 0) (E.a (E.v 1) (E.v 2))) (E.m (E.v 3) (E.a (E.v 4) (E.v 5)))) (E.m (E.v 6) (E.m (E.v 3) (E.a (E.v 1) (E.v 2))))) (E.a (E.a (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 6) (E.m (E.v 3) (E.v 1)))) (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.v 5))) (E.m (E.v 6) (E.m (E.v 3) (E.v 2))))) (by decide +kernel))

/-- `conj g * (g * u) = N(g) u`. -/
theorem qmul_conj (t n : Int) : ∀ g u : Int × Int,
    qmul t n (qconj t g) (qmul t n g u) = (qnorm t n g * u.1, qnorm t n g * u.2)
  | (a, b), (c, d) => pair_eq
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, t, b, c, n, d] (E.s (E.m (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.s (E.m (E.v 0) (E.v 3)) (E.m (E.v 4) (E.m (E.v 2) (E.v 5))))) (E.m (E.v 4) (E.m (E.g (E.v 2)) (E.a (E.a (E.m (E.v 0) (E.v 5)) (E.m (E.v 2) (E.v 3))) (E.m (E.v 1) (E.m (E.v 2) (E.v 5))))))) (E.m (E.a (E.a (E.m (E.v 0) (E.v 0)) (E.m (E.v 1) (E.m (E.v 0) (E.v 2)))) (E.m (E.v 4) (E.m (E.v 2) (E.v 2)))) (E.v 3)) (by decide +kernel))
      (Core.RingNF.ring_eq Core.IntRing.intRing [a, t, b, d, c, n] (E.a (E.a (E.m (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.a (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 2) (E.v 4))) (E.m (E.v 1) (E.m (E.v 2) (E.v 3))))) (E.m (E.g (E.v 2)) (E.s (E.m (E.v 0) (E.v 4)) (E.m (E.v 5) (E.m (E.v 2) (E.v 3)))))) (E.m (E.v 1) (E.m (E.g (E.v 2)) (E.a (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 2) (E.v 4))) (E.m (E.v 1) (E.m (E.v 2) (E.v 3))))))) (E.m (E.a (E.a (E.m (E.v 0) (E.v 0)) (E.m (E.v 1) (E.m (E.v 0) (E.v 2)))) (E.m (E.v 5) (E.m (E.v 2) (E.v 2)))) (E.v 3)) (by decide +kernel))

/-! ## 3. Positive discriminant: no zero divisors -/

section Domain

variable (t n : Int) (dN : Nat) (hD : 4 * n - t * t = Int.ofNat dN) (hpos : 0 < dN)

include hD hpos in
theorem qnorm_ne_zero : ∀ g : Int × Int, g ≠ (0, 0) → qnorm t n g ≠ 0
  | (a, b), hg, h0 => by
    have e : (2 * a + t * b) * (2 * a + t * b) + (4 * n - t * t) * (b * b) = 0 := by
      have e1 : (2 * a + t * b) * (2 * a + t * b) + (4 * n - t * t) * (b * b)
          = 4 * (a * a + t * (a * b) + n * (b * b)) :=
        (Core.RingNF.ring_eq Core.IntRing.intRing [a, t, b, n] (E.a (E.m (E.a (E.m (E.n 2) (E.v 0)) (E.m (E.v 1) (E.v 2))) (E.a (E.m (E.n 2) (E.v 0)) (E.m (E.v 1) (E.v 2)))) (E.m (E.s (E.m (E.n 4) (E.v 3)) (E.m (E.v 1) (E.v 1))) (E.m (E.v 2) (E.v 2)))) (E.m (E.n 4) (E.a (E.a (E.m (E.v 0) (E.v 0)) (E.m (E.v 1) (E.m (E.v 0) (E.v 2)))) (E.m (E.v 3) (E.m (E.v 2) (E.v 2))))) (by decide +kernel))
      have h1 : a * a + t * (a * b) + n * (b * b) = 0 := h0
      rw [e1, h1]
      rfl
    rw [hD, sq_ofNat (2 * a + t * b), sq_ofNat b] at e
    have e2 : Int.natAbs (2 * a + t * b) * Int.natAbs (2 * a + t * b)
        + dN * (Int.natAbs b * Int.natAbs b) = 0 := Int.ofNat.inj e
    have ⟨p, q⟩ := nat_add_zero e2
    have hb : b = 0 := by
      have q1 : Int.natAbs b * Int.natAbs b = 0 :=
        Or.elim (nat_mul_zero q) (fun h => (Nat.lt_irrefl 0 (h ▸ hpos)).elim) id
      exact natAbs_zero (Or.elim (nat_mul_zero q1) id id)
    have hx : 2 * a + t * b = 0 := natAbs_zero (Or.elim (nat_mul_zero p) id id)
    have ha : a = 0 := by
      rw [hb] at hx
      have e3 : (2 : Int) * a = 2 * 0 := by
        have e4 : (2 : Int) * a = 2 * a + t * 0 := (Core.RingNF.ring_eq Core.IntRing.intRing [a, t] (E.m (E.n 2) (E.v 0)) (E.a (E.m (E.n 2) (E.v 0)) (E.m (E.v 1) E.z)) (by decide +kernel))
        rw [e4, hx]
        rfl
      exact int_cancel (by decide) e3
    exact hg (pair_eq ha hb)

include hD hpos in
theorem q_cancel {g u v : Int × Int} (hg : g ≠ (0, 0)) (h : qmul t n g u = qmul t n g v) : u = v := by
  have e := congrArg (qmul t n (qconj t g)) h
  rw [qmul_conj, qmul_conj] at e
  have hn := qnorm_ne_zero t n dN hD hpos g hg
  have e1 : u.1 = v.1 := int_cancel hn (congrArg Prod.fst e)
  have e2 : u.2 = v.2 := int_cancel hn (congrArg Prod.snd e)
  exact pair_eq e1 e2

include hD hpos in
theorem qmul_ne_zero {g h : Int × Int} (hg : g ≠ (0, 0)) (hh : h ≠ (0, 0)) :
    qmul t n g h ≠ (0, 0) := fun e =>
  hh (q_cancel t n dN hD hpos hg (e.trans (qmul_zero t n g).symm))

end Domain

/-! ## 4. Sets of elements, products, similarity -/

/-- The multiples `g u` of the members `u` of `S`. -/
def Scaled (t n : Int) (g : Int × Int) (S : Int × Int → Prop) (z : Int × Int) : Prop :=
  ∃ u, S u ∧ z = qmul t n g u

/-- The product of two sets: finite sums of products `u v` with `u` in `S` and `v` in `T`. -/
inductive IMul (t n : Int) (S T : Int × Int → Prop) : Int × Int → Prop where
  | zero : IMul t n S T (0, 0)
  | add {z u v : Int × Int} : IMul t n S T z → S u → T v → IMul t n S T (qadd z (qmul t n u v))

/-- Two sets are similar when a nonzero multiple of one is a nonzero multiple of the other:
    for ideals this is equality of ideal classes. -/
def Sim (t n : Int) (S T : Int × Int → Prop) : Prop :=
  ∃ g d : Int × Int, g ≠ (0, 0) ∧ d ≠ (0, 0) ∧ ∀ z, Scaled t n g S z ↔ Scaled t n d T z

/-- The whole order. -/
def Whole : Int × Int → Prop := fun _ => True

/-- The lattice `Z a + Z (w - b)`: the elements `x + y w` with `a | x + b y`. -/
def Lat (a b : Int) : Int × Int → Prop := fun z => ∃ k, z.1 + b * z.2 = a * k

/-- `S` multiplied `k` times by `I`. -/
def mulPow (t n : Int) (S I : Int × Int → Prop) : Nat → Int × Int → Prop
  | 0 => S
  | k + 1 => IMul t n (mulPow t n S I k) I

theorem imul_mono (t n : Int) {S S' T : Int × Int → Prop} (h : ∀ z, S z → S' z) :
    ∀ {z : Int × Int}, IMul t n S T z → IMul t n S' T z := by
  intro z hz
  induction hz with
  | zero => exact IMul.zero
  | add _ hu hv ih => exact IMul.add ih (h _ hu) hv

theorem scaled_imul (t n : Int) (g : Int × Int) {S T : Int × Int → Prop} :
    ∀ {p : Int × Int}, IMul t n S T p → IMul t n (Scaled t n g S) T (qmul t n g p) := by
  intro p hp
  induction hp with
  | zero =>
    rw [qmul_zero]
    exact IMul.zero
  | @add z u v _ hu hv ih =>
    rw [qmul_add, ← qmul_assoc]
    exact IMul.add ih ⟨u, hu, rfl⟩ hv

theorem imul_scaled (t n : Int) (g : Int × Int) {S T : Int × Int → Prop} :
    ∀ {z : Int × Int}, IMul t n (Scaled t n g S) T z → ∃ p, IMul t n S T p ∧ z = qmul t n g p := by
  intro z hz
  induction hz with
  | zero => exact ⟨(0, 0), IMul.zero, (qmul_zero t n g).symm⟩
  | @add z u v _ hu hv ih =>
    have ⟨p, hp, ep⟩ := ih
    have ⟨u0, hu0, eu⟩ := hu
    refine ⟨qadd p (qmul t n u0 v), IMul.add hp hu0 hv, ?_⟩
    rw [qmul_add, ← qmul_assoc, ← ep, ← eu]

theorem sim_symm (t n : Int) {S T : Int × Int → Prop} (h : Sim t n S T) : Sim t n T S :=
  match h with
  | ⟨g, d, hg, hd, H⟩ => ⟨d, g, hd, hg, fun z => (H z).symm⟩

theorem sim_imul (t n : Int) {S S' : Int × Int → Prop} (T : Int × Int → Prop) (h : Sim t n S S') :
    Sim t n (IMul t n S T) (IMul t n S' T) :=
  match h with
  | ⟨g, d, hg, hd, H⟩ => ⟨g, d, hg, hd, fun z =>
      ⟨fun ⟨p, hp, ez⟩ => by
          rw [ez]
          exact imul_scaled t n d (imul_mono t n (fun w => (H w).mp) (scaled_imul t n g hp)),
       fun ⟨p, hp, ez⟩ => by
          rw [ez]
          exact imul_scaled t n g (imul_mono t n (fun w => (H w).mpr) (scaled_imul t n d hp))⟩⟩

theorem scaled_scaled (t n : Int) (g h : Int × Int) (S : Int × Int → Prop) (z : Int × Int) :
    Scaled t n g (Scaled t n h S) z ↔ Scaled t n (qmul t n g h) S z :=
  ⟨fun ⟨_, ⟨u, hu, ew⟩, ez⟩ => ⟨u, hu, by rw [ez, ew, qmul_assoc]⟩,
   fun ⟨u, hu, ez⟩ => ⟨qmul t n h u, ⟨u, hu, rfl⟩, by rw [ez, qmul_assoc]⟩⟩

theorem scaled_mono (t n : Int) (g : Int × Int) {S S' : Int × Int → Prop} (h : ∀ z, S z → S' z)
    {z : Int × Int} : Scaled t n g S z → Scaled t n g S' z :=
  fun ⟨u, hu, ez⟩ => ⟨u, h u hu, ez⟩

section Classes

variable (t n : Int) (dN : Nat) (hD : 4 * n - t * t = Int.ofNat dN) (hpos : 0 < dN)

include hD hpos in
theorem sim_trans {A B C : Int × Int → Prop} (h1 : Sim t n A B) (h2 : Sim t n B C) : Sim t n A C :=
  match h1, h2 with
  | ⟨g1, d1, hg1, hd1, H1⟩, ⟨g2, d2, hg2, hd2, H2⟩ =>
    ⟨qmul t n g2 g1, qmul t n d1 d2,
      qmul_ne_zero t n dN hD hpos hg2 hg1, qmul_ne_zero t n dN hD hpos hd1 hd2, fun z =>
      ⟨fun hz => by
          have a := (scaled_scaled t n g2 g1 A z).mpr hz
          have b := scaled_mono t n g2 (fun w => (H1 w).mp) a
          have c := (scaled_scaled t n g2 d1 B z).mp b
          rw [qmul_comm] at c
          have d := (scaled_scaled t n d1 g2 B z).mpr c
          have e := scaled_mono t n d1 (fun w => (H2 w).mp) d
          exact (scaled_scaled t n d1 d2 C z).mp e,
       fun hz => by
          have a := (scaled_scaled t n d1 d2 C z).mpr hz
          have b := scaled_mono t n d1 (fun w => (H2 w).mpr) a
          have c := (scaled_scaled t n d1 g2 B z).mp b
          rw [qmul_comm] at c
          have d := (scaled_scaled t n g2 d1 B z).mpr c
          have e := scaled_mono t n g2 (fun w => (H1 w).mpr) d
          exact (scaled_scaled t n g2 g1 A z).mp e⟩⟩

end Classes

theorem one_ne_zero : ((1, 0) : Int × Int) ≠ (0, 0) :=
  fun h => absurd (congrArg Prod.fst h) (by decide)

/-- `Lat 1 b` is the whole order. -/
theorem sim_whole (t n : Int) (b : Int) : Sim t n Whole (Lat 1 b) :=
  ⟨(1, 0), (1, 0), one_ne_zero, one_ne_zero, fun z =>
    ⟨fun ⟨u, _, ez⟩ => ⟨u, ⟨u.1 + b * u.2, (Core.RingNF.ring_eq Core.IntRing.intRing [u.1, b, u.2] (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m E.o (E.a (E.v 0) (E.m (E.v 1) (E.v 2)))) (by decide +kernel))⟩, ez⟩,
     fun ⟨u, _, ez⟩ => ⟨u, True.intro, ez⟩⟩⟩

end ClassRank


/-!
# ClassRank.Lattice — L0 products of lattices and lattices that are not principal

`Lat a1 b1 * Lat a2 b2` is spanned over the integers by the four products of the generators
`a1, w - b1` and `a2, w - b2`. If a multiple `g` of each of them is `d` times an element of
`Lat a3 b3`, and `d a3`, `d (w - b3)` are `g` times integer combinations of them, then the
product is similar to `Lat a3 b3`. A lattice `Lat a b` with `a c = b^2 - t b + n`, `1 < a` and
`4 a < D` is not similar to the whole order.
-/

namespace ClassRank

open Core.RingNF
open Core.IntRing

/-! ## 1. The span of the four products -/

/-- The integer combination `m1 a1 a2 + m2 a1 (w - b2) + m3 (w - b1) a2 + m4 (w - b1)(w - b2)`. -/
def comb (t n a1 b1 a2 b2 m1 m2 m3 m4 : Int) : Int × Int :=
  (m1 * (a1 * a2) - m2 * (a1 * b2) - m3 * (a2 * b1) + m4 * (b1 * b2 - n),
   m2 * a1 + m3 * a2 + m4 * (t - b1 - b2))

theorem lat_elim {a b : Int} {u : Int × Int} (h : Lat a b u) : ∃ k y, u = (a * k - b * y, y) :=
  match h with
  | ⟨k, e⟩ => ⟨k, u.2, pair_eq
      (((Core.RingNF.ring_eq Core.IntRing.intRing [u.1, b, u.2] (E.v 0) (E.s (E.a (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 1) (E.v 2))) (by decide +kernel))).trans (congrArg (fun s => s - b * u.2) e)) rfl⟩

theorem comb_step (t n a1 b1 a2 b2 m1 m2 m3 m4 k1 y1 k2 y2 : Int) :
    qadd (comb t n a1 b1 a2 b2 m1 m2 m3 m4) (qmul t n (a1 * k1 - b1 * y1, y1) (a2 * k2 - b2 * y2, y2))
      = comb t n a1 b1 a2 b2 (m1 + k1 * k2) (m2 + k1 * y2) (m3 + y1 * k2) (m4 + y1 * y2) :=
  pair_eq
    (Core.RingNF.ring_eq Core.IntRing.intRing [m1, a1, a2, m2, b2, m3, b1, m4, n, k1, y1, k2, y2] (E.a (E.a (E.s (E.s (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 2) (E.v 6)))) (E.m (E.v 7) (E.s (E.m (E.v 6) (E.v 4)) (E.v 8)))) (E.s (E.m (E.s (E.m (E.v 1) (E.v 9)) (E.m (E.v 6) (E.v 10))) (E.s (E.m (E.v 2) (E.v 11)) (E.m (E.v 4) (E.v 12)))) (E.m (E.v 8) (E.m (E.v 10) (E.v 12))))) (E.a (E.s (E.s (E.m (E.a (E.v 0) (E.m (E.v 9) (E.v 11))) (E.m (E.v 1) (E.v 2))) (E.m (E.a (E.v 3) (E.m (E.v 9) (E.v 12))) (E.m (E.v 1) (E.v 4)))) (E.m (E.a (E.v 5) (E.m (E.v 10) (E.v 11))) (E.m (E.v 2) (E.v 6)))) (E.m (E.a (E.v 7) (E.m (E.v 10) (E.v 12))) (E.s (E.m (E.v 6) (E.v 4)) (E.v 8)))) (by decide +kernel))
    (Core.RingNF.ring_eq Core.IntRing.intRing [m2, a1, m3, a2, m4, t, b1, b2, k1, y1, y2, k2] (E.a (E.a (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.v 4) (E.s (E.s (E.v 5) (E.v 6)) (E.v 7)))) (E.a (E.a (E.m (E.s (E.m (E.v 1) (E.v 8)) (E.m (E.v 6) (E.v 9))) (E.v 10)) (E.m (E.v 9) (E.s (E.m (E.v 3) (E.v 11)) (E.m (E.v 7) (E.v 10))))) (E.m (E.v 5) (E.m (E.v 9) (E.v 10))))) (E.a (E.a (E.m (E.a (E.v 0) (E.m (E.v 8) (E.v 10))) (E.v 1)) (E.m (E.a (E.v 2) (E.m (E.v 9) (E.v 11))) (E.v 3))) (E.m (E.a (E.v 4) (E.m (E.v 9) (E.v 10))) (E.s (E.s (E.v 5) (E.v 6)) (E.v 7)))) (by decide +kernel))

/-- Every element of the product is an integer combination of the four products. -/
theorem span_comb (t n a1 b1 a2 b2 : Int) : ∀ {p : Int × Int},
    IMul t n (Lat a1 b1) (Lat a2 b2) p → ∃ m1 m2 m3 m4, p = comb t n a1 b1 a2 b2 m1 m2 m3 m4 := by
  intro p hp
  induction hp with
  | zero => exact ⟨0, 0, 0, 0, pair_eq (Core.RingNF.ring_eq Core.IntRing.intRing [a1, a2, b2, b1, n] E.z (E.a (E.s (E.s (E.m E.z (E.m (E.v 0) (E.v 1))) (E.m E.z (E.m (E.v 0) (E.v 2)))) (E.m E.z (E.m (E.v 1) (E.v 3)))) (E.m E.z (E.s (E.m (E.v 3) (E.v 2)) (E.v 4)))) (by decide +kernel)) (Core.RingNF.ring_eq Core.IntRing.intRing [a1, a2, t, b1, b2] E.z (E.a (E.a (E.m E.z (E.v 0)) (E.m E.z (E.v 1))) (E.m E.z (E.s (E.s (E.v 2) (E.v 3)) (E.v 4)))) (by decide +kernel))⟩
  | @add z u v _ hu hv ih =>
    have ⟨m1, m2, m3, m4, ez⟩ := ih
    have ⟨k1, y1, eu⟩ := lat_elim hu
    have ⟨k2, y2, ev⟩ := lat_elim hv
    exact ⟨m1 + k1 * k2, m2 + k1 * y2, m3 + y1 * k2, m4 + y1 * y2, by
      rw [ez, eu, ev]
      exact comb_step t n a1 b1 a2 b2 m1 m2 m3 m4 k1 y1 k2 y2⟩

/-- Every integer combination of the four products is in the product. -/
theorem comb_mem (t n a1 b1 a2 b2 m1 m2 m3 m4 : Int) :
    IMul t n (Lat a1 b1) (Lat a2 b2) (comb t n a1 b1 a2 b2 m1 m2 m3 m4) := by
  have l1 : ∀ m, Lat a1 b1 (m * a1, 0) := fun m => ⟨m, (Core.RingNF.ring_eq Core.IntRing.intRing [m, a1, b1] (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) E.z)) (E.m (E.v 1) (E.v 0)) (by decide +kernel))⟩
  have l2 : ∀ m, Lat a1 b1 (-(m * b1), m) := fun m => ⟨0, (Core.RingNF.ring_eq Core.IntRing.intRing [m, b1, a1] (E.a (E.g (E.m (E.v 0) (E.v 1))) (E.m (E.v 1) (E.v 0))) (E.m (E.v 2) E.z) (by decide +kernel))⟩
  have r1 : Lat a2 b2 (a2, 0) := ⟨1, (Core.RingNF.ring_eq Core.IntRing.intRing [a2, b2] (E.a (E.v 0) (E.m (E.v 1) E.z)) (E.m (E.v 0) E.o) (by decide +kernel))⟩
  have r2 : Lat a2 b2 (-b2, 1) := ⟨0, (Core.RingNF.ring_eq Core.IntRing.intRing [b2, a2] (E.a (E.g (E.v 0)) (E.m (E.v 0) E.o)) (E.m (E.v 1) E.z) (by decide +kernel))⟩
  have s := IMul.add (IMul.add (IMul.add (IMul.add
    (IMul.zero (t := t) (n := n) (S := Lat a1 b1) (T := Lat a2 b2)) (l1 m1) r1) (l1 m2) r2) (l2 m3) r1) (l2 m4) r2
  have e : qadd (qadd (qadd (qadd (0, 0) (qmul t n (m1 * a1, 0) (a2, 0))) (qmul t n (m2 * a1, 0) (-b2, 1)))
      (qmul t n (-(m3 * b1), m3) (a2, 0))) (qmul t n (-(m4 * b1), m4) (-b2, 1))
      = comb t n a1 b1 a2 b2 m1 m2 m3 m4 :=
    pair_eq
      (Core.RingNF.ring_eq Core.IntRing.intRing [m1, a1, a2, n, m2, b2, m3, b1, m4] (E.a (E.a (E.a (E.a E.z (E.s (E.m (E.m (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 3) (E.m E.z E.z)))) (E.s (E.m (E.m (E.v 4) (E.v 1)) (E.g (E.v 5))) (E.m (E.v 3) (E.m E.z E.o)))) (E.s (E.m (E.g (E.m (E.v 6) (E.v 7))) (E.v 2)) (E.m (E.v 3) (E.m (E.v 6) E.z)))) (E.s (E.m (E.g (E.m (E.v 8) (E.v 7))) (E.g (E.v 5))) (E.m (E.v 3) (E.m (E.v 8) E.o)))) (E.a (E.s (E.s (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 4) (E.m (E.v 1) (E.v 5)))) (E.m (E.v 6) (E.m (E.v 2) (E.v 7)))) (E.m (E.v 8) (E.s (E.m (E.v 7) (E.v 5)) (E.v 3)))) (by decide +kernel))
      (Core.RingNF.ring_eq Core.IntRing.intRing [m1, a1, a2, t, m2, b2, m3, b1, m4] (E.a (E.a (E.a (E.a E.z (E.a (E.a (E.m (E.m (E.v 0) (E.v 1)) E.z) (E.m E.z (E.v 2))) (E.m (E.v 3) (E.m E.z E.z)))) (E.a (E.a (E.m (E.m (E.v 4) (E.v 1)) E.o) (E.m E.z (E.g (E.v 5)))) (E.m (E.v 3) (E.m E.z E.o)))) (E.a (E.a (E.m (E.g (E.m (E.v 6) (E.v 7))) E.z) (E.m (E.v 6) (E.v 2))) (E.m (E.v 3) (E.m (E.v 6) E.z)))) (E.a (E.a (E.m (E.g (E.m (E.v 8) (E.v 7))) E.o) (E.m (E.v 8) (E.g (E.v 5)))) (E.m (E.v 3) (E.m (E.v 8) E.o)))) (E.a (E.a (E.m (E.v 4) (E.v 1)) (E.m (E.v 6) (E.v 2))) (E.m (E.v 8) (E.s (E.s (E.v 3) (E.v 7)) (E.v 5)))) (by decide +kernel))
  exact e ▸ s

/-! ## 2. A product of two lattices similar to a third -/

theorem step_sim (t n : Int) (a1 b1 a2 b2 g1 g2 d a3 b3 c1 c2 c3 c4 e1 e2 e3 e4 : Int)
    (w1 w2 w3 w4 : Int × Int) (k1 k2 k3 k4 : Int)
    (hg : (g1, g2) ≠ (0, 0)) (hd : d ≠ 0)
    (p1 : qmul t n (g1, g2) (a1 * a2, 0) = (d * w1.1, d * w1.2)) (q1 : w1.1 + b3 * w1.2 = a3 * k1)
    (p2 : qmul t n (g1, g2) (-(a1 * b2), a1) = (d * w2.1, d * w2.2)) (q2 : w2.1 + b3 * w2.2 = a3 * k2)
    (p3 : qmul t n (g1, g2) (-(a2 * b1), a2) = (d * w3.1, d * w3.2)) (q3 : w3.1 + b3 * w3.2 = a3 * k3)
    (p4 : qmul t n (g1, g2) (b1 * b2 - n, t - b1 - b2) = (d * w4.1, d * w4.2))
    (q4 : w4.1 + b3 * w4.2 = a3 * k4)
    (r1 : qmul t n (g1, g2) (comb t n a1 b1 a2 b2 c1 c2 c3 c4) = (d * a3, 0))
    (r2 : qmul t n (g1, g2) (comb t n a1 b1 a2 b2 e1 e2 e3 e4) = (-(d * b3), d)) :
    Sim t n (IMul t n (Lat a1 b1) (Lat a2 b2)) (Lat a3 b3) :=
  ⟨(g1, g2), (d, 0), hg, (fun h => hd (congrArg Prod.fst h)), fun z =>
    ⟨fun ⟨p, hp, ez⟩ => by
        have ⟨m1, m2, m3, m4, ep⟩ := span_comb t n a1 b1 a2 b2 hp
        refine ⟨(m1 * w1.1 + m2 * w2.1 + m3 * w3.1 + m4 * w4.1,
                 m1 * w1.2 + m2 * w2.2 + m3 * w3.2 + m4 * w4.2),
          ⟨m1 * k1 + m2 * k2 + m3 * k3 + m4 * k4, ?_⟩, ?_⟩
        · exact (((Core.RingNF.ring_eq Core.IntRing.intRing [m1, w1.1, m2, w2.1, m3, w3.1, m4, w4.1, b3, w1.2, w2.2, w3.2, w4.2] (E.a (E.a (E.a (E.a (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.m (E.v 4) (E.v 5))) (E.m (E.v 6) (E.v 7))) (E.m (E.v 8) (E.a (E.a (E.a (E.m (E.v 0) (E.v 9)) (E.m (E.v 2) (E.v 10))) (E.m (E.v 4) (E.v 11))) (E.m (E.v 6) (E.v 12))))) (E.a (E.a (E.a (E.m (E.v 0) (E.a (E.v 1) (E.m (E.v 8) (E.v 9)))) (E.m (E.v 2) (E.a (E.v 3) (E.m (E.v 8) (E.v 10))))) (E.m (E.v 4) (E.a (E.v 5) (E.m (E.v 8) (E.v 11))))) (E.m (E.v 6) (E.a (E.v 7) (E.m (E.v 8) (E.v 12))))) (by decide +kernel))).trans (lin4 m1 m2 m3 m4 q1 q2 q3 q4)).trans
            (Core.RingNF.ring_eq Core.IntRing.intRing [m1, a3, k1, m2, k2, m3, k3, m4, k4] (E.a (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 1) (E.v 6)))) (E.m (E.v 7) (E.m (E.v 1) (E.v 8)))) (E.m (E.v 1) (E.a (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.v 6))) (E.m (E.v 7) (E.v 8)))) (by decide +kernel))
        · rw [ez, ep]
          exact pair_eq
            ((((Core.RingNF.ring_eq Core.IntRing.intRing [g1, m1, a1, a2, m2, b2, m3, b1, m4, n, g2, t] (E.s (E.m (E.v 0) (E.a (E.s (E.s (E.m (E.v 1) (E.m (E.v 2) (E.v 3))) (E.m (E.v 4) (E.m (E.v 2) (E.v 5)))) (E.m (E.v 6) (E.m (E.v 3) (E.v 7)))) (E.m (E.v 8) (E.s (E.m (E.v 7) (E.v 5)) (E.v 9))))) (E.m (E.v 9) (E.m (E.v 10) (E.a (E.a (E.m (E.v 4) (E.v 2)) (E.m (E.v 6) (E.v 3))) (E.m (E.v 8) (E.s (E.s (E.v 11) (E.v 7)) (E.v 5))))))) (E.a (E.a (E.a (E.m (E.v 1) (E.s (E.m (E.v 0) (E.m (E.v 2) (E.v 3))) (E.m (E.v 9) (E.m (E.v 10) E.z)))) (E.m (E.v 4) (E.s (E.m (E.v 0) (E.g (E.m (E.v 2) (E.v 5)))) (E.m (E.v 9) (E.m (E.v 10) (E.v 2)))))) (E.m (E.v 6) (E.s (E.m (E.v 0) (E.g (E.m (E.v 3) (E.v 7)))) (E.m (E.v 9) (E.m (E.v 10) (E.v 3)))))) (E.m (E.v 8) (E.s (E.m (E.v 0) (E.s (E.m (E.v 7) (E.v 5)) (E.v 9))) (E.m (E.v 9) (E.m (E.v 10) (E.s (E.s (E.v 11) (E.v 7)) (E.v 5))))))) (by decide +kernel))).trans
              (lin4 m1 m2 m3 m4 (congrArg Prod.fst p1) (congrArg Prod.fst p2) (congrArg Prod.fst p3)
                (congrArg Prod.fst p4))).trans
              (Core.RingNF.ring_eq Core.IntRing.intRing [m1, d, w1.1, m2, w2.1, m3, w3.1, m4, w4.1, n, w1.2, w2.2, w3.2, w4.2] (E.a (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 1) (E.v 6)))) (E.m (E.v 7) (E.m (E.v 1) (E.v 8)))) (E.s (E.m (E.v 1) (E.a (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.v 6))) (E.m (E.v 7) (E.v 8)))) (E.m (E.v 9) (E.m E.z (E.a (E.a (E.a (E.m (E.v 0) (E.v 10)) (E.m (E.v 3) (E.v 11))) (E.m (E.v 5) (E.v 12))) (E.m (E.v 7) (E.v 13)))))) (by decide +kernel)))
            ((((Core.RingNF.ring_eq Core.IntRing.intRing [g1, m2, a1, m3, a2, m4, t, b1, b2, g2, m1, n] (E.a (E.a (E.m (E.v 0) (E.a (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.s (E.s (E.v 6) (E.v 7)) (E.v 8))))) (E.m (E.v 9) (E.a (E.s (E.s (E.m (E.v 10) (E.m (E.v 2) (E.v 4))) (E.m (E.v 1) (E.m (E.v 2) (E.v 8)))) (E.m (E.v 3) (E.m (E.v 4) (E.v 7)))) (E.m (E.v 5) (E.s (E.m (E.v 7) (E.v 8)) (E.v 11)))))) (E.m (E.v 6) (E.m (E.v 9) (E.a (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.s (E.s (E.v 6) (E.v 7)) (E.v 8))))))) (E.a (E.a (E.a (E.m (E.v 10) (E.a (E.a (E.m (E.v 0) E.z) (E.m (E.v 9) (E.m (E.v 2) (E.v 4)))) (E.m (E.v 6) (E.m (E.v 9) E.z)))) (E.m (E.v 1) (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 9) (E.g (E.m (E.v 2) (E.v 8))))) (E.m (E.v 6) (E.m (E.v 9) (E.v 2)))))) (E.m (E.v 3) (E.a (E.a (E.m (E.v 0) (E.v 4)) (E.m (E.v 9) (E.g (E.m (E.v 4) (E.v 7))))) (E.m (E.v 6) (E.m (E.v 9) (E.v 4)))))) (E.m (E.v 5) (E.a (E.a (E.m (E.v 0) (E.s (E.s (E.v 6) (E.v 7)) (E.v 8))) (E.m (E.v 9) (E.s (E.m (E.v 7) (E.v 8)) (E.v 11)))) (E.m (E.v 6) (E.m (E.v 9) (E.s (E.s (E.v 6) (E.v 7)) (E.v 8))))))) (by decide +kernel))).trans
              (lin4 m1 m2 m3 m4 (congrArg Prod.snd p1) (congrArg Prod.snd p2) (congrArg Prod.snd p3)
                (congrArg Prod.snd p4))).trans
              (Core.RingNF.ring_eq Core.IntRing.intRing [m1, d, w1.2, m2, w2.2, m3, w3.2, m4, w4.2, w1.1, w2.1, w3.1, w4.1, t] (E.a (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 1) (E.v 6)))) (E.m (E.v 7) (E.m (E.v 1) (E.v 8)))) (E.a (E.a (E.m (E.v 1) (E.a (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.v 6))) (E.m (E.v 7) (E.v 8)))) (E.m E.z (E.a (E.a (E.a (E.m (E.v 0) (E.v 9)) (E.m (E.v 3) (E.v 10))) (E.m (E.v 5) (E.v 11))) (E.m (E.v 7) (E.v 12))))) (E.m (E.v 13) (E.m E.z (E.a (E.a (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.v 6))) (E.m (E.v 7) (E.v 8)))))) (by decide +kernel))),
     fun ⟨w, hw, ez⟩ => by
        have ⟨k, y, ew⟩ := lat_elim hw
        refine ⟨comb t n a1 b1 a2 b2 (k * c1 + y * e1) (k * c2 + y * e2) (k * c3 + y * e3) (k * c4 + y * e4),
          comb_mem t n a1 b1 a2 b2 _ _ _ _, ?_⟩
        rw [ez, ew]
        exact pair_eq
          ((((Core.RingNF.ring_eq Core.IntRing.intRing [g1, k, c1, y, e1, a1, a2, c2, e2, b2, c3, e3, b1, c4, e4, n, g2, t] (E.s (E.m (E.v 0) (E.a (E.s (E.s (E.m (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.v 6))) (E.m (E.a (E.m (E.v 1) (E.v 7)) (E.m (E.v 3) (E.v 8))) (E.m (E.v 5) (E.v 9)))) (E.m (E.a (E.m (E.v 1) (E.v 10)) (E.m (E.v 3) (E.v 11))) (E.m (E.v 6) (E.v 12)))) (E.m (E.a (E.m (E.v 1) (E.v 13)) (E.m (E.v 3) (E.v 14))) (E.s (E.m (E.v 12) (E.v 9)) (E.v 15))))) (E.m (E.v 15) (E.m (E.v 16) (E.a (E.a (E.m (E.a (E.m (E.v 1) (E.v 7)) (E.m (E.v 3) (E.v 8))) (E.v 5)) (E.m (E.a (E.m (E.v 1) (E.v 10)) (E.m (E.v 3) (E.v 11))) (E.v 6))) (E.m (E.a (E.m (E.v 1) (E.v 13)) (E.m (E.v 3) (E.v 14))) (E.s (E.s (E.v 17) (E.v 12)) (E.v 9))))))) (E.a (E.m (E.v 1) (E.s (E.m (E.v 0) (E.a (E.s (E.s (E.m (E.v 2) (E.m (E.v 5) (E.v 6))) (E.m (E.v 7) (E.m (E.v 5) (E.v 9)))) (E.m (E.v 10) (E.m (E.v 6) (E.v 12)))) (E.m (E.v 13) (E.s (E.m (E.v 12) (E.v 9)) (E.v 15))))) (E.m (E.v 15) (E.m (E.v 16) (E.a (E.a (E.m (E.v 7) (E.v 5)) (E.m (E.v 10) (E.v 6))) (E.m (E.v 13) (E.s (E.s (E.v 17) (E.v 12)) (E.v 9)))))))) (E.m (E.v 3) (E.s (E.m (E.v 0) (E.a (E.s (E.s (E.m (E.v 4) (E.m (E.v 5) (E.v 6))) (E.m (E.v 8) (E.m (E.v 5) (E.v 9)))) (E.m (E.v 11) (E.m (E.v 6) (E.v 12)))) (E.m (E.v 14) (E.s (E.m (E.v 12) (E.v 9)) (E.v 15))))) (E.m (E.v 15) (E.m (E.v 16) (E.a (E.a (E.m (E.v 8) (E.v 5)) (E.m (E.v 11) (E.v 6))) (E.m (E.v 14) (E.s (E.s (E.v 17) (E.v 12)) (E.v 9))))))))) (by decide +kernel))).trans
            (lin2 k y (congrArg Prod.fst r1) (congrArg Prod.fst r2))).trans
            (Core.RingNF.ring_eq Core.IntRing.intRing [k, d, a3, y, b3, n] (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 2))) (E.m (E.v 3) (E.g (E.m (E.v 1) (E.v 4))))) (E.s (E.m (E.v 1) (E.s (E.m (E.v 2) (E.v 0)) (E.m (E.v 4) (E.v 3)))) (E.m (E.v 5) (E.m E.z (E.v 3)))) (by decide +kernel))).symm
          ((((Core.RingNF.ring_eq Core.IntRing.intRing [g1, k, c2, y, e2, a1, c3, e3, a2, c4, e4, t, b1, b2, g2, c1, e1, n] (E.a (E.a (E.m (E.v 0) (E.a (E.a (E.m (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.v 5)) (E.m (E.a (E.m (E.v 1) (E.v 6)) (E.m (E.v 3) (E.v 7))) (E.v 8))) (E.m (E.a (E.m (E.v 1) (E.v 9)) (E.m (E.v 3) (E.v 10))) (E.s (E.s (E.v 11) (E.v 12)) (E.v 13))))) (E.m (E.v 14) (E.a (E.s (E.s (E.m (E.a (E.m (E.v 1) (E.v 15)) (E.m (E.v 3) (E.v 16))) (E.m (E.v 5) (E.v 8))) (E.m (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 5) (E.v 13)))) (E.m (E.a (E.m (E.v 1) (E.v 6)) (E.m (E.v 3) (E.v 7))) (E.m (E.v 8) (E.v 12)))) (E.m (E.a (E.m (E.v 1) (E.v 9)) (E.m (E.v 3) (E.v 10))) (E.s (E.m (E.v 12) (E.v 13)) (E.v 17)))))) (E.m (E.v 11) (E.m (E.v 14) (E.a (E.a (E.m (E.a (E.m (E.v 1) (E.v 2)) (E.m (E.v 3) (E.v 4))) (E.v 5)) (E.m (E.a (E.m (E.v 1) (E.v 6)) (E.m (E.v 3) (E.v 7))) (E.v 8))) (E.m (E.a (E.m (E.v 1) (E.v 9)) (E.m (E.v 3) (E.v 10))) (E.s (E.s (E.v 11) (E.v 12)) (E.v 13))))))) (E.a (E.m (E.v 1) (E.a (E.a (E.m (E.v 0) (E.a (E.a (E.m (E.v 2) (E.v 5)) (E.m (E.v 6) (E.v 8))) (E.m (E.v 9) (E.s (E.s (E.v 11) (E.v 12)) (E.v 13))))) (E.m (E.v 14) (E.a (E.s (E.s (E.m (E.v 15) (E.m (E.v 5) (E.v 8))) (E.m (E.v 2) (E.m (E.v 5) (E.v 13)))) (E.m (E.v 6) (E.m (E.v 8) (E.v 12)))) (E.m (E.v 9) (E.s (E.m (E.v 12) (E.v 13)) (E.v 17)))))) (E.m (E.v 11) (E.m (E.v 14) (E.a (E.a (E.m (E.v 2) (E.v 5)) (E.m (E.v 6) (E.v 8))) (E.m (E.v 9) (E.s (E.s (E.v 11) (E.v 12)) (E.v 13)))))))) (E.m (E.v 3) (E.a (E.a (E.m (E.v 0) (E.a (E.a (E.m (E.v 4) (E.v 5)) (E.m (E.v 7) (E.v 8))) (E.m (E.v 10) (E.s (E.s (E.v 11) (E.v 12)) (E.v 13))))) (E.m (E.v 14) (E.a (E.s (E.s (E.m (E.v 16) (E.m (E.v 5) (E.v 8))) (E.m (E.v 4) (E.m (E.v 5) (E.v 13)))) (E.m (E.v 7) (E.m (E.v 8) (E.v 12)))) (E.m (E.v 10) (E.s (E.m (E.v 12) (E.v 13)) (E.v 17)))))) (E.m (E.v 11) (E.m (E.v 14) (E.a (E.a (E.m (E.v 4) (E.v 5)) (E.m (E.v 7) (E.v 8))) (E.m (E.v 10) (E.s (E.s (E.v 11) (E.v 12)) (E.v 13))))))))) (by decide +kernel))).trans
            (lin2 k y (congrArg Prod.snd r1) (congrArg Prod.snd r2))).trans
            (Core.RingNF.ring_eq Core.IntRing.intRing [k, y, d, a3, b3, t] (E.a (E.m (E.v 0) E.z) (E.m (E.v 1) (E.v 2))) (E.a (E.a (E.m (E.v 2) (E.v 1)) (E.m E.z (E.s (E.m (E.v 3) (E.v 0)) (E.m (E.v 4) (E.v 1))))) (E.m (E.v 5) (E.m E.z (E.v 1)))) (by decide +kernel))).symm⟩⟩

end ClassRank


/-!
# ClassRank.Principal — L0 a reduced lattice with `a > 1` is not principal

Let `Lat A b` be an ideal (`A c = b^2 - t b + n`) with `1 < A` and `4 A < D`. If `g Lat = d O`
for nonzero `g, d`, then `d = g l` with `l = A k + y (w - b)` in the lattice and both `A` and
`w - b` are multiples of `l`. Comparing the coefficients of `w` in `A conj(w - b)` gives
`-1 = M j` with `N(l) = A M`, and `4 A M = (2 A k + (t - 2b) y)^2 + D y^2`, which is impossible.
-/

namespace ClassRank

open Core.RingNF
open Core.IntRing

theorem key_subst {P Q R S P' Q' R' S' : Int} (t : Int)
    (h1 : P = P') (h2 : Q = Q') (h3 : R = R') (h4 : S = S') :
    P * (-S) + Q * (R + t * S) + t * (Q * (-S)) = P' * (-S') + Q' * (R' + t * S') + t * (Q' * (-S')) := by
  rw [h1, h2, h3, h4]

/-- The algebraic core: the four coordinate equations of `A = l mu`, `w - b = l nu` force
    `-1 = M j`. -/
theorem unit_of_factor (t n A b c k y m1 m2 n1 n2 : Int) (hA : A ≠ 0)
    (hc : b * b - t * b + n = A * c)
    (f2a : A = ((A * k - b * y) * m1 - n * (y * m2))) (f2b : 0 = ((A * k - b * y) * m2 + y * m1 + t * (y * m2))) (f3a : -b = ((A * k - b * y) * n1 - n * (y * n2))) (f3b : 1 = ((A * k - b * y) * n2 + y * n1 + t * (y * n2))) :
    (-1 : Int) = (A * (k * k) + (t - 2 * b) * (k * y) + c * (y * y)) * (m2 * n1 - m1 * n2) := by
  have id1 : ((A * k - b * y) * m1 - n * (y * m2)) * (-((A * k - b * y) * n2 + y * n1 + t * (y * n2))) + ((A * k - b * y) * m2 + y * m1 + t * (y * m2)) * (((A * k - b * y) * n1 - n * (y * n2)) + t * ((A * k - b * y) * n2 + y * n1 + t * (y * n2))) + t * (((A * k - b * y) * m2 + y * m1 + t * (y * m2)) * (-((A * k - b * y) * n2 + y * n1 + t * (y * n2))))
      = ((A * k - b * y) * (A * k - b * y) + t * ((A * k - b * y) * y) + n * (y * y)) * (m2 * n1 - m1 * n2) :=
    (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, b, y, m1, n, m2, n2, n1, t] (E.a (E.a (E.m (E.s (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 4)) (E.m (E.v 5) (E.m (E.v 3) (E.v 6)))) (E.g (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 7)) (E.m (E.v 3) (E.v 8))) (E.m (E.v 9) (E.m (E.v 3) (E.v 7)))))) (E.m (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 6)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 9) (E.m (E.v 3) (E.v 6)))) (E.a (E.s (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 8)) (E.m (E.v 5) (E.m (E.v 3) (E.v 7)))) (E.m (E.v 9) (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 7)) (E.m (E.v 3) (E.v 8))) (E.m (E.v 9) (E.m (E.v 3) (E.v 7)))))))) (E.m (E.v 9) (E.m (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 6)) (E.m (E.v 3) (E.v 4))) (E.m (E.v 9) (E.m (E.v 3) (E.v 6)))) (E.g (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 7)) (E.m (E.v 3) (E.v 8))) (E.m (E.v 9) (E.m (E.v 3) (E.v 7)))))))) (E.m (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3)))) (E.m (E.v 9) (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 3)))) (E.m (E.v 5) (E.m (E.v 3) (E.v 3)))) (E.s (E.m (E.v 6) (E.v 8)) (E.m (E.v 4) (E.v 7)))) (by decide +kernel))
  have idN : (A * k - b * y) * (A * k - b * y) + t * ((A * k - b * y) * y) + n * (y * y) = A * (A * (k * k) + (t - 2 * b) * (k * y) + c * (y * y)) := by
    have i1 : (A * k - b * y) * (A * k - b * y) + t * ((A * k - b * y) * y) + n * (y * y)
        = A * (A * (k * k) + (t - 2 * b) * (k * y)) + (b * b - t * b + n) * (y * y) :=
      (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, b, y, t, n] (E.a (E.a (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3)))) (E.m (E.v 4) (E.m (E.s (E.m (E.v 0) (E.v 1)) (E.m (E.v 2) (E.v 3))) (E.v 3)))) (E.m (E.v 5) (E.m (E.v 3) (E.v 3)))) (E.a (E.m (E.v 0) (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 4) (E.m (E.n 2) (E.v 2))) (E.m (E.v 1) (E.v 3))))) (E.m (E.a (E.s (E.m (E.v 2) (E.v 2)) (E.m (E.v 4) (E.v 2))) (E.v 5)) (E.m (E.v 3) (E.v 3)))) (by decide +kernel))
    rw [i1, hc]
    exact (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, t, b, y, c] (E.a (E.m (E.v 0) (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4))))) (E.m (E.m (E.v 0) (E.v 5)) (E.m (E.v 4) (E.v 4)))) (E.m (E.v 0) (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 4) (E.v 4))))) (by decide +kernel))
  have e := (key_subst t f2a f2b f3a f3b).trans id1
  rw [idN] at e
  have e2 : A * (-1) = A * ((A * (k * k) + (t - 2 * b) * (k * y) + c * (y * y)) * (m2 * n1 - m1 * n2)) :=
    (((Core.RingNF.ring_eq Core.IntRing.intRing [A, b, t] (E.m (E.v 0) (E.g E.o)) (E.a (E.a (E.m (E.v 0) (E.g E.o)) (E.m E.z (E.a (E.g (E.v 1)) (E.m (E.v 2) E.o)))) (E.m (E.v 2) (E.m E.z (E.g E.o)))) (by decide +kernel))).trans e).trans
      (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, t, b, y, c, m2, n1, m1, n2] (E.m (E.m (E.v 0) (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 4) (E.v 4))))) (E.s (E.m (E.v 6) (E.v 7)) (E.m (E.v 8) (E.v 9)))) (E.m (E.v 0) (E.m (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 4) (E.v 4)))) (E.s (E.m (E.v 6) (E.v 7)) (E.m (E.v 8) (E.v 9))))) (by decide +kernel))
  exact int_cancel hA e2

/-- `4 A M` as a sum of a square and `D y^2`. -/
theorem four_norm (t n A b c k y : Int) (hc : b * b - t * b + n = A * c) :
    (2 * A * k + (t - 2 * b) * y) * (2 * A * k + (t - 2 * b) * y) + (4 * n - t * t) * (y * y)
      = 4 * (A * (A * (k * k) + (t - 2 * b) * (k * y) + c * (y * y))) := by
  have i1 : (2 * A * k + (t - 2 * b) * y) * (2 * A * k + (t - 2 * b) * y) + (4 * n - t * t) * (y * y)
      = 4 * (A * (A * (k * k) + (t - 2 * b) * (k * y))) + 4 * ((b * b - t * b + n) * (y * y)) :=
    (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, t, b, y, n] (E.a (E.m (E.a (E.m (E.m (E.n 2) (E.v 0)) (E.v 1)) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.v 4))) (E.a (E.m (E.m (E.n 2) (E.v 0)) (E.v 1)) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.v 4)))) (E.m (E.s (E.m (E.n 4) (E.v 5)) (E.m (E.v 2) (E.v 2))) (E.m (E.v 4) (E.v 4)))) (E.a (E.m (E.n 4) (E.m (E.v 0) (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))))) (E.m (E.n 4) (E.m (E.a (E.s (E.m (E.v 3) (E.v 3)) (E.m (E.v 2) (E.v 3))) (E.v 5)) (E.m (E.v 4) (E.v 4))))) (by decide +kernel))
  rw [i1, hc]
  exact (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, t, b, y, c] (E.a (E.m (E.n 4) (E.m (E.v 0) (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))))) (E.m (E.n 4) (E.m (E.m (E.v 0) (E.v 5)) (E.m (E.v 4) (E.v 4))))) (E.m (E.n 4) (E.m (E.v 0) (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 4) (E.v 4)))))) (by decide +kernel))

/-- No integers with `-1 = M j` when `4 a M` is a square plus `D y^2`, `1 < a` and `4 a < D`. -/
theorem no_unit (t n : Int) (dN a : Nat) (A b c k y j : Int) (hAa : A = Int.ofNat a)
    (hD : 4 * n - t * t = Int.ofNat dN) (h1 : 2 ≤ a) (h4 : 4 * a < dN)
    (hc : b * b - t * b + n = A * c) (hj : (-1 : Int) = (A * (k * k) + (t - 2 * b) * (k * y) + c * (y * y)) * j) : False := by
  have f := four_norm t n A b c k y hc
  have g2 : ((2 * A * k + (t - 2 * b) * y) * (2 * A * k + (t - 2 * b) * y)
      + (4 * n - t * t) * (y * y)) * j = 4 * A * (-1) :=
    ((congrArg (fun s => s * j) f).trans (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, t, b, y, c, j] (E.m (E.m (E.n 4) (E.m (E.v 0) (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 4) (E.v 4)))))) (E.v 6)) (E.m (E.m (E.n 4) (E.v 0)) (E.m (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) (E.v 4)))) (E.m (E.v 5) (E.m (E.v 4) (E.v 4)))) (E.v 6))) (by decide +kernel))).trans
      (congrArg (fun s => 4 * A * s) hj.symm)
  rw [hD, sq_ofNat (2 * A * k + (t - 2 * b) * y), sq_ofNat y] at g2
  have g3 := congrArg Int.natAbs g2
  have r : Int.natAbs (4 * A * (-1)) = 4 * a * 1 := by
    rw [natAbs_mul, natAbs_mul, hAa]
    rfl
  have g4 : (Int.natAbs (2 * A * k + (t - 2 * b) * y) * Int.natAbs (2 * A * k + (t - 2 * b) * y)
      + dN * (Int.natAbs y * Int.natAbs y)) * Int.natAbs j = 4 * a * 1 :=
    ((natAbs_mul _ j).symm.trans g3).trans r
  cases hy : Int.natAbs y with
  | zero =>
    have y0 : y = 0 := natAbs_zero hy
    rw [y0] at hj
    have hj2 : (-1 : Int) = A * ((k * k) * j) :=
      hj.trans (Core.RingNF.ring_eq Core.IntRing.intRing [A, k, t, b, c, j] (E.m (E.a (E.a (E.m (E.v 0) (E.m (E.v 1) (E.v 1))) (E.m (E.s (E.v 2) (E.m (E.n 2) (E.v 3))) (E.m (E.v 1) E.z))) (E.m (E.v 4) (E.m E.z E.z))) (E.v 5)) (E.m (E.v 0) (E.m (E.m (E.v 1) (E.v 1)) (E.v 5))) (by decide +kernel))
    have hj3 := congrArg Int.natAbs hj2
    rw [natAbs_mul, hAa] at hj3
    have ha : a = 1 := nat_mul_one hj3.symm
    rw [ha] at h1
    exact absurd h1 (by decide)
  | succ m =>
    rw [hy] at g4
    have hJ : 1 ≤ Int.natAbs j := by
      cases hj0 : Int.natAbs j with
      | zero =>
        rw [hj0, Nat.mul_zero] at g4
        have a0 : 4 * a = 0 := (Nat.mul_one (4 * a)).symm.trans g4.symm
        have a1 : a = 0 := Or.elim (nat_mul_zero a0) (fun h => absurd h (by decide)) id
        rw [a1] at h1
        exact absurd h1 (by decide)
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have s1 : dN ≤ dN * ((m + 1) * (m + 1)) :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one dN).symm)
        (Nat.mul_le_mul_left dN (Nat.succ_le_succ (Nat.zero_le ((m + 1) * m + m))))
    have s2 := Nat.le_trans s1 (Nat.le_add_left (dN * ((m + 1) * (m + 1)))
      (Int.natAbs (2 * A * k + (t - 2 * b) * y) * Int.natAbs (2 * A * k + (t - 2 * b) * y)))
    have s3 := Nat.le_trans s2 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hJ))
    rw [g4, Nat.mul_one] at s3
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h4 s3)

theorem lat_gens (A b : Int) : Lat A b (A, 0) ∧ Lat A b (-b, 1) :=
  ⟨⟨1, (Core.RingNF.ring_eq Core.IntRing.intRing [A, b] (E.a (E.v 0) (E.m (E.v 1) E.z)) (E.m (E.v 0) E.o) (by decide +kernel))⟩, ⟨0, (Core.RingNF.ring_eq Core.IntRing.intRing [b, A] (E.a (E.g (E.v 0)) (E.m (E.v 0) E.o)) (E.m (E.v 1) E.z) (by decide +kernel))⟩⟩

/-- A lattice `Lat a b` that is an ideal, with `1 < a` and `4 a < D`, is not similar to the whole
    order: its class is not the principal class. -/
theorem lat_not_principal (t n : Int) (dN a : Nat) (b c : Int)
    (hD : 4 * n - t * t = Int.ofNat dN) (h1 : 2 ≤ a) (h4 : 4 * a < dN)
    (hc : b * b - t * b + n = Int.ofNat a * c) : ¬ Sim t n (Lat (Int.ofNat a) b) Whole := by
  intro ⟨g, d, hg, _, H⟩
  have hpos : 0 < dN := Nat.lt_of_le_of_lt (Nat.zero_le _) h4
  have hA : Int.ofNat a ≠ 0 := fun h => by
    have a0 : a = 0 := Int.ofNat.inj h
    rw [a0] at h1
    exact absurd h1 (by decide)
  have ⟨lam, hlam, e1⟩ := (H d).mpr ⟨(1, 0), True.intro, (qmul_one t n d).symm⟩
  have ⟨mu, _, e2⟩ := (H (qmul t n g (Int.ofNat a, 0))).mp ⟨(Int.ofNat a, 0), (lat_gens (Int.ofNat a) b).1, rfl⟩
  have ⟨nu, _, e3⟩ := (H (qmul t n g (-b, 1))).mp ⟨(-b, 1), (lat_gens (Int.ofNat a) b).2, rfl⟩
  rw [e1, qmul_assoc] at e2 e3
  have f2 := q_cancel t n dN hD hpos hg e2
  have f3 := q_cancel t n dN hD hpos hg e3
  have ⟨k, y, el⟩ := lat_elim hlam
  rw [el] at f2 f3
  exact no_unit t n dN a (Int.ofNat a) b c k y (mu.2 * nu.1 - mu.1 * nu.2) rfl hD h1 h4 hc
    (unit_of_factor t n (Int.ofNat a) b c k y mu.1 mu.2 nu.1 nu.2 hA hc
      (congrArg Prod.fst f2) (congrArg Prod.snd f2) (congrArg Prod.fst f3) (congrArg Prod.snd f3))

end ClassRank


/-!
# ClassRank.Check — L0 a kernel-evaluated certificate for a subgroup `(Z/l)^3` of a class group

A certificate holds the order (`t`, `n`, `D`), three ideals `I1, I2, I3` as lattices, and for
every exponent vector `(e1, e2, e3)` below `l` one natural number packing a reduced lattice and
the data of one product step from the node with one generator less. The Boolean `check`
verifies every step with integer additions, multiplications and comparisons; `independent`
turns `check = true` into: no product `I1^e1 I2^e2 I3^e3` with a nonzero exponent vector is
similar to the whole order. `closeOk` adds the three steps showing that `Ii^l` is principal.
-/

namespace ClassRank

open Core.RingNF

/-! ## 1. Decoding and exact quotients -/

/-- A quotient candidate; exactness is always tested by a multiplication. -/
def idiv (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat m => Int.ofNat (m / d)
  | Int.negSucc m => Int.neg (Int.ofNat ((m + 1) / d))

/-- Signed value of a field: `2k` is `k`, `2k + 1` is `-(k + 1)`. -/
def zz (m : Nat) : Int :=
  match m % 2 with
  | 0 => Int.ofNat (m / 2)
  | _ + 1 => Int.negSucc (m / 2)

/-- Field `i` of width `W` bits of the packed number `N`. -/
def fld (W N i : Nat) : Int := zz ((N >>> (W * i)) % 2 ^ W)

/-- Conjunction over `0, ..., k - 1`. -/
noncomputable def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => allB k f && f k

theorem allB_sound {f : Nat → Bool} : ∀ {k : Nat}, allB k f = true → ∀ j, j < k → f j = true
  | 0, _, j, hj => (Nat.not_lt_zero j hj).elim
  | _ + 1, h, j, hj =>
    Or.elim (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj))
      (fun hlt => allB_sound (andb h).1 j hlt)
      (fun heq => heq ▸ (andb h).2)

theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

/-! ## 2. One product step -/

/-- `g (px, py) = d w` with `w` in `Lat a3 b3`. -/
noncomputable def inLat (t n g1 g2 : Int) (d a3 : Nat) (b3 px py : Int) : Bool :=
  decide ((qmul t n (g1, g2) (px, py)).1 = Int.ofNat d * idiv (qmul t n (g1, g2) (px, py)).1 d) &&
  (decide ((qmul t n (g1, g2) (px, py)).2 = Int.ofNat d * idiv (qmul t n (g1, g2) (px, py)).2 d) &&
   decide (idiv (qmul t n (g1, g2) (px, py)).1 d + b3 * idiv (qmul t n (g1, g2) (px, py)).2 d
      = Int.ofNat a3 * idiv (idiv (qmul t n (g1, g2) (px, py)).1 d
          + b3 * idiv (qmul t n (g1, g2) (px, py)).2 d) a3))

theorem inLat_sound {t n g1 g2 : Int} {d a3 : Nat} {b3 px py : Int}
    (h : inLat t n g1 g2 d a3 b3 px py = true) :
    ∃ (w : Int × Int) (k : Int),
      qmul t n (g1, g2) (px, py) = (Int.ofNat d * w.1, Int.ofNat d * w.2) ∧
      w.1 + b3 * w.2 = Int.ofNat a3 * k :=
  have h1 := (andb h).1
  have h2 := (andb (andb h).2).1
  have h3 := (andb (andb h).2).2
  ⟨(idiv (qmul t n (g1, g2) (px, py)).1 d, idiv (qmul t n (g1, g2) (px, py)).2 d), _,
    pair_eq (of_decide_eq_true h1) (of_decide_eq_true h2), of_decide_eq_true h3⟩

/-- The test of `g (Lat a1 b1 * Lat a2 b2) = d Lat a3 b3`. -/
noncomputable def stepOk (t n : Int) (a1 : Nat) (b1 : Int) (a2 : Nat) (b2 g1 g2 : Int) (d a3 : Nat)
    (b3 c1 c2 c3 c4 e1 e2 e3 e4 : Int) : Bool :=
  Nat.ble 1 d && (Nat.ble 1 (Int.natAbs g1 + Int.natAbs g2) &&
  (inLat t n g1 g2 d a3 b3 (Int.ofNat a1 * Int.ofNat a2) 0 &&
  (inLat t n g1 g2 d a3 b3 (-(Int.ofNat a1 * b2)) (Int.ofNat a1) &&
  (inLat t n g1 g2 d a3 b3 (-(Int.ofNat a2 * b1)) (Int.ofNat a2) &&
  (inLat t n g1 g2 d a3 b3 (b1 * b2 - n) (t - b1 - b2) &&
  (decide ((qmul t n (g1, g2) (comb t n (Int.ofNat a1) b1 (Int.ofNat a2) b2 c1 c2 c3 c4)).1
      = Int.ofNat d * Int.ofNat a3) &&
  (decide ((qmul t n (g1, g2) (comb t n (Int.ofNat a1) b1 (Int.ofNat a2) b2 c1 c2 c3 c4)).2 = 0) &&
  (decide ((qmul t n (g1, g2) (comb t n (Int.ofNat a1) b1 (Int.ofNat a2) b2 e1 e2 e3 e4)).1
      = -(Int.ofNat d * b3)) &&
   decide ((qmul t n (g1, g2) (comb t n (Int.ofNat a1) b1 (Int.ofNat a2) b2 e1 e2 e3 e4)).2
      = Int.ofNat d)))))))))

theorem stepOk_sound {t n : Int} {a1 : Nat} {b1 : Int} {a2 : Nat} {b2 g1 g2 : Int} {d a3 : Nat}
    {b3 c1 c2 c3 c4 e1 e2 e3 e4 : Int}
    (h : stepOk t n a1 b1 a2 b2 g1 g2 d a3 b3 c1 c2 c3 c4 e1 e2 e3 e4 = true) :
    Sim t n (IMul t n (Lat (Int.ofNat a1) b1) (Lat (Int.ofNat a2) b2)) (Lat (Int.ofNat a3) b3) := by
  have hd := (andb h).1
  have h1 := (andb h).2
  have hg := (andb h1).1
  have h2 := (andb h1).2
  have ⟨w1, k1, p1, q1⟩ := inLat_sound (andb h2).1
  have h3 := (andb h2).2
  have ⟨w2, k2, p2, q2⟩ := inLat_sound (andb h3).1
  have h4 := (andb h3).2
  have ⟨w3, k3, p3, q3⟩ := inLat_sound (andb h4).1
  have h5 := (andb h4).2
  have ⟨w4, k4, p4, q4⟩ := inLat_sound (andb h5).1
  have h6 := (andb h5).2
  have r1a := of_decide_eq_true (andb h6).1
  have h7 := (andb h6).2
  have r1b := of_decide_eq_true (andb h7).1
  have h8 := (andb h7).2
  have r2a := of_decide_eq_true (andb h8).1
  have r2b := of_decide_eq_true (andb h8).2
  have ng : (g1, g2) ≠ (0, 0) := fun e => by
    have e1 : g1 = 0 := congrArg Prod.fst e
    have e2 : g2 = 0 := congrArg Prod.snd e
    rw [e1, e2] at hg
    exact Bool.noConfusion hg
  have nd : Int.ofNat d ≠ 0 := fun e => by
    have e1 : d = 0 := Int.ofNat.inj e
    rw [e1] at hd
    exact Bool.noConfusion hd
  exact step_sim t n (Int.ofNat a1) b1 (Int.ofNat a2) b2 g1 g2 (Int.ofNat d) (Int.ofNat a3) b3
    c1 c2 c3 c4 e1 e2 e3 e4 w1 w2 w3 w4 k1 k2 k3 k4 ng nd p1 q1 p2 q2 p3 q3 p4 q4
    (pair_eq r1a r1b) (pair_eq r2a r2b)

/-! ## 3. The certificate -/

structure Cert where
  t : Int
  n : Int
  dN : Nat
  l : Nat
  W : Nat
  a1 : Nat
  b1 : Int
  a2 : Nat
  b2 : Int
  a3 : Nat
  b3 : Int
  tab : List (List (List Nat))

def node (C : Cert) (e1 e2 e3 : Nat) : Nat := nth 0 (nth [] (nth [] C.tab e1) e2) e3

def latA (C : Cert) (N : Nat) : Nat := Int.natAbs (fld C.W N 0)

def latB (C : Cert) (N : Nat) : Int := fld C.W N 1

/-- The lattice packed in a node. -/
def LatN (C : Cert) (N : Nat) : Int × Int → Prop := Lat (Int.ofNat (latA C N)) (latB C N)

def I1 (C : Cert) : Int × Int → Prop := Lat (Int.ofNat C.a1) C.b1
def I2 (C : Cert) : Int × Int → Prop := Lat (Int.ofNat C.a2) C.b2
def I3 (C : Cert) : Int × Int → Prop := Lat (Int.ofNat C.a3) C.b3

/-- The ideal `I1^e1 I2^e2 I3^e3`. -/
def Prod3 (C : Cert) (e1 e2 e3 : Nat) : Int × Int → Prop :=
  mulPow C.t C.n (mulPow C.t C.n (mulPow C.t C.n Whole (I1 C) e1) (I2 C) e2) (I3 C) e3

/-- The step from the node `Np` to the node `N` through the generator `Lat a2 b2`. -/
noncomputable def stepNode (C : Cert) (Np : Nat) (a2 : Nat) (b2 : Int) (N : Nat) : Bool :=
  stepOk C.t C.n (latA C Np) (latB C Np) a2 b2 (fld C.W N 2) (fld C.W N 3)
    (Int.natAbs (fld C.W N 4)) (latA C N) (latB C N)
    (fld C.W N 5) (fld C.W N 6) (fld C.W N 7) (fld C.W N 8)
    (fld C.W N 9) (fld C.W N 10) (fld C.W N 11) (fld C.W N 12)

theorem stepNode_sound {C : Cert} {Np : Nat} {a2 : Nat} {b2 : Int} {N : Nat}
    (h : stepNode C Np a2 b2 N = true) :
    Sim C.t C.n (IMul C.t C.n (LatN C Np) (Lat (Int.ofNat a2) b2)) (LatN C N) :=
  stepOk_sound h

/-- The lattice of a node is an ideal with `1 < a` and `4 a < D`. -/
noncomputable def goodNode (C : Cert) (N : Nat) : Bool :=
  Nat.ble 2 (latA C N) && (Nat.ble (4 * latA C N + 1) C.dN &&
    decide (latB C N * latB C N - C.t * latB C N + C.n
      = Int.ofNat (latA C N) * idiv (latB C N * latB C N - C.t * latB C N + C.n) (latA C N)))

noncomputable def check (C : Cert) : Bool :=
  decide (4 * C.n - C.t * C.t = Int.ofNat C.dN) && (Nat.ble 1 C.dN &&
  (Nat.beq (latA C (node C 0 0 0)) 1 &&
  allB C.l (fun e1 =>
    (Nat.beq e1 0 || stepNode C (node C (e1 - 1) 0 0) C.a1 C.b1 (node C e1 0 0)) &&
    allB C.l (fun e2 =>
      (Nat.beq e2 0 || stepNode C (node C e1 (e2 - 1) 0) C.a2 C.b2 (node C e1 e2 0)) &&
      allB C.l (fun e3 =>
        (Nat.beq e3 0 || stepNode C (node C e1 e2 (e3 - 1)) C.a3 C.b3 (node C e1 e2 e3)) &&
        ((Nat.beq e1 0 && (Nat.beq e2 0 && Nat.beq e3 0)) || goodNode C (node C e1 e2 e3)))))))

/-! ## 4. Soundness -/

section Sound

variable (C : Cert) (h : check C = true)

include h in
theorem disc_eq : 4 * C.n - C.t * C.t = Int.ofNat C.dN := of_decide_eq_true (andb h).1

include h in
theorem disc_pos : 0 < C.dN := ble_le (andb (andb h).2).1

include h in
theorem levels : allB C.l (fun e1 =>
    (Nat.beq e1 0 || stepNode C (node C (e1 - 1) 0 0) C.a1 C.b1 (node C e1 0 0)) &&
    allB C.l (fun e2 =>
      (Nat.beq e2 0 || stepNode C (node C e1 (e2 - 1) 0) C.a2 C.b2 (node C e1 e2 0)) &&
      allB C.l (fun e3 =>
        (Nat.beq e3 0 || stepNode C (node C e1 e2 (e3 - 1)) C.a3 C.b3 (node C e1 e2 e3)) &&
        ((Nat.beq e1 0 && (Nat.beq e2 0 && Nat.beq e3 0)) || goodNode C (node C e1 e2 e3))))) = true :=
  (andb (andb (andb h).2).2).2

include h in
theorem chain1 : ∀ e1, e1 < C.l →
    Sim C.t C.n (mulPow C.t C.n Whole (I1 C) e1) (LatN C (node C e1 0 0))
  | 0, _ => by
    have hr : latA C (node C 0 0 0) = 1 := Nat.eq_of_beq_eq_true (andb (andb (andb h).2).2).1
    have s := sim_whole C.t C.n (latB C (node C 0 0 0))
    unfold LatN
    rw [hr]
    exact s
  | e1 + 1, hlt =>
    sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
      (sim_imul C.t C.n (I1 C) (chain1 e1 (Nat.lt_of_succ_lt hlt)))
      (stepNode_sound (andb (allB_sound (levels C h) (e1 + 1) hlt)).1)

include h in
theorem chain2 (e1 : Nat) (h1 : e1 < C.l) : ∀ e2, e2 < C.l →
    Sim C.t C.n (mulPow C.t C.n (mulPow C.t C.n Whole (I1 C) e1) (I2 C) e2) (LatN C (node C e1 e2 0))
  | 0, _ => chain1 C h e1 h1
  | e2 + 1, hlt =>
    sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
      (sim_imul C.t C.n (I2 C) (chain2 e1 h1 e2 (Nat.lt_of_succ_lt hlt)))
      (stepNode_sound (andb (allB_sound (andb (allB_sound (levels C h) e1 h1)).2 (e2 + 1) hlt)).1)

include h in
theorem chain3 (e1 e2 : Nat) (h1 : e1 < C.l) (h2 : e2 < C.l) : ∀ e3, e3 < C.l →
    Sim C.t C.n (Prod3 C e1 e2 e3) (LatN C (node C e1 e2 e3))
  | 0, _ => chain2 C h e1 h1 e2 h2
  | e3 + 1, hlt =>
    sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
      (sim_imul C.t C.n (I3 C) (chain3 e1 e2 h1 h2 e3 (Nat.lt_of_succ_lt hlt)))
      (stepNode_sound (andb (allB_sound (andb (allB_sound (andb (allB_sound (levels C h) e1 h1)).2
        e2 h2)).2 (e3 + 1) hlt)).1)

theorem nonzero_case : ∀ (e1 e2 e3 : Nat) (X : Bool),
    ((Nat.beq e1 0 && (Nat.beq e2 0 && Nat.beq e3 0)) || X) = true →
    (e1 = 0 → e2 = 0 → e3 = 0 → False) → X = true
  | 0, 0, 0, _, _, hne => (hne rfl rfl rfl).elim
  | 0, 0, _ + 1, _, hx, _ => hx
  | 0, _ + 1, _, _, hx, _ => hx
  | _ + 1, _, _, _, hx, _ => hx

theorem good_not_principal {N : Nat} (hg : goodNode C N = true) (h : check C = true) :
    ¬ Sim C.t C.n (LatN C N) Whole :=
  lat_not_principal C.t C.n C.dN (latA C N) (latB C N) _ (disc_eq C h)
    (ble_le (andb hg).1) (ble_le (andb (andb hg).2).1) (of_decide_eq_true (andb (andb hg).2).2)

include h in
/-- No product `I1^e1 I2^e2 I3^e3` with exponents below `l`, not all zero, is in the principal
    class. -/
theorem independent (e1 e2 e3 : Nat) (h1 : e1 < C.l) (h2 : e2 < C.l) (h3 : e3 < C.l)
    (hne : e1 = 0 → e2 = 0 → e3 = 0 → False) : ¬ Sim C.t C.n (Prod3 C e1 e2 e3) Whole := fun hs =>
  good_not_principal C
    (nonzero_case e1 e2 e3 _
      (andb (allB_sound (andb (allB_sound (andb (allB_sound (levels C h) e1 h1)).2 e2 h2)).2 e3 h3)).2 hne) h
    (sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
      (sim_symm C.t C.n (chain3 C h e1 e2 h1 h2 e3 h3)) hs)

/-- The closing steps: from the nodes `(k, 0, 0)`, `(0, k, 0)`, `(0, 0, k)` with `l = k + 1`, one
    more multiplication by the generator gives the whole order. -/
noncomputable def closeOk (C : Cert) (k c1 c2 c3 : Nat) : Bool :=
  Nat.beq C.l (k + 1) &&
  ((stepNode C (node C k 0 0) C.a1 C.b1 c1 && Nat.beq (latA C c1) 1) &&
  ((stepNode C (node C 0 k 0) C.a2 C.b2 c2 && Nat.beq (latA C c2) 1) &&
   (stepNode C (node C 0 0 k) C.a3 C.b3 c3 && Nat.beq (latA C c3) 1)))

theorem to_whole {S : Int × Int → Prop} {N : Nat} (h : check C = true)
    (hs : Sim C.t C.n S (LatN C N)) (h1 : Nat.beq (latA C N) 1 = true) : Sim C.t C.n S Whole := by
  have hr : latA C N = 1 := Nat.eq_of_beq_eq_true h1
  unfold LatN at hs
  rw [hr] at hs
  exact sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h) hs
    (sim_symm C.t C.n (sim_whole C.t C.n (latB C N)))

include h in
/-- The `l`-th power of every generator is in the principal class. -/
theorem powers_principal (k c1 c2 c3 : Nat) (hc : closeOk C k c1 c2 c3 = true) :
    Sim C.t C.n (mulPow C.t C.n Whole (I1 C) (k + 1)) Whole ∧
    Sim C.t C.n (mulPow C.t C.n Whole (I2 C) (k + 1)) Whole ∧
    Sim C.t C.n (mulPow C.t C.n Whole (I3 C) (k + 1)) Whole := by
  have hl : C.l = k + 1 := Nat.eq_of_beq_eq_true (andb hc).1
  have hk : k < C.l := hl ▸ Nat.lt_succ_self k
  have h0 : 0 < C.l := hl ▸ Nat.succ_pos k
  have s1 := (andb (andb hc).2).1
  have s2 := (andb (andb (andb hc).2).2).1
  have s3 := (andb (andb (andb hc).2).2).2
  have t1 := sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
    (sim_imul C.t C.n (I1 C) (chain1 C h k hk)) (stepNode_sound (andb s1).1)
  have t2 := sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
    (sim_imul C.t C.n (I2 C) (chain2 C h 0 h0 k hk)) (stepNode_sound (andb s2).1)
  have t3 := sim_trans C.t C.n C.dN (disc_eq C h) (disc_pos C h)
    (sim_imul C.t C.n (I3 C) (chain3 C h 0 0 h0 h0 k hk)) (stepNode_sound (andb s3).1)
  exact ⟨to_whole C h t1 (andb s1).2, to_whole C h t2 (andb s2).2, to_whole C h t3 (andb s3).2⟩

end Sound

end ClassRank


/-!
# ClassRank.Pratt — L0 primes by Lucas (Pratt) certificates

Natsuki Yamaguchi (Copull) https://copull.ai https://github.com/copull-ai/proofs
SPDX-License-Identifier: MIT

`Prime n` says that `n > 1` and that `n` divides a product only when it divides a factor.
`certify` proves it from an element `a` with `a^(n-1) = 1 mod n` and `a^((n-1)/p) != 1 mod n`
for every prime `p` of a complete factorisation of `n - 1`; the powers are computed by repeated
squaring on short integers. The arithmetic of remainders comes from `Core.Word`.
-/

namespace DivisorArithmetic

open Core.Word

theorem multiple {x y : Nat} (hy : 0 < y) (hx : x % y = 0) : x = y * (x / y) := by
  have he := division x y hy
  rw [hx] at he
  exact he.symm

theorem zeroRem {x y z : Nat} (hy : 0 < y) (he : x = y * z) : x % y = 0 :=
  (components x y z 0 hy hy he.symm).2

end DivisorArithmetic

namespace PrattPrime
open DivisorArithmetic
open Core.Word
open Core.RingNF

def DistinctOn (k : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < k → j < k → f i = f j → i = j

theorem finiteBound {k m : Nat} (f : Nat → Nat)
    (hr : ∀ i, i < k → 0 < f i ∧ f i ≤ m) (hi : DistinctOn k f) : k ≤ m := by
  induction k generalizing m f with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk := Nat.lt_succ_self k
    have hl := hr k hk
    cases m with
    | zero => exact False.elim (Nat.not_le_of_lt hl.1 hl.2)
    | succ m =>
      let g := fun i => if f i = m + 1 then f k else f i
      have avoid : ∀ i, i < k → f i ≠ f k := by
        intro i he eq
        exact Nat.ne_of_lt he (hi i k (Nat.lt_trans he hk) hk eq)
      have bound : ∀ i, i < k → 0 < g i ∧ g i ≤ m := by
        intro i he
        have h := hr i (Nat.lt_trans he hk)
        unfold g
        split
        · rename_i eq
          exact ⟨hl.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hl.2
            (fun ht => avoid i he (eq.trans ht.symm)))⟩
        · exact ⟨h.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h.2 (by assumption))⟩
      have inj : DistinctOn k g := by
        intro i j h1 h2 eq
        apply hi i j (Nat.lt_trans h1 hk) (Nat.lt_trans h2 hk)
        unfold g at eq
        split at eq <;> split at eq
        · exact Eq.trans (by assumption) (Eq.symm (by assumption))
        · exact False.elim (avoid j h2 eq.symm)
        · exact False.elim (avoid i h1 eq)
        · exact eq
      exact Nat.succ_le_succ (ih g bound inj)

theorem noHole {m : Nat} (f : Nat → Nat)
    (hr : ∀ i, i < m → 0 < f i ∧ f i ≤ m) (hi : DistinctOn m f)
    (y : Nat) (hy : 0 < y ∧ y ≤ m) (hole : ∀ i, i < m → f i ≠ y) : False := by
  let g := fun i => if i < m then f i else y
  have bound : ∀ i, i < m + 1 → 0 < g i ∧ g i ≤ m := by
    intro i _
    unfold g
    split
    · exact hr i (by assumption)
    · exact hy
  have inj : DistinctOn (m + 1) g := by
    intro i j h1 h2 eq
    unfold g at eq
    split at eq <;> split at eq
    · exact hi i j (by assumption) (by assumption) eq
    · exact False.elim (hole i (by assumption) eq)
    · exact False.elim (hole j (by assumption) eq.symm)
    · exact (Nat.eq_of_lt_succ_of_not_lt h1 (by assumption)).trans
        (Nat.eq_of_lt_succ_of_not_lt h2 (by assumption)).symm
  exact Nat.lt_irrefl _ (finiteBound g bound inj)

def Prime (n : Nat) : Prop :=
  1 < n ∧ ∀ x y, (x * y) % n = 0 → x % n = 0 ∨ y % n = 0

theorem leftUnit {n x : Nat} (hn : 0 < n) (hx : x % n = 1) (y : Nat) :
    (x * y) % n = y % n := by
  rw [← mod_mul x y n hn, hx, Nat.one_mul]

theorem undoUnit {n a m : Nat} (hn : 0 < n) (ha : a ^ m % n = 1)
    {i : Nat} (hi : i ≤ m) : (a ^ (m - i) * (a ^ i % n)) % n = 1 := by
  rw [Nat.mul_comm, mod_mul _ _ _ hn, Nat.mul_comm, pow_add_w, putBack hi, ha]

theorem periodGap {a m n i j : Nat} (hn : 0 < n) (ha : a ^ m % n = 1)
    (hi : i ≤ m) (he : a ^ i % n = a ^ (i + j) % n) : a ^ j % n = 1 := by
  have hu := undoUnit hn ha hi
  rw [he, Nat.mul_comm, mod_mul _ _ _ hn, Nat.mul_comm, ← pow_add_w,
    ← mulA, pow_add_w, putBack hi, leftUnit hn ha] at hu
  exact hu

theorem primeOfOrder {a m n : Nat} (hn : 1 < n) (hm : m + 1 = n)
    (ha : a ^ m % n = 1) (hs : ∀ r, 0 < r → r < m → a ^ r % n ≠ 1) :
    Prime n := by
  have hp := Nat.lt_trans (Nat.zero_lt_succ 0) hn
  let f := fun i => a ^ i % n
  have bound : ∀ i, i < m → 0 < f i ∧ f i ≤ m := by
    intro i hi
    have hu := undoUnit hp ha (Nat.le_of_lt hi)
    have hpos : 0 < f i := by
      apply Nat.zero_lt_of_ne_zero
      intro he
      change a ^ i % n = 0 at he
      rw [he, Nat.mul_zero] at hu
      exact Nat.ne_of_lt (Nat.zero_lt_succ 0) hu
    exact ⟨hpos, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (rem_lt _ n hp) (Nat.le_of_eq hm.symm))⟩
  have avoid : ∀ i j, i < j → j < m → f i ≠ f j := by
    intro i j hij hj he
    obtain ⟨r, hr⟩ := Nat.le.dest hij
    rw [Nat.succ_add, ← Nat.add_succ] at hr
    rw [← hr] at he
    have ht : r + 1 < m := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ i) (Nat.le_of_eq hr)) hj
    exact hs (r + 1) (Nat.zero_lt_succ r) ht
      (periodGap hp ha (Nat.le_of_lt (Nat.lt_trans hij hj)) he)
  have inject : DistinctOn m f := by
    intro i j hi hj he
    cases lt_trichotomy_w i j with
    | inl h => exact False.elim (avoid i j h hj he)
    | inr h =>
      cases h with
      | inl e => exact e
      | inr h => exact False.elim (avoid j i h hi he.symm)
  refine ⟨hn, ?_⟩
  intro x y he
  cases Nat.lt_or_ge 0 (x % n) with
  | inr hz => exact Or.inl (Nat.eq_zero_of_le_zero hz)
  | inl hx =>
    apply Or.inr
    apply Nat.eq_zero_of_not_pos
    intro hy
    refine noHole f bound inject (x % n) ⟨hx, ?_⟩ ?_
    · have hlt := rem_lt x n hp
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq hm.symm))
    · intro i hi eq
      have hu := undoUnit hp ha (Nat.le_of_lt hi)
      change a ^ i % n = x % n at eq
      rw [eq, Nat.mul_comm, mod_mul _ _ _ hp, Nat.mul_comm] at hu
      have h := leftUnit hp hu y
      rw [mulA, Nat.mul_comm, ← mod_mul (x*y) _ _ hp, he, Nat.zero_mul] at h
      exact Nat.ne_of_lt hy h

end PrattPrime

/-!
Prime factorizations and an order certificate.
To certify n, factor m = n−1, give an element of order dividing m, and
exclude the exponent m/p for each prime p in the factorization.
-/
namespace PrattPrime
open DivisorArithmetic
open Core.Word
open Core.RingNF

inductive Factored : Nat → List Nat → Prop where
  | one : Factored 1 []
  | next {p t : Nat} {xs : List Nat} :
      Prime p → Factored t xs → Factored (p * t) (p :: xs)

theorem productCancel {p x y : Nat} (hp : 0 < p) (e : p * x = p * y) : x = y :=
  (components (p * x) p x 0 hp hp rfl).1.symm.trans
    (components (p * x) p y 0 hp hp e.symm).1

theorem divisorCases {p t d u : Nat} (hp : Prime p) (he : d * u = p * t) :
    (∃ x, d = p * x ∧ x * u = t) ∨ (∃ y, u = p * y ∧ d * y = t) := by
  have pos := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  cases hp.2 d u (zeroRem pos he) with
  | inl hd =>
    have ex := multiple pos hd
    refine Or.inl ⟨d / p, ex, productCancel pos ?_⟩
    rw [← mulA, ← ex, he]
  | inr hu =>
    have ey := multiple pos hu
    refine Or.inr ⟨u / p, ey, productCancel pos ?_⟩
    rw [← mulA, Nat.mul_comm p d, mulA, ← ey, he]

def Reduced (a m n : Nat) : List Nat → Prop
  | [] => True
  | p :: xs => a ^ (m / p) % n ≠ 1 ∧ Reduced a m n xs

theorem pickFactor {a m n t : Nat} {xs : List Nat} (hf : Factored t xs)
    (hr : Reduced a m n xs) (d u : Nat) (hd : 1 < d) (he : d * u = t) :
    ∃ p v, 0 < p ∧ d = p * v ∧ a ^ (m / p) % n ≠ 1 := by
  induction hf generalizing u with
  | one =>
    cases u with
    | zero => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ 0) he)
    | succ u =>
      have h := Nat.le_mul_of_pos_right d (Nat.zero_lt_succ u)
      exact False.elim (Nat.not_le_of_lt hd (Nat.le_trans h (Nat.le_of_eq he)))
  | @next p t xs hp _ ih =>
    rw [Reduced] at hr
    cases divisorCases hp he with
    | inl h =>
      obtain ⟨v, e, _⟩ := h
      exact ⟨p, v, Nat.lt_trans (Nat.zero_lt_succ 0) hp.1, e, hr.1⟩
    | inr h =>
      obtain ⟨v, _, e⟩ := h
      exact ih hr.2 v e

theorem multiplePeriod {a k n : Nat} (hn : 1 < n) (ha : a ^ k % n = 1) (u : Nat) :
    a ^ (k * u) % n = 1 := by
  induction u with
  | zero => exact modSmall hn
  | succ u ih =>
    rw [Nat.mul_succ, ← pow_add_w, leftUnit (Nat.lt_trans (Nat.zero_lt_succ 0) hn) ih, ha]

theorem periodComplete {a m n : Nat} {xs : List Nat} (hn : 1 < n)
    (hf : Factored m xs) (ha : a ^ m % n = 1) (hr : Reduced a m n xs)
    (r : Nat) (hz : 0 < r) (hl : r < m) : a ^ r % n ≠ 1 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro he
    have split := division m r hz
    have hre : a ^ (m % r) % n = 1 := by
      have hh := multiplePeriod hn he (m / r)
      have ht := congrArg (fun x => a ^ x % n) split
      change a ^ (r * (m / r) + m % r) % n = a ^ m % n at ht
      rw [← pow_add_w, leftUnit (Nat.lt_trans (Nat.zero_lt_succ 0) hn) hh, ha] at ht
      exact ht
    have hs := rem_lt m r hz
    have hzero := Nat.eq_zero_of_not_pos
      (fun hh => ih _ hs hh (Nat.lt_trans hs hl) hre)
    rw [hzero, Nat.add_zero] at split
    have hd : 1 < m / r := Nat.lt_of_not_ge (fun hu =>
      Nat.not_le_of_lt hl (Nat.le_trans (Nat.le_of_eq split.symm)
        (Nat.le_trans (Nat.mul_le_mul_left r hu) (Nat.le_of_eq (Nat.mul_one r)))))
    obtain ⟨p, v, hp, hv, hbad⟩ :=
      pickFactor hf hr (m / r) r hd ((Nat.mul_comm _ _).trans split)
    have eq : p * (r * v) = m := by
      rw [← mulA, Nat.mul_comm p r, mulA, ← hv, split]
    have div := (components m p (r * v) 0 hp hp eq).1
    rw [div] at hbad
    exact hbad (multiplePeriod hn he v)

end PrattPrime

/-!
Repeated squaring verifies the power congruences using short integers.
The fuel k is checked against the exponent bound 2^k.
-/
namespace PrattPrime
open DivisorArithmetic
open Core.Word
open Core.RingNF

def power (a n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, e =>
    let square := (power a n k (e / 2)) ^ 2
    if e % 2 = 0 then square % n else (square * a) % n

theorem squareEq (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem squareRem {n : Nat} (hn : 0 < n) (x : Nat) :
    (x % n) ^ 2 % n = x ^ 2 % n := by
  rw [squareEq, mod_mul _ _ _ hn, Nat.mul_comm, mod_mul _ _ _ hn, squareEq]

theorem evenPower (a q : Nat) : (a ^ q) ^ 2 = a ^ (2 * q) := by
  rw [squareEq, pow_add_w, Nat.two_mul]

theorem powerCorrect {a n k e : Nat} (hn : 1 < n) (he : e < 2 ^ k) :
    power a n k e = a ^ e % n := by
  have hp := Nat.lt_trans (Nat.zero_lt_succ 0) hn
  induction k generalizing e with
  | zero =>
    have hz : e = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he)
    rw [hz, power, Nat.pow_zero, modSmall hn]
  | succ k ih =>
    have hd := division e 2 (Nat.zero_lt_succ 1)
    rw [Nat.pow_succ, Nat.mul_comm] at he
    have hs : e / 2 < 2 ^ k := Nat.lt_of_not_ge (fun hge =>
      Nat.not_le_of_lt he (Nat.le_trans (Nat.mul_le_mul_left 2 hge)
        (Nat.le_trans (Nat.le_add_right _ (e % 2)) (Nat.le_of_eq hd))))
    rw [power, ih hs]
    split
    · rename_i hz
      rw [hz, Nat.add_zero] at hd
      rw [squareRem hp, evenPower, hd]
    · rename_i hz
      have ho : e % 2 = 1 := Nat.le_antisymm
        (Nat.le_of_lt_succ (rem_lt e 2 (Nat.zero_lt_succ 1))) (Nat.zero_lt_of_ne_zero hz)
      rw [ho] at hd
      rw [← mod_mul _ a n hp, squareRem hp, mod_mul _ _ _ hp, evenPower, ← Nat.pow_succ, Nat.succ_eq_add_one, hd]

noncomputable def verifyExponents (a m n k : Nat) : List Nat → Bool
  | [] => true
  | p :: xs => Nat.ble 2 (power a n k (m / p)) && verifyExponents a m n k xs

theorem exponentsCorrect {a m n k t : Nat} {xs : List Nat}
    (hn : 1 < n) (hk : m < 2 ^ k) (hf : Factored t xs)
    (hc : verifyExponents a m n k xs = true) : Reduced a m n xs := by
  induction hf with
  | one => exact True.intro
  | @next p t xs hp _ ih =>
    obtain ⟨hl, hr⟩ := andb hc
    have hpos := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
    have hdiv : m / p ≤ m := Nat.le_trans
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hpos) (Nat.le_add_right _ (m % p)))
      (Nat.le_of_eq (division m p hpos))
    have ht := Nat.le_of_ble_eq_true hl
    rw [powerCorrect hn (Nat.lt_of_le_of_lt hdiv hk)] at ht
    exact ⟨Nat.ne_of_gt ht, ih hr⟩

theorem certify (n a k : Nat) {m : Nat} {xs : List Nat}
    (hf : Factored m xs) (hm : m + 1 = n) (hn : Nat.ble 2 n = true)
    (hk : Nat.ble (m + 1) (2 ^ k) = true) (hu : power a n k m = 1)
    (hc : verifyExponents a m n k xs = true) : Prime n := by
  have hp : 1 < n := Nat.le_of_ble_eq_true hn
  have hz : m < 2 ^ k := Nat.le_of_ble_eq_true hk
  have ha := (powerCorrect hp hz).symm.trans hu
  exact primeOfOrder hp hm ha (periodComplete hp hf ha (exponentsCorrect hp hz hf hc))

end PrattPrime


/-!
# ClassRank.Squarefree — L0 a product of distinct primes has no square prime factor

`PrattPrime.Prime p` says that `p > 1` and that `p` divides a product only when it divides a
factor. From a factorisation `t = p1 p2 ... pk` into such primes with `p1 < p2 < ... < pk`
(`Factored`, `Above`) no square of a prime divides `t`.
-/

namespace ClassRank

open Core.Word
open DivisorArithmetic
open PrattPrime

/-- `q` divides `m`. -/
def Divides (q m : Nat) : Prop := ∃ k, m = q * k

theorem prime_pos {p : Nat} (hp : Prime p) : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1

theorem prime_ne_one {q : Nat} (hq : Prime q) (e : q = 1) : False :=
  Nat.lt_irrefl 1 (e ▸ hq.1)

theorem prime_dvd_mul {q x y : Nat} (hq : Prime q) (h : Divides q (x * y)) :
    Divides q x ∨ Divides q y :=
  match h with
  | ⟨_, e⟩ => Or.elim (hq.2 x y (zeroRem (prime_pos hq) e))
      (fun hx => Or.inl ⟨x / q, multiple (prime_pos hq) hx⟩)
      (fun hy => Or.inr ⟨y / q, multiple (prime_pos hq) hy⟩)

/-- A prime dividing a prime is equal to it. -/
theorem prime_dvd_prime {p q : Nat} (hp : Prime p) (hq : Prime q) (h : Divides q p) : q = p :=
  match h with
  | ⟨k, e⟩ =>
    Or.elim (hp.2 q k (zeroRem (prime_pos hp) (e.symm.trans (Nat.mul_one p).symm)))
      (fun hq0 => by
        have ew := multiple (prime_pos hp) hq0
        have e1 : p * 1 = p * ((q / p) * k) := by
          rw [Nat.mul_one, ← mulA, ← ew]
          exact e
        have e3 : q / p = 1 := nat_mul_one (productCancel (prime_pos hp) e1).symm
        rw [e3, Nat.mul_one] at ew
        exact ew)
      (fun hk0 => by
        have ew := multiple (prime_pos hp) hk0
        have e1 : p * 1 = p * (q * (k / p)) := by
          rw [Nat.mul_one, ← mulA, Nat.mul_comm p q, mulA, ← ew]
          exact e
        exact (prime_ne_one hq (nat_mul_one (productCancel (prime_pos hp) e1).symm)).elim)

/-- `q` is one of the entries. -/
def Among (q : Nat) : List Nat → Prop
  | [] => False
  | p :: xs => q = p ∨ Among q xs

/-- Strictly increasing entries above a bound. -/
def Above (b : Nat) : List Nat → Prop
  | [] => True
  | p :: xs => b < p ∧ Above p xs

theorem among_of_dvd {q : Nat} (hq : Prime q) : ∀ {t : Nat} {xs : List Nat},
    Factored t xs → Divides q t → Among q xs := by
  intro t xs hf
  induction hf with
  | one =>
    intro ⟨_, e⟩
    exact (prime_ne_one hq (nat_mul_one e.symm)).elim
  | @next p t xs hp _ ih =>
    intro hd
    exact Or.elim (prime_dvd_mul hq hd) (fun h1 => Or.inl (prime_dvd_prime hp hq h1))
      (fun h2 => Or.inr (ih h2))

theorem above_lt {q : Nat} : ∀ {b : Nat} {xs : List Nat}, Above b xs → Among q xs → b < q
  | _, [], _, h => h.elim
  | _, _ :: _, ⟨h1, _⟩, Or.inl e => e ▸ h1
  | _, _ :: _, ⟨h1, h2⟩, Or.inr h => Nat.lt_trans h1 (above_lt h2 h)

/-- A product of strictly increasing primes is divisible by no square of a prime. -/
theorem squarefree {q : Nat} (hq : Prime q) : ∀ {t : Nat} {xs : List Nat} {b : Nat},
    Factored t xs → Above b xs → ¬ Divides (q * q) t := by
  intro t xs b hf
  induction hf generalizing b with
  | one =>
    intro _ ⟨_, e⟩
    exact prime_ne_one hq (nat_mul_one (nat_mul_one e.symm))
  | @next p t xs hp hf ih =>
    intro hs ⟨k, e⟩
    have same : q = p → False := fun eq => by
      rw [eq] at e
      have e1 : p * t = p * (p * k) := e.trans (mulA p p k)
      have hd : Divides q t := ⟨k, eq ▸ productCancel (prime_pos hp) e1⟩
      have lt : p < q := above_lt hs.2 (among_of_dvd hq hf hd)
      rw [eq] at lt
      exact Nat.lt_irrefl p lt
    exact Or.elim (prime_dvd_mul hq ⟨q * k, e.trans (mulA q q k)⟩)
      (fun h1 => same (prime_dvd_prime hp hq h1))
      (fun ⟨k', e'⟩ => by
        have e1 : q * (p * k') = q * (q * k) := by
          rw [← mulA, Nat.mul_comm q p, mulA, ← e', ← mulA]
          exact e
        have e2 : p * k' = q * k := productCancel (prime_pos hq) e1
        exact Or.elim (prime_dvd_mul hq ⟨k, e2⟩)
          (fun h1 => same (prime_dvd_prime hp hq h1))
          (fun ⟨k'', e''⟩ => ih hs.2 ⟨k'', by rw [e', e'', mulA]⟩))

end ClassRank


/-!
# A subgroup (Z/11)^3 of the class group of Q(sqrt(-34445223587))

Natsuki Yamaguchi (Copull) https://copull.ai https://github.com/copull-ai/proofs
SPDX-License-Identifier: MIT

Certificate line (format l|r|D|a1,b1,c1|...|ar,br,cr):

    11|3|34445223587|9,5,956811767|44003,-39869,204729|89451,-54445,104553

`primes`, `discriminant`, `squarefree_discriminant`: `D = 53 * 12379 * 52501` is a product of distinct
primes, each with a Lucas (Pratt) certificate, and `D = 3 mod 4`; hence `-D` is a fundamental
discriminant and the order `Z[w]`, `w^2 = w - n`, `4n - 1 = D`, is the maximal order of the field.
`forms`: the three lattices are the ideals `Z a + Z (-b + sqrt(-D))/2` of the three forms.
`powers_of_generators`: the 11-th power of each ideal is in the principal class.
`rank_three`: no product `I1^e1 I2^e2 I3^e3` with exponents below 11, not all zero, is in the
principal class. Together: the three classes generate a subgroup (Z/11)^3 of the class group.
The proof evaluates in the kernel a table of 1331 reduced ideals, one for every exponent
vector, each tied to its predecessor by one verified product step.

Scope: the statement is a subgroup of rank 3 for l = 11 in this one field. It equals the largest 11-rank the mission brief cites as known (3) and is below the FrontierMath challenge threshold r >= 4 for l = 11: it is not a record.
-/

namespace ClassRank

open PrattPrime

/-- The certificate: order, generators and the packed table of all 1331 nodes. -/
def cert : Cert where
  t := 1
  n := 8611305897
  dN := 34445223587
  l := 11
  W := 36
  a1 := 9
  b1 := 3
  a2 := 44003
  b2 := (-19934)
  a3 := 89451
  b3 := (-27222)
  tab := [
  [[0x2000000000000000002000000002000000002, 0x200000000000000000000000000000000000000000000200000000200000000000000000200000d4ab00002bad6, 0x1e2000000092b00000092900000233600000e5f00000045f90000045f9000010cc23b9d9d572000000033000653df100000005100000106e, 0x59a100000dbec000200055000064dbb00000a7950000198820003b63370000bebcf007799bfe00000001900008faf200000857b000024052, 0xac4000000b9900000079a000000daa000002bd00000016fb00000018e000003af0312a0ac460000000790029628b600000bbf1000025352, 0x13000000010b00000006e0000001960000000dd00000008100000012e00000013532c8f9d46000000058000a4db3100000131100000348e, 0x86a000000619000002c08000006c4c0000000fb00000013700000148c0000013c9047bb8d5a000000014000367a6e00000131400000348e, 0x150000000090000000d600000018100000005700000000e00000008a000000519047bb8d5a000000058000a4db3100000bbf4000025352, 0x6a90000000780000000450000008d300000104000000001e0000000cf00000166032c8f9d460000000790029628b600000857e000024052, 0xa500000002950000001b8000000d1000000095f0000000710000001d4000000d8d106358ec200000001900008faf200000005400000106e, 0x2a0000000350000006da00000056c0000000370000000340000005cf00000083d0166cd3fa000000033000653df100000d4ae00002bad6],
   [0x2000000000000000000000000000000000000000000002000000002000000000000000002000009bbb0000157c6, 0x3a800000015100000013b0000008780000000e70000000500000000560000002191d5389dc20000000560020c5cdb000000522000026996, 0x110000000b50000000d400000005700000022d0000000210000000e20000002ed0786bf23e0000000330003e8c3600000c003000021e8e, 0xcd50000008f00000001ef0000012fb0000030c30000036de00000224b0000047530f6d8c91e0000000850001fb13500000ddc700001c1be, 0x79b3c00017da510001db74a0000e4c3e0000386160000acff50000d6596000069e6e04434e39a00000001900018255e00000588500000ffc6, 0x27e0000005c1000000ccc00000052a00000015a0000001dc0000006ab00000053815d1bd5c20000000930008f426500000311900000b896, 0x2160000002a300000070a0000006e40000000ef00000013c00000035700000030d0fbf1a4b20000000740017c65d200000d26500002a96e, 0x1c20000006530000005660000002160000000a40000003070000002b60000000c213607ecfe00000000d000b56f34000000af1000014256, 0xd9400000045b000000008000001fae000000c290000003ea00000000b000001c5f030e270e20000000260000c252100000c4b500002302e, 0x14da0000002f3000000b8d000001e52000001f730000006fc000000e46000002da90fedd9dbe0000000510003805b7000005ac600000c3a2, 0x260000013d40000046eb000001f6000000054e0000001250000000cc00000145e10b059eb60000000010004a89400000004770000014d6],
   [0x110b0000007b80000007ba000004f4f000005ee2000002afb000002afb00001b9740e6d2169200000000e000ff5fd30000079d6000011c3e, 0x6c00000002300000003600000010c00000025c0000000a70000000dc000000602183f753ea0000000c40014553f200000c88b00001d756, 0x9250000000810000008c6000000fdd000000a7c0000000330000008e300000122a283553ef20000000030021d92fd00000d48c00001c7f6, 0x2c060000003ac0000005a300000524a000003fa100000005400000007b0000071af26e58f1d200000003a001dff94f0000013a6000017d02, 0x1c30000003220000004d90000001df00000003700000002e00000003700000005b2080af9d6000000021001c02a7800000079b0000186ae, 0x7512000049aad00007fa600000175e700000297500002c35600004d9e1000011c9603b3fd56a00000001a0000fe43a0000057de00000f43e, 0x7d00000002d0000000c40000001dd00000010a00000009e00000024b00000043c14d5e9bea0000000e500033def900000835400001463a, 0xcb500000002d00000038e0000020030000010a500000003e0000003a200000296d031797dce00000001a0000d770a00000000c00001178a, 0x94500000105c0000021d7000000ea500000008e00000011800000032700000027417d8bf8ae00000002d0009e5444000000f72000004cd2, 0x200000009b0000005860000001b900000011b00000004a000000038000000aef068da65c600000009d000235f3b000006c6d00001e94a, 0x691b00001d66500002e4d60000113af0000020f4000006b9200000af43000004dee009adc61600000000100000fd35000000cae000004026],
   [0x20b800000024b00000011f00000b5de00000099e00000005d0000000b30000035c20bed974fa00000008e000c2f017000002b0c000019af2, 0xafa000000935000000b220000010160000014080000005630000000e60000024760baf7e46200000002500041d4e800000331d0000073fe, 0x1fd500000103c00000196700000c9930000002da00000023b0000006fa0000010f809e51c12a00000003200045509800000055f000003e02, 0x8200000005c0000005d50000007e400000009600000004c0000005670000008b6054a2a4d600000007500010421200000359d000014cfa, 0x26740000c82c40001a609100006583600000048800001c32700003af3e00000cc630977eaa2a000000016000a3c022000008c98000022636, 0x6e300000125100000182c0000015fd0000003c50000003cc0000004530000003292eefd969200000001a00242d7ba000003de300001bff6, 0x3f6220000a8dc800012e4790000ac69800000b9c700001f1b9000037a5800001fa49043efbbc200000000e000262a4400000419f00000f506, 0x1d00000002800000004f00000004b00000001100000001d00000006a00000004d14e6f978200000010a0012afafe00000e66000002b37a, 0x1660000001c50000001d400000008400000024a00000005d00000006e000000278068de098e000000021000463c84000008a17000026e4a, 0x1f9200000104f00000008600000277c000001886000000ca9000000066000001eac3515efaee000000181000af6da3000004be70000183f2, 0x880000001480000002b300000019200000000300000007e0000000df0000000242118310260000000620006ab3d60000019ee0000039de],
   [0x41c0000026bf000001f4a0000002bf0000004b300000057e00000034d000000fa5113ec0a96000000047000517fd5000001627000003dbe, 0x280000000380000003110000002be00000001f00000009c00000066b00000003a05445d46a000000040000e1dcc500000f79600002beca, 0x48d0000002b40000002e90000003850000001db0000001240000001390000001693bf3f206e000000026000fe77d800000139a000004686, 0x4fe00000042d000001bc0000002c0e00000013c0000000fb000000660000000b0e00ab2047200000000300011727d000006da1000011b26, 0x1930000000040000001c200000048b00000018400000002900000015100000045002af1045200000001b0002a0e410000012db00002bc26, 0xc80000004780000004b700000022600000001100000041300000041800000013513e8c25f6000000085000770bf50000018b600001d886, 0x1547e0000d3ca7000130c300000459c70000165a90000e0f76000143d1f00004a6000d6fc0f5600000002200002417600000037500000206a, 0x16800000001900000072f0000022c80000000790000000070000003da000000c35001a37bca0000000010000302dd0000071e700001198e, 0xc400000002300000008900000022c00000008700000004600000000f0000001711804c445a00000010600149f2bf0000051b600002816a, 0x35400000053b0000005060000001d60000002d300000030c0000002bd000000233123d3331a00000005600044028a00000257700000c7fe, 0x723840000afc350001d74ea00013886a000037299000054b1e0000e2f4100009719f00a1c2e1e000000006000071cd40000049140000147de],
   [0x100000001710000007de0000001810000000050000000270000000f00000000f102974a97a00000001a000a3ae5d00000dfc500002a6f6, 0x6e0000003e800000044b0000000740000000410000003ad0000003f400000003f134e862460000000260004bd74d0000026e50000053fa, 0x19a8f000009d20000004d970000e544d00000e22f0000058a2000003bf700007e0a902634f92a000000016000057fb1000000ee1000004e92, 0x229000000220000000ca100000112500000018a0000001950000009a6000000c0206b3de106000000073000640d4e00000a21c0000158ea, 0x208000000055000000062000000472000000353000000070000000065000000767002f5fb7200000000100000fd3500000572a00001e336, 0x45f0000001880000001130000006710000001ea0000007de000000bdf00000081e2938a9592000000182000151e8b00000175000001c59e, 0x4432000011cb3000019a2400000194f00000159c000008c1300000cec80000021f526b25ff0a0000000ff001b4a62600000c37900002082a, 0x10fa0000008cd00000017d000001a5e000001ecc000000b2500000092f000002ffe0eca8e3da0000000090000a67b90000001790000003ea, 0x210000000530000041da000002d6b00000003400000002a00000286700000333e00557a4ce000000015000179e8d000006b93000011e12, 0x780000000d80000002950000001a60000002c600000045e000000dc500000098601297e8ee00000000e0000c622600000c4d300002690a, 0xb32000007f790000088f2000000b8c00000040e00000132d0000013080000004e0118bc2dba00000002c000823339000001a8100000dea2],
   [0x3f90000006290000005580000008bf0000000f80000007a60000004690000001841c7e05e22000000133001596d9d00000dfc800002a6f6, 0xa9b000001f700000020870000007720000003af00000163a0000016ef0000009da39eb926d2000000122000c22b1f000001a8400000dea2, 0x2ba40000000e50000021ab000009f260000036a800000011f000002a2b00000c7520654aa29200000002c00082333900000c4d600002690a, 0x34f100000012e00000000600000454d0000050f90000001f40000000210000069e50281ae1f600000000e0000c6226000006b96000011e12, 0x1fc000000d17000001f420000008fd0000008840000001b7000000112000001664186761b86000000016000179e8e00000017c0000003ea, 0x180000000020000006730000013fe00000001300000001300000122a000001493001c7e19a00000000a0000a67ba00000c37c00002082a, 0x6ea00000001000000004f000000ae80000002fc0000000080000000230000004b62c5faab8e0000000ff001b4a62600000174d00001c59e, 0xca00000004b00000000c00000014c00000022b0000000e400000003d00000038926b25ff0a000000181000151e8c00000572700001e336, 0xabc0000b94aa00010c64100003143a0000049fb0002bc97d0003f81740000bdcc300425e72e00000000100000fd3500000a2190000158ea, 0xc2d0000003e400000055a000001c450000002190000000350000002b60000005011d6c72bce000000073000640d4e000000ee4000004e92, 0x620000000570000002180000002fc00000004000000007900000039c000000138023bf4b02000000016000057fb10000026e80000053fa],
   [0x34e400000001900000055a000007c8a000003e510000000260000006510000092b91c7e05e2200000001a000a3ae5d00000162a000003dbe, 0x840000000860000007830000008d000000020000000022700000123c00000124205445d46a0000000740001985260000049110000147de, 0x400000000c300000016a00000004c0000000480000002df0000005e2000000085010930ffe000000006000071cd400000257a00000c7fe, 0x26c00000061300000131e00000024a00000056f000000b5c0000022ed0000007ff05afd9f0e0000000550004402890000051b300002816a, 0x29d0000001e60000000dd0000002f100000017b00000016a0000000db00000019936b79994e00000010500149f2c00000071ea00001198e, 0x113d012003141493007434fee00071f63b0000b9f550002100c20004dd69f00004904400e3bb6ae0000000020000302de00000037800000206a, 0x3100000000c00000004000000049b00000002900000010e0000015ad0000002e600ebf5a1a0000000210000241750000018b300001d886, 0x104c000001b700000030c3000002716000000f23000002ae300000470a000002b3b0d6fc0f56000000086000770bf60000012de00002bc26, 0xe36000000e7b000000a86000000bca00000051b0000004040000002970000004a106a2eb75200000001c0002a0e42000006da4000011b26, 0x1720000003a200000097d00000084e0000000fc0000000a500000013e00000021a02af1045200000000300011727d000001397000004686, 0xda00000005700000009a0000008ec0000001e90000000b2000000095000001443060422802000000025000fe77d700000f79300002beca],
   [0x15300000020c000000885000001c8100000015c00000018b0000005ac000001ec202974a97a000000047000517fd5000002b09000019af2, 0x4e5000000956000000cd30000005e10000003620000000d200000037f00000071003e52a17600000000d00002c8460000019eb0000039de, 0x10e300000093c0000029df00000d09d000000a580000005a1000001960000007fd404efbd5ca0000000610006ab3d5000004bea0000183f2, 0x9db0000001bc00000005a000001377000000a740000001b300000009d0000014be211831026000000182000af6da4000008a1a000026e4a, 0x11a4000000201000000024000001606000000a8000000022900000012c000000c9005e5fe2fe000000022000463c8300000e65d00002b37a, 0x33de000000e8300000128f000003da40000013d50000005ba0000006ec0000017933afce55fe00000010a0012afafe0000041a200000f506, 0x3520000008fc000001b9d0000015460000002060000003fd000000a2c00000023602528d7f200000000d000262a43000003de600001bff6, 0x11920000049f9000006d7e000000d4d0000001d500000040c0000005b10000000dd2636d99d200000001a00242d7ba000008c95000022636, 0x23b00000016800000005900000032100000051900000034e0000000eb0000007230fa548786000000015000a3c0210000035a0000014cfa, 0x25f000000db4000001b9f0000005220000002f5000000ecc000001da30000004921c67bfe7e000000075000104212000000562000003e02, 0x41e0000003cf000001d340000028d40000000cd00000009e00000044300000086d054a2a4d60000000310004550970000033200000073fe],
   [0xcd0000023aa000001d710000006a60000001c7000000c7600000098f000000383113ec0a9600000008e000c2f0170000079d3000011c3e, 0x3600000003b00000005400000008800000007d0000000c70000002800000001a9183f753ea0000000160009aa6ae000000cab000004026, 0x1600000003200000026d0000001b40000000250000000330000002bc00000028500144d97a00000000100000fd35000006c7000001e94a, 0x12600000048e0000006bf0000004e80000000410000000d100000013a0000000f729bd663ee00000009d000235f3b000000f6f000004cd2, 0x1500000000e00000003d0000000c500000001d00000001d00000016a00000018b068da65c600000002d0009e544400000000900001178a, 0x16b0000001260000001c900000034700000016c0000001810000002b000000030202a64e2be0000000190000d770900000835100001463a, 0x2a200000026f0000002720000005fc00000085300000148e00000233f000000fb91bd456c3e0000000e600033defa0000057db00000f43e, 0x1020000003d70000009c20000001680000002730000003fa00000085b00000062b0250a831a00000001a0000fe43a00000079e0000186ae, 0x7a0000000da0000001c500000017a0000000750000000cf0000001b200000016b2153e80ba000000022001c02a770000013a3000017d02, 0x45d0000001a800000005f0000008850000012c200000064f0000000240000025042080af9d600000003a001dff94f00000d48900001c7f6, 0x8e8000000621000000118000000ff40000018ae0000002fd00000126d000002c3626e58f1d20000000030021d92fd00000c88e00001d756],
   [0xf9200000ad0300000c20c0000042fa00000013400000076f0000007d20000005e20bed974fa00000000e000ff5fd3000009bbe0000157c6, 0x1c18000001e1b00000388e00000227c00000077f00000000000000013e0000011d109c68349600000000200020d64c00000047a0000014d6, 0x1f0000000439000007a66000001fe800000003f00000000b000000412000000a4901c7073720000000010004a8940000005ac300000c3a2, 0x2db3600007e13a00020941300010d60400002e7a50000818ed000216e5a000112ca705901df920000000520003805b800000c4b800002302e, 0x216d200005c211000071fb200001296f000044e9c0000c280d0000f0af0000029a97054f489ea0000000260000c2521000000af4000014256, 0x5b0c30001bea5e00038f5e500004f25a00000236300002d392000060a93000019c4e092a752a600000000e000b56f3300000d26800002a96e, 0x51b00000036c00000037d0000003ff00000113800000006900000005e0000014623a217c6fa0000000740017c65d200000311c00000b896, 0x2700000000c00000000900000009f0000005b40000003110000006920000014e20fbf1a4b20000000930008f426500000588800000ffc6, 0xc490000000c50000008140000028270000001fb00000001f00000014e00000067b026ca343200000001a00018255d00000ddca00001c1be, 0x94a000000705000000b1a000000a16000000101000000d0a000001447000000ac40cc9eaace0000000850001fb13500000c006000021e8e, 0x124d00000013d00000024c000001c7b000001e68000000099000000061000002d54069ca9f560000000340003e8c3500000051f000026996]],
  [[0x2000000000000000000000000000000000000000000002000000002000000000000000002000000006000000012, 0x7000000004000003cc7000013bc5000000003000000002000001e63000009de100018918600000000100000d4ae000001f2a000005ac2, 0x85800000121f000007ae0000001a6600000008a00000012b0000007f20000001b40294acdb200000000a00005105700000052800000106e, 0x2ae0000000580000030770000089c800000002d00000003a00000075d0000005ed0166cd3fa00000000100061716900000393800001a7c6, 0xd84000002c1e000004db50000036260000035cf00000b0dc000010fe90000008ea0030f75ea000000002000012253000007e20000023eb6, 0xe48ae0003bb3090004671200000ee4570000eb0e40003cae9d0004793580000ee48900426827a0000000010000189dc00000479f00001d8fe, 0x3c70000041b500000635c000001a1f0000001b00000015cc00000213700000096a047bb8d5a000000014000367a6e00000131400001d8fe, 0x4e00000017450000020640000002fb0000006ed00000197a0000022cd00000008428597f82a0000000ca00026eef800000142a000008112, 0xfab0c0002a5d9d000ce039c00016baf600017d6ea00040750500139700000022974603ab929820000000450001c2ad800000966d000021e6e, 0x2e3500000a81c00000b9a500000324b00000090600000227700000265e0000009a201b6bcd8e00000000600008d4d60000020870000093de, 0x7800000006a0000002bb0000003180000000310000000a300000035a0000001db0c9d373ca000000033000653df1000001443000004da6],
   [0x80000098c90000045380000000000000000070000098ca0000045390000c15f600000000100000bc070000006b900000b54e, 0x3c0000002e1000000ad40000002370000028ee0000075250000192040000033540f7771d9a000000111000a2f42a0000120d400002cb92, 0x5e8fa00015774b0001597ca000084c4300027959e00090cfb500091a322000384dd70242c7c7200000001100008ca9800000a9b0000021e8e, 0x9d0000000e000000011300000004f0000000ae00000002100000001e0000000ee0f6d8c91e0000000860001fb136000004e0c00001c1be, 0x500000000a50000000ea0000000260000000980000000660000000cb000000156265dc006a0000000fa000d78ad800000407c0000117d2, 0x230ba00009697100016587e00002edb1000001ca4000007d3d00001299e00000287107f4f6a420000000080008cb9750000022f700001d5ae, 0xb200000005d00000002e00000011200000007700000003c0000000190000000b92811285ba000000055002b523f7000015b1e000030492, 0xa730000000ce00000028b000000a770000003ed00000004a0000000f10000003f115f7f51020000000ac000173859000002bbd00001feda, 0x46c00000000500000022f0000007100000004350000000790000002c40000006e32b944b71e0000001110002561b600000674000000d9e2, 0xc40000000df00000026c00000019a0000000ac0000000380000001090000002d6129642b7600000000e0013fbee3000003ab400001591a, 0xc14000000060000000625000001ce2000000cab00000006700000067a000001e4f09d02e54a0000000160000af55d00000096c0000014d6],
   [0x13f010000a55aa000127a99000027fdd00000172500001bcca00003369f00000a158079bbde2a00000002a000ab3bd90000085c2000010dea, 0x1686000000beb0000018480000034dc0000016f7000000c280000018c10000035e717068d2ce0000000bd0006fae9a00000131100000e652, 0x14629c00031621f0008153a00001ec8e6000002d8d0000083a80000161a10000032e3068ca04c20000000010005ce4af000002a6f00000f746, 0x8b200000003500000085f000001c940000004610000000c6000000256000000df115181c84200000013a000a330bd000007a2a00002989e, 0x9600000016500000016400000000400000003800000002e00000003700000005c064cb3e3a00000002e0000b866b0000089d50000186ae, 0x12eb000008e77000010fd20000042d9000000280000000538000000b9300000063a2153e80ba00000001b00196086100000588200001381e, 0x5e9000006e5f00000f97c0000079fb00000041600000254b0000051e200000194b00fc73c3e0000000060000ae24f00000562700001463a, 0x297800000045b000001ca50000066240000007ae00000013b0000004630000012c01bd456c3e0000000510016f3903000006b39000014d22, 0x3d200000011500000016300000090600000044300000004400000038a000000a5f032859f0600000001500035f36500000f5e800002b362, 0x108b0000000280000000f300000137100000053200000000700000004800000061e3afad93f600000013a0019a12ce000004c050000183ae, 0x86cf20002668e60004b83290001f4a720000d44900003c7f7600076ef4700031475c002ccbb4200000000100000bacc00000b3c3000024156],
   [0x10400000005b0000000600000005a200000012c00000010f0000001420000005ce0b53aa47e0000000a100062f6bc00000a838000015862, 0x6200000003cb0000006ea000000a5400000098300000023400000033d0000014211d60d8af600000008e001c8f3bc00000a71e00002123a, 0x62a3c0001247f500017908c0000398db00009ad4a0001d85870002613ea000063cfd01acde09a00000000d0000cb0ca0000076a4000022e12, 0x92d0000001bc00000009f000000c6700000037e00000065b0000007600000001560fde7ee82000000075000104212000003960000014cfa, 0x23a50000085e0000010857000001520000000751000001de8000003b5900000064c1c67bfe7e000000087000a2f4d2000000a71000008c06, 0xd800000043500000013800000005e0000001cb0000008620000000730bf1eb48200000003e0002a7dd4000000c1d0000031c6, 0x7f400000055d000002770000006ce40000001600000001230000009ce0000011f8043efbbc2000000022000b75f6100001016f000021112, 0x10300000004e0000000800000001970000002df0000000a20000001b800000047d0f0b639820000000a60000f44a300000001d00002b37a, 0x1a3100000015e0000006ae000001e850000028b400000032f00000094d000002f1a3afce55fe0000001ee000204ad800000bd7c000020786, 0x590b0000003e40000001410000088fd00000377800000026b0000000c80000055562c51ad302000000014001c5450d00000763d0000122de, 0xc060000027190000050440000015120000000dd00000004200000005e00000025918d0238ca00000000300032348500000003600000066e],
   [0x1f600000006d0000000800000008b40000001520000000890000000960000005a00e73ad4e60000000320015f649800000e0d0000022bae, 0xe400000000300000000a00000014c000001d380000000db0000001b8000002a462f67477ba0000000db0023bf65d00000eff0000022f46, 0x26700000004700000003c0000003bd00000061600000009000000006700000095802ce74e22000000001000038f840000003e70000007d6, 0x55500000048400000ff3b00001b3e9000000010000000021000000a1e0000002fa00ab2047200000000300011727d000000f3f000001f76, 0x1f5000000088000000268000002f9300000022500000009000000031200000343f00e5056c600000001c0002a0e4200000d68600002bc26, 0xa5f000000214000000219000000ad5000000b1000000030b000000312000000b0c13e8c25f6000000085000770bf50000084cb00001d886, 0x940000002d200000049700000017a0000007ee000000499000000102000000cee284f42e0200000002200002417600000002400000039a, 0x2e0000000240000025e300000311000000003b000000014000000153000003089004ea735e000000014000107f4d0000032de00000da82, 0x18b0000002820000006df0000002c10000003890000005e400000103700000061f02123652600000001c0001c1a6e00000841700002816a, 0xab00000004800000000e0000000d1000003db0000001e4d000000023000004ac0123d3331a000000055000440289000005fdc00000c7fe, 0x7b200000018d0000000f0000001d08000000259000000040000000080000000937110f8dd2a0000000aa00175a08f000010ef700002d3aa],
   [0x15500000013c0000000ed0000002ff00000001200000007800000004700000008607c5dfc6e000000019000a3ae5e00000e4de00002a6f6, 0x1f390000070d00000074db0000023cc0000005150000009780000009dd00000000a134e862460000000260004bd74d0000011160000053fa, 0x37000000030d00000116a0000019140000004c800000018300000017a000002a5c00cbc530e000000015000057fb2000000ee100002c322, 0xc2800000042b000000036000000ce000000003200000000800000001700000003c3c52ce936000000130002ac7af600001485700002a566, 0x38dc000000ede000003cbf0000042060000009bb00000043c000000368000000c7539c972fa20000000680023b02be000004aba00001781a, 0x1a4100000055a00000004f0000034ef0000009cc0000002090000000320000013b801303487a00000000400012f351000004a43000022b8a, 0xa700000001b00000007a0000000fd00000002000000003c00000005b00000003e054405ebe0000000270002015aa00000a1ba00001c4a6, 0xd400000004100000004e0000001480000003f600000008b0000000660000006b2016e1e84600000000200004ac3900000112100000233a, 0x2000000082000000a1f0000003000000000400000000270000001780000004ee03014cb3e0000000200009eafca00000a70f00002366e, 0x2ada00000054600000233b000003e380000028c50000002b5000001eae000003b0330520b5fa00000012a001facdd400000e018000023286, 0xfb9540001d62a100024d33800000042a0002bdf7800051f73700066b7d600000109c0ffee995600000006a000269259000005564000011982],
   [0xb50000004920000002630000000ea0000004d2000001d17000000f4000000051f1c7e05e2200000015700077692a0000108560000227ba, 0x6800000002c00000002d0000000c000000028700000000900000002f0000003c70fb050eea0000000550003da3eb000002fb100000dea2, 0x3f30000000670000005e6000000ecd00000016d0000002400000005630000003930654aa29200000002c00082333900000d68500002690a, 0x171000000aac000000b150000001f10000004a00000015ad00000155a00000063034a34892e0000002470001baa490000175d0000032cd6, 0x4ea283001e22012001ae18750010cd8ce0000029aa00001175d00000f872000009fb307b45b86200000000100006c08700000011f0000003ea, 0x10000000012000000ff70000010d800000000f000000016000000bed00000086500557a4ce0000000040001a3ae100000371c0000086ca, 0x1291000002fb600000e1a70000011bf0000009e900000228000000a74700000087600245740e00000000200002da55000002601000024042, 0x3225da00084368b0008a85600001f02300000b10940001d8e130001f073e00006b9c605764c26600000000e00041917f00000eafc00001e336, 0x1efa0000000940000000980000034e6000007fba00000026000000027600000da1c2938a95920000001c4000826e0d000004c300000286de, 0xe00000000bd00000009e0000000c60000000560000000af0000000ac00000001e0621a1cfa00000003d00000e1e6000003fad00002c322, 0x1b8200000155a000001fd9000002446000007dff00000654500000955400000a6e1023bf4b02000000015000057fb20000122d600002f3ca],
   [0x9c00000006b00000006200000017200000006d00000003500000000c0000001671727277ee000000121000c0f4f20000053e8000022bae, 0x24e00000005f00000000f0000003300000001460000000050000000430000001dc2f67477ba00000007300019852500000003500000246e, 0x7af0000004d6000002fd70000090290000006cb00000043000000289b000007ff9031b92ffa00000004c000430eb10000055e0000014356, 0x2230000000cc0000000e10000004ab0000004550000001ba00000020700000095b1b95362f20000001340008d96d900000a43800001dc66, 0x125200000007500000012f000001f0c000000bf40000001250000000780000013960d8bf64360000000150008b2e9b00000141000001198e, 0x24700000086000000133900000004e0000000bf0000002e70000007ba000000493004be923a0000000020000302de00000444c0000123ba, 0xb9f00000158a000002dd7000000bcd0000002ce0000003590000006a40000004a018e2e80be000000063000e4b6c5000002ff100000b5ba, 0x2200000002100000005200000007a0000000690000000190000000fc0000001f3052ae2cea00000002600085721e00000e78a00002ef32, 0x159900000000c00000009500000177500000349f00000002000000016f0000039254015123e60000001d000004620100000663b00001a506, 0x1ba0000000cb00000000800000032400000009200000001300000004b00000011601548a2a600000000d0000a5c7d000007974000027ab6, 0x13d70000044d40000048ed000000ab2000000736000001a43000001be200000048b3625368120000000f80016bc8aa00000166a00001271a],
   [0x540000001c500000010e00000002e0000000580000001750000000dc00000005c17519f54a0000000160010de4c1000003a5200000c5d6, 0x2b00000005100000014400000012500000001c00000001900000004600000005000a0046760000000030000cae960000059d00000208ce, 0x7f6000001ab30000021f40000003050000001770000005d600000077b0000001162c6da841a0000000850022e8c8b000006ce200001e986, 0x30800000014300000012a00000043a0000004470000001d00000001ad0000005f30deb818560000000910003ad3ba000004553000026e4a, 0x18a00000050000000064f00000032c00000045700000038e0000002050000004e13515efaee000000123000817bbe0000025d200000dd02, 0x2080000000100000001cd0000007940000000720000000630000000e200000013412da819d60000000ee0010da9f80000128ea00002698e, 0x52d8200003993500004c74200003e10e0000015bb000000c7000000110900000127b05da8140a00000000100029a21900000336600000a756, 0x500000000600000001dd00000021e00000051800000000f0000004a50000018c40e4662ef2000000032000cb138e00000534800000ca82, 0x1330000001a700000067c00000074500000008500000012900000045a0000003cf0277c8d7a0000000150001153fc000003fec00000e142, 0x9257600017e4d900044168a00003d3a200004244b0000aee260001f2cb70000198f500b6327220000000060000cc644000008166000022e12, 0x3f0300000051200000030e00000591f000002ab300000042c000000126000003bf10fde7ee82000000032000455098000001a330000073fe],
   [0x32d00000000c00000017c0000019a70000000fb00000000700000008a0000007fd084d55ec200000006d0003da91000000596b00000d342, 0x2b0000000090000000600000000af0000001a800000024f00000054800000050e0601dc23200000001f000017696000001e18000004026, 0x1b0000000f8000000a3d00000024600000000100000000f0000000b40000000550578e9de2000000015000cdafaa000006eeb00001ee46, 0x16a300003235a000046101000007ff600000075000000f67600001613f000003ed2018fc97e600000000500017d35000000a91300002b362, 0x1840000010940000011970000002d6000000114000000da0000000e5d00000022213a8f315200000002e0009e5443000005d2400001178a, 0xd00000007400000011b00000005600000000e0000000b30000001bc00000009b17d8bf8ae0000000ca0017ee44c0000057510000256aa, 0x8a3620002a1fec000358081000149b38000064d9e0001f26d00002785cf0000f1f7005acaaa1e0000000200001444c900000067100000f43e, 0xc5b0000001ac00000064e0000027eb0000010100000002290000008370000033e40139c274a000000009000146a1f000005e3a00002171a, 0x2250000000d100000018c0000003bf00000009400000005d00000005a0000000ac0f374b34a000000010000d1903d0000043b000002237e, 0x75b0000049aa000005c13000001abe000000659000003a2c0000048910000014502eb479baa0000001300024628e90000059ca00002bd7a, 0x45a60000008b1000000389000004d5a000000e7c00000006900000021f0000010b0088c7809200000001a000235e5b000004238000008562],
   [0x13b0000001400000000990000008f300000028a00000008f00000020700000130c08dd86986000000066000c3eadc00000284200001a1aa, 0x1fa00000008900000001600000038a0000009740000002350000000330000011260151d290a00000000500008a111000002e2600000bb86, 0x5800000000d00000001900000016c00000020f00000001a0000001740000008d7055515a560000000020004a893f0000027a800000c3a2, 0x8c300000020a0000000780000021f7000001a3c00000068900000002800000651a10b059eb60000000520003805b80000009fe000003e3e, 0x12600000005d000000062000000dc200000006500000005f00000058200000069101c51834e0000000260000c252100000607d000014256, 0xf3500000c21500001b360000006c7f0000002d2000002d2200000648d00000176a1b7f5f7f2000000067001b7fa9d00000696300001e94a, 0x1ca200000094f00000054f000002dc2000001ed3000000a7e00000050e00000312929bd663ee00000013b001fe3f0d0000061cf00002b1a2, 0x610000008d20000008c30000001040000001100000005b8000000645000000236139c35d9200000001a0009f5bf00000051fb00000ffc6, 0x12d00000013a0000001fd0000003230000002000000001750000001b00000005a4031df67ae00000002e0001e076a000005bd000002d20a, 0x19540000000a80000004df000001cee000000ffb000000feb0000012160000018cb00536e2c600000000200002000a000008a9500001b3b2, 0xc90000001210000002740000001ab00000007f000000131000000252000000123252afc5660000001640006578c500000515b00001bc9a]],
  [[0x300000000100000000001958cb8900000000000000000000000000000000000200000000200000000000000000200000000b0000000a2, 0x70000000040000006bf000002315000000011000000008000000adf00000504100018918600000000200000d4ad000018a320000330d2, 0x5cd0000015a40000013cd000000a460000002cf000000a8c0000009a50000005060294acdb2000000009000051058000002c210000093de, 0x9a50000009d8000001dc3000002a130000009e6000000a0d000001e54000002b380c9d373ca000000001000617169000000a22000002f16, 0x950000000070000002fc000000a4f0000000b3000000001000000324000000c3b00105274e000000001000012254000010103000023eb6, 0xe82000000c62000001ae90000013aa0000001180000005df0000006400000002023106e541200000017700040eded00000528f000016eba, 0x3fd078000a05bd1000fe347a000553e1200008910800015835d0002219500000b72aa0a6d99dea000000016000aa32cb0000033b7000021a4a, 0x80ecd0001c900c000211fad00003afcf00000c3130000268de00002c107000006f91051a2a6fe00000000a0001f261b000003f30000008112, 0x47c0000006a1000001eb8000000e340000000440000000720000002b70000002a20b02b7c86000000016001157e4c00000648600001ba9a, 0x7c800000235f0000035e2000000aab00000064b000001e9c000002ebb000000a0a25c1cf05e000000148000c20fae00000b46800001a366, 0x20b0000003940000005cd0000000a100000059300000012c0000001850000009c30bed0733600000002e0001a6331000001f80000004da6],
   [0x300000000c00000159d000001bf50000000000000000070000010fa0000007af0006cc5a60000000010000b59ee0000006bc000014222, 0x126600000029b000000619000002ce00000030ef000000826000000d9c0000076891b7aefe36000000032000ad0c5c000001d33000004f82, 0x1f00000001600000005f00000011500000001500000003300000020c00000015906c857556000000099000bd8aca0000102eb000030136, 0x1202000000ad30000001330000013c60000005630000003280000000700000005e9419e81f920000000730021544a100000443700001288e, 0x2fd910000883160001139e500004173700003550b000097c4e000133253000048ec302cf9810a000000019000068dc2000007a0f0000117d2, 0x282e000008b53000012be600000482c00000100b000003698000007525000001d2917dee3ec6000000082001ad2dc800000e813000023afe, 0x2a0000000ee00000014300000003400000013c0000000b20000001cf0000001be30b5aee2a00000020e0003ead5800000a7f000002ccd2, 0x1c3800000696b0000065040000017d10000003fd000001ad00000019e30000009b03d265e5c60000000d600101cb7000000123800000a1c6, 0x127b0000000ff000001a8a000005ec100000052d00000002b0000006f8000001a650dcce8bc20000000160016118cd00000c74000002390a, 0x186f00000008200000000b0000022b5000000c3100000003c0000000000000011550564c7f3e0000000250003d482e00000e8ef00002b596, 0x12d40000013ff00000080e0000016c20000000db0000001ba00000012f00000010f0230ffa360000000020000f5892000005cc400000bb86],
   [0x984000000029000000439000002f2a0000006b700000001800000030200000214f0d84a5a2600000004e000be3dd90000059fa00000dfba, 0x42b00000130400000391b000000a7e0000004d400000048b000000b8e000000b7a065ca06ea0000000220004a24240000039b400000e652, 0x23e0000000b50000000a600000071e0000002800000000c100000009e0000007fa13a5e0e460000000b70018bd256000013d3c00002ca4e, 0x1129b600032ab3700034157000011f66500009e9ea0001d6c290001e3c880000a7d930241c1b6e00000000b000187f7600000635f00002989e, 0x13f0000000a000000001100000016d00000021700000006e00000008800000027f08197992600000001a0003befe1000006cff000010b42, 0x78a300002eee5f00071a46a00004d6be0000052020000209b900004f18600000304200d82b122000000001000030e1a000000f870000022ae, 0x1300000000f0000001c60000002310000000040000000400000005230000001ca02f55b4ba000000010000b2a01900000971600002acea, 0x29a400000001f00000039d000003198000004c9400000002f0000006b1000005b3a0229fc04a00000000e00012dba3000003ce10000247c2, 0x4650000006740000005a900000047900000035c00000049d0000003f400000038010997d2b200000006d000af6c530000024a5000026da2, 0xa938700025757200025de71000034a4b0000c908e0002bb1570002c14620000423400047d41ee0000000020000117180000035340000183ae, 0x1e6800000099d0000004d4000003978000001ca000000090d00000048c00000361a211263fba0000000d90022d5b08000012ea900002ff22],
   [0x1c2000000056300000000400000c32600000156700000044200000003f00000945b096379fee00000008a0000505dc0000003e300000fe5a, 0xa70000000aa00000014300000018f00000021500000014a0000001c30000005a315b2b019e0000000330007a9a9a00000099f000003aea, 0x55000000685000004ea6000001b2300000001100000006600000047500000006605069a1ce00000000a000d0c5ce000007d67000022086, 0x66e00000036300000005c00000091a0000009230000004c8000000075000000cf1023644c7a00000000100022a82f00000a05900002cd72, 0x38f0000005b20000003b10000003a30000000f20000002620000002cf0000001401466ac2e200000007900093b09d00000cd2600001dabe, 0x26cd00000003200000005400000429700000075b000000004000000018000000ca5047ff7e9a0000000030003b983600000893400001bff6, 0x1a6400000408f00000604600000024d000000337000000bc40000011cf00000035201a9575fe00000000400016e82a00000737600001e1be, 0x600000007e0000000b70000000600000000f800000004f00000004200000016e01f4faf4200000000a0001e8acf00000fd3d00002f81a, 0xda40000009c300000009e000000f2e0000005a300000038800000003600000063f40d7924de0000000fd0017ff396000003140000010ac6, 0x5f0000006760000010b100000053200000003500000024a0000005dd00000019a16c1f6ec2000000086000c59d010000057dd00000ce1e, 0x1d40000006b900000142400000032c0000002cd00000077e00000154f00000069301f4256ba00000000a00000b2fa0000013800000039de],
   [0x4200000034d00000044e0000000590000000960000004990000005da0000000f00aac7a7ce0000000c600065db730000078c9000020902, 0x64ad00004a04f0000674fa000016eb300000032b0000026f500000364a000000bd72c7217dd60000000270012454060000036b1000007cae, 0x4800000004f500000122800000173200000020000000004b00000029f000000cba012e8976a0000000040000ac63a000000bc4000004686, 0x27d000000567000003cac000002e110000000b30000001b0000000eb70000002c500ab2047200000000300011727d000008d17000011b26, 0x14a900000000d0000019f4000003b9f000001ba500000000d0000022ae000004fc51827926e2000000022000d2abbd00000024a0000078d6, 0x7200000001e00000017300000033800000001000000004000000018d0000000de0a4ee3f7200000007a000e9937700000fa6a00001ffba, 0x1b50000000720000000bb00000025300000050000000000c00000004e00000080604d9b624e00000000900008e37b000000aa900000206a, 0x16400000041f000004f5a00000095600000003b00000016900000201a000000eb700ebf5a1a000000014000107f4d000005ecd00000da82, 0x71e000000721000000ccc0000016c20000000700000000db00000022200000012c12a3e8e5600000003200097cd1d000002608000005e12, 0x8d0000000cd0000007020000006f500000000100000000900000004e00000002b08065db860000000160010a92f40000086d1000023102, 0x7c0000007630000008e80000000510000002980000001fd0000000e00000003802fdba35d600000004a00111b18b00000040700000702a],
   [0xbe0000000a700000000a00000023c00000011500000010400000001700000034315dd252c600000009b000a8bfa100000184900000dce2, 0x5c10000078c60000177ed0000051b600000028200000394900000b29000000279502b11c65a0000000150003b1b6b0000096e000002d58a, 0x9170000011cc00000105d0000001510000006550000003690000003d40000008d708d78a06200000001c000283c5e000003cb5000009de2, 0x210000000020000000320000000ad0000000590000001350000005f80000002fb0d77f177600000005100060f841000001e75000006a32, 0x23400000076b000002bcc0000004360000001ee0000001670000004d6000000c6e03050d9a200000000d00010bc1a0000008d90000029ca, 0x394000000545000004538000002c3800000002200000001b00000012000000021001303487a00000000400012f351000000c89000003dba, 0x15d0000000c40000003ad000000f9b0000000f90000000640000000db000000ba701c1574ea0000000280002015a9000008c0900001c4a6, 0x5df0000009e10000013d6000000c2f0000006d2000000825000000744000000b00007a0a2c200000000100004ac3a000001121000013d0a, 0xaa100000039400000002d00000192f00000052b0000001f2000000089000000c1f1b0bb252e00000016c0010a76320000125950000309fa, 0x1ab0000001fa0000000af0000001f50000001650000001e20000000c70000001a9161f4ff2a000000015000ffbba8000002496000023286, 0x6da600000004e0000022b3000009f5a00000777000000004c0000025c100000ad900ffee995600000006900026925a000006647000011982],
   [0x55f00000026300000081a0000028570000002940000000480000002890000012d60944ed2660000000c200094fbcf00000d2f5000029276, 0x12d0000003f80000003730000001730000000d400000047b00000043a000000104382be1552000000171000b3583d00000385d000015532, 0xa630000008640000008fd0000015070000007430000005e4000000655000000eb11d1b3c5e60000000b2000c45044000002d1500000db2a, 0x63dad0000edac300036b4be000229e5700003bae000008eb2600020d33300014b8a200b144a8a0000000060000e16be0000066db0000293a2, 0x223000000c9b000000e620000004bf0000002cc0000000f300000005300000034e02158938200000000300003615e0000006b400000233a, 0x5d00000012000000142b0000001810000000740000000790000006ce00000078a03014cb3e0000000040001a3ae10000004cb000000efa, 0x1ae9000000dcd000040afa000067b7f0000019d7000000f5d0000444580000656cf000c1d15a00000000100002da56000009a14000024042, 0x4070000004b800000054f0000002b50000003580000004210000004ac00000021c3128ad5960000000920017d95ce00000003200000ef76, 0xc80000000b100000015600000020c00000001400000003300000008600000001606cf2a6c60000000560000c80e0000008403000019ca2, 0x6c60000010cb0000016ca000000a200000002f50000002b00000002130000005552333551b600000004a00128d72a00000430a00000aff2, 0x130000000034d0000002990000052f4000000c870000001be0000003740000037670500cd162000000039000221a1c00000235800001285a],
   [0x52200000047600000052f000000c18000000598000001660000000ecb000000bb61ba1cb0a200000018b00037755d000013ab300002ce1e, 0x126000000097000000043000000164000000b840000008df00000002e000000e5c06ce856ba00000002500020bed5000006d140000147de, 0xbac000001db7000003ba800000001500000001c0000003b80000007f50000003ec1bf82afca00000005600103190e0000055dd00000b726, 0x32700000024400000037f000000c8100000016100000025a0000006b70000004890f9fb5ae20000000d6000b2fa4f00000adbb00001ef72, 0x6d0000000aa0000000990000000a700000005a00000008300000007400000008a0e169d4e200000006d0006b2d6d000007ee700001dbc2, 0xa0200000044d0000000d10000010680000005f60000002db00000000d0000009b80d874c6b20000000100007691b500000444900000c9f6, 0x4970000003880000005d300000100d00000005b00000007e00000013300000011905be2ed46000000009000872f86000004bbd000025b36, 0x3ca0000013abb000014fa4000000aa6000000374000005d6c000006de10000019e205b7b31820000000150004262fb00000ba7400002110e, 0x15fa5f0003f865800052d23f0000dfdce0000404800000bbcd10000f4e2000002a6f10f0b4679e000000022000dbbb640000068040000276a6, 0x55a0000000cb00000000900000068800000099e00000017300000000b000000bba35cc7e5620000001ea00114e89a00000a251000028856, 0x16600000014100000008c0000001aa0000003760000003bb000000206000000412374ec39f200000006d00044f5b9000000a5f0000020ca],
   [0x12000000009b0000000710000002a400000005600000001000000003f0000000bc1e22ace9a00000006a0010dee3b00000499100000c5d6, 0x4000000004f0000000be0000000d000000002b0000000520000000e100000007b10e076e720000000b0001276b0a00000499b000022932, 0x1f30000000d00000000030000002ad00000008a0000002160000002e90000001520fbb020a200000006d0000cef5a00000035100001232a, 0xc8cd000026fb20000543fd0000072e100001104a00004fd9d0000b3078000009ac102c28379e000000022000059798000008d1800001dec6, 0x730000001310000001d00000001a70000000710000000df00000015800000016728d7c0ac20000000fe00158e99c0000063d5000017bfe, 0x39d9000002c08000002165000006f470000000c300000005c0000000070000001890ace2b30e0000000040003ea0b100000167200000449e, 0x50d000000054000000aac000003b0b0000004c100000001a000000c2800000384905da8140a0000000790007c620800000213300001e3d2, 0xdb4bd0001b18790002e1a500002130bb000004f7900000a8b9000011c1a00000c4c30495ff216000000001000310ec800000773c00001282e, 0x7c4d1b001318f74002a9c0990000062d70000e866c0002399050004f6902000002a9602ceaf1ea0000000080001f8eda00000563f00000e142, 0x2700000002f0000000ca0000000ab0000000d500000000000000011c0000003071337520960000001210001e60f80000084b500002276e, 0xb490000005ca000000043000000fe10000005120000002d100000006600000071a2f0a770fa0000001a700089ce09000001a3600001f822],
   [0x3bb00000418c000006d910000002f700000000a0000001ee00000036500000011e084d55ec2000000008000d293d90000001b4000014eca, 0x4480000001470000000050000009a0000000bce000000397000000010000001a80010eca42a000000006000110558000005e3e000024156, 0xcfd000000a0d000000ed60000017b90000001970000000b50000001300000002a1106abd9a6000000016000cdafa90000035d600001ee46, 0x27a00000031e0000005330000005c600000018f00000004b0000000ec0000002bd2a2a40542000000040001c8983600000471a000014132, 0x20f0000000b100000026c0000005db000000e600000004d80000010df0000028d61b66769e60000000270014f883d000006c8d00001081e, 0x680000000c90000001980000000f20000000230000000150000000660000000770280e24ba00000000f0002e6162000011edf0000256aa, 0x5000000008700000005c00000007e00000090d000000382000000376000000cc93311ffb0e0000001a1000db765100000ec2500001e7aa, 0x1800000000420000001bf00000028000000000d0000000880000000b500000001d049f52d1e00000002d0000c6fcd00000542300002171a, 0x4e10000004f20000003bf0000006430000002620000002530000001b80000003142da5e19de000000092002ac98980000135bb00002bc36, 0x4013000001a7000000156c000004e69000009a2100000320400000411400000babb3bbba48920000002420009b788300000a3cb00002d626, 0xd63000000057000000746000000f1500000000600000008100000007a0000000013df214fe20000000250006c99560000006f0000000ed2],
   [0x19a0000008d30000008540000003800000001b80000007570000006c00000004c20e0c9cb1e0000000b0000546c190000080e50000133fe, 0x2f80000001ac0000007150000008540000003dd00000008500000057a000000a6508c20ab0e0000000380007d0f0e000002efc00001d572, 0x57b0000005a800000067b0000006690000003470000011080000018310000003b6280c0a0a60000001d20002b6e63000008bbb00002aa72, 0x24d0000002b60000001950000002770000000be0000000570000000070000000da0677f67f600000001500049f83100000483c00002302e, 0x1900000001ed00000020400000014c0000004a500000042c0000004090000004a72fc98d93a000000087001a90512000001558000011cc2, 0xa80000000430000000360000001aa0000000e000000006100000005a0000002320378636ba00000001b00003710200000044d00000c7aa, 0x2e00000005f00000011e00000005800000000000000005c00000014100000006005ad7675a00000002d000632f4100000d22400001d0fe, 0x9fc000000d6f00000142400000055200000082d0000000960000000d5000000dd527aaca02a000000021001a13085000003be20000115e2, 0x1620000014ab00000333a0000010350000002dd0000001f1000000678000000a5517b493f7600000005d00070c084000000b9600000503a, 0x618a00000b70b0000545fe00001e16a000002b4700000536e000026a3f00000cf7300c2abbce0000000090001a7b17000006fa2000029b06, 0x8750000002240000000f500000095100000106300000019c0000000cc00000134938e6df98200000003f001fdc3b6000004b80000012672]],
  [[0x3000000002000000000002d0fa2b00000000000000000000000000000000000200000000200000000000000000200000000b0000005b2, 0x124000000091000001b60000008e4c0000000080000000030000000c00000003e6007c60b660000000040001a3ae10000017a7000005ca2, 0x3b50000002fc000000d0b000001aa100000041d000000348000000e3f000001d9b07e6f91b6000000032000ec6d07000008ddd00001e1be, 0x1f50000001a00000000e90000003150000000b20000000a10000000680000001160db2dcace0000000260001757bc000001541000002f16, 0x2000000002c00000032b0000002de00000003d0000000250000003680000004cd04044ac3200000007a00068ec3000000e290000027ba2, 0x1890000004380000004ab0000000f0000001ca300000025a00000033500000232d12131d79200000005c0008794690000027ae000016eba, 0x4cf0000014e40000025890000003a80000004f70000004380000005b10000008290a6d99dea000000016000aa32cb000007fb6000021a4a, 0x4e00000002f0000000320000000580000000690000000960000000b10000000412deb7deee00000019f00061736100000c2f600001e52e, 0x7050000002a9000000418000000e0f000000ca200000016200000027300000166e0dcbe2abe00000006a0007a7cf800000cf2600001fe12, 0x140ff7000366f760004a5cf70000cad180000940ed00019d06a000234459000066d920e8113e8200000005c0007ad72d00000be4d000019e72, 0xfb8c70003557de0004aa8fb0001c1b5900015556c00048773d0006572a2000262298014f3815200000001000005629e00001561800002bad6],
   [0x600000002c000000b03000000b480000000040000000030000000840000003f6003d2f2d600000001400004bda50000063ce00000d79a, 0x10e0000002510000006f80000000a200000015400000064f0000013c400000041d00ae62ffa00000000b000005fb5000010bb900002cb92, 0x1110000001a900000025800000011700000003d00000001000000001a0000000473d0b1200600000008100208cd20000001de5000013866, 0x4800000015200000032b00000018200000001200000009800000016100000008800fcae0060000000010000cdcbc000001ea200001288e, 0x4f00000004c00000008100000009d0000000c100000004c00000003b0000001d7194c5895a00000009300101e98100000810e0000110d6, 0x990000000140000000030000001b3000000e700000001010000001d70000029f607c21ed2600000000a00042d2560000006920000070c2, 0x6b80000002af000000460000002b7200000026b00000012c0000002d5000000f43003048a9200000000100004a0fd00000dc2200001f1a6, 0x63900000003f000000042000000a6f000000f4e0000000a00000000a50000019aa0e26a6f7600000007500013e5da000008f90000017726, 0x13a10000001c40000000540000029110000026a00000003c30000000190000050862000b9ae200000007a000325378000000992000003f3a, 0x13400000029d00000191000000065800000009600000004e00000053f0000008a401cc42a6a0000000260003d482d00000e57400002b596, 0xded00000001f00000003500000107b0000008660000000000000000340000009e43b2af63b20000001c90020a3c87000006e7f00002dc5a],
   [0xcf0000005200000007f500000000c0000000e90000005bc0000008e7000000004090c30b8e0000000c40003126ea00000d4630000224c2, 0x20f00000007f00000023c0000003110000003770000001af0000004d60000005292ed01d71600000014d0009dd95c000004710000014be2, 0x5f70000000a90000003f2000000f410000003820000000430000000ef0000008681c4fdd17600000003e000a8104800000003b000004f5e, 0x4c0000000d70000006a20000000cc0000000fc00000005100000002e00000094606c54524a000000057000a2b91d00000270b0000183c2, 0x2670000003a100000081c0000006b100000010a00000055b0000008fc000000035211418c160000000560001dcad60000009c8000001db2, 0x470000001850000025c6000001325000000013000000081000000c7c0000005f3001804c92000000002000030e1900000132600001381e, 0x44710000022a0000002315000009967000001b20000000d9f000000db0000003cde1aa035a8a000000010000b2a01900000011d000004c1a, 0x10c98a0001854b7000b04498000708b880000a5bd20000f089b0006cf39e00045640400b8a956e00000000d00012dba400000ff770000247c2, 0xab4000000f8f000000a0c00000101e00000158c000000114000001291000001e1231cc7781600000006d000af6c5300000206c000004512, 0x40b84000022fa70000b900000028140200000985a0000052bf00001b7a400005e41001f6ccd820000000090004faddc00000abf700002713a, 0x3afc0000054cb000003a7e00000478a000003d080000055ab000003a36000004a2835561653e0000001d1001bcb74600000d0bf00002e5f2],
   [0x7a10000006ea0000000ca0000016f5000000ac5000000b4000000002e00000208f170742e06000000007001a7413500000ce2700001e68e, 0x3770000000f10000004580000005d50000001d60000000480000001fb000000316049ca1b0a00000000a000406526000007f7300002123a, 0x13000000006e0000001530000001e60000000d20000000530000000170000001360f13ce56a000000009000d0c5cd00000ed9c000022086, 0xfe700000039d0000003ea000001ad9000001b7200000001400000012800000293c023644c7a00000000200022a830000004ecc00002cd72, 0x25a00000025b0000001dc0000001b80000003a60000000db0000000280000003ce3d34048a60000000390034b0a7e000008ca400002dcaa, 0x25300000001e00000001e00000028900000028300000003a0000000080000002b13e805fd0e000000051001774a5c000000220000009a52, 0x4100000004300000018e0000001bb00000004e0000001b300000074c0000000c10d2a24a4600000009100121f3d600000374d000025a0a, 0x9700000011c00000010500000008300000161a000000290000000ccf000001ea8111e916ba0000000a3000590d7a00000056000002a57a, 0x99800000014c000000445000000bfc00000115e00000026c0000007cf0000015b839cb27bfe0000000e50015280bf00000151500000ee9e, 0x7c30000000920000005f0000001a1f00000058300000005e00000045400000129506c9060ae0000000390003c7d860000057e0000011f7e, 0x2870000000440000000740000006e900000065c00000004b0000002090000011c200e888d9e00000000200010808300000603b0000208ce],
   [0x4e100000057600000003900000109d00000071e000000a7f00000022000000187c146b049ea0000000d9000bc8348000002685000019072, 0x820000001f700000031e00000002e0000002320000003930000004de0000002ec22292c9a600000015a0008789130000045f900001d8c2, 0xf9d0001502f50001f189400006728b000003ab300034ea7b0004e5baa000105e3d017e626a200000000e0000cfe6f00000df56000027ab6, 0x103c000003e410000044d20000015df000000c1f000003b760000041ab00000193e36253681200000015200069485e000008132000011532, 0xd2a650001d2ca800045961d00002d08100018b7a000036d94d00082d5c000005309007e1daca200000005e0006b744000000d70500002b816, 0x50b2000000eed000002297000005ebe000003cc5000000d4e0000017fc00000475b3b618ef3200000012e000d50d0600000296700000f03e, 0xa700000023e0000005d30000000a10000002fb00000006d000000468000000a7300c25125e0000000020000b197e000002b130000123ba, 0x96d0000001c800000040000000195d0000001540000001ad0000002dc0000002be18e2e80be000000105000a16bb70000078be000019b16, 0x5fd0000014ec000002239000000510000000acf00000187000000271f0000001a923118d0320000001100020d30a900001524200002f3f2, 0x39200000052e0000004310000007a20000004dc00000016a00000007f000000648407cce0260000000ca000fa6da30000005f7000008c12, 0x150000000980000002d300000006000000003900000003100000015400000019b0bf2f158600000003f0014f0e360000129b2000027626],
   [0x4ff00000030f00000050e0000014dd0000002430000002af0000003680000009d510cdf3b160000000f0000eb7da500000df75000027bc6, 0x18d200000631d000005bec00000219200000022d000000e86000000e7700000030b363c6a9c200000005d00273080500000b57700001d97e, 0xbd00000007600000000f00000013f0000001040000000bd0000000400000001b428646adaa0000001a1000c029f5000001c62000025732, 0x34750000067900000068a5000001dd900000014300000002200000003c0000001ab1109ddea20000000020006231d3000002856000006a32, 0x38ad00000372500001c6e600002375900000046100000037d000001e18000002a0703050d9a200000000e00010bc190000013020000029ca, 0x8200000049d000004adc000000fab0000000bf0000000fb0000013f000000141d006566d7e00000000400012f35100000aca4000022b8a, 0x24d00000003580000006db000003872000001a7d00000035800000024b0000024a12f64354ae0000000d500213202600000e7a900001ed1e, 0x22d0000001300000000480000003a70000014f00000000250000012a70000022b02a110018a00000007a00132ee0c00000112400000b84e, 0x195000000437700000e4f8000001c0e000000d1d000002310000007707000000e690fb8f5e9a00000009e000a3ac86000003956000013176, 0x2aad0000009660000000340000069d10000035eb000000be40000000380000085ad08af9d8c600000007400046ef0d00001562900002b2fe, 0x28bc00000243f0000003f40000036f2000002be6000001ee10000004030000039ae3af25162a00000016a001737cbb000006b9000001a8e6],
   [0xe5d000000bc600000023400000256500000101f00000065800000063000000293d1aae1029200000015700128ab42000016e3e00002f9fa, 0x4710000000070000000dd0000004c9000001981000000000000000523000001b570738f250e00000001b0001947b200000386000000ac32, 0x1e876b00051b64e0012fe87700011252500000ea1b0000282d8000095c67000006a1901a1d593600000000400006361500000039e00000185a, 0x1fc0000001a9000001eb80000033c800000005d00000004c00000055d0000009ad00b144a8a00000001900008faf20000020870000184d6, 0x122000000625000000a560000000770000001a700000044a0000006a900000017d013a815760000000080000a1fb2000001c85000013d0a, 0x39000000045c000000c51000000bb60000000aa00000003e0000001090000001da1b0bb252e0000000040001a3ae10000000320000001aa, 0x10000003480000000ff00000000800000000d0000012fa000000858000c1d15a000000007000043baa00000a3ad000024376, 0x40840000297360000349bd000009304000000b2400000fb9f00001283a000000591107a35ac600000005100056f5db00000500400000ef76, 0x28600000007b0000000040000008040000053120000011d10000005fc000010594146d7f4520000000b8000f2f54600000b4b600001844a, 0x3ff0000001d40000002f500000068f00000025a0000000b500000011600000043a03ae304fe00000001300012afe900000086400000aff2, 0x39400000009d0000001b3000000fd600000042800000005b0000003650000012d80f02674260000000e200066ab620000056eb00001d652],
   [0x62200000044b0000003a20000009ee0000005c20000003b100000034200000098e0aa89e23a00000004b000538c020000076e8000014682, 0x1460000001a00000003d70000004d60000001fe00000020c0000004f30000007100948d3b7200000006d0005deb7c0000085bd000029c12, 0x1bc00000005b00000008500000021400000008b0000000e60000000a700000008f38fdbc58600000014e0014c8edb000005626000016e92, 0x55a0000001a1000000144000000a980000003e80000000220000001990000008d00a6c76b0200000005c00066d342000009c9000001ef72, 0x34e400000036b0000001290000054a600000a043000000b6400000021600000ffbb0e169d4e200000006e0006b2d6e00000be4400001dbc2, 0x2e9f0000075bc00000aabd0000013aa0000003bf00000066000000092f0000001090d874c6b200000000f0007691b600000425a00000c9f6, 0x1c0000001570000004920000001690000000aa00000002d000000024000000270113a8c7d200000000a000872f850000008b7000004306, 0x2d00000000e0000000060000002050000000b000000001500000015f00000081e01e7e65d60000000160004262fc000000a1a00002110e, 0xe10000000400000000020000001410000009a60000002cb000000000000000db82d21d36da0000000b7000131afa00000097f000005e82, 0x21600000053c000002b9b000001d480000001fd000000537000002b46000001c6f080feba5600000008b000617211000001b4a000017a42, 0x3d83950009ad1f0000ffe205000229e9b000008efb0000167800000252190000050b30395d90660000000020000e2d35000000b7c0000020ca],
   [0x1df0000004000000003ff0000005d10000007ab0000006780000005f10000020230db3a5b460000000ee00078bd2900000853900002488a, 0x118b00000089800000001c0000017590000000860000000430000000020000000b2109f2d13a00000000e000dc8fd9000006eca000022932, 0x35f0000000d70000001b00000005790000001b700000006d0000000dc0000002c92f31061e600000006e0000cef5900000035100000205a, 0x6300000010d0000019640000010af00000005f000000201000002de000000167502c28379e0000000760003679c500000b28b00002bb6e, 0x91100000056c000000057000000a5300000019200000053d00000045c00000019413e386efe000000034000bac6ce00000997e000017bfe, 0x2068000004d9f0000089b60000005230000001e600000065d000000b6a00000020d039a0e65a0000000040003ea0b1000002e2b00002698e, 0x8ae0000006450000003760000009ca00000067f0000000030000002be00000089934ae8b45a00000007a0007c620700000148e0000035c2, 0x25300000001700000098a0000023c700000000d0000000730000006160000002cb0187550b2000000002000310ec700000148200001282e, 0x1be0000001190000001780000003f00000001330000000ac0000000cd0000002c919442813a0000001160008a6544000009ed500001aeae, 0x2ab0000003aa0000003a300000049b00000000000000035000000055f00000006a24bd738ba0000001300010ef59d000004d0e00001b81a, 0xa500000004600000003b0000001050000001ea00000009300000005400000032c258b364de00000017800093ff45000001c4d00001fc56],
   [0x3c0000003430000001ce0000000840000000cb000000a5e0000005b30000001c71887a805e0000000fa00023696c0000016ee00001427a, 0x81a2c000ce1c3c001c36d59000ab1b600000ea262001753baa0033170df00135c09e092b7b3aa000000086000125ac700001543100002e706, 0x20a00000098f00000077a0000003e20000000c00000002910000001dc0000001443f629bd82000000172000d3054b0000008f1000013a8e, 0x42cb000014fb400002bac1000002bf8000004ccf000019416000034b9f000003e4008f1d051e00000004500025444c000004dd200000eb0e, 0xa59e00001dc990000529f4000000d7b0000041bc00000f7b300002baba000004db100be1f02e00000000500006a33c00000438600001081e, 0x63c00000022b0000002520000010fa0000005bf0000001d20000001a7000000fd91687f4a8a0000000ed00106a70a0000022fb00001fa66, 0x4f00000007270000007760000005740000002e000000165d000001d760000003350e6659236000000087000132f7600000499700001e7aa, 0xbc000000bc2b0000106c20000021fb00000094f00000a91e00000ece10000020a22999e960e00000018f0017e8a15000011dd800002bdce, 0x153ec00001bb480000195f700002c682000000aa5000000ae70000009c00000014233bde72b1a00000001a001e34c78000001cec00000f542, 0xb30000000220000000260000002350000003520000000490000001a9000000ac614ec17c96000000039001445faa00000315a000014e76, 0x1300000000470000000020000002ae0000000c00000000290000000050000001b4032b92f4200000000f0000f713e000002585000008562],
   [0x91b0000009b600000050b0000001000000001db0000001920000003ee0d885702e00000004a000ec066f000004c6e0000133fe, 0x10e000001319000002ae0000000f2100000062500000141a000002ae30000002901a462012a0000000fe0008c2cea000004d78000016272, 0x34d2c0000d53df00019048e000034d2d000080f1d00020927e0003d256b00008173c035c10ff600000002c0000cf6d6000007e8600002a60a, 0x221b0000004460000000110000026f3000001dc10000003d20000000270000021ef39d77082e0000000d5000dbecda00000218600000977a, 0x5800000002300000003e0000001a00000000930000001000000003ed00000017d044eae0aa00000003d0000b8daf000005bc200001554e, 0xdef000000472000000429000001d630000003c10000001380000001290000007e709b48a9de00000003100048f45f000003e4000000c7aa, 0x80000000002500000058100000208600000089500000000f0000006b000000233511086360e00000007a0019b03cd000007aaa00002d962, 0x35f700000078c0000000910000038f7000001f310000002f10000006ac0000024493e38b75f600000009e002767978000007d5500001c18e, 0x836320023f7ea000384c8e50007eb90c00000008900000d32e0000147df00000280c0cc88d41e000000001000187d420000002ac0000008ea, 0x9d00000023a00000a0030000002c30000000b10000002ca00000ca450000003aa0040e3e9a0000000160000af55d000017c810000326a6, 0x40400000020b00000012d00000047e000000ac8000000473000000411000000bd816f007c760000000860000464da0000078cb000012672]],
  [[0x3000000002000000000000501bcb00000000000000000000000000000000000200000000200000000000000000200000000b000003342, 0xc60000001c50000014f80000004f800000011700000067c0000053dd000000978045f666960000000820008e8c02000015add0000306c2, 0x2c85000003c2f0000056720000024830000002a20000003f00000005730000002184217a4d1600000005800156e44a000001002000007dde, 0x960000001130000005120000001d800000004a00000006b0000001e400000011c0065ce5fe000000004000083bbd00000736d00001a7c6, 0x16500000027b00000052e0000003430000000af0000008cb000000f0a0000003572426a0dc20000000f900036b5ea00000191800000ddd2, 0x2b1300000038800000194e000009ad70000024e60000003030000015b30000084a412ec400c60000000e1000fef02000000220d0000228e6, 0xac20000004550000000ae000000e7e0000004100000004a50000004100000004802f2a8a6220000001ad000ebf1b000000cfdb000023502, 0x1370000002500000001f30000001bd0000002ef000000608000000545000000431055affca600000002e00013694700000213c00001e52e, 0x6270000008b8000000a470000005f1000000306000000809000000a760000001040dcbe2abe00000006a0007a7cf800000252000001fe12, 0x3900000006c00000007f00000002700000000c00000004b0000000640000000110e8113e8200000005b0007ad72e0000055fe000019e72, 0x37a000001225000001d8a0000006390000004830000006020000008bf000000491235aea3a60000000b50011cbc7d000000cae0000104ba],
   [0x2500000017200000093d00000003d00000008f00000034800000144b00000079500b78d88200000001300004bda6000001bf000000d79a, 0x1188000002c15000007fe00000011380000001350000001f8000000557000000263126470f5e0000000250009c31bf000000a7d000005cbe, 0xb0b00005409300027ae520000bd47f0000000d7000004da600002471100000a1d800e10a49a00000000300004b5410000004d00000022b6, 0x6f20000007c400000c5ef00000d4180000001930000001e5000002fac00000310700fcae00600000000e0003bb34e000011e9400002efb6, 0x34500000002200000007100000037700000023c0000000520000000130000002a40260032560000000010001363e100000261c0000110d6, 0x25470000009540000000090000067090000017520000005d700000000c00000407207c21ed2600000000900042d255000002c280000070c2, 0x200000070e000002bbb0000010200000000050000003bc00000171b000000856003048a9200000000100004a0fd000006fa100001f1a6, 0x1a4f000000a0c00000030a0000029250000012380000006d5000000245000001c842a73f4e62000000064001369bda000003c0a00000ab8e, 0x6a0000000550000001000000001700000000c30000000720000001210000002ef01a047a0a00000001000021a4250000048cc00002390a, 0x2c10000001570000002540000004a100000029c00000004e0000001030000003e6308b0792e000000061000e58b73000002c2d000005ca2, 0x11c0000001750000007f20000007200000000360000000c500000054000000007402a25309200000001a0005e83cd00000859e00002dc5a],
   [0xe90000000e60000000e30000006030000001db0000001de0000001df000000c33090c30b8e00000000a000808f160000012b500000738e, 0x41900000000c0000007ee000001ce9000000619000000003000000c50000002b2701688205600000000f0001f36f600000004400001ce2a, 0x5b7600001440300001bfe8000000c5c00002d9770000a21660000e0231000005e5d0175d0d8a00000000f0000a3cfd00000ee5500002ca4e, 0x690000007bd0000007d60000000310000000610000006840000006210000000ab3cef6e49a000000039002e187830000048a80000234d6, 0xf7e0000033d1000003c460000003c50000002400000006cb0000007da00000002d100fbf1260000000220000f087f00000001d000001db2, 0x1470000002ba0000036fb000000fb900000001400000003200000052700000038c02888136600000000a0008f60070000044be00002001e, 0xad30000048d800000605b0000016c200000018c00000068000000094d00000060a0e8ffa62e00000002600036e98f000001a7b000004c1a, 0x27f0000002df0000022420000021dd0000002530000000250000008ae000001959067df40de00000000f000a23f1600000796e00001025e, 0xd560000018bf000003e3c000000a2800000025a0000000550000000140000007000758cb66e00000000200033f226000000966000004512, 0x137000000650000003c470000005e20000000e700000080e000004ed3000000f2e05e46688600000003a0004a2e62000003f810000081ea, 0x64af00002005200009edd3000002cd300002304d0000b321600037922100000e81503b1b6f9a00000003800007caf5000000db6000014236],
   [0x9be000000e3e0000039130000097bc0000009e2000000dfc00000388500000996004d9650ea00000008200097006f000009e5d00002da9a, 0x59200000055300000006a00000008400000043a00000044d0000000e403aa8c87e000000020000157b610000104a800002d8be, 0x2e60000002340000001eb0000004ae00000023200000010c0000000db00000032414b8e89ce000000051000fd5bb000000e3ca00002beca, 0x68a00000016600000013f00000087a00000345600000015c000000039000003dae3bf3f206e0000001220003c6829000004de300000b396, 0x7c0000000180000001250000002460000000bb0000000a400000014d0000002db0f51e8db2000000015000d89b02000005bd300000c35e, 0x776000000476000001b950000021f40000001a70000003300000008d10000004f310aa8ce4a0000000260019e56f5000002344000028eaa, 0x1d390000007da00000007500000217d0000003de00000035f00000028e00000038c129da765a0000000ac00015667500000fffb000025a0a, 0x1b0000000f90000001380000000130000000ac0000001b400000027f0000000ca335bb442e000000128001995c6a000007c8400001a1b6, 0x2c0000000da00000017500000010600000002d00000010e0000001b90000000800be0be706000000051000286e7c000003a7400000ee9e, 0x2230000001160000001cb0000006170000005d70000001ec0000001d90000011d1145b1220a00000001a0015a91a700000530a0000174f2, 0x488000001ba3000003238000000bfd0000002bf00000033d0000007080000008971fd09cb2600000005d001715b180000024f3000012ece],
   [0xa5c000006c3400000375d00000164a0000000dc00000224800000107f0000001c21ea8cb48e0000000a0000c30aad00000027200000b62e, 0x1080000001ef00000063e00000025600000006700000010000000035d0000000a300935a94e00000000600009702200000579c00001d8c2, 0xa40000000400000000890000001440000001a800000008100000005000000028a2854613160000000e100174ec23000005d1500001763a, 0x9095e00011c45f00019cb8a0000e0be8000013a6c00002812f00003ac7600001e164038c10dce00000000a00027569d0000024cc000011532, 0x117000000f6d00000279800000111b00000001400000099100000181400000086117a5905e60000000c1000ec2f9400000286e000015ae2, 0x6a200000004f0000002a9000000f6400000015500000011d0000002ea0000003f51d977167600000010000020a26d0000001e20000117c6, 0x77ad0000dbf5200021fc9b000092d820000022c600004c5010000bcfb60000342d902a6dfc3200000001000021b1ce0000048d9000015db2, 0x512000003b790000072b8000000bef00000011c000000f09000001d2600000036b01c13a306000000008000166e9100000b22b000017e5e, 0x43000000001600000046f0000008f40000006f200000001400000073d000000ed8209e5f74a0000001030006632010000036cc0000117b6, 0x75c00000017300000008500000141a0000007c800000018100000009f00000154817dc807120000000ee00105797600000ca6400001dc8e, 0x1255c20002f8895000454f1600009f9410000108e3000030d7200004743700000e2960d8d1971e00000000d000a2861f00000a8110000172ea],
   [0x2ee00000008300000017d0000019460000002c700000007200000018000000180707a5244ca00000001a0010601d000000ff36000023c4a, 0x5ae000000486000000519000000bce00000003c00000024e0000002cb00000023830d2014ee00000012d000908e7c00000110c0000104da, 0x51500000034e000000509000000d0300000084200000028f0000000ac00000179a1640a391e00000011200142f4a200001413800002cbba, 0x4760000000310000000de0000004f200000027c00000023e0000001cf0000004823d0e7b8be0000001ed000e4d7070000041de000022a76, 0x1f1140000172f440002572a1000396a340000c953f000095a250000f1e7e000173c3301c0781160000000080001030aa000006a5b00001781a, 0x1bb00000137300000259e000000943000000027000001083000001ed200000050120158a4de0000000b500033085400000146d000008672, 0x400000037d0000012200000004e500000000100000013b00000066e0000001cf0b7819ba60000000b2000991abb00000de1200001d9ea, 0x85b00000006500000006c000000ec500000083b000000057000000058000000e81286da16ce0000001270011654490000027db000018756, 0x114000000737000000c320000000ef0000001080000005470000008c400000002d03b594fe200000001b00015089e000002c7b000013176, 0x7740000000150000006130000013e200000041800000000700000035f000000aee1a0ed8a52000000080001e736690000115e2000028822, 0x13fc0000004db0000007400000015820000018bd000000170000000409000001e17374a5403600000008e000248f00000000d24000002f36],
   [0x9b0000002a20000001af00000003000000041d0000000080000000bb000000b7b18040e39e00000000c000b390c5000001b960000054aa, 0x5570000002980000009b9000002c310000001330000000210000003ba000000bfb0738f250e00000001b0001947b2000000105000001322, 0x33d000000554000009e65000004f7900000001700000002a0000004f100000022f008b4731200000000300006361600000047f00000185a, 0xfc00000016d0000020400000014cc00000022f0000002e4000003f710000030a90213cdf9e00000000e00043e3d000000208a00000967e, 0xb0c000000014000000d95000003c160000007a800000000600000094500000299804478398e0000000070006853a6000002a6e00001e282, 0xc03000003a0a000004fd1000000a5800000019d00000008600000002f0000002750492cfd260000000010000258ec0000000c00000001aa, 0x2f000000021000004fa8000006d1100000000900000000a000000b6d000000e2900245740e0000000010001135b2000000dfb0000085ee, 0x93b000000b4f000004aa8000004919000000f640000006c6000003d630000067ea0b6cd707a000000086000bb4adc00000aa170000184d6, 0x1f400000004600000026900000042200000008200000000900000006d0000001100b0e8c12600000000900096a79800000334800001844a, 0x52e0000016410000025e800000043b000000082000000697000000ba8000000369211fb2cee0000000a50015b65ae000000861000014bf6, 0x1375000000744000000255000002b690000019dd0000009a60000003150000039b51c5191dd2000000020000930dd5000001198000003442],
   [0x2d0000001ea00000077f0000000c00000000220000000ff0000003dc000000058038d8a0be00000004c000538c010000062c3000014682, 0x85be00000bd030000114fc000010ca400000013c0000003fd00000075e0000001b21bda7b25600000000f000f4242a0000005460000086e6, 0xa0000000333000000fa20000001630000002950000007500000021e70000003d70b81ff022000000040000d2e8fa000004a9c000011e32, 0x9900000002d10000002460000018760000007910000001360000000b200000146308235eda20000000450005a0b20000005c00000019d26, 0x22a00000030300000047800000020e000000581000000239000000560000000c87233e97ce200000014c000eee9c100000c6ef00001ed1e, 0xc34000002ef10000038580000012e800000025f00000145a000001adb00000035d2a110018a0000000e60021c829c0000095da000024fa6, 0x9c40000009a5000000a5c0000007920000002df0000007c40000008dd0000000ca059ba49d20000000210003ccb9b00000d1c9000025b36, 0x27c00000024800000046100000036000000008c0000000580000000c70000000be33754bd9200000007f001436c4200000122000000a6f2, 0x58f0000000a300000092a000001c190000001480000000a000000041b00000072204bf490620000000330007770d900001708500003099a, 0x82b0000018d1000001c6a00000039b0000001380000001340000001fd00000010a161c951ca000000001000d32f93000009960000017a42, 0x789100000c1040000151b100000499300000096b000001064000001ccd00000047b0131f30220000000020000e2d35000006dda00001271a],
   [0x1730000003d700000052e0000007c90000001ac000000e5c00000106b000000ab20db3a5b460000000d300031a81100000237200001a64a, 0x4be0000006570000008820000005720000005ad0000007a6000000a4500000067d2406362ee0000000df0006a3ae500000519f00000c21e, 0x15b0000001140000001d10000004fd000000af100000088e000000e3300000284701d7072ba00000001000014f4920000084b900001232a, 0x1090000001130000003d200000033500000001d00000007300000013a00000007308478a6da0000000460009f47e40000160cd000031d0a, 0xfd00000007000000005200000011700000029c00000020700000001100000030843fe3c52e0000001150016782f900000540400001053e, 0x16d10000000f9000000dda0000048750000001d300000001300000011c0000005cd16492b6ea0000000a30001b2d320000029d800000994e, 0x8d7e900010fbb800043902b00012ec4300012d71e00023f3af0008ee42200028b210007bffa6e000000008000033faa00000148e00001e3d2, 0x1552000006f2000000a8f9000005990000000bd2000003d88000005d9100000319e2945f82c60000001150022db5e600000f71300002c1a6, 0x8f40000003c6000000991000000a2e0000017c30000005a5000001514000001b3b3c3263e6200000022a000c3ba22000005d8600002a6ae, 0x15535e0001c7fb30001999e00000ccf08000010687000017b8e0000158bb0000090b9134c7a03e00000000e000c08d520000086de000016c0a, 0xb4000000020f00000018e0000017460000010a30000002e40000001fd0000022930a5a098ba00000006e0003dae2a000008d2400001fc56],
   [0x11700000004900000008c0000004450000000d000000000300000003700000031211b89e19e0000000c4000780c8900000548f00001427a, 0x2e700000073e000000d0300000047b0000003c3000000856000000e970000006391b8271afe0000000fd00198851c00000eb3a00002a10a, 0x6b100000003e40000000730000084860000028610000001a900000006000000321d13236a5ba00000007600040ba10000005fe8000013a8e, 0x893000001682000002ed100000003100000004f00000021c0000004910000001421ad570f5a00000004500025444c000000087000001a1e, 0x14200000025f00000354800000140c000000770000000ef70000153d0000006f06023a5d08a0000000570000f4ff9000009f6d00001ba22, 0x190000001bf0000002da00000006500000051900000003b0000004aa00000097325b7926360000000c9000a312e400000027e00000b3a2, 0x6b8000001623000004e460000004080000001900000001470000003280000005920f52eeeb600000000f00171b69e000010e37000022f96, 0x79800000004a0000006e9000000b0e0000018a60000000dc0000016570000023e42fbc961b20000000bd00020845c00000029c000006026, 0x7d0000000ec00000059f00000021d00000007c00000005600000037f0000004de0833bfde2000000032000a22104000001ce900000ee7e, 0x8100000006d0000001c60000002110000000de00000000f0000000b10000002ec1458574aa000000069001135bc7000000f50000012e22, 0x1fd30000022ba000003b87000003bd70000025d4000007ed7000010cae00000068e02dd2120600000002100005ef0c00000aaea00001ce2a],
   [0x1a0000001ee0000002210000000ee0000000fd00000063a0000005e500000038b0d885702e0000001120007ccc340000131fd00002ff22, 0x3343a50019a3cf700198603600004ae0f00001720f0000b8a370000b7d6a0000022a715d05ff120000000150003c186a00000014b000002762, 0x1e30000001f3000002cee0000031b100000012a0000000140000007b5000001890035c10ff60000000070008d5b9500000197200001761e, 0x7f30000000ad0000005400000011cb000000a5f0000000240000004ee00000168f0aa366c2e0000000160005750ba0000010f700000977a, 0x5b00000006e00000016f0000001610000000a60000000b500000024c0000002940cec0a1fe0000000db00094b6520000024fa000024052, 0x3a00000016300000019e0000000470000001300000001b30000001b40000000f2312a0ac4600000018800150b9c2000007d6d0000217ce, 0xa3e540009e5e00000d504a10002966e800003a0c100038eabf0004c86520000ecc570f3c6985e00000004a00085f5f400000400e0000163f6, 0x8a70000000ee0000001ca00000132300000053b00000000e000000214000000bf70a1f3b74600000006e00002ecf300000188400001c18e, 0x128800000356f000004b5000000057a0000001c100000007900000017a0000003710442d9c0a000000002000187d41000001d6a00000503a, 0x593000001afc00000de4f0000018a20000003550000010400000085ed000000f1206d809a3e00000005d000eb982200000ad8a000029caa, 0x8a00000002d00000002800000008e00000000b00000003c00000003d000000014390ab3d0e0000001a50025e9b7e0000172c8000031a66]],
  [[0x300000000200000000000008e6a300000000000000000000000000000000000200000000200000000000000000200000cd1300001cd52, 0x5100000003100000009600000009100000010c00000020500000021e0000001d2275a99b4600000012800031061200000476b000011ace, 0x4a700000014a00000017e000000ccd00000069d0000001ca00000023a000001237182010a1a0000001420007d90eb00000d9cb000024366, 0x35900000002e0000002460000004b90000003cc0000001a10000000d900000055e1079c13360000000270007ce6160000066e700000d60a, 0x1000000000500000000300000003a0000000780000000040000000bd0000001cc12425182e0000000e20000bfbb9000004388000015f06, 0x1100000003c00000006f00000000600000001100000009d0000001420000000a700964fa760000000010000ad7140000149d600002a976, 0xd4b0000015e00000018b700000017a00000058f0000011f400000135d0000007a01360b90c600000007a000a8f859000001385000023502, 0x5000000002000000000000000007000002ffc00000103b00000005c000003fd23032fe1d60000000df0019c6fee00000317c000015f06, 0xaa0270001bcf3a000326cb100003f4d500001ebef00004ecec00008e99900000cb0500964fa7600000000100007334c00000080c0000144fe, 0x5e00000002000000007f0000001020000000a200000002700000000f00000017c1bb961c2a00000016600006e3fc00000a875000024366, 0x10f0000006450000008440000001f900000005900000014600000014d0000000651079c13360000000340007770da000000cab00000e00e],
   [0x35000000376000000269000000119000000efa000000e6d0000000f5000003578135bed5b60000000990014a305800000a93d00001f97e, 0x1ed30000000270000017820000031d3000001bde00000001a000001531000002d0a2b1f40daa00000001c0004a6abd00000002f000000a4e, 0x8c000000099000001d80000001ef20000000a700000008c0000017870000028bd004b036de00000000400004b5420000010620000022b6, 0xa10000000b30000011bc0000013870000000e10000000ef0000017de000001af502f60a01200000000d0003bb34d000002402000005386, 0x19c00000007b0000000a6000000e4c00000003000000001900000007400000018807200970200000006200082cae3000008259000013ef6, 0x19d5110005bed9a000ada1710002a6d81000061dcb00015b6f600028ff970000a0f1b0911e3a4600000002200097864b00000449c000020a8e, 0x25e000002a9300000384a0000013370000000980000004a200000065b00000036c2c93dff5a000000076000f0588200000087d000007822, 0x3100000007800000025d00000008700000006800000009b0000002cc0000001ba0a3f890360000000b8000abfb8a000001fd200002525e, 0x3f5000000e130000011c2000000b3b000001042000000a7f00000076600000120632b42934a00000016a0013a292d000000b0700001bd86, 0x3d900000020000000013300000062700000041d00000010a0000000700000007130cab34c56000000064000afeff200001421600002f2de, 0x21600000007400000001d00000029400000046900000001d0000000870000004db4065428ca0000001050030d17790000071bb00002d5ba],
   [0x4280000032160000024bb000000bd00000003230000023a9000001a460000008fb1536764ba0000000c3001385a810000060d5000020266, 0xfe800000078f0000000b400000178e00000117700000096c00000024900000199d2be1c0ea20000000750005a348700000004400000335a, 0x1920000000260000008830000019980000001c50000000ae0000001e90000019630175d0d8a00000002200005ef0b000001244000012e22, 0xbb4000018ea500003928c00001111100000018300000598000000ce0900000405002dd2120600000000e0000bc6da000001fc800000686e, 0x40600000045b0000016340000015440000002b50000002ea000000ecd000000e6100547778e00000000200006a6a60000058f8000010b42, 0xe400000001500000002f0000002a000000013000000006500000007e00000032e16cc8ae960000000ab00186d64200001146f00002455a, 0x2240000010f30000012940000004de0000000290000005bb00000070800000006601d6381ba00000000600019f2d900000c9d200002acea, 0xc57000002c38000002ceb000000c0a000000457000001b9a000001c17000000b863a6d947ce00000016a0015aeb3500000a5e50000199ca, 0x9000000002b00000003900000011a00000041500000001a00000039a000000821014b73f2a00000000b0000db83d000010ae1000026da2, 0xb7e000001b50000002791000000cb8000000c9000000074300000018500000112411ad339920000000390004a2e610000014330000081ea, 0xe60000001ab00000076200000032c00000027d00000049200000141d0000008e50b1524ece0000000b10009b5db90000023d500001ee62],
   [0x651d000000085000003200000013a77000001aa000000003f000000ce70000052c21596242720000000b8001b6afb500001581b00002f1ba, 0xb900000021200000016100000012500000008100000001b00000007a000000087404c59abe000000253000adddfa0000011bb00002d1aa, 0xc042c0005ac77e0005bbe87000261f4a00007b20900039df430003a7f9e0001857bb14856215a00000005800104ff3600001400100002fc46, 0x87cf5000110acd000157fc800006ada300003f44e00007e97600009fd99000031d7215bb8f51600000005b0009280a10000065af000014b96, 0xd600000007a0000001cb00000023800000015f0000000a90000002b400000039b1c49615b20000000f200171018a0000075a200002304e, 0x3e60000000ff00000009600000051800000036800000009a0000001530000005522fcc4869a0000000fe0001985ce0000009f300000a9fe, 0x2b000000267000000a1e0000003b100000006e0000004b70000012d600000038f04d57710e0000000500002131d200000474e000021c7a, 0x1b4000000d5b0000010d400000047100000032300000010f00000023200000054d2e1b438fe00000008600197cf5f000006fcf00001123e, 0x6872b200139eaa9002a45992000c3a4dc0001b5b5900052553e000b16f5b00033338b07cc5b74e0000000200008c7ce200000fa61000020bea, 0x2de0000000850000001d500000048200000059f00000009800000042e0000008cf2cb18fcce00000008d00267deca000001bf9000024af2, 0x810000001a00000001b900000003100000023e00000054500000055c00000017610b0b146200000007a0001c7cc8000002e2900001585e],
   [0xca80000037da0000021dd000000ce600000006d0000051c30000025940000013861fa1395ee00000002100059079d00000027200000143e, 0x30000000130000002dc00000017500000000d0000000170000003ce00000033301ba0fbea00000004500016ca17000005a08000017662, 0x22b00000000f0000000d40000004c900000047300000000400000016e0000009b30aa555c520000000090009113a1000009c6600001763a, 0x7600000001f00000002a0000000e200000000a0000000840000000f70000000981fec97c3e00000007b001e0cedd000009d840000200f2, 0xc400000000d00000000100000012e0000001dd00000006f0000000cc0000003492bc204f260000001650015eb78600000045a000021eb6, 0x58e000002262000002e6700000161c00000020d0000002710000003f00000004112e4c0f41200000005d00048e0530000001e2000001f16, 0x10000002880000038d90000011440000000020000000b1000000f9400000049702a6dfc3200000003e000144b6500000557b00000bf5a, 0xdf0000000fa0000002330000003150000002be0000002b70000005a80000009e61052dac9e0000000ca000ab43650000075d700001a98a, 0xdad0000005f60000000d60000018ed0000005a400000029f000000011000000a3e244d2feae0000000ce000c0089b0000036c900000d1fa, 0x8b00000003e00000001b0000001f10000001e400000019f00000030000000062201fd82d0e00000000f000223f7200000734f00001dc8e, 0x8d00000025c0000003130000000770000002000000002830000002500000002ea28a74c55a000000103001772d99000005f1d00001a8c6],
   [0x600000001250000010aa0000014a8000000070000000080000000bcd00000267a00d975cfa00000002d00047bc540000101d800002b2c6, 0x3830000007140000007630000000aa0000001660000002df00000030000000004d13a4837960000000550006dde0500000151d0000100c6, 0xa900000001a8000000e1f0000022d6000001ccc00000017e000001e47000005cb800f3cec8e00000000a00004091c000007ef3000014736, 0x6b000000653000000df40000002b500000038000000022f00000010a00000082a0319fb58200000000d000339dac00000fab0000022a76, 0x2800000025a0000002f300000023200000006a00000004a0000000550000000da2f4ca9d520000000b1000edbaa600000343f000009e9e, 0xb000000b9c000003311000000b800000000a900000080c0000022570000004b80d87fb20a0000000d500050b438000009ae200001c632, 0x1dca260005e72810008d873400016db83000caa9af00282384c003c258970009b3ede0cea555a200000004300003ad96000002f840000086ca, 0x29ee300000dede000014d690000e33610000070350000024b60000034d5000026121006d05c2a00000000100009869a000005a96000018756, 0x6a000000005000000029f000000e12000000d0400000006e0000004d3000001b8021623cef200000017200053ccfc000005d2b000020f06, 0x2650000000850000002160000003d50000002cd0000000b40000000b200000042f2cf5775820000000640019f8681000003533000010be6, 0x8c200000003600000093d000001ad400000008b00000009c00000010b00000014d028a0f29200000001c000129b6d000003c5a00001a8e6],
   [0x170000000aaf000000588000000311000000a840000009db00000067600000127209a9a42860000000620007fd6d3000001b9300002b2c6, 0x219aa10000dd26a000024ba100024083f00005a65000002291d000003888000061a04022eb94660000000060000c44da00000142700000ac32, 0x1940000000840000004390000008100000000360000000550000001140000000a0008b4731200000000400006361500000353300000db2a, 0xf200000013b0000002ca0000002a000000012b00000011e00000022300000038d063b69eda00000000d00043e3cf00000119f00000967e, 0xdc00000017a00000082b00000069400000021c0000001db00000056800000090a04478398e0000000080006853a500000766700001e282, 0x218000003be0000005827000000f3e0000000cc00000012200000022f0000001920186454620000000020000258eb000000293000000efa, 0x12000000008000000277000000446000000019000000048000000ba900000019701471147e00000004400003ad950000093ec00001c632, 0xb00000004600000006900000002200000003d00000019a00000026d0000000d60cea555a200000004a000c0b569000000bce00002ba86, 0x18d6000000e2a00000154f000002198000003bf0000001ea0000002fdf000004fee08834176e000000040000283bed00000671400001f942, 0xd6800000189d000001f2400000064a000000bcc000000d43000000fca000000ac82b1a228960000000f90013cc62a0000011e4000014736, 0x450000000f80000001e70000000000000000300000000280000000710000000940108a91d60000000050000eb20900000bf6f00001d652],
   [0x6c0000001180000000a700000012e00000007200000006c00000005300000011c09a9a428600000002d00047bc5400000536700000b62e, 0x60000003ce000000ea10000002ce0000001320000000f70000001c60000004ac01ba0fbea000000007000280d0100000a4e3000023452, 0xf90000000ed0000001ce00000017d0000004f300000056a0000003630000006b5100bfe2c200000006e0000f45f40000014c9000011e32, 0x2500000007800000010500000001b00000007c00000009700000010e0000000fc186a1c8e600000001a0011c057200000552f00000d1fa, 0x30000001c30000005e60000001210000000020000004e90000010580000002f305f88872a00000005700002e2ee00000b71a00001e7d6, 0x117d0000000160000000f0000001d3700000132a00000000700000011d000002010299daa4720000000be001d04fc80000023b500001b07a, 0x179f0000019270000036380000036e900000073800000096400000135100000117a24e4b14fe0000000ce0011af4d8000007a780000117c6, 0x4457b0000aa9fa000194285000004dba00001ecb900004cc480000b5d330000020ce00e24a96600000000600003e86500000258500000a6f2, 0x28e000000ce40000039c9000001a060000000220000002690000009e80000001e10e3ddb1260000000320016c22e000000700a000025be6, 0xad40000004860000007090000011140000005210000004f100000069400000099933844f72200000018e001cbce2c0000004870000281ce, 0x5cd0000002100000000470000006b700000079e00000070700000051400000076a36c02171a00000015d0003e149500000592f000011cc6],
   [0x170000000160000000090000000c90000000470000000270000000aa00000028707a5244ca0000000750006459ea000007a8500001368e, 0x48f000002570000004f510000001210000002cc0000012650000026620000002041a7e1635a0000000bc001120df200000449d00001585e, 0xdf4f000009eb4000008ba500001cf4b0000a9403000078372000069b4300015f2a709cad5c6e00000007a0001c7cc800000a7a9000024af2, 0x1a00000022500000027e000000005000000253000001bf10000022c800000056110b0b14620000000a50004e0dde00000beee00002b11e, 0xd5300000007800000000d000000f8500000079600000005b0000000200000008c83ac95ed8a000000154000a1c73e00000470100001123e, 0x20bece000553d1b000b755fc000357fd8000042dcb0000b6a8800018c4ad000068cab029973d1a00000000a0001689aa00000094100000994e, 0x336000000301000000910000000d1e00000005000000008c0000002f10000002640d13f699a000000025000b4c345000002eb300000a9fe, 0x6400000106b0000042ea000000e2700000007700000001900000012200000025904d57710e0000000570003ccf3d00001332800002e9b2, 0x12e00000015a00000011d00000023c0000015cc00000010d0000003c0000001724153451d2200000006d000e51c190000084b300002a6ae, 0x2080000000b9500000049b0000025c0000003ec6000001dff00000010d00000480439e56e0ba0000000dc002e25ae100000413f00002b546, 0xbd500000009f000000560000000e13000000a620000000c3000000363000000c123b24232420000001f5001a573ce00000decf00002d1aa],
   [0x1d800000032e00000052b0000009d600000016100000029500000041a0000007650d08439ea0000000d0000aeba610000048d300002326a, 0x2560000001ccf0000010d4000002f1e0000022070000014b000000086d000002c472ffa5944e0000000c10007c434e0000023d500000766a, 0x1400000008e00000036f00000015e00000002e00000002e00000016f00000018200706f4e2000000009000016c9000000a3690000296de, 0x6400000007b00000004a00000007200000000200000021400000023100000002a064874cfa00000001500028aeea0000033b400000eb0e, 0x2dc0000000ad00000001000000092c00000101b0000003ba00000000b0000033c9140d454da0000000bd000f0773b00000adcd0000195d6, 0x10e00000017100000017c0000001fc00000015e0000005510000007dc00000023e229ee5e7200000018e000c35a730000049ce00002823e, 0x11000000002400000006100000016a00000062d00000012800000001400000075736c9af5ea000000003001cbade9000006a8e00000f116, 0xea0000001320000003dd0000004ae00000017e00000014d0000003200000003541490fc23200000015a0007bcc56000017dfe000030802, 0xdd0000001a10000001480000002290000000f100000016100000010a00000020d4232f12d60000001e3001cc61e600001198100002838a, 0x1354000000413000000a690000018f8000000f6600000033b00000084f0000013e436e601cae000000014000a95e1d000000f50000002192, 0x200000000d90000010fe0000002bd0000000b000000014300000164e00000082202dd2120600000002100005ef0c0000010dc00000335a],
   [0x6b00000003e0000000060000001290000000470000001220000000930000000a11799f81fe000000006002109b4800000cd6b00002e426, 0x25c0000004900000005a30000002a60000003e60000005550000002d60000004400703faf5200000002d0000d58bf00000500f000016272, 0xb240000001710000006590000019220000001ea00000002d0000001390000004581e3c98fa60000000b1001270e34000006448000013742, 0x21c000000683000000dde0000001030000000f600000056d000000bd80000002ef1a8d712960000000df00129c8d2000009f8c00001bd86, 0x1440000000a90000000e40000001c400000027700000001400000002c0000004750cab34c560000000080006681c100000431c000009d6a, 0xe10000000410000001f60000005090000000430000001bb0000007f20000004750479e6f1a00000004a0002a916f00000e7c60000217ce, 0x6b600000191db000020ff600000a9a5000000541000000bea000000fb90000001de2db53c91a00000000f0024f2fa1000002ea200001de9a, 0x35c0000000410000000c900000059800000033a00000036400000061100000075828d3ffc5e00000014200015d838000005247000013ef6, 0xab5000000035000000a5e000001b830000008b400000002800000086300000165a0101fcd9600000000800011674200000830900002d20a, 0x4a0000000260000000470000000580000000930000000300000000180000000a13d9856c2e00000015700109bc860000055cb000013866, 0xa00000002c00000006b00000002c00000000b00000002300000005c00000002d00fcae00600000000300004b541000000032000005cbe]],
  [[0xc00001115a00000000f000027e04000000003000006c3300000000600000cd130001037e2000000001000049adf00000cd1600001cd52, 0x790000000000000000020000000d70000028c00000000730000000040000047be017522232000000008000081335000000cae00000e00e, 0x2480000001fe00000083f000000a520000001c40000001760000006210000007e8065f03e9e0000000340007770da00000a878000024366, 0x603d0000000000000007580000087ad0000035ef00000008600000037c000004bb1316d439a200000016500006e3fb0000008090000144fe, 0x2a1900000fae000001fedd0000034260000007b9000002e80000005ebd0000009dc008b2a12e00000000100007334c000003179000015f06, 0x151e000000563000000509000002ea20000021da000000883000000853000004ad01df1de5820000000df0019c6fee000001388000023502, 0xb6c2500030ef37000406e0c000249fbb000077797000201c990002a453800017fdff1010ff5f200000007a000a8f8590000149d300002a976, 0xb3a30000098b8000000d9900000f1930000015a90000011a40000000d7000001cff0123cea660000000020000ad713000004385000015f06, 0x1aa8000000573000000a6b000003bc6000000fbc0000002d70000006e50000023701df1de5820000000e20000bfbb90000066ea00000d60a, 0x120000000b800000026100000015400000000f0000000770000001900000000ed06161b2ba0000000280007ce61500000d9ce000024366, 0xda0000009a0000000b9900000085a0000006b500000152000000198900000063c316d439a20000001410007d90ec00000476e000011ace],
   [0x29400000005400000000800000093200000224a0000004f4000000005000007ac2135bed5b60000001520000e2f6100000cd6e00002e426, 0x5220000003db00000039800000037c00000107000000000d00000001b00000121c0703faf5200000000100021e45c00000002f000005cbe, 0x15f000000073000000692000000d2500000007d0000000060000000f4000000447004b036de00000000300004b5410000055ce000013866, 0x64100000012a00000000f000000f3f0000004290000001550000004ae000000c291aa65a0a200000015700109bc8600000830c00002d20a, 0x4b0000000a800000009900000000500000006b00000007600000006500000004102480336a00000000800011674200000524a000013ef6, 0x12c10000005f400000055f000002a87000000dd00000003ab000000266000001ffa1b35aaed200000014200015d838000002e9f00001de9a, 0xeb0000000cc0000000a900000014b00000007f00000013500000020a00000014528d3ffc5e0000000100024f2fa200000e7c30000217ce, 0x360000000ea00000015d00000004a0000000fe0000000150000000b50000001840f3c6985e00000004a0002a916f000004319000009d6a, 0x60e000000509000000b9c000001ac200000008200000002200000017d0000002c20479e6f1a0000000080006681c1000009f8900001bd86, 0x12e50000003ee0000009a000000222d000000e420000001f8000000eff000001a6026019e5020000000df00129c8d2000006445000013742, 0x21e00000000b00000020500000058a000000b4200000003f000000ac1000001d741a8d712960000000b1001270e34000005012000016272],
   [0x167000000d520000006470000003760000002a800000002600000001c0000005d01f0f5afb2000000005002109b470000048d600002326a, 0xd4a000000c4e00000129700000198c0000006870000001300000000260000008e10ffe1dc1a00000002600026888b0000010d900000335a, 0x2780000000a60000013db0000029be0000001c500000007d000000ea0000001e1504617289e00000002200005ef0b000000f4d000002192, 0xc70000000820000005430000010050000000ce0000000f5000000e8a000000dee02dd21206000000014000a95e1d00001198400002838a, 0x26f0000000e000000013500000026b0000004f800000022d0000002e60000004a236e601cae0000001e4001cc61e5000017dfb000030802, 0x42000000002f0000002fd000000462000000978000000daf000000512000000cf44232f12d60000001590007bcc55000006a8b00000f116, 0xbff000001c0200000414b000001c5300000007000000004b00000004800000015a1490fc232000000003001cbade90000049cb00002823e, 0xafb000000158000000370000000dad0000014b400000053a000000eeb000001b7636c9af5ea00000018d000c35a7400000add00000195d6, 0x77f000000c54d000014844000003580000002ed7000004f4a00000840b0000012c5229ee5e720000000be000f0773c0000033b100000eb0e, 0xa0aa40001948ab0003fe07600011943e000088d2800015646f00035fba60000f10d8023a5d08a00000001600028aee900000a36c0000296de, 0x1820000002660000002a30000003380000000310000008e800000095f0000004d00275655c6000000009000016c900000023d800000766a],
   [0x207c000008671000004d640000025be00000216c0000087c1000004e0e0000027e01799f81fe0000000cf000aeba62000007a8800001368e, 0x610000000019000000187000000fd6000001a530000000050000007b200000454508d4b211e000000020000b2b49600000ded200002d1aa, 0x18b0000000b00000000af0000001550000004a70000001540000001590000004773d902640e0000001f6001a573cd00000414200002b546, 0x22d5000001a7a000001347000001e6d000000f6f0000009ec0000006b7000000e353b24232420000000db002e25ae20000084b600002a6ae, 0x1aeb0000000830000003b40000020a9000001eb4000000082000000423000002536134c7a03e00000006d000e51c1900001332500002e9b2, 0x9900000002a0000000440000000ad0000000de0000001510000000a200000011e153451d220000000580003ccf3e000002eb600000a9fe, 0x3890000002a0000000755000000cff00000010f0000000270000001ae0000005570e806532a000000026000b4c34600000094400000994e, 0xe9ab3000225f10000894d950001c0dd100003423a00007b1db0001ec0a80000639160173fef4a00000000a0001689aa00000470400001123e, 0xe9d0000004b20000004690000026ad0000001160000001d000000052d00000051c1765125ea000000154000a1c73e00000beeb00002b11e, 0xecd0000001080000007a0000001183000006c390000000c8000003e98000008041139874f2e0000000a60004e0ddd00000a7ac000024af2, 0x1110000003ea00000049300000010c0000001b00000006dd00000080c00000021910b0b146200000007a0001c7cc80000044a000001585e],
   [0xe30000000e40000000e30000003c90000000750000000760000000750000001f50d08439ea0000000750006459ea00000536a00000b62e, 0x64a00000018300000015a0000019bc00000049f0000001240000001170000012e10f8a8db3a00000005c000e8097e000005932000011cc6, 0x26600000007200000022100000075a00000011b00000005900000015800000038d184b0f4c200000015e0003e149600000048a0000281ce, 0x13bb000000b7f0000012ec000001d01000001686000001196000001a7300000229e36c02171a00000018e001cbce2c000007007000025be6, 0xb4b0000002c20000002e2000000ed10000001f500000007200000008a00000029333844f7220000000310016c22df00000258800000a6f2, 0x11fc0000000a000000157b0000058ee000000a6000000005e000000c6b0000033500087081d200000000600003e865000007a750000117c6, 0x6200000006bb00000097c000000fb60000008250000003fa00000002b00000168117dddddc20000000cd0011af4d70000023b800001b07a, 0x1f790000028fe00000355b0000023e7000000f1400000122500000172800000120e24e4b14fe0000000be001d04fc800000b71700001e7d6, 0x11210000005a80000005cc000001c5700000126a000000579000000717000001e800ddf38c2600000005800002e2ed00000553200000d1fa, 0xea50000002760000000b400000357d0000035df0000009da00000001300000c39911e99957e0000000190011c05710000014cc000011e32, 0x1a10000001ee00000039d00000031500000027c0000003a900000074800000041a08235eda200000006e0000f45f400000a4e6000023452],
   [0x12250000004e40000002050000098e900000001200000005f0000000ae000000020028c616ee00000002e00047bc53000001b9600002b2c6, 0x30e0000002850000001bc0000002bc00000018200000007900000001400000019e3aed8a6c20000001d500017411000000bf7200001d652, 0xfc00000001a0000000310000001cc00000027d00000000e000000008000000447017c69b320000000060000eb20a0000011e1000014736, 0x3b40000006e7000000c2400000052200000023200000048b00000082a0000002c61be9d61920000000f90013cc62a00000671100001f942, 0xd5a0000005a500000008700000145c000000a1e000000497000000008000000f5c06284e13a00000003f000283bee000000bcb00002ba86, 0x25ca0000018b9000000c98000002514000000c300000005990000001b0000000ca413dcee15600000004a000c0b5690000093e900001c632, 0x4800000019a0000002af0000000bc00000002b00000003200000002900000004726bf000e600000004400003ad95000000296000000efa, 0x1223b50002801f80064c5fb10019e4bf50001223a70002801be0064c55e30019e4c3b000c1d15a0000000010000258ec00000766a00001e282, 0x6442be00089b0f3000b3d61a0004b3f48000023fc80000316df0000408f800001b00a0db86f7720000000080006853a50000011a200000967e, 0x26e3410006ba6a4001c17e990002e5391000035f7c000094ea100026d90800004107404478398e00000000d00043e3cf00000353600000db2a, 0x380b000011120000033e1d000007a76000000bad000003c8a00000b889000001dea00b144a8a00000000400006361500000142a00000ac32],
   [0x45ed00000063a0000009e000000a04300000002f00000002a00000000b00000006309a9a42860000000620007fd6d30000101d500002b2c6, 0xe70000004ad00000055a0000000c300000000300000044200000044b00000004b3aed8a6c20000000d60022bb1ab000003c5700001a8e6, 0x4e70000004520000003f30000007e100000021e0000002ad00000030c00000031c04070599200000001c000129b6d000003536000010be6, 0xd40000008190000014a40000005830000002010000001a70000005840000007c316da887220000000640019f8681000005d2e000020f06, 0xc9300000039d0000007a600000159700000053300000016f0000003160000008e52cf57758200000017100053ccfb000005a93000018756, 0x2ed00000026c00000020d00000055b0000007fe0000005830000003a8000000ef6013c86ff6000000002000098699000002f810000086ca, 0x6a000000215000000a0400000000b0000008520000029df00000c90c0000000e303d533d7a00000004300003ad96000009adf00001c632, 0x6d00000025400000033b0000000790000000670000003f60000005c300000003926bf000e60000000d500050b438000003442000009e9e, 0x2fc0000006c2f00001ac5c000004132000001c7a00000403100000fe0800000276c0d87fb20a0000000b2000edbaa500000faad000022a76, 0x19040b0005c51a80005f73c10002b2e5f000049f7b00011282600011c2c700007fc8f05416834200000000e000339dab000007ef6000014736, 0x5ed0000000f8000000083000000dcb00000107000000024f0000000a20000026a20136b043e00000000900004091b0000015200000100c6],
   [0x153e6000000eb000000d2cf0000310d800000089800000015f00000047500000141a1cfcec79200000002d00047bc5400000026f00000143e, 0x3a00000003900000056a0000006ca000000073000000105000002826000001ce901ba0fbea00000004b0000c75fa000005f2000001a8c6, 0x1617000005bd40000090f500000180e000000c740000033410000050e2000000d31243c778c2000000104001772d9a00000735200001dc8e, 0x349900000087c0000001b1000005451000001dc90000004c60000000e9000002fc504845dd0a00000000f000223f720000036cc00000d1fa, 0xd100000001200000006200000031900000005600000000100000003900000014c11e99957e0000000cd000c0089c0000075da00001a98a, 0x6150000006f4000000a0f00000064700000019500000035600000051f000000073244d2feae0000000ca000ab436500000557e00000bf5a, 0x23300000052200000114700000016700000007b0000000f600000032f0000000911052dac9e00000003e000144b650000001df000001f16, 0x1d0000000370000005ba00000048f00000000700000000900000011800000011502a6dfc3200000005e00048e054000000457000021eb6, 0x7a0000001440000001d10000001340000002130000003a700000058a0000004872e4c0f4120000001660015eb785000009d810000200f2, 0x6e00000002f00000000d0000000aa0000000180000000b800000010b00000003a2bc204f2600000007b001e0cedd000009c6300001763a, 0x1f173b0005dbe7a00090658500035c351000018b3200004c89d00007691e00002a66a0aa43296a0000000090009113a1000005a05000017662],
   [0x4400000011100000101a000000ce200000003500000007800000064f000000d1d00d975cfa00000002200059079e00001581e00002f1ba, 0x79e0000002ae000000127000000a3c0000007a00000001b200000003d0000009840724ed84e000000020000302c71000002e2c00001585e, 0x9730000000480000004000000016350000004b60000000250000001f9000000b1009cad5c6e0000000790001c7cc7000001bfc000024af2, 0xd20000000880000000e300000015c00000027400000002c0000000f900000037c321213d2600000008d00267deca00000fa64000020bea, 0x59b00000004b00000000100000090100000009300000001c00000002f0000000cd0ee5da99a00000001f0008c7ce1000006fd200001123e, 0xd000000003300000003800000022e0000004960000000f30000000be000000c881765125ea00000008600197cf5f00000474b000021c7a, 0x69000000076b0000006260000007fa0000007000000000160000003c9000000a9a0f5e6bdaa0000000500002131d20000009f600000a9fe, 0x1700000016e0000005c300000016c0000000c90000006b8000001aad0000005020e806532a0000000fd0001985cd00000759f00002304e, 0x6550000004b600000022300000086f000004bb10000029120000006990000067612fcc4869a0000000f10017101890000065b2000014b96, 0x34800000028000000065d000000a74000000f380000004dd00000052a0000020e0096dcb1e600000005b0009280a100001400400002fc46, 0x3d24000008b3f0000087ea000001fb5000001d27000004158000003fd7000000e6215bb8f51600000005800104ff360000011be00002d1aa],
   [0x8b0000000440000000410000000fb0000001e00000000150000000820000003ec1fa1395ee0000000b7001b6afb60000060d8000020266, 0x2d50000000f40000000a70000003ed0000006b30000009f3000000f080000010a12be1c0ea20000001a00000bbe0d0000023d800001ee62, 0x670000001b900000029600000018900000007600000000e00000003d0000000ca2a2ca3cf60000000b20009b5dba0000014360000081ea, 0x79940000340cc0001233e900008d14600000534b0000230b70000c43a200005f8db03b1b6f9a00000003a0004a2e62000010ae4000026da2, 0xe0dc00002dd29000034bd4000010e23000004c9d00001937600001cc3f00000d29401f6ccd8200000000c0000db83e00000a5e80000199ca, 0x1100000000e90000001700000001460000009ea0000003210000004360000010de22f53a96e00000016a0015aeb3500000c9cf00002acea, 0x39bc000002d71000000b6e00000442200000122a000000cb10000001f60000015760229fc04a00000000600019f2d900001147200002455a, 0x19b0000003080000003d100000004a0000005ec0000001480000000e30000009663197eae9e0000000ab00186d6420000058f5000010b42, 0x4200000006400000014f0000000f80000000fd00000007300000024e00000033d00d82b12200000000100006a6a5000001fc500000686e, 0x17a0000000bf000000190000000a40000000add00000059a000000c0b000004b4b00fd666aa00000000d0000bc6d9000001241000012e22, 0x3c700000012c00000002e0000009770000000a700000004e00000003300000019308976361200000002100005ef0c00000004100000335a],
   [0x9220000005820000004b9000001f1a0000014c70000006d70000006f40000043f91596242720000000c4001385a8200000a94000001f97e, 0xc3a0000000dd00000002600000131a0000015b200000018500000003e0000021e82b1f40daa00000017d001c83af00000071be00002d5ba, 0x25af00000069c000000139000002771000000b180000001fb000000066000000b983de8de6be0000001060030d177a00001421300002f2de, 0x870000000820000000170000000a500000041c0000002090000001050000004be1577162ee000000064000afeff2000000b0a00001bd86, 0x3790000009b10000010c8000000b3d0000001ae000000ba70000011860000002c526019e50200000016a0013a292d000001fcf00002525e, 0x13fa000003df30000040a000000089a00000027b000000f260000010c900000013232b42934a0000000b8000abfb8a000000880000007822, 0x16d20000012ea0000094cf00000bdfc000000c77000000b170000055ba0000069330a3f89036000000076000f05882000004499000020a8e, 0x3b090000016f80000001100000055f30000023fe000000e010000000a30000034660edbf551e00000002100097864c00000825c000013ef6, 0xbb00000003b0000000b40000002210000006080000000d3000000042000000e8e1b35aaed200000006100082cae40000023ff000005386, 0x28170000043c400001bf9d00000f8c10000000b600000012500000077e00000048607200970200000000e0003bb34e00000105f0000022b6, 0x35b5970003053540026a83b5003de9a4100000eae600000d4010000a9e4800010e8b400fcae00600000000300004b541000000032000000a4e]],
  [[0x333f0000000020000016c7000000000000006684000000003000002d9200000001200000000000000000200000000e000003342, 0x1b5100000424600003163900000a05100000086e0000010b900000c1140000040ea002975922000000001000041f93000000cab0000104ba, 0x7050000017a20000039450000003df0000005a2000000e3100000212e0000006c2163de8bbe0000000b60011cbc7e0000055fb000019e72, 0x240000000850000000c800000001e00000002700000002a0000000290000000410bc8f8be200000005c0007ad72d00000251d00001fe12, 0x6865500012ec1a00016bac700003ef9f000056af80001072a300013e1aa0000303de0e8113e820000000690007a7cf700000213900001e52e, 0x351500001225d00001bd2400000c4c30000ebb5b0004dfa6900077c8a000035a46704994b8ea00000002e00013694700000cfde000023502, 0xb30000000e200000011500000005b00000005d00000011a00000015b00000004a3032fe1d60000001ae000ebf1af0000022100000228e6, 0x1560000000450000000150000001da0000008e600000001d0000002b9000000d182f2a8a6220000000e1000fef02000000191500000ddd2, 0x10400000001600000015b0000003d00000000bb00000003200000002c00000028912ec400c60000000f900036b5ea00000737000001a7c6, 0x140000000e00000001750000000d400000001800000000a0000000150000000360156c3966000000004000083bbd000000fff000007dde, 0x2da00000005a00000072100000130e00000006800000023d000000bb60000000dd0abcc41ca00000005700156e449000015ae00000306c2],
   [0x400000001300000007a00000004000000001300000003400000011f0000001d10226a898600000001b0009d933e00001320000002ff22, 0x19df00000397800000377f000000b4e0000004f30000010dc000000ff500000062041711fd360000000b10036c82420000172c5000031a66, 0x3240000000680000002a90000003260000004890000006620000002470000005ef43c4916a20000001a60025e9b7d00000ad87000029caa, 0x8b0000002dd0000003500000000d500000002100000000700000001c000000029390ab3d0e00000005d000eb9822000001d6700000503a, 0x1a50000000020000004e80000010c3000000466000000006000000d79000002cd600c2abbce000000001000187d4200000188100001c18e, 0xa7260000a3b8e00010404d00005782200002f3a60002eeb7a0004a7e9b0001900760cc88d41e00000006d00002ecf400000400b0000163f6, 0x1690000000100000000fa00000033700000027100000001100000020a0000005a30a1f3b74600000004900085f5f3000007d700000217ce, 0x1a7e00000038b0000000500000026260000045e700000091000000006f0000064d92db53c91a00000018700150b9c10000024f7000024052, 0x682000000d2f000000d2c0000005340000001030000006030000007bc000000345312a0ac460000000dc00094b6510000010fa00000977a, 0x464000000369000000a1400000128000000025e0000001e30000005aa0000009e6044eae0aa0000000150005750b900000196f00001761e, 0x18e4000004c19000007e500000010420000001ca0000000480000001a900000040c1fea3448a0000000080008d5b9600000014e000002762],
   [0x7020000017f9000000c1e00000002e0000002e000000137e00000082b0000011ba20313f1260000001120007ccc3400000549200001427a, 0x3a10000004df000000c02000000db100000032c0000002410000003a20000005f40104d4cda0000000030000fb71200000aae700001ce2a, 0x35c00000010a00000045b0000006080000002d000000011a0000003ff00000051204617289e00000002200005ef0b000000f4d000012e22, 0xc75300000402800000020400001f0f900000743e00000257f0000000f90000121c419c62a236000000069001135bc7000001cec00000ee7e, 0x33000000006000000038d000000b4c00000017c00000002800000019900000053e1458574aa000000032000a22104000000299000006026, 0xa100000002900000029c0000005bb00000020e00000000d0000004330000011560833bfde20000000be00020845b000010e3a000022f96, 0x3e7600001537700001ae5e00000c9c50000000b400000051b0000006740000003612fbc961b200000000f00171b69e00000027b00000b3a2, 0xc300000004200000001500000032d00000000200000007b0000001e00000000870f52eeeb60000000ca000a312e3000009f7000001ba22, 0x272000001525000002122000000d470000001d80000005f80000009a700000086e25b7926360000000580000f4ffa00000008a000001a1e, 0x1740000002950000039640000018560000001140000002310000031fc000000fcc023a5d08a00000004500025444c000005fe5000013a8e, 0x12c00000029300000049400000021600000001b00000008e00000011f00000001308f1d051e00000007500040ba0f00000eb3700002a10a],
   [0x24b00000038f00000044e000000e0b00000024b000000463000000530000000ea90d885702e0000000c4000780c8900000236f00001a64a, 0x4c0000000700000000e50000000c200000006b0000002e90000005120000002092406362ee00000017700061aff5000008d2100001fc56, 0x276c50001024560001479e700001b00100005e116000269a3d00030fa100000403b40e7473ca600000006e0003dae2a0000086db000016c0a, 0x4b30000005b5000000f74000000bc500000018f00000019000000018100000032b0a5a098ba00000000e000c08d52000005d8300002a6ae, 0x10d90000002ac0000004da0000013cf00000082b0000001d20000001d000000098339e56e0ba000000229000c3ba2100000f71600002c1a6, 0x6e90000000200000000750000007eb000002a200000000140000001fa0000030d03c3263e620000001160022db5e500000148b00001e3d2, 0xac5800001eddb000027642000005eda00000a0b100001c9c60000247bf0000059830187550b2000000007000033fa90000029d500000994e, 0x2e000000057c000001dc500000156e0000004040000008e8000002f43000001f520d13f699a0000000a30001b2d3200000540100001053e, 0x40000000410000000ac00000001300000003a0000000dd00000021000000004816492b6ea0000001150016782f90000160d0000031d0a, 0x1d500000004600000008f0000001af00000053d00000018500000006a00000067316aa141ba0000000460009f47e40000084bc00001232a, 0xb16340002892050005e54ac0001106b100002d61d0000a76ec00018566d0000474f802c28379e00000001000014f4920000051a200000c21e],
   [0x218000000c8100000093c00000045e0000002cd0000014f2000000fc70000004a711b89e19e0000000d400031a8120000062c6000014682, 0x22100000049400000090d0000000f70000000bb0000002e700000067a00000049b0948d3b7200000004500045324d000006dd700001271a, 0xa0000000f20000002470000000700000000f800000001d0000000c70000002a400eeb077a0000000010000e2d3600000995d000017a42, 0x1e24880005d1aed0008ed7e6000327e5c0000070c50000154b400002085100000be1b0ac18b132000000001000d32f9300001708800003099a, 0x4128000000059000000d6000000442e0000043f500000000a000000da700000475b161c951ca0000000340007770da00000121d00000a6f2, 0x14100000006f0000003920000006a900000004b00000008500000029a00000020f0e3ddb12600000007f001436c4200000d1cc000025b36, 0x93b630001b64e80001fb15700006af4a000073e72000152b0f000187d4400005042f05b7b31820000000220003ccb9c0000095d7000024fa6, 0x8dc0000011b0000001a51000000e1c000000c490000018270000024100000013873278c98620000000e60021c829c00000c6f200001ed1e, 0x14b80000043b1000005f5c00000162f000001288000003f250000058fa0000016032a110018a00000014c000eee9c1000005bfd000019d26, 0x5c5000004e0c000007fc1000000b62000000331000001ed40000031c90000002b00bbf87ef60000000450005a0b20000004a99000011e32, 0x1130000000100000000ee00000030b0000000ab00000000600000009e0000001e7186a1c8e6000000040000d2e8fa0000005430000086e6],
   [0x1e970000005100000000020000091eb0000024040000005f500000000100000abc80db3a5b4600000004b000538c02000001b930000054aa, 0x6a0000001bb000000d2400000003400000012000000021b000000e3800000063e0738f250e0000000030004d80e1000001195000003442, 0x12d0000000530000009960000013a90000000b60000000fb000000a0800000077004753d196000000020000930dd5000000864000014bf6, 0x5080000003f500000053e0000009be00000036c0000002c90000003c40000006901c5191dd20000000a60015b65ad00000334500001844a, 0x2a90000000070000001de00000059d00000019f00000002e0000000c80000003570b0a90efa00000000a00096a79700000aa1a0000184d6, 0xdb0000000760000000bb00000015900000004f0000000830000000f6000000129212ba4372000000085000bb4adb000000dfe0000085ee, 0x33f0000001f5000000f0e00000172300000006f0000000230000001620000002e70b6cd707a0000000010001135b20000000bd0000001aa, 0x50bf00000a304000e2f73300049bbb9000003c85000007a38000aa2c5d000373f17000409b1e0000000020000258eb000002a6b00001e282, 0x12900000051b0000008040000003c50000012ad000000a440000004fd000001bff0db86f7720000000070006853a600000208700000967e, 0x210700000487b00001866a000010a0b00000021800000010300000014e000000a260cd68acaa00000000d00043e3cf00000048200000185a, 0x14a00000005a00000151b000002e6000000003a00000004f0000007080000004d000b144a8a000000004000063615000000108000001322],
   [0xa00000000600000002d0000000c60000000020000000a000000028d000000118038d8a0be00000000b000b390c600000ff33000023c4a, 0x6527000006db200000333f00000988700000032a0000003250000001420000004c030d2014ee000000031000b28207000000d21000002f36, 0xc80000000f60000011f500000119400000017c0000005ec000005ec10000032b604070599200000008d000248eff0000115df000028822, 0xb380000005ce000000ebf000000d8e00000244800000024e000001df1000002d7e374a54036000000080001e73669000002c7e000013176, 0x3800000007f00000010600000002a0000000a800000006900000009600000016802e53484200000001c00015089d0000027de000018756, 0xe1c000000371000000013000001b3a0000015bd00000052e00000005a000002a0921623cef200000012700116544900000de0f00001d9ea, 0x7b80000012f70000014e4000000dae0000004b40000006130000004a600000083a286da16ce0000000b2000991abb000001470000008672, 0x10000005e6000001ea5000000a2e0000000040000001410000006840000002150b7819ba60000000b6000330853000006a5e00001781a, 0x3d74000027b57000048b2a00001957b00000204b000016a0800002978f00000ecf601303487a0000000080001030aa0000041db000022a76, 0x333f0000000c3000001ab6000004bb30000028f90000000170000014b4000003c632f4ca9d520000001ee000e4d70800001413500002cbba, 0x12e900000029f0000010ac00000152f0000007fe0000000b20000006a30000009043d0e7b8be00000011200142f4a20000011090000104da],
   [0x3350000022470000016e60000003030000006630000008c20000000ab00000136118040e39e00000001a0010601d000000026f00000b62e, 0xd10000000f40000002af00000029300000009100000006300000022c0000003010f8a8db3a000000099000d3617a00000a8140000172ea, 0xd300000006c0000000b100000016300000002f00000008c0000001010000000260a8c1589a00000000d000a2861f00000ca6100001dc8e, 0x3600000007500000007e00000005a0000000af0000000aa00000005f00000012928a74c55a0000000ed0010579750000036c90000117b6, 0xe22000003263000007062000000cd4000000f4f0000032ee000007099000000ff717dc8071200000010400066320200000b22e000017e5e, 0x2720000000930000000d60000004a200000006e00000002e00000005d00000011a01eb32caa000000008000166e910000048dc000015db2, 0x18000000012b0000001be00000028c0000001e000000002f00000005f00000043a03508a5b600000001000021b1ce0000001df0000117c6, 0x10100000004400000001c0000002bd0000000ab00000003000000000c0000001d117dddddc200000010000020a26d00000286b000015ae2, 0xe00000000d00000001200000001a00000007a00000084800000110700000053c1d97716760000000c1000ec2f940000024c9000011532, 0x62e000000ae10000015e0000000b4e00000035a00000021100000023400000089002a09e43600000000a00027569d000005d1800001763a, 0x9f400000008500000023300000154c0000002ef00000003a0000000840000006391fec97c3e0000000e100174ec2300000579900001d8c2],
   [0x51000001d460000036f50000015d2000000141000002d820000054c7000001b4007a5244ca0000000a0000c30aad000009e6000002da9a, 0xdcc0000012470000010760000006240000005e40000001f70000001720000005963e535505e00000005d0021525400000024f6000012ece, 0x5bd0000002e800000035f000000d1700000080900000026a0000000e70000013b119d4d661a00000005d001715b180000053070000174f2, 0x1ca0000001f100000023a00000033e0000002240000000c900000003700000046a1fd09cb2600000001a0015a91a7000003a7100000ee9e, 0x3f800000003e000000537000000dbe00000024500000002d00000031c0000007e506c9060ae000000052000286e7b000007c8100001a1b6, 0x1b300000013200000009f0000003130000001c70000000e200000000900000034b23a23b512000000127001995c6900000fffe000025a0a, 0x174f0000000040000001b1000001f9d0000014f000000000a000000176000001c70111e916ba0000000ac000156675000002341000028eaa, 0x3bd40000095cc00000b68f00000733e00000035a00000047600000060700000056437d8f630e0000000260019e56f5000005bd600000c35e, 0x103a0000003c5000000376000003df6000000fcf0000003b200000036f000003c5910aa8ce4a000000015000d89b02000004de600000b396, 0x5790000002140000003f900000158b000000c8100000049000000085d0000031810f51e8db20000001220003c682900000e3c700002beca, 0xbb0000031df00000320e0000000380000000350000011f10000011fa00000002413fbfb57a000000052000fd5baf0000104a500002d8be],
   [0x7f0000000b2d00000054a000000c920000008c300000025f0000001160000014351ea8cb48e0000000810009700700000012b800000738e, 0x644000000377000000a760000025580000001300000001c8000000cc3000000bf609db8e25a00000004b000c616d2000000db3000014236, 0x24e8000000bef000000009000005630000000e5e0000004590000000a70000021bc09298c38600000003700007caf6000003f840000081ea, 0x10480000020ff000009ed200000203600000013f0000004180000014950000000d80b1524ece0000000390004a2e61000000963000004512, 0x10000001ac0000010e30000004d4000000001000000627000003e5000000123501f6ccd8200000000100033f22500000796b00001025e, 0x34500000027e0000002810000009770000002030000001930000006e00000006ed160a6234a00000000f000a23f16000001a7e000004c1a, 0x140000000280000001a0300000154600000004c00000002c00000024d0000003ba0229fc04a00000002600036e98f0000044bb00002001e, 0x2ae000000cde0000013070000007e40000000c200000003d0000000150000001242bafef28a00000000a0008f6007000000020000001db2, 0x22ca400005e6bd0007b50c400011855c000041c9a0000b2603000e8eebc0002135b400d82b1220000000210000f08800000048a50000234d6, 0x667000000e370000014d4000000cc90000007e40000002790000000eb000000acc302f3d37200000003a002e1878400000ee5800002ca4e, 0x3b000000000400000001e00000043a000003d260000000130000002460000045e00241c1b6e00000000f0000a3cfd00000004100001ce2a],
   [0x12f0000000130000001a400000108d00000000d0000000170000000580000000e504d9650ea00000000a000808f16000001bed00000d79a, 0x1630000001ac0000003dd0000003d50000003d400000051b000000c4a000000a2006217afca000000061000447c2100000859b00002dc5a, 0x2fdef6001211a800012a8227000549a640000273e40000ebba00000f37e900004537c14d32ee8a00000001a0005e83cd000002c30000005ca2, 0xa10000000ae0000003f90000003b100000004200000002c0000001c30000002c007e6f91b6000000062000e58b740000048c900002390a, 0xd800000008200000010b0000001560000001a90000000ed0000001fa00000029d0564c7f3e00000000f00021a426000003c0700000ab8e, 0x15800000068500000187000000009800000000000000010f0000004540000000f10ea284a5a000000064001369bda000006fa400001f1a6, 0x2cf00000025f0000003e800000062900000000300000006000000008500000003800d518e1600000000200004a0fe000002c250000070c2, 0x110000001b7000000ad00000003130000000020000001130000006aa00000018d0334d33b200000000a00042d2560000026190000110d6, 0xb28000000070000000b5f0000021ae00000052800000002c00000052d000000f8c00dcae1760000000020001363e2000011e9100002efb6, 0x365c0000035380000055930000035d600000054b00000053000000014d00000064315601c50600000000e0003bb34e0000004cd0000022b6, 0x3800000001500000005c0000004a20000000110000000240000002630000000cf00543a00200000000300004b541000000a80000005cbe]],
  [[0x2000000000000000000000000000000000b6400000000300000000200000001200000000000000000200000000e0000005b2, 0x25a800000e4ed000683cb00000c4e230000000130000000120000005b500000089300000003600000000000000000200001561500002bad6, 0x807a700003b16a00002ae740000a11c9000091e880000495d500002a7690000b820c02353eb7600000001000005629e00000be50000019e72, 0x7b1000000032000000016000000ef90000009a700000004800000000c0000012c10bc8f8be200000005c0007ad72d00000cf2300001fe12, 0x1144000001b6b00000175c000001b5a00000151d00000218a000001c910000021730e8113e820000000690007a7cf700000c2f300001e52e, 0x26400000003f0000001a50000004040000003580000003530000001fc0000005822963a803a0000001a0000617362000007fb3000021a4a, 0x1bda000000c8d00000014f0000028480000013800000008d50000000db000001c320f4e7f4fa000000015000aa32cc0000027ab000016eba, 0x1912a300062c19e000aaeffb0000942090001040550003ffc440006ebf8100006032f0a6d99dea00000005b00087946a00000e28d000027ba2, 0x291000000fd2000000f9d0000003a50000000110000001a10000001d800000000d3639586b600000007a00068ec30000001544000002f16, 0x3d802000085fd70006caa1e0001912bc000040f4500008d6fa00072b1950001a818f0156c39660000000260001757bc000008de000001e1be, 0x2500000004ac00000071d00000075c00000003900000011100000019600000012b29189606a000000032000ec6d070000017aa000005ca2],
   [0x30000000170000006160000006f300000001f00000012800000425f0000003790014650f2000000007000019859000004c6b0000133fe, 0x55f00000031a0000001fd000000ce10000003d80000000960000004ef000000a740083e282e000000002000064a590000078ce000012672, 0x5400000008000000014900000017a0000000dd00000013d0000003380000003cf085f6d3e20000000860000464da000017c840000326a6, 0x2e5f0000000100000009b3000002ee9000001b3000000000f0000005b6000001b7c16f007c760000000150000af55e0000002a90000008ea, 0x1b50000003b600000f99700000455900000001700000004600000132b0000002250040e3e9a000000001000187d42000007d5800001c18e, 0x155b0000001d70000007040000028310000003860000001460000002a900000075c2659a7c5a00000009d002767977000007aa700002d962, 0x3e3000014107000013560000002bf90000001fd00000240b0000023740000006ad3e38b75f600000007a0019b03cd000003e3d00000c7aa, 0x80000000450000000ea0000000130000000820000000610000000a40000001ca05ad7675a00000003200048f460000005bbf00001554e, 0xd500000000a3000000a8f000001fa20000004c80000001fe000000857000000c2609b48a9de00000003d0000b8daf00000218300000977a, 0x29c0000008e4000002d410000018960000004600000007aa000002a770000020a80cec0a1fe0000000d5000dbecda000007e8300002a60a, 0x1400000002cf00000024600000012600000018f00000031200000026100000017d066d4563e00000002b0000cf6d5000004d75000016272],
   [0x4140000000fa00000042900000156e0000000700000000300000000890000002520cecbc43a000000049000ec06700000016eb00001427a, 0x673000001b3c00000364d000000051000000844000001e4b000003b9e00000031c1b8271afe0000000aa0001ba852000002588000008562, 0x1130000000621000000990000005dc0000000ace000000573000000e620000037f00143a7bc600000000f0000f713e000003157000014e76, 0x42e00000076a0000012c3000000dd400000005a0000001110000001f60000000561c882a952000000039001445faa000001ce900000f542, 0x9900000009400000010d0000001910000000b80000000f30000002020000001ae14ec17c9600000001a001e34c78000011dd500002bdce, 0x969a000001d5b000004dbd00000b258000008265000001986000004336000009a6d3bde72b1a0000001900017e8a1600000499a00001e7aa, 0x665700001b69c00002575900000560e00004bd13000172a120001fd7fd00005a9440dddf875a000000088000132f750000022fe00001fa66, 0xecc000001298000001ed90000020f60000003da000000a28000000f5d000000b2e2b330b6a20000000ed00106a70a00000438300001081e, 0x6610000000fa0000004300000013330000005e700000003e0000005a000000122100d5a0c3e00000000500006a33c000004dcf00000eb0e, 0xd530000002cc000000828000002cb5000000f7d0000003480000009640000033f306af1719e00000004500025444c0000008f4000013a8e, 0x5300000004a00000006d0000000a50000000100000000a30000001620000000491ad570f5a000000171000d3054c00001543400002e706],
   [0x2d50000006e00000005c1000000b3b00000053a0000019270000017ec000000f900d885702e0000000fa00023696c00000853c00002488a, 0x5b20000000d60000001c500000087400000002700000013000000016500000007c109f2d13a00000008d0004415b6000001c5000001fc56, 0x12200000010d00000010a00000015200000041c0000003190000002c60000005222b5d5b5f200000017800093ff45000004d0b00001b81a, 0x3c50000000cc0000001380000006c10000005ff00000016e0000001ae000000ab1258b364de0000001300010ef59d000009ed800001aeae, 0x150000000680000000a50000000300000001b90000000670000000e000000039f24bd738ba0000001160008a654400000147f00001282e, 0x3980000001a10000001060000008da0000008a100000032c0000000af0000015bf086c0d5be000000001000310ec800000148b0000035c2, 0x7b0000000380000000bd00000069300000007b00000002a0000000070000006c50495ff2160000000790007c6208000002e2e00002698e, 0x16ecf0000d6a2c0000ecb4500003ba48000000b1d000009e3a00000b00d00000339e05da8140a0000000040003ea0b100000997b000017bfe, 0x4af00000015d000000708000000a4900000056800000007a000000615000000bb20ace2b30e000000033000bac6cd00000b28e00002bb6e, 0x3e60000043900000043b1000002a580000001480000009360000009430000006a63baa94cfa0000000750003679c600000035400000205a, 0x370000000050000001ec0000005ad00000001800000003d0000004a00000000c002c28379e00000006d0000cef5a000006ec7000022932],
   [0x2dd00000046b0000002b6000000a0700000070d0000003eb00000029400000153d1887a805e0000000ee00078bd290000076e5000014682, 0x18c00000002b0000001330000003d2000000b4d0000001320000008ec000001bef1bda7b25600000004500045324d000000b790000020ca, 0x4c3000006592000001d3d0000000020000005550000071ac00000208b004f9027e0000000010000e2d36000001b47000017a42, 0x796000001464000002a7b000001a6000000014d0000005a1000000b3c0000005932044a139600000008b000617211000000982000005e82, 0x7800000012500000077c00000015a0000004e60000004a10000017ba000001f72080feba560000000b8000131af9000000a1700002110e, 0x5de00000023c00000056b0000009ea0000013a800000066f00000003a000001be20f0b4679e0000000160004262fc0000008ba000004306, 0xc6500000000600000257c0000097050000003a2000000000000000b0d000002c4605b7b3182000000009000872f8600000425700000c9f6, 0x5ecbd00000dfcc00005291800017543b00000b10d000000df200000c45c00002c1fb05be2ed4600000000f0007691b600000be4100001dbc2, 0x1628d00002ed960000320c5000023d69000020854000043a27000047ce2000034a5c0d874c6b200000006d0006b2d6d000009c8d00001ef72, 0x30b000000e0000000117900000036f0000001ac000000a9b000000db800000018e0e169d4e200000005c00066d342000005623000016e92, 0x750000005d9000000b8800000030b00000059a000000823000000af40000009ac1f456410600000014e0014c8edb0000085c0000029c12],
   [0xacb0000046d600000417f000002ce500000058100000441c00000431300000134b0491373c200000004c000538c01000016e3b00002f9fa, 0x34290000027ad000004c06000002feb00000052200000029f00000017d0000006080738f250e0000000030004d80e10000056ee00001d652, 0x9a100000038000000029f000000e7f000000a770000003b80000002b9000000fcf281f25e460000000e200066ab6200000086100000aff2, 0x110000000a30000002a200000011100000007800000002b0000000180000001fa01aaef07600000001300012afe900000b4b300001844a, 0x96800000005b0000008e10000013c200000063200000002c000000695000000d0c211fb2cee0000000b8000f2f54600000500100000ef76, 0x40000000e90000002a600000007300000031b0000001640000000410000009d506cf2a6c600000005100056f5db00000a3b0000024376, 0xe3200000025500000019e00000127e000000d4a0000001510000000780000011e0107a35ac6000000007000043baa00000002f0000001aa, 0x500000001000000173f000000385000000003000000008000000b1f0000003ad00245740e0000000040001a3ae1000001c88000013d0a, 0x4bb00000034a00000047f0000009b1000000b010000007b4000000a9500000167f01006ee6a0000000080000a1fb200000208a0000184d6, 0x1bce0000002e200000120f000003c3a000001e9c000000064000000ee100000408c0b0e8c12600000001900008faf200000039b00000185a, 0xb20000001890000025fe000000a1c00000006c0000000fd0000018ba0000005a2003b16e2e00000000300006361600000385d00000ac32],
   [0x93e00000001000000065b000001362000001ac000000024f0000011470000038ca1ff9da6ae00000015800128ab4100000df78000027bc6, 0x121200000026b0000002f800000158e000000926000000adc000000bc70000013340606b683200000002d0001197d3000006b8d00001a8e6, 0x10f80000007b7000000017000001eb6000001ee1000000e6000000005d0000037cf243f32622000000169001737cbc00001562c00002b2fe, 0x3170000004f50000004700000007a300000049c00000074600000067d000000b4a13a61b20e00000007300046ef0e000003953000013176, 0x19e9000000e78000000a31000003def00000088000000055d0000004c40000014001a0ed8a5200000009e000a3ac8600000112100000b84e, 0x3ccf000000060000004a68000010d1d0000028f300000001f00000338a00000b5a10fb8f5e9a00000007a00132ee0c00000e7ac00001ed1e, 0xf9c0000001ed00000035600000181e0000007830000000bf0000000c6000000d1f2a110018a0000000d500213202600000aca1000022b8a, 0x22b93d000c381b2000ddda2f00024f6d3000008e830000356ac00003d0470000093f1054405ebe00000000400012f3510000012ff0000029ca, 0x2800000002b00000020200000024200000003c0000000180000002dd00000050401303487a00000000e00010bc19000002853000006a32, 0xe7672000158cdf0006b5bba0004c44b800000590e0000084c300002958400001d58403050d9a20000000010006231d4000001c5f000025732, 0x8af000000312000000015000000ae500000070500000037d0000006e6000000aa5331d99be60000001a1000c029f500000b57a00001d97e],
   [0x571000000d0000000079b0000005f10000005ff000000ac80000006770000008a91aae102920000000ef000eb7da6000002688000019072, 0x2d00000006f2000000d57000000a180000005e30000003600000003530000009e522292c9a60000000800022e30250000129af000027626, 0x2f500000116a0000010e900000062f0000000a400000011e0000001c10000000ae35c192fe200000003f0014f0e360000005fa000008c12, 0x1b10000001460000003d90000007e500000002800000005e00000020f00000017c0bf2f15860000000c9000fa6da400001523f00002f3f2, 0xeab00000062b000001066000000ed300000008400000094b00000083800000021a407cce02600000010f0020d30aa0000078bb000019b16, 0x39a0000001d900000003a0000006be000000fbd00000074200000006e000001da723118d032000000106000a16bb8000002b160000123ba, 0x117a600004c04f0000abf20000011b5700000188b0000065cc00000e59500000148400ebf5a1a0000000010000b197d00000296a00000f03e, 0x22e00000005900000008700000070a0000001d60000000cf00000010e000000562147e8efea00000012d000d50d0500000d70800002b816, 0xea000000aaa000000ab30000007a0000000f8a00000067b000000690000000e4013cb2fa6600000005d0006b743f00000812f000011532, 0x1540000003930000007620000002d60000002c0000001e390000048d00000000ff17a5905e600000015100069485d00000df53000027ab6, 0x75fd000016ad0000013e69000009def00000991300001a70e0000168a300000cc19020160d5600000000d0000cfe700000045fc00001d8c2],
   [0x5e600000000e0000001c5000001796000001ac20000002e6000000a51000006c4810cdf3b160000000da000bc834700000ce2a00001e68e, 0x6c900000162e000001fc30000007b2000000315000000a44000000eb30000003a82981af35a0000000d3001f9b9f200000603e0000208ce, 0x4daf000016dc400001d96d000005f1c0000007970000018c8000001f8d0000002ca01a53f1ee0000000010001080840000057dd000011f7e, 0x5970000012580000026bd0000007ed0000004070000008880000010850000007bf082ccfa8e0000000390003c7d8600000151800000ee9e, 0xe7a00000006a000000cd50000031f600000032d0000000150000002ce000000af7145b1220a0000000e50015280bf00000055d00002a57a, 0x7a6000000b6b0000009520000005ba0000008c4000001f7f000001dac0000000ee1343b7eaa0000000a4000590d79000003750000025a0a, 0x2bb00000060000000063f0000001090000002ef00000019e00000011b000000343335bb442e00000009200121f3d500000021d000009a52, 0x11900000043000000116d00000001d00000013d00000015200000043f0000004c50d2a24a46000000051001774a5c000008ca100002dcaa, 0x1450000000190000000b600000016d00000124e000000180000000a4100000148e3e805fd0e00000003a0034b0a7d000004ec900002cd72, 0x1f9e000000ecc000001b410000026c20000003e100000005400000014200000045b02ea1898e00000000200022a83000000ed99000022086, 0x741000000506000000071000000b1d0000005e600000042b00000007a00000090a0f7be175600000000a000d0c5ce000007f7600002123a],
   [0x6bf7000000fd5000000000000016eb30000050bf000000bd7000000000000011241146b049ea000000008001a7413600000d4660000224c2, 0x2d6a0000000bd0000000ec000004306000000a8600000015a0000001b90000010b62ed01d7160000001fb000c3b9e900000d0c200002e5f2, 0x45300000001f0000000240000004d50000004860000000020000000070000004fc3f4b106260000001d1001bcb74600000abfa00002713a, 0x19860000079250000085c000000292f00000023a00000023900000025800000018a11c75cc6a0000000090004faddc000002069000004512, 0xca0000002690000015a000000030800000006d000000a89000006c2800000209505e46688600000006e000af6c5400000ff7a0000247c2, 0x5320000002070000002d00000005a4000000a8c0000000140000000ae000000ed205887f0e600000000e00012dba3000000120000004c1a, 0x371000000057000000cbc0000025f100000000700000010f0000009d8000000351067df40de00000000f000b2a01a00000132300001381e, 0xa7f2d0004234de0008c70f30000d94e0000006bb5000027dde0000544310000071a200fc73c3e000000001000030e1a0000009c5000001db2, 0x840000000e90000011a60000007f00000000690000001a400000238100000002d0288813660000000550001dcad500000270e0000183c2, 0x38f7000000e4200000002f000006ebf00000111300000043c000000004000002139211418c16000000057000a2b91d00000003e000004f5e, 0xee0000000240000003b90000009f200000009500000006300000050200000071306c54524a00000003e000a8104800000470d000014be2],
   [0xa9b00000003c00000013d000001ec3000001ab800000022700000041c000004c6e170742e060000000c30003126e90000063cb00000d79a, 0x135e0000009930000002fa00000445c000001e53000001154000000c350000069d306217afca000000062000447c22000006e8200002dc5a, 0x8f3000001c300000019a5000000274000000e680000037430000032ba0000008513e798cb9e0000001ca0020a3c8800000e57100002b596, 0x776d6000008ef100004320700008cdce000009022000000ba300000502500000aa0613b8fcbe60000000250003d482e00000098f000003f3a, 0x750000002bf000002004000000ec90000000470000000f3000000b860000006b10564c7f3e000000079000325377000008f8d000017726, 0x8ac0000010bd0000016f4000000fcc0000009cc000001b93000002a120000010400aaae88f600000007500013e5da00000dc1f00001f1a6, 0x1210000003220000003690000001e70000000600000000a10000000900000000a000d518e1600000000200004a0fe00000068f0000070c2, 0x4000000013b00000072a0000000710000000110000001010000006620000002590334d33b200000000900042d25500000810b0000110d6, 0x1720000006a80000012db00000065e0000000440000002df00000070800000001517465c77200000009400101e982000001e9f00001288e, 0x2f10000002d10000009100000009d70000002f200000020800000073300000095c00efdd5ae0000000020000cdcbb000001de8000013866, 0x21c0000010d00000026d70000012920000001a6000000648000000f030000009301aa65a0a200000008200208cd1f000010bbc00002cb92]],
  [[0x200000000000000000000000000000000014400000000300000000200000001200000000000000000200000000e0000000a2, 0x38c9000003de8000c08401000cd0b9f000000003000000005000001f22000001c0b000000036000000000000000002000001f7d000004da6, 0x10dc000000a310000026be000009990000000eea00000090300000223e0000087da02353eb7600000002d0001a633200000b46500001a366, 0x3b4c00000a24300000d6ce00000670000000528f000014ff800001e26f0000086f123c7159a2000000148000c20fae00000648300001ba9a, 0x3c0000001b2f0000028460000000080000004310000002600000000c700000072325c1cf05e000000015001157e4b000003f2d000008112, 0x6300000001300000014200000028f0000000110000000580000001b500000000b013930dd600000000a0001f261b0000033ba000021a4a, 0x6a00000002d70000001b60000008a800000042c00000042700000042600000044a0f4e7f4fa000000016000aa32cb000005292000016eba, 0x2120000000400000001350000004d00000003e200000021f0000002ac0000006f01f48cd9be00000017700040eded000010106000023eb6, 0x17b00000008e0000000c90000001a70000003350000000560000000a700000044900c73876e000000002000012253000000a1f000002f16, 0x108a00000037b000001a8b000010fec0000000080000000650000005c400000012b04044ac32000000001000617169000002c240000093de, 0x1cf00000001a0000001960000009d50000000e40000000240000001ad00000052a007799bfe000000009000051058000018a2f0000330d2],
   [0x170000032ee0000017130000000000000000200000043e7000001ec60006cc5a600000000800001985a0000080e80000133fe, 0x121500000019e000000140000002e2b0000013680000001b30000001690000031940083e282e000000001000064a5a000004b7d000012672, 0x13aa0000000970000011d500000364600000000900000001500000003e000000025191e47ba6000000040001fdc3b5000006f9f000029b06, 0xd190000007ec0000001ed000000ed700000017b00000006d00000012c0000001e106528a9f200000000a0001a7b18000000b9300000503a, 0xb0000001b1000000ee60000004b90000000080000000db0000007660000001d506d809a3e00000005e00070c083000003bdf0000115e2, 0x365000000071000000474000000a3b0000007c40000000080000007b10000016d817b493f76000000021001a1308500000d22100001d0fe, 0x1f00000002600000001b0000000370000003880000000000000003350000006340d38ee00e00000002e000632f4200000045000000c7aa, 0x3b00000009fd000001f2000000043a000000e900000021bb0000066e00000016ea026ee9a0200000001c000037101000001555000011cc2, 0x378100000d7b000001e3b5000000e4b00000129700000484000000a2070000004c9184ab7f16000000087001a9051200000483900002302e, 0x1300c5000467abd0006196ea0002d611900006f3e000019da6200023c9cf000109ea2054f489ea00000001500049f831000008bbe00002aa72, 0xe400000004400000005d00000013400000005700000008e00000008700000001f3a37aa7a60000001d10002b6e64000002ef900001d572],
   [0x242e0000155d9000017a6a00000800b0000030f800001cecd00002004e00000ad690cecbc43a0000000af000546c1a0000001b1000014eca, 0x6d00000012e00000022f00000004d0000002b00000001010000000620000005ec1c8f5506e00000002c00035c3d10000006ed000000ed2, 0xb00000005a000000fe100000024c00000000a00000005b00000105e0000002d50143a7bc60000000250006c995600000a3ce00002d626, 0x13d00000048100000046c0000003bb0000005ee00000124c0000012010000010283df214fe20000002420009b78830000135be00002bc36, 0x8940000004c50000005f40000006720000001a100000001d00000001b0000001fd3bbba4892000000091002ac989700000542600002171a, 0x116b00000009400000036e000001a45000003015000000037000000bd600000498505126e66e00000002d0000c6fcd00000ec2800001e7aa, 0x5240000007d5000000b7a0000001660000006d30000008a4000000cb500000037b2999e960e0000001a1000db7651000011ee20000256aa, 0x38b0000000c800000015900000042f00000017600000002600000000200000021e05acaaa1e00000000f0002e6162000006c9000001081e, 0x11790000005360000006e5000002fb50000001de00000008b0000000b600000051c1687f4a8a0000000270014f883d000004717000014132, 0x390000009a900000153a0000004d50000000d000000014000000036f00000029e1b66769e600000003f001c898350000035d300001ee46, 0x1b87900018d771000240ce60000ad3a30000027cb00002f62d00004456c00001356b0e0e15716000000016000cdafa9000005e3b000024156],
   [0x11b20000003870000004b10000052ea00000122d00000026a0000006120000055bd0e0c9cb1e000000007000d293da00000499400000c5d6, 0x84500000176a000004ce300000004700000006700000028c0000008b500000020205a027a2600000000d0007960d0000001a3300001f822, 0x48400000002d0000001e30000007400000005d10000000720000002240000009432b01910360000001a800089ce0a0000084b800002276e, 0x21800000001000000006100000032400000040b0000001dd0000002f40000007292f0a770fa0000001220001e60f700000564200000e142, 0x4100000006c00000012900000005f0000000090000000ac00000020f0000000c00222975660000000080001f8eda00000773900001282e, 0x7180000000a40000009750000013c40000004c7000000059000000630000000d4b02ceaf1ea000000001000310ec800000213600001e3d2, 0x1030000001de0000002510000000c300000028f00000003b00000014a0000004712945f82c600000007a0007c620700000166f00000449e, 0x1477000000887000009d06000010b4f0000000c70000000bb000000a28000000b5501f3806ae0000000030003ea0b20000063d8000017bfe, 0x84000000013b00000002d0000010b800000012f000000030000000002000000265206a8192a0000000fd00158e99b000008d1500001dec6, 0x9b900000041400000013c000000ffb000001fe00000008c3000000ac10000035120489c013200000002200005979800000035400001232a, 0x94a0000005e90000007840000015ac00000090500000032c00000011f0000016f508478a6da00000006e0000cef5900000499e000022932],
   [0xad000000b2a00000131d0000007720000001ad000000836000000d9100000040f084d55ec200000006a0010dee3b000013ab600002ce1e, 0x65900000102800000109f0000004a400000040a00000010800000006d00000055a146b9042e00000001600032fef5000000a620000020ca, 0x2700000001c00000015d00000032500000002600000004d0000005940000001a002cc1166e00000006d00044f5b900000a254000028856, 0x5100000006100000007000000009f0000001f500000040f0000004880000004d1374ec39f20000001e900114e8990000068010000276a6, 0x661000000e1c000000c6d0000005d50000002100000001fd00000012c00000025411eed4c76000000022000dbbb6400000ba7100002110e, 0x2000000000c0000000270000000320000000720000000000000000550000000b00503c228a0000000150004262fb000004bc0000025b36, 0x9910000001ae00000003a000000c2700000068f000000144000000006000000847112719486000000009000872f8600000444c00000c9f6, 0x32100000210d00000749e000003aa700000013e00000054500000115c00000024f05be2ed460000000100007691b5000007eea00001dbc2, 0x680000000270000000280000000960000013740000001a900000010f0000020360d874c6b200000006d0006b2d6d00000adbe00001ef72, 0x7ed0000017980000020a7000000554000000937000000bfc00000102d0000005d92a43d7ea60000000d5000b2fa500000055e000000b726, 0x670000006c800000199700000093e0000001020000001d900000065e00000017a0f9fb5ae200000005600103190e000006d110000147de],
   [0x8e50000000210000001e70000013e70000008750000000170000001d30000012e71e22ace9a00000018c00037755e00000d2f8000029276, 0x68050000000960000000590000080a9000006e490000000da00000009d000008843382be155200000016500060d7c800000235500001285a, 0x1ba700000550c00000b167000001955000000d4f0000028aa0000054bf000000c5b086d4da8a000000039000221a1c00000430700000aff2, 0x2f35000001c600000025a500000c3af0000008ea00000054d0000006e60000024fe0f026742600000004900128d729000008406000019ca2, 0x12f0000004c00000007cf00000019e00000069e000000f6f0000018da0000000340bbbc70920000000550000c80df00000002f00000ef76, 0xb400000000000000009f00000026600000049300000000200000040c000000f9b146d7f4520000000920017d95ce000009a11000024042, 0x36d9180001cf28900046031670050b03d600012228a0000983c200017148b0001aac4c01d21962200000000200002da550000004ce000000efa, 0x3f900000030b00000c55e00001051f00000002d0000000280000004cb00000078701471147e0000000040001a3ae10000006b100000233a, 0x154000000113000000d1e00000187e0000000290000000280000002130000002e3001c7e19a00000000400003615d0000066de0000293a2, 0xd9d0000015b60000014bb00000067900000043a0000003d10000003580000003680215893820000000050000e16bd000002d1800000db2a, 0x5100000000e30000001070000011d20000006a90000001560000000d600000174312b23dc8e0000000b1000c45043000003860000015532],
   [0x16af0000001ec0000002e7000003609000000f180000000e60000000cc00000252a1ba1cb0a20000000c200094fbcf00000184c00000dce2, 0x300000001be0000005ab00000029000000003e00000013800000040f00000023412d7c6c760000000ca000374ffc00000664a000011982, 0x6f42c0001576ab000328e4e00003d64d000119ada000362db90007f97ec0000988e708013f67200000006a000269259000002493000023286, 0xab2000002793000002c6e0000003240000000f000000056b0000006520000000550ffee9956000000015000ffbba80000125980000309fa, 0x6ad000000b70000000af700000006e0000006f20000009c90000009840000000ec425defd7e00000016b0010a7631000001124000013d0a, 0x63e0000002ef0000002a0000000df400000034f0000001aa00000019f00000075300557a4ce00000000200004ac39000008c0c00001c4a6, 0xc34180001ce84f0002aabea00000810700001e8da000047acf000069c1a000000b7b0cdf12a760000000270002015aa000000c8c000003dba, 0x6fb0000011d400000b331000001b5f0000001130000000600000000bf000000ce501c1574ea00000000300012f3520000008dc0000029ca, 0x1900000000120000008cb000001eea00000003c0000000180000002b500000051401303487a00000000e00010bc19000001e78000006a32, 0x1d60000000cb000000218000000c4c00000052f0000003c2000000fd3000001f4b090f28ce600000005100060f841000003cb8000009de2, 0x511000000047000000620000001ab70000002e60000000460000003ff000000f7801ec9035a00000001b000283c5d0000096dd00002d58a],
   [0x7e00000006900000005a00000033a00000031a0000002750000001fc0000014740944ed26600000009c000a8bfa20000078cc000020902, 0x41d0000005ed0000008ae000000a3f0000002e80000004f40000007270000007ba00e834bb600000000400001117a00000040a00000702a, 0x160000000370000001340000000340000000540000001400000008650000004ce09918238e00000004900111b18c0000086d4000023102, 0x90000002230000002ac0000001610000002b00000000050000000570000003e62fdba35d60000000150010a92f3000002605000005e12, 0x244000000467000001ab2000000b7e0000000580000003350000016f00000002f908065db8600000003200097cd1d000005ed000000da82, 0x9700000001400000001200000021b0000000920000000170000000010000002000636a2f72000000014000107f4d000000aac00000206a, 0xf300000000500000067200000182d0000000e20000000070000004d3000001608004ea735e00000000a00008e37c00000fa6700001ffba, 0x3b22000016df900001be48000007960000000910000002ec30000037aa0000011ea2ba7674be00000007a000e993770000002470000078d6, 0xe75000000eb8000003b6500000481f000000c49000000c400000030fb000003dbd0a4ee3f72000000022000d2abbd000008d1a000011b26, 0x3595430008c50a80014cc3c900014bcfe00001b6000000474650000a8fe200000a14f02af1045200000000300011727d000000bc1000004686, 0xe400000002f0000000f90000009c8000000116000000034000000577000000d2800ab204720000000030000ac6390000036b4000007cae],
   [0x30400000016600000011f000000a000000001cc0000001400000000f100000062e15dd252c60000000c600065db730000003e600000fe5a, 0xd30000000080000000980000002a100000026a00000005900000010300000077415b2b019e0000000150008a45a900000137d0000039de, 0x28600000001c000000b710000023fc00000015600000001b00000040900000127e008c6a5fa00000000900000b2f90000057e000000ce1e, 0x622c00001309b00003cd5400000371d0000012c8000006635000014f2c000004a9b119550c8a000000086000c59d0100000313d000010ac6, 0x8290000000b70000009e600000196f000001018000000021000000f7300000313216c1f6ec20000000fd0017ff39600000fd4000002f81a, 0x3ce2b2000cbb07f000be857e0003b6d6700011af9a0003a6f2d00036ab1a00010d01f031674ae600000000a0001e8acf00000737300001e1be, 0xcb00000003b0000000e20000001650000000b500000006600000001700000011f01c96ab2600000000400016e82a00000893100001bff6, 0xa1bc0001936ba00027d3ef0000566760000007bc00001882c0000269d700000502e043efbbc20000000040003b983500000cd2300001dabe, 0x7a4000000aaf000000902000000cfa000000835000000886000000551000000dfd0d7fe7bce00000007900093b09d00000a05c00002cd72, 0xed0000000330000000440000001290000001af00000003900000005800000020902ea1898e00000000100022a82f000007d6a000022086, 0x483000001bb20000022d1000000a6c0000002890000000320000000280000003af2e73a4602000000009000d0c5cd0000009a2000003aea],
   [0x510000000a20000000a900000019d00000003300000005e00000005f00000010b0aac7a7ce0000000890000505db0000059f700000dfba, 0xdc0000002830000006b20000001c200000064900000045c00000051b000001491065ca06ea00000006d0002a0d9a000012eac00002ff22, 0x3300000008800000008100000002400000067c0000001e60000000f700000082e41711fd360000000da0022d5b070000035310000183ae, 0x30200000001d0000001d900000064a0000000d80000000c90000000d8000000174002ccbb420000000010000117170000024a8000026da2, 0x1748000002d47000002c50000000c6e00000107f000001de2000001ceb0000009b111ad3399200000006d000af6c53000003ce40000247c2, 0x1105000000c96000000aa30000011eb000000d380000004790000001ec00000106601d82a5a200000000e00012dba300000971300002acea, 0x294fe000014f710000008c900002f62000000048400000005f00000020300000055a3a6d947ce00000000f000b2a01a000000f8a0000022ae, 0x250000000d4000000fd70000001f400000002800000006e00000098b000000682001c0cdce000000001000030e1a000006d02000010b42, 0x2530000002860000005b10000004130000001870000001ce00000041f0000002810341cab3a00000001a0003befe100000636200002989e, 0xef90000003f90000006bc000001445000000e800000007090000004ee000000e840219914be00000000b000187f76000013d3900002ca4e, 0x327000001af3000001cb60000000560000001060000006c90000005e200000022a3cef6e49a0000000b70018bd2560000039b100000e652],
   [0x333000000137000000564000001741000000388000000083000000315000001918096379fee00000004d000be3dda0000006b9000014222, 0x2690000010fe0000023370000004be0000007020000001490000001f90000010f21b7aefe360000000200011b8ba1000005cc100000bb86, 0x26687000068ecb0001c59400000ea65100000625c000011b9a00004c1170000261ca0097ad1260000000010000f589100000e8f200002b596, 0x20c00000005b00000006c00000022e0000001c100000007000000007d0000001c90692feea20000000260003d482d00000c73d00002390a, 0x101200000001a000000bc10000017120000012be000000481000000807000001acc308b0792e0000000150016118ce00000123500000a1c6, 0x4b5000000153000000c7600000196100000081a00000077f0000014d6000001fe40dcce8bc20000000d500101cb6f00000a7ed00002ccd2, 0x30600000052200000069b0000003c400000047600000032c0000005750000005483d265e5c600000020e0003ead5800000e816000023afe, 0x9cc0000000b5000000134000000d7600000077200000004200000000f000000ada30b5aee2a000000082001ad2dc8000007a120000117d2, 0x71aac0000f60410002419ae000025804000226cc60004af10d000b003f00000ad6a802a6fce16000000019000068dc200000443a00001288e, 0x367b000009f88000015d6500000010a000000fc8000002eef0000066ec0000000fd194c5895a0000000730021544a10000102ee000030136, 0x42600000002900000006600000044e000000c44000000075000000128000000cbe419e81f9200000009a000bd8ac9000001d36000004f82]],
  [[0x26000000003000000002000000000000000024000000003000000002000000012000000000000000002000000003000000012, 0x100000000600000d14d0000013df0000000010000000040000083a9000002b7f000000012000000000000000002000001446000004da6, 0x2fc0000001c4100000880000001a1880000003020000001c7000000894000001a4c069fbc262000000034000653df200000208a0000093de, 0xae87c0002aba7b000bca6760000a99c50000691db00019a4ee00071319b000063c22007799bfe00000000600008d4d6000009670000021e6e, 0x398000001d7f000002598000000e550000000f1000001079000001556000000c730f6ca39fe0000000460001c2ad7000001427000008112, 0xda00000047000000198f000000c020000001750000006df0000027dc00000137f0b02b7c860000000c900026eef700000131100001d8fe, 0x454a0000370ef00004f39e00000f0eb00000252f00001210e0000198d9000003618047bb8d5a000000013000367a6d0000047a200001d8fe, 0x991100001fd0400002c26900000299e00000a0c70000231ce000030e1b000003c080036a74720000000020000189db000007e1d000023eb6, 0x4fb0000002ca0000000730000006a900000039c0000001a30000000210000004e200426827a00000000200001225300000393500001a7c6, 0xb150000019e60000023a5000000bdd000000a880000009b10000009480000010be2426a0dc200000000100061716900000052500000106e, 0xda00000007b00000095000000243800000017d0000000da00000106f000003f6d007799bfe00000000a000051057000001f27000005ac2],
   [0x100000263200000114d0000000000000000070000098ca0000045350000c15f6000000001000036b9300000283f00001a1aa, 0x80000003e20000006830000001aa000001024000000d4f000000c80000001a1223a13540e000000134000fb818600000515e00001bc9a, 0x84a00000018f000000002000000e3200000042000000010a0000002d900000084425ed7c65e0000001640006578c5000008a9800001b3b2, 0x1f6d0000005ae0000003c3000003657000004ff1000000ab6000000395000008d3d00325805e00000000200002000a000005bcd00002d20a, 0x2060000003970000002a00000001b00000004050000002e000000011500000041108cc9eae200000002e0001e076a0000051fe00000ffc6, 0x38ad000000dc60000008ab00000a523000000c5c0000002ef0000001b60000024160745e9c9600000001a0009f5bf00000061d200002b1a2, 0x13a900000002000000032600000173b000004af300000000f000000c8c0000058cd3ad4a18b600000013c001fe3f0e00000696600001e94a, 0x1a20000000ab00000009a00000024a0000002f200000016500000015a00000040229bd663ee000000067001b7fa9d000006080000014256, 0x16c0000000890000000a80000003160000001e300000005600000000b000000477092a752a60000000250000c25220000009fb000003e3e, 0x1810000000a20000001b50000011b9000000138000000095000000238000000e16054f489ea0000000520003805b80000027a500000c3a2, 0xb2f000000159000001342000002fe70000009820000001b600000125f00000293605901df920000000010004a8940000002e2300000bb86],
   [0x1e1c000005b20000005921000008c80000000370000000a66000000a2b00000100a1186ee7be000000065000c3eadb00000596e00000d342, 0x1800000001a00000006300000008200000005700000017000000048d0000000ba00493b3ea000000002000014adc000004235000008562, 0x8c40000000000000012530000035ae0000007d2000000000000001059000002fe401a020cda00000001a000235e5b0000059c700002bd7a, 0x2f30000010a4000000f4d00000008500000007500000033e0000003070000000083bd7483fe0000001300024628e90000043ad00002237e, 0x3fe0000005dc0000009850000007820000000100000000900000000bf00000003e0f917de8e000000010000d1903d000005e3700002171a, 0x2dc000001b290000021d60000001a50000003c90000007000000006f700000043b02af679fe000000009000146a1f00000067400000f43e, 0x81f7b0000559450001629a40001ff6e30001483850000d851700038012a00050bbdb0250a831a0000000200001444c90000057540000256aa, 0x630000001900000001bd00000004000000008200000014900000016600000000c3311ffb0e0000000c90017ee44b000005d2100001178a, 0xf69000000a8200000096700000288b00000074f0000004a400000039900000136107f2ea83a00000002d0009e544400000a91600002b362, 0xa650000000ac000000005000000be900000192d00000019c000000009000001cdb022f3774200000000500017d350000006eee00001ee46, 0x5e900000030e0000003190000007c50000004c40000002590000002580000006562a2a40542000000016000cdafa9000001e15000004026],
   [0x1060000004450000006a20000002ca00000016800000030100000047400000072808dd8698600000006d0003da910000003a4f00000c5d6, 0x6500000001600000003e00000019300000000700000001f00000007c00000003910e076e7200000007b00016326d000001a360000073fe, 0x11520d0000a1d5e00021186100065240100010a78200009bd890001fe93400061385e034c5eb0e000000031000455097000008163000022e12, 0x9fea00005b42c00007867f00001c3f600000722300001194900001a63400000d10901c3636f20000000050000cc643000003fe900000e142, 0xd750000008720000009ab000002b3b0000005a10000003fe0000005770000011c902bec293a0000000150001153fc00000534500000ca82, 0x270000006f500000184000000051300000029d0000002da0000006030000008bb11467de56000000032000cb138e00000336300000a756, 0x20be0000013c800000864700000b2e40000003c50000000b80000002f40000011b901960afe200000000200029a21a0000128e700002698e, 0x182e0000005a1000000d930000020c00000019480000005e3000000e3100000223e34ae8b45a0000000ed0010da9f70000025cf00000dd02, 0x26a0000000600000003eb0000009380000001a800000007800000035b00000067e12da819d6000000123000817bbe000004556000026e4a, 0x29d300000024e00000070c0000035db000001cfd0000002a80000003b20000024d911b1fa8fa0000000920003ad3b9000006cdf00001e986, 0x20a0000000f900000000e0000003320000002a20000001a100000009a00000040c29c2849020000000850022e8c8b0000059cd0000208ce],
   [0x24c0000001f80000005e700000138a000000a2200000005e000000b9900000521a084d55ec20000000160010de4c10000053e5000022bae, 0x2fdf6000072e060000aa059000060fde00001937600003e00000005b6e50000336f401c1746ce00000000a0000a523f00000166700001271a, 0x50000002010000004c600000015b00000009700000025e00000052100000001d192c9c9de0000000f80016bc8aa000007971000027ab6, 0x1bf0000001650000002760000002730000000770000000aa00000007b000000081020160d5600000000d0000a5c7d00000663e00001a506, 0x1680000001c600000034f00000040e0000009070000007c2000000a81000000bb723ea927820000001cf00004620200000e78700002ef32, 0x2440000000ba0000002030000002720000002e10000000b100000025a00000031d155c5b6a200000002600085721e000002ff400000b5ba, 0x7900000010c0000003970000000a30000000ea00000003f0000000220000003c00f80a86be000000064000e4b6c60000044490000123ba, 0x5e500000001000000058800000107b00000056e00000000b00000051d000000f2e004ea735e0000000020000302de00000140d00001198e, 0xfc9a000064a050000ecb6000001709f00000265900000f96a000024b5b000003b5e080196c1e0000000160008b2e9c00000a43500001dc66, 0x139a000000a9c000001f110000022b0000001465000000777000001b180000023bb28a3e2ca20000001330008d96da0000055dd000014356, 0x20000000260000000530000000140000000260000000cc0000001db0000000b01b95362f200000004c000430eb100000003800000246e],
   [0x2ca00000094700000048a0000006d400000021900000089f00000063e00000072917519f54a000000122000c0f4f10000108530000227ba, 0x36d000000d86000000e290000006570000001ad0000004470000006e00000002152f10f2cbe000000099002d238690000122d300002f3ca, 0x1420000000e700000000000000017400000014d00000007e00000006a00000017502634f92a000000016000057fb1000003fb000002c322, 0x5a00000005200000006300000008800000012400000017d00000013c0000000bc06b3de10600000003d00000e1e6000004c2d0000286de, 0x3400000013850000013a40000000030000007000000018b50000017920000003a0372eb04ca0000001c4000826e0d00000eaf900001e336, 0x1ce0000009bb000000c680000003800000002b40000001e10000000380000004a804948498200000000e00041917f000002604000024042, 0x107c00000041e900000000100001592e00001084800000420b0000000010000159e0009b5dcb600000000100002da560000037190000086ca, 0x1a960000010bd0000021fc000008d8a0000000080000001590000006f20000001630b7f9b86e0000000040001a3ae10000001220000003ea, 0x2f00000000800000048e00000256b00000001600000000100000033f00000118200097f5de00000000200006c0880000175cd000032cd6, 0x40f00000011f0000003e60000003db00000085c0000002740000008230000007ea455737b720000002480001baa4a00000d68800002690a, 0xfbc00000002e0000000270000014f40000025ed00000005300000004200000326f118bc2dba00000002b00082333a000002fb400000dea2],
   [0x870000001a100000016c0000001370000000210000000490000000480000000531727277ee00000015700077692a00000e4db00002a6f6, 0x3370000003b80000001bb0000003f50000001790000001d80000000ef0000001d1066f820c200000001a0002b3096000005561000011982, 0x14000000000900000013900000039c0000003dd00000000b000000436000000b3d08013f67200000006a00026925900000e015000023286, 0xb00000016d0000001d000000000900000006d0000000b700000013a00000009b2ffcbcc02000000129001facdd300000a71200002366e, 0x2580000001f900000024000000020e00000017b00000000500000002600000022730520b5fa0000000200009eafca00000112400000233a, 0x1dc000001d5f000023c6e0000094850000000700000009ab00000bd720000034f3001c7e19a00000000100004ac3a00000a1b700001c4a6, 0x955000000a9400000089b000000fa7000000f8900000114c000000dd9000001a17044a5b8d20000000280002015a9000004a46000022b8a, 0xbf0000000361000000148000000fce0000008ee000000081000000195000000cde01c1574ea00000000400012f351000004ab700001781a, 0xa11f000000002000007b1c000015ded000002b0f0000000000000020e8000005d8520158a4de0000000680023b02be00001485a00002a566, 0xea3000002ea80000032a100000139c000000a80000001c43000001ef40000009e939c972fa200000012f002ac7af5000000ee400002c322, 0x750000000550000000760000000a30000000700000000e30000000c200000003806b3de106000000015000057fb20000011130000053fa],
   [0x9100000007000000001a0000001630000000d00000000810000000330000001f8097f574b6000000019000a3ae5e00000e0cd000022bae, 0x33ada60000a67d400035c5bd0004bbcbc000108c6c0000351160001133250001840c805445d46a0000000100004f2369000010efa00002d3aa, 0x24e90000005170000001f2000002d1100000369d0000004f70000000660000040f73dbbd3a0e0000000a900175a090000005fd900000c7fe, 0x75f0000003ac000000173000001bf90000008ca00000056900000055c0000020bc05afd9f0e00000005600044028a00000841a00002816a, 0x129c9000019ff500001ea9c000025acf000008c4e00000c3fe00000e729000011c0606146665e00000001c0001c1a6e0000032db00000da82, 0x8eb000001fb4900005aa54000009dba00000021a000000519000000dc800000041412a3e8e56000000014000107f4d00000002100000039a, 0x20000000710000055f2000001881000000000000000002000000183000000076004ea735e0000000210000241750000084ce00001d886, 0x90000000ae10000010000000006fb000000067000000780000000b050000004c80d6fc0f56000000086000770bf600000d68300002bc26, 0x35000000a5b000000a7800000003700000000d000000b60000000b5100000001713e8c25f600000001c0002a0e42000000f42000001f76, 0x7d00000001e00000007c000000bed0000000340000000b3000000e5800000002e02af1045200000000300011727d0000003ea0000007d6, 0x4470000004ce000013a6f00001397900000014300000022c000009ff90000047e5000a10f52000000002000038f8300000efed000022f46],
   [0x5600000006430000000320000010400000002bb00000034e00000002b00000084717519f54a0000000320015f649800000a835000015862, 0xd9800000086900000020a000001f2800000001a000002a0b00000553600000052f1d60d8af600000001a00028d40700000003300000066e, 0x5800000000c000001079000002d380000000300000000040000007e7000001856008c6a5fa0000000030003234850000076400000122de, 0x21f0000000e60000001770000004f100000081000000031f0000004e400000131618d0238ca000000014001c5450d00000bd79000020786, 0xa960000001770000006370000010940000000700000000010000000530000000b02c51ad3020000001ed000204ad700000002000002b37a, 0x14d7280001a2beb000140b3e00010906800034636300041dac60003273a3000299e4d13a9a1caa0000000a50000f44a4000010172000021112, 0x42f00000144c000001b29000000b9200000022600000004000000002500000038a2d222ac86000000022000b75f61000000c200000031c6, 0x3900000000700000015a0000003db0000000ca000000002000000349000000cfc043efbbc200000003d0002a7dd3000000a74000008c06, 0x3d200000003400000068700000169c0000002900000001f300000060c000000bd60bf1eb482000000088000a2f4d100000395d000014cfa, 0x40f0000001b800000004f00000092900000005300000053a000000ab30000001a20977eaa2a0000000750001042120000076a1000022e12, 0x30a00000018b00000002200000043000000049400000024100000001c00000065201c3636f200000000e0000cb0c900000a71b00002123a],
   [0x1b3000006e18000006c4b000000be5000000271000004054000003de9000000daf0e73ad4e60000000a200062f6bb0000085bf000010dea, 0x11c0000000540000002450000003740000000c40000001290000002080000001fa17068d2ce0000001350008d7b6700000b3c6000024156, 0x122000003b0400000477f0000029b8000002a1900000d10200000fa970000052820042b5cda00000000200000bacb000004c080000183ae, 0x3bf00000013b00000038c0000008d10000002190000003a60000005d50000001b5211263fba0000001390019a12cd00000f5e500002b362, 0xb03e00000386d000003bdb00000d2ee000002b150000010a6000000bc00000033b3068da65c600000001500035f365000006b3c000014d22, 0x22a50000000a7000000c5800000559500000285a000000025000000c750000062cc1c6b297360000000510016f390300000562a00001463a, 0x91400000028f0000001f8000001462000000b5c00000030300000020e0000019ae0107dd49a0000000050000ae25000000587f00001381e, 0x9d0000000830000001c00000001d100000013000000000d0000001050000003161aa035a8a00000001b0019608610000089d80000186ae, 0x2d3000000416d000006c620000023c6000002be400000aa9b0000128c6000003d4d03b3fd56a00000002e0000b866b000007a2700002989e, 0x1930000000e000000001f0000001d100000082900000045200000006d00000097138b25300a00000013a000a330bd000002a7200000f746, 0x4a7000000cc00000020d300000023900000008400000003f00000005a0000001720708098160000000010005ce4af00000131400000e652],
   [0x3910000002ad00000073e00000155f00000062f0000000d70000007b60000024bb0b53aa47e00000002a000ab3bd90000006bc00000b54e, 0x16fb0000011f9000005f66000007d4d0000003ca00000053400000185b00000175e0f7771d9a0000000310000bfd090000009690000014d6, 0x1000000003e0000008c90000004d000000001800000004500000082c0000001020097ad1260000000150000af55e000003ab100001591a, 0x5ae000000689d000008c6400000a86a000000328000000805000000dc40000003e41d708afde00000000e0013fbee300000673d00000d9e2, 0xc200000013800000050100000037400000163c000000143000001c2d0000052b8129642b760000001120002561b5000002bc000001feda, 0xa500000000690000002d70000010480000002ab0000000a70000001c80000004990e86c3d0a0000000ac000173859000015b1b000030492, 0x1dca000001781000000051000002396000000bfe00000097900000001d000000e5441e7df306000000056002b523f80000022fa00001d5ae, 0x1c00000003000000005100000004a00000003a00000004e00000008900000008e0d5b0d73e0000000070008cb9760000040790000117d2, 0x1ba0000004e9000000a90000000270000000345000000618000000bf900000065317dee3ec60000000fa000d78ad8000004e0900001c1be, 0x2d80000001330000000080000004ce0000003650000000ae0000001240000005f70cc9eaace0000000860001fb13600000a9ad000021e8e, 0x1cb0e00017e4c4000200a310000497ce0000263000001fb6ec0002a8825000061b3601b6d6bae00000001200008ca970000120d100002cb92]]]

/-- Closing step of generator 1. -/
def close1 : Nat := 0x8000000005000000003000000000000000004000000003000000001000000012000000000000000002000000002000000002

/-- Closing step of generator 2. -/
def close2 : Nat := 0x71a300000335c00000335900001e23100000011e0000005b50000005b60000000060000157c6000000000000000002000000002000000002

/-- Closing step of generator 3. -/
def close3 : Nat := 0xacb0000003c30000003c6000000ee90000004430000001750000001760000005df00002bad6000000000000000002000000002000000002

theorem checked : check cert = true := by decide +kernel

theorem closed : closeOk cert 10 close1 close2 close3 = true := by decide +kernel

/-! ## Primes -/

theorem prime2 : Prime 2 :=
  certify 2 1 1 Factored.one rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime3 : Prime 3 :=
  certify 3 2 2 (Factored.next prime2 Factored.one) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime5 : Prime 5 :=
  certify 5 2 3 (Factored.next prime2 (Factored.next prime2 Factored.one)) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime7 : Prime 7 :=
  certify 7 3 3 (Factored.next prime2 (Factored.next prime3 Factored.one)) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime13 : Prime 13 :=
  certify 13 2 4 (Factored.next prime2 (Factored.next prime2 (Factored.next prime3 Factored.one))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime17 : Prime 17 :=
  certify 17 3 5 (Factored.next prime2 (Factored.next prime2 (Factored.next prime2 (Factored.next prime2 Factored.one)))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime53 : Prime 53 :=
  certify 53 2 6 (Factored.next prime2 (Factored.next prime2 (Factored.next prime13 Factored.one))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime103 : Prime 103 :=
  certify 103 5 7 (Factored.next prime2 (Factored.next prime3 (Factored.next prime17 Factored.one))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime1031 : Prime 1031 :=
  certify 1031 14 11 (Factored.next prime2 (Factored.next prime5 (Factored.next prime103 Factored.one))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime2063 : Prime 2063 :=
  certify 2063 5 12 (Factored.next prime2 (Factored.next prime1031 Factored.one)) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime12379 : Prime 12379 :=
  certify 12379 2 14 (Factored.next prime2 (Factored.next prime3 (Factored.next prime2063 Factored.one))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

theorem prime52501 : Prime 52501 :=
  certify 52501 10 16 (Factored.next prime2 (Factored.next prime2 (Factored.next prime3 (Factored.next prime5 (Factored.next prime5 (Factored.next prime5 (Factored.next prime5 (Factored.next prime7 Factored.one)))))))) rfl rfl rfl (by decide +kernel) (by decide +kernel)

/-! ## The statements -/

/-- The prime factors of `D`, each by a Lucas (Pratt) certificate. -/
theorem primes : Prime 53 ∧ Prime 12379 ∧ Prime 52501 :=
  ⟨prime53, prime12379, prime52501⟩

/-- `D` is the product of these primes, they are distinct, `D = 3 mod 4`, and `4n - 1 = D` for
    the order `Z[w]`, `w^2 = w - n`, of the certificate. -/
theorem discriminant :
    (34445223587 : Nat) = 53 * 12379 * 52501 ∧ 53 < 12379 ∧ 12379 < 52501 ∧ 34445223587 % 4 = 3 ∧
    4 * (8611305897 : Int) - 1 * 1 = Int.ofNat 34445223587 := by
  decide

/-- No square of a prime divides `D`: with `discriminant`, `-D` is a fundamental discriminant. -/
theorem squarefree_discriminant (q : Nat) (hq : Prime q) : ¬ Divides (q * q) 34445223587 :=
  have hf : Factored 34445223587 [53, 12379, 52501] := (Factored.next prime53 (Factored.next prime12379 (Factored.next prime52501 Factored.one)))
  have ha : Above 1 [53, 12379, 52501] := ⟨by decide, by decide, by decide, True.intro⟩
  squarefree hq hf ha

/-- The forms `(a, b, c)` of the line have discriminant `-D`, and the lattice `Lat a beta` of the
    statements below, `beta = (b + 1)/2`, is the ideal `Z a + Z (-b + sqrt(-D))/2` of the form. -/
theorem forms :
    ((5 : Int) * 5 - 4 * (9 * 956811767) = -34445223587 ∧ 2 * (3 : Int) - 1 = 5) ∧
    (((-39869) : Int) * (-39869) - 4 * (44003 * 204729) = -34445223587 ∧ 2 * ((-19934) : Int) - 1 = (-39869)) ∧
    (((-54445) : Int) * (-54445) - 4 * (89451 * 104553) = -34445223587 ∧ 2 * ((-27222) : Int) - 1 = (-54445)) := by
  decide

/-- The 11-th power of each of the three ideals is in the principal class. -/
theorem powers_of_generators :
    Sim 1 8611305897 (mulPow 1 8611305897 Whole (Lat 9 3) 11) Whole ∧
    Sim 1 8611305897 (mulPow 1 8611305897 Whole (Lat 44003 (-19934)) 11) Whole ∧
    Sim 1 8611305897 (mulPow 1 8611305897 Whole (Lat 89451 (-27222)) 11) Whole :=
  powers_principal cert checked 10 close1 close2 close3 closed

/-- No product `I1^e1 I2^e2 I3^e3` with exponents below 11, not all zero, is in the principal
    class: the three classes generate a subgroup `(Z/11)^3` of the class group. -/
theorem rank_three (e1 e2 e3 : Nat) (h1 : e1 < 11) (h2 : e2 < 11) (h3 : e3 < 11)
    (hne : e1 = 0 → e2 = 0 → e3 = 0 → False) :
    ¬ Sim 1 8611305897 (mulPow 1 8611305897 (mulPow 1 8611305897 (mulPow 1 8611305897 Whole (Lat 9 3) e1) (Lat 44003 (-19934)) e2) (Lat 89451 (-27222)) e3) Whole :=
  independent cert checked e1 e2 e3 h1 h2 h3 hne

/-! ## Word kernel -/

/-- The discriminant `b^2 - 4ac` of a form on 64-bit words. -/
def discWord (a b c : UInt64) : UInt64 := b * b - 4 * a * c

/-- The three forms have discriminant `-D` on words (arithmetic modulo 2^64). -/
theorem disc_words :
    discWord 9 5 956811767 = 0 - 34445223587 ∧
    discWord 44003 (0 - 39869) 204729 = 0 - 34445223587 ∧
    discWord 89451 (0 - 54445) 104553 = 0 - 34445223587 := by
  decide

end ClassRank
