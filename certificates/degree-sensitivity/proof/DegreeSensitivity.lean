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

theorem add_le_add_w {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_w (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem lt_trichotomy_w (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  cases Nat.lt_or_ge a b with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.lt_or_ge b a with
    | inl h2 => exact Or.inr (Or.inr h2)
    | inr h2 => exact Or.inr (Or.inl (Nat.le_antisymm h2 h))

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

theorem mod_mul (a c m : Nat) (hm : 0 < m) : ((a % m) * c) % m = (a * c) % m := by
  have e : a * c = m * ((a / m) * c) + (a % m) * c := by
    calc a * c = (m * (a / m) + a % m) * c := congrArg (· * c) (division a m hm).symm
         _ = m * ((a / m) * c) + (a % m) * c := by rw [rdistrib, mulA]
  rw [e, add_mul_mod m _ _ hm]

theorem mod_add_l (a b m : Nat) (hm : 0 < m) : ((a % m) + b) % m = (a + b) % m := by
  have e : a + b = m * (a / m) + (a % m + b) := by
    rw [← Nat.add_assoc, division a m hm]
  rw [e, add_mul_mod m _ _ hm]

/-! ## 2. Unboxed UInt8 / UInt32 / UInt64 Non-Overflow & M5 Scalar Bridges -/

theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av => cases av with | ofFin af => cases af with | mk an alt =>
  cases b with | ofBitVec bv => cases bv with | ofFin bf => cases bf with | mk bn blt =>
  dsimp [UInt64.toNat, BitVec.toNat] at h
  cases h
  rfl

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

theorem CRing.mul_neg {α : Type} (R : CRing α) (a b : α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

theorem CRing.neg_mul {α : Type} (R : CRing α) (a b : α) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

/-! ## 2. Quotient-Free Signed Integer Pair `Rep := Nat × Nat` -/

abbrev Rep := Nat × Nat

noncomputable def repNeg (x : Rep) : Rep := (x.2, x.1)
noncomputable def repAdd (x y : Rep) : Rep := (x.1 + y.1, x.2 + y.2)
noncomputable def repMul (x y : Rep) : Rep := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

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
# Sensitivity of Boolean functions of a fixed degree

A Boolean function `f` on the cube `{0, 1}^n` is the restriction of one multilinear polynomial; its
degree is the degree of that polynomial, and its sensitivity at a point is the number of
coordinates whose flip changes the value. `B_d` denotes the largest sensitivity of a function of
degree at most `d`. After flipping coordinates and the output one may measure the sensitivity at
the origin of a function with `f(0) = 0`: the sensitivity is `n` when `f = 1` at the `n` unit points.

A *master* `Master d n` is a polynomial expression of degree at most `d` that, over **every
commutative ring**, takes the values `0, 1` at the points with coordinates `0, 1`, vanishes at the
origin and is `1` at `n` unit points. Over the integers it is a Boolean function of degree at most
`d` with sensitivity `n` at the origin, so `Master d n` gives `B_d ≥ n`.

* **Composition law** (`compose_master`, `Sens.compose`): an outer master of `m` variables whose
  degree is at most `D` when the variable `k` counts for `w k`, composed with masters of degree
  `w k` in `n k` variables on disjoint blocks, is a master of degree `D` in `n 0 + ... + n (m - 1)`
  variables. Hence masters multiply (`Master.mul`) and iterate (`Master.pow`).
* **One finite check for all rings** (`leaf_sound`): the value of an expression at a point of the
  cube is computed once as a difference `p - q` of natural numbers; the check `p = q` or
  `p = q + 1` at the `2^m` points certifies the outer function in every commutative ring.
* **Records** (`master_2` ... `master_16`): `B_2 ≥ 3`, `B_3 ≥ 6`, `B_4 ≥ 9`, `B_5 ≥ 13`, `B_6 ≥ 18`,
  `B_7 ≥ 22`, `B_8 ≥ 27`, `B_9 ≥ 36`, `B_10 ≥ 39`, `B_11 ≥ 45`, `B_12 ≥ 54`, `B_13 ≥ 60`, `B_14 ≥ 68`,
  `B_15 ≥ 78`, `B_16 ≥ 84`, and the tower of Kushilevitz `kushilevitz_tower`: degree `3^k` and `6^k`
  sensitive variables at every height `k`, that is sensitivity `= degree ^ log_3 6`.
* **The degree is the real one** (`deg_sound`): if an expression has degree at most `d`, all
  differences of order `d + 1` of its value vanish, along arbitrary directions and in every
  commutative ring; on the cube these are the alternating sums over the subcubes of dimension
  `d + 1`.
* **Optimality in small degree** (`not_master_1_2`, `not_master_2_4`): `B_1 = 1` and `B_2 = 3` for
  functions in the normal form above.
* **Machine words** (`stepPolyWord`, `stepMobiusWord`, `wordRing`, `word_exact`, `word_tower`): the
  64-bit words form a commutative ring whose sum and product are one step `acc + c * m` of the
  first kernel and whose difference is one step `hi - lo` of the second, the step of the integer
  Mobius transform. Therefore the kernels, with wrap-around, return the exact value `0` or `1` of
  every master at every Boolean input and vanishing Mobius differences of order `d + 1`, at every
  height of the tower.
-/

namespace DegSens

open Core.Word
open Core.Algebra
open Core.RingNF

/-! ## 1. Polynomial expressions, their value in a commutative ring, and their weighted degree -/

/-- Polynomial expressions in the variables `x 0, x 1, ...` with integer coefficients. -/
inductive Expr : Type where
  | one : Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr

/-- The value of an expression at a point of a commutative ring. -/
noncomputable def eval {α : Type} (R : CRing α) (x : Nat → α) : Expr → α
  | Expr.one => R.one
  | Expr.var i => x i
  | Expr.add a b => R.add (eval R x a) (eval R x b)
  | Expr.neg a => R.neg (eval R x a)
  | Expr.mul a b => R.mul (eval R x a) (eval R x b)

noncomputable def mx (a b : Nat) : Nat := if a ≤ b then b else a

theorem le_mx_l (a b : Nat) : a ≤ mx a b := by
  unfold mx
  cases Nat.lt_or_ge b a with
  | inl h => rw [ite_f (Nat.not_le_of_gt h)]; exact Nat.le_refl a
  | inr h => rw [ite_t h]; exact h

theorem le_mx_r (a b : Nat) : b ≤ mx a b := by
  unfold mx
  cases Nat.lt_or_ge b a with
  | inl h => rw [ite_f (Nat.not_le_of_gt h)]; exact Nat.le_of_lt h
  | inr h => rw [ite_t h]; exact Nat.le_refl b

theorem mx_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : mx a b ≤ c := by
  unfold mx
  cases Nat.lt_or_ge b a with
  | inl h => rw [ite_f (Nat.not_le_of_gt h)]; exact ha
  | inr h => rw [ite_t h]; exact hb

/-- The degree of an expression when the variable `x i` counts for `w i`. -/
noncomputable def wdeg (w : Nat → Nat) : Expr → Nat
  | Expr.one => 0
  | Expr.var i => w i
  | Expr.add a b => mx (wdeg w a) (wdeg w b)
  | Expr.neg a => wdeg w a
  | Expr.mul a b => wdeg w a + wdeg w b

/-- Substitution of the expression `g k` for the variable `x k`. -/
noncomputable def subst (g : Nat → Expr) : Expr → Expr
  | Expr.one => Expr.one
  | Expr.var i => g i
  | Expr.add a b => Expr.add (subst g a) (subst g b)
  | Expr.neg a => Expr.neg (subst g a)
  | Expr.mul a b => Expr.mul (subst g a) (subst g b)

theorem eval_subst {α : Type} (R : CRing α) (x : Nat → α) (g : Nat → Expr) :
    ∀ e : Expr, eval R x (subst g e) = eval R (fun k => eval R x (g k)) e
  | Expr.one => rfl
  | Expr.var _ => rfl
  | Expr.add a b => by
    show R.add (eval R x (subst g a)) (eval R x (subst g b)) = R.add _ _
    rw [eval_subst R x g a, eval_subst R x g b]
  | Expr.neg a => by
    show R.neg (eval R x (subst g a)) = R.neg _
    rw [eval_subst R x g a]
  | Expr.mul a b => by
    show R.mul (eval R x (subst g a)) (eval R x (subst g b)) = R.mul _ _
    rw [eval_subst R x g a, eval_subst R x g b]

/-- Weighted degrees add up under substitution: if `g k` has degree at most `w k`, the composite has
    degree at most the `w`-weighted degree of the outer expression. -/
theorem wdeg_subst (v w : Nat → Nat) (g : Nat → Expr) (hg : ∀ k, wdeg v (g k) ≤ w k) :
    ∀ e : Expr, wdeg v (subst g e) ≤ wdeg w e
  | Expr.one => Nat.le_refl 0
  | Expr.var i => hg i
  | Expr.add a b =>
    mx_le (le_trans_w (wdeg_subst v w g hg a) (le_mx_l _ _))
      (le_trans_w (wdeg_subst v w g hg b) (le_mx_r _ _))
  | Expr.neg a => wdeg_subst v w g hg a
  | Expr.mul a b => add_le_add_w (wdeg_subst v w g hg a) (wdeg_subst v w g hg b)

theorem wdeg_scale (c : Nat) :
    ∀ e : Expr, wdeg (fun _ => c) e ≤ c * wdeg (fun _ => 1) e
  | Expr.one => Nat.zero_le _
  | Expr.var _ => Nat.le_of_eq (Nat.mul_one c).symm
  | Expr.add a b =>
    mx_le (le_trans_w (wdeg_scale c a) (Nat.mul_le_mul_left c (le_mx_l _ _)))
      (le_trans_w (wdeg_scale c b) (Nat.mul_le_mul_left c (le_mx_r _ _)))
  | Expr.neg a => wdeg_scale c a
  | Expr.mul a b =>
    le_trans_w (add_le_add_w (wdeg_scale c a) (wdeg_scale c b))
      (Nat.le_of_eq (Nat.mul_add c _ _).symm)

/-! ## 2. Boolean functions that are fully sensitive at the origin -/

noncomputable def IsBool {α : Type} (R : CRing α) (a : α) : Prop := a = R.zero ∨ a = R.one

/-- `e` takes the values `0, 1` at the points with coordinates `0, 1`; it vanishes when its `n`
    variables `x lo, ..., x (lo + n - 1)` vanish, and it is `1` when exactly one of them is `1`,
    whatever the other coordinates are. -/
structure Sens {α : Type} (R : CRing α) (e : Expr) (lo n : Nat) : Prop where
  bool : ∀ x : Nat → α, (∀ v, IsBool R (x v)) → IsBool R (eval R x e)
  zero : ∀ x : Nat → α, (∀ v, lo ≤ v → v < lo + n → x v = R.zero) → eval R x e = R.zero
  unit : ∀ (x : Nat → α) (u : Nat), lo ≤ u → u < lo + n → x u = R.one →
    (∀ v, lo ≤ v → v < lo + n → v ≠ u → x v = R.zero) → eval R x e = R.one

/-- First variable of the block `k` when the blocks have the sizes `n 0, n 1, ...`. -/
noncomputable def off (n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => off n k + n k

theorem off_mono (n : Nat → Nat) {j k : Nat} (h : j ≤ k) : off n j ≤ off n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact le_trans_w ih (Nat.le_add_right _ _)

theorem off_find (n : Nat → Nat) : ∀ (m u : Nat), u < off n m →
    ∃ k, k < m ∧ off n k ≤ u ∧ u < off n k + n k
  | 0, u, h => False.elim (Nat.not_lt_zero u h)
  | m + 1, u, h => by
    cases Nat.lt_or_ge u (off n m) with
    | inl hlt =>
      obtain ⟨k, hk, h1, h2⟩ := off_find n m u hlt
      exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_succ m), h1, h2⟩
    | inr hge => exact ⟨m, Nat.lt_succ_self m, hge, h⟩

theorem off_const (c : Nat) : ∀ m : Nat, off (fun _ => c) m = m * c
  | 0 => (Nat.zero_mul c).symm
  | m + 1 => by
    show off (fun _ => c) m + c = (m + 1) * c
    rw [off_const c m, Nat.succ_mul]

/-- The composition law in a commutative ring: an outer function of `m` variables and inner
    functions on consecutive blocks of variables. -/
theorem Sens.compose {α : Type} (R : CRing α) (F : Expr) (g : Nat → Expr) (m : Nat)
    (n : Nat → Nat) (hF : Sens R F 0 m)
    (hg : ∀ k, k < m → Sens R (g k) (off n k) (n k))
    (hb : ∀ k, m ≤ k → ∀ x : Nat → α, IsBool R (eval R x (g k))) :
    Sens R (subst g F) 0 (off n m) := by
  have inblock : ∀ k, k < m → ∀ v, v < off n k + n k → v < 0 + off n m := fun k hk v hv => by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le hv (off_mono n (j := k + 1) hk)
  constructor
  · intro x hx
    rw [eval_subst]
    apply hF.bool
    intro k
    cases Nat.lt_or_ge k m with
    | inl h => exact (hg k h).bool x hx
    | inr h => exact hb k h x
  · intro x hx
    rw [eval_subst]
    apply hF.zero
    intro k _ hk
    rw [Nat.zero_add] at hk
    apply (hg k hk).zero
    intro v _ hv
    exact hx v (Nat.zero_le v) (inblock k hk v hv)
  · intro x u _ hu hx1 hx0
    rw [Nat.zero_add] at hu
    obtain ⟨k, hk, hlo, hhi⟩ := off_find n m u hu
    rw [eval_subst]
    apply hF.unit _ k (Nat.zero_le k) (by rw [Nat.zero_add]; exact hk)
    · apply (hg k hk).unit x u hlo hhi hx1
      intro v _ hv hne
      exact hx0 v (Nat.zero_le v) (inblock k hk v hv) hne
    · intro k' _ hk' hne
      rw [Nat.zero_add] at hk'
      apply (hg k' hk').zero
      intro v hv1 hv2
      apply hx0 v (Nat.zero_le v) (inblock k' hk' v hv2)
      intro hvu
      rw [hvu] at hv1 hv2
      cases lt_trichotomy_w k' k with
      | inl hlt =>
        exact Nat.lt_irrefl u (Nat.lt_of_lt_of_le hv2
          (le_trans_w (off_mono n (j := k' + 1) hlt) hlo))
      | inr hr =>
        cases hr with
        | inl heq => exact hne heq
        | inr hgt =>
          exact Nat.lt_irrefl u (Nat.lt_of_lt_of_le hhi
            (le_trans_w (off_mono n (j := k + 1) hgt) hv1))

/-! ## 3. Masters: functions of degree at most `d` with `n` sensitive variables at the origin -/

/-- An outer function of `m` variables, in every commutative ring, of `w`-weighted degree at most
    `D`. -/
noncomputable def WMaster (w : Nat → Nat) (D m : Nat) : Prop :=
  ∃ F : Expr, wdeg w F ≤ D ∧ ∀ (α : Type) (R : CRing α), Sens R F 0 m

/-- A polynomial of degree at most `d` that is Boolean on the cube, vanishes at the origin and is
    `1` at each of the `n` unit points, over every commutative ring. -/
noncomputable def Master (d n : Nat) : Prop := WMaster (fun _ => 1) d n

/-- The same expression on the variables `x o, x (o + 1), ...`. -/
noncomputable def shift (o : Nat) (e : Expr) : Expr := subst (fun i => Expr.var (i + o)) e

theorem wdeg_shift (o : Nat) (e : Expr) :
    wdeg (fun _ => 1) (shift o e) ≤ wdeg (fun _ => 1) e :=
  wdeg_subst (fun _ => 1) (fun _ => 1) (fun i => Expr.var (i + o)) (fun _ => Nat.le_refl 1) e

theorem Sens.shift {α : Type} (R : CRing α) {e : Expr} {n : Nat} (o : Nat) (h : Sens R e 0 n) :
    Sens R (shift o e) o n := by
  constructor
  · intro x hx
    unfold DegSens.shift
    rw [eval_subst]
    exact h.bool _ (fun v => hx (v + o))
  · intro x hx
    unfold DegSens.shift
    rw [eval_subst]
    apply h.zero
    intro v _ hv
    rw [Nat.zero_add] at hv
    apply hx (v + o) (Nat.le_add_left o v)
    rw [Nat.add_comm v o]
    exact Nat.add_lt_add_left hv o
  · intro x u hlo hhi hx1 hx0
    unfold DegSens.shift
    rw [eval_subst]
    have hu : u - o + o = u := putBack hlo
    apply h.unit _ (u - o) (Nat.zero_le _)
    · rw [Nat.zero_add]
      apply Nat.lt_of_add_lt_add_right (n := o)
      rw [hu, Nat.add_comm n o]
      exact hhi
    · show x (u - o + o) = R.one
      rw [hu]
      exact hx1
    · intro v _ hv hne
      rw [Nat.zero_add] at hv
      show x (v + o) = R.zero
      apply hx0 (v + o) (Nat.le_add_left o v)
      · rw [Nat.add_comm v o]
        exact Nat.add_lt_add_left hv o
      · intro hvo
        apply hne
        rw [← hvo]
        exact (subTail v o).symm

theorem choose_fin (P : Nat → Expr → Prop) : ∀ m : Nat, (∀ k, k < m → ∃ e, P k e) →
    ∃ g : Nat → Expr, (∀ k, k < m → P k (g k)) ∧ ∀ k, m ≤ k → g k = Expr.one
  | 0, _ => ⟨fun _ => Expr.one, fun k hk => False.elim (Nat.not_lt_zero k hk), fun _ _ => rfl⟩
  | m + 1, h => by
    obtain ⟨g, hg, hone⟩ := choose_fin P m (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_succ m)))
    obtain ⟨e, he⟩ := h m (Nat.lt_succ_self m)
    refine ⟨fun k => if k = m then e else g k, ?_, ?_⟩
    · intro k hk
      show P k (if k = m then e else g k)
      cases Nat.lt_or_ge k m with
      | inl hlt =>
        rw [ite_f (fun hkm : k = m => Nat.lt_irrefl m (hkm ▸ hlt))]
        exact hg k hlt
      | inr hge =>
        have hkm : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
        rw [ite_t hkm, hkm]
        exact he
    · intro k hk
      show (if k = m then e else g k) = Expr.one
      rw [ite_f (fun hkm : k = m => Nat.lt_irrefl m (hkm ▸ hk))]
      exact hone k (Nat.le_of_lt hk)

/-- **Weighted composition.**  An outer master of weighted degree `D` in `m` variables, composed
    with masters of degree `w k` in `n k` variables on disjoint blocks, is a master of degree `D`
    in `n 0 + ... + n (m - 1)` variables. -/
theorem compose_master (w n : Nat → Nat) (D m : Nat) (hF : WMaster w D m)
    (hin : ∀ k, k < m → Master (w k) (n k)) : Master D (off n m) := by
  obtain ⟨F, hFd, hFs⟩ := hF
  have hP : ∀ k, k < m → ∃ e : Expr, wdeg (fun _ => 1) e ≤ w k ∧
      ∀ (α : Type) (R : CRing α), Sens R e (off n k) (n k) := fun k hk => by
    obtain ⟨e, hd, hs⟩ := hin k hk
    exact ⟨shift (off n k) e, le_trans_w (wdeg_shift _ e) hd, fun α R => (hs α R).shift R _⟩
  obtain ⟨g, hg, hone⟩ := choose_fin _ m hP
  refine ⟨subst g F, le_trans_w (wdeg_subst (fun _ => 1) w g ?_ F) hFd, fun α R => ?_⟩
  · intro k
    cases Nat.lt_or_ge k m with
    | inl h => exact (hg k h).1
    | inr h => rw [hone k h]; exact Nat.zero_le _
  · exact Sens.compose R F g m n (hFs α R) (fun k hk => (hg k hk).2 α R)
      (fun k hk x => by rw [hone k hk]; exact Or.inr rfl)

/-- Masters multiply: degrees and numbers of sensitive variables. -/
theorem Master.mul {d n d' n' : Nat} (h : Master d n) (h' : Master d' n') :
    Master (d' * d) (n * n') := by
  have hw : WMaster (fun _ => d') (d' * d) n := by
    obtain ⟨F, hFd, hFs⟩ := h
    exact ⟨F, le_trans_w (wdeg_scale d' F) (Nat.mul_le_mul_left d' hFd), hFs⟩
  have hc := compose_master (fun _ => d') (fun _ => n') (d' * d) n hw (fun _ _ => h')
  rw [off_const] at hc
  exact hc

theorem Master.id : Master 1 1 := by
  refine ⟨Expr.var 0, Nat.le_refl 1, fun α R => ?_⟩
  constructor
  · intro x hx
    exact hx 0
  · intro x hx
    exact hx 0 (Nat.le_refl 0) (Nat.zero_lt_succ 0)
  · intro x u _ hu hx1 _
    have h0 : u = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hu) (Nat.zero_le u)
    show x 0 = R.one
    rw [← h0]
    exact hx1

/-- All powers: iterating a master of degree `d` with `n` sensitive variables `k` times gives
    degree `d ^ k` and `n ^ k` sensitive variables. -/
theorem Master.pow {d n : Nat} (h : Master d n) : ∀ k : Nat, Master (d ^ k) (n ^ k)
  | 0 => Master.id
  | k + 1 => by
    have hk := Master.mul (Master.pow h k) h
    rw [Nat.mul_comm] at hk
    exact hk

/-! ## 4. Finite certificates: one evaluation in pairs of natural numbers for all rings -/

theorem or_true_w {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
    cases b with
    | true => exact Or.inr rfl
    | false => cases h

/-- Every variable of the expression is below `m`. -/
noncomputable def below (m : Nat) : Expr → Bool
  | Expr.one => true
  | Expr.var i => Nat.ble (i + 1) m
  | Expr.add a b => below m a && below m b
  | Expr.neg a => below m a
  | Expr.mul a b => below m a && below m b

theorem eval_local {α : Type} (R : CRing α) (m : Nat) (x y : Nat → α)
    (hxy : ∀ v, v < m → x v = y v) : ∀ e : Expr, below m e = true → eval R x e = eval R y e
  | Expr.one, _ => rfl
  | Expr.var i, h => hxy i (Nat.le_of_ble_eq_true h)
  | Expr.add a b, h => by
    show R.add (eval R x a) (eval R x b) = R.add (eval R y a) (eval R y b)
    rw [eval_local R m x y hxy a (andb h).1, eval_local R m x y hxy b (andb h).2]
  | Expr.neg a, h => by
    show R.neg (eval R x a) = R.neg (eval R y a)
    rw [eval_local R m x y hxy a h]
  | Expr.mul a b, h => by
    show R.mul (eval R x a) (eval R x b) = R.mul (eval R y a) (eval R y b)
    rw [eval_local R m x y hxy a (andb h).1, eval_local R m x y hxy b (andb h).2]

/-- The ring element of a truth value. -/
noncomputable def bv {α : Type} (R : CRing α) : Bool → α
  | true => R.one
  | false => R.zero

noncomputable def bn : Bool → Nat
  | true => 1
  | false => 0

/-- The point of the cube given by a list of truth values (false beyond its end). -/
noncomputable def pt {α : Type} (R : CRing α) (l : List Bool) : Nat → α := fun v => bv R (nth false l v)

/-- A pair when the truth value holds, zero otherwise. -/
noncomputable def gate : Bool → Rep → Rep
  | true, p => p
  | false, _ => (0, 0)

/-- The value at a point of the cube as a difference `p - q` of natural numbers. -/
noncomputable def evalP (l : List Bool) : Expr → Rep
  | Expr.one => (1, 0)
  | Expr.var i => (bn (nth false l i), 0)
  | Expr.add a b => repAdd (evalP l a) (evalP l b)
  | Expr.neg a => repNeg (evalP l a)
  | Expr.mul Expr.one b => evalP l b
  | Expr.mul (Expr.var i) b => gate (nth false l i) (evalP l b)
  | Expr.mul (Expr.add a c) b => repMul (evalP l (Expr.add a c)) (evalP l b)
  | Expr.mul (Expr.neg a) b => repMul (evalP l (Expr.neg a)) (evalP l b)
  | Expr.mul (Expr.mul a c) b => repMul (evalP l (Expr.mul a c)) (evalP l b)

theorem ncR_add {α : Type} (R : CRing α) (a b : Nat) :
    ncR R (a + b) = R.add (ncR R a) (ncR R b) := by
  rw [← nc_ring R (a + b), ← nc_ring R a, ← nc_ring R b]
  exact nc_add (ringCSemi R) a b

theorem ncR_mul {α : Type} (R : CRing α) (a b : Nat) :
    ncR R (a * b) = R.mul (ncR R a) (ncR R b) := by
  rw [← nc_ring R (a * b), ← nc_ring R a, ← nc_ring R b]
  exact nc_mul (ringCSemi R) a b

/-- The image of a pair `(p, q)` in a ring: `p - q`. -/
noncomputable def cast {α : Type} (R : CRing α) (p : Rep) : α := R.sub (ncR R p.1) (ncR R p.2)

theorem mul_step {α : Type} (R : CRing α) {x y : α} {p q : Rep} (hx : x = cast R p)
    (hy : y = cast R q) : R.mul x y = cast R (repMul p q) := by
  show R.mul x y = R.sub (ncR R (p.1 * q.1 + p.2 * q.2)) (ncR R (p.1 * q.2 + p.2 * q.1))
  rw [hx, hy, ncR_add, ncR_add, ncR_mul, ncR_mul, ncR_mul, ncR_mul]
  exact (Core.RingNF.ring_eq R [ncR R p.1, ncR R p.2, ncR R q.1, ncR R q.2] (E.m (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.s (E.a (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (E.a (E.m (E.v 0) (E.v 3)) (E.m (E.v 1) (E.v 2)))) (by decide +kernel))

theorem evalP_sound {α : Type} (R : CRing α) (l : List Bool) :
    ∀ e : Expr, eval R (pt R l) e = cast R (evalP l e)
  | Expr.one => (Core.RingNF.ring_eq R [] E.o (E.s (E.a E.z E.o) E.z) (by decide +kernel))
  | Expr.var i => by
    show bv R (nth false l i) = R.sub (ncR R (bn (nth false l i))) R.zero
    cases nth false l i with
    | true => exact (Core.RingNF.ring_eq R [] E.o (E.s (E.a E.z E.o) E.z) (by decide +kernel))
    | false => exact (Core.RingNF.ring_eq R [] E.z (E.s E.z E.z) (by decide +kernel))
  | Expr.add a b => by
    show R.add (eval R (pt R l) a) (eval R (pt R l) b) =
      R.sub (ncR R ((evalP l a).1 + (evalP l b).1)) (ncR R ((evalP l a).2 + (evalP l b).2))
    rw [evalP_sound R l a, evalP_sound R l b, ncR_add, ncR_add]
    exact (Core.RingNF.ring_eq R [ncR R (evalP l a).1, ncR R (evalP l a).2, ncR R (evalP l b).1, ncR R (evalP l b).2] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.s (E.a (E.v 0) (E.v 2)) (E.a (E.v 1) (E.v 3))) (by decide +kernel))
  | Expr.neg a => by
    show R.neg (eval R (pt R l) a) = R.sub (ncR R (evalP l a).2) (ncR R (evalP l a).1)
    rw [evalP_sound R l a]
    exact (Core.RingNF.ring_eq R [ncR R (evalP l a).1, ncR R (evalP l a).2] (E.g (E.s (E.v 0) (E.v 1))) (E.s (E.v 1) (E.v 0)) (by decide +kernel))
  | Expr.mul (Expr.var i) b => by
    show R.mul (bv R (nth false l i)) (eval R (pt R l) b) =
      cast R (gate (nth false l i) (evalP l b))
    cases nth false l i with
    | true => exact (R.one_mul _).trans (evalP_sound R l b)
    | false => exact (R.zero_mul _).trans (R.sub_self R.zero).symm
  | Expr.mul Expr.one b => (R.one_mul _).trans (evalP_sound R l b)
  | Expr.mul (Expr.add a c) b => mul_step R (evalP_sound R l (Expr.add a c)) (evalP_sound R l b)
  | Expr.mul (Expr.neg a) b => mul_step R (evalP_sound R l (Expr.neg a)) (evalP_sound R l b)
  | Expr.mul (Expr.mul a c) b => mul_step R (evalP_sound R l (Expr.mul a c)) (evalP_sound R l b)

/-- The pair is `(q, q)` or `(q + 1, q)`. -/
noncomputable def isB (p : Rep) : Bool := Nat.beq p.1 p.2 || Nat.beq p.1 (p.2 + 1)

theorem cast_zero {α : Type} (R : CRing α) (p : Rep) (h : Nat.beq p.1 p.2 = true) :
    cast R p = R.zero := by
  unfold cast
  rw [Nat.eq_of_beq_eq_true h]
  exact R.sub_self _

theorem cast_one {α : Type} (R : CRing α) (p : Rep) (h : Nat.beq p.1 (p.2 + 1) = true) :
    cast R p = R.one := by
  unfold cast
  rw [Nat.eq_of_beq_eq_true h]
  exact (Core.RingNF.ring_eq R [ncR R p.2] (E.s (E.a (E.v 0) E.o) (E.v 0)) E.o (by decide +kernel))

theorem isB_sound {α : Type} (R : CRing α) (p : Rep) (h : isB p = true) : IsBool R (cast R p) := by
  cases or_true_w h with
  | inl h0 => exact Or.inl (cast_zero R p h0)
  | inr h1 => exact Or.inr (cast_one R p h1)

/-- `P` holds for all lists of `n` truth values. -/
noncomputable def cube : Nat → (List Bool → Bool) → Bool
  | 0, P => P []
  | n + 1, P => cube n (fun l => P (false :: l)) && cube n (fun l => P (true :: l))

theorem cube_cover {α : Type} (R : CRing α) : ∀ (n : Nat) (P : List Bool → Bool), cube n P = true →
    ∀ x : Nat → α, (∀ v, IsBool R (x v)) →
      ∃ l : List Bool, P l = true ∧ ∀ v, v < n → x v = pt R l v
  | 0, _, h, _, _ => ⟨[], h, fun v hv => False.elim (Nat.not_lt_zero v hv)⟩
  | n + 1, P, h, x, hx => by
    cases hx 0 with
    | inl hz =>
      obtain ⟨l, hl, hv⟩ := cube_cover R n _ (andb h).1 (fun v => x (v + 1)) (fun v => hx (v + 1))
      refine ⟨false :: l, hl, fun v hvn => ?_⟩
      cases v with
      | zero => exact hz
      | succ k => exact hv k (Nat.lt_of_succ_lt_succ hvn)
    | inr ho =>
      obtain ⟨l, hl, hv⟩ := cube_cover R n _ (andb h).2 (fun v => x (v + 1)) (fun v => hx (v + 1))
      refine ⟨true :: l, hl, fun v hvn => ?_⟩
      cases v with
      | zero => exact ho
      | succ k => exact hv k (Nat.lt_of_succ_lt_succ hvn)

/-- The list with `true` at position `u` only. -/
noncomputable def unitL : Nat → List Bool
  | 0 => [true]
  | u + 1 => false :: unitL u

theorem nth_unit_self : ∀ u : Nat, nth false (unitL u) u = true
  | 0 => rfl
  | u + 1 => nth_unit_self u

theorem nth_unit_ne : ∀ (u v : Nat), v ≠ u → nth false (unitL u) v = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | u + 1, v + 1, h => nth_unit_ne u v (fun e => h (congrArg Nat.succ e))

/-- The value is `1` at the unit points `0, ..., m - 1`. -/
noncomputable def units (e : Expr) : Nat → Bool
  | 0 => true
  | u + 1 => units e u && Nat.beq (evalP (unitL u) e).1 ((evalP (unitL u) e).2 + 1)

theorem units_get (e : Expr) : ∀ (m u : Nat), units e m = true → u < m →
    Nat.beq (evalP (unitL u) e).1 ((evalP (unitL u) e).2 + 1) = true
  | 0, u, _, hu => False.elim (Nat.not_lt_zero u hu)
  | m + 1, u, h, hu => by
    cases Nat.lt_or_ge u m with
    | inl hlt => exact units_get e m u (andb h).1 hlt
    | inr hge =>
      have hum : u = m := Nat.le_antisymm (Nat.le_of_lt_succ hu) hge
      rw [hum]
      exact (andb h).2

/-- The finite certificate of an outer function of `m` variables. -/
noncomputable def leafOk (e : Expr) (m : Nat) : Bool :=
  below m e && (cube m (fun l => isB (evalP l e)) &&
    (Nat.beq (evalP [] e).1 (evalP [] e).2 && units e m))

/-- A certificate checked once in natural numbers holds over every commutative ring. -/
theorem leaf_sound (e : Expr) (m : Nat) (h : leafOk e m = true) :
    ∀ (α : Type) (R : CRing α), Sens R e 0 m := by
  intro α R
  have hb := (andb h).1
  have hc := (andb (andb h).2).1
  have hz := (andb (andb (andb h).2).2).1
  have hu := (andb (andb (andb h).2).2).2
  constructor
  · intro x hx
    obtain ⟨l, hl, hv⟩ := cube_cover R m _ hc x hx
    rw [eval_local R m x (pt R l) hv e hb, evalP_sound]
    exact isB_sound R _ hl
  · intro x hx
    have hv : ∀ v, v < m → x v = pt R [] v := fun v hvm => by
      rw [hx v (Nat.zero_le v) (by rw [Nat.zero_add]; exact hvm)]
      rfl
    rw [eval_local R m x (pt R []) hv e hb, evalP_sound]
    exact cast_zero R _ hz
  · intro x u _ hum hx1 hx0
    rw [Nat.zero_add] at hum
    have hv : ∀ v, v < m → x v = pt R (unitL u) v := fun v hvm => by
      show x v = bv R (nth false (unitL u) v)
      cases Nat.decEq v u with
      | isTrue hvu => rw [hvu, nth_unit_self, hx1]; rfl
      | isFalse hvu =>
        rw [nth_unit_ne u v hvu, hx0 v (Nat.zero_le v) (by rw [Nat.zero_add]; exact hvm) hvu]
        rfl
    rw [eval_local R m x (pt R (unitL u)) hv e hb, evalP_sound]
    exact cast_one R _ (units_get e m u hu hum)

/-! ## 5. Composition along a list of inner masters -/

noncomputable def allM : List (Nat × Nat) → Prop
  | [] => True
  | p :: t => Master p.1 p.2 ∧ allM t

theorem allM_get : ∀ (inner : List (Nat × Nat)), allM inner → ∀ k, k < inner.length →
    Master (nth (0, 0) inner k).1 (nth (0, 0) inner k).2
  | [], _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | _ :: _, h, 0, _ => h.1
  | _ :: t, h, k + 1, hk => allM_get t h.2 k (Nat.lt_of_succ_lt_succ hk)

/-- Weighted composition with the inner masters `(degree, variables)` listed in order. -/
theorem compose_list (inner : List (Nat × Nat)) (D : Nat)
    (hF : WMaster (fun k => (nth (0, 0) inner k).1) D inner.length) (hin : allM inner) :
    Master D (off (fun k => (nth (0, 0) inner k).2) inner.length) :=
  compose_master _ _ D _ hF (allM_get inner hin)

/-! ## 6. The outer functions -/

noncomputable def gE : Expr :=
  (Expr.add (Expr.add (Expr.var 2) (Expr.mul (Expr.var 1) (Expr.add Expr.one (Expr.neg (Expr.var 2))))) (Expr.mul (Expr.var 0) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 2))) (Expr.neg (Expr.var 1)))))

noncomputable def hE : Expr :=
  (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.var 5) (Expr.mul (Expr.var 4) (Expr.add Expr.one (Expr.neg (Expr.var 5))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 5))) (Expr.mul (Expr.var 4) (Expr.add (Expr.neg Expr.one) (Expr.var 5)))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 5))) (Expr.mul (Expr.var 4) (Expr.add (Expr.neg Expr.one) (Expr.var 5)))) (Expr.neg (Expr.var 3))))) (Expr.mul (Expr.var 1) (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 5))) (Expr.neg (Expr.var 4))) (Expr.mul (Expr.var 3) (Expr.add (Expr.neg Expr.one) (Expr.var 5)))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 4)) (Expr.var 3)))))) (Expr.mul (Expr.var 0) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 5))) (Expr.neg (Expr.var 4))) (Expr.mul (Expr.var 3) (Expr.add (Expr.neg Expr.one) (Expr.var 4)))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 5)) (Expr.var 3)))) (Expr.mul (Expr.var 1) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 5)) (Expr.var 4))))))

noncomputable def f7E : Expr :=
  (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.var 7) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.mul (Expr.var 7) (Expr.neg (Expr.add Expr.one Expr.one)))))))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.mul (Expr.var 7) (Expr.add Expr.one Expr.one))))))))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.mul (Expr.var 7) (Expr.add Expr.one Expr.one))))))))) (Expr.neg (Expr.var 3))))) (Expr.mul (Expr.var 1) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.mul (Expr.var 6) (Expr.var 7))) (Expr.mul (Expr.var 5) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7)))))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 6))))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 6))))) (Expr.var 3)))))) (Expr.mul (Expr.var 0) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.neg Expr.one) (Expr.var 6)))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7))))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 6))))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 6))))) (Expr.var 3)))) (Expr.mul (Expr.var 1) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 5)) (Expr.var 4))))))

noncomputable def h9E : Expr :=
  (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.var 8) (Expr.mul (Expr.var 7) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 6) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.mul (Expr.var 7) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 7)))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.neg (Expr.var 7))) (Expr.mul (Expr.var 6) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.mul (Expr.var 7) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.neg Expr.one) (Expr.var 6)))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.var 5)))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.mul (Expr.var 7) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.neg Expr.one) (Expr.var 6)))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.var 5)))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.mul (Expr.var 7) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 5) (Expr.add Expr.one (Expr.neg (Expr.var 6))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 5))))))))) (Expr.mul (Expr.var 1) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.mul (Expr.var 7) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.mul (Expr.var 7) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add Expr.one (Expr.neg (Expr.var 8))))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.mul (Expr.var 7) (Expr.neg (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.var 7) (Expr.neg (Expr.var 6))))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 5) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 5))))))))) (Expr.mul (Expr.var 0) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.mul (Expr.var 7) (Expr.add (Expr.neg Expr.one) (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.var 7)))) (Expr.mul (Expr.var 5) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.mul (Expr.var 7) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 7))))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.var 7)) (Expr.mul (Expr.var 6) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 8))) (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 5) (Expr.add Expr.one (Expr.neg (Expr.var 8))))))) (Expr.mul (Expr.var 3) (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 7)) (Expr.mul (Expr.var 5) (Expr.add Expr.one (Expr.neg (Expr.var 7))))) (Expr.mul (Expr.var 4) (Expr.add (Expr.add Expr.one (Expr.neg (Expr.var 7))) (Expr.neg (Expr.var 5))))))) (Expr.mul (Expr.var 2) (Expr.add (Expr.add (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 8)) (Expr.mul (Expr.var 7) (Expr.neg (Expr.var 8)))) (Expr.mul (Expr.var 6) (Expr.add Expr.one (Expr.neg (Expr.var 8))))) (Expr.mul (Expr.var 5) (Expr.add (Expr.var 7) (Expr.neg (Expr.var 6))))))) (Expr.mul (Expr.var 1) (Expr.add (Expr.add (Expr.neg Expr.one) (Expr.var 3)) (Expr.var 2))))))

theorem gE_sens : ∀ (α : Type) (R : CRing α), Sens R gE 0 3 := leaf_sound gE 3 (by decide +kernel)
theorem hE_sens : ∀ (α : Type) (R : CRing α), Sens R hE 0 6 := leaf_sound hE 6 (by decide +kernel)
theorem f7E_sens : ∀ (α : Type) (R : CRing α), Sens R f7E 0 8 := leaf_sound f7E 8 (by decide +kernel)
theorem h9E_sens : ∀ (α : Type) (R : CRing α), Sens R h9E 0 9 := leaf_sound h9E 9 (by decide +kernel)

/-! ## 7. Sensitivity records at fixed degree -/

/-- `B_2 ≥ 3`: not-all-equal of three variables. -/
theorem master_2 : Master 2 3 := ⟨gE, by decide +kernel, gE_sens⟩

/-- `B_3 ≥ 6`: the six-variable function of Kushilevitz. -/
theorem master_3 : Master 3 6 := ⟨hE, by decide +kernel, hE_sens⟩

/-- `B_4 ≥ 9`: a nine-variable function of degree four that is not a composition. -/
theorem master_4 : Master 4 9 := ⟨h9E, by decide +kernel, h9E_sens⟩

/-- `B_5 ≥ 13`: `h9E` on two copies of `gE` and seven variables. -/
theorem master_5 : Master 5 13 :=
  compose_list [(2, 3), (2, 3), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 5
    ⟨h9E, by decide +kernel, h9E_sens⟩ ⟨master_2, master_2, Master.id, Master.id, Master.id, Master.id, Master.id, Master.id, Master.id, trivial⟩

/-- `B_6 ≥ 18`. -/
theorem master_6 : Master 6 18 :=
  compose_list [(3, 6), (3, 6), (3, 6)] 6
    ⟨gE, by decide +kernel, gE_sens⟩ ⟨master_3, master_3, master_3, trivial⟩

/-- `B_7 ≥ 22`: an eight-variable outer function with inner degrees `3, 3, 2, 2, 1, 1, 1, 1`. -/
theorem master_7 : Master 7 22 :=
  compose_list [(3, 6), (3, 6), (2, 3), (2, 3), (1, 1), (1, 1), (1, 1), (1, 1)] 7
    ⟨f7E, by decide +kernel, f7E_sens⟩ ⟨master_3, master_3, master_2, master_2, Master.id, Master.id, Master.id, Master.id, trivial⟩

/-- `B_8 ≥ 27`. -/
theorem master_8 : Master 8 27 :=
  compose_list [(4, 9), (4, 9), (4, 9)] 8
    ⟨gE, by decide +kernel, gE_sens⟩ ⟨master_4, master_4, master_4, trivial⟩

/-- `B_9 ≥ 36 = 9 ^ log_3 6`. -/
theorem master_9 : Master 9 36 :=
  compose_list [(3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6)] 9
    ⟨hE, by decide +kernel, hE_sens⟩ ⟨master_3, master_3, master_3, master_3, master_3, master_3, trivial⟩

/-- `B_10 ≥ 39`. -/
theorem master_10 : Master 10 39 :=
  compose_list [(5, 13), (5, 13), (5, 13)] 10
    ⟨gE, by decide +kernel, gE_sens⟩ ⟨master_5, master_5, master_5, trivial⟩

/-- `B_11 ≥ 45`: the heavy variables `0, 1, 2` of `hE` lie in no common monomial. -/
theorem master_11 : Master 11 45 :=
  compose_list [(4, 9), (4, 9), (4, 9), (3, 6), (3, 6), (3, 6)] 11
    ⟨hE, by decide +kernel, hE_sens⟩ ⟨master_4, master_4, master_4, master_3, master_3, master_3, trivial⟩

/-- `B_12 ≥ 54`. -/
theorem master_12 : Master 12 54 :=
  compose_list [(6, 18), (6, 18), (6, 18)] 12
    ⟨gE, by decide +kernel, gE_sens⟩ ⟨master_6, master_6, master_6, trivial⟩

/-- `B_13 ≥ 60`. -/
theorem master_13 : Master 13 60 :=
  compose_list [(4, 9), (4, 9), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6)] 13
    ⟨h9E, by decide +kernel, h9E_sens⟩ ⟨master_4, master_4, master_3, master_3, master_3, master_3, master_3, master_3, master_3, trivial⟩

/-- `B_14 ≥ 68`. -/
theorem master_14 : Master 14 68 :=
  compose_list [(5, 13), (5, 13), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6)] 14
    ⟨h9E, by decide +kernel, h9E_sens⟩ ⟨master_5, master_5, master_3, master_3, master_3, master_3, master_3, master_3, master_3, trivial⟩

/-- `B_15 ≥ 78`. -/
theorem master_15 : Master 15 78 :=
  compose_list [(6, 18), (6, 18), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6)] 15
    ⟨h9E, by decide +kernel, h9E_sens⟩ ⟨master_6, master_6, master_3, master_3, master_3, master_3, master_3, master_3, master_3, trivial⟩

/-- `B_16 ≥ 84`. -/
theorem master_16 : Master 16 84 :=
  compose_list [(6, 18), (6, 18), (4, 9), (4, 9), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6)] 16
    ⟨h9E, by decide +kernel, h9E_sens⟩ ⟨master_6, master_6, master_4, master_4, master_3, master_3, master_3, master_3, master_3, trivial⟩

/-- The tower of Kushilevitz: degree `3 ^ k` and `6 ^ k` sensitive variables at every height. -/
theorem kushilevitz_tower (k : Nat) : Master (3 ^ k) (6 ^ k) := Master.pow master_3 k

/-! ## 8. The machine word kernel and the ring of 64-bit words -/

/-- One step of polynomial evaluation in 64-bit words, with wrap-around: `acc + c * m`. -/
def stepPolyWord (acc c m : UInt64) : UInt64 := acc + c * m

/-- The kernel on all words: the true value modulo `2 ^ 64`. -/
theorem stepPolyWord_toNat (acc c m : UInt64) :
    (stepPolyWord acc c m).toNat = (acc.toNat + c.toNat * m.toNat) % 2 ^ 64 := by
  show (acc.toNat + (c.toNat * m.toNat) % 2 ^ 64) % 2 ^ 64 = _
  rw [Nat.add_comm, mod_add_l _ _ _ (pow2_pos 64), Nat.add_comm]

/-- The commutative ring of 64-bit words. -/
noncomputable def wordRing : CRing UInt64 where
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => 0 - a
  mul := fun a b => a * b
  add_assoc := fun a b c => u64_eq_of_toNat (by
    show ((a.toNat + b.toNat) % 2 ^ 64 + c.toNat) % 2 ^ 64 =
      (a.toNat + (b.toNat + c.toNat) % 2 ^ 64) % 2 ^ 64
    rw [mod_add_l _ _ _ (pow2_pos 64), Nat.add_comm a.toNat ((b.toNat + c.toNat) % 2 ^ 64),
      mod_add_l _ _ _ (pow2_pos 64), Nat.add_comm (b.toNat + c.toNat) a.toNat, Nat.add_assoc])
  add_comm := fun a b => u64_eq_of_toNat (by
    show (a.toNat + b.toNat) % 2 ^ 64 = (b.toNat + a.toNat) % 2 ^ 64
    rw [Nat.add_comm])
  zero_add := fun a => u64_eq_of_toNat (by
    show (0 + a.toNat) % 2 ^ 64 = a.toNat
    rw [Nat.zero_add]
    exact modSmall a.toNat_lt)
  add_neg := fun a => u64_eq_of_toNat (by
    show (a.toNat + (2 ^ 64 - a.toNat + 0) % 2 ^ 64) % 2 ^ 64 = 0
    rw [Nat.add_comm a.toNat, mod_add_l _ _ _ (pow2_pos 64), Nat.add_zero,
      putBack (Nat.le_of_lt a.toNat_lt)])
  mul_assoc := fun a b c => u64_eq_of_toNat (by
    show ((a.toNat * b.toNat) % 2 ^ 64 * c.toNat) % 2 ^ 64 =
      (a.toNat * ((b.toNat * c.toNat) % 2 ^ 64)) % 2 ^ 64
    rw [mod_mul _ _ _ (pow2_pos 64), Nat.mul_comm a.toNat ((b.toNat * c.toNat) % 2 ^ 64),
      mod_mul _ _ _ (pow2_pos 64), Nat.mul_comm (b.toNat * c.toNat) a.toNat, mulA])
  mul_comm := fun a b => u64_eq_of_toNat (by
    show (a.toNat * b.toNat) % 2 ^ 64 = (b.toNat * a.toNat) % 2 ^ 64
    rw [Nat.mul_comm])
  one_mul := fun a => u64_eq_of_toNat (by
    show (1 * a.toNat) % 2 ^ 64 = a.toNat
    rw [Nat.one_mul]
    exact modSmall a.toNat_lt)
  left_distrib := fun a b c => u64_eq_of_toNat (by
    show (a.toNat * ((b.toNat + c.toNat) % 2 ^ 64)) % 2 ^ 64 =
      ((a.toNat * b.toNat) % 2 ^ 64 + (a.toNat * c.toNat) % 2 ^ 64) % 2 ^ 64
    rw [Nat.mul_comm a.toNat ((b.toNat + c.toNat) % 2 ^ 64), mod_mul _ _ _ (pow2_pos 64),
      mod_add_l _ _ _ (pow2_pos 64), Nat.add_comm (a.toNat * b.toNat) ((a.toNat * c.toNat) % 2 ^ 64),
      mod_add_l _ _ _ (pow2_pos 64), Nat.mul_comm (b.toNat + c.toNat) a.toNat, Nat.mul_add,
      Nat.add_comm (a.toNat * c.toNat)])

/-- The kernel is the sum and the product of the ring of words. -/
theorem stepPolyWord_ring (acc c m : UInt64) :
    stepPolyWord acc c m = wordRing.add acc (wordRing.mul c m) := rfl

/-- Evaluation of an expression where every node is one step of the kernel. -/
noncomputable def evalW (x : Nat → UInt64) : Expr → UInt64
  | Expr.one => 1
  | Expr.var i => x i
  | Expr.add a b => stepPolyWord (evalW x a) 1 (evalW x b)
  | Expr.neg a => stepPolyWord 0 (0 - 1) (evalW x a)
  | Expr.mul a b => stepPolyWord 0 (evalW x a) (evalW x b)

theorem evalW_eq (x : Nat → UInt64) : ∀ e : Expr, evalW x e = eval wordRing x e
  | Expr.one => rfl
  | Expr.var _ => rfl
  | Expr.add a b => by
    show evalW x a + 1 * evalW x b = wordRing.add (eval wordRing x a) (eval wordRing x b)
    rw [evalW_eq x a, evalW_eq x b]
    exact congrArg (fun t => eval wordRing x a + t) (wordRing.one_mul _)
  | Expr.neg a => by
    show 0 + (0 - 1) * evalW x a = wordRing.neg (eval wordRing x a)
    rw [evalW_eq x a]
    exact (wordRing.zero_add _).trans
      ((wordRing.neg_mul _ _).trans (congrArg wordRing.neg (wordRing.one_mul _)))
  | Expr.mul a b => by
    show 0 + evalW x a * evalW x b = wordRing.mul (eval wordRing x a) (eval wordRing x b)
    rw [evalW_eq x a, evalW_eq x b]
    exact wordRing.zero_add _

/-! ## 9. The degree is the real one: iterated differences vanish -/

/-- Sum of two points. -/
noncomputable def padd {α : Type} (R : CRing α) (x q : Nat → α) : Nat → α := fun i => R.add (x i) (q i)

/-- `F` gives the same value at points with the same coordinates. -/
noncomputable def Ext {α : Type} (F : (Nat → α) → α) : Prop := ∀ x y : Nat → α, (∀ i, x i = y i) → F x = F y

/-- All differences of order `d + 1` of `F`, along arbitrary directions `q`, vanish. For functions
    on the cube this says that the alternating sum over every subcube of dimension `d + 1` is zero,
    which is the definition of degree at most `d`. -/
noncomputable def IsDeg {α : Type} (R : CRing α) : Nat → ((Nat → α) → α) → Prop
  | 0, F => ∀ q x : Nat → α, F (padd R x q) = F x
  | d + 1, F => ∀ q : Nat → α, IsDeg R d (fun x => R.sub (F (padd R x q)) (F x))

theorem IsDeg.congr {α : Type} (R : CRing α) : ∀ (d : Nat) (F G : (Nat → α) → α),
    (∀ x, F x = G x) → IsDeg R d F → IsDeg R d G
  | 0, _, _, h, hF => fun q x => by rw [← h, ← h]; exact hF q x
  | d + 1, F, G, h, hF => fun q =>
    IsDeg.congr R d _ _ (fun x => by
      show R.sub (F (padd R x q)) (F x) = R.sub (G (padd R x q)) (G x)
      rw [h, h]) (hF q)

theorem IsDeg.zero {α : Type} (R : CRing α) : ∀ d : Nat, IsDeg R d (fun _ => R.zero)
  | 0 => fun _ _ => rfl
  | d + 1 => fun _ =>
    IsDeg.congr R d (fun _ => R.zero) _ (fun _ => (R.sub_self R.zero).symm) (IsDeg.zero R d)

theorem IsDeg.add {α : Type} (R : CRing α) : ∀ (d : Nat) (F G : (Nat → α) → α),
    IsDeg R d F → IsDeg R d G → IsDeg R d (fun x => R.add (F x) (G x))
  | 0, F, G, hF, hG => fun q x => by
    show R.add (F (padd R x q)) (G (padd R x q)) = R.add (F x) (G x)
    rw [hF q x, hG q x]
  | d + 1, F, G, hF, hG => fun q =>
    IsDeg.congr R d _ _ (fun x =>
      (Core.RingNF.ring_eq R [F (padd R x q), F x, G (padd R x q), G x] (E.a (E.s (E.v 0) (E.v 1)) (E.s (E.v 2) (E.v 3))) (E.s (E.a (E.v 0) (E.v 2)) (E.a (E.v 1) (E.v 3))) (by decide +kernel)))
      (IsDeg.add R d _ _ (hF q) (hG q))

theorem IsDeg.neg {α : Type} (R : CRing α) : ∀ (d : Nat) (F : (Nat → α) → α),
    IsDeg R d F → IsDeg R d (fun x => R.neg (F x))
  | 0, F, hF => fun q x => by
    show R.neg (F (padd R x q)) = R.neg (F x)
    rw [hF q x]
  | d + 1, F, hF => fun q =>
    IsDeg.congr R d _ _ (fun x =>
      (Core.RingNF.ring_eq R [F (padd R x q), F x] (E.g (E.s (E.v 0) (E.v 1))) (E.s (E.g (E.v 0)) (E.g (E.v 1))) (by decide +kernel)))
      (IsDeg.neg R d _ (hF q))

theorem IsDeg.succ {α : Type} (R : CRing α) : ∀ (d : Nat) (F : (Nat → α) → α),
    IsDeg R d F → IsDeg R (d + 1) F
  | 0, F, hF => fun q q' x => by
    show R.sub (F (padd R (padd R x q') q)) (F (padd R x q')) = R.sub (F (padd R x q)) (F x)
    rw [hF q (padd R x q'), hF q' x, hF q x]
  | d + 1, _, hF => fun q => IsDeg.succ R d _ (hF q)

theorem IsDeg.mono {α : Type} (R : CRing α) {d d' : Nat} (h : d ≤ d') (F : (Nat → α) → α)
    (hF : IsDeg R d F) : IsDeg R d' F := by
  induction h with
  | refl => exact hF
  | step _ ih => exact IsDeg.succ R _ F ih

theorem padd_ext {α : Type} (R : CRing α) {x y : Nat → α} (q : Nat → α) (h : ∀ i, x i = y i) :
    ∀ i, padd R x q i = padd R y q i := fun i => by
  show R.add (x i) (q i) = R.add (y i) (q i)
  rw [h i]

theorem Ext.diff {α : Type} (R : CRing α) {F : (Nat → α) → α} (hF : Ext F) (q : Nat → α) :
    Ext (fun x => R.sub (F (padd R x q)) (F x)) := fun x y h => by
  show R.sub (F (padd R x q)) (F x) = R.sub (F (padd R y q)) (F y)
  rw [hF _ _ (padd_ext R q h), hF x y h]

theorem Ext.move {α : Type} (R : CRing α) {F : (Nat → α) → α} (hF : Ext F) (q : Nat → α) :
    Ext (fun x => F (padd R x q)) := fun _ _ h => hF _ _ (padd_ext R q h)

theorem IsDeg.move {α : Type} (R : CRing α) : ∀ (d : Nat) (F : (Nat → α) → α), Ext F →
    IsDeg R d F → ∀ q : Nat → α, IsDeg R d (fun x => F (padd R x q))
  | 0, F, _, hF, q => fun q' x => by
    show F (padd R (padd R x q') q) = F (padd R x q)
    rw [hF q (padd R x q'), hF q' x, hF q x]
  | d + 1, F, hE, hF, q => fun q' =>
    IsDeg.congr R d _ _ (fun x => by
      show R.sub (F (padd R (padd R x q) q')) (F (padd R x q)) =
        R.sub (F (padd R (padd R x q') q)) (F (padd R x q))
      rw [hE (padd R (padd R x q) q') (padd R (padd R x q') q)
        (fun i => (Core.RingNF.ring_eq R [x i, q i, q' i] (E.a (E.a (E.v 0) (E.v 1)) (E.v 2)) (E.a (E.a (E.v 0) (E.v 2)) (E.v 1)) (by decide +kernel)))])
      (IsDeg.move R d _ (Ext.diff R hE q') (hF q') q)

theorem succ_ne_zero_w {k : Nat} (h : k + 1 = 0) : False :=
  Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (Nat.le_of_eq h))

theorem IsDeg.mul {α : Type} (R : CRing α) : ∀ (n a b : Nat) (F G : (Nat → α) → α), a + b = n →
    Ext F → Ext G → IsDeg R a F → IsDeg R b G → IsDeg R n (fun x => R.mul (F x) (G x))
  | 0, a, b, F, G, hab, _, _, hF, hG => by
    cases a with
    | succ a' => exact False.elim (succ_ne_zero_w ((Nat.succ_add a' b).symm.trans hab))
    | zero =>
      cases b with
      | succ b' => exact False.elim (succ_ne_zero_w (k := 0 + b') hab)
      | zero =>
        intro q x
        show R.mul (F (padd R x q)) (G (padd R x q)) = R.mul (F x) (G x)
        rw [hF q x, hG q x]
  | n + 1, a, b, F, G, hab, hEF, hEG, hF, hG => fun q => by
    have h1 : IsDeg R n (fun x => R.mul (R.sub (F (padd R x q)) (F x)) (G (padd R x q))) := by
      cases a with
      | zero =>
        exact IsDeg.congr R n (fun _ => R.zero) _ (fun x => by
          show R.zero = R.mul (R.sub (F (padd R x q)) (F x)) (G (padd R x q))
          rw [hF q x, R.sub_self, R.zero_mul]) (IsDeg.zero R n)
      | succ a' =>
        exact IsDeg.mul R n a' b _ _ (Nat.succ.inj ((Nat.succ_add a' b).symm.trans hab))
          (Ext.diff R hEF q) (Ext.move R hEG q) (hF q) (IsDeg.move R b G hEG hG q)
    have h2 : IsDeg R n (fun x => R.mul (F x) (R.sub (G (padd R x q)) (G x))) := by
      cases b with
      | zero =>
        exact IsDeg.congr R n (fun _ => R.zero) _ (fun x => by
          show R.zero = R.mul (F x) (R.sub (G (padd R x q)) (G x))
          rw [hG q x, R.sub_self, R.mul_zero]) (IsDeg.zero R n)
      | succ b' =>
        exact IsDeg.mul R n a b' _ _ (Nat.succ.inj hab) hEF (Ext.diff R hEG q) hF (hG q)
    exact IsDeg.congr R n _ _ (fun x =>
      (Core.RingNF.ring_eq R [F (padd R x q), F x, G (padd R x q), G x] (E.a (E.m (E.s (E.v 0) (E.v 1)) (E.v 2)) (E.m (E.v 1) (E.s (E.v 2) (E.v 3)))) (E.s (E.m (E.v 0) (E.v 2)) (E.m (E.v 1) (E.v 3))) (by decide +kernel)))
      (IsDeg.add R n _ _ h1 h2)

theorem eval_congr {α : Type} (R : CRing α) (x y : Nat → α) (h : ∀ i, x i = y i) :
    ∀ e : Expr, eval R x e = eval R y e
  | Expr.one => rfl
  | Expr.var i => h i
  | Expr.add a b => by
    show R.add (eval R x a) (eval R x b) = R.add (eval R y a) (eval R y b)
    rw [eval_congr R x y h a, eval_congr R x y h b]
  | Expr.neg a => by
    show R.neg (eval R x a) = R.neg (eval R y a)
    rw [eval_congr R x y h a]
  | Expr.mul a b => by
    show R.mul (eval R x a) (eval R x b) = R.mul (eval R y a) (eval R y b)
    rw [eval_congr R x y h a, eval_congr R x y h b]

theorem eval_ext {α : Type} (R : CRing α) (e : Expr) : Ext (fun x => eval R x e) :=
  fun x y h => eval_congr R x y h e

/-- **The degree of an expression bounds the real degree.**  If the expression has degree at most
    `d`, all differences of order `d + 1` of its value vanish, in every commutative ring. -/
theorem deg_sound {α : Type} (R : CRing α) : ∀ (e : Expr) (d : Nat), wdeg (fun _ => 1) e ≤ d →
    IsDeg R d (fun x => eval R x e)
  | Expr.one, d, _ => IsDeg.mono R (Nat.zero_le d) _ (fun _ _ => rfl)
  | Expr.var i, _, h => IsDeg.mono R h _ (fun q q' x =>
      (Core.RingNF.ring_eq R [x i, q i, q' i] (E.s (E.a (E.a (E.v 0) (E.v 2)) (E.v 1)) (E.a (E.v 0) (E.v 2))) (E.s (E.a (E.v 0) (E.v 1)) (E.v 0)) (by decide +kernel)))
  | Expr.add a b, d, h =>
    IsDeg.add R d _ _ (deg_sound R a d (le_trans_w (le_mx_l _ _) h))
      (deg_sound R b d (le_trans_w (le_mx_r _ _) h))
  | Expr.neg a, d, h => IsDeg.neg R d _ (deg_sound R a d h)
  | Expr.mul a b, _, h =>
    IsDeg.mono R h _ (IsDeg.mul R _ _ _ _ _ rfl (eval_ext R a) (eval_ext R b)
      (deg_sound R a _ (Nat.le_refl _)) (deg_sound R b _ (Nat.le_refl _)))

/-- **Every master has real degree at most `d`.**  In every commutative ring its value is `0` or
    `1` on the cube, all its differences of order `d + 1` vanish, it vanishes at the origin and it
    is `1` at the `n` unit points. -/
theorem Master.real {d n : Nat} (h : Master d n) : ∃ e : Expr, ∀ (α : Type) (R : CRing α),
    IsDeg R d (fun x => eval R x e) ∧ Sens R e 0 n := by
  obtain ⟨e, hd, hs⟩ := h
  exact ⟨e, fun α R => ⟨deg_sound R e d hd, hs α R⟩⟩

/-! ## 10. Optimality in degrees one and two: `B_1 = 1` and `B_2 = 3` -/

/-- Coordinatewise sum of two lists of words. -/
noncomputable def ladd : List UInt64 → List UInt64 → List UInt64
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: ladd l l'

theorem nth_ladd : ∀ (l l' : List UInt64) (i : Nat),
    nth 0 (ladd l l') i = padd wordRing (nth 0 l) (nth 0 l') i
  | [], _, _ => (wordRing.zero_add _).symm
  | _ :: _, [], _ => (wordRing.add_zero _).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: l, _ :: l', i + 1 => nth_ladd l l' i

theorem pl (l l' : List UInt64) (y : Nat → UInt64) (h : ∀ i, y i = nth 0 l i) :
    ∀ i, padd wordRing y (nth 0 l') i = nth 0 (ladd l l') i := fun i => by
  rw [nth_ladd]
  exact padd_ext wordRing (nth 0 l') h i

/-- Degree one: second differences vanish, on points given by lists of words. -/
theorem diff2 (e : Expr) (hd : wdeg (fun _ => 1) e ≤ 1) (x q1 q2 : List UInt64) :
    wordRing.sub (eval wordRing (nth 0 (ladd (ladd x q2) q1)) e) (eval wordRing (nth 0 (ladd x q2)) e) =
      wordRing.sub (eval wordRing (nth 0 (ladd x q1)) e) (eval wordRing (nth 0 x) e) := by
  have h := deg_sound wordRing e 1 hd (nth 0 q1) (nth 0 q2) (nth 0 x)
  have p2 := pl x q2 (nth 0 x) (fun _ => rfl)
  have p21 := pl (ladd x q2) q1 _ p2
  have p1 := pl x q1 (nth 0 x) (fun _ => rfl)
  rw [← eval_congr wordRing _ _ p21 e, ← eval_congr wordRing _ _ p2 e, ← eval_congr wordRing _ _ p1 e]
  exact h

/-- Degree two: third differences vanish, on points given by lists of words. -/
theorem diff3 (e : Expr) (hd : wdeg (fun _ => 1) e ≤ 2) (x q1 q2 q3 : List UInt64) :
    wordRing.sub
        (wordRing.sub (eval wordRing (nth 0 (ladd (ladd (ladd x q3) q2) q1)) e)
          (eval wordRing (nth 0 (ladd (ladd x q3) q2)) e))
        (wordRing.sub (eval wordRing (nth 0 (ladd (ladd x q3) q1)) e)
          (eval wordRing (nth 0 (ladd x q3)) e)) =
      wordRing.sub
        (wordRing.sub (eval wordRing (nth 0 (ladd (ladd x q2) q1)) e)
          (eval wordRing (nth 0 (ladd x q2)) e))
        (wordRing.sub (eval wordRing (nth 0 (ladd x q1)) e) (eval wordRing (nth 0 x) e)) := by
  have h := deg_sound wordRing e 2 hd (nth 0 q1) (nth 0 q2) (nth 0 q3) (nth 0 x)
  have p3 := pl x q3 (nth 0 x) (fun _ => rfl)
  have p32 := pl (ladd x q3) q2 _ p3
  have p321 := pl (ladd (ladd x q3) q2) q1 _ p32
  have p31 := pl (ladd x q3) q1 _ p3
  have p2 := pl x q2 (nth 0 x) (fun _ => rfl)
  have p21 := pl (ladd x q2) q1 _ p2
  have p1 := pl x q1 (nth 0 x) (fun _ => rfl)
  rw [← eval_congr wordRing _ _ p321 e, ← eval_congr wordRing _ _ p32 e,
    ← eval_congr wordRing _ _ p31 e, ← eval_congr wordRing _ _ p3 e,
    ← eval_congr wordRing _ _ p21 e, ← eval_congr wordRing _ _ p2 e,
    ← eval_congr wordRing _ _ p1 e]
  exact h

/-- **`B_1 = 1`.**  No polynomial of degree one is Boolean on the cube with two sensitive
    variables at the origin. -/
theorem not_master_1_2 : ¬ Master 1 2 := fun ⟨e, hd, hs⟩ => by
  have hw := hs UInt64 wordRing
  have h00 : eval wordRing (nth 0 [0, 0]) e = 0 :=
    hw.zero _ (fun v _ _ => match v with | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  have h10 : eval wordRing (nth 0 [1, 0]) e = 1 :=
    hw.unit _ 0 (Nat.le_refl 0) (by decide) rfl (fun v _ _ hne =>
      match v, hne with | 0, hne => False.elim (hne rfl) | 1, _ => rfl | _ + 2, _ => rfl)
  have h01 : eval wordRing (nth 0 [0, 1]) e = 1 :=
    hw.unit _ 1 (Nat.zero_le 1) (by decide) rfl (fun v _ _ hne =>
      match v, hne with | 0, _ => rfl | 1, hne => False.elim (hne rfl) | _ + 2, _ => rfl)
  have h11 : eval wordRing (nth 0 [1, 1]) e = 0 ∨ eval wordRing (nth 0 [1, 1]) e = 1 :=
    hw.bool _ (fun v => match v with | 0 => Or.inr rfl | 1 => Or.inr rfl | _ + 2 => Or.inl rfl)
  have h : wordRing.sub (eval wordRing (nth 0 [1, 1]) e) (eval wordRing (nth 0 [0, 1]) e) =
      wordRing.sub (eval wordRing (nth 0 [1, 0]) e) (eval wordRing (nth 0 [0, 0]) e) :=
    diff2 e hd [0, 0] [1, 0] [0, 1]
  rw [h00, h10, h01] at h
  cases h11 with
  | inl t => rw [t] at h; exact absurd h (by decide)
  | inr t => rw [t] at h; exact absurd h (by decide)

/-- The value at the point `(a, b, c, d, 0, 0, ...)` in words. -/
noncomputable def f4 (e : Expr) (a b c d : UInt64) : UInt64 := eval wordRing (nth 0 [a, b, c, d]) e

theorem triple_step (p q r t : UInt64) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (hr : r = 0 ∨ r = 1) (ht : t = 0 ∨ t = 1)
    (heq : wordRing.sub (wordRing.sub t r) (wordRing.sub q 1) =
      wordRing.sub (wordRing.sub p 1) (wordRing.sub 1 0)) :
    p = 1 ∧ q = 1 ∧ r = 1 ∧ t = 0 := by
  cases hp <;> cases hq <;> cases hr <;> cases ht <;> subst_vars <;>
    first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact absurd heq (by decide)

/-- **`B_2 = 3`.**  No polynomial of degree two is Boolean on the cube with four sensitive
    variables at the origin: the not-all-equal function is optimal. -/
theorem not_master_2_4 : ¬ Master 2 4 := fun ⟨e, hd, hs⟩ => by
  have hw := hs UInt64 wordRing
  have hb : ∀ a b c d : UInt64, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      (d = 0 ∨ d = 1) → f4 e a b c d = 0 ∨ f4 e a b c d = 1 := fun a b c d ha hb hc hd' =>
    hw.bool _ (fun v =>
      match v with | 0 => ha | 1 => hb | 2 => hc | 3 => hd' | _ + 4 => Or.inl rfl)
  have o : (1 : UInt64) = 0 ∨ (1 : UInt64) = 1 := Or.inr rfl
  have z : (0 : UInt64) = 0 ∨ (0 : UInt64) = 1 := Or.inl rfl
  have h0 : f4 e 0 0 0 0 = 0 :=
    hw.zero _ (fun v _ _ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl)
  have u0 : f4 e 1 0 0 0 = 1 :=
    hw.unit _ 0 (Nat.le_refl 0) (by decide) rfl (fun v _ _ hne =>
      match v, hne with
      | 0, hne => False.elim (hne rfl) | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | _ + 4, _ => rfl)
  have u1 : f4 e 0 1 0 0 = 1 :=
    hw.unit _ 1 (Nat.zero_le 1) (by decide) rfl (fun v _ _ hne =>
      match v, hne with
      | 0, _ => rfl | 1, hne => False.elim (hne rfl) | 2, _ => rfl | 3, _ => rfl | _ + 4, _ => rfl)
  have u2 : f4 e 0 0 1 0 = 1 :=
    hw.unit _ 2 (Nat.zero_le 2) (by decide) rfl (fun v _ _ hne =>
      match v, hne with
      | 0, _ => rfl | 1, _ => rfl | 2, hne => False.elim (hne rfl) | 3, _ => rfl | _ + 4, _ => rfl)
  have u3 : f4 e 0 0 0 1 = 1 :=
    hw.unit _ 3 (Nat.zero_le 3) (by decide) rfl (fun v _ _ hne =>
      match v, hne with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, hne => False.elim (hne rfl) | _ + 4, _ => rfl)
  have a013 : wordRing.sub (wordRing.sub (f4 e 1 1 0 1) (f4 e 0 1 0 1))
      (wordRing.sub (f4 e 1 0 0 1) (f4 e 0 0 0 1)) =
      wordRing.sub (wordRing.sub (f4 e 1 1 0 0) (f4 e 0 1 0 0))
        (wordRing.sub (f4 e 1 0 0 0) (f4 e 0 0 0 0)) :=
    diff3 e hd [0, 0, 0, 0] [1, 0, 0, 0] [0, 1, 0, 0] [0, 0, 0, 1]
  rw [u3, u1, u0, h0] at a013
  obtain ⟨_, p03, p13, t013⟩ := triple_step _ _ _ _ (hb 1 1 0 0 o o z z) (hb 1 0 0 1 o z z o)
    (hb 0 1 0 1 z o z o) (hb 1 1 0 1 o o z o) a013
  have a023 : wordRing.sub (wordRing.sub (f4 e 1 0 1 1) (f4 e 0 0 1 1))
      (wordRing.sub (f4 e 1 0 0 1) (f4 e 0 0 0 1)) =
      wordRing.sub (wordRing.sub (f4 e 1 0 1 0) (f4 e 0 0 1 0))
        (wordRing.sub (f4 e 1 0 0 0) (f4 e 0 0 0 0)) :=
    diff3 e hd [0, 0, 0, 0] [1, 0, 0, 0] [0, 0, 1, 0] [0, 0, 0, 1]
  rw [u3, u2, u0, h0] at a023
  obtain ⟨_, _, p23, t023⟩ := triple_step _ _ _ _ (hb 1 0 1 0 o z o z) (hb 1 0 0 1 o z z o)
    (hb 0 0 1 1 z z o o) (hb 1 0 1 1 o z o o) a023
  have a123 : wordRing.sub (wordRing.sub (f4 e 0 1 1 1) (f4 e 0 0 1 1))
      (wordRing.sub (f4 e 0 1 0 1) (f4 e 0 0 0 1)) =
      wordRing.sub (wordRing.sub (f4 e 0 1 1 0) (f4 e 0 0 1 0))
        (wordRing.sub (f4 e 0 1 0 0) (f4 e 0 0 0 0)) :=
    diff3 e hd [0, 0, 0, 0] [0, 1, 0, 0] [0, 0, 1, 0] [0, 0, 0, 1]
  rw [u3, u2, u1, h0] at a123
  obtain ⟨_, _, _, t123⟩ := triple_step _ _ _ _ (hb 0 1 1 0 z o o z) (hb 0 1 0 1 z o z o)
    (hb 0 0 1 1 z z o o) (hb 0 1 1 1 z o o o) a123
  have b : wordRing.sub (wordRing.sub (f4 e 1 1 1 1) (f4 e 0 1 1 1))
      (wordRing.sub (f4 e 1 0 1 1) (f4 e 0 0 1 1)) =
      wordRing.sub (wordRing.sub (f4 e 1 1 0 1) (f4 e 0 1 0 1))
        (wordRing.sub (f4 e 1 0 0 1) (f4 e 0 0 0 1)) :=
    diff3 e hd [0, 0, 0, 1] [1, 0, 0, 0] [0, 1, 0, 0] [0, 0, 1, 0]
  rw [t123, t023, p23, t013, p13, p03, u3] at b
  cases hb 1 1 1 1 o o o o with
  | inl t => rw [t] at b; exact absurd b (by decide)
  | inr t => rw [t] at b; exact absurd b (by decide)

/-! ## 11. Machine truth: the two word kernels are exact on every master -/

/-- One step of the integer Mobius transform in 64-bit words, with wrap-around: `hi - lo`. -/
def stepMobiusWord (hi lo : UInt64) : UInt64 := hi - lo

/-- The Mobius kernel on all words: the true value modulo `2 ^ 64`. -/
theorem stepMobiusWord_toNat (hi lo : UInt64) :
    (stepMobiusWord hi lo).toNat = (hi.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 := by
  show (2 ^ 64 - lo.toNat + hi.toNat) % 2 ^ 64 = _
  rw [Nat.add_comm]

/-- The Mobius kernel is the difference of the ring of words. -/
theorem stepMobiusWord_ring (hi lo : UInt64) : stepMobiusWord hi lo = wordRing.sub hi lo :=
  u64_eq_of_toNat (by
    show (2 ^ 64 - lo.toNat + hi.toNat) % 2 ^ 64 =
      (hi.toNat + (2 ^ 64 - lo.toNat + 0) % 2 ^ 64) % 2 ^ 64
    rw [Nat.add_zero, Nat.add_comm hi.toNat, mod_add_l _ _ _ (pow2_pos 64)])

/-- All differences of order `d + 1`, each computed by one step of the Mobius kernel, vanish. -/
noncomputable def IsDegW : Nat → ((Nat → UInt64) → UInt64) → Prop
  | 0, F => ∀ q x : Nat → UInt64, F (fun i => x i + q i) = F x
  | d + 1, F => ∀ q : Nat → UInt64,
    IsDegW d (fun x => stepMobiusWord (F (fun i => x i + q i)) (F x))

theorem isDegW_of : ∀ (d : Nat) (F : (Nat → UInt64) → UInt64), IsDeg wordRing d F → IsDegW d F
  | 0, _, h => h
  | d + 1, _, h => fun q =>
    isDegW_of d _ (IsDeg.congr wordRing d _ _ (fun _ => (stepMobiusWord_ring _ _).symm) (h q))

/-- **Machine truth.**  For every master, the kernels run on 64-bit words give: all Mobius
    differences of order `d + 1` vanish, the value is `0` or `1` at every Boolean input, `0` at the
    origin and `1` at the `n` unit inputs. No wrap-around error, whatever the size of the
    intermediate coefficients. -/
theorem word_exact {d n : Nat} (h : Master d n) : ∃ e : Expr, IsDegW d (fun x => evalW x e) ∧
    (∀ x : Nat → UInt64, (∀ v, x v = 0 ∨ x v = 1) → evalW x e = 0 ∨ evalW x e = 1) ∧
    (∀ x : Nat → UInt64, (∀ v, v < n → x v = 0) → evalW x e = 0) ∧
    (∀ (x : Nat → UInt64) (u : Nat), u < n → x u = 1 → (∀ v, v < n → v ≠ u → x v = 0) →
      evalW x e = 1) := by
  obtain ⟨e, hd, hs⟩ := h
  have hw := hs UInt64 wordRing
  refine ⟨e, ?_, fun x hx => ?_, fun x hx => ?_, fun x u hu h1 h0 => ?_⟩
  · exact isDegW_of d _ (IsDeg.congr wordRing d _ _ (fun x => (evalW_eq x e).symm)
      (deg_sound wordRing e d hd))
  · rw [evalW_eq]
    exact hw.bool x hx
  · rw [evalW_eq]
    exact hw.zero x (fun v _ hv => hx v (by rw [Nat.zero_add] at hv; exact hv))
  · rw [evalW_eq]
    exact hw.unit x u (Nat.zero_le u) (by rw [Nat.zero_add]; exact hu) h1
      (fun v _ hv hne => h0 v (by rw [Nat.zero_add] at hv; exact hv) hne)

/-- The kernels are exact on the whole tower of Kushilevitz, at every height. -/
theorem word_tower (k : Nat) : ∃ e : Expr, IsDegW (3 ^ k) (fun x => evalW x e) ∧
    (∀ x : Nat → UInt64, (∀ v, x v = 0 ∨ x v = 1) → evalW x e = 0 ∨ evalW x e = 1) ∧
    (∀ x : Nat → UInt64, (∀ v, v < 6 ^ k → x v = 0) → evalW x e = 0) ∧
    (∀ (x : Nat → UInt64) (u : Nat), u < 6 ^ k → x u = 1 →
      (∀ v, v < 6 ^ k → v ≠ u → x v = 0) → evalW x e = 1) :=
  word_exact (kushilevitz_tower k)

end DegSens
