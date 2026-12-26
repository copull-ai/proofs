set_option genInjectivity false

/-!
# An integer polynomial with a sparse square

Natsuki Yamaguchi (Copull)
https://copull.ai
https://github.com/copull-ai/proofs
SPDX-License-Identifier: MIT

A polynomial is specified by its sequence of integer coefficients.
The theorem DenseSquare.finiteExample asserts that all coefficients up
through the degree are nonzero, higher ones are zero, and fewer than
the square root of the degree many coefficients of the square are nonzero.
-/

/-! ## Natural numbers -/

namespace Core.Word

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

theorem le_of_add_le_l (a : Nat) {b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem le_of_add_le_r {a b : Nat} (c : Nat) (h : a + c ≤ b + c) : a ≤ b :=
  le_of_add_le_l c (by rw [Nat.add_comm c a, Nat.add_comm c b]; exact h)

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

/-! ## Algebraic operations and signed pairs -/

namespace Core.Algebra

open Core.Word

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

/-! ## Normal forms for semiring expressions -/

namespace Core.RingNF

open Core.Word
open Core.Algebra

/-- A semiring with a commutative product. -/
structure CSemi (α : Type) extends Semi α where
  mul_comm : ∀ a b, mul a b = mul b a

/-- The natural numbers. -/
def natCSemi : CSemi Nat where
  toSemi := natSemi
  mul_comm := Nat.mul_comm

theorem mul_left_comm {α : Type} (C : CSemi α) (a b c : α) :
    C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

theorem mul4S {α : Type} (C : CSemi α) (a b c d : α) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
  rw [C.mul_assoc, ← C.mul_assoc b c d, C.mul_comm b c, C.mul_assoc c b d, ← C.mul_assoc]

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

end Core.RingNF

/-! ## Integer absolute value -/

namespace Core.ChebBound

open Core.Word
open Core.Algebra

/-- The absolute value of an integer as a natural number. -/
def absI : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

end Core.ChebBound

/-! ## Integer ring laws -/

namespace Core.IntRing

open Core.Word
open Core.Algebra
open Core.ChebBound
open Core.RingNF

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

end Core.IntRing

/-! ## Integer scalars and finite sums -/

namespace DenseSquare

open Core.Word Core.IntRing

theorem zAddA (a b c : Int) : a + b + c = a + (b + c) := add_assoc a b c
theorem zAddC (a b : Int) : a + b = b + a := add_comm a b
theorem zZeroAdd (a : Int) : 0 + a = a := zero_add a
theorem zAddZero (a : Int) : a + 0 = a := intRing.add_zero a
theorem zAddNeg (a : Int) : a + -a = 0 := add_neg a
theorem zAddLC (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← zAddA, zAddC a b, zAddA]

theorem zAddFour (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  rw [zAddA, zAddLC b c, ← zAddA]

theorem zCancel {a b c : Int} (h : a + b = a + c) : b = c :=
  intRing.add_left_cancel h

theorem zMulA (a b c : Int) : a * b * c = a * (b * c) := mul_assoc a b c
theorem zMulC (a b : Int) : a * b = b * a := mul_comm a b
theorem zOneMul (a : Int) : 1 * a = a := one_mul a
theorem zMulOne (a : Int) : a * 1 = a := intRing.mul_one a
theorem zZeroMul (a : Int) : 0 * a = 0 := intRing.zero_mul a
theorem zMulZero (a : Int) : a * 0 = 0 := intRing.mul_zero a
theorem zDistrib (a b c : Int) : a * (b + c) = a * b + a * c :=
  intRing.left_distrib a b c
theorem zRight (a b c : Int) : (a + b) * c = a * c + b * c :=
  intRing.right_distrib a b c

theorem zMulLC (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← zMulA, zMulC a b, zMulA]

theorem zMulNeg (a b : Int) : a * -b = -(a * b) := intRing.mul_neg a b
theorem zNegMul (a b : Int) : -a * b = -(a * b) := intRing.neg_mul a b

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem totalNext (n : Nat) (f : Nat → Int) : total (n+1) f = total n f + f n := rfl

theorem totalEq {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h n (Nat.lt_succ_self _), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem totalZero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, zAddZero, ih]

theorem totalAdd (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => exact (zZeroAdd _).symm
  | succ n ih => rw [total, ih, totalNext, totalNext, zAddFour]

theorem totalMul (n : Nat) (a : Int) (f : Nat → Int) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => exact (zMulZero _).symm
  | succ n ih => rw [total, ih, totalNext, zDistrib]

theorem totalFirst (n : Nat) (f : Nat → Int) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => exact (zZeroAdd _).trans (zAddZero _).symm
  | succ n ih => rw [totalNext (n+1), ih, zAddA, totalNext]

theorem totalFlip (m n : Nat) (f : Nat → Nat → Int) :
    total m (fun i => total n (f i)) =
    total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => exact (totalZero n).symm
  | succ m ih =>
    change total m _ + total n (f m) = total n (fun j => total m (fun i => f i j) + f m j)
    rw [ih, totalAdd]

end DenseSquare

/-! ## Convolution of coefficient sequences -/

namespace DenseSquare
open Core.Word

/-- A series is its sequence of integer coefficients in increasing order. -/
abbrev Series := Nat → Int

def Agree (p q : Series) : Prop := ∀ n, p n = q n

theorem same (p : Series) : Agree p p := fun _ => rfl

theorem Agree.rev {p q : Series} (e : Agree p q) : Agree q p := fun n => (e n).symm

theorem Agree.chain {p q r : Series} (e : Agree p q) (h : Agree q r) :
    Agree p r := fun n => (e n).trans (h n)

def plus (p q : Series) : Series := fun n => p n + q n
def scale (a : Int) (p : Series) : Series := fun n => a * p n
def tail (p : Series) : Series := fun n => p (n+1)
def con (a : Int) : Series := fun n => if n = 0 then a else 0
def unit : Series := con 1

/-- The coefficient of the product is the ordinary finite convolution. -/
def mul (p q : Series) : Series :=
  fun n => total (n+1) (fun i => p i * q (n-i))

theorem mulEq {p q u v : Series} (e : Agree p q) (h : Agree u v) :
    Agree (mul p u) (mul q v) := by
  intro n
  apply totalEq
  intro i _
  rw [e i, h]

theorem mulAtZero (p q : Series) : mul p q 0 = p 0 * q 0 :=
  zZeroAdd _

theorem mulFirst (p q : Series) (n : Nat) :
    mul p q (n+1) = p 0 * q (n+1) + mul (tail p) q n := by
  unfold mul
  rw [totalFirst]
  apply congrArg (p 0 * q (n + 1) + ·)
  apply totalEq
  intro i _
  rw [Nat.succ_sub_succ_eq_sub]
  rfl

theorem stepSub {i n : Nat} (h : i ≤ n) : n.succ - i = (n - i).succ := by
  obtain ⟨k, e⟩ := Nat.le.dest h
  rw [← e, Nat.add_comm i k, subTail, ← Nat.succ_add, subTail]

theorem selfSub (n : Nat) : n - n = 0 := by
  have t := subTail 0 n
  rw [Nat.zero_add] at t
  exact t

theorem mulLast (p q : Series) (n : Nat) :
    mul p q (n+1) = mul p (tail q) n + p (n+1) * q 0 := by
  unfold mul
  rw [totalNext, selfSub]
  apply congrArg (· + p (n+1) * q 0)
  apply totalEq
  intro i hi
  rw [stepSub (Nat.le_of_lt_succ hi)]
  rfl

theorem mulC (p q : Series) : Agree (mul p q) (mul q p) := by
  intro n
  induction n generalizing p q with
  | zero => rw [mulAtZero, mulAtZero, zMulC]
  | succ n ih =>
    rw [mulFirst, mulLast q p, ih, zMulC, zAddC]

theorem mulPlus (p q r : Series) : Agree (mul (plus p q) r) (plus (mul p r) (mul q r)) := by
  intro n
  unfold plus mul
  rw [← totalAdd]
  exact totalEq (fun _ _ => zRight _ _ _)

theorem mulScale (a : Int) (p q : Series) :
    Agree (mul (scale a p) q) (scale a (mul p q)) := by
  intro n
  unfold scale mul
  rw [← totalMul]
  exact totalEq (fun _ _ => zMulA _ _ _)

theorem mulCon (a : Int) (p : Series) : Agree (mul (con a) p) (scale a p) := by
  intro n
  cases n with
  | zero => exact mulAtZero _ _
  | succ n =>
    rw [mulFirst]
    have h : mul (tail (con a)) p n = 0 :=
      Eq.trans (totalEq (g := fun _ => 0) (fun _ _ => zZeroMul _)) (totalZero _)
    rw [h, zAddZero]
    rfl

theorem mulUnit (p : Series) : Agree (mul unit p) p :=
  fun n => (mulCon 1 p n).trans (zOneMul _)

theorem tailMul (p q : Series) :
    Agree (tail (mul p q)) (plus (scale (p 0) (tail q)) (mul (tail p) q)) :=
  mulFirst p q

theorem mulA' (p q r : Series) : Agree (mul (mul p q) r) (mul p (mul q r)) := by
  intro n
  induction n generalizing p with
  | zero => rw [mulAtZero, mulAtZero, mulAtZero, mulAtZero, zMulA]
  | succ n ih =>
    rw [mulFirst, mulAtZero, mulEq (tailMul p q) (same r) n, mulPlus, mulFirst p,
      mulFirst q r, zDistrib, zMulA, zAddA]
    unfold plus
    rw [mulScale, ih]
    rfl

theorem mulLC (p q r : Series) : Agree (mul p (mul q r)) (mul q (mul p r)) :=
  (mulA' p q r).rev.chain ((mulEq (mulC p q) (same r)).chain (mulA' q p r))

theorem mulFour (a b c d : Series) :
    Agree (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) :=
  (mulA' a b _).chain ((mulEq (same a) (mulLC b c d)).chain (mulA' a c _).rev)

end DenseSquare

/-! ## Powers and cancellation -/

namespace DenseSquare
open Core.Word

theorem plusEq {p q r s : Series} (e : Agree p q) (h : Agree r s) :
    Agree (plus p r) (plus q s) := by
  intro n
  unfold plus
  rw [e, h]

theorem scaleEq {p q : Series} (a : Int) (e : Agree p q) :
    Agree (scale a p) (scale a q) := fun n => congrArg (a * ·) (e n)

theorem scaleMul (a : Int) (p q : Series) :
    Agree (mul p (scale a q)) (scale a (mul p q)) :=
  (mulC _ _).chain ((mulScale a q p).chain (scaleEq a (mulC _ _)))

theorem scalePair (a b : Int) (p q : Series) :
    Agree (mul (scale a p) (scale b q)) (scale (a*b) (mul p q)) := by
  intro n
  rw [mulScale]
  change a * mul p (scale b q) n = (a*b) * mul p q n
  rw [scaleMul, zMulA]
  rfl

theorem unitRight (p : Series) : Agree (mul p unit) p := (mulC _ _).chain (mulUnit _)

/-- A formal series with constant coefficient one can be cancelled. -/
theorem cancel {p q u : Series} (hu : u 0 = 1) (h : Agree (mul p u) (mul q u)) :
    Agree p q := by
  intro n
  induction n generalizing p q with
  | zero =>
    have e := h 0
    rw [mulAtZero, mulAtZero, hu, zMulOne, zMulOne] at e
    exact e
  | succ n ih =>
    have e := h 0
    rw [mulAtZero, mulAtZero, hu, zMulOne, zMulOne] at e
    apply ih (p := tail p) (q := tail q)
    intro i
    have t := h (i+1)
    rw [mulFirst, mulFirst, e] at t
    exact zCancel t

def power (p : Series) : Nat → Series
  | 0 => unit
  | n+1 => mul (power p n) p

theorem powerNext (p : Series) (n : Nat) : Agree (power p (n+1)) (mul (power p n) p) :=
  same _

theorem powerOne (p : Series) : Agree (power p 1) p := mulUnit p

theorem powerEq {p q : Series} (e : Agree p q) (n : Nat) :
    Agree (power p n) (power q n) := by
  induction n with
  | zero => exact same _
  | succ n ih => exact mulEq ih e

theorem powerConst {p : Series} (e : p 0 = 1) (n : Nat) : power p n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powerNext, mulAtZero, ih, e, zOneMul]

theorem powerAdd (p : Series) (a b : Nat) :
    Agree (mul (power p a) (power p b)) (power p (a+b)) := by
  induction b with
  | zero => exact unitRight _
  | succ b ih =>
    exact (mulA' _ _ _).rev.chain (mulEq ih (same _))

theorem powerMul (p q : Series) (n : Nat) :
    Agree (mul (power p n) (power q n)) (power (mul p q) n) := by
  induction n with
  | zero => exact mulUnit _
  | succ n ih =>
    exact (mulFour _ _ _ _).chain (mulEq ih (same _))

def many (n : Nat) (p : Nat → Series) : Series := fun k => total n (fun i => p i k)

theorem manyNext (n : Nat) (p : Nat → Series) :
    Agree (many (n+1) p) (plus (many n p) (p n)) := same _

theorem manyEq {n : Nat} {p q : Nat → Series} (e : ∀ i, i < n → Agree (p i) (q i)) :
    Agree (many n p) (many n q) := fun k => totalEq (fun i h => e i h k)

theorem manyMul (n : Nat) (p : Nat → Series) (q : Series) :
    Agree (mul (many n p) q) (many n (fun i => mul (p i) q)) := by
  induction n with
  | zero =>
    intro k
    exact Eq.trans (totalEq (g := fun _ => 0) (fun _ _ => zZeroMul _)) (totalZero _)
  | succ n ih => exact (mulPlus _ _ _).chain (plusEq ih (same _))

theorem mulMany (n : Nat) (q : Series) (p : Nat → Series) :
    Agree (mul q (many n p)) (many n (fun i => mul q (p i))) :=
  (mulC _ _).chain ((manyMul n p q).chain (manyEq (fun _ _ => mulC _ _)))

end DenseSquare

/-! ## Shifts of a coefficient sequence -/

namespace DenseSquare
open Core.Word

/-- Multiplication by a single power of the variable. -/
def shift (d : Nat) (p : Series) : Series := fun n => if d ≤ n then p (n-d) else 0
def mono (d : Nat) : Series := shift d unit
def bin (d : Nat) (u : Int) : Series := plus unit (scale u (mono d))
def minus (d : Nat) : Series := bin d (-1)
def positive (d : Nat) : Series := bin d 1

theorem shiftAbove {d n : Nat} (p : Series) (h : d ≤ n) : shift d p n = p (n-d) :=
  ite_t h _ _

theorem shiftBelow {d n : Nat} (p : Series) (h : n < d) : shift d p n = 0 :=
  ite_f (Nat.not_le_of_lt h) _ _

theorem shiftNext (d n : Nat) (p : Series) : shift (d+1) p (n+1) = shift d p n := by
  cases Nat.lt_or_ge n d with
  | inl h => rw [shiftBelow _ (Nat.succ_lt_succ h), shiftBelow _ h]
  | inr h => rw [shiftAbove _ (Nat.succ_le_succ h), shiftAbove _ h, Nat.succ_sub_succ_eq_sub]

theorem shiftZ (p : Series) : Agree (shift 0 p) p :=
  fun _ => shiftAbove _ (Nat.zero_le _)

theorem shiftEq {p q : Series} (e : Agree p q) (d : Nat) :
    Agree (shift d p) (shift d q) := by
  intro n
  unfold shift
  rw [e]

theorem shiftAdd (a b : Nat) (p : Series) :
    Agree (shift a (shift b p)) (shift (a+b) p) := by
  intro n
  induction a generalizing n with
  | zero => rw [shiftZ, Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    cases n with
    | zero => rw [shiftBelow _ (Nat.succ_pos _), shiftBelow _ (Nat.succ_pos _)]
    | succ n => rw [shiftNext, shiftNext, ih]

theorem mulShift (d : Nat) (p q : Series) :
    Agree (mul (shift d p) q) (shift d (mul p q)) := by
  intro n
  induction d generalizing n with
  | zero => rw [mulEq (shiftZ p) (same q) n, shiftZ]
  | succ d ih =>
    cases n with
    | zero =>
      rw [mulAtZero, shiftBelow _ (Nat.succ_pos _), zZeroMul, shiftBelow _ (Nat.succ_pos _)]
    | succ n =>
      have h : Agree (tail (shift (d+1) p)) (shift d p) := fun i => shiftNext d i p
      rw [mulFirst, shiftBelow _ (Nat.succ_pos _), zZeroMul, zZeroAdd,
        mulEq h (same q) n, ih, shiftNext]

theorem monoMul (d : Nat) (p : Series) : Agree (mul (mono d) p) (shift d p) :=
  (mulShift d unit p).chain (shiftEq (mulUnit p) d)

theorem monoAdd (a b : Nat) : Agree (mul (mono a) (mono b)) (mono (a+b)) :=
  (monoMul a (mono b)).chain (shiftAdd a b unit)

theorem unitNZ {n : Nat} (h : 0 < n) : unit n = 0 :=
  ite_f (Nat.ne_of_gt h) _ _

theorem binConst {d : Nat} (u : Int) (h : 0 < d) : bin d u 0 = 1 := by
  change (1 : Int) + u * shift d unit 0 = 1
  rw [shiftBelow _ h, zMulZero, zAddZero]

theorem binMul (d : Nat) (u : Int) (p : Series) (n : Nat) :
    mul (bin d u) p n = p n + u * shift d p n := by
  unfold bin
  rw [mulPlus]
  unfold plus
  rw [mulUnit, mulScale]
  unfold scale
  rw [monoMul]

theorem mulBin (d : Nat) (u : Int) (p : Series) (n : Nat) :
    mul p (bin d u) n = p n + u * shift d p n :=
  (mulC _ _ n).trans (binMul d u p n)

theorem mulMinus (d : Nat) (p : Series) (n : Nat) :
    mul p (minus d) n = p n + -shift d p n := by
  unfold minus
  rw [mulBin, zNegMul, zOneMul]

theorem mulPositive (d : Nat) (p : Series) (n : Nat) :
    mul p (positive d) n = p n + shift d p n := by
  unfold positive
  rw [mulBin, zOneMul]

end DenseSquare

/-! ## Finite geometric sums -/

namespace DenseSquare
open Core.Word

def geom (d r : Nat) : Series := many r (fun i => mono (d*i))

theorem minusAt (d n : Nat) : minus d n = unit n + -mono d n := by
  change unit n + (-1 : Int) * mono d n = _
  rw [zNegMul, zOneMul]

theorem monoAt (d n : Nat) : mono d n = if n = d then 1 else 0 := by
  cases Nat.lt_or_ge n d with
  | inl h => rw [ite_f (Nat.ne_of_lt h)]; exact shiftBelow unit h
  | inr h =>
    unfold mono
    rw [shiftAbove _ h]
    cases Nat.lt_or_ge d n with
    | inl t =>
      obtain ⟨k,hk⟩ := Nat.le.dest t
      have e : 0 < n-d := by
        rw [← hk, Nat.succ_add, Nat.add_comm d k, ← Nat.succ_add, subTail]
        exact Nat.succ_pos _
      rw [unitNZ e, ite_f (Nat.ne_of_gt t)]
    | inr t =>
      rw [Nat.le_antisymm h t, selfSub, ite_t rfl]
      rfl

theorem monoZero : Agree (mono 0) unit := shiftZ _

theorem monoMinus (d a : Nat) (k : Nat) :
    mul (mono a) (minus d) k = mono a k + -mono (a+d) k := by
  rw [mulMinus, ← monoMul, monoAdd, Nat.add_comm d a]

theorem geomStep (d r : Nat) :
    Agree (geom d (r+1)) (plus (geom d r) (mono (d*r))) := manyNext r _

theorem geomMul (d r : Nat) : Agree (mul (geom d r) (minus d)) (minus (d*r)) := by
  intro k
  induction r with
  | zero =>
    have e : mul (geom d 0) (minus d) k = 0 :=
      Eq.trans (totalEq (g := fun _ => 0) (fun _ _ => zZeroMul _)) (totalZero _)
    rw [e, Nat.mul_zero, minusAt, monoZero, zAddNeg]
  | succ r ih =>
    rw [mulEq (geomStep d r) (same _) k, mulPlus]
    unfold plus
    rw [ih, minusAt, monoMinus, Nat.mul_succ, minusAt, zAddA,
      ← zAddA (-mono (d*r) k), zAddC (-mono (d*r) k), zAddNeg, zZeroAdd]

theorem geomPair {d : Nat} (hd : 0 < d) (r s : Nat) :
    Agree (mul (geom d r) (geom (d*r) s)) (geom d (r*s)) := by
  apply cancel (u := minus d) (binConst (-1) hd)
  intro k
  rw [mulA', mulLC, mulC (geom (d*r) s) (mul (geom d r) (minus d))]
  have e := mulEq (same (geom (d*r) s)) (geomMul d r)
  rw [mulC (mul (geom d r) (minus d)), e, geomMul, geomMul, mulA]

def flat (r : Nat) : Series := fun n => if n < r then 1 else 0

theorem flatIn {n r : Nat} (h : n < r) : flat r n = 1 := ite_t h _ _
theorem flatOut {n r : Nat} (h : r ≤ n) : flat r n = 0 :=
  ite_f (Nat.not_lt_of_ge h) _ _

theorem flatStep (r : Nat) : Agree (flat (r+1)) (plus (flat r) (mono r)) := by
  intro n
  unfold plus
  rw [monoAt]
  cases Nat.lt_or_ge n r with
  | inl h => rw [flatIn (Nat.lt_succ_of_lt h), flatIn h, ite_f (Nat.ne_of_lt h), zAddZero]
  | inr h =>
    rw [flatOut h, zZeroAdd]
    cases Nat.lt_or_ge r n with
    | inl t => rw [flatOut t, ite_f (Nat.ne_of_gt t)]
    | inr t => rw [Nat.le_antisymm h t, flatIn (Nat.lt_succ_self _), ite_t rfl]

theorem geomFlat (r : Nat) : Agree (geom 1 r) (flat r) := by
  induction r with
  | zero => exact fun _ => (flatOut (Nat.zero_le _)).symm
  | succ r ih =>
    have h := geomStep 1 r
    rw [Nat.one_mul] at h
    exact h.chain ((plusEq ih (same _)).chain (flatStep r).rev)

end DenseSquare

/-! ## Support on a finite arithmetic progression -/

namespace DenseSquare
open Core.Word

theorem totalWitness {f : Nat → Int} {n : Nat} (h : total n f ≠ 0) :
    ∃ k, k < n ∧ f k ≠ 0 := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    cases decEq (f n) 0 with
    | isFalse e => exact ⟨n, Nat.lt_succ_self _, e⟩
    | isTrue e =>
      rw [totalNext, e, zAddZero] at h
      obtain ⟨k, hk, t⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, t⟩

theorem manyWitness {f : Nat → Series} {n k : Nat} (h : many n f k ≠ 0) :
    ∃ i, i < n ∧ f i k ≠ 0 := totalWitness h

theorem mulWitness {p q : Series} {n : Nat} (h : mul p q n ≠ 0) :
    ∃ i j, n = i + j ∧ p i ≠ 0 ∧ q j ≠ 0 := by
  obtain ⟨i,hi,t⟩ := totalWitness (f := fun i => p i * q (n-i)) h
  exact ⟨i,n-i,((Nat.add_comm i (n-i)).trans (putBack (Nat.le_of_lt_succ hi))).symm,
    fun e => t ((congrArg (· * q (n-i)) e).trans (zZeroMul _)),
    fun e => t ((congrArg (p i * ·) e).trans (zMulZero _))⟩

/-- All indices with nonzero coefficient lie among 0, d, ..., bd. -/
def Stride (d b : Nat) (p : Series) : Prop :=
  ∀ n, p n ≠ 0 → ∃ j, j ≤ b ∧ n = d*j

theorem unitIndex {n : Nat} (h : unit n ≠ 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact False.elim (h (unitNZ (Nat.succ_pos _)))

theorem monoIndex {n d : Nat} (h : mono d n ≠ 0) : n = d := by
  cases decEq n d with
  | isTrue e => exact e
  | isFalse e => exact False.elim (h ((monoAt d n).trans (ite_f e _ _)))

theorem unitStride (d : Nat) : Stride d 0 unit :=
  fun _ h => ⟨0, Nat.le_refl _, unitIndex h⟩

theorem binStride (d : Nat) (z : Int) : Stride d 1 (bin d z) := by
  intro n h
  cases decEq (mono d n) 0 with
  | isFalse e => exact ⟨1, Nat.le_refl _, (monoIndex e).trans (Nat.mul_one d).symm⟩
  | isTrue e =>
    change unit n + z * mono d n ≠ 0 at h
    rw [e, zMulZero, zAddZero] at h
    exact ⟨0,Nat.zero_le _,unitIndex h⟩

theorem geomStride (d r : Nat) : Stride d (r-1) (geom d r) := by
  intro n h
  obtain ⟨i,hi,t⟩ := manyWitness (f := fun i => mono (d*i)) h
  exact ⟨i, Nat.le_pred_of_lt hi, monoIndex t⟩

theorem Stride.mulIt {a b d : Nat} {p q : Series} (e : Stride d a p) (h : Stride d b q) :
    Stride d (a+b) (mul p q) := by
  intro n hh
  obtain ⟨i,j,hij,u,v⟩ := mulWitness hh
  obtain ⟨k,hk,h1⟩ := e i u
  obtain ⟨l,hl,h2⟩ := h j v
  exact ⟨k+l,Nat.add_le_add hk hl,by rw [hij,h1,h2,Nat.mul_add]⟩

theorem Stride.powerIt {a d : Nat} {p : Series} (e : Stride d a p) (b : Nat) :
    Stride d (a*b) (power p b) := by
  induction b with
  | zero => exact unitStride _
  | succ b ih =>
    rw [Nat.mul_succ]
    exact ih.mulIt e

theorem Stride.raise {d m b : Nat} {p : Series} (e : Stride (d*m) b p) :
    Stride d (m*b) p := by
  intro n h
  obtain ⟨j,hj,h1⟩ := e n h
  exact ⟨m*j, Nat.mul_le_mul_left m hj, h1.trans (mulA _ _ _)⟩

theorem Stride.toDegree {d b : Nat} {p : Series} (e : Stride d b p) {n : Nat}
    (h : p n ≠ 0) : n ≤ d*b := by
  obtain ⟨j,hj,h1⟩ := e n h
  rw [h1]
  exact Nat.mul_le_mul_left _ hj

theorem binPowerStride (d a : Nat) (z : Int) : Stride d a (power (bin d z) a) := by
  have h := (binStride d z).powerIt a
  rw [Nat.one_mul] at h
  exact h

end DenseSquare

/-! ## One factor of the construction -/

namespace DenseSquare
open Core.Word

/-- One step in the chain of geometric sums. -/
def axis (d r a t u : Nat) : Series :=
  mul (power (positive d) a) (mul (power (minus d) t) (power (geom d r) u))

def numer (d a b : Nat) : Series := mul (power (positive d) a) (power (minus d) b)

def Clears (p q i r : Series) : Prop := Agree (mul (mul p q) i) r

theorem mulRC (a b c : Series) : Agree (mul (mul a b) c) (mul (mul a c) b) :=
  (mulA' _ _ _).chain ((mulEq (same a) (mulC b c)).chain (mulA' _ _ _).rev)

theorem Clears.cons {p q r s i j x y : Series}
    (h : Clears p q i (mul x j)) (g : Clears r s j y) :
    Clears (mul p r) (mul q s) i (mul x y) := by
  intro n
  rw [mulEq (mulFour p r q s) (same i) n, mulRC (mul p q) (mul r s) i,
    mulEq h (same (mul r s)) n, mulA', mulEq (same x) (mulC j (mul r s)) n,
    mulEq (same x) g n]

theorem geomPower (d r u : Nat) :
    Agree (mul (power (minus d) u) (power (geom d r) u)) (power (minus (d*r)) u) :=
  (mulC _ _).chain ((powerMul _ _ _).chain (powerEq (geomMul d r) _))

theorem axisClear {a b i t u : Nat} (d r : Nat) (e : t + (a+i) = b+u) :
    Clears (axis d r a t u) (power (minus d) a) (power (minus d) i)
      (mul (numer d a b) (power (minus (d*r)) u)) := by
  let v := minus d
  let g := power (geom d r) u
  let y := power (positive d) a
  have eq : Agree (mul (power v t) (mul (power v a) (power v i)))
      (mul (power v b) (power v u)) := by
    intro n
    rw [mulEq (same (power v t)) (powerAdd v a i) n, powerAdd, e, powerAdd]
  have z : Agree (mul (mul (power v t) g) (mul (power v a) (power v i)))
      (mul (power v b) (power (minus (d*r)) u)) :=
    (mulRC _ _ _).chain ((mulEq eq (same g)).chain
      ((mulA' _ _ _).chain (mulEq (same _) (geomPower _ _ _))))
  exact (mulA' _ _ _).chain ((mulA' _ _ _).chain
    ((mulEq (same y) z).chain (mulA' _ _ _).rev))

theorem finishClear {w t b : Nat} (d : Nat) (h : t+w = b) :
    Clears (power (minus d) t) unit (power (minus d) w) (power (minus d) b) :=
  (mulEq (unitRight _) (same _)).chain (h ▸ powerAdd _ _ _)

theorem axisStride (d r a t u : Nat) :
    Stride d (a + (t + (r-1)*u)) (axis d r a t u) :=
  (binPowerStride d a 1).mulIt
    ((binPowerStride d t (-1)).mulIt ((geomStride d r).powerIt u))

theorem numerPair (d a b x y : Nat) :
    Agree (mul (numer d a b) (numer d x y)) (numer d (a+x) (b+y)) :=
  (mulFour _ _ _ _).chain (mulEq (powerAdd _ _ _) (powerAdd _ _ _))

theorem mulHead {p q : Series} (e : p 0 = 1) (h : q 0 = 1) :
    mul p q 0 = 1 := by rw [mulAtZero, e, h, zOneMul]

end DenseSquare

/-! ## The three scales and exponents -/

namespace DenseSquare
open Core.Word

/-- The three bases and their product. -/
def q : Nat := 36500000
def r : Nat := 1722000000
def s : Nat := 1083000000
def qr : Nat := q*r
def period : Nat := qr*s

/-- Level one describes p, and level two describes its square. -/
def alpha (i : Nat) : Nat := 2*i
def beta (m i j : Nat) : Nat := 69*m + 2*j - 3*i
def gamma (m i j : Nat) : Nat := 51*m - (i+4*j)
def carryX (m i : Nat) : Nat := alpha i - m
def carryY (m i j : Nat) : Nat := beta m i j + carryX m i - 70*m
def carryZ (m i j : Nat) : Nat := gamma m i j + carryY m i j - 42*m

def firstAxis (m i : Nat) : Series :=
  axis 1 q (alpha i) (m - alpha i) (carryX m i)
def secondAxis (m i j : Nat) : Series :=
  axis q r (beta m i j) (70*m - (beta m i j + carryX m i)) (carryY m i j)
def thirdAxis (m i j : Nat) : Series :=
  axis qr s (gamma m i j) (42*m - (gamma m i j + carryY m i j)) (carryZ m i j)
def lastAxis (m i j : Nat) : Series :=
  power (minus period) (9*m - carryZ m i j)

def term (m i j : Nat) : Series :=
  mul (firstAxis m i)
    (mul (secondAxis m i j) (mul (thirdAxis m i j) (lastAxis m i j)))

def denominator (m i j : Nat) : Series :=
  mul (power (minus 1) (alpha i))
    (mul (power (minus q) (beta m i j))
      (mul (power (minus qr) (gamma m i j)) unit))

def numerator (m i j : Nat) : Series :=
  mul (numer 1 (alpha i) m)
    (mul (numer q (beta m i j) (70*m))
      (mul (numer qr (gamma m i j) (42*m)) (power (minus period) (9*m))))

theorem splitNat (b a : Nat) : b-a+a = b+(a-b) := by
  cases Nat.le_total a b with
  | inl h => rw [putBack h, sub_eq_zero_of_le_w h, Nat.add_zero]
  | inr h => rw [sub_eq_zero_of_le_w h, Nat.zero_add, Nat.add_comm b, putBack h]

theorem termClear {m i j : Nat} (h : carryZ m i j ≤ 9*m) :
    Agree (mul (term m i j) (denominator m i j)) (numerator m i j) := by
  have a : Clears (firstAxis m i) (power (minus 1) (alpha i)) unit
      (mul (numer 1 (alpha i) m) (power (minus q) (carryX m i))) :=
    axisClear 1 q (i := 0) (splitNat _ _)
  have b : Clears (secondAxis m i j) (power (minus q) (beta m i j))
      (power (minus q) (carryX m i))
      (mul (numer q (beta m i j) (70*m)) (power (minus qr) (carryY m i j))) :=
    axisClear q r (splitNat _ _)
  have c : Clears (thirdAxis m i j) (power (minus qr) (gamma m i j))
      (power (minus qr) (carryY m i j))
      (mul (numer qr (gamma m i j) (42*m)) (power (minus period) (carryZ m i j))) :=
    axisClear qr s (splitNat _ _)
  have d : Clears (lastAxis m i j) unit (power (minus period) (carryZ m i j))
      (power (minus period) (9*m)) := finishClear period (putBack h)
  exact (unitRight _).rev.chain (a.cons (b.cons (c.cons d)))

theorem denominatorHead (m i j : Nat) : denominator m i j 0 = 1 :=
  mulHead (powerConst (binConst (-1) (Nat.succ_pos 0)) _)
    (mulHead (powerConst (binConst (-1) (show 0 < q from Nat.succ_pos _)) _)
      (mulHead (powerConst (binConst (-1) (show 0 < qr from Nat.succ_pos _)) _) rfl))

/-- The formula for each exponent after addition of the two indices. -/
theorem sumDiff {x y u v : Nat} (h : y ≤ x) (g : v ≤ u) :
    (x-y) + (u-v) = x+u-(y+v) := by
  have e : x-y + (u-v) + (y+v) = x+u := by
    rw [Nat.add_assoc, ← Nat.add_assoc (u-v), Nat.add_comm (u-v) y, Nat.add_assoc y,
      ← Nat.add_assoc, putBack h, putBack g]
  exact ((congrArg (· - (y+v)) e).symm.trans (subTail _ _)).symm

theorem betaAdd {i j k l : Nat} (h : 3*i ≤ 69*1+2*j) (g : 3*k ≤ 69*1+2*l) :
    beta 1 i j + beta 1 k l = beta 2 (i+k) (j+l) := by
  unfold beta
  rw [sumDiff h g, Nat.mul_add 3, Nat.mul_add 2, Nat.add_assoc,
    ← Nat.add_assoc (2*j), Nat.add_comm (2*j) (69*1), Nat.add_assoc (69*1) (2*j),
    ← Nat.add_assoc]

theorem gammaAdd {i j k l : Nat} (h : i+4*j ≤ 51*1) (g : k+4*l ≤ 51*1) :
    gamma 1 i j + gamma 1 k l = gamma 2 (i+k) (j+l) := by
  unfold gamma
  rw [sumDiff h g, Nat.mul_add 4, Nat.add_assoc i, ← Nat.add_assoc (4*j),
    Nat.add_comm (4*j) k, Nat.add_assoc k, ← Nat.add_assoc i]

end DenseSquare

/-! ## Bounds for the exponents -/

namespace DenseSquare

def through (b : Nat → Bool) : Nat → Bool
  | 0 => b 0
  | n+1 => through b n && b (n+1)

theorem throughAt {b : Nat → Bool} {n i : Nat} (e : through b n = true) (h : i ≤ n) :
    b i = true := by
  induction n with
  | zero =>
    rw [Nat.le_antisymm h (Nat.zero_le _)]
    exact e
  | succ n ih =>
    rw [through] at e
    cases Nat.lt_or_ge i (n+1) with
    | inl h => exact ih (Core.RingNF.andb e).1 (Nat.le_of_lt_succ h)
    | inr g => rw [Nat.le_antisymm h g]; exact (Core.RingNF.andb e).2

def rectangle (n m : Nat) (b : Nat → Nat → Bool) : Bool :=
  through (fun i => through (b i) m) n

theorem rectangleAt {b : Nat → Nat → Bool} {n m i j : Nat}
    (e : rectangle n m b = true) (hi : i ≤ n) (hj : j ≤ m) : b i j = true :=
  throughAt (throughAt (b := fun i => through (b i) m) e hi) hj

def singleTest (i j : Nat) : Bool :=
  decide (3*i ≤ 69*1+2*j) && (decide (i+4*j ≤ 51*1) && decide (carryZ 1 i j ≤ 9*1))

theorem singleTable : rectangle 23 7 singleTest = true := by decide +kernel

theorem singleBounds {i j : Nat} (hi : i ≤ 23) (hj : j ≤ 7) :
    3*i ≤ 69*1+2*j ∧ i+4*j ≤ 51*1 ∧ carryZ 1 i j ≤ 9*1 := by
  have t := Core.RingNF.andb (rectangleAt singleTable hi hj)
  have f := Core.RingNF.andb t.2
  exact ⟨of_decide_eq_true t.1, of_decide_eq_true f.1, of_decide_eq_true f.2⟩

theorem doubleTable : rectangle 46 14 (fun i j => decide (carryZ 2 i j ≤ 9*2)) = true := by
  decide +kernel

theorem doubleBound {i j : Nat} (hi : i ≤ 46) (hj : j ≤ 14) :
    carryZ 2 i j ≤ 9*2 := of_decide_eq_true (rectangleAt doubleTable hi hj)

end DenseSquare

/-! ## Multiplication of summands -/

namespace DenseSquare
open Core.Word

theorem joinPair {a b c d f g : Series}
    (e : Agree (mul a c) f) (h : Agree (mul b d) g) :
    Agree (mul (mul a b) (mul c d)) (mul f g) :=
  (mulFour a b c d).chain (mulEq e h)

theorem powerPair {a b c : Nat} (p : Series) (e : a+b = c) :
    Agree (mul (power p a) (power p b)) (power p c) := by
  rw [← e]
  exact powerAdd p a b

theorem numerSum {a b c : Nat} (d f : Nat) (e : a+b = c) :
    Agree (mul (numer d a f) (numer d b f)) (numer d c (f+f)) := by
  rw [← e]
  exact numerPair d a f b f

theorem alphaSum (i k : Nat) : alpha i + alpha k = alpha (i+k) := (Nat.mul_add _ _ _).symm

theorem denomProduct {i j k l : Nat}
    (hb : beta 1 i j + beta 1 k l = beta 2 (i+k) (j+l))
    (hc : gamma 1 i j + gamma 1 k l = gamma 2 (i+k) (j+l)) :
    Agree (mul (denominator 1 i j) (denominator 1 k l)) (denominator 2 (i+k) (j+l)) :=
  joinPair (powerPair (minus 1) (alphaSum i k)) (joinPair (powerPair (minus q) hb)
    (joinPair (powerPair (minus qr) hc) (mulUnit unit)))

theorem numerProduct {i j k l : Nat}
    (hb : beta 1 i j + beta 1 k l = beta 2 (i+k) (j+l))
    (hc : gamma 1 i j + gamma 1 k l = gamma 2 (i+k) (j+l)) :
    Agree (mul (numerator 1 i j) (numerator 1 k l)) (numerator 2 (i+k) (j+l)) :=
  joinPair (numerSum 1 1 (alphaSum i k)) (joinPair (numerSum q 70 hb)
    (joinPair (numerSum qr 42 hc) (powerAdd (minus period) 9 9)))

/-- The product of two summands without their scalar coefficients depends
only on the two index sums. -/
theorem termProduct {i j k l : Nat} (hi : i ≤ 23) (hj : j ≤ 7)
    (hk : k ≤ 23) (hl : l ≤ 7) :
    Agree (mul (term 1 i j) (term 1 k l)) (term 2 (i+k) (j+l)) := by
  obtain ⟨b1,c1,h1⟩ := singleBounds hi hj
  obtain ⟨b2,c2,h2⟩ := singleBounds hk hl
  have hb := betaAdd b1 b2
  have hc := gammaAdd c1 c2
  have g : carryZ 2 (i+k) (j+l) ≤ 9*2 :=
    doubleBound (Nat.add_le_add hi hk) (Nat.add_le_add hj hl)
  apply cancel (denominatorHead 2 (i+k) (j+l))
  exact (mulEq (same _) (denomProduct hb hc).rev).chain
    ((joinPair (termClear h1) (termClear h2)).chain
      ((numerProduct hb hc).chain (termClear g).rev))

end DenseSquare

/-! ## Regrouping the square by index sums -/

namespace DenseSquare
open Core.Word

theorem totalAt {n t : Nat} {f : Nat → Int} (h : t < n)
    (e : ∀ i, i < n → i ≠ t → f i = 0) : total n f = f t := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero t h)
  | succ n ih =>
    rw [totalNext]
    cases Nat.lt_or_ge t n with
    | inl a =>
      rw [ih a (fun i g => e i (Nat.lt_succ_of_lt g)), e n (Nat.lt_succ_self _)
        (Nat.ne_of_gt a), zAddZero]
    | inr a =>
      have eq := Nat.le_antisymm (Nat.le_of_lt_succ h) a
      have g : total n f = 0 :=
        (totalEq (g := fun _ => 0) (fun i hi =>
          e i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi a)))).trans (totalZero n)
      rw [g, zZeroAdd, eq]

def selectSum (c : Nat → Int) (t i j : Nat) : Int :=
  if i+j = t then c i * c j else 0

def gathered (n : Nat) (c : Nat → Int) (t : Nat) : Int :=
  total (n+1) (fun i => total (n+1) (selectSum c t i))

def combine (n : Nat) (c : Nat → Int) (f : Nat → Series) : Series :=
  many (n+1) (fun i => scale (c i) (f i))

theorem totalRight (n : Nat) (f : Nat → Int) (a : Int) :
    total n (fun i => f i * a) = total n f * a :=
  (totalEq (g := fun i => a * f i) (fun _ _ => zMulC _ _)).trans
    ((totalMul n a f).trans (zMulC _ _))

theorem selectAt (n i j : Nat) (c : Nat → Int) (v : Nat → Int)
    (hi : i < n+1) (hj : j < n+1) :
    c i * c j * v (i+j) =
    total (n+n+1) (fun t => selectSum c t i j * v t) := by
  have ht := Nat.succ_le_succ (Nat.add_le_add (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj))
  rw [totalAt (t := i+j) ht]
  · unfold selectSum
    rw [ite_t rfl]
  · intro t _ h
    unfold selectSum
    rw [ite_f (Ne.symm h), zZeroMul]

theorem regroup (n : Nat) (c : Nat → Int) (v : Nat → Int) :
    total (n+1) (fun i => total (n+1) (fun j => c i * c j * v (i+j))) =
    total (n+n+1) (fun t => gathered n c t * v t) := by
  let f := fun i j t => selectSum c t i j * v t
  have h (i : Nat) (hi : i < n+1) :
      total (n+1) (fun j => c i * c j * v (i+j)) =
      total (n+n+1) (fun t => total (n+1) (fun j => f i j t)) :=
    (totalEq (fun j hj => selectAt n i j c v hi hj)).trans (totalFlip _ _ (f i))
  refine (totalEq h).trans ?_
  rw [totalFlip]
  apply totalEq
  intro t _
  unfold gathered
  rw [← totalRight]
  exact totalEq (fun i _ => totalRight _ (selectSum c t i) _)

theorem combineProduct {n : Nat} {f g h : Nat → Series} (c : Nat → Int)
    (e : ∀ i, i ≤ n → ∀ j, j ≤ n → Agree (mul (f i) (g j)) (h (i+j))) :
    Agree (mul (combine n c f) (combine n c g)) (combine (n+n) (gathered n c) h) := by
  unfold combine
  refine (manyMul _ _ _).chain ?_
  have step (i : Nat) (hi : i < n+1) :
      Agree (mul (scale (c i) (f i)) (many (n+1) (fun j => scale (c j) (g j))))
        (many (n+1) (fun j => scale (c i * c j) (h (i+j)))) := by
    refine (mulMany _ _ _).chain (manyEq ?_)
    intro j hj
    exact (scalePair _ _ _ _).chain
      (scaleEq _ (e i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)))
  exact (manyEq step).chain (fun k => regroup n c (fun t => h t k))

theorem combineWitness {n : Nat} {c : Nat → Int} {f : Nat → Series} {k : Nat}
    (h : combine n c f k ≠ 0) : ∃ i, i ≤ n ∧ c i ≠ 0 ∧ f i k ≠ 0 := by
  obtain ⟨i,hi,t⟩ := manyWitness (f := fun i => scale (c i) (f i)) h
  exact ⟨i, Nat.le_of_lt_succ hi,
    fun e => t ((congrArg (· * f i k) e).trans (zZeroMul _)),
    fun e => t ((congrArg (c i * ·) e).trans (zMulZero _))⟩

end DenseSquare

/-! ## Cancellation in a truncated binomial series -/

namespace DenseSquare
open Core.Word

/-- Coefficients of the truncated series for the square root of 1+4t. -/
def coeff : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => -2
  | 3 => 4
  | 4 => -10
  | 5 => 28
  | 6 => -84
  | 7 => 264
  | 8 => -858
  | 9 => 2860
  | 10 => -9724
  | 11 => 33592
  | 12 => -117572
  | 13 => 416024
  | 14 => -1485800
  | 15 => 5348880
  | 16 => -19389690
  | 17 => 70715340
  | 18 => -259289580
  | 19 => 955277400
  | 20 => -3534526380
  | 21 => 13128240840
  | 22 => -48932534040
  | 23 => 182965127280
  | _ => 0

theorem absZero {x : Int} (e : x.natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat e
  | negSucc n => exact False.elim (Nat.ne_of_gt (Nat.succ_pos n) e)

theorem cancellationTable :
    through (fun i => decide ((mul coeff coeff (i+2)).natAbs = 0)) 21 = true := by
  decide +kernel

theorem lowCancellation {t : Nat} (lo : 2 ≤ t) (hi : t ≤ 23) :
    mul coeff coeff t = 0 := by
  obtain ⟨i,e⟩ := Nat.le.dest lo
  rw [Nat.add_comm] at e
  rw [← e] at hi ⊢
  exact absZero (of_decide_eq_true (throughAt cancellationTable (le_of_add_le_r 2 hi)))

theorem trimTotal {n m : Nat} (f : Nat → Int) (h : m ≤ n) (e : ∀ i, m ≤ i → f i = 0) :
    total n f = total m f := by
  induction h with
  | refl => rfl
  | @step n t ih => rw [totalNext, e n t, zAddZero, ih]

theorem lowGather {t n : Nat} (c : Nat → Int) (ht : t ≤ n) :
    gathered n c t = mul c c t := by
  unfold gathered mul
  rw [trimTotal _ (Nat.succ_le_succ ht)]
  · apply totalEq
    intro i hi
    have e : i + (t-i) = t := (Nat.add_comm _ _).trans (putBack (Nat.le_of_lt_succ hi))
    have hj : t-i < n+1 :=
      Nat.succ_le_succ (Nat.le_trans (Nat.sub_le _ _) ht)
    rw [totalAt hj]
    · unfold selectSum
      rw [ite_t e]
    · intro j _ g
      exact ite_f (fun w => g (cancelL i (w.trans e.symm))) _ _
  · intro i hi
    refine (totalEq (g := fun _ => 0) ?_).trans (totalZero _)
    intro j _
    have g : t < i+j := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
    exact ite_f (Nat.ne_of_gt g) _ _

theorem survivingIndex {t n : Nat} (hn : n ≤ 23) (h : gathered n coeff t ≠ 0) :
    t ≤ 1 ∨ n < t := by
  cases Nat.lt_or_ge n t with
  | inl a => exact Or.inr a
  | inr a =>
    cases Nat.lt_or_ge t 2 with
    | inl b => exact Or.inl (Nat.le_of_lt_succ b)
    | inr b => exact False.elim (h ((lowGather coeff a).trans (lowCancellation b (Nat.le_trans a hn))))

end DenseSquare

/-! ## The polynomial and its square -/

namespace DenseSquare
open Core.Word

def base : Nat := 2^6400
def weight (i j : Nat) : Nat := 3*i+2*j
def factor (t : Nat) : Int := Int.ofNat (base^t)
def weighted (m i j : Nat) : Series := scale (factor (weight i j)) (term m i j)

def row (i : Nat) : Series := combine 7 coeff (weighted 1 i)
def squareRow (i : Nat) : Series := combine 14 (gathered 7 coeff) (weighted 2 i)

/-- The polynomial, specified by its coefficient at each nonnegative index. -/
def polynomial : Series := combine 23 coeff row
def degree : Nat := 612628193639826002555000001
def budget : Nat := 24743548048837

theorem weightAdd (i j k l : Nat) : weight i j + weight k l = weight (i+k) (j+l) := by
  unfold weight
  rw [Nat.mul_add, Nat.mul_add 2, Nat.add_assoc, ← Nat.add_assoc (2*j),
    Nat.add_comm (2*j), Nat.add_assoc (3*k), ← Nat.add_assoc]

theorem factorAdd (x y : Nat) : factor x * factor y = factor (x+y) :=
  congrArg Int.ofNat (pow_add_w base x y)

theorem weightedProduct {i j k l : Nat} (hi : i ≤ 23) (hj : j ≤ 7)
    (hk : k ≤ 23) (hl : l ≤ 7) :
    Agree (mul (weighted 1 i j) (weighted 1 k l)) (weighted 2 (i+k) (j+l)) := by
  unfold weighted
  refine (scalePair _ _ _ _).chain ?_
  rw [factorAdd, weightAdd]
  exact scaleEq _ (termProduct hi hj hk hl)

theorem squareIdentity :
    Agree (mul polynomial polynomial) (combine 46 (gathered 23 coeff) squareRow) :=
  combineProduct coeff (fun _ hi _ hk =>
    combineProduct coeff (fun _ hj _ hl => weightedProduct hi hj hk hl))

theorem polynomialMember {n : Nat} (h : polynomial n ≠ 0) :
    ∃ i j, i ≤ 23 ∧ j ≤ 7 ∧ term 1 i j n ≠ 0 := by
  obtain ⟨i,hi,_,g⟩ := combineWitness (f := row) h
  obtain ⟨j,hj,_,e⟩ := combineWitness (f := weighted 1 i) g
  exact ⟨i,j,hi,hj,fun t => e ((congrArg (factor (weight i j) * ·) t).trans (zMulZero _))⟩

theorem squareMember {n : Nat} (h : mul polynomial polynomial n ≠ 0) :
    ∃ i j, i ≤ 46 ∧ j ≤ 14 ∧ (i ≤ 1 ∨ 23 < i) ∧ (j ≤ 1 ∨ 7 < j) ∧
      term 2 i j n ≠ 0 := by
  rw [squareIdentity] at h
  obtain ⟨i,hi,w,g⟩ := combineWitness h
  obtain ⟨j,hj,v,e⟩ := combineWitness (f := weighted 2 i) g
  exact ⟨i,j,hi,hj,survivingIndex (Nat.le_refl _) w,
    survivingIndex (show 7 ≤ 23 by decide) v,
    fun t => e ((congrArg (factor (weight i j) * ·) t).trans (zMulZero _))⟩

end DenseSquare

/-! ## Three boxes covering the support -/

namespace DenseSquare
open Core.Word

def widthA (m i : Nat) : Nat := alpha i + ((m-alpha i) + (q-1)*carryX m i)

def widthB (m i j : Nat) : Nat :=
  beta m i j + ((70*m-(beta m i j+carryX m i))+(r-1)*carryY m i j)

def widthC (m i j : Nat) : Nat :=
  gamma m i j + ((42*m-(gamma m i j+carryY m i j))+(s-1)*carryZ m i j)

def widthD (m i j : Nat) : Nat := 9*m-carryZ m i j

theorem strideA (m i : Nat) : Stride 1 (widthA m i) (firstAxis m i) :=
  axisStride _ _ _ _ _
theorem strideB (m i j : Nat) : Stride q (widthB m i j) (secondAxis m i j) :=
  axisStride _ _ _ _ _
theorem strideC (m i j : Nat) : Stride qr (widthC m i j) (thirdAxis m i j) :=
  axisStride _ _ _ _ _
theorem strideD (m i j : Nat) : Stride period (widthD m i j) (lastAxis m i j) :=
  binPowerStride _ _ _

def degreeSum (i j : Nat) : Nat :=
  1 * widthA 1 i + (q * widthB 1 i j + (qr * widthC 1 i j + period * widthD 1 i j))

theorem lengthTable : rectangle 23 7 (fun i j => decide (degreeSum i j = degree)) = true := by
  decide +kernel

theorem upperDegree {n : Nat} (h : polynomial n ≠ 0) : n ≤ degree := by
  obtain ⟨i,j,hi,hj,t⟩ := polynomialMember h
  obtain ⟨a,rest,e,ha,hrest⟩ := mulWitness t
  obtain ⟨b,last,f,hb,hlast⟩ := mulWitness hrest
  obtain ⟨c,d,g,hc,hd⟩ := mulWitness hlast
  have he : degreeSum i j = degree := of_decide_eq_true (rectangleAt lengthTable hi hj)
  rw [e,f,g,← he]
  exact Nat.add_le_add ((strideA 1 i).toDegree ha)
    (Nat.add_le_add ((strideB 1 i j).toDegree hb)
      (Nat.add_le_add ((strideC 1 i j).toDegree hc) ((strideD 1 i j).toDegree hd)))

abbrev FitsFirst (i j : Nat) : Prop :=
  widthA 2 i + q * widthB 2 i j ≤ 2+q*140 ∧ widthC 2 i j ≤ 84 ∧ widthD 2 i j ≤ 18
abbrev FitsSecond (i j : Nat) : Prop :=
  widthA 2 i ≤ 2 ∧ widthB 2 i j + r * widthC 2 i j ≤ 140+r*84 ∧ widthD 2 i j ≤ 18
abbrev FitsThird (i j : Nat) : Prop :=
  widthA 2 i ≤ 2 ∧ widthB 2 i j ≤ 140 ∧ widthC 2 i j + s * widthD 2 i j ≤ 84+s*18

abbrev Requirement (i j : Nat) : Prop :=
  (i ≤ 1 ∨ 23 < i) → (j ≤ 1 ∨ 7 < j) → FitsFirst i j ∨ FitsSecond i j ∨ FitsThird i j

theorem boxTable : rectangle 46 14 (fun i j => decide (Requirement i j)) = true := by
  decide +kernel

theorem fit {i j : Nat} (hi : i ≤ 46) (hj : j ≤ 14) : Requirement i j :=
  of_decide_eq_true (rectangleAt boxTable hi hj)

end DenseSquare

/-! ## Counting by enumeration -/

namespace DenseSquare
open Core.Word

/-- A list of M indices covers the set. Repetitions are permitted. -/
def Covered (p : Nat → Prop) (m : Nat) : Prop :=
  ∃ f : Nat → Nat, ∀ n, p n → ∃ j, j < m ∧ f j = n

def band (d b : Nat) (n : Nat) : Prop := ∃ i, i ≤ b ∧ n = d*i
def pair (p q : Nat → Prop) (n : Nat) : Prop :=
  ∃ i j, n = i+j ∧ p i ∧ q j

theorem bandCover (d b : Nat) : Covered (band d b) (b+1) := by
  refine ⟨fun i => d*i, ?_⟩
  rintro _ ⟨i,hi,e⟩
  exact ⟨i, Nat.succ_le_succ hi, e.symm⟩

theorem Covered.pairing {p q : Nat → Prop} {a b : Nat}
    (h : Covered p a) (e : Covered q b) : Covered (pair p q) (a*b) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := e
  refine ⟨fun k => f (k % a) + g (k / a), ?_⟩
  rintro n ⟨i,j,hij,hi,hj⟩
  obtain ⟨x,hx,ex⟩ := hf i hi
  obtain ⟨y,hy,ey⟩ := hg j hj
  have ha := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  obtain ⟨hd,hr⟩ := components (a*y+x) a y x ha hx rfl
  refine ⟨a*y+x, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx (a*y))
      (le_trans_w (by rw [Nat.mul_succ]; exact Nat.le_refl _) (Nat.mul_le_mul_left a hy))
  · change f ((a*y+x)%a) + g ((a*y+x)/a) = n
    rw [hr,hd,ex,ey,hij]

theorem Covered.union {p q : Nat → Prop} {a b : Nat}
    (h : Covered p a) (e : Covered q b) :
    Covered (fun n => p n ∨ q n) (a+b) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := e
  refine ⟨fun k => if k < a then f k else g (k-a), ?_⟩
  intro n hn
  cases hn with
  | inl t =>
    obtain ⟨x,hx,ex⟩ := hf n t
    exact ⟨x, Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _), (ite_t hx _ _).trans ex⟩
  | inr t =>
    obtain ⟨y,hy,ey⟩ := hg n t
    refine ⟨a+y, Nat.add_lt_add_left hy a, ?_⟩
    change (if a+y < a then f (a+y) else g (a+y-a)) = n
    rw [ite_f (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_comm a, subTail, ey]

theorem Covered.restrict {p q : Nat → Prop} {m : Nat}
    (h : Covered p m) (e : ∀ n, q n → p n) : Covered q m := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, fun n hn => hf n (e n hn)⟩

end DenseSquare

/-! ## The support bound -/

namespace DenseSquare
open Core.Word

def leftBox := pair (band 1 (2+q*140)) (pair (band qr 84) (band period 18))
def middleBox := pair (band 1 2) (pair (band q (140+r*84)) (band period 18))
def rightBox := pair (band 1 2) (pair (band q 140) (band qr (84+s*18)))

theorem boxesCover :
    Covered (fun n => leftBox n ∨ middleBox n ∨ rightBox n) budget :=
  ((bandCover 1 (2+q*140)).pairing ((bandCover qr 84).pairing (bandCover period 18))).union
    (((bandCover 1 2).pairing ((bandCover q (140+r*84)).pairing (bandCover period 18))).union
      ((bandCover 1 2).pairing ((bandCover q 140).pairing (bandCover qr (84+s*18)))))

theorem widen {a b d n : Nat} {p : Series} (e : Stride d a p) (h : p n ≠ 0) (t : a ≤ b) :
    band d b n := by
  obtain ⟨i,hi,hi'⟩ := e n h
  exact ⟨i,Nat.le_trans hi t,hi'⟩

theorem mergeBand {a b d e m n w : Nat} {p t : Series}
    (h : Stride d a p) (g : Stride (d*e) b t) (hp : p m ≠ 0) (ht : t n ≠ 0)
    (u : a + e*b ≤ w) : band d w (m+n) := by
  obtain ⟨i,hi,ei⟩ := h m hp
  obtain ⟨j,hj,ej⟩ := g.raise n ht
  exact ⟨i+j,Nat.le_trans (Nat.add_le_add hi hj) u,by rw [ei,ej,Nat.mul_add]⟩

theorem squareInBoxes (n : Nat) (h : mul polynomial polynomial n ≠ 0) :
    leftBox n ∨ middleBox n ∨ rightBox n := by
  obtain ⟨i,j,hi,hj,pi,pj,ht⟩ := squareMember h
  obtain ⟨a,u,ht,ha,hu⟩ := mulWitness ht
  obtain ⟨b,v,hu,hb,hv⟩ := mulWitness hu
  obtain ⟨c,d,hv,hc,hd⟩ := mulWitness hv
  rw [ht,hu,hv]
  have A := strideA 2 i
  have B := strideB 2 i j
  have C := strideC 2 i j
  have D := strideD 2 i j
  cases fit hi hj pi pj with
  | inl t =>
    exact Or.inl ⟨a+b,c+d,(Nat.add_assoc _ _ _).symm,
      mergeBand (e := q) A B ha hb t.1, c,d,rfl,widen C hc t.2.1,widen D hd t.2.2⟩
  | inr t =>
    cases t with
    | inl t =>
      exact Or.inr (Or.inl ⟨a,b+(c+d),rfl,widen A ha t.1,b+c,d,(Nat.add_assoc _ _ _).symm,
        mergeBand (e := r) B C hb hc t.2.1,widen D hd t.2.2⟩)
    | inr t =>
      exact Or.inr (Or.inr ⟨a,b+(c+d),rfl,widen A ha t.1,b,c+d,rfl,
        widen B hb t.2.1,mergeBand (e := s) C D hc hd t.2.2⟩)

/-- The square has a support of size at most 24,743,548,048,837. -/
theorem squareSupport : Covered (fun n => mul polynomial polynomial n ≠ 0) budget :=
  boxesCover.restrict squareInBoxes

theorem strictBudget : budget*budget < degree := by decide +kernel

end DenseSquare

/-! ## Congruences modulo three -/

namespace DenseSquare
open Core.Word

theorem absAdd (a b : Int) : (a+b).natAbs ≤ a.natAbs + b.natAbs := by
  have e (x : Int) : Core.ChebBound.absI x = x.natAbs := by cases x <;> rfl
  rw [← e, ← e, ← e]
  exact Core.IntRing.abs_add a b

theorem absMul (a b : Int) : (a*b).natAbs = a.natAbs * b.natAbs := by
  have g (i : Nat) (z : Int) :
      (Int.ofNat i * z).natAbs = i * z.natAbs := by
    cases z with
    | ofNat j => rfl
    | negSucc j =>
      change (Int.ofNat i * -Int.ofNat (j+1)).natAbs = i * (j+1)
      rw [zMulNeg, Int.natAbs_neg]
      rfl
  cases a with
  | ofNat i => exact g i b
  | negSucc i =>
    change (-Int.ofNat (i+1) * b).natAbs = (i+1) * b.natAbs
    rw [zNegMul, Int.natAbs_neg, g]

theorem cancelSum {a b : Int} (e : a+b = 0) : b = -a :=
  zCancel (e.trans (zAddNeg _).symm)

def Pos (a : Int) : Prop := ∃ i : Nat, a = Int.ofNat (i+1)

theorem Pos.add {a b : Int} (h : Pos a) (g : Pos b) : Pos (a+b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+1+j,rfl⟩

theorem Pos.nonzero {a : Int} (h : Pos a) : a ≠ 0 := by
  obtain ⟨i,rfl⟩ := h
  intro e
  exact Nat.ne_of_gt (Nat.succ_pos i) (congrArg Int.natAbs e)

/-- A signed residue modulo three. -/
def Residue (b a : Int) : Prop := ∃ z : Int, a = b + 3*z

theorem Residue.nonzero {a b : Int} (h : Residue b a) (g : b.natAbs = 1) :
    a ≠ 0 := by
  obtain ⟨z,rfl⟩ := h
  intro e
  have t := congrArg Int.natAbs (cancelSum e)
  rw [absMul, Int.natAbs_neg, g] at t
  change 3*z.natAbs = 1 at t
  cases ht : z.natAbs with
  | zero => rw [ht] at t; exact Nat.ne_of_lt (show 0 < 1 by decide) t
  | succ i =>
    rw [ht] at t
    have le : 3 ≤ 3*i.succ := Nat.mul_le_mul_left 3 (Nat.succ_pos _)
    rw [t] at le
    exact Nat.not_le_of_lt (show 1 < 3 by decide) le

theorem Residue.add {a b c : Int} (h : Residue b a) (g : Residue b c) :
    Residue (-b) (a+c) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  refine ⟨b + (u+v), ?_⟩
  have t : b+b = -b+3*b := by
    have w : (3 : Int) = 1+(1+1) := rfl
    rw [w, zRight, zRight, zOneMul, ← zAddA (-b) b, zAddC (-b), zAddNeg, zZeroAdd]
  rw [zAddFour, t, zAddA (-b), zDistrib 3 b, zDistrib 3 u]

end DenseSquare

/-! ## The central geometric factor -/

namespace DenseSquare
open Core.Word

def blocks (j : Nat) : Series := mul (flat period) (power (minus period) j)

def height : Nat → Nat → Int
  | 0 => fun i => if i = 0 then 1 else 0
  | j+1 => fun i => height j i + -(if i = 0 then 0 else height j (i-1))

theorem periodPos : 0 < period := Nat.succ_pos _

theorem blockNext (j n : Nat) :
    blocks (j+1) n = blocks j n + -shift period (blocks j) n := by
  change mul (flat period) (mul (power (minus period) j) (minus period)) n = _
  rw [← mulA' _ _ _ n, mulMinus]
  rfl

theorem blockValues {k : Nat} (hk : k < period) (j i : Nat) :
    blocks j (period*i+k) = height j i := by
  induction j generalizing i with
  | zero =>
    change mul (flat period) unit (period*i+k) = _
    rw [unitRight]
    cases i with
    | zero => rw [Nat.mul_zero, Nat.zero_add, flatIn hk]; rfl
    | succ i =>
      have h : period ≤ period*(i+1)+k :=
        Nat.le_trans (Nat.mul_le_mul_left period (Nat.succ_pos i)) (Nat.le_add_right _ _)
      exact flatOut h
  | succ j ih =>
    rw [blockNext, ih]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, shiftBelow _ hk]
      rfl
    | succ i =>
      have t : period*(i+1)+k = (period*i+k) + period := by
        rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm period k, Nat.add_assoc]
      rw [t, shiftAbove _ (Nat.le_add_left _ _), subTail, ih]
      rfl

theorem heightTail {i j : Nat} (h : j < i) : height j i = 0 := by
  induction j generalizing i with
  | zero => exact ite_f (Nat.ne_of_gt h) _ _
  | succ j ih =>
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ i =>
      change height j (i+1) + -height j i = 0
      rw [ih (Nat.lt_trans (Nat.lt_succ_self _) h), ih (Nat.lt_of_succ_lt_succ h)]
      rfl

theorem heightResidue {i : Nat} (h : i ≤ 8) : Residue 1 (height 8 i) := by
  have t : through (fun i => decide ((height 8 i + -(1:Int)).natAbs % 3 = 0)) 8 = true := by
    decide +kernel
  have z : (height 8 i + -(1:Int)).natAbs % 3 = 0 := of_decide_eq_true (throughAt t h)
  let a := height 8 i + -(1:Int)
  have f : 3*(a.natAbs/3) = a.natAbs := by
    have e := division a.natAbs 3 (by decide)
    change a.natAbs % 3 = 0 at z
    rw [z, Nat.add_zero] at e
    exact e
  have g : ∃ v : Int, a = 3*v := by
    cases ea : a with
    | ofNat k =>
      rw [ea] at f
      exact ⟨Int.ofNat (k/3),congrArg Int.ofNat f.symm⟩
    | negSucc k =>
      rw [ea] at f
      refine ⟨-Int.ofNat ((k+1)/3), ?_⟩
      rw [zMulNeg]
      exact congrArg (fun m => -Int.ofNat m) f.symm
  obtain ⟨v,hv⟩ := g
  refine ⟨v, ?_⟩
  rw [← hv]
  change height 8 i = 1 + (height 8 i + -(1:Int))
  rw [zAddLC, zAddNeg, zAddZero]

theorem insideIndex {k i j : Nat} (h : period*i + k < period*j) : i < j := by
  cases Nat.lt_or_ge i j with
  | inl t => exact t
  | inr t => exact False.elim (Nat.not_le_of_lt h
      (Nat.le_trans (Nat.mul_le_mul_left period t) (Nat.le_add_right _ _)))

theorem outsideIndex {k i j : Nat} (hk : k < period)
    (h : period*j ≤ period*i + k) : j ≤ i := by
  cases Nat.lt_or_ge i j with
  | inr t => exact t
  | inl t =>
    have u : period*i + k < period*(i+1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left hk _
    exact False.elim (Nat.not_le_of_lt u (Nat.le_trans (Nat.mul_le_mul_left period t) h))

end DenseSquare

/-! ## Preservation of nonzero coefficients under a binomial factor -/

namespace DenseSquare
open Core.Word

/-- The two end intervals are positive. On the central interval all
coefficients are congruent to a common signed unit modulo three. -/
def Frame (p : Series) (l : Nat) : Prop :=
  (∀ n, n < period → Pos (p n)) ∧
  (∀ n, period*8+l ≤ n → n < period*9+l → Pos (p n)) ∧
  (∀ n, period*9+l ≤ n → p n = 0) ∧
  ∃ b : Int, b.natAbs = 1 ∧ ∀ n, l ≤ n → n < period*9 → Residue b (p n)

theorem frameStart : Frame (blocks 8) 0 := by
  refine ⟨?_,?_,?_,1,rfl,?_⟩
  · intro n hn
    have e : period*0+n = n := Nat.zero_add _
    exact ⟨0, (congrArg (blocks 8) e.symm).trans (blockValues hn 8 0)⟩
  · intro n h1 h2
    have h := rem_lt n period periodPos
    have e := division n period periodPos
    have a : period*8 ≤ n := h1
    have b : n < period*9 := h2
    rw [← e] at a b ⊢
    have t : n/period = 8 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (insideIndex b)) (outsideIndex h a)
    rw [blockValues h, t]
    exact ⟨0,rfl⟩
  · intro n h1
    have h := rem_lt n period periodPos
    have e := division n period periodPos
    have a : period*9 ≤ n := h1
    rw [← e] at a ⊢
    rw [blockValues h, heightTail (j := 8) (outsideIndex h a)]
  · intro n _ hn
    have h := rem_lt n period periodPos
    have e := division n period periodPos
    rw [← e] at hn ⊢
    rw [blockValues h]
    exact heightResidue (Nat.le_of_lt_succ (insideIndex hn))

theorem Frame.step {p : Series} {l : Nat} (h : Frame p l) (d : Nat) :
    Frame (mul p (positive d)) (l+d) := by
  obtain ⟨first,last,beyond,b,hb,middle⟩ := h
  refine ⟨?_,?_,?_, -b, (Int.natAbs_neg b).trans hb, ?_⟩
  · intro n hn
    rw [mulPositive]
    cases Nat.lt_or_ge n d with
    | inl t => rw [shiftBelow _ t, zAddZero]; exact first n hn
    | inr t =>
      rw [shiftAbove _ t]
      exact (first n hn).add (first _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn))
  · intro n h1 h2
    rw [← Nat.add_assoc] at h1 h2
    have t : d ≤ n := Nat.le_trans (Nat.le_add_left _ _) h1
    have lo : period*8+l ≤ n-d :=
      le_of_add_le_r d (by rw [putBack t]; exact h1)
    have hi : n-d < period*9+l := by
      apply le_of_add_le_r d
      change (n-d+1)+d ≤ _
      rw [Nat.succ_add, putBack t]
      exact h2
    rw [mulPositive, shiftAbove _ t]
    cases Nat.lt_or_ge n (period*9+l) with
    | inl a => exact (last n (Nat.le_trans (Nat.le_add_right _ _) h1) a).add (last _ lo hi)
    | inr a => rw [beyond n a, zZeroAdd]; exact last _ lo hi
  · intro n h1
    rw [← Nat.add_assoc] at h1
    have t : d ≤ n := Nat.le_trans (Nat.le_add_left _ _) h1
    have lo : period*9+l ≤ n-d :=
      le_of_add_le_r d (by rw [putBack t]; exact h1)
    rw [mulPositive, shiftAbove _ t, beyond _ lo, zAddZero]
    exact beyond _ (Nat.le_trans (Nat.le_add_right _ _) h1)
  · intro n hn hn'
    have t : d ≤ n := Nat.le_trans (Nat.le_add_left _ _) hn
    have lo : l ≤ n-d := le_of_add_le_r d (by rw [putBack t]; exact hn)
    rw [mulPositive, shiftAbove _ t]
    exact (middle _ (Nat.le_trans (Nat.le_add_right _ _) hn) hn').add
      (middle _ lo (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn'))

theorem Frame.extend {p : Series} {l : Nat} (h : Frame p l) (d k : Nat) :
    Frame (mul p (power (positive d) k)) (l+d*k) := by
  induction k with
  | zero =>
    have e := unitRight p
    obtain ⟨a,b,c,u,hu,g⟩ := h
    change Frame (mul p unit) l
    exact ⟨fun n x => e n ▸ a n x, fun n x y => e n ▸ b n x y,
      fun n x => (e n).trans (c n x),u,hu,fun n x y => e n ▸ g n x y⟩
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    obtain ⟨a,b,c,u,hu,g⟩ := ih.step d
    have e := mulA' p (power (positive d) k) (positive d)
    change Frame (mul p (mul (power (positive d) k) (positive d))) _
    exact ⟨fun n x => e n ▸ a n x, fun n x y => e n ▸ b n x y,
      fun n x => (e n).symm.trans (c n x),u,hu,fun n x y => e n ▸ g n x y⟩

end DenseSquare

/-! ## The summand of weight seven -/

namespace DenseSquare
open Core.Word

def extension : Nat := 0 + 1*2 + q*70 + qr*42
def centre : Series :=
  mul (mul (mul (blocks 8) (power (positive 1) 2)) (power (positive q) 70))
    (power (positive qr) 42)

theorem centreFrame : Frame centre extension :=
  ((frameStart.extend 1 2).extend q 70).extend qr 42

theorem centreNonzero {n : Nat} (h : n ≤ degree) : centre n ≠ 0 := by
  obtain ⟨left,right,_,b,hb,mid⟩ := centreFrame
  have t : extension ≤ period := by decide +kernel
  cases Nat.lt_or_ge n period with
  | inl a => exact (left n a).nonzero
  | inr a =>
    cases Nat.lt_or_ge n (period*9) with
    | inl e => exact (mid n (Nat.le_trans t a) e).nonzero hb
    | inr e =>
      have u : period*8+extension ≤ period*9 :=
        Nat.le_trans (Nat.add_le_add_left t (period*8)) (Nat.le_refl _)
      have v : degree < period*9 + extension := Nat.lt_succ_self _
      exact (right n (Nat.le_trans u e) (Nat.lt_of_le_of_lt h v)).nonzero

theorem simpleAxis (d t a : Nat) :
    Agree (axis d t a 0 1) (mul (power (positive d) a) (geom d t)) :=
  mulEq (same _) ((mulUnit _).chain (powerOne _))

theorem tripleGeom (t : Series) :
    Agree (mul (geom 1 q) (mul (geom q r) (mul (geom qr s) t))) (mul (flat period) t) := by
  have a : Agree (mul (geom 1 q) (geom q r)) (geom 1 qr) := geomPair (Nat.succ_pos 0) q r
  have b : Agree (mul (geom 1 qr) (geom qr s)) (geom 1 period) := geomPair (Nat.succ_pos 0) qr s
  exact (mulA' _ _ _).rev.chain ((mulEq a (same _)).chain
    ((mulA' _ _ _).rev.chain (mulEq (b.chain (geomFlat _)) (same t))))

theorem reorder (a b c d : Series) :
    Agree (mul (mul a (mul b c)) d) (mul (mul (mul d a) b) c) :=
  (mulC _ _).chain ((mulA' _ _ _).rev.chain (mulA' _ _ _).rev)

theorem centreIdentity : Agree (term 1 1 2) centre := by
  let A := power (positive 1) 2
  let B := power (positive q) 70
  let C := power (positive qr) 42
  let D := power (minus period) 8
  have g : Agree (mul (thirdAxis 1 1 2) (lastAxis 1 1 2)) (mul C (mul (geom qr s) D)) :=
    (mulEq (simpleAxis qr s 42) (same D)).chain (mulA' _ _ _)
  have f : Agree (mul (secondAxis 1 1 2) (mul (thirdAxis 1 1 2) (lastAxis 1 1 2)))
      (mul (mul B C) (mul (geom q r) (mul (geom qr s) D))) :=
    (mulEq (simpleAxis q r 70) g).chain (mulFour _ _ _ _)
  exact (mulEq (simpleAxis 1 q 2) f).chain
    ((joinPair (same (mul A (mul B C))) (tripleGeom D)).chain (reorder A B C (blocks 8)))

theorem distinguished {n : Nat} (h : n ≤ degree) : term 1 1 2 n ≠ 0 :=
  fun e => centreNonzero h ((centreIdentity n).symm.trans e)

end DenseSquare

/-! ## Bounds on coefficients of products -/

namespace DenseSquare
open Core.Word

/-- A bound for the convolution operator on bounded integer sequences. -/
def Control (p : Series) (m : Nat) : Prop :=
  ∀ (f : Series) (b : Nat), (∀ n, (f n).natAbs ≤ b) → ∀ n, (mul p f n).natAbs ≤ m*b

theorem unitControl : Control unit 1 := by
  intro f b h n
  rw [mulUnit, Nat.one_mul]
  exact h _

theorem Control.atIndex {p : Series} {m : Nat} (e : Control p m) (n : Nat) :
    (p n).natAbs ≤ m := by
  have g : ∀ i, (unit i).natAbs ≤ 1 := by
    intro i
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => rw [unitNZ (Nat.succ_pos _)]; exact Nat.zero_le _
  have t := e unit 1 g n
  rw [unitRight, Nat.mul_one] at t
  exact t

theorem Control.product {p q : Series} {m n : Nat} (a : Control p m) (g : Control q n) :
    Control (mul p q) (m*n) := by
  intro f b h k
  rw [mulA', mulA]
  exact a _ _ (g f b h) k

theorem Control.powerIt {p : Series} {m : Nat} (a : Control p m) (n : Nat) :
    Control (power p n) (m^n) := by
  induction n with
  | zero => exact unitControl
  | succ n ih => exact ih.product a

theorem shiftControl {f : Series} {b : Nat} (h : ∀ n, (f n).natAbs ≤ b) (d n : Nat) :
    (shift d f n).natAbs ≤ b := by
  cases Nat.lt_or_ge n d with
  | inl t => rw [shiftBelow _ t]; exact Nat.zero_le _
  | inr t => rw [shiftAbove _ t]; exact h _

theorem binControl (d : Nat) (u : Int) (hu : u.natAbs = 1) : Control (bin d u) 2 := by
  intro f b h k
  rw [binMul]
  refine Nat.le_trans (absAdd _ _) ?_
  rw [absMul, hu, Nat.one_mul, Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  exact Nat.add_le_add (h k) (shiftControl h d k)

theorem geomControl (d r : Nat) : Control (geom d r) r := by
  intro f b h k
  induction r with
  | zero =>
    have e : mul (geom d 0) f k = 0 :=
      Eq.trans (totalEq (g := fun _ => 0) (fun _ _ => zZeroMul _)) (totalZero _)
    rw [e]
    exact Nat.zero_le _
  | succ r ih =>
    rw [mulEq (geomStep d r) (same f) k, mulPlus, Nat.succ_mul]
    unfold plus
    rw [monoMul]
    exact Nat.le_trans (absAdd _ _) (Nat.add_le_add ih (shiftControl h _ _))

def cost (r a t u : Nat) : Nat := 2^a * (2^t * r^u)

theorem axisControl (d r a t u : Nat) :
    Control (axis d r a t u) (cost r a t u) :=
  ((binControl d 1 rfl).powerIt a).product
    (((binControl d (-1) rfl).powerIt t).product ((geomControl d r).powerIt u))

def termCost (i j : Nat) : Nat :=
  cost q (alpha i) (1-alpha i) (carryX 1 i) *
  (cost r (beta 1 i j) (70-(beta 1 i j+carryX 1 i)) (carryY 1 i j) *
  (cost s (gamma 1 i j) (42-(gamma 1 i j+carryY 1 i j)) (carryZ 1 i j) *
  2^(9-carryZ 1 i j)))

theorem termControl (i j : Nat) : Control (term 1 i j) (termCost i j) :=
  (axisControl 1 q _ _ _).product ((axisControl q r _ _ _).product
    ((axisControl qr s _ _ _).product ((binControl period (-1) rfl).powerIt _)))

end DenseSquare

/-! ## A uniform bound before scaling -/

namespace DenseSquare
open Core.Word

/-- The coefficient of x^n in one summand before inserting the large base. -/
def atom (n i j : Nat) : Int := coeff i * (coeff j * term 1 i j n)

def digit (n t : Nat) : Int :=
  total 24 (fun i => total 8 (fun j => if weight i j = t then atom n i j else 0))

def limit : Nat := 2^1400

theorem costTable : rectangle 23 7
    (fun i j => decide ((coeff i).natAbs * ((coeff j).natAbs * termCost i j) ≤ limit)) =
    true := by decide +kernel

theorem weightedBound (n : Nat) {i j : Nat} (hi : i ≤ 23) (hj : j ≤ 7) :
    (atom n i j).natAbs ≤ limit := by
  unfold atom
  rw [absMul, absMul]
  exact Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((termControl i j).atIndex n)))
    (of_decide_eq_true (rectangleAt costTable hi hj))

theorem totalBound {n b : Nat} {f : Nat → Int} (h : ∀ i, i < n → (f i).natAbs ≤ b) :
    (total n f).natAbs ≤ n*b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [totalNext, Nat.succ_mul]
    exact Nat.le_trans (absAdd _ _) (Nat.add_le_add (ih (fun i hi =>
      h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self _)))

theorem digitBound (n t : Nat) : (digit n t).natAbs < base := by
  have cmp : 24*(8*limit) < base := by decide +kernel
  refine Nat.lt_of_le_of_lt (totalBound ?_) cmp
  intro i hi
  apply totalBound
  intro j hj
  cases decEq (weight i j) t with
  | isTrue e =>
    rw [ite_t e]
    exact weightedBound n (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)
  | isFalse e => rw [ite_f e]; exact Nat.zero_le _

theorem uniqueTable : rectangle 23 7
    (fun i j => decide (weight i j = 7 → i = 1 ∧ j = 2)) = true := by decide +kernel

theorem onlySeven {i j : Nat} (hi : i < 24) (hj : j < 8) (h : weight i j = 7) :
    i = 1 ∧ j = 2 :=
  (of_decide_eq_true (rectangleAt uniqueTable (Nat.le_of_lt_succ hi)
    (Nat.le_of_lt_succ hj))) h

theorem seventh (n : Nat) : digit n 7 = atom n 1 2 := by
  unfold digit
  rw [totalAt (t := 1) (show 1 < 24 by decide)]
  · rw [totalAt (t := 2) (show 2 < 8 by decide)]
    · rfl
    · intro j hj g
      exact ite_f (fun e => g (onlySeven (by decide) hj e).2) _ _
  · intro i hi g
    refine (totalEq (g := fun _ => 0) ?_).trans (totalZero _)
    intro j hj
    exact ite_f (fun e => g (onlySeven hi hj e).1) _ _

end DenseSquare

/-! ## Separation by powers of a large base -/

namespace DenseSquare
open Core.Word

def part (n t : Nat) : Int :=
  total 24 (fun i => total 8 (fun j =>
    if t ≤ weight i j then factor (weight i j - t) * atom n i j else 0))

theorem partZero (n : Nat) : part n 0 = polynomial n := by
  change _ = total 24 (fun i => coeff i *
    total 8 (fun j => coeff j * (factor (weight i j) * term 1 i j n)))
  apply totalEq
  intro i _
  rw [← totalMul]
  apply totalEq
  intro j _
  rw [ite_t (Nat.zero_le _)]
  change factor (weight i j) * (coeff i * (coeff j * term 1 i j n)) = _
  rw [zMulLC, zMulLC (factor (weight i j))]

theorem removeDigit (t k : Nat) (a : Int) :
    (if t ≤ k then factor (k-t) * a else 0) =
    (if k = t then a else 0) +
      Int.ofNat base * (if t+1 ≤ k then factor (k-(t+1)) * a else 0) := by
  cases lt_trichotomy_w k t with
  | inl h =>
    rw [ite_f (Nat.not_le_of_lt h), ite_f (Nat.ne_of_lt h),
      ite_f (Nat.not_le_of_lt (Nat.lt_succ_of_lt h)), zMulZero, zAddZero]
  | inr h =>
    cases h with
    | inl e =>
      rw [e, ite_t (Nat.le_refl _), ite_t rfl, selfSub,
        ite_f (Nat.not_le_of_lt (Nat.lt_succ_self t)), zMulZero, zAddZero]
      have t0 : factor 0 = 1 := congrArg Int.ofNat (Nat.pow_zero base)
      rw [t0, zOneMul]
    | inr h =>
      have e : k-t = 1 + (k-(t+1)) := by
        obtain ⟨l,hl⟩ := Nat.le.dest h
        rw [← hl, Nat.add_comm (t+1), subTail, Nat.add_comm t 1, ← Nat.add_assoc, subTail,
          Nat.add_comm]
      rw [ite_t (Nat.le_of_lt h), ite_f (Nat.ne_of_gt h), zZeroAdd,
        ite_t (show t+1 ≤ k from h), e, ← factorAdd, zMulA]
      have one (x : Nat) : x^1 = x := Nat.one_mul x
      have t1 : factor 1 = Int.ofNat base := congrArg Int.ofNat (one base)
      rw [t1]

theorem advance (n t : Nat) : part n t = digit n t + Int.ofNat base * part n (t+1) := by
  unfold part digit
  rw [← totalMul, ← totalAdd]
  apply totalEq
  intro i _
  rw [← totalMul, ← totalAdd]
  exact totalEq (fun _ _ => removeDigit _ _ _)

theorem separate {b : Nat} {x y : Int} (e : x + Int.ofNat b * y = 0)
    (le : x.natAbs < b) : x = 0 ∧ y = 0 := by
  have g : y.natAbs = 0 := by
    have a := congrArg Int.natAbs (cancelSum e)
    rw [absMul, Int.natAbs_neg] at a
    change b * y.natAbs = _ at a
    rw [← a] at le
    cases h : y.natAbs with
    | zero => rfl
    | succ i =>
      rw [h] at le
      have u := Nat.mul_le_mul_left b (Nat.succ_pos i)
      rw [Nat.mul_one] at u
      exact False.elim (Nat.not_le_of_lt le u)
  have f := absZero g
  rw [f,zMulZero,zAddZero] at e
  exact ⟨e,f⟩

theorem partStep {n t : Nat} (e : part n t = 0) : digit n t = 0 ∧ part n (t+1) = 0 :=
  separate ((advance n t).symm.trans e) (digitBound n t)

theorem vanishDigits {n : Nat} (e : polynomial n = 0) (t : Nat) : digit n t = 0 := by
  have g : part n t = 0 := by
    induction t with
    | zero => exact (partZero n).trans e
    | succ t ih => exact (partStep ih).2
  exact (partStep g).1

end DenseSquare

/-! ## Density and the strict square root inequality -/

namespace DenseSquare
open Core.Word

/-- Exactly the coefficients from the constant term through degree n are nonzero. -/
def Dense (p : Series) (n : Nat) : Prop :=
  (∀ k, k ≤ n → p k ≠ 0) ∧ (∀ k, n < k → p k = 0)

theorem dense : Dense polynomial degree := by
  constructor
  · intro n hn e
    have z := vanishDigits e 7
    rw [seventh] at z
    have h := distinguished hn
    have g : 0 < (term 1 1 2 n).natAbs := by
      cases Nat.lt_or_ge 0 (term 1 1 2 n).natAbs with
      | inl t => exact t
      | inr t => exact False.elim (h (absZero (Nat.le_antisymm t (Nat.zero_le _))))
    have p : 0 < (atom n 1 2).natAbs := by
      unfold atom
      rw [absMul,absMul]
      exact Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos (Nat.succ_pos 1) g)
    rw [z] at p
    exact Nat.lt_irrefl 0 p
  · intro n hn
    cases decEq (polynomial n) 0 with
    | isTrue t => exact t
    | isFalse t => exact False.elim (Nat.not_le_of_lt hn (upperDegree t))

/-- The specified dense integer polynomial has a square with fewer than
the square root of its degree many nonzero coefficients. -/
theorem finiteExample :
    Dense polynomial degree ∧
    Covered (fun k => mul polynomial polynomial k ≠ 0) budget ∧
    budget * budget < degree :=
  ⟨dense,squareSupport,strictBudget⟩

end DenseSquare
