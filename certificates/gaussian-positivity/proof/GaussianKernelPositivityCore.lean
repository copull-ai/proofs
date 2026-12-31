set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi, Copull
https://copull.ai  https://github.com/copull-ai/proofs
Academic, non-commercial use only. No patent license is granted.

Module & Theorem Architecture Overview
A weighted shift realizes multiplication by the logarithmic coordinate.
Its vacuum moments are Gaussian and its finite sections have a boundary flux.
The monic Hermite change of basis factors every finite Gaussian moment matrix.
Two nonnegative coefficient rows encode a signed polynomial without division.
An oriented square tests whether a reflected pair meets on the critical line.
Elimination proves strict positivity at distinct signed Mellin nodes.
A single word update reports the exact cumulative defect up to a stated cap.
All statements concern finite algebraic data and discrete observations.
-/

namespace GaussianKernel

universe u

section Algebra

class Coeff (R : Type u) extends Add R, Mul R, Zero R, One R where
  assoc : ∀ a b c : R, a + b + c = a + (b + c)
  swap : ∀ a b : R, a + b = b + a
  zeroR : ∀ a : R, a + 0 = a
  group : ∀ a b c : R, a * b * c = a * (b * c)
  flip : ∀ a b : R, a * b = b * a
  unitR : ∀ a : R, a * 1 = a
  vanish : ∀ a : R, a * 0 = 0
  expand : ∀ a b c : R, a * (b + c) = a * b + a * c

variable {R : Type u} [Coeff R]

def count (n : Nat) : R := Nat.rec 0 (fun _ x => x + 1) n

def weight (n : Nat) : R := Nat.rec 1 (fun k v => v * (count k + 1)) n

def sum (n : Nat) (f : Nat → R) : R := Nat.rec 0 (fun k s => s + f k) n

def previous (f : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => f k

def lower (f : Nat → R) (k : Nat) : R := (count k + 1) * f (k+1)

def coordinate (f : Nat → R) (k : Nat) : R := previous f k + lower f k

def vacuum : Nat → R
  | 0 => 1
  | _+1 => 0

/-- The coefficient of the kth Hermite polynomial in the nth monomial. -/
def row (n : Nat) : Nat → R := Nat.rec vacuum (fun _ f => coordinate f) n

def moment (n : Nat) : R := row n 0

def inner (n : Nat) (f g : Nat → R) : R :=
  sum n fun k => weight k * (f k * g k)

def flux (n : Nat) (f g : Nat → R) : R := weight n * (previous f n * g n)

def modes (m : Nat) (a : Nat → R) (k : Nat) : R :=
  sum m fun i => a i * row i k

/-- A Hankel pairing built directly from raw moments of the log coordinate. -/
def gram (n : Nat) (a b : Nat → R) : R :=
  sum n fun i => a i * sum n fun j => b j * moment (i+j)

end Algebra

section WeightedShift

variable {R : Type u} [Coeff R]
open Coeff

theorem leftAdd (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← assoc, swap a b, assoc]

theorem leftMul (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← group, Coeff.flip a b, group]

theorem zeroL (a : R) : 0 + a = a := by rw [swap, zeroR]
theorem unitL (a : R) : 1 * a = a := by rw [Coeff.flip, unitR]
theorem vanishL (a : R) : 0 * a = 0 := by rw [Coeff.flip, vanish]

theorem spread (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [Coeff.flip, expand, Coeff.flip c a, Coeff.flip c b]

theorem weight_next (n : Nat) : weight (R := R) (n+1) = weight n * (count n + 1) := rfl
theorem row_next (n k : Nat) : row (R := R) (n+1) k = coordinate (row n) k := rfl

theorem sum_next (n : Nat) (f : Nat → R) : sum (n+1) f = sum n f + f n := rfl

theorem sum_congr {f g : Nat → R} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_next, sum_next, ih (fun i l => h i (Nat.lt_succ_of_lt l)), h n (Nat.lt_succ_self _)]

theorem sum_zero (n : Nat) {f : Nat → R} (h : ∀ i, i < n → f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_next, ih (fun i l => h i (Nat.lt_succ_of_lt l)), h n (Nat.lt_succ_self _), zeroR]

theorem sum_plus (n : Nat) (f g : Nat → R) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => exact (zeroR 0).symm
  | succ n ih =>
    rw [sum_next, ih, sum_next n f, sum_next n g, assoc, leftAdd (sum n g), assoc]

theorem scalar_sum (n : Nat) (a : R) (f : Nat → R) :
    sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => exact (vanish a).symm
  | succ n ih => rw [sum_next, ih, sum_next, expand]

theorem inner_swap (n : Nat) (f g : Nat → R) : inner n f g = inner n g f :=
  sum_congr n fun i _ => congrArg (fun z => weight i * z) (Coeff.flip (f i) (g i))

theorem inner_coordinate (n : Nat) (f g : Nat → R) :
    inner (n+1) (coordinate f) g =
      inner n (coordinate f) g + (flux n f g + flux (n+1) g f) := by
  unfold inner
  rw [sum_next]
  unfold coordinate lower flux
  rw [previous, weight_next, spread, expand, group, group]
  rw [Coeff.flip (g n) (f (n+1))]

/-- The two boundary terms make the finite truncation exact at every cutoff. -/
theorem finite_green_identity (n : Nat) (f g : Nat → R) :
    inner n (coordinate f) g + flux n f g = inner n (coordinate g) f + flux n g f := by
  induction n with
  | zero =>
    change 0 + (1:R) * (0 * g 0) = 0 + 1 * (0 * f 0)
    rw [vanishL, vanishL]
  | succ n ih =>
    rw [inner_coordinate, inner_coordinate, ← assoc, ih, ← assoc (inner n (coordinate g) f)]
    rw [assoc, swap (flux (n+1) g f), ← assoc]

theorem row_vanishes (i k : Nat) (h : i < k) : row (R := R) i k = 0 := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ i ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have l := Nat.lt_of_succ_lt_succ h
      rw [row_next, coordinate, lower, previous, ih k l,
        ih (k+2) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt l)), vanish, zeroR]

theorem row_monic (i : Nat) : row (R := R) i i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [row_next, coordinate, previous, lower, ih,
      row_vanishes i (i+2) (Nat.lt_succ_of_lt (Nat.lt_succ_self i)), vanish, zeroR]

theorem vacuum_pairing (n : Nat) (f : Nat → R) : inner (n+1) (row 0) f = f 0 := by
  induction n with
  | zero =>
    change 0 + (1:R) * (1 * f 0) = f 0
    rw [unitL, unitL, zeroL]
  | succ n ih =>
    change inner (n+1) (row 0) f + weight (n+1) * (0 * f (n+1)) = f 0
    rw [ih, vanishL, vanish, zeroR]

theorem monomial_pairing {n : Nat} (i j : Nat) (h : i < n) :
    inner n (row i) (row j) = moment (R := R) (i+j) := by
  induction i generalizing j with
  | zero =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => rw [vacuum_pairing, Nat.zero_add]; rfl
  | succ i ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      have l : i < n := Nat.lt_of_succ_lt_succ h
      have e := finite_green_identity (n+1) (row (R := R) i) (row j)
      unfold flux at e
      rw [previous, previous, row_vanishes i n l, row_vanishes i (n+1) (Nat.lt_succ_of_lt l),
        vanishL, vanish, vanish, vanish, zeroR, zeroR] at e
      rw [Nat.succ_add]
      change inner (n+1) (coordinate (row i)) (row j) = moment (R := R) (i+(j+1))
      exact e.trans ((inner_swap _ _ _).trans (ih (j+1) (Nat.lt_succ_of_lt l)))

end WeightedShift

section GaussianMoments

variable {R : Type u} [Coeff R]
open Coeff

theorem previous_lower (f : Nat → R) (k : Nat) :
    previous (lower f) k = count k * f k := by
  cases k with
  | zero => exact (vanishL _).symm
  | succ k => rfl

theorem oscillator (f : Nat → R) (k : Nat) :
    lower (coordinate f) k = f k + coordinate (lower f) k := by
  unfold coordinate
  rw [previous_lower, lower, previous, expand, spread, unitL, swap _ (f k), assoc]
  rfl

theorem coordinate_scale {f g : Nat → R} (a : R) (eq : ∀ i, g i = a * f i) (k : Nat) :
    coordinate g k = a * coordinate f k := by
  have p : previous g k = a * previous f k := by
    cases k with
    | zero => exact (vanish a).symm
    | succ k => exact eq k
  unfold coordinate lower
  rw [p, eq, leftMul (count k + 1) a, expand]

theorem lower_power (n k : Nat) :
    lower (row (R := R) (n+1)) k = (count n + 1) * row n k := by
  induction n generalizing k with
  | zero =>
    rw [show lower (row (R := R) 1) k = _ from oscillator (row 0) k]
    have z (i : Nat) : lower (row (R := R) 0) i = 0 := vanish _
    rw [coordinate, previous_lower, lower, z, vanish, zeroR]
    change row (R := R) 0 k + count k * row 0 k = (0 + 1) * row 0 k
    rw [zeroL, unitL]
    cases k with
    | zero => rw [show count (R := R) 0 = 0 from rfl, vanishL, zeroR]
    | succ k =>
      change 0 + count (k+1) * (0:R) = 0
      rw [vanish, zeroR]
  | succ n ih =>
    change lower (coordinate (row (R := R) (n+1))) k = _
    rw [oscillator, coordinate_scale (count n + 1) ih, spread (count (n+1)), unitL, swap]
    rfl

/-- The normalized Gaussian functional has mass one, zero mean and a two-step recurrence. -/
theorem gaussian_moment_recurrence (n : Nat) :
    moment (R := R) (n+2) = (count n + 1) * moment n := by
  unfold moment
  rw [row_next, coordinate, previous, zeroL, lower_power]

theorem odd_moments_vanish (n : Nat) : moment (R := R) (n+n+1) = 0 := by
  induction n with
  | zero =>
    change 0 + ((0:R) + 1) * 0 = 0
    rw [vanish, zeroR]
  | succ n ih =>
    rw [Nat.succ_add]
    change moment (R := R) ((n+n+1)+2) = 0
    rw [gaussian_moment_recurrence, ih, vanish]

theorem inner_modes (n m : Nat) (a g : Nat → R) :
    inner n (modes m a) g = sum m fun i => a i * inner n (row i) g := by
  induction m with
  | zero =>
    apply sum_zero
    intro k _
    change weight k * ((0:R) * g k) = 0
    rw [vanishL, vanish]
  | succ m ih =>
    rw [sum_next, ← ih]
    unfold inner
    rw [← scalar_sum, ← sum_plus]
    apply sum_congr
    intro k _
    unfold modes
    rw [sum_next, spread, expand, group, leftMul (weight k) (a m)]

/-- Cholesky factorization over a commutative semiring, without square roots. -/
theorem gaussian_gram_factorization (n : Nat) (a b : Nat → R) :
    gram n a b = inner n (modes n a) (modes n b) := by
  unfold gram
  rw [inner_modes]
  apply sum_congr
  intro i hi
  rw [inner_swap, inner_modes]
  apply congrArg (fun z => a i * z)
  apply sum_congr
  intro j hj
  rw [monomial_pairing j i hj, Nat.add_comm]

/-- Unit modes are the probabilists' Hermite polynomials in the shift model. -/
def hermite (i k : Nat) : R := if k = i then 1 else 0

theorem hermite_step (i k : Nat) :
    coordinate (hermite (R := R) (i+1)) k =
    hermite (i+2) k + (count i + 1) * hermite i k := by
  have up : previous (hermite (R := R) (i+1)) k = hermite (i+2) k := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [previous, hermite, hermite]
      cases Nat.decEq k (i+1) with
      | isTrue h => rw [ite_eq_left h, ite_eq_left (congrArg Nat.succ h)]
      | isFalse h => rw [ite_eq_right h, ite_eq_right (fun e => h (Nat.succ.inj e))]
  rw [coordinate, up, lower]
  unfold hermite
  cases Nat.decEq k i with
  | isTrue h => rw [ite_eq_left h, ite_eq_left (congrArg Nat.succ h), h]
  | isFalse h => rw [ite_eq_right h, ite_eq_right (fun e => h (Nat.succ.inj e)), vanish, vanish]

theorem hermite_coefficient {n i : Nat} (h : i < n) (f : Nat → R) :
    inner n (hermite i) f = weight i * f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change inner n (hermite i) f + weight n * (hermite i n * f n) = _
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl l => rw [ih l, hermite, ite_eq_right (Nat.ne_of_gt l), vanishL, vanish, zeroR]
    | inr e =>
      cases e
      have z : inner i (hermite i) f = 0 := by
        apply sum_zero
        intro j hj
        rw [hermite, ite_eq_right (Nat.ne_of_lt hj), vanishL, vanish]
      rw [z, hermite, ite_eq_left rfl, unitL, zeroL]

theorem hermite_orthogonality {n i : Nat} (h : i < n) (j : Nat) :
    inner n (hermite i) (hermite j) = if i = j then weight (R := R) i else 0 := by
  rw [hermite_coefficient h, hermite]
  cases Nat.decEq i j with
  | isTrue e => rw [ite_eq_left e, ite_eq_left e, unitR]
  | isFalse e => rw [ite_eq_right e, ite_eq_right e, vanish]

end GaussianMoments

section PositiveCone

variable {R : Type u} [Coeff R]
open Coeff

/-- Cancellation, no zero divisors and a total difference witness on the positive cone. -/
class Cone (A : Type u) [Coeff A] where
  gap : A → A → A
  cover : ∀ a b, a + gap a b = b ∨ b + gap a b = a
  cancel : ∀ a b c : A, a + c = b + c → a = b
  pointed : ∀ a b : A, a + b = 0 → a = 0
  regular : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0
  proper : (1 : A) ≠ 0

def sq (a : R) := a * a

def twice (a : R) := a + a

theorem rearrange (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc, leftAdd b, ← assoc]

theorem square_split (a d : R) : sq a + sq (a+d) = twice (a*(a+d)) + sq d := by
  unfold sq twice
  rw [spread, expand, expand, Coeff.flip d a]
  rw [← assoc, ← assoc, ← assoc, assoc (a*a + a*a), rearrange]

theorem two_square_balance (a b d : R) (h : a + d = b ∨ b + d = a) :
    sq a + sq b = twice (a*b) + sq d := by
  cases h with
  | inl e => rw [← e, square_split]
  | inr e => rw [swap, Coeff.flip a b, ← e, square_split]

/-- For z = a + ib and w = -c + id the determinant is ad + bc. -/
theorem wirtinger_orientation (a b c d x y : R)
    (hx : a + x = d ∨ d + x = a) (hy : b + y = c ∨ c + y = b) :
    sq a + sq b + (sq c + sq d) = twice (a*d + b*c) + (sq x + sq y) := by
  rw [swap (sq c), rearrange, two_square_balance a d x hx, two_square_balance b c y hy,
    rearrange]
  exact congrArg (fun t => t + (sq x + sq y)) (rearrange (a*d) (a*d) (b*c) (b*c))

theorem modes_top (a : Nat → R) (m : Nat) : modes (m+1) a m = a m := by
  have z : modes m a m = 0 := by
    apply sum_zero
    intro i hi
    rw [row_vanishes i m hi, vanish]
  change modes m a m + a m * row m m = a m
  rw [z, row_monic, unitR, zeroL]

variable [Cone R]
open Cone

theorem modes_injective (n : Nat) (a b : Nat → R)
    (h : ∀ k, k < n → modes n a k = modes n b k) : ∀ i, i < n → a i = b i := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have e := h n (Nat.lt_succ_self _)
    rw [modes_top, modes_top] at e
    have low (k : Nat) (l : k < n) : modes n a k = modes n b k := by
      have r := h k (Nat.lt_succ_of_lt l)
      unfold modes at r
      rw [sum_next, sum_next, e] at r
      exact cancel _ _ _ r
    intro i l
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | inl lt => exact ih low i lt
    | inr eq => exact eq.symm ▸ e

theorem gap_zero (a b : R) : gap a b = 0 ↔ a = b := by
  constructor
  · intro h
    cases cover a b with
    | inl e => rw [h, zeroR] at e; exact e
    | inr e => rw [h, zeroR] at e; exact e.symm
  · intro h
    cases h
    have e : a + gap a a = a := (cover a a).elim id id
    exact cancel _ _ a ((swap _ _).trans (e.trans (zeroL a).symm))

theorem weight_nonzero (k : Nat) : weight (R := R) k ≠ 0 := by
  induction k with
  | zero => exact proper
  | succ k ih =>
    rw [weight_next]
    intro e
    cases regular _ _ e with
    | inl l => exact ih l
    | inr r => exact proper (pointed _ _ ((swap _ _).trans r))

def defect (n : Nat) (a b : Nat → R) : R :=
  sum n fun k => weight k * sq (gap (modes n a k) (modes n b k))

theorem weighted_gap (a b : R) (k : Nat) :
    weight k * sq a + weight k * sq b = twice (weight k * (a*b)) + weight k * sq (gap a b) := by
  rw [← expand, two_square_balance a b _ (cover a b), expand, twice, expand]
  rfl

theorem gaussian_gram_balance (n : Nat) (a b : Nat → R) :
    gram n a a + gram n b b = twice (gram n a b) + defect n a b := by
  rw [gaussian_gram_factorization, gaussian_gram_factorization, gaussian_gram_factorization]
  unfold inner twice defect
  rw [← sum_plus, ← sum_plus, ← sum_plus]
  apply sum_congr
  intro i _
  exact weighted_gap _ _ _

theorem sum_pointed (n : Nat) (f : Nat → R) (h : sum n f = 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [sum_next] at h
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl l => exact ih (pointed _ _ h) i l
    | inr e => cases e; exact pointed _ _ ((swap _ _).trans h)

/-- The signed row a-b has zero energy exactly when its coefficients cancel. -/
theorem gaussian_gram_strict (n : Nat) (a b : Nat → R) :
    gram n a a + gram n b b = twice (gram n a b) ↔ ∀ i, i < n → a i = b i := by
  constructor
  · intro eq
    have h : defect n a b = 0 := by
      apply cancel _ _ (twice (gram n a b))
      rw [swap, ← gaussian_gram_balance, eq, zeroL]
    apply modes_injective n a b
    intro k hk
    have z := sum_pointed n _ h k hk
    have s := (regular _ _ z).resolve_left (weight_nonzero k)
    exact (gap_zero _ _).mp ((regular _ _ s).elim id id)
  · intro eq
    have h : defect n a b = 0 := by
      apply sum_zero
      intro k _
      have e : modes n a k = modes n b k :=
        sum_congr n fun i l => congrArg (fun x => x * row i k) (eq i l)
      rw [(gap_zero _ _).mpr e, sq, vanish, vanish]
    rw [gaussian_gram_balance, h, zeroR]

theorem gaussian_wirtinger_identity (n : Nat) (a b c d : Nat → R) :
    gram n a a + gram n b b + (gram n c c + gram n d d) =
      twice (gram n a d + gram n b c) + (defect n a d + defect n b c) := by
  rw [swap (gram n c c), rearrange, gaussian_gram_balance, gaussian_gram_balance, rearrange]
  exact congrArg (fun t => t + (defect n a d + defect n b c))
    (rearrange (gram n a d) (gram n a d) (gram n b c) (gram n b c))

end PositiveCone

section Reflection

theorem product_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

theorem cancel_tail (a b c : Nat) (h : a+c = b+c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem sub_suffix (a b : Nat) : (a+b)-b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem restore_gap {a b : Nat} (h : a ≤ b) : b-a+a = b := by
  obtain ⟨d,rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm a d, sub_suffix]

instance naturals : Coeff Nat where
  add := Nat.add
  mul := Nat.mul
  zero := 0
  one := 1
  assoc := Nat.add_assoc
  swap := Nat.add_comm
  zeroR := Nat.add_zero
  group := product_assoc
  flip := Nat.mul_comm
  unitR := Nat.mul_one
  vanish := Nat.mul_zero
  expand := Nat.mul_add

instance distances : Cone Nat where
  gap a b := if a < b then b-a else a-b
  cover a b := by
    cases Nat.decLt a b with
    | isTrue h =>
      rw [ite_eq_left h]
      exact Or.inl ((Nat.add_comm _ _).trans (restore_gap (Nat.le_of_lt h)))
    | isFalse h =>
      rw [ite_eq_right h]
      exact Or.inr ((Nat.add_comm _ _).trans (restore_gap (Nat.le_of_not_gt h)))
  cancel := cancel_tail
  pointed _ _ h := (Nat.add_eq_zero_iff.mp h).1
  regular _ _ h := Nat.mul_eq_zero.mp h
  proper := Nat.ne_of_gt Nat.zero_lt_one

open Cone

theorem gaussian_gram_matrix_nonneg (n : Nat) (a b : Nat → Nat) :
    twice (gram n a b) ≤ gram n a a + gram n b b :=
  Nat.le.intro (gaussian_gram_balance n a b).symm

/-- Common denominator D, numerator x and reflected numerator y = D - x.
The common height can be shifted by any integer before this calculation. -/
theorem reflected_balance (x y t : Nat) :
    sq x + sq t + (sq t + sq y) = twice (x*y + t*t) + sq (gap x y) := by
  have e := wirtinger_orientation x t t y (gap x y) 0 (cover x y) (Or.inl rfl)
  exact e

theorem reflected_equality (x y t : Nat) :
    sq x + sq t + (sq t + sq y) = twice (x*y + t*t) ↔ x = y := by
  rw [reflected_balance]
  constructor
  · intro h
    have e : sq (gap x y) = 0 :=
      cancel_tail _ _ _ ((Nat.add_comm _ _).trans (h.trans (Nat.zero_add _).symm))
    exact (gap_zero x y).mp ((Nat.mul_eq_zero.mp e).elim id id)
  · intro h
    rw [(gap_zero _ _).mpr h]
    rfl

theorem cancel_order (x y z : Nat) (h : x+z ≤ y+z) : x ≤ y := by
  obtain ⟨u,e⟩ := Nat.le.dest h
  apply Nat.le.intro (k := u)
  apply cancel_tail _ _ z
  rw [Nat.add_assoc, Nat.add_comm u z, ← Nat.add_assoc, e]

/-- Reflection turns a one-sided bound on a zero set into vanishing defect.
The symmetry is a hypothesis on a predicate, with no analytic existence claim. -/
theorem functional_equation_rigidity (D : Nat) (Z : Nat → Nat → Prop)
    (reflection : ∀ x y t, x+y = D → Z x t → Z y t) :
    (∀ x y t, x+y = D → Z x t → x+x ≤ D) ↔
    (∀ x y t, x+y = D → Z x t → sq x + sq t + (sq t + sq y) = twice (x*y + t*t)) := by
  constructor
  · intro upper x y t e h
    have e' := (Nat.add_comm y x).trans e
    have l := upper x y t e h
    have r := upper y x t e' (reflection x y t e h)
    rw [← e'] at l
    rw [← e] at r
    exact (reflected_equality x y t).mpr (Nat.le_antisymm (cancel_order x y x l) (cancel_order y x y r))
  · intro exactForm x y t e h
    have eq := (reflected_equality x y t).mp (exactForm x y t e h)
    rw [← e, eq]
    exact Nat.le_refl _

end Reflection

section WordUpdate

open Cone

/-- Exact readings 0 through 2^32 - 1, plus an absorbing upper interval. -/
def limit : Nat := 4294967296

def readout (n : Nat) : Nat := if n < limit then n else limit

theorem read_small {n : Nat} (h : n < limit) : readout n = n := ite_eq_left h

theorem read_large {n : Nat} (h : limit ≤ n) : readout n = limit :=
  ite_eq_right (Nat.not_lt_of_le h)

theorem read_bound (n : Nat) : readout n ≤ limit := by
  cases Nat.decLt n limit with
  | isTrue l => rw [read_small l]; exact Nat.le_of_lt l
  | isFalse h => rw [read_large (Nat.le_of_not_gt h)]; exact Nat.le_refl _

theorem read_add (n y : Nat) : readout (readout n + y) = readout (n + y) := by
  cases Nat.decLt n limit with
  | isTrue h => rw [read_small h]
  | isFalse h =>
    have l := Nat.le_of_not_gt h
    rw [read_large l, read_large (Nat.le_add_right limit y),
      read_large (Nat.le_trans l (Nat.le_add_right n y))]

theorem read_mod {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x => exact ite_eq_right (Nat.not_le_of_lt h)

theorem short_remainder {x m fuel : Nat} (p : 0 < m) (l : x < m) (f : x < fuel) :
    Nat.modCore.go m p fuel x f = x := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero x f)
  | succ fuel =>
    rw [Nat.modCore.go, dite_eq_right (Nat.not_le_of_lt l)]

theorem remove_word_period {x m : Nat} (l : x < m) : (m+x) % m = x := by
  have p := Nat.zero_lt_of_lt l
  have le : m ≤ m+x := Nat.le_add_right _ _
  have small : (m+x)-m = x := by rw [Nat.add_comm, sub_suffix]
  have lt : (m+x)-m < m := small.symm ▸ l
  have step : (m+x) % m = Nat.modCore (m+x) m := by
    generalize m+x = z at le ⊢
    cases z with
    | zero => exact False.elim (Nat.not_le_of_lt p le)
    | succ z => exact ite_eq_left le
  rw [step]
  unfold Nat.modCore
  rw [dite_eq_left p]
  rw [Nat.modCore.go, dite_eq_left le, short_remainder p lt, small]

theorem word_subtract (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a-b).toNat = a.toNat-b.toNat := by
  have e : 2^64 - b.toNat + a.toNat = 2^64 + (a.toNat - b.toNat) := by
    have r := restore_gap h
    rw [Nat.add_comm] at r
    calc
      _ = 2^64 - b.toNat + (b.toNat + (a.toNat - b.toNat)) :=
        congrArg (fun z => 2^64 - b.toNat + z) r.symm
      _ = _ := by rw [← Nat.add_assoc, restore_gap (Nat.le_of_lt b.toNat_lt_size)]
  rw [UInt64.toNat_sub, e, remove_word_period (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.toNat_lt_size)]

theorem word_gap (a b : UInt64) :
    (if a < b then b-a else a-b).toNat = gap a.toNat b.toNat := by
  change _ = if a.toNat < b.toNat then b.toNat-a.toNat else a.toNat-b.toNat
  cases UInt64.decLt a b with
  | isTrue h =>
    have l := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h, ite_eq_left l, word_subtract _ _ (Nat.le_of_lt l)]
  | isFalse h =>
    have l : ¬ a.toNat < b.toNat := fun lt => h (UInt64.lt_iff_toNat_lt.mpr lt)
    rw [ite_eq_right h, ite_eq_right l, word_subtract _ _ (Nat.le_of_not_gt l)]

/-- A positive weight is stored minus one. The cap itself is an absorbing symbol. -/
def observe (s w a b : UInt64) : UInt64 :=
  let d := if a < b then b - a else a - b
  if s < 4294967296 then
    if d < 1 then s
    else if w < 4294967296 then
      if d < 65536 then
        let z := s + (w + 1) * (d * d)
        if z < 4294967296 then z else 4294967296
      else 4294967296
    else 4294967296
  else 4294967296

theorem observer_equation (s w a b : UInt64) :
    observe s w a b =
      let d := if a < b then b - a else a - b
      if s < 4294967296 then
        if d < 1 then s
        else if w < 4294967296 then
          if d < 65536 then
            let z := s + (w + 1) * (d * d)
            if z < 4294967296 then z else 4294967296
          else 4294967296
        else 4294967296
      else 4294967296 := rfl

/-- A guarded product and its final addition fit in one unsigned word. -/
theorem safe_product {s w d : Nat} (hs : s < limit) (hw : w < limit) (hd : d < 65536) :
    s + (w+1) * (d*d) < 2^64 :=
  have t : d*d ≤ 4294967295 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt_succ hd) (Nat.le_of_lt_succ hd)) (by decide)
  have b : (w+1)*(d*d) ≤ limit*4294967295 := Nat.mul_le_mul hw t
  show s + (w+1) * (d*d) < limit + limit * 4294967295 from
    Nat.add_lt_add_of_lt_of_le hs b

theorem small_word_update (s w d : UInt64) (hs : s.toNat < limit)
    (hw : w.toNat < limit) (hd : d.toNat < 65536) :
    (s + (w+1)*(d*d)).toNat = s.toNat + (w.toNat+1)*(d.toNat*d.toNat) := by
  have all := safe_product hs hw hd
  have mul := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) all
  have sqr := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos w.toNat)) mul
  have one : w.toNat+1 < 2^64 := Nat.lt_of_le_of_lt hw (show limit < 2^64 by decide)
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_mul,
    read_mod one, read_mod sqr, read_mod mul, read_mod all]

theorem clip_word (z : UInt64) :
    (if z < 4294967296 then z else 4294967296).toNat = readout z.toNat := by
  cases UInt64.decLt z 4294967296 with
  | isTrue h => rw [ite_eq_left h, read_small (UInt64.lt_iff_toNat_lt.mp h)]
  | isFalse h =>
    have l : limit ≤ z.toNat := Nat.le_of_not_gt fun lt => h (UInt64.lt_iff_toNat_lt.mpr lt)
    rw [ite_eq_right h, read_large l]
    rfl

theorem observer_decodes (s w a b : UInt64) :
    (observe s w a b).toNat =
      readout (s.toNat + (w.toNat+1) * sq (gap a.toNat b.toNat)) := by
  rw [observer_equation, ← word_gap]
  generalize (if a < b then b-a else a-b) = d
  dsimp only
  cases UInt64.decLt s 4294967296 with
  | isFalse hs =>
    have l : limit ≤ s.toNat := Nat.le_of_not_gt fun lt => hs (UInt64.lt_iff_toNat_lt.mpr lt)
    rw [ite_eq_right hs, read_large (Nat.le_trans l (Nat.le_add_right _ _))]
    rfl
  | isTrue hs =>
    have sl : s.toNat < limit := UInt64.lt_iff_toNat_lt.mp hs
    rw [ite_eq_left hs]
    cases UInt64.decLt d 1 with
    | isTrue hd =>
      have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp hd))
      rw [ite_eq_left hd, z, sq, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, read_small sl]
    | isFalse hd =>
      rw [ite_eq_right hd]
      have p : 0 < d.toNat := Nat.le_of_not_gt fun lt => hd (UInt64.lt_iff_toNat_lt.mpr lt)
      cases UInt64.decLt w 4294967296 with
      | isFalse hw =>
        have l : limit ≤ w.toNat := Nat.le_of_not_gt fun lt => hw (UInt64.lt_iff_toNat_lt.mpr lt)
        have r := Nat.le_trans (Nat.le_trans l (Nat.le_succ _))
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos p p))
        rw [ite_eq_right hw, sq, read_large (Nat.le_trans r (Nat.le_add_left _ _))]
        rfl
      | isTrue hw =>
        rw [ite_eq_left hw]
        cases UInt64.decLt d 65536 with
        | isFalse hi =>
          have l : 65536 ≤ d.toNat := Nat.le_of_not_gt fun lt => hi (UInt64.lt_iff_toNat_lt.mpr lt)
          have r : limit ≤ (w.toNat+1) * (d.toNat*d.toNat) :=
            Nat.le_trans (Nat.mul_le_mul l l) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          rw [ite_eq_right hi, sq, read_large (Nat.le_trans r (Nat.le_add_left _ _))]
          rfl
        | isTrue hi =>
          rw [ite_eq_left hi]
          exact (clip_word _).trans (congrArg readout (small_word_update s w d sl
            (UInt64.lt_iff_toNat_lt.mp hw) (UInt64.lt_iff_toNat_lt.mp hi)))

end WordUpdate

section CumulativeEnergy

open Cone

def energy (s : Nat) (w a b : Nat → Nat) (n : Nat) : Nat :=
  s + sum n (fun k => (w k + 1) * sq (gap (a k) (b k)))

theorem energy_transition (s : Nat) (w a b : Nat → Nat) (n : Nat) :
    energy s w a b (n+1) = energy s w a b n + (w n + 1) * sq (gap (a n) (b n)) ∧
    energy s w a b n ≤ energy s w a b (n+1) := by
  unfold energy
  rw [sum_next, ← Nat.add_assoc]
  exact ⟨rfl, Nat.le_add_right _ _⟩

/-- The state at time zero includes the same saturation as every later state. -/
noncomputable def trajectory (s : UInt64) (w a b : Nat → UInt64) : Nat → UInt64 :=
  Nat.rec (if s < 4294967296 then s else 4294967296) fun k t => observe t (w k) (a k) (b k)

theorem trajectory_decodes (s : UInt64) (w a b : Nat → UInt64) (n : Nat) :
    (trajectory s w a b n).toNat = readout (energy s.toNat
      (fun i => (w i).toNat) (fun i => (a i).toNat) (fun i => (b i).toNat) n) := by
  induction n with
  | zero => exact clip_word s
  | succ n ih =>
    obtain ⟨e,h⟩ := energy_transition s.toNat (fun i => (w i).toNat)
      (fun i => (a i).toNat) (fun i => (b i).toNat) n
    change (observe (trajectory s w a b n) (w n) (a n) (b n)).toNat = _
    rw [observer_decodes, ih]
    cases Nat.decLt ( energy s.toNat (fun i => (w i).toNat)
      (fun i => (a i).toNat) (fun i => (b i).toNat) n) limit with
    | isTrue l => rw [read_small l, e]
    | isFalse l =>
      have t := Nat.le_of_not_gt l
      rw [read_large t, read_large (Nat.le_add_right limit _), read_large (Nat.le_trans t h)]

theorem read_second (x y : Nat) : readout (x + readout y) = readout (x+y) := by
  rw [Nat.add_comm x _, read_add, Nat.add_comm]

theorem read_zero (a : Nat) : readout a = 0 ↔ a = 0 := by
  cases Nat.decLt a limit with
  | isTrue l => rw [read_small l]
  | isFalse h =>
    have l := Nat.le_of_not_gt h
    rw [read_large l]
    exact ⟨fun e => False.elim (Nat.ne_of_gt (show 0 < limit by decide) e),
      fun e => False.elim (h (e.symm ▸ (show 0 < limit by decide)))⟩

theorem clip_distance (w d : Nat) :
    readout ((w+1) * sq (readout d)) = readout ((w+1) * sq d) := by
  cases Nat.decLt d limit with
  | isTrue l => rw [read_small l]
  | isFalse h =>
    have l := Nat.le_of_not_gt h
    have p : 0 < limit := by decide
    have large (m : Nat) (h : limit ≤ m) : limit ≤ (w+1) * sq m :=
      Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le p h))
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos w)))
    rw [read_large l, read_large (large limit (Nat.le_refl _)), read_large (large d l)]

theorem clip_signal (w d : Nat) :
    readout ((readout w + 1) * sq (readout d)) = readout ((w+1) * sq d) := by
  rw [clip_distance]
  cases d with
  | zero => rfl
  | succ d =>
    cases Nat.decLt w limit with
    | isTrue l => rw [read_small l]
    | isFalse h =>
      have l := Nat.le_of_not_gt h
      have p : 0 < sq (d+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have large (m : Nat) (h : limit ≤ m) : limit ≤ (m+1) * sq (d+1) :=
        Nat.le_trans h (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ p))
      rw [read_large l, read_large (large limit (Nat.le_refl _)), read_large (large w l)]

noncomputable def encode (n : Nat) : UInt64 :=
  UInt64.ofNatLT (readout n) (Nat.lt_of_le_of_lt (read_bound n) (by decide : limit < UInt64.size))

theorem encode_exact (n : Nat) : (encode n).toNat = readout n := UInt64.toNat_ofNatLT

theorem distance_to_zero (n : Nat) : gap n 0 = n := by
  change (if n < 0 then 0-n else n-0) = n
  rw [ite_eq_right (Nat.not_lt_zero _)]
  rfl

theorem compressed_energy (s : UInt64) (w d : Nat → Nat) (n : Nat) :
    (trajectory s (fun k => encode (w k)) (fun k => encode (d k)) (fun _ => 0) n).toNat =
      readout (s.toNat + sum n (fun k => (w k + 1) * sq (d k))) := by
  rw [trajectory_decodes]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(energy_transition _ _ _ _ n).1, ← read_add, ih, read_add]
    rw [encode_exact, encode_exact, UInt64.toNat_zero, distance_to_zero,
      ← read_second, clip_signal, read_second, sum_next, Nat.add_assoc]

end CumulativeEnergy

section PolynomialReadout

open Cone

/-- Both source columns may exceed the word width. Take their difference first. -/
noncomputable def accumulate (s : UInt64) (v f g : Nat → Nat) (n : Nat) : UInt64 :=
  trajectory s (fun k => encode (v k - 1)) (fun k => encode (gap (f k) (g k))) (fun _ => 0) n

theorem accumulate_exact (s : UInt64) (v f g : Nat → Nat) (n : Nat)
    (pos : ∀ i, i < n → 0 < v i) :
    (accumulate s v f g n).toNat = readout (s.toNat + sum n (fun k => v k * sq (gap (f k) (g k)))) := by
  unfold accumulate
  rw [compressed_energy]
  apply congrArg readout
  apply congrArg (Nat.add s.toNat)
  exact sum_congr _ fun i l => congrArg (fun w => w * sq (gap (f i) (g i))) (restore_gap (pos i l))

noncomputable def measure (s : UInt64) (n : Nat) (a b : Nat → Nat) : UInt64 :=
  accumulate s weight (modes n a) (modes n b) n

theorem modal_trajectory (s : UInt64) (n : Nat) (a b : Nat → Nat) :
    (measure s n a b).toNat = readout (s.toNat + defect n a b) :=
  accumulate_exact _ _ _ _ _ fun k _ => Nat.pos_of_ne_zero (weight_nonzero k)

/-- Two consecutive passes recover the clipped oriented defect directly
from four raw Gram values and their two cross terms. -/
theorem oriented_gram_readout (s : UInt64) (n : Nat) (a b c d : Nat → Nat) :
    (measure (measure s n a d) n b c).toNat =
      readout (s.toNat + (gram n a a + gram n b b + (gram n c c + gram n d d) -
        twice (gram n a d + gram n b c))) := by
  rw [modal_trajectory, modal_trajectory, read_add, Nat.add_assoc, gaussian_wirtinger_identity,
    Nat.add_comm (twice _), sub_suffix]

theorem gram_zero_readout (n : Nat) (a b : Nat → Nat) :
    (measure 0 n a b).toNat = 0 ↔ ∀ i, i < n → a i = b i := by
  rw [modal_trajectory, UInt64.toNat_zero, Nat.zero_add]
  have e := gaussian_gram_balance n a b
  constructor
  · intro h
    rw [(read_zero _).mp h, Nat.add_zero] at e
    exact (gaussian_gram_strict n a b).mp e
  · intro h
    have r := (gaussian_gram_strict n a b).mpr h
    apply (read_zero _).mpr
    apply cancel_tail _ _ (twice (gram n a b))
    rw [Nat.add_comm (defect _ _ _), ← e, r, Nat.zero_add]

theorem reflected_step (s x y t : UInt64) :
    (observe s 0 x y).toNat =
      readout (s.toNat + (sq x.toNat + sq t.toNat + (sq t.toNat + sq y.toNat) -
        twice (x.toNat * y.toNat + t.toNat * t.toNat))) := by
  rw [observer_decodes, reflected_balance, Nat.add_comm (twice _), sub_suffix,
    UInt64.toNat_zero, Nat.one_mul]

end PolynomialReadout

section SignedNodes

variable {R : Type u} [Coeff R]
open Coeff

/-- A signed input is encoded by two nonnegative coordinates whose
difference is the represented value. The same convention applies to nodes. -/
def blend (x y a b : R) : R := x*a + y*b

def powers (x y : R) : Nat → R × R :=
  Nat.rec (1,0) fun _ p => (blend x y p.1 p.2, blend x y p.2 p.1)

def atom (x y a b : R) (r : Nat) : R :=
  blend (powers x y r).1 (powers x y r).2 a b

def samples (n : Nat) (x y a b : Nat → R) (r : Nat) : R :=
  sum n fun i => atom (x i) (y i) (a i) (b i) r

def deflate (x y a b : Nat → R) (j i : Nat) : R :=
  blend (x i + y j) (y i + x j) (a i) (b i)

theorem blend_product (p q x y a b : R) :
    blend p q (blend x y a b) (blend x y b a) = blend (blend x y p q) (blend x y q p) a b := by
  unfold blend
  rw [expand, expand, spread, spread, group, group, group, group]
  rw [leftMul p x, leftMul p y, leftMul q x, leftMul q y,
    swap (x*(q*b)), rearrange, swap (y*(p*b))]

theorem blend_shift (p q x y u v a b : R) :
    blend p q (blend (x+u) (y+v) a b) (blend (x+u) (y+v) b a) =
      blend (blend x y p q) (blend x y q p) a b + blend u v (blend p q a b) (blend p q b a) := by
  rw [blend_product, blend_product]
  have e (s t : R) : blend (x+u) (y+v) s t = blend x y s t + blend u v s t := by
    unfold blend
    rw [spread, spread, rearrange]
  have f (s t : R) : blend p q s t = blend s t p q := by
    unfold blend
    rw [Coeff.flip p, Coeff.flip q]
  rw [e, e, f u v]
  have g : blend p q v u = blend u v q p := by
    rw [f]
    exact swap _ _
  rw [g]
  exact (show ∀ z l m k : R, blend (z+l) (m+k) a b = blend z m a b + blend l k a b by
    intro z l m k
    unfold blend
    rw [spread, spread, rearrange]) _ _ _ _

theorem sample_deflation (n : Nat) (x y a b : Nat → R) (r : Nat) :
    samples (n+1) x y (deflate x y a b n) (deflate x y b a n) r =
      samples (n+1) x y a b (r+1) + blend (y n) (x n) (samples (n+1) x y a b r)
        (samples (n+1) x y b a r) := by
  unfold samples
  rw [blend, ← scalar_sum, ← scalar_sum, ← sum_plus, ← sum_plus]
  apply sum_congr
  intro i _
  exact blend_shift (powers (x i) (y i) r).1 (powers (x i) (y i) r).2
    (x i) (y i) (y n) (x n) (a i) (b i)

theorem samples_zero (n : Nat) (x y a b : Nat → R) :
    samples n x y a b 0 = sum n a := by
  apply sum_congr
  intro i _
  change 1 * a i + 0 * b i = a i
  rw [unitL, vanishL, zeroR]

end SignedNodes

section Vandermonde

variable {R : Type u} [Coeff R]
open Coeff

open Cone
variable [Cone R]

theorem cancel_product (a b d : R) (hd : d ≠ 0) (h : a*d = b*d) : a = b := by
  have vanishGap {x y g : R} (e : x+g = y) (same : x*d = y*d) : g = 0 := by
    rw [← e, spread] at same
    have z : g*d = 0 := cancel _ _ (x*d) ((swap _ _).trans (same.symm.trans (zeroL _).symm))
    exact (regular _ _ z).resolve_right hd
  apply (gap_zero _ _).mp
  exact (cover a b).elim (fun t => vanishGap t h) (fun t => vanishGap t h.symm)

theorem blend_injective (x y a b : R) (l : x ≠ y)
    (h : blend x y a b = blend x y b a) : a = b := by
  have remove {u v d : R} (e : u+d = v) (same : blend u v a b = blend u v b a)
      (ne : u ≠ v) : a = b := by
    unfold blend at same
    rw [← e, spread, spread, ← assoc, ← assoc, swap (u*b) (u*a)] at same
    have q : d*b = d*a :=
      cancel _ _ (u*a+u*b) ((swap _ _).trans (same.trans (swap _ _)))
    have nz : d ≠ 0 := fun hd => ne (by rw [← e, hd, zeroR])
    exact cancel_product _ _ _ nz ((Coeff.flip a d).trans (q.symm.trans (Coeff.flip d b)))
  cases cover x y with
  | inl e => exact remove e h l
  | inr e =>
    have f : blend y x a b = blend y x b a := (swap _ _).trans (h.symm.trans (swap _ _))
    exact remove e f (fun he => l he.symm)

def separated (n : Nat) (x y : Nat → R) : Prop :=
  ∀ i j, i < j → j < n → x i + y j ≠ y i + x j

theorem drop_last_node (n : Nat) (x y a b : Nat → R)
    (eq : ∀ r, r < n+1 → samples (n+1) x y a b r = samples (n+1) x y b a r)
    (r : Nat) (l : r < n) :
    samples n x y (deflate x y a b n) (deflate x y b a n) r =
      samples n x y (deflate x y b a n) (deflate x y a b n) r := by
  have h : samples (n+1) x y (deflate x y a b n) (deflate x y b a n) r =
      samples (n+1) x y (deflate x y b a n) (deflate x y a b n) r := by
    rw [sample_deflation, sample_deflation, eq r (Nat.lt_succ_of_lt l),
      eq (r+1) (Nat.succ_lt_succ l)]
  have t : deflate x y a b n n = deflate x y b a n n := by
    unfold deflate blend
    rw [swap (y n) (x n), swap]
  unfold samples at h
  rw [sum_next, sum_next, t] at h
  exact cancel _ _ _ h

/-- Elimination of the last node replaces every signed coefficient by
its product with a nonzero node difference. No field division is needed. -/
theorem signed_vandermonde (n : Nat) (x y a b : Nat → R) (sep : separated n x y)
    (eq : ∀ r, r < n → samples n x y a b r = samples n x y b a r) :
    ∀ i, i < n → a i = b i := by
  induction n generalizing a b with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have prev := ih _ _ (fun i j l h => sep i j l (Nat.lt_succ_of_lt h))
      (drop_last_node n x y a b eq)
    have low (i : Nat) (l : i < n) : a i = b i :=
      blend_injective _ _ _ _ (sep i n l (Nat.lt_succ_self _)) (prev i l)
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl l => exact low i l
    | inr e =>
      cases e
      have h := eq 0 (Nat.succ_pos _)
      rw [samples_zero, samples_zero, sum_next, sum_next, sum_congr n low] at h
      exact cancel _ _ _ ((swap _ _).trans (h.trans (swap _ _)))

end Vandermonde

section SampledForms

variable {R : Type u} [Coeff R]
open Coeff

/-- The two columns of each signed power expansion are kept separate.
The signed form subtracts both cross terms by an additive balance. -/
def sampledGram (n m : Nat) (x y w a b c d : Nat → R) : R :=
  sum m fun r => w r * sum n fun i => sum n fun j =>
    atom (x i) (y i) (a i) (b i) r * atom (x j) (y j) (c j) (d j) r

theorem product_of_sums (n : Nat) (f g : Nat → R) :
    (sum n fun i => sum n fun j => f i * g j) = sum n f * sum n g := by
  rw [Coeff.flip, ← scalar_sum]
  apply sum_congr
  intro i _
  rw [scalar_sum, Coeff.flip]

theorem sampled_gram_factorization (n m : Nat) (x y w a b c d : Nat → R) :
    sampledGram n m x y w a b c d =
      sum m fun r => w r * (samples n x y a b r * samples n x y c d r) := by
  apply sum_congr
  intro r _
  exact congrArg (fun z => w r * z) (product_of_sums n
    (fun i => atom (x i) (y i) (a i) (b i) r) (fun j => atom (x j) (y j) (c j) (d j) r))

open Cone
variable [Cone R]

def sampledEnergy (n m : Nat) (x y w a b : Nat → R) : R :=
  sum m fun r => w r * sq (gap (samples n x y a b r) (samples n x y b a r))

theorem sampled_gram_balance (n m : Nat) (x y w a b : Nat → R) :
    sampledGram n m x y w a b a b + sampledGram n m x y w b a b a =
      twice (sampledGram n m x y w a b b a) + sampledEnergy n m x y w a b := by
  rw [sampled_gram_factorization, sampled_gram_factorization, sampled_gram_factorization]
  unfold twice sampledEnergy
  rw [← sum_plus, ← sum_plus, ← sum_plus]
  apply sum_congr
  intro r _
  rw [← expand, ← expand, ← expand]
  exact congrArg (fun z => w r * z) (two_square_balance _ _ _ (cover _ _))

/-- The order may exceed the number of signed nodes. Only weights below
that number need be nonzero. The remaining columns may have zero weight. -/
theorem sampled_gram_strict (n m : Nat) (x y w a b : Nat → R) (size : n ≤ m)
    (sep : separated n x y) (pos : ∀ r, r < n → w r ≠ 0) :
    sampledEnergy n m x y w a b = 0 ↔ ∀ i, i < n → a i = b i := by
  constructor
  · intro h
    apply signed_vandermonde n x y a b sep
    intro r hr
    have e := sum_pointed m _ h r (Nat.lt_of_lt_of_le hr size)
    have z := (regular _ _ e).resolve_left (pos r hr)
    exact (gap_zero _ _).mp ((regular _ _ z).elim id id)
  · intro eq
    apply sum_zero
    intro r _
    have e : samples n x y a b r = samples n x y b a r := by
      apply sum_congr
      intro i l
      rw [eq i l]
    rw [(gap_zero _ _).mpr e, sq, vanish, vanish]

theorem sampled_gram_readout (s : UInt64) (n m : Nat) (x y w a b : Nat → Nat)
    (pos : ∀ r, r < m → 0 < w r) :
    (accumulate s w (samples n x y a b) (samples n x y b a) m).toNat =
      readout (s.toNat + (sampledGram n m x y w a b a b + sampledGram n m x y w b a b a -
        twice (sampledGram n m x y w a b b a))) := by
  rw [accumulate_exact _ _ _ _ _ pos, sampled_gram_balance, Nat.add_comm (twice _), sub_suffix]
  rfl

theorem sampled_zero_readout (n m : Nat) (x y w a b : Nat → Nat) (size : n ≤ m)
    (sep : separated n x y) (pos : ∀ r, r < m → 0 < w r) :
    (accumulate 0 w (samples n x y a b) (samples n x y b a) m).toNat = 0 ↔
      ∀ i, i < n → a i = b i := by
  rw [sampled_gram_readout _ _ _ _ _ _ _ _ pos, sampled_gram_balance,
    Nat.add_comm (twice _), sub_suffix, UInt64.toNat_zero, Nat.zero_add]
  exact (read_zero _).trans (sampled_gram_strict _ _ _ _ _ _ _ size sep
    fun r hr => Nat.ne_of_gt (pos r (Nat.lt_of_lt_of_le hr size)))

end SampledForms

section MellinExpansion

variable {R : Type u} [Coeff R]
open Coeff

/-- Clear all factorial denominators at order m with the common scale m!.
This is the finite normalized Gaussian Mellin kernel in logarithmic coordinates. -/
def rising (r : Nat) : Nat → R :=
  Nat.rec 1 fun i a => a * (count (r+i) + 1)

def taylorWeight (m r : Nat) : R := rising r (m-r)

theorem factorial_split (r i : Nat) :
    weight (R := R) r * rising r i = weight (r+i) := by
  induction i with
  | zero => exact unitR _
  | succ i ih =>
    change weight r * (rising r i * (count (r+i) + 1)) = weight (R := R) ((r+i)+1)
    rw [← group, ih, weight_next]

theorem mellin_hermite_duality {m r : Nat} (h : r ≤ m) :
    inner (m+1) (hermite r) (hermite r) * taylorWeight (R := R) m r = weight m := by
  rw [hermite_orthogonality (Nat.lt_succ_of_le h), ite_eq_left rfl,
    taylorWeight, factorial_split, Nat.add_comm, restore_gap h]

theorem gaussian_gram_symmetric (n : Nat) (a b : Nat → R) :
    gram n a b = gram n b a := by
  rw [gaussian_gram_factorization, gaussian_gram_factorization, inner_swap]

theorem sampled_gram_symmetric (n m : Nat) (x y w a b c d : Nat → R) :
    sampledGram n m x y w a b c d = sampledGram n m x y w c d a b := by
  rw [sampled_gram_factorization, sampled_gram_factorization]
  exact sum_congr m fun r _ => congrArg (fun z => w r * z) (Coeff.flip _ _)

open Cone
variable [Cone R]

theorem taylor_nonzero {m r : Nat} (h : r < m+1) : taylorWeight (R := R) m r ≠ 0 := by
  intro e
  have t := mellin_hermite_duality (R := R) (Nat.le_of_lt_succ h)
  rw [e, vanish] at t
  exact weight_nonzero m t.symm

theorem gaussian_mellin_strict (n m : Nat) (x y a b : Nat → R)
    (size : n ≤ m+1) (sep : separated n x y) :
    sampledGram n (m+1) x y (taylorWeight m) a b a b + sampledGram n (m+1) x y (taylorWeight m) b a b a =
      twice (sampledGram n (m+1) x y (taylorWeight m) a b b a) ↔ ∀ i, i < n → a i = b i := by
  have e := sampled_gram_strict n (m+1) x y (taylorWeight m) a b size sep
    (fun _ l => taylor_nonzero (Nat.lt_of_lt_of_le l size))
  rw [sampled_gram_balance]
  constructor
  · intro h
    apply e.mp
    exact cancel _ _ _ ((swap _ _).trans (h.trans (zeroL _).symm))
  · intro h
    rw [e.mpr h, zeroR]

theorem gaussian_mellin_readout (n m : Nat) (x y a b : Nat → Nat)
    (size : n ≤ m+1) (sep : separated n x y) :
    (accumulate 0 (taylorWeight m) (samples n x y a b) (samples n x y b a) (m+1)).toNat = 0 ↔
      ∀ i, i < n → a i = b i :=
  sampled_zero_readout _ _ _ _ _ _ _ size sep fun _ h => Nat.pos_of_ne_zero (taylor_nonzero h)

end MellinExpansion

section Bounds

open Cone

theorem prefix_bound {k n : Nat} (h : k ≤ n) (f : Nat → Nat) : sum k f ≤ sum n f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [sum_next]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Signed Bessel inequality for every initial segment of the Hermite basis. -/
theorem hermite_bessel {k n : Nat} (h : k ≤ n) (a b : Nat → Nat) :
    twice (gram n a b) + sum k (fun i => weight i * sq (gap (modes n a i) (modes n b i))) ≤
      gram n a a + gram n b b := by
  rw [gaussian_gram_balance]
  exact Nat.add_le_add_left (prefix_bound h _) _

theorem mellin_gram_nonnegative (n m : Nat) (x y w a b : Nat → Nat) :
    twice (sampledGram n m x y w a b b a) ≤
      sampledGram n m x y w a b a b + sampledGram n m x y w b a b a :=
  Nat.le.intro (sampled_gram_balance n m x y w a b).symm

theorem reflected_lyapunov (x y t : Nat) :
    twice (x*y + t*t) ≤ sq x + sq t + (sq t + sq y) :=
  Nat.le.intro (reflected_balance x y t).symm

theorem readout_threshold (n : Nat) : readout n = limit ↔ limit ≤ n := by
  constructor
  · intro h
    cases Nat.decLt n limit with
    | isTrue l => exact False.elim (Nat.ne_of_lt l ((read_small l).symm.trans h))
    | isFalse h => exact Nat.le_of_not_gt h
  · exact read_large

theorem trajectory_threshold (s : UInt64) (w a b : Nat → UInt64) (n : Nat) :
    (trajectory s w a b n).toNat = limit ↔ limit ≤ energy s.toNat
      (fun i => (w i).toNat) (fun i => (a i).toNat) (fun i => (b i).toNat) n := by
  rw [trajectory_decodes]
  exact readout_threshold _

theorem recover_prior_energy (s : UInt64) (w a b : Nat → UInt64) (n : Nat)
    (below : (trajectory s w a b (n+1)).toNat < limit) :
    (trajectory s w a b (n+1)).toNat - ((w n).toNat+1) * sq (gap (a n).toNat (b n).toNat) =
      energy s.toNat (fun i => (w i).toNat) (fun i => (a i).toNat) (fun i => (b i).toNat) n := by
  have h := fun l => Nat.ne_of_lt below ((trajectory_threshold s w a b (n+1)).mpr l)
  rw [trajectory_decodes, read_small (Nat.lt_of_not_ge h), (energy_transition _ _ _ _ n).1, sub_suffix]

/-- Equality of readings is exactly indistinguishability by every future increment. -/
theorem future_equivalence (x y : Nat) :
    (∀ d, readout (x+d) = readout (y+d)) ↔ readout x = readout y := by
  constructor
  · intro h
    exact h 0
  · intro e d
    rw [← read_add x, ← read_add y, e]

end Bounds

section Parseval

variable {R : Type u} [Coeff R]
open Coeff

theorem square_of_sum (a b : R) : sq (a+b) = twice (a*b) + (sq a + sq b) := by
  unfold sq twice
  rw [spread, expand, expand, Coeff.flip b a, swap (a*a), rearrange]

open Cone
variable [Cone R]

theorem square_of_gap (a b d : R) (h : a+d=b ∨ b+d=a) : sq (gap a b) = sq d :=
  cancel _ _ (twice (a*b)) ((swap _ _).trans (((two_square_balance a b _ (cover a b)).symm.trans
    (two_square_balance a b d h)).trans (swap _ _)))

theorem gap_reflection (a b : R) : sq (gap b a) = sq (gap a b) :=
  square_of_gap _ _ _ (Or.symm (cover a b))

theorem parallelogram (a b : R) :
    sq (a+b) + sq (gap a b) = twice (sq a + sq b) := by
  rw [square_of_sum, swap (twice _), assoc, ← two_square_balance _ _ _ (cover a b)]
  rfl

theorem aligned_pair (a b c d x y : R) (e : a+x=b) (f : c+y=d) :
    sq (gap (a+c) (b+d)) + sq (gap (a+d) (b+c)) = twice (sq x + sq y) := by
  have p : a+c+(x+y) = b+d := by rw [rearrange, e, f]
  have q : a+d+gap x y=b+c ∨ b+c+gap x y=a+d := by
    rw [← e, ← f, ← assoc, assoc a x c, swap x c, ← assoc a c]
    cases cover x y with
    | inl l => exact Or.inr ((assoc _ _ _).trans (congrArg (fun u => a+c+u) l))
    | inr l => exact Or.inl ((assoc _ _ _).trans (congrArg (fun u => a+c+u) l))
  rw [square_of_gap _ _ _ (Or.inl p), square_of_gap _ _ _ q, parallelogram]

theorem signed_parallelogram (a b c d : R) :
    sq (gap (a+c) (b+d)) + sq (gap (a+d) (b+c)) = twice (sq (gap a b) + sq (gap c d)) := by
  cases cover a b with
  | inl e =>
    cases cover c d with
    | inl f => exact aligned_pair _ _ _ _ _ _ e f
    | inr f => rw [swap]; exact aligned_pair _ _ _ _ _ _ e f
  | inr e =>
    rw [gap_reflection (b+d), gap_reflection (b+c)]
    cases cover c d with
    | inl f => rw [swap]; exact aligned_pair _ _ _ _ _ _ e f
    | inr f => exact aligned_pair _ _ _ _ _ _ e f

def signedSum (u v : R × R) := (u.1+v.1, u.2+v.2)
def signedDiff (u v : R × R) := (u.1+v.2, u.2+v.1)
def amplitude (u : R × R) := sq (gap u.1 u.2)

theorem butterfly (u v : R × R) :
    amplitude (signedSum u v) + amplitude (signedDiff u v) = twice (amplitude u + amplitude v) :=
  signed_parallelogram _ _ _ _

/-- Two stages on signed coordinates, with no division by a square root. -/
theorem hadamard_parseval (a b c d : R × R) :
    amplitude (signedSum (signedSum a b) (signedSum c d)) +
    amplitude (signedDiff (signedSum a b) (signedSum c d)) +
    (amplitude (signedSum (signedDiff a b) (signedDiff c d)) +
     amplitude (signedDiff (signedDiff a b) (signedDiff c d))) =
    twice (twice (amplitude a + amplitude b + (amplitude c + amplitude d))) := by
  have t (u v : R) : twice u + twice v = twice (u+v) := rearrange u u v v
  rw [butterfly, butterfly, t, rearrange, butterfly, butterfly, t]

end Parseval

end GaussianKernel
