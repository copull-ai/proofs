set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 Natsuki Yamaguchi (Copull)
   https://copull.ai
   https://github.com/copull-ai/proofs
-/

/-!
# Discrete powered descent and integer certificate verification

The ordered-field results include Lorentz polarity, a discrete adjoint
identity and local exactness under complementarity and a nonzero primer.
The executable integer gate reconstructs a 32-interval trajectory. Its
soundness theorem interprets accepted data in physical units. The force
enclosure uses alternating Taylor sums. The extra continuous-time tests
control input quantization and enforce bounds between adjacent knots.

Entry points in namespace GFold include
* lorentz_self_dual_and_socp_fuel_lower_bound
* discrete_lossless_convexification
* flight_gate_soundness
* starship_divert_32step_certified
* varying_exact_optimum
* continuous_gate_soundness
* continuous_physical_cost
* Project.integer_projection
* Words.position_check_exact
* Words.pulse_exact

The name of the diversion test denotes a synthetic example. This proof
makes no vehicle-specific claim about a deployed system.
-/

/-! ## Ordered field and three-dimensional vectors -/

namespace GFold

/-- An ordered field with an explicit order-preserving integer embedding. -/
class OField (α : Type) extends Zero α, One α, Add α, Mul α, Neg α, LE α, LT α where
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  add_zero : ∀ a : α, a + 0 = a
  add_neg : ∀ a : α, a + -a = 0
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  mul_one : ∀ a : α, a * 1 = a
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  inv : α → α
  mul_inv : ∀ a : α, a ≠ 0 → a * inv a = 1
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a
  le_or_gt : ∀ a b : α, a ≤ b ∨ b < a
  add_le_add_left : ∀ {a b : α}, a ≤ b → ∀ c : α, c + a ≤ c + b
  mul_nonneg : ∀ {a b : α}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  lt_iff : ∀ {a b : α}, a < b ↔ a ≤ b ∧ a ≠ b
  ofInt : Int → α
  ofInt_zero : ofInt 0 = 0
  ofInt_one : ofInt 1 = 1
  ofInt_add : ∀ a b : Int, ofInt (a + b) = ofInt a + ofInt b
  ofInt_mul : ∀ a b : Int, ofInt (a * b) = ofInt a * ofInt b
  ofInt_neg : ∀ a : Int, ofInt (-a) = -ofInt a
  ofInt_le : ∀ {a b : Int}, a ≤ b → ofInt a ≤ ofInt b
  ofInt_lt : ∀ {a b : Int}, a < b → ofInt a < ofInt b

instance ofieldSub {α : Type} [OField α] : Sub α where
  sub x y := x + -y

structure Vec3 (α : Type) where
  x : α
  y : α
  z : α

variable {α : Type} [OField α]

def sq (x : α) := x * x

def dot (u v : Vec3 α) := u.x * v.x + u.y * v.y + u.z * v.z

def normSq (u : Vec3 α) := dot u u

def InCone3 (u : Vec3 α) (t : α) : Prop := 0 ≤ t ∧ normSq u ≤ sq t

def InCone2 (x y t : α) : Prop := 0 ≤ t ∧ sq x + sq y ≤ sq t

def sum (f : Nat → α) : Nat → α
  | 0 => 0
  | n+1 => sum f n + f n

end GFold

namespace GFold.OField

variable {α : Type} [OField α]

theorem zero_add (x : α) : 0 + x = x :=
  (add_comm 0 x).trans (add_zero x)

theorem neg_add (x : α) : -x + x = 0 :=
  (add_comm (-x) x).trans (add_neg x)

theorem add_left_cancel {a b c : α} (h : a + b = a + c) : b = c := by
  have t := congrArg (fun x => -a + x) h
  change -a + (a + b) = -a + (a + c) at t
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at t
  exact t

theorem add_right_cancel {a b c : α} (h : a + c = b + c) : a = b :=
  add_left_cancel ((add_comm _ _).trans (h.trans (add_comm _ _)))

theorem neg_neg (x : α) : - -x = x :=
  add_left_cancel ((add_neg (-x)).trans (neg_add x).symm)

theorem add4 (a b c d : α) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]

theorem neg_add_distrib (x y : α) : -(x + y) = -x + -y := by
  apply add_left_cancel (a := x + y)
  rw [add_neg, add4, add_neg, add_neg, zero_add]

theorem sub_eq_add_neg (a b : α) : a - b = a + -b := rfl

theorem sub_self (a : α) : a - a = 0 := add_neg a

theorem add_sub_cancel (x y : α) : x + y - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]

theorem sub_add_cancel (x y : α) : x - y + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [add_comm a, add_comm b]
  exact add_le_add_left h c

theorem add_le_add {a b c d : α} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h c) (add_le_add_left k b)

theorem add_nonneg {a b : α} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a + b := by
  have t := add_le_add h k
  rw [zero_add] at t
  exact t

theorem sub_nonneg {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  have t := add_le_add_right h (-a)
  rw [add_neg] at t
  exact t

theorem le_of_sub_nonneg {a b : α} (h : 0 ≤ b - a) : a ≤ b := by
  have t := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at t
  exact t

theorem le_add_of_nonneg_right {a b : α} (h : 0 ≤ b) : a ≤ a + b := by
  have t := add_le_add_left h a
  rw [add_zero] at t
  exact t

theorem le_add_of_nonneg_left {a b : α} (h : 0 ≤ a) : b ≤ a + b := by
  rw [add_comm]
  exact le_add_of_nonneg_right h

theorem neg_nonneg {x : α} (h : x ≤ 0) : 0 ≤ -x := by
  have t := add_le_add_right h (-x)
  rw [add_neg, zero_add] at t
  exact t

end GFold.OField

namespace GFold.OField

variable {α : Type} [OField α]

theorem one_mul (x : α) : 1 * x = x :=
  (mul_comm 1 x).trans (mul_one x)

theorem mul_zero (x : α) : x * 0 = 0 := by
  apply add_left_cancel (a := x * 0)
  rw [← mul_add, add_zero, add_zero]

theorem zero_mul (x : α) : 0 * x = 0 :=
  (mul_comm 0 x).trans (mul_zero x)

theorem add_mul (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c, mul_comm c]

theorem mul4 (a b c d : α) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, ← mul_assoc b, mul_comm b c, mul_assoc c, ← mul_assoc]

theorem mul_neg (x y : α) : x * -y = -(x * y) := by
  apply add_left_cancel (a := x * y)
  rw [← mul_add, add_neg, mul_zero, add_neg]

theorem neg_mul (x y : α) : -x * y = -(x * y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]

theorem mul_left_cancel {a b c : α} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have t := congrArg (fun x => inv a * x) h
  change inv a * (a * b) = inv a * (a * c) at t
  rw [← mul_assoc, ← mul_assoc, mul_comm (inv a), mul_inv a ha, one_mul, one_mul] at t
  exact t

theorem mul_le_mul_left {a b c : α} (h : a ≤ b) (k : 0 ≤ c) : c * a ≤ c * b := by
  have t := mul_nonneg k (sub_nonneg h)
  rw [mul_sub] at t
  exact le_of_sub_nonneg t

theorem mul_le_mul_right {a b c : α} (h : a ≤ b) (k : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a, mul_comm b]
  exact mul_le_mul_left h k

theorem mul_le_mul {a b c d : α} (h : a ≤ b) (k : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_trans (mul_le_mul_right h hc) (mul_le_mul_left k hb)

theorem zero_lt_one : (0 : α) < 1 := by
  have h : (ofInt 0 : α) < ofInt 1 := ofInt_lt (show (0 : Int) < 1 from by decide)
  rw [ofInt_zero, ofInt_one] at h
  exact h

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b := (lt_iff.mp h).1

theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b := (lt_iff.mp h).2

theorem zero_le_one : (0 : α) ≤ 1 := le_of_lt zero_lt_one

theorem ne_zero_of_pos {a : α} (h : 0 < a) : a ≠ 0 :=
  fun e => ne_of_lt h e.symm

theorem lt_of_lt_of_le {a b c : α} (h : a < b) (k : b ≤ c) : a < c := by
  apply lt_iff.mpr
  refine ⟨le_trans (le_of_lt h) k, ?_⟩
  intro e
  rw [← e] at k
  exact ne_of_lt h (le_antisymm (le_of_lt h) k)

theorem lt_of_le_of_lt {a b c : α} (h : a ≤ b) (k : b < c) : a < c := by
  apply lt_iff.mpr
  refine ⟨le_trans h (le_of_lt k), ?_⟩
  intro e
  rw [e] at h
  exact ne_of_lt k (le_antisymm (le_of_lt k) h)

theorem not_le_of_lt {a b : α} (h : a < b) (k : b ≤ a) : False :=
  ne_of_lt h (le_antisymm (le_of_lt h) k)

theorem mul_lt_mul_left {a b c : α} (h : a < b) (k : 0 < c) : c * a < c * b :=
  lt_iff.mpr ⟨mul_le_mul_left (le_of_lt h) (le_of_lt k),
    fun e => ne_of_lt h (mul_left_cancel (ne_zero_of_pos k) e)⟩

theorem mul_pos {a b : α} (h : 0 < a) (k : 0 < b) : 0 < a * b := by
  have t := mul_lt_mul_left k h
  rw [mul_zero] at t
  exact t

theorem le_of_mul_le_mul_left {a b c : α} (h : c * a ≤ c * b) (k : 0 < c) : a ≤ b :=
  (le_or_gt a b).elim id (fun e => False.elim (not_le_of_lt (mul_lt_mul_left e k) h))

theorem sq_neg (x : α) : sq (-x) = sq x := by
  unfold sq
  rw [neg_mul, mul_neg, neg_neg]

theorem sq_nonneg (x : α) : 0 ≤ sq x := by
  cases le_total 0 x with
  | inl h => exact mul_nonneg h h
  | inr h =>
    rw [← sq_neg]
    exact mul_nonneg (neg_nonneg h) (neg_nonneg h)

theorem sq_mul (x y : α) : sq (x * y) = sq x * sq y :=
  mul4 x y x y

theorem sq_mono {x y : α} (h : x ≤ y) (hx : 0 ≤ x) : sq x ≤ sq y :=
  mul_le_mul h h hx (le_trans hx h)

theorem le_of_sq_le_sq {x y : α} (hy : 0 ≤ y) (h : sq x ≤ sq y) : x ≤ y := by
  cases le_or_gt x y with
  | inl t => exact t
  | inr t =>
    have u := mul_lt_mul_left t (lt_of_le_of_lt hy t)
    have v := mul_le_mul_right (le_of_lt t) hy
    exact False.elim (not_le_of_lt (lt_of_le_of_lt v u) h)

end GFold.OField

/-! ## Lorentz geometry and cone complementarity -/

namespace GFold

open OField

variable {α : Type} [OField α]

def twiceProd (x y : α) := x * y + x * y

theorem sq_add (x y : α) : sq (x + y) = sq x + sq y + twiceProd x y := by
  unfold sq twiceProd
  rw [add_mul, mul_add, mul_add, mul_comm y x, add_comm (x * y) (y * y), add4]

theorem sq_sub (x y : α) : sq (x - y) = sq x + sq y - twiceProd x y := by
  rw [sub_eq_add_neg, sq_add, sq_neg, sub_eq_add_neg]
  unfold twiceProd
  rw [mul_neg, neg_add_distrib]

theorem cross_product (x y z w : α) :
    twiceProd (x * z) (y * w) + sq (x * w - y * z) =
    sq x * sq w + sq y * sq z := by
  have t : twiceProd (x * z) (y * w) = twiceProd (x * w) (y * z) := by
    unfold twiceProd
    rw [mul4 x z y w, mul4 x w y z, mul_comm z w]
  rw [t, add_comm, sq_sub, sub_add_cancel, sq_mul, sq_mul]

theorem product_of_sums (a b c d : α) :
    (a + b) * (c + d) = a * c + b * d + (a * d + b * c) := by
  rw [add_mul, mul_add, mul_add, add_comm (b * c) (b * d), add4]

theorem lagrange2 (x y z w : α) :
    sq (x * z + y * w) + sq (x * w - y * z) = (sq x + sq y) * (sq z + sq w) := by
  rw [sq_add, add_assoc, cross_product, sq_mul, sq_mul, product_of_sums]

theorem append_minor (p q a b : α) :
    sq (p + q) + (a + b) = sq p + a + sq q + (twiceProd p q + b) := by
  rw [sq_add, add4, add_assoc (sq p) (sq q) a, add_comm (sq q) a, ← add_assoc (sq p) a]

theorem split_minor (x y a b c d : α) :
    twiceProd (x + y) (a * b) + (c + d) =
    twiceProd x (a * b) + c + (twiceProd y (a * b) + d) := by
  unfold twiceProd
  rw [add_mul, add4 (x * (a * b)), add4]

/-- The squared inner product and all three squared minors give the Gram product. -/
theorem lagrange3 (u v : Vec3 α) :
    sq (dot u v) + (sq (u.x * v.y - u.y * v.x) +
       (sq (u.x * v.z - u.z * v.x) + sq (u.y * v.z - u.z * v.y))) =
    normSq u * normSq v := by
  change sq (u.x * v.x + u.y * v.y + u.z * v.z) + _ =
    (sq u.x + sq u.y + sq u.z) * (sq v.x + sq v.y + sq v.z)
  rw [append_minor, lagrange2, sq_mul, split_minor, cross_product, cross_product,
    product_of_sums (sq u.x + sq u.y), add_mul (sq u.x) (sq u.y) (sq v.z),
    mul_add (sq u.z), add4 (sq u.x * sq v.z)]

end GFold

namespace GFold

open OField

variable {α : Type} [OField α]

theorem normSq_nonneg (u : Vec3 α) : 0 ≤ normSq u :=
  add_nonneg (add_nonneg (sq_nonneg u.x) (sq_nonneg u.y)) (sq_nonneg u.z)

theorem cauchy3 (u v : Vec3 α) : sq (dot u v) ≤ normSq u * normSq v := by
  rw [← lagrange3]
  exact le_add_of_nonneg_right
    (add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem cauchy2 (x y z w : α) : sq (x * z + y * w) ≤ (sq x + sq y) * (sq z + sq w) := by
  rw [← lagrange2]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem two_sided_of_sq {x y : α} (hy : 0 ≤ y) (h : sq x ≤ sq y) :
    x ≤ y ∧ 0 ≤ y + x := by
  have t : sq (-x) ≤ sq y := by rw [sq_neg]; exact h
  have u := sub_nonneg (le_of_sq_le_sq hy t)
  rw [sub_eq_add_neg, neg_neg] at u
  exact ⟨le_of_sq_le_sq hy h, u⟩

theorem lorentz3 {u w : Vec3 α} {σ μ : α} (hw : InCone3 w μ) (hu : InCone3 u σ) :
    dot w u ≤ μ * σ ∧ 0 ≤ μ * σ + dot w u := by
  apply two_sided_of_sq (mul_nonneg hw.1 hu.1)
  rw [sq_mul]
  exact le_trans (cauchy3 w u) (mul_le_mul hw.2 hu.2 (normSq_nonneg u) (sq_nonneg μ))

theorem lorentz2 {x y a b σ μ : α} (ha : InCone2 a b μ) (hx : InCone2 x y σ) :
    a * x + b * y ≤ μ * σ ∧ 0 ≤ μ * σ + (a * x + b * y) := by
  apply two_sided_of_sq (mul_nonneg ha.1 hx.1)
  rw [sq_mul]
  exact le_trans (cauchy2 a b x y)
    (mul_le_mul ha.2 hx.2 (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg μ))

/-- Complementarity against a nonzero spatial dual forces a tight primal cone. -/
theorem cone_contact {u w : Vec3 α} {σ μ : α}
    (hu : InCone3 u σ) (hw : InCone3 w μ) (hn : 0 < normSq w)
    (hc : dot w u = μ * σ) : normSq u = sq σ := by
  have h := cauchy3 w u
  rw [hc, sq_mul] at h
  exact le_antisymm hu.2 (le_of_mul_le_mul_left
    (le_trans h (mul_le_mul_right hw.2 (normSq_nonneg u))) (lt_of_lt_of_le hn hw.2))

/-- For a fixed stage the effective primer already contains the pointing multiplier.
Complementarity and nondegeneracy recover the annular throttle constraint. -/
theorem discrete_lossless_convexification {u w : Vec3 α} {σ μ lo hi : α}
    (hu : InCone3 u σ) (hw : InCone3 w μ) (hn : 0 < normSq w)
    (hc : dot w u = μ * σ) (hl : 0 ≤ lo) (hb : lo ≤ σ) (ht : σ ≤ hi) :
    normSq u = sq σ ∧ sq lo ≤ normSq u ∧ normSq u ≤ sq hi := by
  have e := cone_contact hu hw hn hc
  rw [e]
  exact ⟨rfl, sq_mono hb hl, sq_mono ht hu.1⟩

end GFold

/-! ## Impulse, adjoints and the exact duality gap -/

namespace GFold

open OField

variable {α : Type} [OField α]

theorem sum_mono {f g : Nat → α} {n : Nat} (h : ∀ k, k < n → f k ≤ g k) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    exact add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sum_scale (a : α) (f : Nat → α) (n : Nat) :
    sum (fun k => a * f k) n = a * sum f n := by
  induction n with
  | zero => exact (mul_zero a).symm
  | succ n ih =>
    change sum (fun k => a * f k) n + a * f n = a * (sum f n + f n)
    rw [ih, mul_add]

theorem constant_velocity_estimate {n : Nat} {d : Vec3 α} {S : α}
    {u : Nat → Vec3 α} {σ : Nat → α}
    (hd : InCone3 d S) (hu : ∀ k, k < n → InCone3 (u k) (σ k)) :
    sum (fun k => dot d (u k)) n ≤ S * sum σ n := by
  rw [← sum_scale]
  exact sum_mono (fun k hk => (lorentz3 hd (hu k hk)).1)

/-- The vertical acceleration has a downward constant term of magnitude g. -/
def velocityStep (τ g : α) (v u : Vec3 α) : Vec3 α :=
  ⟨v.x + τ * u.x, v.y + τ * u.y, v.z + τ * (u.z - g)⟩

def Moves (n : Nat) (τ g : α) (v u : Nat → Vec3 α) : Prop :=
  ∀ k, k < n → v (k+1) = velocityStep τ g (v k) (u k)

theorem swap_scale (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem dot_velocityStep (d v u : Vec3 α) (τ g : α) :
    dot d (velocityStep τ g v u) = dot d v + τ * (dot d u + -(d.z * g)) := by
  change d.x * (v.x + τ * u.x) + d.y * (v.y + τ * u.y) + d.z * (v.z + τ * (u.z - g)) =
    dot d v + τ * (dot d u + -(d.z * g))
  unfold dot
  rw [mul_add, mul_add, mul_add, swap_scale d.x, swap_scale d.y, swap_scale d.z,
    add4 (d.x * v.x), add4 (d.x * v.x + _), ← mul_add, ← mul_add, mul_sub,
    sub_eq_add_neg, ← add_assoc (d.x * u.x + _)]

theorem projected_velocity {n : Nat} {τ g : α} {u v : Nat → Vec3 α}
    (d : Vec3 α) (h : Moves n τ g v u) :
    dot d (v n) = dot d (v 0) +
      τ * (sum (fun k => dot d (u k)) n + sum (fun _ => -(d.z * g)) n) := by
  induction n with
  | zero =>
    change dot d (v 0) = dot d (v 0) + τ * (0 + 0)
    rw [zero_add, mul_zero, add_zero]
  | succ n ih =>
    have e := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [h n (Nat.lt_succ_self n), dot_velocityStep, e, add_assoc, ← mul_add, add4]
    rfl

theorem common_projection {n : Nat} {τ g : α} {u v u' v' : Nat → Vec3 α}
    (d : Vec3 α) (hτ : 0 < τ) (h : Moves n τ g v u) (h' : Moves n τ g v' u')
    (h0 : v' 0 = v 0) (hn : v' n = v n) :
    sum (fun k => dot d (u k)) n = sum (fun k => dot d (u' k)) n := by
  have t := projected_velocity d h'
  rw [h0, hn, projected_velocity d h] at t
  exact add_right_cancel (mul_left_cancel (ne_zero_of_pos hτ) (add_left_cancel t))

/-- All feasible controls reaching the same terminal velocity share this dual lower bound. -/
theorem common_velocity_estimate {n : Nat} {τ g S : α} {d : Vec3 α}
    {u v u' v' : Nat → Vec3 α} {σ' : Nat → α}
    (hτ : 0 < τ) (hd : InCone3 d S) (h : Moves n τ g v u) (h' : Moves n τ g v' u')
    (h0 : v' 0 = v 0) (hn : v' n = v n)
    (hu' : ∀ k, k < n → InCone3 (u' k) (σ' k)) :
    sum (fun k => dot d (u k)) n ≤ S * sum σ' n := by
  rw [common_projection d hτ h h' h0 hn]
  exact constant_velocity_estimate hd hu'

end GFold

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

/-- The state and costate coordinates are paired in this order. -/
structure Point (α : Type) where
  r : Vec3 α
  v : Vec3 α
  z : α

structure Control (α : Type) where
  u : Vec3 α
  σ : α

structure Model (α : Type) where
  dt : α
  gravity : α
  burnRate : α
  glideP : α
  glideQ : α
  tiltP : α
  tiltQ : α

structure Reference (α : Type) where
  z : α
  low : α
  high : α

def plus (x y : Vec3 α) : Vec3 α := ⟨x.x + y.x, x.y + y.y, x.z + y.z⟩

def times (t : α) (x : Vec3 α) : Vec3 α := ⟨t * x.x, t * x.y, t * x.z⟩

def netForce (m : Model α) (u : Vec3 α) : Vec3 α := ⟨u.x, u.y, u.z - m.gravity⟩

def halfSquare (t : α) := sq t * inv (1 + 1)

def massCost (m : Model α) := m.burnRate * m.dt

/-- Exact zero-order-hold update for a constant input over one interval. -/
def step (m : Model α) (x : Point α) (j : Control α) : Point α :=
  ⟨plus (plus x.r (times m.dt x.v)) (times (halfSquare m.dt) (netForce m j.u)),
   velocityStep m.dt m.gravity x.v j.u, x.z - massCost m * j.σ⟩

def value (p x : Point α) := dot p.r x.r + dot p.v x.v + p.z * x.z

def pullback (m : Model α) (p : Point α) : Point α :=
  ⟨p.r, plus (times m.dt p.r) p.v, p.z⟩

def primer (m : Model α) (p : Point α) : Vec3 α :=
  plus (times (halfSquare m.dt) p.r) (times m.dt p.v)

def massPrice (m : Model α) (p : Point α) := p.z * massCost m

def gravityPrice (m : Model α) (p : Point α) := (primer m p).z * m.gravity

theorem add_sub_assoc (a b c : α) : a + (b - c) = a + b - c :=
  (add_assoc a b (-c)).symm

theorem sum_differences (a b c d : α) : (a - b) + (c - d) = a + c - (b + d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add4, sub_eq_add_neg, neg_add_distrib]

theorem exchange (a b c : α) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b, ← add_assoc]

theorem dot_plus (p x y : Vec3 α) : dot p (plus x y) = dot p x + dot p y := by
  change p.x * (x.x + y.x) + p.y * (x.y + y.y) + p.z * (x.z + y.z) =
    dot p x + dot p y
  rw [mul_add, mul_add, mul_add, add4 (p.x * x.x), add4 (p.x * x.x + _)]
  rfl

theorem dot_comm (x y : Vec3 α) : dot x y = dot y x := by
  unfold dot
  rw [mul_comm x.x, mul_comm x.y, mul_comm x.z]

theorem plus_dot (p q x : Vec3 α) : dot (plus p q) x = dot p x + dot q x := by
  rw [dot_comm, dot_plus, dot_comm x p, dot_comm x q]

theorem move_scale (p x : Vec3 α) (t : α) : dot p (times t x) = dot (times t p) x := by
  change p.x * (t * x.x) + p.y * (t * x.y) + p.z * (t * x.z) =
    t * p.x * x.x + t * p.y * x.y + t * p.z * x.z
  rw [swap_scale p.x, swap_scale p.y, swap_scale p.z, mul_assoc, mul_assoc t p.y, mul_assoc t p.z]

theorem dot_netForce (m : Model α) (p u : Vec3 α) :
    dot p (netForce m u) = dot p u - p.z * m.gravity := by
  change p.x * u.x + p.y * u.y + p.z * (u.z - m.gravity) = dot p u - p.z * m.gravity
  rw [mul_sub, add_sub_assoc]
  rfl

theorem kinetic_pairing (m : Model α) (p x : Point α) (j : Control α) :
    dot p.r (step m x j).r + dot p.v (step m x j).v =
    dot p.r x.r + dot (pullback m p).v x.v + dot (primer m p) (netForce m j.u) := by
  change dot p.r (plus (plus x.r (times m.dt x.v)) (times (halfSquare m.dt) (netForce m j.u))) +
      dot p.v (plus x.v (times m.dt (netForce m j.u))) =
    dot p.r x.r + dot (plus (times m.dt p.r) p.v) x.v + dot (primer m p) (netForce m j.u)
  unfold primer
  rw [dot_plus, dot_plus, dot_plus, move_scale, move_scale, move_scale, plus_dot, plus_dot,
    add4 (dot p.r x.r + _), add_assoc (dot p.r x.r)]

theorem value_step (m : Model α) (p x : Point α) (j : Control α) :
    value p (step m x j) =
    value (pullback m p) x + dot (primer m p) j.u -
      (gravityPrice m p + massPrice m p * j.σ) := by
  unfold value
  rw [kinetic_pairing, dot_netForce, add_sub_assoc]
  change _ + p.z * (x.z - massCost m * j.σ) = _
  rw [mul_sub, ← mul_assoc, sum_differences, exchange (dot p.r x.r + _)]
  rfl

end GFold.SOCP

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

structure Multipliers (α : Type) where
  glide : Vec3 α
  tilt : α
  lower : α
  upper : α

def factor (b : Reference α) (z : α) := 1 + b.z - z

def minThrottle (b : Reference α) (z : α) := b.low * factor b z
def maxThrottle (b : Reference α) (z : α) := b.high * factor b z

structure Admissible (m : Model α) (b : Reference α) (x : Point α) (j : Control α) : Prop where
  thrust : InCone3 j.u j.σ
  glide : InCone2 (m.glideQ * x.r.x) (m.glideQ * x.r.y) (m.glideP * x.r.z)
  tilt : m.tiltP * j.σ ≤ m.tiltQ * j.u.z
  low : minThrottle b x.z ≤ j.σ
  high : j.σ ≤ maxThrottle b x.z

def glideGradient (m : Model α) (y : Multipliers α) : Vec3 α :=
  ⟨y.glide.x * m.glideQ, y.glide.y * m.glideQ, y.glide.z * m.glideP⟩

def shift (b : Reference α) (y : Multipliers α) := y.lower * b.low - y.upper * b.high

/-- Backward recursion for the three costate blocks. -/
def backward (m : Model α) (b : Reference α) (y : Multipliers α) (p : Point α) : Point α :=
  ⟨plus p.r (glideGradient m y), (pullback m p).v, p.z + shift b y⟩

def intercept (m : Model α) (b : Reference α) (y : Multipliers α) (p : Point α) :=
  gravityPrice m p + shift b y * (1 + b.z)

/-- The pointing constraint modifies the vertical component of the primer. -/
def effective (m : Model α) (y : Multipliers α) (p : Point α) : Vec3 α :=
  let w := primer m p
  ⟨w.x, w.y, w.z + y.tilt * m.tiltQ⟩

def price (m : Model α) (y : Multipliers α) (p : Point α) :=
  1 + massPrice m p - (y.lower - y.upper) + y.tilt * m.tiltP

structure DualStage (m : Model α) (y : Multipliers α) (p : Point α) : Prop where
  thrust : InCone3 (effective m y p) (price m y p)
  glide : InCone2 y.glide.x y.glide.y y.glide.z
  tilt : 0 ≤ y.tilt
  low : 0 ≤ y.lower
  high : 0 ≤ y.upper

def thrustSlack (m : Model α) (y : Multipliers α) (p : Point α) (j : Control α) :=
  price m y p * j.σ - dot (effective m y p) j.u

def tiltSlack (m : Model α) (y : Multipliers α) (j : Control α) :=
  y.tilt * (m.tiltQ * j.u.z - m.tiltP * j.σ)

def throttleSlack (b : Reference α) (y : Multipliers α) (x : Point α) (j : Control α) :=
  y.lower * (j.σ - minThrottle b x.z) + y.upper * (maxThrottle b x.z - j.σ)

def glideSlack (m : Model α) (y : Multipliers α) (x : Point α) :=
  dot (glideGradient m y) x.r

def stageSlack (m : Model α) (b : Reference α) (y : Multipliers α)
    (p x : Point α) (j : Control α) :=
  thrustSlack m y p j + tiltSlack m y j + throttleSlack b y x j + glideSlack m y x

theorem glide_nonneg {m : Model α} {b : Reference α} {y : Multipliers α}
    {p x : Point α} {j : Control α} (hp : Admissible m b x j) (hd : DualStage m y p) :
    0 ≤ glideSlack m y x := by
  change 0 ≤ y.glide.x * m.glideQ * x.r.x + y.glide.y * m.glideQ * x.r.y +
    y.glide.z * m.glideP * x.r.z
  rw [add_comm, mul_assoc, mul_assoc y.glide.x, mul_assoc y.glide.y]
  exact (lorentz2 hd.glide hp.glide).2

theorem thrust_nonneg {m : Model α} {b : Reference α} {y : Multipliers α}
    {p x : Point α} {j : Control α} (hp : Admissible m b x j) (hd : DualStage m y p) :
    0 ≤ thrustSlack m y p j :=
  sub_nonneg (lorentz3 hd.thrust hp.thrust).1

theorem thrust_le_stage {m : Model α} {b : Reference α} {y : Multipliers α}
    {p x : Point α} {j : Control α} (hp : Admissible m b x j) (hd : DualStage m y p) :
    thrustSlack m y p j ≤ stageSlack m b y p x j := by
  have ht : 0 ≤ tiltSlack m y j := mul_nonneg hd.tilt (sub_nonneg hp.tilt)
  have hc : 0 ≤ throttleSlack b y x j := add_nonneg
    (mul_nonneg hd.low (sub_nonneg hp.low)) (mul_nonneg hd.high (sub_nonneg hp.high))
  exact le_trans (le_add_of_nonneg_right ht) (le_trans
    (le_add_of_nonneg_right hc) (le_add_of_nonneg_right (glide_nonneg hp hd)))

theorem stage_nonneg {m : Model α} {b : Reference α} {y : Multipliers α}
    {p x : Point α} {j : Control α} (hp : Admissible m b x j) (hd : DualStage m y p) :
    0 ≤ stageSlack m b y p x j :=
  le_trans (thrust_nonneg hp hd) (thrust_le_stage hp hd)

end GFold.SOCP

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem sub_cancel_right (a b c : α) : a + c - (b + c) = a - b := by
  rw [sub_eq_add_neg, neg_add_distrib, add4, add_neg, add_zero, sub_eq_add_neg]

theorem sub_add_swap (a b c : α) : a - b + c = a + c - b :=
  exchange a (-b) c

theorem sub_pair_cancel (x y a b : α) : x + a - (y + b) + (b - a) = x - y := by
  rw [sum_differences, add_assoc x, add_comm a b, add_assoc y, sub_cancel_right]

theorem sub_reverse (x a b : α) : x - (a - b) = x + b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm (-a),
    ← add_assoc, sub_eq_add_neg]

theorem throttle_collect (b : Reference α) (y : Multipliers α) (x : Point α) (j : Control α) :
    throttleSlack b y x j =
    (y.lower - y.upper) * j.σ + shift b y * x.z - shift b y * (1 + b.z) := by
  unfold throttleSlack minThrottle maxThrottle
  rw [mul_sub, mul_sub, sum_differences, add_comm (y.lower * (b.low * _)),
    ← mul_assoc y.upper, ← mul_assoc y.lower, ← sum_differences,
    add_sub_assoc, ← sub_reverse, ← sub_mul, ← sub_mul]
  change _ - shift b y * (1 + b.z - x.z) = _
  rw [mul_sub, sub_reverse]

theorem dot_effective (m : Model α) (y : Multipliers α) (p : Point α) (u : Vec3 α) :
    dot (effective m y p) u = dot (primer m p) u + y.tilt * (m.tiltQ * u.z) := by
  change (primer m p).x * u.x + (primer m p).y * u.y +
    ((primer m p).z + y.tilt * m.tiltQ) * u.z = _
  rw [add_mul, mul_assoc y.tilt, ← add_assoc]
  rfl

theorem thrust_collect (m : Model α) (y : Multipliers α) (p : Point α) (j : Control α) :
    thrustSlack m y p j + tiltSlack m y j =
    j.σ + massPrice m p * j.σ - (y.lower - y.upper) * j.σ - dot (primer m p) j.u := by
  unfold thrustSlack tiltSlack price
  rw [dot_effective, mul_sub y.tilt, add_mul, mul_assoc y.tilt, sub_pair_cancel,
    sub_mul, add_mul, one_mul]

theorem settle (a b c d e : α) :
    (a - b - c) + (b + d - e) = a + d - (c + e) := by
  rw [sum_differences, ← add_assoc, sub_add_cancel]

theorem stage_collect (m : Model α) (b : Reference α) (y : Multipliers α)
    (p x : Point α) (j : Control α) :
    stageSlack m b y p x j =
    (j.σ + massPrice m p * j.σ) + (shift b y * x.z + glideSlack m y x) -
      (dot (primer m p) j.u + shift b y * (1 + b.z)) := by
  unfold stageSlack
  rw [thrust_collect, throttle_collect, settle, sub_add_swap, add_assoc (j.σ + _)]

theorem value_backward (m : Model α) (b : Reference α) (y : Multipliers α)
    (p x : Point α) :
    value (backward m b y p) x = value (pullback m p) x + (shift b y * x.z + glideSlack m y x) := by
  change dot (plus p.r (glideGradient m y)) x.r +
    dot (pullback m p).v x.v + (p.z + shift b y) * x.z = _
  rw [plus_dot, add_mul, exchange (dot p.r x.r), add4 (dot p.r x.r + _), add_comm (dot (glideGradient m y) x.r)]
  rfl

end GFold.SOCP

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem absorb (a b c d : α) : a - (b + c) + (b + d) = a + d - c := by
  rw [← add_assoc, sub_add_swap, add_comm b c, sub_cancel_right, sub_add_swap]

theorem balance (a x g m b u z : α) :
    (a + x - (g + m)) + (g + b) + (u + m + z - (x + b)) = a + z + u := by
  rw [absorb, add_assoc a, exchange u, sum_differences, add4 a, add_comm m,
    add_sub_cancel, add_comm u, ← add_assoc]

/-- Stationarity is an algebraic identity for every state and every control. -/
theorem stage_identity (m : Model α) (b : Reference α) (y : Multipliers α)
    (p x : Point α) (j : Control α) :
    value (backward m b y p) x + j.σ =
      value p (step m x j) + intercept m b y p + stageSlack m b y p x j := by
  rw [value_backward, value_step, stage_collect]
  exact (balance _ _ _ _ _ _ _).symm

theorem next_balance {v t s u w a b : α} (e : v + u = w + a + b) :
    v + t + s + u = w + (t + a) + (s + b) := by
  rw [exchange (v + t), exchange v, e, exchange (w + a), exchange w,
    exchange (w + t + a), add_assoc w, add_assoc (w + _)]

theorem telescope {n : Nat} {v fuel terms slack : Nat → α}
    (h : ∀ k, k < n → v k + fuel k = v (k+1) + terms k + slack k) :
    v 0 + sum fuel n = v n + sum terms n + sum slack n := by
  induction n with
  | zero =>
    change v 0 + 0 = v 0 + 0 + 0
    rw [add_zero, add_zero]
  | succ n ih =>
    have t := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    change v 0 + (sum fuel n + fuel n) =
      v (n+1) + (sum terms n + terms n) + (sum slack n + slack n)
    rw [← add_assoc, t]
    exact next_balance (h n (Nat.lt_succ_self n))

structure Mission (α : Type) where
  n : Nat
  model : Model α
  ref : Nat → Reference α
  start : Point α
  dry : α

structure Trajectory (α : Type) where
  x : Nat → Point α
  j : Nat → Control α

structure Certificate (α : Type) where
  p : Nat → Point α
  y : Nat → Multipliers α

def origin (α : Type) [OField α] : Vec3 α := ⟨0, 0, 0⟩

structure Feasible (a : Mission α) (t : Trajectory α) : Prop where
  initial : t.x 0 = a.start
  dynamics : ∀ k, k < a.n → t.x (k+1) = step a.model (t.x k) (t.j k)
  intervals : ∀ k, k < a.n → Admissible a.model (a.ref k) (t.x k) (t.j k)
  position : (t.x a.n).r = origin α
  velocity : (t.x a.n).v = origin α
  dry : a.dry ≤ (t.x a.n).z

structure DualFeasible (a : Mission α) (c : Certificate α) : Prop where
  adjoint : ∀ k, k < a.n → c.p k = backward a.model (a.ref k) (c.y k) (c.p (k+1))
  intervals : ∀ k, k < a.n → DualStage a.model (c.y k) (c.p (k+1))
  dry : 0 ≤ (c.p a.n).z

def fuel (a : Mission α) (t : Trajectory α) := sum (fun k => (t.j k).σ) a.n

def offset (a : Mission α) (c : Certificate α) (k : Nat) :=
  intercept a.model (a.ref k) (c.y k) (c.p (k+1))

def slack (a : Mission α) (c : Certificate α) (t : Trajectory α) (k : Nat) :=
  stageSlack a.model (a.ref k) (c.y k) (c.p (k+1)) (t.x k) (t.j k)

def drySlack (a : Mission α) (c : Certificate α) (t : Trajectory α) :=
  (c.p a.n).z * ((t.x a.n).z - a.dry)

/-- The lower bound uses only the problem data and the dual variables. -/
def dualValue (a : Mission α) (c : Certificate α) :=
  (c.p a.n).z * a.dry + sum (offset a c) a.n - value (c.p 0) a.start

def slackTotal (a : Mission α) (c : Certificate α) (t : Trajectory α) :=
  drySlack a c t + sum (slack a c t) a.n

end GFold.SOCP

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem dot_origin (p : Vec3 α) : dot p (origin α) = 0 := by
  change p.x * 0 + p.y * 0 + p.z * 0 = 0
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero]

theorem terminal_value {a : Mission α} {t : Trajectory α} (hp : Feasible a t)
    (c : Certificate α) :
    value (c.p a.n) (t.x a.n) = (c.p a.n).z * a.dry + drySlack a c t := by
  unfold value drySlack
  rw [hp.position, hp.velocity, dot_origin, dot_origin, zero_add, zero_add, mul_sub,
    add_comm, sub_add_cancel]

theorem path_identity {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) :
    value (c.p 0) a.start + fuel a t =
      (c.p a.n).z * a.dry + drySlack a c t + sum (offset a c) a.n + sum (slack a c t) a.n := by
  rw [← hp.initial, ← terminal_value hp c]
  apply telescope (v := fun k => value (c.p k) (t.x k))
  intro k hk
  rw [hd.adjoint k hk, hp.dynamics k hk]
  exact stage_identity _ _ _ _ _ _

theorem gap_identity {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) :
    fuel a t - dualValue a c = slackTotal a c t := by
  unfold dualValue slackTotal
  rw [sub_reverse, add_comm (fuel a t), path_identity hp hd,
    exchange ((c.p a.n).z * a.dry), add_assoc (_ + sum (offset a c) a.n),
    add_comm (_ + sum (offset a c) a.n), add_sub_cancel]

theorem sum_nonneg {f : Nat → α} {n : Nat} (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sum f n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    exact add_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem dry_nonneg {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) : 0 ≤ drySlack a c t :=
  mul_nonneg hd.dry (sub_nonneg hp.dry)

theorem slack_nonneg {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) :
    ∀ k, k < a.n → 0 ≤ slack a c t k :=
  fun k hk => stage_nonneg (hp.intervals k hk) (hd.intervals k hk)

theorem weak_duality {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) : dualValue a c ≤ fuel a t := by
  apply le_of_sub_nonneg
  rw [gap_identity hp hd]
  exact add_nonneg (dry_nonneg hp hd) (sum_nonneg (slack_nonneg hp hd))

end GFold.SOCP

namespace GFold

open SOCP

/-- One dual certificate bounds every feasible trajectory. The sum of the local
pairings and the terminal mass slack gives the exact gap for the specified flight. -/
theorem lorentz_self_dual_and_socp_fuel_lower_bound {α : Type} [OField α]
    {a : Mission α} {t : Trajectory α} {c : Certificate α} {ε : α}
    (hp : Feasible a t) (hd : DualFeasible a c) (budget : slackTotal a c t ≤ ε) :
    (∀ s : Trajectory α, Feasible a s → dualValue a c ≤ fuel a s) ∧
    fuel a t - dualValue a c = slackTotal a c t ∧ fuel a t - dualValue a c ≤ ε := by
  have e := gap_identity hp hd
  refine ⟨fun _ h => weak_duality h hd, e, ?_⟩
  rw [e]
  exact budget

end GFold

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem term_le_sum {f : Nat → α} {n k : Nat} (h : ∀ i, i < n → 0 ≤ f i) (hk : k < n) :
    f k ≤ sum f n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    have t : ∀ i, i < n → 0 ≤ f i := fun i hi => h i (Nat.lt_succ_of_lt hi)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl a => exact le_trans (ih t a) (le_add_of_nonneg_right (h n (Nat.lt_succ_self n)))
    | inr e =>
      subst k
      exact le_add_of_nonneg_left (sum_nonneg t)

theorem thrust_le_gap {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) {k : Nat} (hk : k < a.n) :
    thrustSlack a.model (c.y k) (c.p (k+1)) (t.j k) ≤ fuel a t - dualValue a c := by
  rw [gap_identity hp hd]
  exact le_trans (thrust_le_stage (hp.intervals k hk) (hd.intervals k hk))
    (le_trans (term_le_sum (slack_nonneg hp hd) hk) (le_add_of_nonneg_left (dry_nonneg hp hd)))

theorem difference_sq (x y : α) : sq x - sq y = (x + y) * (x - y) := by
  unfold sq
  rw [mul_sub, add_mul, add_mul, mul_comm y x, add_comm (x * y) (y * y), sub_cancel_right]

theorem sub_mono {x a b : α} (h : a ≤ b) : x - b ≤ x - a := by
  apply le_of_sub_nonneg
  rw [sub_reverse, ← add_sub_assoc, sub_add_swap, add_comm x, sub_add_cancel]
  exact sub_nonneg h

/-- A small global gap bounds the cone defect at each stage, even without
strict complementarity. The price appears squared, so no division is needed. -/
theorem cone_defect {u w : Vec3 α} {σ μ gap : α}
    (hu : InCone3 u σ) (hw : InCone3 w μ) (hc : μ * σ - dot w u ≤ gap) :
    sq μ * (sq σ - normSq u) ≤ (μ * σ + dot w u) * gap := by
  have t := le_trans (cauchy3 w u) (mul_le_mul_right hw.2 (normSq_nonneg u))
  have p := mul_le_mul_left hc (lorentz3 hw hu).2
  rw [← difference_sq, sq_mul] at p
  rw [mul_sub]
  exact le_trans (sub_mono t) p

theorem path_cone_defect {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) {k : Nat} (hk : k < a.n) :
    let w := effective a.model (c.y k) (c.p (k+1))
    let μ := price a.model (c.y k) (c.p (k+1))
    let j := t.j k
    sq μ * (sq j.σ - normSq j.u) ≤ (μ * j.σ + dot w j.u) * (fuel a t - dualValue a c) :=
  cone_defect (hp.intervals k hk).thrust (hd.intervals k hk).thrust (thrust_le_gap hp hd hk)

/-- Zero gap yields local complementary slackness at each interval.
The direction condition excludes the degenerate zero effective primer. -/
theorem lossless_at_optimum {a : Mission α} {t : Trajectory α} {c : Certificate α}
    (hp : Feasible a t) (hd : DualFeasible a c) (hg : fuel a t = dualValue a c)
    {k : Nat} (hk : k < a.n) (hn : 0 < normSq (effective a.model (c.y k) (c.p (k+1))))
    (hl : 0 ≤ minThrottle (a.ref k) (t.x k).z) :
    normSq (t.j k).u = sq (t.j k).σ ∧
    sq (minThrottle (a.ref k) (t.x k).z) ≤ normSq (t.j k).u ∧
    normSq (t.j k).u ≤ sq (maxThrottle (a.ref k) (t.x k).z) := by
  have p := hp.intervals k hk
  have d := hd.intervals k hk
  have r := thrust_le_gap hp hd hk
  rw [hg, sub_self] at r
  have z := le_antisymm r (thrust_nonneg p d)
  have e := congrArg (fun x => x + dot (effective a.model (c.y k) (c.p (k+1))) (t.j k).u) z
  change _ - _ + _ = 0 + _ at e
  rw [sub_add_cancel, zero_add] at e
  exact discrete_lossless_convexification p.thrust d.thrust hn e.symm hl p.low p.high

end GFold.SOCP

/-! ## Polar cones and a constant velocity costate -/

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem dot_times (x y : Vec3 α) (t : α) : dot x (times t y) = t * dot x y := by
  rw [move_scale]
  change t * x.x * y.x + t * x.y * y.y + t * x.z * y.z =
    t * (x.x * y.x + x.y * y.y + x.z * y.z)
  rw [mul_add, mul_add, mul_assoc, mul_assoc t x.y, mul_assoc t x.z]

theorem norm_times (x : Vec3 α) (t : α) : normSq (times t x) = sq t * normSq x := by
  unfold normSq sq
  rw [dot_times, dot_comm (times t x), dot_times, mul_assoc]

theorem sq_zero : sq (0 : α) = 0 := mul_zero 0
theorem sq_one : sq (1 : α) = 1 := mul_one 1

theorem balanced_sum (a b : α) : b + b + (a - b) = a + b := by
  rw [add_assoc, add_comm b (a - b), sub_add_cancel, add_comm]

/-- A polynomial family of test vectors for the polar cone. -/
theorem ray_identity (s x : α) :
    sq (s + s) * x + sq (x - sq s) = sq (x + sq s) := by
  have e : sq (s + s) * x = twiceProd x (sq s) + twiceProd x (sq s) := by
    change (s + s) * (s + s) * x = _
    rw [add_mul, mul_add, add_mul, add_mul, mul_comm (s * s)]
    rfl
  rw [e, sq_sub, sq_add, balanced_sum]

theorem ray_in_cone (w : Vec3 α) (s : α) :
    InCone3 (times (-(s + s)) w) (normSq w + sq s) := by
  refine ⟨add_nonneg (normSq_nonneg w) (sq_nonneg s), ?_⟩
  rw [norm_times, sq_neg, ← ray_identity]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem ray_test {w : Vec3 α} {μ : α}
    (h : ∀ u σ, InCone3 u σ → 0 ≤ μ * σ + dot w u) (s : α) :
    s * (normSq w + normSq w) ≤ μ * (normSq w + sq s) := by
  have e := h _ _ (ray_in_cone w s)
  rw [dot_times, neg_mul, add_mul, ← mul_add] at e
  exact le_of_sub_nonneg e

theorem cancel_leading {x a b : α} (h : x + a ≤ x + b) : a ≤ b := by
  have t := add_le_add_left h (-x)
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at t
  exact t

theorem polar_norm {w : Vec3 α} {μ : α}
    (h : ∀ u σ, InCone3 u σ → 0 ≤ μ * σ + dot w u) (hμ : 0 ≤ μ) :
    normSq w ≤ sq μ := by
  cases le_or_gt μ 0 with
  | inl a =>
    have t := ray_test h 1
    rw [one_mul, le_antisymm a hμ, zero_mul] at t
    exact le_trans (le_add_of_nonneg_right (normSq_nonneg w)) (le_trans t (sq_nonneg μ))
  | inr a => exact cancel_leading (le_of_mul_le_mul_left (ray_test h μ) a)

/-- Exact self-duality over an ordered field. The reverse implication probes
only the axis and a polynomial family of cone vectors. -/
theorem lorentz3_iff (w : Vec3 α) (μ : α) :
    InCone3 w μ ↔ ∀ u σ, InCone3 u σ → 0 ≤ μ * σ + dot w u := by
  refine ⟨fun h _ _ t => (lorentz3 h t).2, ?_⟩
  intro h
  have z : InCone3 (origin α) 1 := by
    refine ⟨zero_le_one, ?_⟩
    rw [sq_one, normSq, dot_origin]
    exact zero_le_one
  have a := h _ _ z
  rw [mul_one, dot_origin, add_zero] at a
  exact ⟨a, polar_norm h a⟩

theorem lorentz2_iff (x y μ : α) :
    InCone2 x y μ ↔ ∀ a b σ, InCone2 a b σ → 0 ≤ μ * σ + (x * a + y * b) := by
  refine ⟨fun h _ _ _ t => (lorentz2 h t).2, ?_⟩
  intro h
  have t : InCone3 (⟨x, y, 0⟩ : Vec3 α) μ := by
    apply (lorentz3_iff _ _).mpr
    intro u σ hu
    change 0 ≤ μ * σ + (x * u.x + y * u.y + 0 * u.z)
    rw [zero_mul, add_zero]
    exact h u.x u.y σ ⟨hu.1, le_trans (le_add_of_nonneg_right (sq_nonneg u.z)) hu.2⟩
  exact ⟨t.1, le_trans (le_add_of_nonneg_right (sq_nonneg (0 : α))) t.2⟩

end GFold.SOCP

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem plus_origin (x : Vec3 α) : plus x (origin α) = x := by
  change (⟨x.x + 0, x.y + 0, x.z + 0⟩ : Vec3 α) = x
  rw [add_zero, add_zero, add_zero]

theorem origin_plus (x : Vec3 α) : plus (origin α) x = x := by
  change (⟨0 + x.x, 0 + x.y, 0 + x.z⟩ : Vec3 α) = x
  rw [zero_add, zero_add, zero_add]

theorem times_origin (t : α) : times t (origin α) = origin α := by
  change (⟨t * 0, t * 0, t * 0⟩ : Vec3 α) = origin α
  rw [mul_zero]
  rfl

theorem times_inv (x : Vec3 α) {t : α} (ht : t ≠ 0) : times t (times (inv t) x) = x := by
  change (⟨t * (inv t * x.x), t * (inv t * x.y), t * (inv t * x.z)⟩ : Vec3 α) = x
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv t ht, one_mul, one_mul, one_mul]

def inactive (α : Type) [OField α] : Multipliers α := ⟨origin α, 0, 0, 0⟩

def constantPoint (m : Model α) (d : Vec3 α) : Point α :=
  ⟨origin α, times (inv m.dt) d, 0⟩

/-- Only the velocity costate is active. -/
def constantCertificate (m : Model α) (d : Vec3 α) : Certificate α :=
  ⟨fun _ => constantPoint m d, fun _ => inactive α⟩

theorem inactive_glide (m : Model α) : glideGradient m (inactive α) = origin α := by
  change (⟨0 * m.glideQ, 0 * m.glideQ, 0 * m.glideP⟩ : Vec3 α) = origin α
  rw [zero_mul, zero_mul]
  rfl

theorem inactive_shift (b : Reference α) : shift b (inactive α) = 0 := by
  change 0 * b.low - 0 * b.high = 0
  rw [zero_mul, zero_mul, sub_self]

theorem static_backward (m : Model α) (b : Reference α) (d : Vec3 α) :
    backward m b (inactive α) (constantPoint m d) = constantPoint m d := by
  change (⟨plus (origin α) (glideGradient m (inactive α)),
    plus (times m.dt (origin α)) (times (inv m.dt) d), 0 + shift b (inactive α)⟩ : Point α) = _
  rw [inactive_glide, plus_origin, times_origin, origin_plus, inactive_shift, zero_add]
  rfl

theorem static_primer {m : Model α} (d : Vec3 α) (ht : m.dt ≠ 0) :
    primer m (constantPoint m d) = d := by
  change plus (times (halfSquare m.dt) (origin α)) (times m.dt (times (inv m.dt) d)) = d
  rw [times_origin, origin_plus, times_inv d ht]

theorem static_effective {m : Model α} (d : Vec3 α) (ht : m.dt ≠ 0) :
    effective m (inactive α) (constantPoint m d) = d := by
  unfold effective
  rw [static_primer d ht]
  change (⟨d.x, d.y, d.z + 0 * m.tiltQ⟩ : Vec3 α) = d
  rw [zero_mul, add_zero]

theorem sub_zero (a : α) : a - 0 = a := by
  have t := add_sub_cancel a 0
  rw [add_zero] at t
  exact t

theorem static_price (m : Model α) (d : Vec3 α) :
    price m (inactive α) (constantPoint m d) = 1 := by
  change (1 + 0 * massCost m - (0 - 0) + 0 * m.tiltP) = 1
  rw [zero_mul, zero_mul, add_zero, add_zero, sub_self, sub_zero]

theorem constant_feasible {a : Mission α} {d : Vec3 α} (ht : a.model.dt ≠ 0)
    (hd : InCone3 d 1) : DualFeasible a (constantCertificate a.model d) := by
  have z : InCone2 (0 : α) 0 0 := by
    refine ⟨le_refl 0, ?_⟩
    rw [sq_zero, add_zero]
    exact le_refl 0
  refine ⟨fun k _ => (static_backward a.model (a.ref k) d).symm, ?_, le_refl 0⟩
  intro k _
  refine ⟨?_, z, le_refl 0, le_refl 0, le_refl 0⟩
  change InCone3 (effective a.model (inactive α) (constantPoint a.model d))
    (price a.model (inactive α) (constantPoint a.model d))
  rw [static_effective d ht, static_price]
  exact hd

end GFold.SOCP

namespace GFold.SOCP

open OField

variable {α : Type} [OField α]

theorem inactive_slack {m : Model α} (b : Reference α) (d : Vec3 α)
    (x : Point α) (j : Control α) (ht : m.dt ≠ 0) :
    stageSlack m b (inactive α) (constantPoint m d) x j = j.σ - dot d j.u := by
  have v : massPrice m (constantPoint m d) = 0 := zero_mul _
  have g : glideSlack m (inactive α) x = 0 := by
    unfold glideSlack
    rw [inactive_glide, dot_comm, dot_origin]
  rw [stage_collect, static_primer d ht, inactive_shift, v, g,
    zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, add_zero]

theorem sum_of_differences {f g h : Nat → α} (e : ∀ k, f k = g k - h k) (n : Nat) :
    sum f n = sum g n - sum h n := by
  induction n with
  | zero => exact (sub_self (0 : α)).symm
  | succ k ih =>
    change sum f k + f k = (sum g k + g k) - (sum h k + h k)
    rw [ih, e k, sum_differences]

theorem cancel_sub {a x y : α} (h : a - x = a - y) : x = y := by
  have t : -x = -y := add_left_cancel h
  rw [← neg_neg x, t, neg_neg]

theorem projection_dual {a : Mission α} {t : Trajectory α} {d : Vec3 α}
    (hp : Feasible a t) (ht : a.model.dt ≠ 0) (hd : InCone3 d 1) :
    dualValue a (constantCertificate a.model d) = sum (fun k => dot d (t.j k).u) a.n := by
  have e := gap_identity hp (constant_feasible ht hd)
  have f : ∀ k, slack a (constantCertificate a.model d) t k =
      (t.j k).σ - dot d (t.j k).u :=
    fun k => inactive_slack (a.ref k) d (t.x k) (t.j k) ht
  have z : drySlack a (constantCertificate a.model d) t = 0 := zero_mul _
  have s := sum_of_differences (g := fun k => (t.j k).σ) (h := fun k => dot d (t.j k).u) f a.n
  unfold slackTotal at e
  rw [z, zero_add, s] at e
  exact cancel_sub e

theorem unit_rescale {d : Vec3 α} {S : α} (hs : 0 < S) (hd : InCone3 d S) :
    InCone3 (times (inv S) d) 1 := by
  refine ⟨zero_le_one, ?_⟩
  rw [norm_times]
  have e := mul_le_mul_left hd.2 (sq_nonneg (inv S))
  rw [← sq_mul, mul_comm (inv S), mul_inv S (ne_zero_of_pos hs)] at e
  exact e

theorem sum_agree {n : Nat} {f g : Nat → α} (h : ∀ k, k < n → f k = g k) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum f n + f n = sum g n + g n
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- The scaled dot sum is the exact objective of a feasible full adjoint. -/
theorem scaled_projection_dual {a : Mission α} {t : Trajectory α} {d : Vec3 α} {S : α}
    (hp : Feasible a t) (ht : a.model.dt ≠ 0) (hs : 0 < S) (hd : InCone3 d S) :
    S * dualValue a (constantCertificate a.model (times (inv S) d)) =
      sum (fun k => dot d (t.j k).u) a.n := by
  rw [projection_dual hp ht (unit_rescale hs hd), ← sum_scale]
  apply sum_agree
  intro k _
  rw [← dot_times, move_scale, times_inv d (ne_zero_of_pos hs)]

/-- Collinearity with a fixed unit vector suffices for exact fuel optimality. -/
theorem aligned_optimal {a : Mission α} {t : Trajectory α} {d : Vec3 α}
    (hp : Feasible a t) (ht : a.model.dt ≠ 0) (hd : normSq d = 1)
    (aligned : ∀ k, k < a.n → (t.j k).u = times (t.j k).σ d) :
    ∀ s : Trajectory α, Feasible a s → fuel a t ≤ fuel a s := by
  have h : InCone3 d 1 := by
    refine ⟨zero_le_one, ?_⟩
    rw [hd, sq_one]
    exact le_refl 1
  have e : dualValue a (constantCertificate a.model d) = fuel a t := by
    rw [projection_dual hp ht h]
    apply sum_agree
    intro k hk
    rw [aligned k hk, dot_times]
    change (t.j k).σ * normSq d = (t.j k).σ
    rw [hd, mul_one]
  intro s hs
  rw [← e]
  exact weak_duality hs (constant_feasible ht h)

end GFold.SOCP

/-! ## The integer packet and every acceptance test -/

namespace GFold

/-- SI scales are 32 S for position, 4 S for speed, S for specific thrust
and 2400 S for log mass. The integration step is 5/4 seconds. -/
def scale : Int := 1000000
def logScale : Int := 2400000000

structure FlightProblem where
  r0 : Vec3 Int
  v0 : Vec3 Int
  z0 : Int
  dry : Int
  gravity : Int
  floor : Int
  ceiling : Int
  glideP : Int
  glideQ : Int
  tiltP : Int
  tiltQ : Int

structure Pulse where
  u : Vec3 Int
  sigma : Int

/-- Only indices 0 through 31 are read. -/
structure CertPacket where
  problem : FlightProblem
  control : Nat → Pulse
  d : Vec3 Int

structure Frame where
  r : Vec3 Int
  v : Vec3 Int
  fuel : Int
  dual : Int

def idot (a b : Vec3 Int) : Int := a.x * b.x + a.y * b.y + a.z * b.z

def isq (a : Int) : Int := a*a

def launch (p : FlightProblem) : Frame := ⟨p.r0,p.v0,0,0⟩

def net (p : FlightProblem) (u : Vec3 Int) : Vec3 Int := ⟨u.x,u.y,u.z - p.gravity⟩

def nextPos (r v a : Int) : Int := r + (10*v + 25*a)

def nextVel (v a : Int) : Int := v + 5*a

def advance (p : FlightProblem) (d : Vec3 Int) (s : Frame) (w : Pulse) : Frame :=
  let a := net p w.u
  let r := s.r
  let v := s.v
  ⟨⟨nextPos r.x v.x a.x, nextPos r.y v.y a.y, nextPos r.z v.z a.z⟩,
   ⟨nextVel v.x a.x, nextVel v.y a.y, nextVel v.z a.z⟩,
   s.fuel+w.sigma, s.dual + idot d w.u⟩

/-- The gate reconstructs every knot from the controls. -/
def state (c : CertPacket) : Nat → Frame
  | 0 => launch c.problem
  | n+1 => advance c.problem c.d (state c n) (c.control n)

def band (f : Int) : Int × Int :=
  if f ≤ 150000000 then (93,100)
  else if f ≤ 300000000 then (88,94)
  else if f ≤ 450000000 then (82,89)
  else (77,83)

abbrev InRange (limit x : Int) := -limit ≤ x ∧ x ≤ limit
abbrev Box (limit : Int) (a : Vec3 Int) :=
  InRange limit a.x ∧ InRange limit a.y ∧ InRange limit a.z

abbrev ZeroAt (a : Vec3 Int) := a.x = 0 ∧ a.y = 0 ∧ a.z = 0

abbrev AtKnot (p : FlightProblem) (r : Vec3 Int) :=
  0 ≤ r.z ∧ isq (r.x*p.glideQ) + isq (r.y*p.glideQ) ≤ isq (r.z*p.glideP)

abbrev StartRange (p : FlightProblem) :=
  Box 10000000000000 p.r0 ∧ Box 40000000000 p.v0 ∧
  InRange 153600000000 p.z0 ∧ InRange 153600000000 p.dry ∧
  p.dry ≤ p.z0 ∧ p.z0 - p.dry ≤ 600000000

abbrev Coefficients (p : FlightProblem) :=
  0 < p.gravity ∧ p.gravity ≤ 25000000 ∧
  0 < p.floor ∧ p.floor ≤ p.ceiling ∧ p.ceiling ≤ 20000000 ∧
  0 < p.glideP ∧ p.glideP ≤ 1000 ∧
  0 < p.glideQ ∧ p.glideQ ≤ 1000 ∧
  0 < p.tiltP ∧ p.tiltP < p.tiltQ ∧ p.tiltQ ≤ 1000

abbrev Initial (c : CertPacket) :=
  StartRange c.problem ∧ Coefficients c.problem ∧ Box scale c.d ∧
  idot c.d c.d ≤ isq scale ∧ AtKnot c.problem c.problem.r0

abbrev ConeStep (w : Pulse) :=
  Box 25000000 w.u ∧ 0 < w.sigma ∧ w.sigma ≤ 25000000 ∧
  idot w.u w.u ≤ isq w.sigma ∧ isq (w.sigma - 1) < idot w.u w.u

abbrev LinearStep (p : FlightProblem) (f : Int) (w : Pulse) :=
  p.tiltP * w.sigma ≤ p.tiltQ * w.u.z ∧
  p.floor * (logScale + f) ≤ w.sigma * logScale ∧
  w.sigma * logScale ≤ p.ceiling * (logScale + f)

abbrev ForceStep (p : FlightProblem) (f : Int) (w : Pulse) :=
  10000*p.floor*p.floor ≤ isq (band f).1 * idot w.u w.u ∧
  isq (band f).2 * idot w.u w.u ≤ 10000*p.ceiling*p.ceiling

abbrev IntervalOK (c : CertPacket) (k : Nat) :=
  ConeStep (c.control k) ∧ LinearStep c.problem (state c k).fuel (c.control k) ∧
  ForceStep c.problem (state c k).fuel (c.control k) ∧
  (state c (k+1)).fuel ≤ c.problem.z0 - c.problem.dry ∧
  AtKnot c.problem (state c (k+1)).r

abbrev Finish (s : Frame) :=
  ZeroAt s.r ∧ ZeroAt s.v ∧ 0 < s.dual ∧ s.dual ≤ scale * s.fuel ∧
  10000 * (scale * s.fuel - s.dual) < s.dual

end GFold

namespace GFold

def verifyIntervals (c : CertPacket) : Nat → Bool
  | 0 => true
  | n+1 => verifyIntervals c n && decide (IntervalOK c n)

def checkFlightGateInt (c : CertPacket) : Bool :=
  decide (Initial c) && verifyIntervals c 32 && decide (Finish (state c 32))

/-- Feasibility and the sign of the fixed-direction bound are common to
both modes. Each mode checks its own relative gap separately. -/
abbrev Landed (s : Frame) :=
  ZeroAt s.r ∧ ZeroAt s.v ∧ 0 < s.dual ∧ s.dual ≤ scale * s.fuel

structure Checked (c : CertPacket) : Prop where
  start : Initial c
  interval : ∀ k, k < 32 → IntervalOK c k
  finish : Landed (state c 32)

theorem unpackAnd {a b : Bool} (e : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl,e⟩
  | false => cases e

theorem certified {P : Prop} [d : Decidable P] (e : decide P = true) : P := by
  cases d with
  | isTrue h => exact h
  | isFalse _ => cases e

theorem verifiedAt {c : CertPacket} {n : Nat} (h : verifyIntervals c n = true) :
    ∀ k, k < n → IntervalOK c k := by
  induction n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    have p := unpackAnd h
    intro k hk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl a => exact ih p.1 k a
    | inr e =>
      subst k
      exact certified p.2

theorem landed {s : Frame} (h : Finish s) : Landed s :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem checks {c : CertPacket} (h : checkFlightGateInt c = true) : Checked c :=
  let t := unpackAnd h
  let b := unpackAnd t.1
  ⟨certified b.1, verifiedAt b.2, landed (certified t.2)⟩

end GFold

/-! ## Order-preserving interpretation of integer data -/

namespace GFold

namespace Flight
open OField

variable {α : Type} [OField α]

theorem embedSub (a b : Int) :
    (ofInt (a-b) : α) = ofInt a - ofInt b := by
  change ofInt (a + -b) = (ofInt a : α) + -ofInt b
  rw [ofInt_add, ofInt_neg]

theorem embedNonneg {n : Int} (h : 0 ≤ n) : (0 : α) ≤ ofInt n := by
  have e : (ofInt 0 : α) ≤ ofInt n := ofInt_le h
  rw [ofInt_zero] at e
  exact e

theorem embedPos {n : Int} (h : 0 < n) : (0 : α) < ofInt n := by
  have e : (ofInt 0 : α) < ofInt n := ofInt_lt h
  rw [ofInt_zero] at e
  exact e

theorem reversed {a b : Int} (h : ¬ a ≤ b) : (ofInt b : α) ≤ ofInt a := by
  have nonneg : 0 ≤ -(b-a) := by
    change ¬Int.NonNeg (b-a) at h
    generalize b-a = i at h ⊢
    cases i with
    | ofNat n => exact False.elim (h (.mk n))
    | negSucc n => exact Int.natCast_nonneg (n+1)
  have e : (0 : α) ≤ ofInt (-(b-a)) := embedNonneg nonneg
  rw [ofInt_neg, embedSub, sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm] at e
  exact le_of_sub_nonneg e

def vec (u : Vec3 Int) : Vec3 α := ⟨ofInt u.x,ofInt u.y,ofInt u.z⟩

theorem embedDot (u v : Vec3 Int) : (ofInt (idot u v) : α) = dot (vec u) (vec v) := by
  unfold idot
  rw [ofInt_add, ofInt_add, ofInt_mul, ofInt_mul, ofInt_mul]
  rfl

theorem embedSq (x : Int) : (ofInt (isq x) : α) = sq (ofInt x) := ofInt_mul x x

theorem scalePos : (0 : α) < ofInt scale := embedPos (by decide)

theorem logScalePos : (0 : α) < ofInt logScale := embedPos (by decide)

end Flight

end GFold

namespace GFold

open OField Flight

namespace Checked
variable {c : CertPacket} {α : Type} [OField α]

theorem fuelNonnegative (h : Checked c) {n : Nat} (hn : n ≤ 32) :
    (0 : α) ≤ ofInt (state c n).fuel := by
  induction n with
  | zero =>
    change (0 : α) ≤ ofInt 0
    rw [ofInt_zero]; exact le_refl _
  | succ n ih =>
    change (0 : α) ≤ ofInt ((state c n).fuel + (c.control n).sigma)
    rw [ofInt_add]
    exact add_nonneg (ih (Nat.le_of_succ_le hn))
      (le_of_lt (embedPos (h.interval n hn).1.2.1))

theorem reserve (h : Checked c) {n : Nat} (hn : n ≤ 32) :
    (ofInt (state c n).fuel : α) ≤ ofInt (c.problem.z0 - c.problem.dry) := by
  cases n with
  | zero =>
    change (ofInt 0 : α) ≤ ofInt (c.problem.z0 - c.problem.dry)
    rw [embedSub, ofInt_zero]
    exact sub_nonneg (ofInt_le h.start.1.2.2.2.2.1)
  | succ n => exact ofInt_le (h.interval n hn).2.2.2.1

theorem massDomain (h : Checked c) {n : Nat} (hn : n ≤ 32) :
    (0 : α) ≤ ofInt (state c n).fuel ∧ (ofInt (state c n).fuel : α) ≤ ofInt 600000000 :=
  ⟨h.fuelNonnegative hn,le_trans (h.reserve hn) (ofInt_le h.start.1.2.2.2.2.2)⟩

theorem gliding (h : Checked c) {n : Nat} (hn : n ≤ 32) :
    AtKnot c.problem (state c n).r := by
  cases n with
  | zero => exact h.start.2.2.2.2
  | succ n => exact (h.interval n hn).2.2.2.2

theorem dualCone (h : Checked c) : InCone3 (vec c.d : Vec3 α) (ofInt scale) := by
  have b : (ofInt (idot c.d c.d) : α) ≤ ofInt (isq scale) :=
    ofInt_le h.start.2.2.2.1
  rw [embedDot, embedSq] at b
  exact ⟨le_of_lt scalePos,b⟩

theorem thrustCone (h : Checked c) {k : Nat} (hk : k < 32) :
    InCone3 (vec (c.control k).u : Vec3 α) (ofInt (c.control k).sigma) := by
  have a := (h.interval k hk).1
  have b := ofInt_le (α := α) a.2.2.2.1
  rw [embedDot, embedSq] at b
  exact ⟨le_of_lt (embedPos a.2.1),b⟩

theorem quantized (h : Checked c) {k : Nat} (hk : k < 32) :
    sq ((ofInt (c.control k).sigma : α) - 1) < normSq (vec (c.control k).u) := by
  have a := ofInt_lt (α := α) (h.interval k hk).1.2.2.2.2
  rw [embedSq, embedSub, ofInt_one, embedDot] at a
  exact a

theorem glideCone (h : Checked c) {k : Nat} (hk : k ≤ 32) :
    InCone2 ((ofInt (state c k).r.x : α) * ofInt c.problem.glideQ)
      (ofInt (state c k).r.y * ofInt c.problem.glideQ)
      (ofInt (state c k).r.z * ofInt c.problem.glideP) := by
  have a := h.gliding hk
  have b := ofInt_le (α := α) a.2
  rw [ofInt_add, embedSq, embedSq, embedSq, ofInt_mul, ofInt_mul, ofInt_mul] at b
  exact ⟨mul_nonneg (embedNonneg a.1) (le_of_lt
    (embedPos h.start.2.1.2.2.2.2.2.1)),b⟩

end Checked

end GFold

/-! ## Alternating Taylor enclosures for the mass ratio -/

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem recipPos {a : α} (ha : 0 < a) : 0 < inv a := by
  have n := ne_zero_of_pos ha
  have h : a * (0 : α) < a * inv a := by rw [mul_zero, mul_inv a n]; exact zero_lt_one
  exact lt_iff.mpr ⟨le_of_mul_le_mul_left (le_of_lt h) ha,
    fun k => ne_of_lt h (congrArg (a * ·) k)⟩

theorem recipSmall {a : α} (ha : 1 ≤ a) : inv a ≤ 1 := by
  have h := lt_of_lt_of_le zero_lt_one ha
  apply le_of_mul_le_mul_left _ h
  rw [mul_inv a (ne_zero_of_pos h), mul_one]
  exact ha

theorem subLe {x y : α} (h : 0 ≤ y) : x - y ≤ x := by
  have a : x-y ≤ x-y+y := le_add_of_nonneg_right h
  rw [sub_add_cancel] at a
  exact a

theorem diffCancel (a x y : α) : a - x - (a - y) = y - x := by
  change a + -x + -(a + -y) = y + -x
  rw [neg_add_distrib, neg_neg, add4, add_neg, zero_add, add_comm]

theorem subReverse {x y : α} (h : x ≤ y) (a : α) : a - y ≤ a - x := by
  apply le_of_sub_nonneg
  rw [diffCancel]
  exact sub_nonneg h

theorem stepDen (j : Nat) : (1 : α) ≤ ofInt (Int.ofNat j + 1) := by
  rw [ofInt_add,ofInt_one]
  exact le_add_of_nonneg_left (embedNonneg (Int.natCast_nonneg j))

def ratio (x : α) (j : Nat) : α := x * inv (ofInt (Int.ofNat j + 1))

theorem ratioSpec {x : α} (hx : 0 ≤ x) (j : Nat) :
    0 ≤ ratio x j ∧ ratio x j ≤ x := by
  have a : (1 : α) ≤ ofInt (Int.ofNat j + 1) := stepDen j
  have h := mul_le_mul_left (recipSmall a) hx
  rw [mul_one] at h
  exact ⟨mul_nonneg hx (le_of_lt (recipPos (lt_of_lt_of_le zero_lt_one a))),h⟩

/-- Shifted Taylor polynomials in nested form. For j = 0 the term of
degree i is (-x)^i / i!. A shift replaces i! by (j+1) ... (j+i). -/
def trunc (x : α) : Nat → Nat → α
  | 0, _ => 1
  | n+1, j => 1 - ratio x j * trunc x n (j+1)

def Small (x : α) : Prop := 0 ≤ x ∧ x+x ≤ 1

theorem halfRange {x : α} (h : Small x) : x ≤ 1-x := by
  have t := add_le_add_right h.2 (-x)
  rw [add_assoc,add_neg,add_zero] at t
  exact t

theorem truncRange {x : α} (h : Small x) (n j : Nat) :
    1-x ≤ trunc x n j ∧ trunc x n j ≤ 1 := by
  induction n generalizing j with
  | zero => exact ⟨subLe h.1, le_refl _⟩
  | succ n ih =>
    have u := ih (j+1)
    have v := le_trans h.1 (le_trans (halfRange h) u.1)
    have w := ratioSpec h.1 j
    have z := mul_le_mul w.2 u.2 v h.1
    rw [mul_one] at z
    exact ⟨subReverse z 1, subLe (mul_nonneg w.1 v)⟩

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem balance (x y u v : α) : y * v - x * u =
    (y - x) * v - x * (u - v) := by
  rw [sub_mul, mul_sub]
  change y*v + -(x*u) = y*v + -(x*v) + -(x*u + -(x*v))
  rw [neg_add_distrib, neg_neg, add4, neg_add, add_zero]

theorem contraction {x y u v : α}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hxv : x ≤ v) (hv : v ≤ 1)
    (huv : 0 ≤ u-v) (h : u-v ≤ y-x) :
    0 ≤ y*v - x*u ∧ y*v - x*u ≤ y-x := by
  rw [balance]
  have d := sub_nonneg hxy
  have a := mul_le_mul_left h hx
  have e : x * (y-x) ≤ (y-x)*v := by
    rw [mul_comm x]
    exact mul_le_mul_left hxv d
  have t := mul_le_mul_left hv d
  rw [mul_one] at t
  exact ⟨sub_nonneg (le_trans a e),le_trans (subLe (mul_nonneg hx huv)) t⟩

theorem shrink {d z : α} (hz : 0 ≤ z) (h : z ≤ d) (j : Nat) :
    0 ≤ inv (ofInt (Int.ofNat j + 1)) * z ∧ inv (ofInt (Int.ofNat j + 1)) * z ≤ d := by
  have r : (1 : α) ≤ ofInt (Int.ofNat j + 1) := stepDen j
  have p := le_of_lt (recipPos (lt_of_lt_of_le zero_lt_one r))
  have a := mul_le_mul_right (recipSmall r) hz
  rw [one_mul] at a
  exact ⟨mul_nonneg p hz,le_trans a h⟩

/-- All the shifted polynomials decrease with slope between -1 and 0,
stated as a finite-difference inequality in the ordered field. -/
theorem slope {x y : α} (hx : 0 ≤ x) (h : x ≤ y) (hy : Small y) (n j : Nat) :
    0 ≤ trunc x n j - trunc y n j ∧ trunc x n j - trunc y n j ≤ y-x := by
  induction n generalizing j with
  | zero =>
    change 0 ≤ (1 : α) - 1 ∧ (1 : α) - 1 ≤ y-x
    rw [sub_self]
    exact ⟨le_refl _,sub_nonneg h⟩
  | succ n ih =>
    have prev := ih (j+1)
    have rr := truncRange hy n (j+1)
    have b := contraction hx h (le_trans h (le_trans (halfRange hy) rr.1)) rr.2
      prev.1 prev.2
    have e : trunc x (n+1) j - trunc y (n+1) j = inv (ofInt (Int.ofNat j+1)) *
        (y * trunc y n (j+1) - x * trunc x n (j+1)) := by
      rw [trunc, trunc, diffCancel, mul_sub]
      unfold ratio
      rw [mul_comm y (inv _),mul_comm x (inv _),mul_assoc,mul_assoc]
    rw [e]
    exact shrink b.1 b.2 j

theorem decreasing {x y : α} (hx : 0 ≤ x) (h : x ≤ y) (hy : Small y) (n j : Nat) :
    trunc y n j ≤ trunc x n j :=
  le_of_sub_nonneg (slope hx h hy n j).1

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem reverseStep {x : α} (h : 0 ≤ x) {n m j : Nat}
    (hs : trunc x n (j+1) ≤ trunc x m (j+1)) :
    trunc x (m+1) j ≤ trunc x (n+1) j :=
  subReverse (mul_le_mul_left hs (ratioSpec h j).1) 1

/-- All later truncations lie between an even and the next odd sum.
The statement also holds at the shifted stages used in the induction. -/
theorem alternation {x : α} (h : Small x) (m n j : Nat) (k : 2*m ≤ n) :
    trunc x (2*m+1) j ≤ trunc x n j ∧ trunc x n j ≤ trunc x (2*m) j := by
  induction m generalizing n j with
  | zero =>
    have t : trunc x 1 j = 1 - ratio x j := by
      change 1 - ratio x j * 1 = _
      rw [mul_one]
    have b := truncRange h n j
    refine ⟨?_,b.2⟩
    cases n with
    | zero =>
      rw [t]
      exact subLe (ratioSpec h.1 j).1
    | succ n =>
      exact reverseStep h.1 (truncRange h n (j+1)).2
  | succ m ih =>
    match n with
    | 0 => exact False.elim (Nat.not_succ_le_zero _ k)
    | 1 => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ k))
    | n+2 =>
      have u := ih n (j+2) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ k))
      exact ⟨reverseStep h.1 (reverseStep h.1 u.1),reverseStep h.1 (reverseStep h.1 u.2)⟩

def lower (x : α) (m : Nat) := trunc x (2*m+1) 0
def upper (x : α) (m : Nat) := trunc x (2*m) 0

theorem nested {x : α} (h : Small x) (i j : Nat) : lower x i ≤ upper x j := by
  cases Nat.le_total (2*i) (2*j) with
  | inl a => exact (alternation h i (2*j) 0 a).1
  | inr b => exact (alternation h j (2*i+1) 0 (Nat.le.step b)).2

/-- The order characterization of the sum of the alternating series. -/
def Bracketed (x value : α) : Prop :=
  ∀ m, lower x m ≤ value ∧ value ≤ upper x m

theorem degreeFive {x value : α} (h : Bracketed x value) :
    trunc x 5 0 ≤ value ∧ value ≤ trunc x 4 0 := h 2

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

/-- Convergence in the order topology of the ordinary Taylor sums
for exp(-x). This definition contains no a priori error bound. -/
def ExpNeg (x value : α) : Prop :=
  (∀ a, a < value → ∃ N, ∀ n, N ≤ n → a < trunc x n 0) ∧
  (∀ b, value < b → ∃ N, ∀ n, N ≤ n → trunc x n 0 < b)

theorem limitBracket {x v : α} (h : Small x) (t : ExpNeg x v) : Bracketed x v := by
  intro m
  constructor
  · cases le_or_gt (lower x m) v with
    | inl e => exact e
    | inr e =>
      obtain ⟨N,hN⟩ := t.2 _ e
      have u := hN (2*m+N) (Nat.le_add_left ..)
      exact False.elim (not_le_of_lt u (alternation h m _ 0 (Nat.le_add_right ..)).1)
  · cases le_or_gt v (upper x m) with
    | inl e => exact e
    | inr e =>
      obtain ⟨N,hN⟩ := t.1 _ e
      have u := hN (2*m+N) (Nat.le_add_left ..)
      exact False.elim (not_le_of_lt u (alternation h m _ 0 (Nat.le_add_right ..)).2)

/-- A bounded sequence has a least upper bound approached from below.
This expresses the order completeness used for existence, separately
from all estimates applying in arbitrary ordered fields. -/
def Complete (α : Type) [OField α] : Prop :=
  ∀ s : Nat → α, (∃ b, ∀ n, s n ≤ b) →
    ∃ b, (∀ n, s n ≤ b) ∧ ∀ a, a < b → ∃ n, a < s n

theorem supBound {s : Nat → α} {b : α} (h : ∀ a, a < b → ∃ n, a < s n)
    {c : α} (u : ∀ n, s n ≤ c) : b ≤ c := by
  cases le_or_gt b c with
  | inl a => exact a
  | inr a =>
    obtain ⟨n,k⟩ := h c a
    exact False.elim (not_le_of_lt k (u n))

theorem hasBracket (full : Complete α) {x : α} (hx : Small x) :
    ∃ v, Bracketed x v := by
  obtain ⟨v,a,b⟩ := full (lower x) ⟨upper x 0,fun n => nested hx n 0⟩
  exact ⟨v,fun m => ⟨a m,supBound b fun n => nested hx n m⟩⟩

def remBound (x : α) : Nat → α
  | 0 => 1
  | m+1 => x * remBound x m

theorem remNonneg {x : α} (hx : 0 ≤ x) (m : Nat) : 0 ≤ remBound x m := by
  induction m with
  | zero => exact zero_le_one
  | succ m ih => exact mul_nonneg hx ih

theorem normStep {x : α} (h : Small x) {a b j : Nat}
    (e : trunc x a (j+2) ≤ trunc x b (j+2)) :
    trunc x (b+2) j - trunc x (a+2) j ≤ x * (trunc x b (j+2) - trunc x a (j+2)) := by
  have p := ratioSpec h.1 j
  have q := ratioSpec h.1 (j+1)
  have z : ratio x (j+1) ≤ 1 :=
    le_trans q.2 (le_trans (halfRange h) (subLe h.1))
  have k := mul_le_mul_left z h.1
  rw [mul_one] at k
  have w := le_trans (mul_le_mul_right p.2 q.1) k
  change (1 - ratio x j * (1 - ratio x (j+1) * trunc x b (j+2))) -
    (1 - ratio x j * (1 - ratio x (j+1) * trunc x a (j+2))) ≤ _
  rw [diffCancel, ← mul_sub, diffCancel, ← mul_sub, ← mul_assoc]
  exact mul_le_mul_right w (sub_nonneg e)

theorem widthBound {x : α} (h : Small x) (m j : Nat) :
    trunc x (2*m) j - trunc x (2*m+1) j ≤ remBound x m := by
  induction m generalizing j with
  | zero =>
    have t := (truncRange h 1 j).1
    exact subLe (le_trans h.1 (le_trans (halfRange h) t))
  | succ m ih =>
    have q := (alternation h m (2*m) (j+2) (Nat.le_refl _)).1
    exact le_trans (normStep (j := j) h q) (mul_le_mul_left (ih (j+2)) h.1)

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem negLe {a b : α} (e : a ≤ b) : -b ≤ -a := by
  have t := subReverse e 0
  rw [sub_eq_add_neg,sub_eq_add_neg,zero_add,zero_add] at t
  exact t

theorem flipLt {a b : α} (h : a < b) : -b < -a :=
  lt_iff.mpr ⟨negLe (le_of_lt h),fun e => by
    have f := congrArg Neg.neg e
    rw [neg_neg,neg_neg] at f
    exact ne_of_lt h f.symm⟩

theorem subPos {a b : α} (h : a < b) : 0 < b-a := by
  apply lt_iff.mpr
  refine ⟨sub_nonneg (le_of_lt h),?_⟩
  intro t
  have q := congrArg (· + a) t
  rw [zero_add,sub_add_cancel] at q
  exact ne_of_lt h q

theorem doubleBound {x : α} (h : Small x) (m : Nat) :
    remBound x (m+1) + remBound x (m+1) ≤ remBound x m := by
  have a := mul_le_mul_right h.2 (remNonneg h.1 m)
  rw [add_mul,one_mul] at a
  exact a

theorem negZero : -(0:α) = 0 := (zero_add _).symm.trans (add_neg _)

theorem smallRemainder (full : Complete α) {x ε : α} (h : Small x) (e : 0 < ε) :
    ∃ m, remBound x m < ε := by
  have z : ∀ i, -remBound x i ≤ 0 := by
    intro i
    have a := negLe (remNonneg h.1 i)
    rw [negZero] at a
    exact a
  obtain ⟨b,hb,hb'⟩ := full (fun i => -remBound x i) ⟨0,z⟩
  have w : b ≤ b+b := by
    apply supBound hb'
    intro i
    have q := negLe (doubleBound h i)
    rw [neg_add_distrib] at q
    exact le_trans q (add_le_add (hb (i+1)) (hb (i+1)))
  have p := add_le_add_right w (-b)
  rw [add_neg,add_assoc,add_neg,add_zero] at p
  have ns : -ε < 0 := by
    have a := flipLt e
    rw [negZero] at a
    exact a
  obtain ⟨m,hm⟩ := hb' _ (lt_of_lt_of_le ns p)
  have f := flipLt hm
  rw [neg_neg,neg_neg] at f
  exact ⟨m,f⟩

theorem subComparison {a b p q : α} (e : q-b < p-a) (hb : p ≤ q) :
    a < b := by
  cases le_or_gt b a with
  | inl t =>
    have u := add_le_add hb (negLe t)
    exact False.elim (not_le_of_lt e u)
  | inr t => exact t

theorem rightComparison {a b p q : α} (e : q-b < p-a) (hb : b ≤ a) : q < p := by
  cases le_or_gt p q with
  | inl t => exact False.elim (not_le_of_lt e (add_le_add t (negLe hb)))
  | inr t => exact t

theorem limitOfBracket (full : Complete α) {x v : α} (h : Small x) (t : Bracketed x v) :
    ExpNeg x v := by
  constructor
  · intro a ha
    obtain ⟨m,hm⟩ := smallRemainder full h (subPos ha)
    have w := lt_of_le_of_lt (widthBound h m 0) hm
    have r := subComparison w (t m).2
    exact ⟨2*m,fun n he => lt_of_lt_of_le r (alternation h m n 0 he).1⟩
  · intro b hb
    obtain ⟨m,hm⟩ := smallRemainder full h (subPos hb)
    have w := lt_of_le_of_lt (widthBound h m 0) hm
    have r := rightComparison w (t m).1
    exact ⟨2*m,fun n he => lt_of_le_of_lt (alternation h m n 0 he).2 r⟩

theorem bracketOrder (full : Complete α) {x u v : α} (h : Small x)
    (hu : Bracketed x u) (hv : Bracketed x v) : u ≤ v := by
  cases le_or_gt u v with
  | inl e => exact e
  | inr e =>
    obtain ⟨m,hm⟩ := smallRemainder full h (subPos e)
    have a := lt_of_le_of_lt (widthBound h m 0) hm
    exact False.elim (not_le_of_lt a (add_le_add (hu m).2 (negLe (hv m).1)))

/-- The alternating definition exists and has a unique sum in every
order-complete field on the stated domain. -/
theorem exponential (full : Complete α) {x : α} (h : Small x) :
    ∃ v, ExpNeg x v ∧ ∀ u, ExpNeg x u → u = v := by
  obtain ⟨v,hv⟩ := hasBracket full h
  refine ⟨v,limitOfBracket full h hv,?_⟩
  intro u hu
  have t := limitBracket h hu
  exact le_antisymm (bracketOrder full h t hv) (bracketOrder full h hv t)

end Mass

end GFold

/-! ## Time, position, velocity and mass in physical units -/

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

def uScale : α := inv (ofInt scale)
def vScale : α := inv (ofInt (4 * scale))
def rScale : α := inv (ofInt (32 * scale))
def zScale : α := inv (ofInt logScale)

def dt : α := ofInt 5 * inv (ofInt 4)

def model (p : FlightProblem) : Model α :=
  ⟨dt, uScale * ofInt p.gravity, inv (ofInt 3000),
   ofInt p.glideP, ofInt p.glideQ, ofInt p.tiltP, ofInt p.tiltQ⟩

def reference (p : FlightProblem) : Reference α :=
  ⟨zScale * ofInt p.z0, uScale * ofInt p.floor, uScale * ofInt p.ceiling⟩

def point (p : FlightProblem) (f : Frame) : Point α :=
  ⟨times rScale (vec f.r), times vScale (vec f.v), zScale * (ofInt p.z0 - ofInt f.fuel)⟩

def pulse (w : Pulse) : Control α := ⟨times uScale (vec w.u), uScale * ofInt w.sigma⟩

/-- Fixed physical data and initial state, independent of the submitted controls. -/
def mission (c : CertPacket) : Mission α :=
  ⟨32, model c.problem, fun _ => reference c.problem, point c.problem (launch c.problem),
    zScale * ofInt c.problem.dry⟩

def path (c : CertPacket) : Trajectory α :=
  ⟨fun k => point c.problem (state c k), fun k => pulse (c.control k)⟩

theorem uScalePos : (0 : α) < uScale := Mass.recipPos scalePos
theorem rScalePos : (0 : α) < rScale := Mass.recipPos (embedPos (by decide))
theorem zScalePos : (0 : α) < zScale := Mass.recipPos logScalePos

theorem dtPos : (0 : α) < dt :=
  mul_pos (embedPos (by decide)) (Mass.recipPos (embedPos (by decide)))

end GFold.Flight

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

theorem recipProduct {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    inv (ofInt a : α) * inv (ofInt b) = inv (ofInt (a * b)) := by
  have t := ne_zero_of_pos (mul_pos (embedPos (α := α) ha) (embedPos hb))
  rw [ofInt_mul]
  apply mul_left_cancel t
  rw [mul4, mul_inv _ (ne_zero_of_pos (embedPos ha)), mul_inv _ (ne_zero_of_pos (embedPos hb)),
    mul_one, mul_inv _ t]

theorem ratioEq {a b c d : Int} (hb : 0 < b) (hd : 0 < d) (e : d * a = b * c) :
    (ofInt a : α) * inv (ofInt b) = ofInt c * inv (ofInt d) := by
  have t := ne_zero_of_pos (mul_pos (embedPos (α := α) hb) (embedPos hd))
  apply mul_left_cancel t
  rw [mul4 (ofInt b) (ofInt d) (ofInt c), mul_comm (ofInt b) (ofInt d), mul4 (ofInt d),
    mul_inv _ (ne_zero_of_pos (embedPos hb)), mul_inv _ (ne_zero_of_pos (embedPos hd)),
    mul_one, mul_one, ← ofInt_mul, ← ofInt_mul, e]

theorem velocityRatio : (dt : α) * uScale = vScale * ofInt 5 := by
  unfold dt uScale vScale
  rw [mul_assoc, recipProduct (by decide) (by decide), mul_comm]

theorem driftRatio : (dt : α) * vScale = rScale * ofInt 10 := by
  unfold dt vScale rScale
  rw [mul_assoc, recipProduct (by decide) (by decide), mul_comm (inv (ofInt (32 * scale)))]
  exact ratioEq (by decide) (by decide) rfl

theorem halfRatio : halfSquare (dt : α) = ofInt 25 * inv (ofInt 32) := by
  have e : (1 : α) + 1 = ofInt (1+1) := by rw [ofInt_add, ofInt_one]
  unfold halfSquare dt
  rw [sq_mul, e]
  unfold sq
  rw [← ofInt_mul, recipProduct (by decide) (by decide), mul_assoc,
    recipProduct (by decide) (by decide)]
  rfl

theorem forceRatio : halfSquare (dt : α) * uScale = rScale * ofInt 25 := by
  unfold uScale rScale
  rw [halfRatio, mul_assoc, recipProduct (by decide) (by decide), mul_comm]

theorem massRatio (p : FlightProblem) : massCost (model p : Model α) * uScale = zScale := by
  change inv (ofInt 3000) * dt * uScale = (zScale : α)
  rw [mul_assoc, velocityRatio, ← mul_assoc, mul_comm _ (ofInt 5)]
  unfold vScale zScale
  rw [recipProduct (by decide) (by decide)]
  have t := ratioEq (α := α) (a := 5) (b := 3000 * (4 * scale)) (c := 1) (d := logScale)
    (by decide) (by decide) rfl
  rw [ofInt_one, one_mul] at t
  exact t

end GFold.Flight

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

theorem positionUpdate (r v a : Int) :
    (rScale : α) * ofInt (nextPos r v a) =
      rScale * ofInt r + dt * (vScale * ofInt v) + halfSquare dt * (uScale * ofInt a) := by
  unfold nextPos
  rw [ofInt_add, ofInt_add, ofInt_mul, ofInt_mul, mul_add, mul_add, ← add_assoc,
    ← mul_assoc dt, driftRatio, ← mul_assoc (halfSquare dt), forceRatio,
    mul_assoc rScale (ofInt 10), mul_assoc rScale (ofInt 25)]

theorem velocityUpdate (v a : Int) :
    (vScale : α) * ofInt (nextVel v a) = vScale * ofInt v + dt * (uScale * ofInt a) := by
  unfold nextVel
  rw [ofInt_add, ofInt_mul, mul_add, ← mul_assoc dt, velocityRatio, mul_assoc]

theorem massUpdate (p : FlightProblem) (f s : Int) :
    (zScale : α) * (ofInt p.z0 - ofInt (f + s)) =
      zScale * (ofInt p.z0 - ofInt f) - massCost (model p) * (uScale * ofInt s) := by
  rw [← mul_assoc, massRatio, ← mul_sub, ofInt_add, sub_eq_add_neg, neg_add_distrib,
    sub_eq_add_neg, sub_eq_add_neg, add_assoc]

omit [OField α] in
theorem vecEq {a b : Vec3 α} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  cases hx
  cases hy
  cases hz
  rfl

omit [OField α] in
theorem pointEq {a b : Point α} (hr : a.r = b.r) (hv : a.v = b.v) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  cases hr
  cases hv
  cases hz
  rfl

theorem advanceSI (p : FlightProblem) (d : Vec3 Int) (f : Frame) (w : Pulse) :
    (point p (advance p d f w) : Point α) = step (model p) (point p f) (pulse w) := by
  apply pointEq
  · apply vecEq
    · exact positionUpdate f.r.x f.v.x w.u.x
    · exact positionUpdate f.r.y f.v.y w.u.y
    · have h := positionUpdate (α := α) f.r.z f.v.z (w.u.z - p.gravity)
      rw [embedSub, mul_sub] at h
      exact h
  · apply vecEq
    · exact velocityUpdate f.v.x w.u.x
    · exact velocityUpdate f.v.y w.u.y
    · have h := velocityUpdate (α := α) f.v.z (w.u.z - p.gravity)
      rw [embedSub, mul_sub] at h
      exact h
  · exact massUpdate p f.fuel w.sigma

theorem dynamics (c : CertPacket) (k : Nat) :
    (path c : Trajectory α).x (k+1) = step (model c.problem) ((path c).x k) ((path c).j k) :=
  advanceSI c.problem c.d (state c k) (c.control k)

end GFold.Flight

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

theorem scaleCone3 {u : Vec3 α} {σ t : α} (hu : InCone3 u σ) (ht : 0 ≤ t) :
    InCone3 (times t u) (t * σ) := by
  refine ⟨mul_nonneg ht hu.1, ?_⟩
  rw [norm_times, sq_mul]
  exact mul_le_mul_left hu.2 (sq_nonneg t)

theorem scaleCone2 {x y σ t : α} (hu : InCone2 x y σ) (ht : 0 ≤ t) :
    InCone2 (t * x) (t * y) (t * σ) := by
  refine ⟨mul_nonneg ht hu.1, ?_⟩
  rw [sq_mul, sq_mul, sq_mul, ← mul_add]
  exact mul_le_mul_left hu.2 (sq_nonneg t)

theorem glideSI {c : CertPacket} (h : Checked c) {k : Nat} (hk : k ≤ 32) :
    let r := ((path c : Trajectory α).x k).r
    let m := (model c.problem : Model α)
    InCone2 (m.glideQ * r.x) (m.glideQ * r.y) (m.glideP * r.z) := by
  have t := scaleCone2 (h.glideCone (α := α) hk) (le_of_lt rScalePos)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm _ (ofInt c.problem.glideQ),
    mul_comm _ (ofInt c.problem.glideQ), mul_comm _ (ofInt c.problem.glideP)] at t
  exact t

theorem logUnit : (zScale : α) * ofInt logScale = 1 :=
  (mul_comm _ _).trans (mul_inv _ (ne_zero_of_pos logScalePos))

theorem factorSI (p : FlightProblem) (f : Frame) :
    factor (reference p) (point p f : Point α).z = zScale * ofInt (logScale + f.fuel) := by
  change (1 + zScale * ofInt p.z0 - zScale * (ofInt p.z0 - ofInt f.fuel) : α) = _
  rw [mul_sub, sub_reverse, exchange, add_sub_cancel, ofInt_add, mul_add, logUnit]

theorem scaleLinear {x y u v : Int} (h : x * y ≤ u * v) :
    ((uScale : α) * ofInt x) * (zScale * ofInt y) ≤ (uScale * ofInt u) * (zScale * ofInt v) := by
  have t := ofInt_le (α := α) h
  rw [ofInt_mul, ofInt_mul] at t
  rw [mul4 uScale (ofInt x), mul4 uScale (ofInt u)]
  exact mul_le_mul_left t (mul_nonneg (le_of_lt uScalePos) (le_of_lt zScalePos))

theorem tiltSI {p : FlightProblem} {f : Frame} {w : Pulse} (h : LinearStep p f.fuel w) :
    (model p : Model α).tiltP * (pulse w).σ ≤ (model p).tiltQ * (pulse w).u.z := by
  have t := ofInt_le (α := α) h.1
  rw [ofInt_mul, ofInt_mul] at t
  have b := mul_le_mul_left t (le_of_lt uScalePos)
  rw [swap_scale uScale (ofInt p.tiltP), swap_scale uScale (ofInt p.tiltQ)] at b
  exact b

theorem minSI {p : FlightProblem} {f : Frame} {w : Pulse} (h : LinearStep p f.fuel w) :
    minThrottle (reference p) (point p f : Point α).z ≤ (pulse w).σ := by
  unfold minThrottle
  rw [factorSI]
  have t := scaleLinear (α := α) h.2.1
  rw [logUnit, mul_one] at t
  exact t

theorem maxSI {p : FlightProblem} {f : Frame} {w : Pulse} (h : LinearStep p f.fuel w) :
    (pulse w : Control α).σ ≤ maxThrottle (reference p) (point p f).z := by
  unfold maxThrottle
  rw [factorSI]
  have t := scaleLinear (α := α) h.2.2
  rw [logUnit, mul_one] at t
  exact t

theorem admissible {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32) :
    Admissible (model c.problem) (reference c.problem) ((path c : Trajectory α).x k) ((path c).j k) := by
  have e := (h.interval k hk).2.1
  exact ⟨scaleCone3 (h.thrustCone hk) (le_of_lt uScalePos), glideSI h (Nat.le_of_lt hk),
    tiltSI (f := state c k) e, minSI (f := state c k) e, maxSI (f := state c k) e⟩

end GFold.Flight

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

theorem originSI {x : Vec3 Int} (h : ZeroAt x) (t : α) : times t (vec x) = origin α := by
  unfold vec
  rw [h.1, h.2.1, h.2.2, ofInt_zero]
  exact times_origin t

theorem drySI {c : CertPacket} (h : Checked c) {k : Nat} (hk : k ≤ 32) :
    (mission c : Mission α).dry ≤ ((path c).x k).z := by
  have t := h.reserve (α := α) hk
  rw [embedSub] at t
  have z := Mass.subReverse t (ofInt c.problem.z0)
  rw [sub_reverse, add_comm, add_sub_cancel] at z
  exact mul_le_mul_left z (le_of_lt zScalePos)

/-- A checked integer trajectory determines an exactly feasible SI trajectory
for the affine-throttle cone program, including both terminal equalities. -/
theorem feasible {c : CertPacket} (h : Checked c) :
    Feasible (mission c : Mission α) (path c) :=
  ⟨rfl, fun k _ => dynamics c k, fun _ hk => admissible h hk,
    originSI h.finish.1 rScale, originSI h.finish.2.1 vScale, drySI h (Nat.le_refl 32)⟩

end GFold.Flight

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

theorem vScalePos : (0 : α) < vScale := Mass.recipPos (embedPos (by decide))

theorem launchZ (p : FlightProblem) :
    (point p (launch p) : Point α).z = zScale * ofInt p.z0 := by
  change zScale * (ofInt p.z0 - ofInt 0) = (zScale : α) * ofInt p.z0
  rw [ofInt_zero, sub_zero]

theorem burnRatePos (p : FlightProblem) : (0 : α) < (model p).burnRate :=
  Mass.recipPos (embedPos (by decide))

theorem massCostPos (p : FlightProblem) : (0 : α) < massCost (model p) :=
  mul_pos (burnRatePos p) dtPos

theorem ratioBelowOne {u v : α} (hu : 0 < u) (hv : u < v) :
    0 < u * inv v ∧ u * inv v < 1 := by
  have t := lt_of_lt_of_le hu (le_of_lt hv)
  have p := Mass.recipPos t
  have a := mul_lt_mul_left hv p
  rw [mul_comm (inv v) u, mul_comm (inv v) v, mul_inv v (ne_zero_of_pos t)] at a
  exact ⟨mul_pos hu p, a⟩

/-- Sign, ratio and reference conditions in the physical model. -/
structure ParameterBounds (a : Mission α) : Prop where
  duration : 0 < a.model.dt
  burn : 0 < a.model.burnRate
  gravity : 0 < a.model.gravity
  gravityUpper : a.model.gravity ≤ uScale * ofInt 25000000
  glideP : 0 < a.model.glideP
  glideQ : 0 < a.model.glideQ
  glideRatio : 0 < a.model.glideP * inv a.model.glideQ
  tiltP : 0 < a.model.tiltP
  tiltGap : a.model.tiltP < a.model.tiltQ
  tiltQ : 0 < a.model.tiltQ
  tiltRatio : 0 < a.model.tiltP * inv a.model.tiltQ ∧ a.model.tiltP * inv a.model.tiltQ < 1
  lower : ∀ k, 0 < (a.ref k).low
  throttle : ∀ k, (a.ref k).low ≤ (a.ref k).high
  upper : ∀ k, (a.ref k).high ≤ uScale * ofInt 20000000
  reference : ∀ k, (a.ref k).z = a.start.z
  reserve : a.dry ≤ a.start.z
  range : a.start.z - a.dry ≤ zScale * ofInt 600000000

theorem parameters {c : CertPacket} (h : Checked c) :
    ParameterBounds (mission c : Mission α) := by
  obtain ⟨g, gu, lo, lu, hi, gp, _, gq, _, tp, tq, _⟩ := h.start.2.1
  have u := uScalePos (α := α)
  have v := le_of_lt u
  have r := embedPos (α := α) tp
  have s := ofInt_lt (α := α) tq
  have z := le_of_lt (zScalePos (α := α))
  have b := h.start.1.2.2.2.2
  refine ⟨dtPos, burnRatePos _, mul_pos u (embedPos g), mul_le_mul_left (ofInt_le gu) v,
    embedPos gp, embedPos gq, mul_pos (embedPos gp) (Mass.recipPos (embedPos gq)), r, s,
    lt_of_lt_of_le r (le_of_lt s), ratioBelowOne r s, fun _ => mul_pos u (embedPos lo),
    fun _ => mul_le_mul_left (ofInt_le lu) v, fun _ => mul_le_mul_left (ofInt_le hi) v,
    fun _ => (launchZ _).symm, ?_, ?_⟩
  · change zScale * ofInt c.problem.dry ≤ (point c.problem (launch c.problem) : Point α).z
    rw [launchZ]
    exact mul_le_mul_left (ofInt_le b.1) z
  · change (point c.problem (launch c.problem) : Point α).z - zScale * ofInt c.problem.dry ≤ _
    rw [launchZ, ← mul_sub, ← embedSub]
    exact mul_le_mul_left (ofInt_le b.2) z

end GFold.Flight

/-! ## Four rational intervals and the nonlinear force bounds -/

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

/-- Dimensionless drop in log mass before a pulse. -/
def delta (f : Int) : α := zScale * ofInt f

def unitDen (j : Nat) : Int := logScale * (Int.ofNat j + 1)

def denominator : Nat → Nat → Int
  | 0, _ => 1
  | n+1, j => unitDen j * denominator n (j+1)

def numerator (f : Int) : Nat → Nat → Int
  | 0, _ => 1
  | n+1, j => denominator (n+1) j - f * numerator f n (j+1)

theorem denPositive (n j : Nat) : (0 : α) < ofInt (denominator n j) := by
  induction n generalizing j with
  | zero => exact embedPos (show (0:Int) < 1 from by decide)
  | succ n ih =>
    rw [denominator,unitDen,ofInt_mul,ofInt_mul]
    exact mul_pos (mul_pos logScalePos (lt_of_lt_of_le zero_lt_one (stepDen j))) (ih (j+1))

theorem ratioExact (j : Nat) (f : Int) :
    (ofInt (unitDen j) : α) * ratio (delta f) j = ofInt f := by
  unfold unitDen ratio delta zScale
  rw [ofInt_mul,mul4,← mul_assoc (ofInt logScale) (inv _), mul_inv _ (ne_zero_of_pos logScalePos),
      mul_inv _ (ne_zero_of_pos (lt_of_lt_of_le zero_lt_one (stepDen j))),one_mul,mul_one]

theorem clearDen (f : Int) (n j : Nat) :
    (ofInt (denominator n j) : α) * trunc (delta f) n j = ofInt (numerator f n j) := by
  induction n generalizing j with
  | zero => exact mul_one (ofInt 1)
  | succ n ih =>
    rw [trunc,numerator,mul_sub,mul_one,embedSub,ofInt_mul,denominator,ofInt_mul]
    rw [mul4,ratioExact,ih]

theorem lowerCheck {a f : Int} (h : a * denominator 5 0 ≤ 100 * numerator f 5 0) :
    (ofInt a : α) ≤ ofInt 100 * trunc (delta f) 5 0 := by
  have t := ofInt_le (α := α) h
  rw [ofInt_mul,ofInt_mul,← clearDen, mul_comm (ofInt a),swap_scale] at t
  exact le_of_mul_le_mul_left t (denPositive 5 0)

theorem upperCheck {b f : Int} (h : 100 * numerator f 4 0 ≤ b * denominator 4 0) :
    (ofInt 100 : α) * trunc (delta f) 4 0 ≤ ofInt b := by
  have t := ofInt_le (α := α) h
  rw [ofInt_mul,ofInt_mul,← clearDen, mul_comm (ofInt b),swap_scale] at t
  exact le_of_mul_le_mul_left t (denPositive 4 0)

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem deltaOrder {a b : Int} (h : (ofInt a : α) ≤ ofInt b) :
    (delta a : α) ≤ delta b := mul_le_mul_left h (le_of_lt zScalePos)

theorem deltaNonneg {a : Int} (h : (0 : α) ≤ ofInt a) : (0 : α) ≤ delta a :=
  mul_nonneg (le_of_lt zScalePos) h

theorem smallDelta {a : Int} (h : (0 : α) ≤ ofInt a) (k : (ofInt a : α) ≤ ofInt 600000000) :
    Small (delta a : α) := by
  refine ⟨deltaNonneg h,?_⟩
  apply le_trans (add_le_add (deltaOrder k) (deltaOrder k))
  have b : (ofInt (600000000 + 600000000) : α) ≤ ofInt logScale :=
    ofInt_le (by decide)
  have e := mul_le_mul_left b (le_of_lt zScalePos)
  rw [ofInt_add,mul_add, mul_comm zScale (ofInt logScale)] at e
  unfold zScale at e
  rw [mul_inv _ (ne_zero_of_pos logScalePos)] at e
  exact e

def Bound (α : Type) [OField α] (f : Int) (pair : Int × Int) : Prop :=
  (0 : α) < ofInt pair.1 ∧
  (ofInt pair.1 : α) ≤ ofInt 100 * trunc (delta f) 5 0 ∧
  (ofInt 100 : α) * trunc (delta f) 4 0 ≤ ofInt pair.2

theorem interval {l r f a b : Int} (hl : 0 ≤ l) (hr : r ≤ 600000000)
    (lf : (ofInt l : α) ≤ ofInt f) (fr : (ofInt f : α) ≤ ofInt r)
    (ha : 0 < a)
    (low : a * denominator 5 0 ≤ 100 * numerator r 5 0)
    (high : 100 * numerator l 4 0 ≤ b * denominator 4 0) : Bound α f (a,b) := by
  have p := le_trans (embedNonneg hl) lf
  have q := ofInt_le (α := α) hr
  have y := smallDelta p (le_trans fr q)
  have z := smallDelta (le_trans p fr) q
  have u := decreasing (deltaNonneg p) (deltaOrder fr) z 5 0
  have v := decreasing (deltaNonneg (embedNonneg hl)) (deltaOrder lf) y 4 0
  have m : (0 : α) ≤ ofInt 100 := embedNonneg (by decide)
  exact ⟨embedPos ha,le_trans (lowerCheck low) (mul_le_mul_left u m),
    le_trans (mul_le_mul_left v m) (upperCheck high)⟩

/-- Rational comparisons at the eight endpoints of four mass intervals. -/
theorem fourIntervals {f : Int} (h : (0 : α) ≤ ofInt f) (k : (ofInt f : α) ≤ ofInt 600000000) :
    Bound α f (band f) := by
  unfold band
  split
  · next t =>
      have a : (ofInt 0 : α) ≤ ofInt f := by rw [ofInt_zero]; exact h
      exact interval (by decide) (by decide) a (ofInt_le t) (by decide) (by decide) (by decide)
  · next t =>
      split
      · next u =>
          exact interval (by decide) (by decide) (reversed t) (ofInt_le u)
            (by decide) (by decide) (by decide)
      · next u =>
          split
          · next v =>
              exact interval (by decide) (by decide) (reversed u) (ofInt_le v)
                (by decide) (by decide) (by decide)
          · next v =>
              exact interval (by decide) (by decide) (reversed v) k
                (by decide) (by decide) (by decide)

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem hundredPos : (0 : α) < ofInt 100 := embedPos (by decide)

theorem clearHundred (a : Int) :
    (ofInt (10000*a*a) : α) = sq (ofInt 100) * sq (ofInt a) := by
  rw [ofInt_mul,ofInt_mul,mul_assoc]
  have h : (ofInt 10000 : α) = ofInt 100 * ofInt 100 := ofInt_mul 100 100
  rw [h]; rfl

theorem percentage {f : Int} {v : α} (b : Bound α f (band f)) (h : Small (delta f : α))
    (e : ExpNeg (delta f) v) :
    ofInt (band f).1 ≤ ofInt 100 * v ∧ ofInt 100 * v ≤ ofInt (band f).2 := by
  have t := degreeFive (limitBracket h e)
  exact ⟨le_trans b.2.1 (mul_le_mul_left t.1 (le_of_lt hundredPos)),
    le_trans (mul_le_mul_left t.2 (le_of_lt hundredPos)) b.2.2⟩

theorem forceComparison {p : FlightProblem} {lo hi : Int} {w : Pulse} {v : α}
    (b : (0 : α) < ofInt lo)
    (t : ofInt lo ≤ ofInt 100 * v ∧ ofInt 100 * v ≤ ofInt hi)
    (a : 10000*p.floor*p.floor ≤ isq lo * idot w.u w.u ∧
      isq hi * idot w.u w.u ≤ 10000*p.ceiling*p.ceiling) :
    0 < v ∧ sq (ofInt p.floor) ≤ sq v * normSq (vec w.u) ∧
    sq v * normSq (vec w.u) ≤ sq (ofInt p.ceiling) := by
  have r := lt_of_lt_of_le b t.1
  have pos : 0 < v := by
    cases le_or_gt v 0 with
    | inl z =>
      have q := mul_le_mul_left z (le_of_lt hundredPos)
      rw [mul_zero] at q
      exact False.elim (not_le_of_lt r q)
    | inr z => exact z
  have u := ofInt_le (α := α) a.1
  have l := ofInt_le (α := α) a.2
  rw [clearHundred,ofInt_mul,embedSq,embedDot] at u
  rw [ofInt_mul,embedSq,embedDot,clearHundred] at l
  have m := normSq_nonneg (vec w.u : Vec3 α)
  have f1 := mul_le_mul_right (sq_mono t.1 (le_of_lt b)) m
  have f2 := mul_le_mul_right (sq_mono t.2 (le_of_lt r)) m
  rw [sq_mul,mul_assoc] at f1 f2
  have p100 := mul_pos (hundredPos (α := α)) hundredPos
  exact ⟨pos,le_of_mul_le_mul_left (le_trans u f1) p100,
    le_of_mul_le_mul_left (le_trans f2 l) p100⟩

theorem unscaledForce {p : FlightProblem} {f : Int} {w : Pulse} {v : α}
    (b : Bound α f (band f)) (h : Small (delta f : α)) (e : ExpNeg (delta f) v)
    (a : ForceStep p f w) :
    0 < v ∧ sq (ofInt p.floor) ≤ sq v * normSq (vec w.u) ∧
    sq v * normSq (vec w.u) ≤ sq (ofInt p.ceiling) := by
  exact forceComparison b.1 (percentage b h e) a

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

def drop (c : CertPacket) (k : Nat) : α :=
  (mission c : Mission α).start.z - ((path c).x k).z

theorem dropEq (c : CertPacket) (k : Nat) :
    (drop c k : α) = delta (state c k).fuel := by
  change zScale * (ofInt c.problem.z0 - ofInt 0) -
    zScale * (ofInt c.problem.z0 - ofInt (state c k).fuel) = (zScale : α) * _
  rw [← mul_sub,diffCancel,ofInt_zero,sub_eq_add_neg,negZero,add_zero]

/-- Physical thrust is the commanded specific thrust multiplied by the
initial mass and the current ratio of remaining mass. -/
def PhysicalForce (c : CertPacket) (k : Nat) (m₀ v : α) : Prop :=
  let thrust := times (m₀*v) ((path c).j k).u
  let bounds := reference c.problem
  0 < m₀*v ∧ sq (m₀*bounds.low) ≤ normSq thrust ∧ normSq thrust ≤ sq (m₀*bounds.high)

theorem forceDimensions (m v : α) (w : Pulse) :
    normSq (times (m*v) (pulse w).u) =
      sq (m*uScale) * (sq v * normSq (vec w.u)) := by
  change normSq (times (m*v) (times uScale (vec w.u))) = _
  rw [norm_times,norm_times,sq_mul,sq_mul,mul4]

theorem limitDimensions (m : α) (a : Int) :
    sq (m * (uScale * ofInt a)) = sq (m*uScale) * sq (ofInt a) := by
  rw [← mul_assoc, sq_mul (m * _)]

theorem forceInUnits {c : CertPacket} {k : Nat} {m₀ v : α} (hm : 0 < m₀)
    (f : 0 < v ∧ sq (ofInt c.problem.floor) ≤ sq v * normSq (vec (c.control k).u) ∧
      sq v * normSq (vec (c.control k).u) ≤ sq (ofInt c.problem.ceiling)) :
    PhysicalForce c k m₀ v := by
  have q := sq_nonneg (m₀*uScale)
  change 0 < m₀*v ∧
    sq (m₀ * (uScale * ofInt c.problem.floor)) ≤
      normSq (times (m₀*v) (pulse (c.control k)).u) ∧
    normSq (times (m₀*v) (pulse (c.control k)).u) ≤
      sq (m₀ * (uScale * ofInt c.problem.ceiling))
  rw [forceDimensions,limitDimensions,limitDimensions]
  exact ⟨mul_pos hm f.1,mul_le_mul_left f.2.1 q,mul_le_mul_left f.2.2 q⟩

theorem forceSI {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32)
    {m₀ v : α} (hm : 0 < m₀) (e : ExpNeg (drop c k) v) : PhysicalForce c k m₀ v := by
  rw [dropEq] at e
  have a := h.massDomain (α := α) (Nat.le_of_lt hk)
  have f := unscaledForce (fourIntervals a.1 a.2) (smallDelta a.1 a.2) e
    (h.interval k hk).2.2.1
  exact forceInUnits hm f

theorem physicalMass {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32)
    (full : Complete α) :
    ∃ v : α, ExpNeg (drop c k) v ∧ (∀ t, ExpNeg (drop c k) t → t = v) ∧
      ∀ m₀, 0 < m₀ → PhysicalForce c k m₀ v := by
  have a := h.massDomain (α := α) (Nat.le_of_lt hk)
  have hdrop := smallDelta a.1 a.2
  rw [← dropEq c k] at hdrop
  obtain ⟨v,e,u⟩ := exponential full hdrop
  exact ⟨v,e,u,fun _ hm => forceSI h hk hm e⟩

end Mass

end GFold

/-! ## Fuel accounting and end-to-end soundness -/

namespace GFold

namespace Flight
open OField SOCP

variable {α : Type} [OField α]

/-- The gate supplies a feasible constant velocity costate. -/
def dual (c : CertPacket) : Certificate α :=
  constantCertificate (model c.problem) (times uScale (vec c.d))

theorem dualOK {c : CertPacket} (h : Checked c) :
    DualFeasible (mission c : Mission α) (dual c) :=
  constant_feasible (ne_zero_of_pos dtPos) (unit_rescale scalePos h.dualCone)

theorem thrustUnit : (ofInt scale : α) * uScale = 1 :=
  mul_inv _ (ne_zero_of_pos scalePos)

theorem pulseScale (w : Pulse) :
    (ofInt scale : α) * (pulse w).σ = ofInt w.sigma := by
  change ofInt scale * (uScale * ofInt w.sigma : α) = _
  rw [← mul_assoc,thrustUnit,one_mul]

theorem dotScale (d : Vec3 Int) (w : Pulse) :
    (ofInt scale : α) * dot (vec d) (pulse w).u = ofInt (idot d w.u) := by
  change ofInt scale * dot (vec d) (times uScale (vec w.u) : Vec3 α) = _
  rw [dot_times,← mul_assoc,thrustUnit,one_mul,embedDot]

theorem cumulative (c : CertPacket) (k : Nat) :
    (ofInt scale : α) * sum (fun i => ((path c).j i).σ) k = ofInt (state c k).fuel ∧
    (ofInt scale : α) * sum (fun i => dot (vec c.d) ((path c).j i).u) k =
      ofInt (state c k).dual := by
  induction k with
  | zero =>
    have e : (ofInt scale : α)*0 = ofInt 0 := (mul_zero _).trans ofInt_zero.symm
    exact ⟨e,e⟩
  | succ k ih =>
    constructor
    · change ofInt scale * (sum (fun i => ((path c : Trajectory α).j i).σ) k +
        (pulse (c.control k)).σ) = ofInt ((state c k).fuel + (c.control k).sigma)
      rw [mul_add,ih.1,pulseScale,ofInt_add]
    · change ofInt scale * (sum (fun i => dot (vec c.d) ((path c : Trajectory α).j i).u) k +
        dot (vec c.d) (pulse (c.control k)).u) =
        ofInt ((state c k).dual + idot c.d (c.control k).u)
      rw [mul_add,ih.2,dotScale,ofInt_add]

theorem primalValue (c : CertPacket) :
    sq (ofInt scale : α) * fuel (mission c) (path c) =
      ofInt (scale * (state c 32).fuel) := by
  have t : (ofInt scale : α) * fuel (mission c) (path c) = ofInt (state c 32).fuel :=
    (cumulative c 32).1
  unfold sq
  rw [mul_assoc,t,ofInt_mul]

theorem storedDual {c : CertPacket} (h : Checked c) :
    sq (ofInt scale : α) * dualValue (mission c) (dual c) = ofInt (state c 32).dual := by
  have a : (ofInt scale : α) * dualValue (mission c) (dual c) =
      sum (fun i => dot (vec c.d) ((path c).j i).u) 32 :=
    scaled_projection_dual (feasible h) (ne_zero_of_pos dtPos) scalePos h.dualCone
  unfold sq
  rw [mul_assoc,a]
  exact (cumulative c 32).2

end Flight

end GFold

namespace GFold

namespace Flight
open OField SOCP

variable {α : Type} [OField α]

theorem removeScale {s x y : α} (hs : 0 < s) (h : s*x < s*y) : x < y :=
  lt_iff.mpr ⟨le_of_mul_le_mul_left (le_of_lt h) hs,
    fun e => ne_of_lt h (congrArg (s * ·) e)⟩

/-- The gap is measured relative to a strictly positive lower bound. -/
def Within (p d : α) : Prop := 0 < d ∧ d ≤ p ∧ ofInt 10000 * (p-d) < d

theorem dualPositive {c : CertPacket} (h : Checked c) :
    (0 : α) < dualValue (mission c) (dual c) := by
  apply removeScale (show (0 : α) < sq (ofInt scale) from mul_pos scalePos scalePos)
  rw [mul_zero,storedDual h]
  exact embedPos h.finish.2.2.1

theorem gap {c : CertPacket} (pass : checkFlightGateInt c = true) :
    Within (fuel (mission c : Mission α) (path c)) (dualValue (mission c) (dual c)) := by
  have h := checks pass
  have e : Finish (state c 32) := certified (unpackAnd pass).2
  refine ⟨dualPositive h,weak_duality (feasible h) (dualOK h),?_⟩
  apply removeScale (show (0 : α) < sq (ofInt scale) from mul_pos scalePos scalePos)
  rw [swap_scale, mul_sub, primalValue,storedDual h,← embedSub,← ofInt_mul]
  exact ofInt_lt e.2.2.2.2

theorem oneUnit {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32) :
    let j := ((path c : Trajectory α).j k)
    sq (j.σ - uScale) < normSq j.u := by
  have t := mul_lt_mul_left (h.quantized hk)
    (mul_pos (uScalePos (α := α)) uScalePos)
  change sq uScale * sq (ofInt (c.control k).sigma - (1:α)) <
      sq uScale * normSq (vec (c.control k).u) at t
  rw [← sq_mul,mul_sub,mul_one,← norm_times] at t
  exact t

theorem fuelDrop (c : CertPacket) :
    (Mass.drop c 32 : α) = massCost (model c.problem) * fuel (mission c) (path c) := by
  have e : (ofInt scale : α) * fuel (mission c) (path c) = ofInt (state c 32).fuel :=
    (cumulative c 32).1
  rw [Mass.dropEq, Mass.delta,← e,← massRatio c.problem,← mul_assoc, mul_assoc _ uScale,
      mul_comm uScale,thrustUnit,mul_one]

/-- Equality of integer objectives proves optimality against every
admissible real-valued competing trajectory. -/
theorem exactMinimum {c : CertPacket} (h : Checked c)
    (e : scale * (state c 32).fuel = (state c 32).dual)
    (s : Trajectory α) (hs : Feasible (mission c) s) :
    fuel (mission c) (path c) ≤ fuel (mission c) s := by
  have a : fuel (mission c : Mission α) (path c) = dualValue (mission c) (dual c) := by
    apply mul_left_cancel (ne_zero_of_pos (show (0:α) < sq (ofInt scale) from mul_pos scalePos scalePos))
    rw [primalValue,storedDual h,e]
  rw [a]
  exact weak_duality hs (dualOK h)

end Flight

end GFold

namespace GFold

open OField Flight SOCP

/-- All conclusions refer to the trajectory reconstructed in SI units.
The finite-horizon problem uses a constant hold over each interval.
The force constraint uses the exponential mass at the left endpoint. -/
structure FlightGuarantee (α : Type) [OField α] (c : CertPacket) : Prop where
  setup : ParameterBounds (mission c : Mission α)
  primal : Feasible (mission c : Mission α) (path c)
  costate : DualFeasible (mission c : Mission α) (dual c)
  dry : ∀ k, k ≤ 32 → (mission c : Mission α).dry ≤ ((path c).x k).z
  glide : ∀ k, k ≤ 32 →
    let r := ((path c : Trajectory α).x k).r
    let m := (model c.problem : Model α)
    InCone2 (m.glideQ * r.x) (m.glideQ * r.y) (m.glideP * r.z)
  rounded : ∀ k, k < 32 →
    let j := ((path c : Trajectory α).j k)
    sq (j.σ - uScale) < normSq j.u
  physical : ∀ k, k < 32 → ∀ m₀ v : α, 0 < m₀ → Mass.ExpNeg (Mass.drop c k) v →
    Mass.PhysicalForce c k m₀ v
  uniqueMass : Mass.Complete α → ∀ k, k < 32 →
    ∃ v : α, Mass.ExpNeg (Mass.drop c k) v ∧ (∀ t, Mass.ExpNeg (Mass.drop c k) t → t = v) ∧
      ∀ m₀, 0 < m₀ → Mass.PhysicalForce c k m₀ v
  propellant : (Mass.drop c 32 : α) = massCost (model c.problem) * fuel (mission c) (path c)
  lower : ∀ t : Trajectory α, Feasible (mission c) t →
    dualValue (mission c) (dual c) ≤ fuel (mission c) t
  precision : Within (fuel (mission c : Mission α) (path c)) (dualValue (mission c) (dual c))
  accounting : sq (ofInt scale : α) * fuel (mission c) (path c) =
    ofInt (scale * (state c 32).fuel) ∧
    sq (ofInt scale : α) * dualValue (mission c) (dual c) = ofInt (state c 32).dual

/-- Acceptance implies feasibility, nonlinear force enclosure and a
relative primal-dual gap strictly below one part in ten thousand. -/
theorem flight_gate_soundness {α : Type} [OField α] {c : CertPacket}
    (pass : checkFlightGateInt c = true) : FlightGuarantee α c := by
  have h := checks pass
  exact ⟨parameters h, feasible h, dualOK h,
    fun _ hk => drySI h hk, fun _ hk => glideSI h hk, fun _ hk => oneUnit h hk,
    fun _ hk _ _ hm e => Mass.forceSI h hk hm e,
    fun full _ hk => Mass.physicalMass h hk full, fuelDrop c,
    fun _ f => weak_duality f (dualOK h), gap pass, primalValue c, storedDual h⟩

end GFold

namespace GFold

namespace Flight
open OField SOCP

variable {α : Type} [OField α]

def ExactLedger (c : CertPacket) : Prop :=
  scale * (state c 32).fuel = (state c 32).dual ∧ idot c.d c.d = isq scale

theorem unitDirection {c : CertPacket} (e : ExactLedger c) :
    normSq (times (uScale : α) (vec c.d)) = 1 := by
  have t := congrArg (ofInt (α := α)) e.2
  rw [embedDot,embedSq] at t
  rw [norm_times]
  change sq (uScale : α) * dot (vec c.d) (vec c.d) = 1
  rw [t,← sq_mul, mul_comm, thrustUnit,sq_one]

theorem minNonnegative {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32) :
    (0:α) ≤ minThrottle ((mission c).ref k) ((path c).x k).z := by
  have a := (parameters (α := α) h).lower k
  apply mul_nonneg (le_of_lt a)
  change 0 ≤ factor (reference c.problem) (point c.problem (state c k) : Point α).z
  rw [factorSI,ofInt_add]
  exact mul_nonneg (le_of_lt zScalePos)
    (add_nonneg (le_of_lt logScalePos) (h.fuelNonnegative (Nat.le_of_lt hk)))

theorem tightAt {c : CertPacket} (h : Checked c) (e : ExactLedger c) {k : Nat} (hk : k < 32) :
    let j := ((path c : Trajectory α).j k)
    let z := ((path c : Trajectory α).x k).z
    let r := (mission c : Mission α).ref k
    normSq j.u = sq j.σ ∧ sq (minThrottle r z) ≤ normSq j.u ∧
    normSq j.u ≤ sq (maxThrottle r z) := by
  have q : fuel (mission c : Mission α) (path c) = dualValue (mission c) (dual c) := by
    apply mul_left_cancel (ne_zero_of_pos (show (0:α) < sq (ofInt scale) from mul_pos scalePos scalePos))
    rw [primalValue,storedDual h,e.1]
  apply lossless_at_optimum (feasible h) (dualOK h) q (k := k) hk _ (minNonnegative h hk)
  change 0 < normSq (effective (model c.problem) (inactive α)
    (constantPoint (model c.problem) (times uScale (vec c.d))))
  rw [static_effective _ (ne_zero_of_pos dtPos),unitDirection e]
  exact zero_lt_one

end Flight

end GFold

/-! ## Computed certificates and exact optimality -/

namespace GFold

/-- A synthetic Earth-gravity test. The lateral coordinate starts at
350 m with a drift of -17.5 m/s. Vertical speed starts at -75 m/s. -/
def benchmarkProblem : FlightProblem :=
  ⟨⟨11200000000,0,48000000000⟩,⟨-70000000,0,-300000000⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def benchmarkPulse : Pulse := ⟨⟨437500,0,11685000⟩,11693188⟩

def benchmarkCert : CertPacket :=
  ⟨benchmarkProblem, fun _ => benchmarkPulse, ⟨37414,0,999299⟩⟩

def corruptedConeCert : CertPacket :=
  { benchmarkCert with control := fun k =>
      if k = 0 then { benchmarkPulse with sigma := 11693187 } else benchmarkPulse }

theorem benchmarkAccepted : checkFlightGateInt benchmarkCert = true := rfl

theorem badConeRejected : checkFlightGateInt corruptedConeCert = false := rfl

end GFold

namespace GFold

/-- A missing interval gives zero thrust, which fails the positive-slack test. -/
def readPulse : List Pulse → Nat → Pulse
  | [], _ => ⟨⟨0,0,0⟩,0⟩
  | p :: ps, k => match k with
    | 0 => p
    | j+1 => readPulse ps j

end GFold

namespace GFold

def crosswindProblem : FlightProblem :=
  ⟨⟨11200000000,0,48000000000⟩,⟨-70000000,4000000,-300000000⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def crosswindPulses : List Pulse :=
  [⟨⟨437550,-97724,11685754⟩,11694352⟩,
   ⟨⟨437524,-93033,11685615⟩,11694173⟩,
   ⟨⟨437519,-88353,11685498⟩,11694020⟩,
   ⟨⟨437502,-83651,11685369⟩,11693856⟩,
   ⟨⟨437511,-78952,11685226⟩,11693681⟩,
   ⟨⟨437506,-74254,11685113⟩,11693537⟩,
   ⟨⟨437493,-69575,11685032⟩,11693427⟩,
   ⟨⟨437499,-64884,11684903⟩,11693271⟩,
   ⟨⟨437499,-60189,11684844⟩,11693187⟩,
   ⟨⟨437481,-55496,11684773⟩,11693092⟩,
   ⟨⟨437480,-50806,11684763⟩,11693061⟩,
   ⟨⟨437480,-46114,11684690⟩,11692968⟩,
   ⟨⟨437480,-41427,11684629⟩,11692890⟩,
   ⟨⟨437480,-36730,11684619⟩,11692864⟩,
   ⟨⟨437480,-32050,11684607⟩,11692838⟩,
   ⟨⟨437480,-27346,11684605⟩,11692824⟩,
   ⟨⟨437486,-22654,11684586⟩,11692796⟩,
   ⟨⟨437486,-17962,11684582⟩,11692783⟩,
   ⟨⟨437494,-13287,11684592⟩,11692787⟩,
   ⟨⟨437498,-8599,11684628⟩,11692819⟩,
   ⟨⟨437500,-3884,11684685⟩,11692874⟩,
   ⟨⟨437498,823,11684734⟩,11692922⟩,
   ⟨⟨437498,5499,11684777⟩,11692966⟩,
   ⟨⟨437498,10191,11684839⟩,11693031⟩,
   ⟨⟨437498,14883,11684952⟩,11693149⟩,
   ⟨⟨437498,19591,11684996⟩,11693200⟩,
   ⟨⟨437499,24267,11685113⟩,11693326⟩,
   ⟨⟨437511,28959,11685227⟩,11693451⟩,
   ⟨⟨437500,33651,11685333⟩,11693569⟩,
   ⟨⟨437526,38344,11685526⟩,11693777⟩,
   ⟨⟨437527,43035,11685643⟩,11693911⟩,
   ⟨⟨437519,47727,11685747⟩,11694032⟩]

def crosswindCert : CertPacket :=
  ⟨crosswindProblem,readPulse crosswindPulses,⟨37414,-2137,999297⟩⟩

theorem crosswindAccepted : checkFlightGateInt crosswindCert = true := rfl

theorem crosswindTotals :
    (state crosswindCert 32).fuel = 374185434 ∧
    (state crosswindCert 32).dual = 374182639840000 := ⟨rfl,rfl⟩

end GFold

namespace GFold

def constrainedProblem : FlightProblem :=
  ⟨⟨11200000000,0,46400000000⟩,⟨-70000000,4000000,-300000000⟩,
   0,-600000000,9810000,4749600,11874000,1,1,966,1000⟩

def constrainedPulses : List Pulse :=
  [⟨⟨437379,-98424,11864965⟩,11873432⟩,
   ⟨⟨437470,-93623,11855680⟩,11864118⟩,
   ⟨⟨437468,-88797,11843886⟩,11852296⟩,
   ⟨⟨437483,-83990,11832068⟩,11840451⟩,
   ⟨⟨437495,-79183,11820242⟩,11828601⟩,
   ⟨⟨437497,-74390,11808453⟩,11816789⟩,
   ⟨⟨437501,-69597,11796656⟩,11804972⟩,
   ⟨⟨437511,-64822,11784885⟩,11793182⟩,
   ⟨⟨437511,-60059,11773109⟩,11781389⟩,
   ⟨⟨437527,-55288,11761311⟩,11769577⟩,
   ⟨⟨437527,-50551,11749558⟩,11757811⟩,
   ⟨⟨437521,-45816,11737758⟩,11745999⟩,
   ⟨⟨437533,-41080,11726004⟩,11734236⟩,
   ⟨⟨437530,-36360,11714233⟩,11722458⟩,
   ⟨⟨437527,-31656,11702511⟩,11710730⟩,
   ⟨⟨437530,-26952,11690750⟩,11698966⟩,
   ⟨⟨437528,-22264,11679004⟩,11687218⟩,
   ⟨⟨437542,-17576,11667247⟩,11675462⟩,
   ⟨⟨437530,-12904,11655522⟩,11663739⟩,
   ⟨⟨437528,-8248,11643781⟩,11652002⟩,
   ⟨⟨437513,-3592,11632050⟩,11640276⟩,
   ⟨⟨437526,1078,11620360⟩,11628594⟩,
   ⟨⟨437522,5708,11608627⟩,11616871⟩,
   ⟨⟨437505,10333,11596916⟩,11605171⟩,
   ⟨⟨437510,14945,11585226⟩,11593494⟩,
   ⟨⟨437494,19544,11573519⟩,11581802⟩,
   ⟨⟨437487,24156,11561807⟩,11570107⟩,
   ⟨⟨437478,28734,11550105⟩,11558423⟩,
   ⟨⟨437467,33328,11538450⟩,11546789⟩,
   ⟨⟨437464,37892,11526783⟩,11535144⟩,
   ⟨⟨437454,42454,11515087⟩,11523472⟩,
   ⟨⟨437442,47000,11503447⟩,11511858⟩]

def constrainedCert : CertPacket :=
  ⟨constrainedProblem,readPulse constrainedPulses,⟨37414,-2137,999297⟩⟩

theorem constrainedAccepted : checkFlightGateInt constrainedCert = true := rfl

theorem constrainedTotals :
    (state constrainedCert 32).fuel = 374185429 ∧
    (state constrainedCert 32).dual = 374182639840000 := ⟨rfl,rfl⟩

end GFold

namespace GFold

def varyingProblem : FlightProblem :=
  ⟨⟨11342214400,4952508000,52074019200⟩,⟨-69893120,-30518400,-298844160⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def varyingCommands : List Pulse :=
  [⟨⟨418728,182835,11193804⟩,11203125⟩,
   ⟨⟨419896,183345,11225028⟩,11234375⟩,
   ⟨⟨421064,183855,11256252⟩,11265625⟩,
   ⟨⟨422232,184365,11287476⟩,11296875⟩,
   ⟨⟨423400,184875,11318700⟩,11328125⟩,
   ⟨⟨424568,185385,11349924⟩,11359375⟩,
   ⟨⟨425736,185895,11381148⟩,11390625⟩,
   ⟨⟨426904,186405,11412372⟩,11421875⟩,
   ⟨⟨428072,186915,11443596⟩,11453125⟩,
   ⟨⟨429240,187425,11474820⟩,11484375⟩,
   ⟨⟨430408,187935,11506044⟩,11515625⟩,
   ⟨⟨431576,188445,11537268⟩,11546875⟩,
   ⟨⟨432744,188955,11568492⟩,11578125⟩,
   ⟨⟨433912,189465,11599716⟩,11609375⟩,
   ⟨⟨435080,189975,11630940⟩,11640625⟩,
   ⟨⟨436248,190485,11662164⟩,11671875⟩,
   ⟨⟨437416,190995,11693388⟩,11703125⟩,
   ⟨⟨438584,191505,11724612⟩,11734375⟩,
   ⟨⟨439752,192015,11755836⟩,11765625⟩,
   ⟨⟨440920,192525,11787060⟩,11796875⟩,
   ⟨⟨442088,193035,11818284⟩,11828125⟩,
   ⟨⟨443256,193545,11849508⟩,11859375⟩,
   ⟨⟨444424,194055,11880732⟩,11890625⟩,
   ⟨⟨445592,194565,11911956⟩,11921875⟩,
   ⟨⟨446760,195075,11943180⟩,11953125⟩,
   ⟨⟨447928,195585,11974404⟩,11984375⟩,
   ⟨⟨449096,196095,12005628⟩,12015625⟩,
   ⟨⟨450264,196605,12036852⟩,12046875⟩,
   ⟨⟨451432,197115,12068076⟩,12078125⟩,
   ⟨⟨452600,197625,12099300⟩,12109375⟩,
   ⟨⟨453768,198135,12130524⟩,12140625⟩,
   ⟨⟨454936,198645,12161748⟩,12171875⟩]

def varyingCert : CertPacket :=
  ⟨varyingProblem,readPulse varyingCommands,⟨37376,16320,999168⟩⟩

theorem varyingAccepted : checkFlightGateInt varyingCert = true := rfl

theorem varyingTotals :
    (state varyingCert 32).fuel = 374000000 ∧
    (state varyingCert 32).dual = 374000000000000 := ⟨rfl,rfl⟩

end GFold

namespace GFold

open Flight SOCP

/-- Two distinct 40-second diversions from a 350-metre horizontal offset
and 1500 metres altitude. A third, lower start activates a throttle limit.
All three packets use the same physical time and mass scales. -/
theorem starship_divert_32step_certified {α : Type} [OField α] :
    checkFlightGateInt benchmarkCert = true ∧
    checkFlightGateInt corruptedConeCert = false ∧
    FlightGuarantee α benchmarkCert ∧ FlightGuarantee α crosswindCert ∧
    FlightGuarantee α constrainedCert :=
  ⟨benchmarkAccepted,badConeRejected,flight_gate_soundness benchmarkAccepted,
   flight_gate_soundness crosswindAccepted,flight_gate_soundness constrainedAccepted⟩

theorem varyingLedger : ExactLedger varyingCert := ⟨rfl,rfl⟩

/-- In this nonconstant three-axis example the primal and dual objectives
agree exactly. Every thrust cone is tight and every annular bound holds. -/
theorem varying_exact_optimum {α : Type} [OField α] :
    FlightGuarantee α varyingCert ∧
    (∀ s : Trajectory α, Feasible (mission varyingCert) s →
      fuel (mission varyingCert) (path varyingCert) ≤ fuel (mission varyingCert) s) ∧
    (∀ k, k < 32 →
      let j := ((path varyingCert : Trajectory α).j k)
      let z := ((path varyingCert : Trajectory α).x k).z
      let r := (mission varyingCert : Mission α).ref k
      normSq j.u = sq j.σ ∧ sq (minThrottle r z) ≤ normSq j.u ∧
      normSq j.u ≤ sq (maxThrottle r z)) :=
  ⟨flight_gate_soundness varyingAccepted,exactMinimum (checks varyingAccepted) varyingLedger.1,
    fun _ hk => tightAt (checks varyingAccepted) varyingLedger hk⟩

end GFold

/-! ## Separating inequalities for infeasible data -/

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def need (p : FlightProblem) := 32 * p.floor

def used (t : Trajectory α) (n : Nat) := sum (fun k => (t.j k).σ) n

theorem sum_constant (x : α) (n : Nat) :
    sum (fun _ => x) n = ofInt (Int.ofNat n) * x := by
  induction n with
  | zero =>
    change 0 = ofInt 0 * x
    rw [ofInt_zero, zero_mul]
  | succ n ih =>
    change sum (fun _ => x) n + x = ofInt (Int.ofNat n + 1) * x
    rw [ih, ofInt_add, ofInt_one, add_mul, one_mul]

theorem sub_twice (x y z : α) : x - y - z = x - (y + z) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, add_assoc]

theorem mass_at {a : Mission α} {t : Trajectory α} (h : Feasible a t) {n : Nat} (hn : n ≤ a.n) :
    (t.x n).z = a.start.z - massCost a.model * used t n := by
  induction n with
  | zero =>
    rw [h.initial]
    change a.start.z = a.start.z - massCost a.model * 0
    rw [mul_zero, sub_zero]
  | succ n ih =>
    rw [h.dynamics n hn]
    change (t.x n).z - massCost a.model * (t.j n).σ =
      a.start.z - massCost a.model * (used t n + (t.j n).σ)
    rw [ih (Nat.le_of_succ_le hn), mul_add, sub_twice]

theorem used_nonneg {a : Mission α} {t : Trajectory α} (h : Feasible a t)
    {k : Nat} (hk : k ≤ a.n) : 0 ≤ used t k :=
  sum_nonneg (fun i hi => (h.intervals i (Nat.lt_of_lt_of_le hi hk)).thrust.1)

theorem used_le_fuel {a : Mission α} {t : Trajectory α} (h : Feasible a t)
    {k : Nat} (hk : k ≤ a.n) : used t k ≤ fuel a t := by
  have b : ∀ n, n ≤ a.n → k ≤ n → used t k ≤ used t n := by
    intro n
    induction n with
    | zero =>
      intro _ hn
      have u := Nat.eq_zero_of_le_zero hn
      rw [u]
      exact le_refl _
    | succ n ih =>
      intro hn u
      cases Nat.lt_or_eq_of_le u with
      | inl v =>
        exact le_trans (ih (Nat.le_of_succ_le hn) (Nat.le_of_lt_succ v))
          (le_add_of_nonneg_right (h.intervals n hn).thrust.1)
      | inr e =>
        rw [e]
        exact le_refl _
  exact b a.n (Nat.le_refl _) hk

theorem factor_at {c : CertPacket} {t : Trajectory α}
    (h : Feasible (mission c) t) {k : Nat} (hk : k ≤ 32) :
    factor (reference c.problem) (t.x k).z =
      1 + massCost (model c.problem) * used t k := by
  rw [mass_at h hk]
  change 1 + zScale * ofInt c.problem.z0 -
    ((point c.problem (launch c.problem)).z - massCost (model c.problem) * used t k) = _
  rw [launchZ, sub_reverse, exchange, add_sub_cancel]

theorem minimum_burn {c : CertPacket} {t : Trajectory α}
    (h : Feasible (mission c) t) (lo : 0 < c.problem.floor) :
    uScale * ofInt (need c.problem) ≤ fuel (mission c) t := by
  have a : ∀ k, k < 32 → uScale * ofInt c.problem.floor ≤ (t.j k).σ := by
    intro k hk
    have e := (h.intervals k hk).low
    change uScale * ofInt c.problem.floor * factor (reference c.problem) (t.x k).z ≤ _ at e
    rw [factor_at h (Nat.le_of_lt hk), mul_add, mul_one] at e
    have u := mul_nonneg (le_of_lt (massCostPos c.problem)) (used_nonneg h (Nat.le_of_lt hk))
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (le_of_lt (mul_pos uScalePos (embedPos lo))) u)) e
  have t0 := sum_mono (f := fun _ => uScale * ofInt c.problem.floor)
    (g := fun k => (t.j k).σ) a
  rw [sum_constant, swap_scale, ← ofInt_mul] at t0
  exact t0

theorem dry_limit {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t) :
    fuel (mission c) t ≤ uScale * ofInt (c.problem.z0 - c.problem.dry) := by
  have d := h.dry
  rw [mass_at h (Nat.le_refl _)] at d
  change zScale * ofInt c.problem.dry ≤ (point c.problem (launch c.problem)).z -
    massCost (model c.problem) * fuel (mission c) t at d
  rw [launchZ] at d
  have e := Mass.subReverse d (zScale * ofInt c.problem.z0)
  rw [sub_reverse, add_comm, add_sub_cancel, ← mul_sub, ← embedSub] at e
  apply le_of_mul_le_mul_left _ (massCostPos c.problem)
  rw [← mul_assoc, massRatio]
  exact e

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def available (p : FlightProblem) := p.z0 - p.dry

def top (p : FlightProblem) := 32 * p.ceiling * (logScale + available p)

/-- Either branch of the minimum is sufficient. The second branch allows
the outward integer ceiling of the affine-throttle upper bound. -/
def Cap (p : FlightProblem) (bound : Int) : Prop :=
  available p ≤ bound ∨ top p ≤ bound * logScale

theorem max_factor {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t)
    {k : Nat} (hk : k < 32) :
    factor (reference c.problem) (t.x k).z ≤ zScale * ofInt (logScale + available c.problem) := by
  rw [factor_at h (Nat.le_of_lt hk), ofInt_add, mul_add, logUnit]
  apply add_le_add_left
  have t := mul_le_mul_left (le_trans (used_le_fuel h (Nat.le_of_lt hk)) (dry_limit h))
    (le_of_lt (massCostPos c.problem))
  rw [← mul_assoc, massRatio] at t
  exact t

theorem ceiling_limit {c : CertPacket} {t : Trajectory α} {bound : Int}
    (h : Feasible (mission c) t) (hi : 0 ≤ c.problem.ceiling)
    (ht : top c.problem ≤ bound * logScale) :
    fuel (mission c) t ≤ uScale * ofInt bound := by
  let a := (uScale : α) * ofInt c.problem.ceiling
  let b := (zScale : α) * ofInt (logScale + available c.problem)
  have f : ∀ k, k < 32 → (t.j k).σ ≤ a * b := by
    intro k hk
    exact le_trans (h.intervals k hk).high (mul_le_mul_left (max_factor h hk)
      (mul_nonneg (le_of_lt uScalePos) (embedNonneg hi)))
  have e := sum_mono (f := fun k => (t.j k).σ) (g := fun _ => a * b) f
  rw [sum_constant, ← mul_assoc] at e
  unfold a at e
  rw [swap_scale (ofInt (Int.ofNat 32)) uScale, ← ofInt_mul] at e
  have z := scaleLinear (α := α) ht
  rw [logUnit, mul_one] at z
  exact le_trans e z

theorem fuel_limit {c : CertPacket} {t : Trajectory α} {bound : Int}
    (h : Feasible (mission c) t) (hi : 0 ≤ c.problem.ceiling) (hb : Cap c.problem bound) :
    fuel (mission c) t ≤ uScale * ofInt bound := by
  cases hb with
  | inl a => exact le_trans (dry_limit h) (mul_le_mul_left (ofInt_le a) (le_of_lt uScalePos))
  | inr b => exact ceiling_limit h hi b

/-- This witness excludes arbitrary field-valued controls over all 32 intervals. -/
theorem insufficient_burn {c : CertPacket} {bound : Int}
    (lo : 0 < c.problem.floor) (hi : 0 ≤ c.problem.ceiling)
    (hb : Cap c.problem bound) (gap : bound < need c.problem) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  intro t h
  have u := le_trans (minimum_burn h lo) (fuel_limit h hi hb)
  exact not_le_of_lt (mul_lt_mul_left (ofInt_lt gap) uScalePos) u

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

/-- Required impulse numerator prior to division by the velocity multiplier. -/
def total (p : FlightProblem) : Vec3 Int :=
  ⟨0 - p.v0.x, 0 - p.v0.y, 5 * 32 * p.gravity - p.v0.z⟩

def impulse (t : Trajectory α) (n : Nat) : Vec3 α :=
  ⟨sum (fun k => (t.j k).u.x) n, sum (fun k => (t.j k).u.y) n, sum (fun k => (t.j k).u.z) n⟩

theorem add_cone {u w : Vec3 α} {σ μ : α} (hu : InCone3 u σ) (hw : InCone3 w μ) :
    InCone3 (plus u w) (σ + μ) := by
  apply (lorentz3_iff _ _).mpr
  intro v t hv
  rw [add_mul, plus_dot, add4]
  exact add_nonneg (lorentz3 hu hv).2 (lorentz3 hw hv).2

theorem impulse_cone {a : Mission α} {t : Trajectory α} (h : Feasible a t)
    {n : Nat} (hn : n ≤ a.n) : InCone3 (impulse t n) (used t n) := by
  induction n with
  | zero =>
    change InCone3 (origin α) 0
    refine ⟨le_refl 0, ?_⟩
    rw [sq_zero, normSq, dot_origin]
    exact le_refl 0
  | succ n ih =>
    exact add_cone (ih (Nat.le_of_succ_le hn)) (h.intervals n hn).thrust

theorem axis_sum {v u : Nat → α} {τ g : α} {n : Nat}
    (h : ∀ k, k < n → v (k+1) = v k + τ * (u k - g)) :
    v n = v 0 + τ * (sum u n - sum (fun _ => g) n) := by
  induction n with
  | zero =>
    change v 0 = v 0 + τ * (0 - 0)
    rw [sub_self, mul_zero, add_zero]
  | succ n ih =>
    have e := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [h n (Nat.lt_succ_self n), e, add_assoc, ← mul_add, sum_differences]
    rfl

theorem impulse_eq {x y z : α} (h : 0 = x + (y - z)) : y = z - x := by
  rw [add_sub_assoc] at h
  have e := congrArg (fun a => a + z) h
  change 0 + z = x + y - z + z at e
  rw [zero_add, sub_add_cancel] at e
  rw [e, add_comm x, add_sub_cancel]

theorem axis_endpoint {v u : Nat → α} (v0 g : Int) (h0 : v 0 = vScale * ofInt v0)
    (hn : v 32 = 0)
    (h : ∀ k, k < 32 → v (k+1) = v k + dt * (u k - uScale * ofInt g)) :
    dt * sum u 32 = vScale * ofInt (5 * 32 * g - v0) := by
  have e := axis_sum h
  rw [hn, h0, sum_constant, mul_sub] at e
  rw [impulse_eq e, swap_scale (ofInt (Int.ofNat 32)) uScale, ← mul_assoc dt,
    velocityRatio, mul_assoc vScale, ← mul_assoc (ofInt 5), ← ofInt_mul, ← ofInt_mul, ← mul_sub, ← embedSub]
  rfl

theorem endpoint {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t) :
    times dt (impulse t 32) = times vScale (vec (total c.problem)) := by
  have p := h.initial
  have q : (t.x 32).v = origin α := h.velocity
  apply vecEq
  · apply axis_endpoint (v := fun k => (t.x k).v.x)
      (u := fun k => (t.j k).u.x) c.problem.v0.x 0
    · rw [p]; rfl
    · rw [q]; rfl
    · intro k hk
      rw [h.dynamics k hk, ofInt_zero, mul_zero, sub_zero]
      rfl
  · apply axis_endpoint (v := fun k => (t.x k).v.y)
      (u := fun k => (t.j k).u.y) c.problem.v0.y 0
    · rw [p]; rfl
    · rw [q]; rfl
    · intro k hk
      rw [h.dynamics k hk, ofInt_zero, mul_zero, sub_zero]
      rfl
  · apply axis_endpoint (v := fun k => (t.x k).v.z)
      (u := fun k => (t.j k).u.z) c.problem.v0.z c.problem.gravity
    · rw [p]; rfl
    · rw [q]; rfl
    · intro k hk
      rw [h.dynamics k hk]
      rfl

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def demand (p : FlightProblem) (r : Int) :=
  cond (decide (5 * need p < r)) r (5 * need p)

theorem scaleFive (x : Int) :
    (dt : α) * (uScale * ofInt x) = vScale * ofInt (5 * x) := by
  rw [← mul_assoc, velocityRatio, mul_assoc, ofInt_mul]

theorem norm_endpoint {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t) :
    InCone3 (times vScale (vec (total c.problem))) (dt * fuel (mission c) t) := by
  rw [← endpoint h]
  exact scaleCone3 (impulse_cone h (Nat.le_refl 32)) (le_of_lt dtPos)

theorem radius_bound {c : CertPacket} {t : Trajectory α} {r : Int}
    (h : Feasible (mission c) t) (hr : isq r ≤ idot (total c.problem) (total c.problem)) :
    vScale * ofInt r ≤ dt * fuel (mission c) t := by
  have b := norm_endpoint h
  have s := ofInt_le (α := α) hr
  rw [embedSq, embedDot] at s
  apply le_of_sq_le_sq b.1
  apply le_trans _ b.2
  rw [sq_mul, norm_times]
  exact mul_le_mul_left s (sq_nonneg _)

theorem demand_bound {c : CertPacket} {t : Trajectory α} {r : Int}
    (h : Feasible (mission c) t) (lo : 0 < c.problem.floor)
    (hr : isq r ≤ idot (total c.problem) (total c.problem)) :
    vScale * ofInt (demand c.problem r) ≤ dt * fuel (mission c) t := by
  unfold demand
  cases decide (5 * need c.problem < r) with
  | true => exact radius_bound h hr
  | false =>
    have e := mul_le_mul_left (minimum_burn h lo) (le_of_lt dtPos)
    rw [scaleFive] at e
    exact e

theorem tilt_limit {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t) :
    ofInt c.problem.tiltP * (dt * fuel (mission c) t) ≤
      ofInt c.problem.tiltQ * (vScale * ofInt (total c.problem).z) := by
  have z : dt * sum (fun k => (t.j k).u.z) 32 = vScale * ofInt (total c.problem).z :=
    congrArg Vec3.z (endpoint h)
  have e := sum_mono (n := 32)
    (f := fun k => ofInt c.problem.tiltP * (t.j k).σ)
    (g := fun k => ofInt c.problem.tiltQ * (t.j k).u.z)
    (fun k hk => (h.intervals k hk).tilt)
  rw [sum_scale, sum_scale] at e
  have d := mul_le_mul_left e (le_of_lt dtPos)
  rw [swap_scale dt (ofInt c.problem.tiltP), swap_scale dt (ofInt c.problem.tiltQ), z] at d
  exact d

/-- The lower radius may be the floor of the Euclidean length. One integer
square comparison suffices. No rounding assumption is made about the controls. -/
theorem incompatible_tilt {c : CertPacket} {r : Int}
    (lo : 0 < c.problem.floor) (tilt : 0 < c.problem.tiltP)
    (hr : isq r ≤ idot (total c.problem) (total c.problem))
    (gap : c.problem.tiltQ * (total c.problem).z < c.problem.tiltP * demand c.problem r) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  intro t h
  have e := le_trans
    (mul_le_mul_left (demand_bound h lo hr) (le_of_lt (embedPos tilt))) (tilt_limit h)
  rw [swap_scale (ofInt c.problem.tiltP), swap_scale (ofInt c.problem.tiltQ),
    ← ofInt_mul, ← ofInt_mul] at e
  exact not_le_of_lt (mul_lt_mul_left (ofInt_lt gap) vScalePos) e

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def shortFuel : FlightProblem := { benchmarkProblem with dry := -200000000 }

def lateralGust : FlightProblem :=
  { benchmarkProblem with v0 := ⟨-70000000, 800000000, -300000000⟩ }

/-- The minimum affine-throttle burn exceeds the entire reserve. -/
theorem short_fuel_impossible {c : CertPacket} (e : c.problem = shortFuel) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  apply insufficient_burn (bound := 200000000)
  · rw [e]; decide
  · rw [e]; decide
  · rw [e]; exact Or.inl (by decide)
  · rw [e]; decide

/-- A 200 m/s lateral perturbation violates the integrated tilt condition. -/
theorem gust_impossible {c : CertPacket} (e : c.problem = lateralGust) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  apply incompatible_tilt (r := 2034773736)
  · rw [e]; decide
  · rw [e]; decide
  · rw [e]; decide
  · rw [e]; decide

theorem burn_report : need shortFuel = 256000000 ∧ available shortFuel = 200000000 :=
  ⟨rfl, rfl⟩

theorem gust_report :
    let a := total lateralGust
    isq 2034773736 ≤ idot a a ∧ idot a a < isq 2034773737 ∧
    lateralGust.tiltP * demand lateralGust 2034773736 = 1965591428976 ∧
    lateralGust.tiltQ * a.z = 1869600000000 :=
  ⟨by decide, by decide, rfl, rfl⟩

end GFold.Separation

/-! ## Reference objective values -/

namespace GFold

/-- Exact ledger entries in the integer representation used on the wire. -/
theorem referenceTotals :
    (state benchmarkCert 32).fuel = 374182016 ∧
    (state benchmarkCert 32).dual = 374181678080000 := ⟨rfl,rfl⟩

end GFold

/-! ## Separation by glide, total impulse and centered moment -/

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

/-- This is the integer form of a ceiling length strictly above the bound. -/
def Exceeds (n b : Int) : Prop := b < 0 ∨ isq b < n

theorem excludes_upper {n b : Int} {t : α} (hp : 0 < t)
    (h : 0 ≤ t * ofInt b) (e : sq t * ofInt n ≤ sq (t * ofInt b))
    (hx : Exceeds n b) : False := by
  cases hx with
  | inl a =>
    have u := mul_lt_mul_left (ofInt_lt (α := α) a) hp
    rw [ofInt_zero, mul_zero] at u
    exact not_le_of_lt u h
  | inr a =>
    have u := mul_lt_mul_left (ofInt_lt (α := α) a) (mul_pos hp hp)
    rw [embedSq] at u
    rw [sq_mul] at e
    exact not_le_of_lt u e

def glideNorm (p : FlightProblem) :=
  isq (p.glideQ * p.r0.x) + isq (p.glideQ * p.r0.y)

theorem initial_abort {c : CertPacket}
    (hx : Exceeds (glideNorm c.problem) (c.problem.glideP * c.problem.r0.z)) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  intro t h
  have g := (h.intervals 0 (show (0 : Nat) < 32 from by decide)).glide
  rw [h.initial] at g
  change InCone2 (ofInt c.problem.glideQ * (rScale * ofInt c.problem.r0.x))
    (ofInt c.problem.glideQ * (rScale * ofInt c.problem.r0.y))
    (ofInt c.problem.glideP * (rScale * ofInt c.problem.r0.z) : α) at g
  rw [swap_scale (ofInt c.problem.glideQ), swap_scale (ofInt c.problem.glideQ),
    swap_scale (ofInt c.problem.glideP), ← ofInt_mul, ← ofInt_mul, ← ofInt_mul] at g
  apply excludes_upper rScalePos g.1 _ hx
  unfold glideNorm
  rw [ofInt_add, embedSq, embedSq, mul_add, ← sq_mul, ← sq_mul]
  exact g.2

theorem excludes_cone {w : Vec3 Int} {b : Int} {t z : α} (ht : 0 < t)
    (hc : InCone3 (times t (vec w)) z) (hz : z ≤ t * ofInt b)
    (hx : Exceeds (idot w w) b) : False := by
  apply excludes_upper ht (le_trans hc.1 hz) _ hx
  rw [embedDot]
  change sq t * normSq (vec w) ≤ _
  rw [← norm_times]
  exact le_trans hc.2 (sq_mono hz hc.1)

theorem impulse_abort {c : CertPacket} {bound : Int} (hi : 0 ≤ c.problem.ceiling)
    (hb : Cap c.problem bound)
    (hx : Exceeds (idot (total c.problem) (total c.problem)) (5 * bound)) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  intro t h
  have e := mul_le_mul_left (fuel_limit h hi hb) (le_of_lt dtPos)
  rw [scaleFive] at e
  exact excludes_cone vScalePos (norm_endpoint h) e hx

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def lag (k : Nat) : Int := 16 - Int.ofNat k

def lever (k : Nat) : α := dt * ofInt (lag k)

/-- The centered coefficient is 2 k - 31 for k from 0 to 31. -/
def weight (k : Nat) := -(1 + (lag (k+1) + lag (k+1)))

theorem lever_step (k : Nat) : (dt : α) + lever (k+1) = lever k := by
  change dt + dt * ofInt (16 - (Int.ofNat k + 1)) = (lever k : α)
  rw [embedSub, ofInt_add, ofInt_one, ← sub_twice, mul_sub dt _ 1, mul_one,
    add_comm, sub_add_cancel, ← embedSub]
  rfl

theorem twice_half (x : α) : halfSquare x + halfSquare x = sq x := by
  have p := lt_of_lt_of_le (zero_lt_one (α := α)) (le_add_of_nonneg_right zero_le_one)
  have e := (mul_comm _ _).trans (mul_inv _ (ne_zero_of_pos p))
  have b := congrArg (fun y => sq x * y) e
  change sq x * (inv (1 + 1) * (1 + 1)) = sq x * 1 at b
  rw [← mul_assoc, mul_add, mul_one, mul_one] at b
  exact b

theorem lever_weight (k : Nat) :
    halfSquare (dt : α) + lever (k+1) * dt = -(halfSquare dt * ofInt (weight k)) := by
  unfold weight lever
  rw [ofInt_neg, ofInt_add, ofInt_add, ofInt_one, mul_neg, neg_neg, mul_comm _ dt,
    ← mul_assoc dt dt]
  change halfSquare (dt : α) + sq dt * ofInt (lag (k+1)) = _
  rw [← twice_half, add_mul, mul_add, mul_one, mul_add]

def weightTotal : Nat → Int
  | 0 => 0
  | n+1 => weightTotal n + weight n

theorem weight_sum (n : Nat) :
    sum (fun k => ofInt (weight k) : Nat → α) n = ofInt (weightTotal n) := by
  induction n with
  | zero => exact ofInt_zero.symm
  | succ n ih =>
    change sum _ n + ofInt (weight n) = (ofInt (weightTotal n + weight n) : α)
    rw [ih, ofInt_add]

theorem centered : sum (fun k => ofInt (weight k) : Nat → α) 32 = 0 := by
  rw [weight_sum]
  exact ofInt_zero

def boundedWeights : Nat → Bool
  | 0 => true
  | n+1 => boundedWeights n && decide (isq (weight n) ≤ isq 31)

theorem weight_check {n : Nat} (h : boundedWeights n = true) :
    ∀ k, k < n → isq (weight k) ≤ isq 31 := by
  induction n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    have e := unpackAnd h
    intro k hk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl t => exact ih e.1 k t
    | inr t =>
      subst k
      exact certified e.2

theorem weight_bound {k : Nat} (hk : k < 32) :
    sq (ofInt (weight k) : α) ≤ sq (ofInt 31) := by
  have e := ofInt_le (α := α) (weight_check rfl k hk)
  rw [embedSq, embedSq] at e
  exact e

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem moment_step (r v a : α) (k : Nat) :
    r + dt * v + halfSquare dt * a + lever (k+1) * (v + dt * a) =
      r + lever k * v - halfSquare dt * (ofInt (weight k) * a) := by
  rw [mul_add (lever (k+1)), add4 (r + _), add_assoc r, ← add_mul, lever_step,
    ← mul_assoc (lever (k+1)), ← add_mul, lever_weight, neg_mul, mul_assoc]
  rfl

theorem moment_sum {x v u : Nat → α} {g : α} {n : Nat}
    (hx : ∀ k, k < n → x (k+1) = x k + dt * v k + halfSquare dt * (u k - g))
    (hv : ∀ k, k < n → v (k+1) = v k + dt * (u k - g)) :
    x n + lever n * v n = x 0 + lever 0 * v 0 -
      halfSquare dt * sum (fun k => ofInt (weight k) * (u k - g)) n := by
  induction n with
  | zero =>
    change x 0 + lever 0 * v 0 = x 0 + lever 0 * v 0 - halfSquare dt * 0
    rw [mul_zero, sub_zero]
  | succ n ih =>
    have e := ih (fun k hk => hx k (Nat.lt_succ_of_lt hk))
      (fun k hk => hv k (Nat.lt_succ_of_lt hk))
    rw [hx n (Nat.lt_succ_self n), hv n (Nat.lt_succ_self n), moment_step, e, sub_twice, ← mul_add]
    rfl

theorem centered_force (u : Nat → α) (g : α) :
    sum (fun k => ofInt (weight k) * (u k - g)) 32 =
    sum (fun k => ofInt (weight k) * u k) 32 := by
  have t := sum_of_differences (f := fun k => ofInt (weight k) * (u k - g))
    (g := fun k => ofInt (weight k) * u k) (h := fun k => g * ofInt (weight k))
    (fun k => by rw [mul_sub, mul_comm g]) 32
  rw [sum_scale, centered, mul_zero, sub_zero] at t
  exact t

theorem lever_initial (v : Int) :
    lever 0 * ((vScale : α) * ofInt v) = rScale * ofInt (160 * v) := by
  unfold lever
  rw [mul_assoc, swap_scale (ofInt (lag 0)), ← mul_assoc dt, driftRatio, mul_assoc rScale,
    ← mul_assoc (ofInt 10), ← ofInt_mul, ← ofInt_mul]
  rfl

theorem moment_axis {x v u : Nat → α} (r0 v0 : Int) (g : α) (hr : x 0 = rScale * ofInt r0)
    (hv : v 0 = vScale * ofInt v0) (hn : x 32 = 0) (hm : v 32 = 0)
    (hp : ∀ k, k < 32 → x (k+1) = x k + dt * v k + halfSquare dt * (u k - g))
    (hw : ∀ k, k < 32 → v (k+1) = v k + dt * (u k - g)) :
    halfSquare dt * sum (fun k => ofInt (weight k) * u k) 32 = rScale * ofInt (r0 + 160 * v0) := by
  have e := moment_sum hp hw
  rw [hn, hm, mul_zero, zero_add, hr, hv, lever_initial, ← mul_add, ← ofInt_add, centered_force] at e
  have z := congrArg (fun y => y + halfSquare dt * sum (fun k => ofInt (weight k) * u k) 32) e
  change 0 + _ = _ - _ + _ at z
  rw [zero_add, sub_add_cancel] at z
  exact z

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def moment (p : FlightProblem) : Vec3 Int :=
  ⟨p.r0.x + 160 * p.v0.x, p.r0.y + 160 * p.v0.y, p.r0.z + 160 * p.v0.z⟩

def weighted (t : Trajectory α) (n : Nat) : Vec3 α :=
  ⟨sum (fun k => ofInt (weight k) * (t.j k).u.x) n,
   sum (fun k => ofInt (weight k) * (t.j k).u.y) n,
   sum (fun k => ofInt (weight k) * (t.j k).u.z) n⟩

theorem signed_cone {w b σ : α} {u : Vec3 α} (hu : InCone3 u σ)
    (hb : 0 ≤ b) (hw : sq w ≤ sq b) : InCone3 (times w u) (b * σ) := by
  refine ⟨mul_nonneg hb hu.1, ?_⟩
  rw [norm_times, sq_mul]
  exact mul_le_mul hw hu.2 (normSq_nonneg _) (sq_nonneg _)

theorem weighted_cone {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t)
    {n : Nat} (hn : n ≤ 32) : InCone3 (weighted t n) (ofInt 31 * used t n) := by
  induction n with
  | zero =>
    change InCone3 (origin α) (ofInt 31 * 0)
    rw [mul_zero]
    exact impulse_cone h (Nat.zero_le _)
  | succ n ih =>
    change InCone3 (plus (weighted t n) (times (ofInt (weight n)) (t.j n).u))
      (ofInt 31 * (used t n + (t.j n).σ))
    rw [mul_add]
    exact add_cone (ih (Nat.le_of_succ_le hn))
      (signed_cone (h.intervals n hn).thrust (embedNonneg (by decide)) (weight_bound hn))

theorem moment_endpoint {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t) :
    times (halfSquare dt) (weighted t 32) = times rScale (vec (moment c.problem)) := by
  have p := h.initial
  have r : (t.x 32).r = origin α := h.position
  have v : (t.x 32).v = origin α := h.velocity
  apply vecEq
  · apply moment_axis (x := fun k => (t.x k).r.x) (v := fun k => (t.x k).v.x)
      (u := fun k => (t.j k).u.x) c.problem.r0.x c.problem.v0.x 0
    · rw [p]; rfl
    · rw [p]; rfl
    · rw [r]; rfl
    · rw [v]; rfl
    · intro k hk; rw [h.dynamics k hk, sub_zero]; rfl
    · intro k hk; rw [h.dynamics k hk, sub_zero]; rfl
  · apply moment_axis (x := fun k => (t.x k).r.y) (v := fun k => (t.x k).v.y)
      (u := fun k => (t.j k).u.y) c.problem.r0.y c.problem.v0.y 0
    · rw [p]; rfl
    · rw [p]; rfl
    · rw [r]; rfl
    · rw [v]; rfl
    · intro k hk; rw [h.dynamics k hk, sub_zero]; rfl
    · intro k hk; rw [h.dynamics k hk, sub_zero]; rfl
  · apply moment_axis (x := fun k => (t.x k).r.z) (v := fun k => (t.x k).v.z)
      (u := fun k => (t.j k).u.z) c.problem.r0.z c.problem.v0.z (model c.problem).gravity
    · rw [p]; rfl
    · rw [p]; rfl
    · rw [r]; rfl
    · rw [v]; rfl
    · intro k hk; rw [h.dynamics k hk]; rfl
    · intro k hk; rw [h.dynamics k hk]; rfl

theorem half_nonneg : (0 : α) ≤ halfSquare dt := by
  rw [halfRatio]
  exact mul_nonneg (embedNonneg (by decide)) (le_of_lt (Mass.recipPos (embedPos (by decide))))

theorem moment_abort {c : CertPacket} {bound : Int} (hi : 0 ≤ c.problem.ceiling)
    (hb : Cap c.problem bound)
    (hx : Exceeds (idot (moment c.problem) (moment c.problem)) (25 * 31 * bound)) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  intro t h
  have u := scaleCone3 (weighted_cone h (Nat.le_refl 32)) half_nonneg
  rw [moment_endpoint h] at u
  have y := mul_le_mul_left (fuel_limit h hi hb)
    (embedNonneg (α := α) (show (0 : Int) ≤ 31 from by decide))
  have e := mul_le_mul_left y half_nonneg
  rw [swap_scale (ofInt 31) uScale, ← mul_assoc (halfSquare dt) uScale, forceRatio,
    mul_assoc rScale, ← mul_assoc (ofInt 25), ← ofInt_mul, ← ofInt_mul] at e
  exact excludes_cone rScalePos u e hx

end GFold.Separation

namespace GFold.Separation

open OField

variable {α : Type} [OField α]

open SOCP Flight

def initialOffset : FlightProblem :=
  { benchmarkProblem with r0 := ⟨64000000000, 0, 48000000000⟩ }

def lateralImpulse : FlightProblem :=
  { benchmarkProblem with v0 := ⟨-70000000, 2400000000, -300000000⟩ }

def highAltitude : FlightProblem :=
  { benchmarkProblem with r0 := ⟨11200000000, 0, 640000000000⟩ }

theorem initial_impossible {c : CertPacket} (e : c.problem = initialOffset) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  apply initial_abort
  rw [e]
  exact Or.inr (by decide)

theorem impulse_impossible {c : CertPacket} (e : c.problem = lateralImpulse) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  apply impulse_abort (bound := 600000000)
  · rw [e]; decide
  · rw [e]; exact Or.inl (by decide)
  · rw [e]; exact Or.inr (by decide)

theorem moment_impossible {c : CertPacket} (e : c.problem = highAltitude) :
    ∀ t : Trajectory α, ¬ Feasible (mission c) t := by
  apply moment_abort (bound := 600000000)
  · rw [e]; decide
  · rw [e]; exact Or.inl (by decide)
  · rw [e]; exact Or.inr (by decide)

abbrev CeilReport (n length bound : Int) :=
  isq (length - 1) < n ∧ n ≤ isq length ∧ bound < length

theorem initial_report :
    CeilReport (glideNorm initialOffset) 64000000000 48000000000 ∧
    initialOffset.glideP * initialOffset.r0.z = 48000000000 := by decide

theorem impulse_report :
    let a := total lateralImpulse
    CeilReport (idot a a) 3043074788 3000000000 ∧
    5 * available lateralImpulse = 3000000000 := by decide

theorem moment_report :
    let a := moment highAltitude
    CeilReport (idot a a) 592000000000 465000000000 ∧
    25 * 31 * available highAltitude = 465000000000 := by decide

end GFold.Separation

/-! ## Integer reconstruction with a prescribed sum and moment -/

namespace GFold.Bounded

theorem cancelLE {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem cancelLeft {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c, Nat.add_comm c] at h
  exact cancelLE h

theorem cancelEq {a b c : Nat} (h : a + c = b + c) : a = b :=
  Nat.le_antisymm (cancelLE (Nat.le_of_eq h)) (cancelLE (Nat.le_of_eq h.symm))

theorem restore {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

theorem sub_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.sub_le_sub_right h b)
    (Nat.le_of_eq (Nat.sub_self b)))

theorem sub_le {a b c : Nat} (h : a ≤ c + b) : a - b ≤ c := by
  cases Nat.le_total b a with
  | inl t =>
    apply cancelLE (c := b)
    rw [restore t]
    exact h
  | inr t =>
    rw [sub_of_le t]
    exact Nat.zero_le _

theorem le_sum {a b c : Nat} (h : a - b ≤ c) : a ≤ c + b := by
  cases Nat.le_total b a with
  | inl t =>
    have e := Nat.add_le_add_right h b
    rw [restore t] at e
    exact e
  | inr t => exact Nat.le_trans t (Nat.le_add_left _ _)

theorem sub_sum (a b : Nat) : a + b - b = a := by
  apply cancelEq (c := b)
  exact restore (Nat.le_add_left _ _)

theorem cut {a b c : Nat} (h : b ≤ a) (e : a ≤ b + c) : a - b ≤ c := by
  apply cancelLE (c := b)
  rw [restore h, Nat.add_comm c]
  exact e

def smaller (a b : Nat) := cond (decide (a ≤ b)) a b

theorem smaller_bounds (a b : Nat) :
    smaller a b ≤ a ∧ smaller a b ≤ b ∧ (∀ t, t ≤ a → t ≤ b → t ≤ smaller a b) := by
  unfold smaller
  cases e : decide (a ≤ b) with
  | true => exact ⟨Nat.le_refl _, of_decide_eq_true e, fun _ h _ => h⟩
  | false => exact ⟨Nat.le_of_not_le (of_decide_eq_false e), Nat.le_refl _, fun _ _ h => h⟩

theorem smaller_mono {a b c : Nat} (h : a ≤ b) : smaller a c ≤ smaller b c :=
  (smaller_bounds b c).2.2 _ (Nat.le_trans (smaller_bounds a c).1 h)
    (smaller_bounds a c).2.1

theorem smaller_eq {a b : Nat} (h : a ≤ b) : smaller a b = a := by
  have t := smaller_bounds a b
  exact Nat.le_antisymm t.1 (t.2.2 a (Nat.le_refl a) h)

end GFold.Bounded

namespace GFold.Bounded

/-- Left packing leaves only the excess over the first slot in the suffix. -/
def least (h : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | n+1 => fun t => (t - h) + least h n (t - h)

/-- Right packing leaves as much mass as possible in the suffix. -/
def greatest (h : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | n+1 => fun t => smaller t (n * h) + greatest h n (smaller t (n * h))

def Allowed (n h t m : Nat) : Prop :=
  t ≤ n * h ∧ least h n t ≤ m ∧ m ≤ greatest h n t

theorem least_mono (h n : Nat) {a b : Nat} (e : a ≤ b) : least h n a ≤ least h n b := by
  induction n generalizing a b with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have t := Nat.sub_le_sub_right e h
    exact Nat.add_le_add t (ih t)

theorem greatest_mono (h n : Nat) {a b : Nat} (e : a ≤ b) : greatest h n a ≤ greatest h n b := by
  induction n generalizing a b with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have t := smaller_mono (c := n * h) e
    exact Nat.add_le_add t (ih t)

theorem suffix_range {n t h : Nat} (e : t ≤ (n + 1) * h) : t - h ≤ smaller t (n * h) := by
  rw [Nat.succ_mul] at e
  exact (smaller_bounds t _).2.2 _ (Nat.sub_le _ _) (sub_le e)

theorem ordered {n t h : Nat} (e : t ≤ n * h) : least h n t ≤ greatest h n t := by
  induction n generalizing t with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have d := suffix_range e
    exact Nat.add_le_add d
      (Nat.le_trans (least_mono h n d) (ih (smaller_bounds t (n * h)).2.1))

/-- The end of one suffix interval and the beginning of the next touch
or overlap on the integer lattice. This argument also covers capacity one. -/
theorem adjacent {n t h : Nat} (e : t < n * h) :
    least h n (t + 1) ≤ greatest h n t := by
  cases n with
  | zero =>
    rw [Nat.zero_mul] at e
    exact False.elim (Nat.not_lt_zero _ e)
  | succ n =>
    have p : 1 ≤ h := by
      cases h with
      | zero => exact False.elim (Nat.not_lt_zero _ e)
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have d : t + 1 - h ≤ smaller t (n * h) :=
      (smaller_bounds t _).2.2 _ (sub_le (Nat.add_le_add_left p t))
        (Nat.le_trans (suffix_range (n := n) (t := t+1) (h := h) e)
          (smaller_bounds _ _).2.1)
    exact Nat.add_le_add d
      (Nat.le_trans (least_mono h n d) (ordered (smaller_bounds t (n * h)).2.1))

end GFold.Bounded

namespace GFold.Bounded

theorem shuffle (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b, Nat.add_comm b c, Nat.add_assoc c, ← Nat.add_assoc]

theorem twice_le {a b : Nat} (h : a + a ≤ b + b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl t => exact t
  | inr t => exact cancelLE (Nat.le_trans h (Nat.add_le_add_left t b))

theorem twice_lt {a b : Nat} (h : a + a < b + b) : a < b :=
  Nat.lt_of_not_le (fun t => Nat.not_le_of_lt h (Nat.add_le_add t t))

def halfUp : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => halfUp n + 1

theorem halfUp_bound : ∀ n, n ≤ halfUp n + halfUp n ∧ halfUp n + halfUp n ≤ n+1
  | 0 => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | 1 => ⟨Nat.le_succ _, Nat.le_refl _⟩
  | n+2 => by
    have e := halfUp_bound n
    change n+2 ≤ halfUp n + 1 + (halfUp n + 1) ∧ halfUp n + 1 + (halfUp n + 1) ≤ n+2+1
    rw [shuffle]
    exact ⟨Nat.add_le_add_right e.1 2, Nat.add_le_add_right e.2 2⟩

/-- This is the upper midpoint, or the integer part of (l + u + 1) / 2. -/
def midpoint (l u : Nat) := halfUp (l + u)

theorem midpoint_inside {l u : Nat} (h : l < u) : l < midpoint l u ∧ midpoint l u ≤ u := by
  have b := halfUp_bound (l + u)
  have e : l + u + 1 ≤ u + u := by
    rw [Nat.add_comm l, Nat.add_assoc]
    exact Nat.add_le_add_left h u
  exact ⟨twice_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h l) b.1),
    twice_le (Nat.le_trans b.2 e)⟩

theorem midpoint_split {l u d : Nat} (e : u < l + (d + d)) :
    midpoint l u ≤ l + d ∧ u < midpoint l u + d := by
  have m := halfUp_bound (l + u)
  constructor
  · apply twice_le
    rw [shuffle, Nat.add_assoc]
    exact Nat.le_trans m.2 (Nat.add_le_add_left e l)
  · apply twice_lt
    rw [shuffle]
    have b := Nat.add_lt_add_right e u
    rw [Nat.add_assoc, Nat.add_comm (d + d), ← Nat.add_assoc] at b
    exact Nat.lt_of_lt_of_le b (Nat.add_le_add_right m.1 _)

theorem double_power (k : Nat) : 2 ^ (k+1) = 2^k + 2^k := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]

theorem enough_steps (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ t ih =>
    rw [double_power]
    exact Nat.le_trans (Nat.succ_le_succ ih)
      (Nat.add_le_add_left (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le t)) ih) _)

end GFold.Bounded

namespace GFold.Bounded

structure GreatestIndex (f : Nat → Nat) (m l u s : Nat) : Prop where
  lower : l ≤ s
  upper : s ≤ u
  feasible : f s ≤ m
  largest : ∀ i, i ≤ u → f i ≤ m → i ≤ s

/-- Bisection with an explicit round budget. -/
def search (f : Nat → Nat) (m : Nat) : Nat → Nat → Nat → Nat
  | 0 => fun l _ => l
  | k+1 => fun l u =>
      let b := midpoint l u
      cond (decide (l < u))
        (cond (decide (f b ≤ m)) (search f m k b u) (search f m k l (b - 1))) l

theorem search_correct {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j)
    {m k l u : Nat} (hl : f l ≤ m) (hu : l ≤ u) (hw : u < l + 2^k) :
    GreatestIndex f m l u (search f m k l u) := by
  induction k generalizing l u with
  | zero =>
    have e : u ≤ l := Nat.le_of_lt_succ hw
    exact ⟨Nat.le_refl _, hu, hl, fun _ h _ => Nat.le_trans h e⟩
  | succ k ih =>
    rw [double_power] at hw
    have d := midpoint_split hw
    change GreatestIndex f m l u (cond (decide (l < u))
      (cond (decide (f (midpoint l u) ≤ m)) (search f m k (midpoint l u) u)
        (search f m k l (midpoint l u - 1))) l)
    cases e : decide (l < u) with
    | false =>
      have t := Nat.le_of_not_lt (of_decide_eq_false e)
      exact ⟨Nat.le_refl _, hu, hl, fun _ h _ => Nat.le_trans h t⟩
    | true =>
      have b := midpoint_inside (of_decide_eq_true e)
      cases w : decide (f (midpoint l u) ≤ m) with
      | true =>
        have t := ih (of_decide_eq_true w) b.2 d.2
        exact ⟨Nat.le_trans (Nat.le_of_lt b.1) t.lower, t.upper, t.feasible, t.largest⟩
      | false =>
        have lo : l ≤ midpoint l u - 1 := by
          apply cancelLE (c := 1)
          rw [restore (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) b.1)]
          exact b.1
        have hi : midpoint l u - 1 < l + 2^k := by
          change midpoint l u - 1 + 1 ≤ _
          rw [restore (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) b.1)]
          exact d.1
        have t := ih hl lo hi
        refine ⟨t.lower, Nat.le_trans t.upper (Nat.le_trans (Nat.sub_le _ _) b.2), t.feasible, ?_⟩
        intro i _ h
        apply t.largest i _ h
        apply cancelLE (c := 1)
        rw [restore (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) b.1)]
        exact Nat.lt_of_not_le (fun z => of_decide_eq_false w (Nat.le_trans (mono _ _ z) h))

end GFold.Bounded

namespace GFold.Bounded

def entry (h n s : Nat) := s + least h n s

/-- Here n counts the slots strictly after the slot being filled. -/
def suffixTotal (rounds n h t m : Nat) :=
  search (entry h n) m rounds (t - h) (smaller t (n * h))

theorem chosen_maximum {k n h t m : Nat} (e : Allowed (n+1) h t m) (b : t < 2^k) :
    GreatestIndex (entry h n) m (t - h) (smaller t (n * h)) (suffixTotal k n h t m) := by
  apply search_correct (fun _ _ z => Nat.add_le_add z (least_mono h n z)) e.2.1 (suffix_range e.1)
  exact Nat.lt_of_le_of_lt (smaller_bounds t _).1 (Nat.lt_of_lt_of_le b (Nat.le_add_left _ _))

theorem chosen_ceiling {n h t m s : Nat} (e : Allowed (n+1) h t m)
    (a : GreatestIndex (entry h n) m (t - h) (smaller t (n * h)) s) :
    m ≤ s + greatest h n s := by
  cases Nat.lt_or_eq_of_le a.upper with
  | inr eq =>
    rw [eq]
    exact e.2.2
  | inl u =>
    have d := adjacent (Nat.lt_of_lt_of_le u (smaller_bounds _ _).2.1)
    have w : m < s + 1 + least h n (s+1) :=
      Nat.lt_of_not_le (fun z => Nat.not_le_of_lt (Nat.lt_succ_self s) (a.largest _ u z))
    rw [Nat.succ_add] at w
    exact Nat.le_trans (Nat.le_of_lt_succ w) (Nat.add_le_add_left d s)

structure Choice (n h t m s : Nat) : Prop where
  fits : t - s ≤ h
  mass : s ≤ t
  moment : s ≤ m
  remaining : Allowed n h s (m - s)

theorem choose {k n h t m : Nat} (e : Allowed (n+1) h t m) (b : t < 2^k) :
    Choice n h t m (suffixTotal k n h t m) := by
  let s := suffixTotal k n h t m
  have a := chosen_maximum e b
  have et : s ≤ t := Nat.le_trans a.upper (smaller_bounds _ _).1
  have em : s ≤ m := Nat.le_trans (Nat.le_add_right _ _) a.feasible
  refine ⟨cut et (le_sum a.lower), et, em, Nat.le_trans a.upper (smaller_bounds _ _).2.1,
    ?_, cut em (chosen_ceiling e a)⟩
  apply cancelLE (c := s)
  rw [restore em, Nat.add_comm _ s]
  exact a.feasible

end GFold.Bounded

namespace GFold.Bounded

def within (h : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ h ∧ within h xs

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- Slot indices begin at i. The moment of the full vector starts at zero. -/
def weighted : List Nat → Nat → Nat
  | [] => fun _ => 0
  | x :: xs => fun i => i * x + weighted xs (i+1)

theorem shift (xs : List Nat) (i : Nat) :
    weighted xs (i+1) = total xs + weighted xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    change (i+1) * x + weighted xs (i+1+1) =
      x + total xs + (i * x + weighted xs (i+1))
    rw [Nat.succ_mul, Nat.add_comm (i * x), ih (i+1), shuffle]

theorem prepend (x : Nat) (xs : List Nat) :
    weighted (x :: xs) 0 = total xs + weighted xs 0 := by
  change 0 * x + weighted xs 1 = _
  rw [Nat.zero_mul, Nat.zero_add]
  exact shift xs 0

def Solves (n h t m : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ within h xs ∧ total xs = t ∧ weighted xs 0 = m

theorem extend {n h t m x : Nat} (e : Allowed n h t m) (b : x ≤ h) :
    Allowed (n+1) h (x+t) (t+m) := by
  have l : x+t-h ≤ t := sub_le (by rw [Nat.add_comm x]; exact Nat.add_le_add_left b t)
  have u := (smaller_bounds (x+t) (n*h)).2.2 t (Nat.le_add_left _ _) e.1
  refine ⟨?_, Nat.add_le_add l (Nat.le_trans (least_mono h n l) e.2.1),
    Nat.add_le_add u (Nat.le_trans e.2.2 (greatest_mono h n u))⟩
  rw [Nat.succ_mul, Nat.add_comm x]
  exact Nat.add_le_add e.1 b

theorem necessary {h : Nat} {xs : List Nat} (e : within h xs) :
    Allowed xs.length h (total xs) (weighted xs 0) := by
  induction xs with
  | nil => exact ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _⟩
  | cons x xs ih =>
    rw [prepend]
    exact extend (ih e.2) e.1

def recover (rounds h : Nat) : Nat → Nat → Nat → List Nat
  | 0 => fun _ _ => []
  | n+1 => fun t m =>
    let s := suffixTotal rounds n h t m
    (t - s) :: recover rounds h n s (m - s)

theorem recover_correct {n h t m k : Nat} (e : Allowed n h t m) (b : t < 2^k) :
    Solves n h t m (recover k h n t m) := by
  induction n generalizing t m with
  | zero =>
    have u := e.1
    rw [Nat.zero_mul] at u
    exact ⟨rfl, True.intro, (Nat.eq_zero_of_le_zero u).symm, (Nat.eq_zero_of_le_zero e.2.2).symm⟩
  | succ n ih =>
    let s := suffixTotal k n h t m
    let xs := recover k h n s (m - s)
    have a := choose e b
    have z : Solves n h s (m - s) xs :=
      ih a.remaining (Nat.lt_of_le_of_lt a.mass b)
    change Solves (n+1) h t m ((t - s) :: xs)
    refine ⟨congrArg Nat.succ z.1, ⟨a.fits, z.2.1⟩, ?_, ?_⟩
    · change t - s + total xs = t
      rw [z.2.2.1, restore a.mass]
    · rw [prepend, z.2.2.1, z.2.2.2, Nat.add_comm, restore a.moment]

/-- Every integer between the two packed moments occurs. -/
theorem bounded_moments (n h t m : Nat) :
    (∃ xs, Solves n h t m xs) ↔ Allowed n h t m := by
  constructor
  · intro z
    obtain ⟨xs, e, b, u, v⟩ := z
    rw [← e, ← u, ← v]
    exact necessary b
  · intro e
    exact ⟨_, recover_correct e (enough_steps t)⟩

end GFold.Bounded

namespace GFold.Bounded

theorem full_step (n h : Nat) :
    least h (n+1) ((n+1)*h) = n*h + least h n (n*h) := by
  change (n+1)*h - h + least h n ((n+1)*h - h) = _
  rw [Nat.succ_mul, sub_sum]

theorem minimal_ramp (n h r : Nat) (hr : r ≤ h) :
    least h (n+1) (n*h+r) = least h n (n*h) + n*r := by
  induction n with
  | zero =>
    change 0*h+r-h + 0 = 0 + 0*r
    rw [Nat.zero_mul, Nat.zero_add, sub_of_le hr, Nat.zero_mul]
  | succ n ih =>
    change (n+1)*h+r-h + least h (n+1) ((n+1)*h+r-h) = _
    rw [full_step, Nat.succ_mul n h, Nat.add_assoc, Nat.add_comm h r, ← Nat.add_assoc,
      sub_sum, ih, shuffle, Nat.succ_mul n r, Nat.add_comm r]

theorem least_stable {n h t : Nat} (e : t ≤ n*h) : least h (n+1) t = least h n t := by
  induction n generalizing t with
  | zero =>
    rw [Nat.zero_mul] at e
    rw [Nat.eq_zero_of_le_zero e]
    change 0-h+0 = 0
    rw [Nat.zero_sub]
  | succ n ih =>
    have u := Nat.le_trans (suffix_range e) (smaller_bounds _ _).2.1
    change t-h + least h (n+1) (t-h) = t-h + least h n (t-h)
    rw [ih u]

theorem smaller_right {a b : Nat} (h : b ≤ a) : smaller a b = b := by
  have t := smaller_bounds a b
  exact Nat.le_antisymm t.2.1 (t.2.2 b h (Nat.le_refl b))

theorem right_step (n h t : Nat) :
    greatest h (n+1) t = smaller t (n*h) + greatest h n (smaller t (n*h)) := rfl

theorem reflect_ramp (n h r : Nat) (hr : r ≤ h)
    (ih : greatest h n (n*h) + least h n (n*h) + n*h = n * (n*h)) :
    greatest h (n+1) (n*h+r) + least h (n+1) (n*h+r) + (n*h+r) = (n+1)*(n*h+r) := by
  rw [right_step, smaller_right (Nat.le_add_right _ _), minimal_ramp n h r hr,
    ← Nat.add_assoc (n*h + greatest h n _), Nat.add_comm (n*h) (greatest h n _), Nat.add_assoc (greatest h n _),
    Nat.add_comm (n*h) (least h n _), ← Nat.add_assoc (greatest h n _), ih, Nat.succ_mul, Nat.mul_add]

/-- Reflection exchanges the two extrema. The additional t avoids truncated
subtraction and keeps the formula valid when the slot count is zero. -/
theorem reflected {n h t : Nat} (e : t ≤ n*h) :
    greatest h n t + least h n t + t = n*t := by
  induction n generalizing t with
  | zero =>
    rw [Nat.zero_mul] at e
    rw [Nat.eq_zero_of_le_zero e]
    rfl
  | succ n ih =>
    cases Nat.le_total t (n*h) with
    | inl a =>
      rw [right_step, smaller_eq a, least_stable a, Nat.add_comm t,
        Nat.add_assoc (greatest h n t), Nat.add_comm t (least h n t), ← Nat.add_assoc,
        ih a, Nat.succ_mul]
    | inr a =>
      have s : t - n*h ≤ h := by
        rw [Nat.succ_mul] at e
        exact cut a e
      have u := reflect_ramp n h (t-n*h) s (ih (Nat.le_refl _))
      rw [Nat.add_comm (n*h) (t-n*h), restore a] at u
      exact u

end GFold.Bounded

namespace GFold.Bounded

def packed (h q r : Nat) := least h q (q*h) + q*r

theorem one_more (n h : Nat) : h*n*(n-1) + h*n = h*n*n := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.succ_sub_one, ← Nat.mul_succ]

theorem packed_full (h q : Nat) :
    least h q (q*h) + least h q (q*h) = h*q*(q-1) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [full_step, shuffle, ih, Nat.succ_sub_one, Nat.add_comm (q*h + _),
      Nat.mul_comm q h, ← Nat.add_assoc, one_more, Nat.mul_succ h q,
      Nat.mul_comm (_ + h) q, Nat.mul_add, Nat.mul_comm q (h*q), Nat.mul_comm q h]

/-- Twice the minimum is h q (q - 1) + 2 q r. This also proves exact
divisibility of the triangular contribution. -/
theorem packed_formula (h q r : Nat) :
    packed h q r + packed h q r = h*q*(q-1) + (q*r + q*r) := by
  unfold packed
  rw [shuffle, packed_full]

theorem padding {a b h t : Nat} (e : a ≤ b) (ht : t ≤ a*h) :
    least h b t = least h a t := by
  induction e with
  | refl => rfl
  | step s ih => exact (least_stable (Nat.le_trans ht (Nat.mul_le_mul_right h s))).trans ih

theorem quotient_slots {h q r n : Nat} (hr : r < h) (e : q*h + r ≤ n*h) : q ≤ n := by
  cases Nat.le_total q n with
  | inl a => exact a
  | inr b =>
    cases Nat.lt_or_eq_of_le b with
    | inr z => exact Nat.le_of_eq z.symm
    | inl u =>
      have d := Nat.mul_le_mul_right h u
      rw [Nat.succ_mul] at d
      have t : n*h + h ≤ n*h + 0 :=
        Nat.le_trans d (Nat.le_trans (Nat.le_add_right _ r) e)
      exact False.elim (Nat.not_le_of_lt hr (Nat.le_trans (cancelLeft t) (Nat.zero_le _)))

theorem packed_minimum {n h q r : Nat} (hr : r < h) (e : q*h + r ≤ n*h) :
    least h n (q*h + r) = packed h q r := by
  cases Nat.lt_or_eq_of_le (quotient_slots hr e) with
  | inl z =>
    have a : q*h+r ≤ (q+1)*h := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.le_of_lt hr) _
    exact (padding z a).trans (minimal_ramp q h r (Nat.le_of_lt hr))
  | inr z =>
    subst n
    have d : q*h + r ≤ q*h + 0 := e
    rw [Nat.eq_zero_of_le_zero (cancelLeft d)]
    rfl

/-- Quotient and remainder are identified by their Euclidean equations.
The right bound is stated additively, with no unsigned underflow. -/
theorem packed_criterion {n h t m q r : Nat} (et : t = q*h + r) (hr : r < h) :
    (∃ xs, Solves n h t m xs) ↔
    t ≤ n*h ∧ packed h q r ≤ m ∧ m + packed h q r + t ≤ n*t := by
  subst t
  constructor
  · intro s
    have e := (bounded_moments _ _ _ _).mp s
    refine ⟨e.1, ?_, ?_⟩
    · rw [← packed_minimum hr e.1]
      exact e.2.1
    · rw [← packed_minimum hr e.1, ← reflected e.1]
      exact Nat.add_le_add_right (Nat.add_le_add_right e.2.2 _) _
  · intro s
    apply (bounded_moments _ _ _ _).mpr
    have u := s.2.2
    rw [← packed_minimum hr s.1, ← reflected s.1] at u
    exact ⟨s.1, (packed_minimum hr s.1).symm ▸ s.2.1, cancelLE (cancelLE u)⟩

end GFold.Bounded

namespace GFold.Bounded

def liftAll (l : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x + l) :: liftAll l xs

def inRange (l h : Nat) : List Nat → Prop
  | [] => True
  | y :: ys => l ≤ y ∧ y ≤ l + h ∧ inRange l h ys

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => n + triangle n

def IntervalSolution (n l h t m : Nat) (ys : List Nat) : Prop :=
  ys.length = n ∧ inRange l h ys ∧ total ys = t ∧ weighted ys 0 = m

theorem times_right (a b c : Nat) : (a + b) * c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem lifted_range {l h : Nat} {xs : List Nat} (u : within h xs) : inRange l h (liftAll l xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have e : x + l ≤ l + h := by
      rw [Nat.add_comm x]
      exact Nat.add_le_add_left u.1 _
    exact ⟨Nat.le_add_left _ _, e, ih u.2⟩

theorem strip {l h : Nat} {ys : List Nat} (u : inRange l h ys) :
    ∃ xs, within h xs ∧ ys = liftAll l xs := by
  induction ys with
  | nil => exact ⟨[], True.intro, rfl⟩
  | cons y ys ih =>
    obtain ⟨xs, b, e⟩ := ih u.2.2
    refine ⟨(y-l) :: xs, ⟨cut u.1 u.2.1, b⟩, ?_⟩
    change y :: ys = (y-l+l) :: liftAll l xs
    rw [restore u.1, e]

theorem lift_formula (l : Nat) (xs : List Nat) :
    (liftAll l xs).length = xs.length ∧
    total (liftAll l xs) = total xs + xs.length * l ∧
    weighted (liftAll l xs) 0 = weighted xs 0 + triangle xs.length * l := by
  induction xs with
  | nil =>
    change 0 = 0 ∧ 0 = 0 + 0*l ∧ 0 = 0 + 0*l
    rw [Nat.zero_mul]
    exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    change (liftAll l xs).length + 1 = xs.length + 1 ∧
      (x+l) + total (liftAll l xs) = x + total xs + (xs.length+1)*l ∧
      weighted ((x+l) :: liftAll l xs) 0 =
        weighted (x :: xs) 0 + (xs.length + triangle xs.length) * l
    refine ⟨congrArg Nat.succ ih.1, ?_, ?_⟩
    · rw [ih.2.1, shuffle, Nat.succ_mul, Nat.add_comm l]
    · rw [prepend, prepend, ih.2.1, ih.2.2, shuffle, times_right]

theorem lift_solution {n l h t m : Nat} {xs : List Nat} (e : Solves n h t m xs) :
    IntervalSolution n l h (t + n*l) (m + triangle n*l) (liftAll l xs) := by
  have b := lift_formula l xs
  rw [e.1, e.2.2.1, e.2.2.2] at b
  exact ⟨b.1, lifted_range e.2.1, b.2.1, b.2.2⟩

theorem offset_criterion (n l h t m : Nat) :
    (∃ ys, IntervalSolution n l h (t + n*l) (m + triangle n*l) ys) ↔ Allowed n h t m := by
  apply Iff.trans _ (bounded_moments n h t m)
  constructor
  · intro y
    obtain ⟨ys, e, u, a, b⟩ := y
    obtain ⟨xs, v, d⟩ := strip u
    subst ys
    have f := lift_formula l xs
    rw [f.1] at e
    rw [f.2.1, e] at a
    rw [f.2.2, e] at b
    exact ⟨xs, e, v, cancelEq a, cancelEq b⟩
  · intro x
    obtain ⟨xs, e⟩ := x
    exact ⟨_, lift_solution e⟩

end GFold.Bounded

namespace GFold.Bounded

/-- The box is [l, l+h]. Inputs t and m include the common lower offset. -/
def Allowed32 (l h t m : Nat) : Prop :=
  32*l ≤ t ∧ 496*l ≤ m ∧ Allowed 32 h (t - 32*l) (m - 496*l)

def coefficients32 (l h t m : Nat) :=
  liftAll l (recover 32 h 32 (t - 32*l) (m - 496*l))

theorem criterion32 (l h t m : Nat) :
    (∃ ys, IntervalSolution 32 l h t m ys) ↔ Allowed32 l h t m := by
  constructor
  · intro y
    obtain ⟨ys, e, r, a, b⟩ := y
    obtain ⟨xs, u, z⟩ := strip r
    subst ys
    have d := lift_formula l xs
    rw [d.1] at e
    rw [d.2.1, e] at a
    rw [d.2.2, e] at b
    change weighted xs 0 + 496*l = m at b
    subst t
    subst m
    unfold Allowed32
    rw [sub_sum, sub_sum]
    rw [← e]
    exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, necessary u⟩
  · intro y
    have e := (offset_criterion 32 l h _ _).mpr y.2.2
    change ∃ ys, IntervalSolution 32 l h (t - 32*l + 32*l) (m - 496*l + 496*l) ys at e
    rw [restore y.1, restore y.2.1] at e
    exact e

/-- At the flight scale, 32 bisection rounds always suffice. -/
theorem recover32 {l h t m : Nat} (e : Allowed32 l h t m) (hh : h ≤ 20000000) :
    IntervalSolution 32 l h t m (coefficients32 l h t m) := by
  have b : t - 32*l < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans e.2.2.1 (Nat.mul_le_mul_left 32 hh)) (by decide)
  have f := lift_solution (l := l) (recover_correct e.2.2 b)
  change IntervalSolution 32 l h (t - 32*l + 32*l) (m - 496*l + 496*l) (coefficients32 l h t m) at f
  rw [restore e.1, restore e.2.1] at f
  exact f

end GFold.Bounded

/-! ## A bound for actual expenditure using only velocity data -/

namespace GFold.Flight

open OField

variable {α : Type} [OField α]

open SOCP

theorem accepted_velocity (c : CertPacket) :
    Moves 32 (dt : α) (model c.problem).gravity
      (fun k => ((path c).x k).v) (fun k => ((path c).j k).u) :=
  fun k _ => congrArg Point.v (dynamics c k)

/-- The estimate needs only the velocity equations and a nonnegative
majorant of the control norm. Competitor mass, position and slack are free. -/
theorem velocity_lower {c : CertPacket} {t : Trajectory α} (h : Checked c)
    (initial : (t.x 0).v = (mission c).start.v) (final : (t.x 32).v = origin α)
    (dyn : ∀ k, k < 32 → (t.x (k+1)).v =
      velocityStep dt (model c.problem).gravity (t.x k).v (t.j k).u)
    (q : Nat → α) (cone : ∀ k, k < 32 → InCone3 (t.j k).u (q k)) :
    dualValue (mission c) (dual c) ≤ sum q 32 := by
  have p := feasible (α := α) h
  have hd : InCone3 (times (uScale : α) (vec c.d)) 1 := unit_rescale scalePos h.dualCone
  have v : dualValue (mission c) (dual c : Certificate α) =
      sum (fun k => dot (times uScale (vec c.d)) ((path c).j k).u) 32 :=
    projection_dual p (ne_zero_of_pos dtPos) hd
  have b := common_velocity_estimate (v' := fun k => (t.x k).v) (u' := fun k => (t.j k).u)
    dtPos hd (accepted_velocity c) dyn initial (final.trans p.velocity.symm) cone
  rw [one_mul] at b
  rw [v]
  exact b

/-- Replacing the rounded slack by the actual norm preserves the certified
relative budget and the same lower bound. -/
theorem norm_within {c : CertPacket} (pass : checkFlightGateInt c = true) (q : Nat → α)
    (hq : ∀ k, k < 32 → 0 ≤ q k ∧ normSq ((path c).j k).u = sq (q k)) :
    Within (sum q 32) (dualValue (mission c) (dual c)) := by
  have h := checks pass
  have p := feasible (α := α) h
  have z := gap (α := α) pass
  have b : sum q 32 ≤ fuel (mission c) (path c) := by
    apply sum_mono
    intro k hk
    have d := (p.intervals k hk).thrust
    apply le_of_sq_le_sq d.1
    rw [← (hq k hk).2]
    exact d.2
  have low := velocity_lower (t := path c) h rfl p.velocity (accepted_velocity c) q
    (fun k hk => ⟨(hq k hk).1, ((hq k hk).2 ▸ le_refl (normSq ((path c).j k).u))⟩)
  refine ⟨z.1, low, ?_⟩
  apply lt_of_le_of_lt _ z.2.2
  exact mul_le_mul_left (add_le_add_right b _) (embedNonneg (by decide))

end GFold.Flight

/-! ## Continuous-time guards and quadratic position arcs -/

namespace GFold

/-- Middle control point of the quadratic position curve in position ticks. -/
def handle (s : Frame) : Vec3 Int :=
  ⟨s.r.x + 5*s.v.x, s.r.y + 5*s.v.y, s.r.z + 5*s.v.z⟩

def earliest (f : Int) (k : Nat) : Int :=
  if f ≤ Int.ofNat k then 0 else f - Int.ofNat k

abbrev Swept (c : CertPacket) (k : Nat) :=
  AtKnot c.problem (handle (state c k)) ∧
  10000*c.problem.floor*c.problem.floor ≤
    isq (band (state c (k+1)).fuel).1 * idot (c.control k).u (c.control k).u ∧
  isq (band (earliest (state c k).fuel k)).2 * idot (c.control k).u (c.control k).u ≤
    10000*c.problem.ceiling*c.problem.ceiling

def verifyHold (c : CertPacket) : Nat → Bool
  | 0 => true
  | n+1 => verifyHold c n && decide (Swept c n)

def checkContinuous (c : CertPacket) : Bool :=
  checkFlightGateInt c && verifyHold c 32

structure HoldChecked (c : CertPacket) : Prop where
  basic : Checked c
  swept : ∀ k, k < 32 → Swept c k

theorem holdAt {c : CertPacket} {n : Nat} (h : verifyHold c n = true) :
    ∀ k, k < n → Swept c k := by
  induction n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    have p := unpackAnd h
    intro k hk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl a => exact ih p.1 k a
    | inr e =>
      subst k
      exact certified p.2

theorem holdChecks {c : CertPacket} (h : checkContinuous c = true) : HoldChecked c :=
  let t := unpackAnd h
  ⟨checks t.1, holdAt t.2⟩

end GFold

namespace GFold.Coast

open OField

variable {α : Type} [OField α]

open SOCP Flight

def position (r v a : Vec3 α) (t : α) : Vec3 α :=
  plus (plus r (times t v)) (times (halfSquare t) a)

def Glide (p q : α) (r : Vec3 α) := InCone2 (q * r.x) (q * r.y) (p * r.z)

theorem collect (a b c r y z : α) :
    a * r + b * (r + r + y) + c * (r + y + z) =
    (a + b) * r + (b + c) * (r + y) + c * z := by
  rw [add_assoc r r, mul_add b, ← add_assoc, ← add_mul, mul_add c, ← add_assoc,
    add_assoc ((a + b) * r), ← add_mul]

theorem drift (d t r v : α) :
    (d - t) * d * r + d * t * (r + d * v) = sq d * (r + t * v) := by
  rw [mul_add (d * t), ← add_assoc, ← add_mul, sub_mul, mul_comm t d, sub_add_cancel,
    mul4 d t d v, ← mul_add]
  rfl

theorem acceleration (d t a : α) :
    sq t * (halfSquare d * a) = sq d * (halfSquare t * a) := by
  unfold halfSquare
  rw [mul_assoc (sq d), mul_assoc (sq t) (inv _), swap_scale (sq t)]

/-- Homogeneous quadratic interpolation. All three weights are nonnegative
on the step. The middle point is specified by its doubled value. -/
theorem bezier_scalar (r v a d t m : α) (hm : m + m = r + r + d * v) :
    sq d * (r + t * v + halfSquare t * a) =
      sq (d - t) * r + (d - t) * t * (m + m) +
      sq t * (r + d * v + halfSquare d * a) := by
  have x : sq (d - t) + (d - t) * t = (d - t) * d := by
    unfold sq
    rw [← mul_add, sub_add_cancel]
  have y : (d - t) * t + sq t = d * t := by
    unfold sq
    rw [← add_mul, sub_add_cancel]
  rw [hm, collect, x, y, drift, acceleration, mul_add (sq d) (_ + _) (_ * _)]

theorem bezier (r v a m : Vec3 α) (d t : α)
    (hm : plus m m = plus (plus r r) (times d v)) :
    times (sq d) (position r v a t) =
      plus (plus (times (sq (d - t)) r) (times ((d - t) * t) (plus m m)))
        (times (sq t) (position r v a d)) := by
  apply vecEq
  · exact bezier_scalar r.x v.x a.x d t m.x (congrArg Vec3.x hm)
  · exact bezier_scalar r.y v.y a.y d t m.y (congrArg Vec3.y hm)
  · exact bezier_scalar r.z v.z a.z d t m.z (congrArg Vec3.z hm)

end GFold.Coast

namespace GFold.Coast

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem add_cone2 {x y t a b u : α} (h : InCone2 x y t) (k : InCone2 a b u) :
    InCone2 (x + a) (y + b) (t + u) := by
  apply (lorentz2_iff _ _ _).mpr
  intro r s v hv
  rw [add_mul, add_mul, add_mul, add4 (x * r), add4 (t * v)]
  exact add_nonneg (lorentz2 h hv).2 (lorentz2 k hv).2

theorem add_glide {p q : α} {x y : Vec3 α} (h : Glide p q x) (k : Glide p q y) :
    Glide p q (plus x y) := by
  change InCone2 (q * (x.x + y.x)) (q * (x.y + y.y)) (p * (x.z + y.z))
  rw [mul_add, mul_add, mul_add]
  exact add_cone2 h k

theorem scale_glide {p q s : α} {x : Vec3 α} (h : Glide p q x) (hs : 0 ≤ s) :
    Glide p q (times s x) := by
  change InCone2 (q * (s * x.x)) (q * (s * x.y)) (p * (s * x.z))
  rw [swap_scale q s, swap_scale q s, swap_scale p s]
  exact scaleCone2 h hs

theorem unscale_glide {p q s : α} {x : Vec3 α} (h : Glide p q (times s x)) (hs : 0 < s) :
    Glide p q x := by
  have t := scale_glide h (le_of_lt (Mass.recipPos hs))
  have e : times (inv s) (times s x) = x := by
    change (⟨inv s * (s * x.x), inv s * (s * x.y), inv s * (s * x.z)⟩ : Vec3 α) = x
    rw [swap_scale (inv s), swap_scale (inv s), swap_scale (inv s)]
    exact times_inv x (ne_zero_of_pos hs)
  rw [e] at t
  exact t

theorem surface {p q : α} {x : Vec3 α} (hp : 0 < p) (h : Glide p q x) :
    0 ≤ x.z := by
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  exact h.1

theorem glide_between {p q d t : α} {r v a m : Vec3 α}
    (hd : 0 < d) (hp : 0 < p) (ht : 0 ≤ t) (he : t ≤ d)
    (mid : plus m m = plus (plus r r) (times d v))
    (hr : Glide p q r) (hm : Glide p q m) (hz : Glide p q (position r v a d)) :
    0 ≤ (position r v a t).z ∧ Glide p q (position r v a t) := by
  have h : Glide p q (position r v a t) := by
    apply unscale_glide (s := sq d) _ (mul_pos hd hd)
    rw [bezier r v a m d t mid]
    exact add_glide (add_glide (scale_glide hr (sq_nonneg _))
      (scale_glide (add_glide hm hm) (mul_nonneg (sub_nonneg he) ht)))
      (scale_glide hz (sq_nonneg t))
  exact ⟨surface hp h, h⟩

end GFold.Coast

namespace GFold.Coast

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem halfway (r v : Int) :
    (rScale : α) * ofInt (r + 5*v) + rScale * ofInt (r + 5*v) =
      rScale * ofInt r + rScale * ofInt r + dt * (vScale * ofInt v) := by
  have t : (ofInt 10 : α) = ofInt 5 + ofInt 5 := ofInt_add 5 5
  rw [ofInt_add, mul_add, add4, ← mul_assoc dt, driftRatio, mul_assoc rScale, t,
    add_mul, mul_add rScale, ofInt_mul 5]

theorem midpoint_si (r v b : Vec3 Int)
    (hx : b.x = r.x + 5*v.x) (hy : b.y = r.y + 5*v.y) (hz : b.z = r.z + 5*v.z) :
    let m := times rScale (vec b : Vec3 α)
    let x := times rScale (vec r : Vec3 α)
    plus m m = plus (plus x x) (times dt (times vScale (vec v))) := by
  apply vecEq
  · have t := halfway (α := α) r.x v.x
    rw [← hx] at t
    exact t
  · have t := halfway (α := α) r.y v.y
    rw [← hy] at t
    exact t
  · have t := halfway (α := α) r.z v.z
    rw [← hz] at t
    exact t

theorem knot {p : FlightProblem} {b : Vec3 Int} (hp : 0 < p.glideP) (h : AtKnot p b) :
    Glide (ofInt p.glideP) (ofInt p.glideQ) (times rScale (vec b : Vec3 α)) := by
  apply scale_glide _ (le_of_lt rScalePos)
  have e := ofInt_le (α := α) h.2
  rw [ofInt_add, embedSq, embedSq, embedSq, ofInt_mul, ofInt_mul, ofInt_mul,
    mul_comm (ofInt b.x), mul_comm (ofInt b.y), mul_comm (ofInt b.z)] at e
  exact ⟨mul_nonneg (le_of_lt (embedPos hp)) (embedNonneg h.1), e⟩

def velocity (v a : Vec3 α) (t : α) := plus v (times t a)

theorem linear_velocity (d t v a : α) :
    d * (v + t * a) = (d - t) * v + t * (v + d * a) := by
  rw [mul_add t, ← add_assoc, ← add_mul, sub_add_cancel, swap_scale t d, mul_add d]

theorem velocity_between (v a : Vec3 α) (d t : α) :
    times d (velocity v a t) = plus (times (d - t) v) (times t (velocity v a d)) := by
  apply vecEq
  · exact linear_velocity d t v.x a.x
  · exact linear_velocity d t v.y a.y
  · exact linear_velocity d t v.z a.z

end GFold.Coast

namespace GFold.Coast

open OField

variable {α : Type} [OField α]

open SOCP Flight

def accelerationAt (c : CertPacket) (k : Nat) : Vec3 α :=
  netForce (model c.problem) ((path c).j k).u

def location (c : CertPacket) (k : Nat) (t : α) : Vec3 α :=
  position ((path c).x k).r ((path c).x k).v (accelerationAt c k) t

def speed (c : CertPacket) (k : Nat) (t : α) : Vec3 α :=
  velocity ((path c).x k).v (accelerationAt c k) t

theorem zero_times (v : Vec3 α) : times 0 v = origin α := by
  change (⟨0 * v.x, 0 * v.y, 0 * v.z⟩ : Vec3 α) = origin α
  rw [zero_mul, zero_mul, zero_mul]
  rfl

theorem arc_start (c : CertPacket) (k : Nat) :
    location c k (0 : α) = ((path c).x k).r ∧ speed c k (0 : α) = ((path c).x k).v := by
  unfold location speed position velocity halfSquare
  rw [sq_zero, zero_mul, zero_times, zero_times, plus_origin, plus_origin, plus_origin]
  exact ⟨rfl, rfl⟩

theorem arc_end (c : CertPacket) (k : Nat) :
    location c k (dt : α) = ((path c).x (k+1)).r ∧ speed c k (dt : α) = ((path c).x (k+1)).v :=
  ⟨(congrArg Point.r (dynamics c k)).symm, (congrArg Point.v (dynamics c k)).symm⟩

theorem affine_velocity (c : CertPacket) (k : Nat) (t : α) :
    times dt (speed c k t) =
      plus (times (dt - t) ((path c).x k).v) (times t ((path c).x (k+1)).v) := by
  rw [← (arc_end c k).2]
  exact velocity_between _ _ _ _

theorem checked_between {c : CertPacket} {k : Nat} {b : Vec3 Int} {t : α}
    (h : Checked c) (hk : k < 32)
    (hx : b.x = (state c k).r.x + 5 * (state c k).v.x)
    (hy : b.y = (state c k).r.y + 5 * (state c k).v.y)
    (hz : b.z = (state c k).r.z + 5 * (state c k).v.z)
    (hb : AtKnot c.problem b) (ht : 0 ≤ t) (he : t ≤ dt) :
    0 ≤ (location c k t).z ∧
      Glide (ofInt c.problem.glideP) (ofInt c.problem.glideQ) (location c k t) := by
  have hp := h.start.2.1.2.2.2.2.2.1
  have q : Glide (ofInt c.problem.glideP) (ofInt c.problem.glideQ) (location c k (dt : α)) := by
    rw [(arc_end c k).1]
    exact glideSI h hk
  exact glide_between dtPos (embedPos hp) ht he
    (midpoint_si (state c k).r (state c k).v b hx hy hz)
    (glideSI h (Nat.le_of_lt hk)) (knot hp hb) q

end GFold.Coast

namespace GFold.Coast

open OField

variable {α : Type} [OField α]

open SOCP Flight

/-- The extra integer control-point test extends the glide and ground
constraints to every intermediate time. Velocity varies affinely. -/
theorem whole_arc {c : CertPacket} {k : Nat} {t : α}
    (h : HoldChecked c) (hk : k < 32) (ht : 0 ≤ t) (he : t ≤ dt) :
    0 ≤ (location c k t).z ∧
    Glide (ofInt c.problem.glideP) (ofInt c.problem.glideQ) (location c k t) ∧
    times dt (speed c k t) =
      plus (times (dt - t) ((path c).x k).v) (times t ((path c).x (k+1)).v) := by
  have b := checked_between (b := handle (state c k)) h.basic hk rfl rfl rfl
    (h.swept k hk).1 ht he
  exact ⟨b.1, b.2, affine_velocity c k t⟩

end GFold.Coast

/-! ## True and rounded consumption over every control interval -/

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

/-- A rate between the actual norm of specific thrust and its rounded
slack, in physical units. Both endpoint choices are covered. -/
def Rates (c : CertPacket) (q : Nat → α) : Prop :=
  ∀ k, k < 32 → InCone3 ((path c).j k).u (q k) ∧ q k ≤ ((path c).j k).σ

def ExactRate (c : CertPacket) (q : Nat → α) : Prop :=
  ∀ k, k < 32 → 0 ≤ q k ∧ sq (q k) = normSq ((path c).j k).u

theorem normRates {c : CertPacket} (h : Checked c) {q : Nat → α} (e : ExactRate c q) :
    Rates c q := by
  intro k hk
  have t := (feasible (α := α) h).intervals k hk
  have r := e k hk
  exact ⟨⟨r.1, by rw [r.2]; exact le_refl _⟩,
    le_of_sq_le_sq t.thrust.1 (by rw [r.2]; exact t.thrust.2)⟩

theorem slackRates {c : CertPacket} (h : Checked c) :
    Rates c (fun i => ((path c : Trajectory α).j i).σ) :=
  fun i hi => ⟨((feasible h).intervals i hi).thrust,le_refl _⟩

theorem tickBounds {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k < 32) :
    ofInt (c.control k).sigma - 1 ≤ ofInt scale * q k ∧
    ofInt scale * q k ≤ ofInt (c.control k).sigma := by
  have a := r k hk
  have b := le_of_sq_le_sq a.1.1 (le_trans (le_of_lt (oneUnit h hk)) a.1.2)
  have e : (ofInt scale : α) * ((path c).j k).σ = ofInt (c.control k).sigma :=
    pulseScale (c.control k)
  have lo := mul_le_mul_left b (le_of_lt scalePos)
  have hi := mul_le_mul_left a.2 (le_of_lt scalePos)
  rw [mul_sub,e,thrustUnit] at lo
  rw [e] at hi
  exact ⟨lo,hi⟩

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

theorem tickTotals {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k ≤ 32) :
    ofInt (state c k).fuel - ofInt (Int.ofNat k) ≤ ofInt scale * sum q k ∧
    ofInt scale * sum q k ≤ ofInt (state c k).fuel := by
  induction k with
  | zero =>
    change ofInt 0 - ofInt 0 ≤ ofInt scale * (0 : α) ∧ ofInt scale * (0 : α) ≤ ofInt 0
    rw [ofInt_zero,sub_self,mul_zero]
    exact ⟨le_refl _,le_refl _⟩
  | succ k ih =>
    have step := tickBounds h r hk
    have old := ih (Nat.le_of_succ_le hk)
    have t := add_le_add old.1 step.1
    have s := add_le_add old.2 step.2
    rw [sub_eq_add_neg,sub_eq_add_neg,add4,← neg_add_distrib,← ofInt_add,
      ← ofInt_one,← ofInt_add,← mul_add] at t
    rw [← ofInt_add,← mul_add] at s
    exact ⟨t,s⟩

theorem earlyDomain {f : Int} {k : Nat} (h : (0 : α) ≤ ofInt f) :
    (0 : α) ≤ ofInt (earliest f k) ∧ (ofInt (earliest f k) : α) ≤ ofInt f := by
  unfold earliest
  split
  · rw [ofInt_zero]; exact ⟨le_refl _,h⟩
  · next t =>
      rw [embedSub]
      exact ⟨sub_nonneg (reversed t),subLe (embedNonneg (Int.natCast_nonneg k))⟩

theorem cumulativeRange {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k ≤ 32) :
    ofInt (earliest (state c k).fuel k) ≤ ofInt scale * sum q k ∧
    ofInt scale * sum q k ≤ ofInt (state c k).fuel := by
  have t := tickTotals h r hk
  refine ⟨?_,t.2⟩
  unfold earliest
  split
  · rw [ofInt_zero]
    exact mul_nonneg (le_of_lt scalePos)
      (sum_nonneg fun i hi => (r i (Nat.lt_of_lt_of_le hi hk)).1.1)
  · rw [embedSub]; exact t.1

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

/-- Elapsed time t is in seconds, counted from knot k. -/
def dropAt (c : CertPacket) (q : Nat → α) (k : Nat) (t : α) : α :=
  let m := model c.problem
  massCost m * sum q k + m.burnRate * t * q k

theorem costScale (p : FlightProblem) (a : α) :
    zScale * (ofInt scale * a) = massCost (model p) * a := by
  rw [← massRatio p,← mul_assoc, mul_assoc (massCost _),mul_comm uScale,thrustUnit,mul_one]

theorem withinStep {c : CertPacket} {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k < 32) {t : α} (ht : 0 ≤ t) (he : t ≤ dt) :
    massCost (model c.problem) * sum q k ≤ dropAt c q k t ∧
    dropAt c q k t ≤ massCost (model c.problem) * sum q (k+1) := by
  have a := (r k hk).1.1
  have b := le_of_lt (burnRatePos (α := α) c.problem)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg b ht) a)
  · change _ ≤ massCost _ * (sum q k + q k)
    rw [mul_add]
    exact add_le_add_left (mul_le_mul_right (mul_le_mul_left he b) a) _

theorem dropRange {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k < 32) {t : α} (ht : 0 ≤ t) (he : t ≤ dt) :
    delta (earliest (state c k).fuel k) ≤ dropAt c q k t ∧
    dropAt c q k t ≤ delta (state c (k+1)).fuel := by
  have a := withinStep r hk ht he
  have u := mul_le_mul_left (cumulativeRange h r (Nat.le_of_lt hk)).1 (le_of_lt zScalePos)
  have v := mul_le_mul_left (cumulativeRange h r hk).2 (le_of_lt zScalePos)
  rw [costScale c.problem] at u v
  exact ⟨le_trans u a.1,le_trans a.2 v⟩

theorem dryBetween {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k < 32) {t : α} (ht : 0 ≤ t) (he : t ≤ dt) :
    (mission c).dry ≤ (mission c).start.z - dropAt c q k t := by
  have e := (dropRange h r hk ht he).2
  rw [← dropEq c (k+1)] at e
  have u := subReverse e (mission c).start.z
  unfold drop at u
  rw [sub_reverse,add_comm,add_sub_cancel] at u
  exact le_trans (drySI h hk) u

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

theorem subinterval {x y : α} (hy : Small y) (a : 0 ≤ x) (t : x ≤ y) : Small x :=
  ⟨a,le_trans (add_le_add t t) hy.2⟩

theorem sweptBracket {i j : Int} {x : α}
    (l : 0 ≤ (ofInt i : α)) (u : (ofInt i : α) ≤ ofInt 600000000)
    (a : 0 ≤ (ofInt j : α)) (b : (ofInt j : α) ≤ ofInt 600000000)
    (bounds : delta i ≤ x ∧ x ≤ delta j) :
    Small x ∧ (0 : α) < ofInt (band j).1 ∧ ∀ v, ExpNeg x v →
      ofInt (band j).1 ≤ ofInt 100 * v ∧ ofInt 100 * v ≤ ofInt (band i).2 := by
  have bi := fourIntervals l u
  have bj := fourIntervals a b
  have s := smallDelta a b
  have t := subinterval s (le_trans (deltaNonneg l) bounds.1) bounds.2
  refine ⟨t,bj.1,?_⟩
  intro v e
  have p := degreeFive (limitBracket t e)
  have f := le_trans (decreasing t.1 bounds.2 s 5 0) p.1
  have g := le_trans p.2 (decreasing (deltaNonneg l) bounds.1 t 4 0)
  exact ⟨le_trans bj.2.1 (mul_le_mul_left f (le_of_lt hundredPos)),
    le_trans (mul_le_mul_left g (le_of_lt hundredPos)) bi.2.2⟩

theorem throughout {c : CertPacket} (h : HoldChecked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k < 32) {t : α} (ht : 0 ≤ t) (he : t ≤ dt) :
    Small (dropAt c q k t) ∧ ∀ v, ExpNeg (dropAt c q k t) v →
      ∀ m₀, 0 < m₀ → PhysicalForce c k m₀ v := by
  have u := h.basic.massDomain (α := α) (Nat.le_of_lt hk)
  have b := h.basic.massDomain (α := α) hk
  have l := earlyDomain (k := k) u.1
  have p := sweptBracket l.1 (le_trans l.2 u.2) b.1 b.2 (dropRange h.basic r hk ht he)
  exact ⟨p.1,fun v e _ hm =>
    forceInUnits hm (forceComparison p.2.1 (p.2.2 v e) (h.swept k hk).2)⟩

end Mass

end GFold

namespace GFold

open OField SOCP Flight Coast Mass

/-- At every time during every held command, the position remains in
the allowed region, mass stays above the dry limit and physical thrust
is inside its annulus. Both the actual norm and the rounded slack are
valid consumption rates. -/
structure ArcGuarantee (α : Type) [OField α] (c : CertPacket) : Prop where
  logged : Rates c (fun k => ((path c : Trajectory α).j k).σ)
  actual : ∀ q : Nat → α, ExactRate c q → Rates c q
  motion : ∀ k, k < 32 → ∀ t : α, 0 ≤ t → t ≤ dt →
    0 ≤ (location c k t).z ∧
    Glide (ofInt c.problem.glideP) (ofInt c.problem.glideQ) (location c k t) ∧
    times dt (speed c k t) =
      plus (times (dt - t) ((path c).x k).v) (times t ((path c).x (k+1)).v)
  burn : ∀ q : Nat → α, Rates c q → ∀ k, k < 32 → ∀ t : α, 0 ≤ t → t ≤ dt →
    (mission c).dry ≤ (mission c).start.z - dropAt c q k t ∧
    (∀ v, ExpNeg (dropAt c q k t) v → ∀ m₀, 0 < m₀ → PhysicalForce c k m₀ v) ∧
    (Complete α → ∃ v, ExpNeg (dropAt c q k t) v ∧
      ∀ w, ExpNeg (dropAt c q k t) w → w = v)

theorem holds_safe {α : Type} [OField α] {c : CertPacket}
    (h : HoldChecked c) : ArcGuarantee α c := by
  refine ⟨slackRates h.basic,
    fun _ e => normRates h.basic e,
    fun _ hk _ a b => whole_arc h hk a b,?_⟩
  intro q r k hk t a b
  have z := throughout h r hk a b
  exact ⟨dryBetween h.basic r hk a b,z.2,fun full => exponential full z.1⟩

structure HoldGuarantee (α : Type) [OField α] (c : CertPacket) : Prop
    extends ArcGuarantee α c where
  discrete : FlightGuarantee α c

theorem continuous_gate_soundness {α : Type} [OField α] {c : CertPacket}
    (pass : checkContinuous c = true) : HoldGuarantee α c :=
  ⟨holds_safe (holdChecks pass),flight_gate_soundness (unpackAnd pass).1⟩

end GFold

/-! ## Tests that distinguish knot checks from interval checks -/

namespace GFold

namespace Examples

/-- Two trajectories meet every discrete constraint with a final sequence
of vertical margin accelerations 7, −3, 1 in grid units. -/
def grazing (side : Int) : CertPacket :=
  let p : FlightProblem :=
    ⟨⟨25600*side,0,7325+25600*side⟩,⟨-160*side,0,-25-160*side⟩,
      0,-600000000,10000000,7000000,20000000,1,1,966,1000⟩
  let pulseAt := fun k : Nat =>
    let a : Int := if k = 29 then 7 else if k = 30 then -3 else if k = 31 then 1 else 0
    let z := p.gravity + side + a
    (⟨⟨side,0,z⟩,z+side⟩ : Pulse)
  ⟨p,pulseAt,⟨0,0,scale⟩⟩

def late (k : Nat) : Pulse :=
  let s := if k < 16 then 9375000 else if k < 31 then 10000000 else 9900000
  ⟨⟨0,0,s⟩,s⟩

def endForce : CertPacket :=
  ⟨⟨⟨0,0,21442500000⟩,⟨0,0,-109500000⟩,
    0,-600000000,9000000,8712000,20000000,1,1,966,1000⟩,
    late,⟨0,0,scale⟩⟩

/-- Four times the half-step location in the position grid. -/
def halfway (c : CertPacket) (k : Nat) : Vec3 Int :=
  let f := state c k
  let a := net c.problem (c.control k).u
  ⟨4*f.r.x+20*f.v.x+25*a.x,4*f.r.y+20*f.v.y+25*a.y,4*f.r.z+20*f.v.z+25*a.z⟩

theorem ground_case :
    checkFlightGateInt (grazing 0) = true ∧ checkContinuous (grazing 0) = false ∧
    halfway (grazing 0) 29 = ⟨0,0,-25⟩ := ⟨rfl,rfl,rfl⟩

theorem glide_case :
    checkFlightGateInt (grazing 1) = true ∧ checkContinuous (grazing 1) = false ∧
    halfway (grazing 1) 29 = ⟨625,0,600⟩ := ⟨rfl,rfl,rfl⟩

theorem force_case :
    checkFlightGateInt endForce = true ∧ checkContinuous endForce = false ∧
    (state endForce 31).fuel = 300000000 ∧ (state endForce 32).fuel = 309900000 ∧
    88 * (endForce.control 31).u.z = 100 * endForce.problem.floor :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Examples

end GFold

namespace GFold

namespace Examples

open OField Flight Mass

/-- At the end of the last interval, the vertical force in initial-mass
units falls strictly below the prescribed minimum. -/
theorem late_force_shortfall {α : Type} [OField α] {v : α}
    (e : ExpNeg (drop endForce 32) v) :
    v * ofInt (endForce.control 31).u.z < ofInt endForce.problem.floor := by
  have n : 100 * numerator 309900000 4 0 < 88 * denominator 4 0 := by decide
  have t := ofInt_lt (α := α) n
  rw [ofInt_mul,ofInt_mul,← clearDen,mul_comm (ofInt 88),swap_scale] at t
  have h := removeScale (denPositive 4 0) t
  rw [dropEq,force_case.2.2.2.1] at e
  have b : Small (delta 309900000 : α) :=
    smallDelta (embedNonneg (by decide)) (ofInt_le (by decide))
  have p := mul_le_mul_left (degreeFive (limitBracket b e)).2 (le_of_lt hundredPos)
  have short := lt_of_le_of_lt p h
  have z : (0 : α) < ofInt (endForce.control 31).u.z := embedPos (by decide)
  have r := mul_lt_mul_left short z
  rw [mul_comm _ (ofInt 88),← ofInt_mul,force_case.2.2.2.2,ofInt_mul,
    swap_scale,mul_comm (ofInt (endForce.control 31).u.z)] at r
  exact removeScale hundredPos r

end Examples

end GFold

/-! ## Optimal trajectories reconstructed from bounded moments -/

namespace GFold

def recoveryProblem : FlightProblem :=
  ⟨⟨15940864000,6960480000,175009152000⟩,⟨-87132800,-38046000,-759710400⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def recoveryPulses : List Pulse :=
  [⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩,
   ⟨⟨700800,306000,18734400⟩,18750000⟩]

def recoveryCert : CertPacket :=
  ⟨recoveryProblem,readPulse recoveryPulses,⟨37376,16320,999168⟩⟩

theorem recoveryAccepted : checkFlightGateInt recoveryCert = true := rfl

theorem recoveryTotals :
    (state recoveryCert 32).fuel = 466250000 ∧
    (state recoveryCert 32).dual = 466250000000000 := ⟨rfl,rfl⟩

end GFold

namespace GFold

def timedProblem : FlightProblem :=
  ⟨⟨16834150400,7350528000,198889267200⟩,⟨-90823680,-39657600,-858378240⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def timedPulses : List Pulse :=
  [⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨383104,167280,10241472⟩,10250000⟩,
   ⟨⟨534944,233580,14300592⟩,14312500⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794240,346800,21232320⟩,21250000⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨794824,347055,21247932⟩,21265625⟩,
   ⟨⟨779640,340425,20842020⟩,20859375⟩,
   ⟨⟨388360,169575,10381980⟩,10390625⟩]

def timedCert : CertPacket :=
  ⟨timedProblem,readPulse timedPulses,⟨37376,16320,999168⟩⟩

theorem timedAccepted : checkFlightGateInt timedCert = true := rfl

theorem timedTotals :
    (state timedCert 32).fuel = 486000000 ∧
    (state timedCert 32).dual = 486000000000000 := ⟨rfl,rfl⟩

end GFold

namespace GFold

/-- Bit-exact replay of continuous-time guard decisions for the six fixtures. -/
theorem hold_examples :
    checkContinuous benchmarkCert = true ∧ checkContinuous crosswindCert = true ∧
    checkContinuous constrainedCert = true ∧ checkContinuous varyingCert = true ∧
    checkContinuous recoveryCert = true ∧ checkContinuous timedCert = true ∧
    checkContinuous corruptedConeCert = false := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open SOCP Flight

theorem recovered_minima {α : Type} [OField α] :
    HoldGuarantee α recoveryCert ∧ HoldGuarantee α timedCert ∧
    (∀ s : Trajectory α, Feasible (mission recoveryCert) s →
      fuel (mission recoveryCert) (path recoveryCert) ≤ fuel (mission recoveryCert) s) ∧
    (∀ s : Trajectory α, Feasible (mission timedCert) s →
      fuel (mission timedCert) (path timedCert) ≤ fuel (mission timedCert) s) :=
  ⟨continuous_gate_soundness hold_examples.2.2.2.2.1,
    continuous_gate_soundness hold_examples.2.2.2.2.2.1,
    exactMinimum (checks recoveryAccepted) (by rw [recoveryTotals.1,recoveryTotals.2]; rfl),
    exactMinimum (checks timedAccepted) (by rw [timedTotals.1,timedTotals.2]; rfl)⟩

end GFold

/-! ## Redundant computation and full packet voting -/

namespace GFold

namespace Vote

/-- Each comparison is false if either lane is absent. -/
def pick (ab ac bc : Bool) : UInt32 :=
  if ab || ac then 0 else if bc then 1 else 3

def result (ab ac bc : Bool) (a b : UInt32) : UInt32 :=
  if ab || ac then a else if bc then b else 24

def output (lane status : UInt32) : UInt32 :=
  if status = 0 then lane else 3

theorem priority (ab ac bc : Bool) (a b : UInt32) :
    let i := pick ab ac bc
    let s := result ab ac bc a b
    (i = 0 ∧ s = a ∧ (ab = true ∨ ac = true)) ∨
    (i = 1 ∧ s = b ∧ bc = true) ∨ (i = 3 ∧ s = 24) := by
  cases ab with
  | true => exact .inl ⟨rfl,rfl,.inl rfl⟩
  | false =>
    cases ac with
    | true => exact .inl ⟨rfl,rfl,.inr rfl⟩
    | false =>
      cases bc with
      | true => exact .inr (.inl ⟨rfl,rfl,rfl⟩)
      | false => exact .inr (.inr ⟨rfl,rfl⟩)

theorem failed {s : UInt32} (h : s ≠ 0) (lane : UInt32) : output lane s = 3 := by
  unfold output
  split
  · next e => exact False.elim (h e)
  · rfl

/-- Same packet contents on the common input. Padding never enters this relation. -/
def Same (a b : CertPacket) : Prop :=
  a.problem = b.problem ∧ a.d = b.d ∧ ∀ k, k < 32 → a.control k = b.control k

/-- A nonzero gate status withholds the lane. Every successful return
agrees with a second lane and individually satisfies the flight theorem. -/
theorem sound {α : Type} [OField α] {a b c : CertPacket} {ab ac bc : Bool}
    {ga gb : UInt32} (hab : ab = true → Same a b) (hac : ac = true → Same a c)
    (hbc : bc = true → Same b c)
    (ha : ga = 0 → checkFlightGateInt a = true) (hb : gb = 0 → checkFlightGateInt b = true) :
    let status := result ab ac bc ga gb
    let lane := output (pick ab ac bc) status
    (status ≠ 0 ∧ lane = 3) ∨
    (status = 0 ∧ ((lane = 0 ∧ (Same a b ∨ Same a c) ∧ FlightGuarantee α a) ∨
      (lane = 1 ∧ Same b c ∧ FlightGuarantee α b))) := by
  by_cases e : result ab ac bc ga gb = 0
  · refine .inr ⟨e,?_⟩
    cases priority ab ac bc ga gb with
    | inl t =>
      exact .inl ⟨by rw [e,t.1]; rfl,
        t.2.2.elim (fun h => .inl (hab h)) (fun h => .inr (hac h)),
        flight_gate_soundness (ha (t.2.1.symm.trans e))⟩
    | inr t =>
      cases t with
      | inl u =>
        exact .inr ⟨by rw [e,u.1]; rfl,hbc u.2.2,
          flight_gate_soundness (hb (u.2.1.symm.trans e))⟩
      | inr u =>
        exact False.elim ((show (24 : UInt32) ≠ 0 from by decide) (u.2.symm.trans e))
  · exact .inl ⟨e,failed e _⟩

end Vote

end GFold

/-! ## Exact glide comparison in two machine words -/

namespace GFold

namespace Words

abbrev radix : Nat := 4294967296
abbrev width : Nat := 18446744073709551616

theorem regroup (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (congrArg (· + a*b) ih).trans (Nat.mul_add _ _ _).symm

theorem exchange (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [regroup,← regroup b,Nat.mul_comm b c,regroup c,regroup]

theorem erase (a : Nat) {b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem restore {a b : Nat} (h : b ≤ a) : b+(a-b) = a := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  rw [← e]
  have z (m : Nat) : m+k-m = k := by
    induction m with
    | zero => exact Nat.zero_add _
    | succ m ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]; exact ih
  rw [z]

theorem short {x n : Nat} (h : x < n) : x % n = x := by
  cases x with
  | zero => rfl
  | succ n' =>
    change (if n ≤ n'+1 then Nat.modCore (n'+1) n else n'+1) = n'+1
    split
    · next a => exact False.elim (Nat.not_le_of_gt h a)
    · rfl

theorem splitNat (x b : Nat) (hb : 0 < b) : x%b + b*(x/b) = x := by
  have invariant : ∀ t y (hy : y < t),
      Nat.modCore.go b hb t y hy + b * Nat.div.go b hb t y hy = y := by
    intro t
    induction t with
    | zero => intro y hy; exact False.elim (Nat.not_lt_zero _ hy)
    | succ n ih =>
      intro y hy
      rw [Nat.modCore.go,Nat.div.go]
      split
      · next h =>
        rw [Nat.mul_succ,← Nat.add_assoc,ih,Nat.add_comm,restore h]
      · rfl
  have e : Nat.modCore x b + b*(x/b) = x := by
    change Nat.modCore x b + b * Nat.div x b = x
    unfold Nat.modCore Nat.div
    split
    · apply invariant
    · contradiction
  cases Nat.lt_or_ge x b with
  | inl l =>
    rw [short l]
    have r : Nat.modCore x b = x := by
      unfold Nat.modCore; split
      · rw [Nat.modCore.go]; split
        · exact False.elim (Nat.not_le_of_gt l (by assumption))
        · rfl
      · contradiction
    rw [r] at e
    exact e
  | inr l =>
    cases x with
    | zero => exact False.elim (Nat.not_le_of_gt hb l)
    | succ n =>
      change (if b ≤ n+1 then Nat.modCore (n+1) b else n+1) + _ = n+1
      split
      · exact e
      · contradiction

end Words

end GFold

namespace GFold

namespace Words

/-- The two base-2^32 digits of a 64-bit magnitude. -/
def low (x : UInt64) := x.toUInt32.toUInt64
def high (x : UInt64) := (x.toNat / radix).toUInt64

theorem lowValue (x : UInt64) : (low x).toNat = x.toNat % radix := rfl

theorem quotientBound {x m b : Nat} (hb : 0 < b) (e : x < b*m) : x/b < m := by
  apply Nat.lt_of_not_ge
  intro u
  have t := Nat.le_trans (Nat.mul_le_mul_left b u) (Nat.le_add_left _ (x%b))
  rw [splitNat _ _ hb] at t
  exact Nat.not_le_of_gt e t

theorem highBound {x : UInt64} {t : Nat} (h : x.toNat < radix * t) : (high x).toNat < t := by
  have p := quotientBound (b := radix) (m := radix) (x := x.toNat) (by decide) x.toNat_lt
  change (x.toNat / radix) % width < t
  rw [short (Nat.lt_trans p (show radix < width from by decide))]
  exact quotientBound (by decide) h

theorem highValue (x : UInt64) : (high x).toNat = x.toNat / radix :=
  short (Nat.lt_trans (quotientBound (b := radix) (m := radix)
    (x := x.toNat) (by decide) x.toNat_lt) (by decide))

theorem lowBound (x : UInt64) : (low x).toNat < radix :=
  Nat.mod_lt _ (show 0 < radix from by decide)

theorem splitWord (x : UInt64) :
    (low x).toNat + radix * (high x).toNat = x.toNat := by
  rw [lowValue, highValue, splitNat _ _ (by decide)]

theorem addExact (x y : UInt64) (e : x.toNat + y.toNat < width) :
    (x+y).toNat = x.toNat + y.toNat := short e

theorem mulExact (x y : UInt64) (e : x.toNat * y.toNat < width) :
    (x*y).toNat = x.toNat * y.toNat := short e

theorem mulBelow {x y a b : Nat} (h : x < a) (k : y < b) : x * y < a * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left k (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

theorem packUnder {a b : Nat} (h : a < radix) (k : b < radix) :
    a + radix * b < width := by
  have v := Nat.add_lt_add_right h (radix * b)
  rw [Nat.add_comm radix, ← Nat.mul_succ] at v
  exact Nat.lt_of_lt_of_le v (Nat.mul_le_mul_left radix k)

theorem remainder {a b : Nat} (ha : a < width) :
    (a + width*b) % width = a := by
  let t := a + width*b
  have e := splitNat t width (by decide)
  have f : ∀ i j x y : Nat, x < width → i < j → x + width*i ≠ y + width*j := by
    intro i j x y hx hij eq
    have d := Nat.add_lt_add_right hx (width*i)
    rw [Nat.add_comm width,← Nat.mul_succ] at d
    have g := Nat.le_trans (Nat.mul_le_mul_left width hij) (Nat.le_add_left _ y)
    rw [eq] at d
    exact Nat.not_le_of_gt d g
  have g : t/width = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun h => f _ _ _ _ ha h e.symm
    · exact Nat.le_of_not_gt fun h => f _ _ _ _ (Nat.mod_lt _ (by decide)) h e
  rw [g] at e
  have u := congrArg (· - width*b) e
  change t % width + width*b - width*b = a + width*b - width*b at u
  have k (z q : Nat) : z+q-q = z := by
    induction q with
    | zero => rfl
    | succ q ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih
  rw [k,k] at u
  exact u

end Words

end GFold

namespace GFold

namespace Words

/-- Unsigned overflow is detected by comparing the result to one addend. -/
def carry (first result : UInt64) : UInt64 :=
  if result < first then 1 else 0

theorem carrySmall (a b : UInt64) : (carry a b).toNat ≤ 1 := by
  unfold carry
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem overflow {a b : Nat} (hb : b < width) (k : width ≤ a+b) :
    a + b - width < a := by
  apply Nat.lt_of_not_ge
  intro t
  have v := Nat.add_le_add_left t width
  rw [restore k,Nat.add_comm width] at v
  exact Nat.not_le_of_gt hb (erase a v)

theorem carryRule (x y : UInt64) :
    (x+y).toNat + width * (carry x (x+y)).toNat = x.toNat+y.toNat := by
  cases Nat.lt_or_ge (x.toNat + y.toNat) width with
  | inl h =>
    have t := addExact x y h
    have e : ¬ x+y < x := by
      intro hx
      have u := UInt64.lt_iff_toNat_lt.mp hx
      rw [t] at u
      exact Nat.not_le_of_gt u (Nat.le_add_right ..)
    unfold carry
    split
    · contradiction
    · exact t
  | inr h =>
    let r := x.toNat + y.toNat - width
    have sr : r < x.toNat := overflow y.toNat_lt h
    have f : x.toNat+y.toNat = r+width*1 := by
      rw [Nat.mul_one,Nat.add_comm r,restore h]
    have b : (x+y).toNat = r := by
      change (x.toNat + y.toNat) % width = r
      rw [f,remainder (Nat.lt_trans sr x.toNat_lt)]
    have hit : x+y < x := UInt64.lt_iff_toNat_lt.mpr (by rw [b]; exact sr)
    unfold carry
    split
    · rw [b]; exact f.symm
    · contradiction

def upperSum (hi1 hi2 lo1 lo2 : UInt64) : UInt64 :=
  hi1 + hi2 + carry lo1 (lo1+lo2)

def unpack (hi lo : UInt64) : Nat := lo.toNat + width * hi.toNat

theorem addHi (a b t : UInt64) (h : a.toNat+b.toNat+t.toNat < width) :
    (a+b+t).toNat = a.toNat+b.toNat+t.toNat := by
  have k := addExact a b (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  rw [addExact _ _ (by rw [k]; exact h),k]

theorem addWords (a b x y : UInt64)
    (h : a.toNat + b.toNat + 1 < width) :
    unpack (upperSum a b x y) (x+y) = unpack a x + unpack b y := by
  have r := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (carrySmall x (x+y)) (a.toNat + b.toNat)) h
  unfold unpack upperSum
  rw [addHi _ _ _ r,Nat.mul_add,Nat.mul_add,Nat.add_comm (width*a.toNat+_),
    ← Nat.add_assoc,carryRule]
  rw [← Nat.add_assoc,Nat.add_right_comm x.toNat, Nat.add_assoc]

end Words

end GFold

namespace GFold

namespace Words

def middle (x : UInt64) : UInt64 := 2 * high x * low x

def upperHalf (v : UInt64) : UInt64 := 4294967296 * v

def squareLow (x : UInt64) : UInt64 :=
  low x * low x + upperHalf (middle x)

def squareHigh (x : UInt64) : UInt64 :=
  upperSum (high x * high x) (high (middle x)) (low x * low x) (upperHalf (middle x))

theorem lifted (q : UInt64) :
    unpack (high q) (upperHalf q) = radix * q.toNat := by
  have t : radix * q.toNat = radix * (low q).toNat + width * (high q).toNat := by
    calc
      _ = radix * ((low q).toNat + radix * (high q).toNat) :=
        congrArg (radix * ·) (splitWord q).symm
      _ = _ := (Nat.mul_add ..).trans
        (congrArg (radix * (low q).toNat + ·) (regroup radix radix (high q).toNat).symm)
  have v : radix * (low q).toNat < width := Nat.mul_lt_mul_of_pos_left
    (lowBound q) (show 0 < radix from by decide)
  unfold unpack
  change (radix * q.toNat) % width + width * (high q).toNat = _
  rw [t,remainder v]

abbrev SafePosition (a : UInt64) := a.toNat < 36028797018963968

theorem upperDigit {x : UInt64} (h : SafePosition x) : (high x).toNat < 8388608 :=
  highBound (t := 8388608) h

theorem middleExact {x : UInt64} (h : SafePosition x) :
    (middle x).toNat = 2 * (high x).toNat * (low x).toNat := by
  have r : 2 * (high x).toNat < 16777216 :=
    Nat.mul_lt_mul_of_pos_left (upperDigit h) (show 0 < 2 from by decide)
  have e : ((2 : UInt64)*high x).toNat = 2 * (high x).toNat :=
    mulExact _ _ (Nat.lt_trans r (by decide))
  have a : ((2 : UInt64)*high x).toNat < 16777216 := e.symm ▸ r
  exact (mulExact _ _ (Nat.lt_trans (mulBelow a (lowBound x)) (by decide))).trans
    (congrArg (· * (low x).toNat) e)

theorem lowSquared (x : UInt64) :
    (low x * low x).toNat = (low x).toNat * (low x).toNat :=
  mulExact _ _ (mulBelow (lowBound x) (lowBound x))

theorem highSquared {x : UInt64} (h : SafePosition x) :
    (high x * high x).toNat = (high x).toNat * (high x).toNat :=
  mulExact _ _ (Nat.lt_trans (mulBelow (upperDigit h) (upperDigit h)) (by decide))

theorem beforeCarry {x : UInt64} (h : SafePosition x) :
    (high x * high x).toNat + (high (middle x)).toNat + 1 < 140737488355328 := by
  have t : (high (middle x)).toNat < radix := highBound (t := radix) (x := middle x) (middle x).toNat_lt
  rw [highSquared h]
  have z := Nat.add_le_add (Nat.le_of_lt (mulBelow (upperDigit h) (upperDigit h))) (Nat.le_of_lt t)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right z 1) (by decide)

theorem topRange {x : UInt64} (h : SafePosition x) :
    (squareHigh x).toNat < 140737488355328 := by
  have u := Nat.add_le_add_left (carrySmall (low x * low x) (squareLow x))
    ((high x*high x).toNat+(high (middle x)).toNat)
  have k := Nat.lt_of_le_of_lt u (beforeCarry h)
  exact (addHi _ _ _ (Nat.lt_trans k (show 140737488355328 < width from by decide))).symm ▸ k

end Words

end GFold

namespace GFold

namespace Words

theorem binomial (a b r : Nat) :
    a*a + r*r*(b*b) + r*(2*b*a) = (a+r*b)*(a+r*b) := by
  have t : 2*b = b+b := by rw [Nat.mul_comm,Nat.mul_two]
  rw [t, Bounded.times_right b b, Nat.mul_add,← regroup r b,exchange r r b b,
    Bounded.times_right a, Nat.mul_add a, Nat.mul_add (r*b), Nat.mul_comm a (r*b),
    Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (r*b*(r*b)),Nat.add_comm (r*b*(r*b))]

/-- The two-word computation agrees with squaring an unbounded magnitude. -/
theorem square_exact {x : UInt64} (h : SafePosition x) :
    unpack (squareHigh x) (squareLow x) = x.toNat*x.toNat := by
  have p := Nat.lt_trans (beforeCarry h) (show 140737488355328 < width from by decide)
  unfold squareHigh squareLow
  rw [addWords _ _ _ _ p,lifted,middleExact h]
  change (low x*low x).toNat + width * (high x*high x).toNat + _ = _
  rw [lowSquared,highSquared h]
  exact (binomial (low x).toNat (high x).toNat radix).trans
    (congrArg (fun z => z*z) (splitWord x))

end Words

end GFold

namespace GFold

namespace Words

def wideLE (a b x y : UInt64) : Bool :=
  if a < b then true else if b < a then false else if x ≤ y then true else false

theorem leading {a b : UInt64} (h : a < b) (x y : UInt64) : unpack a x < unpack b y := by
  have t := Nat.add_lt_add_right x.toNat_lt (width*a.toNat)
  change x.toNat + width*a.toNat < width + width*a.toNat at t
  rw [Nat.add_comm width,← Nat.mul_succ] at t
  exact Nat.lt_of_lt_of_le t (Nat.le_trans
    (Nat.mul_le_mul_left width (UInt64.lt_iff_toNat_lt.mp h)) (Nat.le_add_left _ y.toNat))

theorem compareWords (a b x y : UInt64) :
    wideLE a b x y = true ↔ unpack a x ≤ unpack b y := by
  unfold wideLE
  split
  · next h => exact ⟨fun _ => Nat.le_of_lt (leading h _ _), fun _ => rfl⟩
  · next h =>
      split
      · next t => exact ⟨fun e => (by cases e),fun v => False.elim (Nat.not_le_of_gt (leading t _ _) v)⟩
      · next t =>
          have e := Nat.le_antisymm
            (Nat.le_of_not_gt fun p => t (UInt64.lt_iff_toNat_lt.mpr p))
            (Nat.le_of_not_gt fun p => h (UInt64.lt_iff_toNat_lt.mpr p))
          unfold unpack
          rw [e]
          split
          · next v =>
              exact ⟨fun _ => Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp v) _,fun _ => rfl⟩
          · next v =>
              refine ⟨fun f => (by cases f), fun q => False.elim (v ?_)⟩
              rw [Nat.add_comm x.toNat,Nat.add_comm y.toNat] at q
              exact UInt64.le_iff_toNat_le.mpr (erase _ q)

end Words

end GFold

namespace GFold

namespace Words

def pairLow (x y : UInt64) := squareLow x + squareLow y

def pairHigh (x y : UInt64) :=
  upperSum (squareHigh x) (squareHigh y) (squareLow x) (squareLow y)

def positionOK (x y z : UInt64) : Bool :=
  wideLE (pairHigh x y) (squareHigh z) (pairLow x y) (squareLow z)

theorem pair_exact {x y : UInt64} (hx : SafePosition x) (hy : SafePosition y) :
    unpack (pairHigh x y) (pairLow x y) = x.toNat*x.toNat + y.toNat*y.toNat := by
  have t := Nat.add_le_add (Nat.le_of_lt (topRange hx)) (Nat.le_of_lt (topRange hy))
  have p := Nat.lt_of_le_of_lt (Nat.add_le_add_right t 1)
    (show 140737488355328+140737488355328+1 < width from by decide)
  unfold pairHigh pairLow
  rw [addWords _ _ _ _ p,square_exact hx,square_exact hy]

/-- The gate supplies magnitudes after multiplying by the glide coefficients.
The separate height sign test precedes this comparison. -/
theorem position_check_exact {x y z : UInt64}
    (hx : SafePosition x) (hy : SafePosition y) (hz : SafePosition z) :
    positionOK x y z = true ↔ x.toNat*x.toNat + y.toNat*y.toNat ≤ z.toNat*z.toNat := by
  have p := compareWords (pairHigh x y) (squareHigh z) (pairLow x y) (squareLow z)
  rw [pair_exact hx hy,square_exact hz] at p
  exact p

end Words

end GFold

/-! ## Continuous-time guarantees for the diversion cases -/

namespace GFold

theorem divert_full_holds {α : Type} [OField α] :
    HoldGuarantee α benchmarkCert ∧ HoldGuarantee α crosswindCert ∧
    HoldGuarantee α constrainedCert ∧ HoldGuarantee α varyingCert :=
  ⟨continuous_gate_soundness hold_examples.1,
    continuous_gate_soundness hold_examples.2.1,
    continuous_gate_soundness hold_examples.2.2.1,
    continuous_gate_soundness hold_examples.2.2.2.1⟩

end GFold

/-! ## Existence and uniqueness of physical magnitudes -/

namespace GFold.Magnitude

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

/-- Bisect the interval [x/b, b] and keep the midpoint as the new
upper endpoint. Every denominator used below is strictly positive. -/
def quotient (x b : α) := x * inv b

def bisect (x b : α) := (quotient x b + b) * inv (1 + 1)

def upperEnd (x : α) : Nat → α
  | 0 => x + 1
  | k+1 => bisect x (upperEnd x k)

def Above (x b : α) : Prop := 0 < b ∧ x ≤ sq b

theorem positiveTwo : (0 : α) < 1 + 1 :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le_one)

theorem low_product {x b : α} (hb : 0 < b) : quotient x b * b = x := by
  unfold quotient
  rw [mul_assoc, mul_comm (inv b), mul_inv b (ne_zero_of_pos hb), mul_one]

theorem low_nonnegative {x b : α} (hx : 0 ≤ x) (hb : 0 < b) : 0 ≤ quotient x b :=
  mul_nonneg hx (le_of_lt (recipPos hb))

theorem low_le {x b : α} (h : Above x b) : quotient x b ≤ b := by
  apply le_of_mul_le_mul_left _ h.1
  rw [mul_comm b, low_product h.1]
  exact h.2

theorem low_square {x b : α} (hx : 0 ≤ x) (h : Above x b) : sq (quotient x b) ≤ x := by
  have u := mul_le_mul_left (low_le h) (low_nonnegative hx h.1)
  rw [low_product h.1] at u
  exact u

theorem midpoint_twice (x b : α) : bisect x b + bisect x b = quotient x b + b := by
  have t := mul_inv _ (ne_zero_of_pos (positiveTwo (α := α)))
  rw [add_mul, one_mul] at t
  unfold bisect
  rw [← mul_add, t, mul_one]

theorem midpoint_error {x b : α} (hb : 0 < b) :
    sq (bisect x b) - x = sq (bisect x b - quotient x b) := by
  have t : twiceProd (bisect x b) (quotient x b) = x + sq (quotient x b) := by
    unfold twiceProd
    rw [← add_mul, midpoint_twice, add_mul, mul_comm b, low_product hb, add_comm]
    rfl
  rw [sq_sub, t, sub_cancel_right]

theorem above_step {x b : α} (hx : 0 ≤ x) (h : Above x b) : Above x (bisect x b) := by
  have a := lt_of_lt_of_le h.1 (le_add_of_nonneg_left (low_nonnegative hx h.1))
  refine ⟨mul_pos a (recipPos positiveTwo), le_of_sub_nonneg ?_⟩
  rw [midpoint_error h.1]
  exact sq_nonneg _

theorem above_all {x : α} (hx : 0 ≤ x) (n : Nat) : Above x (upperEnd x n) := by
  induction n with
  | zero =>
    have b : 1 ≤ x+1 := le_add_of_nonneg_left hx
    have e := lt_of_lt_of_le zero_lt_one b
    have p := mul_le_mul_left b (le_of_lt e)
    rw [mul_one] at p
    exact ⟨e, le_trans (le_add_of_nonneg_right zero_le_one) p⟩
  | succ n ih => exact above_step hx ih

end GFold.Magnitude

namespace GFold.Magnitude

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

theorem midpoint_le {x b : α} (h : Above x b) : bisect x b ≤ b := by
  apply le_of_mul_le_mul_left _ positiveTwo
  rw [add_mul, one_mul, midpoint_twice, add_mul, one_mul]
  exact add_le_add_right (low_le h) b

theorem error_shrinks {x b : α} (hx : 0 ≤ x) (h : Above x b) :
    (sq (bisect x b) - x) + (sq (bisect x b) - x) ≤ sq b - x := by
  have v := le_trans (subLe (x := bisect x b) (low_nonnegative hx h.1)) (midpoint_le h)
  have e := mul_le_mul_left v (sub_nonneg (low_le h))
  rw [sub_mul b (quotient x b) b, low_product h.1] at e
  rw [midpoint_error h.1]
  unfold sq
  rw [← add_mul, sum_differences, midpoint_twice, add_comm (quotient x b) b, sub_cancel_right]
  exact e

theorem low_error {x b : α} (h : Above x b) :
    x - sq (quotient x b) ≤ sq b - x := by
  have e := mul_le_mul_left (low_le h) (sub_nonneg (low_le h))
  rw [sub_mul, sub_mul, mul_comm b (quotient x b), low_product h.1] at e
  exact e

/-- A common lower bound for errors that at least halve is nonpositive. -/
theorem vanishing (full : Complete α) {r : Nat → α} {z : α}
    (shrink : ∀ i, r (i+1) + r (i+1) ≤ r i) (lb : ∀ i, z ≤ r i) : z ≤ 0 := by
  obtain ⟨a, upper, close⟩ :=
    full (fun i => -r i) ⟨-z, fun i => negLe (lb i)⟩
  have t : a ≤ a + a := by
    apply supBound close
    intro i
    have e := negLe (shrink i)
    rw [neg_add_distrib] at e
    exact le_trans e (add_le_add (upper (i+1)) (upper (i+1)))
  have b := add_le_add_left t (-a)
  rw [← add_assoc, neg_add, zero_add] at b
  have u := negLe (le_trans b (supBound close (fun i => negLe (lb i))))
  rw [neg_neg, negZero] at u
  exact u

theorem nonpositive_difference {x y : α} (h : x - y ≤ 0) : x ≤ y := by
  have e := add_le_add_right h y
  rw [sub_add_cancel, zero_add] at e
  exact e

theorem exact_at_limit (full : Complete α) {x y : α} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : ∀ n, quotient x (upperEnd x n) ≤ y) (hi : ∀ n, y ≤ upperEnd x n) :
    sq y = x := by
  let r := fun n => sq (upperEnd x n) - x
  have e : ∀ n, r (n+1) + r (n+1) ≤ r n := fun n => error_shrinks hx (above_all hx n)
  apply le_antisymm
  · exact nonpositive_difference (vanishing full e
      (fun i => add_le_add_right (sq_mono (hi i) hy) (-x)))
  · apply nonpositive_difference
    apply vanishing full e
    intro i
    have h := above_all hx i
    exact le_trans (subReverse (sq_mono (lo i) (low_nonnegative hx h.1)) x) (low_error h)

end GFold.Magnitude

namespace GFold.Mass

open OField

variable {α : Type} [OField α]

open Flight Magnitude

theorem magnitude_unique {u v : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : sq u = sq v) : u = v :=
  le_antisymm (le_of_sq_le_sq hv (by rw [e]; exact le_refl _))
    (le_of_sq_le_sq hu (by rw [e]; exact le_refl _))

/-- The nonnegative magnitude exists and is unique in a complete ordered field.
Only the least-upper-bound property for bounded sequences is used. -/
theorem nonnegative_magnitude (full : Complete α) {x : α} (hx : 0 ≤ x) :
    ∃ y, 0 ≤ y ∧ sq y = x ∧ ∀ u, 0 ≤ u → sq u = x → u = y := by
  let a := fun n => quotient x (upperEnd x n)
  have bound : ∀ i j, a i ≤ upperEnd x j := by
    intro i j
    have e := above_all hx j
    exact le_of_sq_le_sq (le_of_lt e.1) (le_trans (low_square hx (above_all hx i)) e.2)
  obtain ⟨y, lo, close⟩ := full a ⟨upperEnd x 0, fun i => bound i 0⟩
  have t := le_trans (low_nonnegative hx (above_all hx 0).1) (lo 0)
  have e := exact_at_limit full hx t lo (fun j => supBound close (fun i => bound i j))
  exact ⟨y, t, e, fun _ h w => magnitude_unique h t (w.trans e.symm)⟩

/-- Finite selection uses one additional witness per interval. Values of
the result outside the requested prefix are immaterial. -/
theorem finite_magnitudes (full : Complete α) (s : Nat → α)
    (hs : ∀ i, 0 ≤ s i) (n : Nat) :
    ∃ q : Nat → α, ∀ k, k < n → 0 ≤ q k ∧ sq (q k) = s k := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨v, hv, e, _⟩ := nonnegative_magnitude full (hs n)
    refine ⟨fun i => cond (decide (i < n)) (q i) v, ?_⟩
    intro k hk
    change 0 ≤ cond (decide (k < n)) (q k) v ∧ sq (cond (decide (k < n)) (q k) v) = s k
    cases t : decide (k < n) with
    | true => exact hq k (of_decide_eq_true t)
    | false =>
      have d := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt (of_decide_eq_false t))
      subst k
      exact ⟨hv, e⟩

theorem exact_rate_exists (full : Complete α) (c : CertPacket) :
    ∃ q : Nat → α, ExactRate c q :=
  finite_magnitudes full (fun k => normSq ((path c).j k).u) (fun _ => normSq_nonneg _) 32

theorem exact_rate_unique {c : CertPacket} {q r : Nat → α} (hq : ExactRate c q) (hr : ExactRate c r)
    {k : Nat} (hk : k < 32) : q k = r k :=
  magnitude_unique (hq k hk).1 (hr k hk).1 ((hq k hk).2.trans (hr k hk).2.symm)

end GFold.Mass

/-! ## A relative bound for the mass of propellant -/

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

def Approaches (s : Nat → α) (v : α) : Prop :=
  (∀ a, a < v → ∃ N, ∀ n, N ≤ n → a < s n) ∧
  (∀ b, v < b → ∃ N, ∀ n, N ≤ n → s n < b)

theorem strictShift {a b : α} (e : a < b) (x : α) : x+a < x+b :=
  lt_iff.mpr ⟨add_le_add_left (le_of_lt e) _,fun t => ne_of_lt e (add_left_cancel t)⟩

theorem interior {a b : α} (e : a < b) : ∃ t, a < t ∧ t < b := by
  let d : α := 1+1
  let t := inv d * (a+b)
  have p : 0 < d := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le_one)
  have s : d*t = a+b := by
    unfold t; rw [← mul_assoc, mul_inv _ (ne_zero_of_pos p),one_mul]
  have two (x : α) : d*x = x+x := by unfold d; rw [add_mul,one_mul]
  refine ⟨t, removeScale p ?_,removeScale p ?_⟩
  · rw [s,two]; exact strictShift e _
  · rw [s,two,add_comm a]; exact strictShift e _

theorem compareLimits {a b : α} {s r : Nat → α}
    (hs : Approaches s a) (hr : Approaches r b) (e : ∀ n, s n ≤ r n) : a ≤ b := by
  cases le_or_gt a b with
  | inl t => exact t
  | inr t =>
    obtain ⟨c,u,v⟩ := interior t
    obtain ⟨m,hm⟩ := hs.1 c v
    obtain ⟨n,hn⟩ := hr.2 c u
    have q := le_trans (le_of_lt (hm (m+n) (Nat.le_add_right ..))) (e (m+n))
    exact False.elim (not_le_of_lt (hn (m+n) (Nat.le_add_left ..)) q)

theorem scaleLimit {v : α} {s : Nat → α} (h : Approaches s v)
    {x : α} (p : 0 < x) : Approaches (fun n => x*s n) (x*v) := by
  have clear (y : α) : x * (inv x * y) = y := by
    rw [← mul_assoc,mul_inv _ (ne_zero_of_pos p),one_mul]
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := h.1 (inv x*a) (removeScale p (by rw [clear]; exact ha))
    refine ⟨n,fun i hi => ?_⟩
    have t := mul_lt_mul_left (hn i hi) p
    rw [clear] at t
    exact t
  · intro a ha
    obtain ⟨n,hn⟩ := h.2 (inv x*a) (removeScale p (by rw [clear]; exact ha))
    refine ⟨n,fun i hi => ?_⟩
    have t := mul_lt_mul_left (hn i hi) p
    rw [clear] at t
    exact t

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem contra {a b : α} (e : a < b) : 1 - b < 1 - a :=
  strictShift (flipLt e) _

theorem involution (x : α) : 1 - (1 - x) = x := by
  rw [SOCP.sub_reverse,add_comm,add_sub_cancel]

theorem fractionLimit {x v : α} (e : ExpNeg x v) :
    Approaches (fun n => 1-trunc x n 0) (1-v) := by
  constructor
  · intro a ha
    have q := contra ha
    rw [involution] at q
    obtain ⟨n,hn⟩ := e.2 _ q
    refine ⟨n,fun i hi => ?_⟩
    have t := contra (hn i hi)
    rw [involution] at t
    exact t
  · intro a ha
    have q := contra ha
    rw [involution] at q
    obtain ⟨n,hn⟩ := e.1 _ q
    refine ⟨n,fun i hi => ?_⟩
    have t := contra (hn i hi)
    rw [involution] at t
    exact t

theorem fractionStep (x : α) (n : Nat) :
    1 - trunc x (n+1) 0 = x * trunc x n 1 := by
  have t := mul_inv _ (ne_zero_of_pos (zero_lt_one (α := α)))
  rw [one_mul] at t
  rw [trunc,involution]
  change x * inv (ofInt 1) * trunc x n 1 = _
  rw [ofInt_one,t,mul_one]

theorem fractionMono {x y u v : α}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : Small y) (e : ExpNeg x u) (f : ExpNeg y v) :
    1-u ≤ 1-v :=
  compareLimits (fractionLimit e) (fractionLimit f)
    (fun n => subReverse (decreasing hx h hy n 0) 1)

/-- The amount expelled per unit of log-mass loss decreases as the loss
increases. The comparison uses no division by the mass fractions. -/
theorem fractionRatio {x y u v : α}
    (hx : 0 < x) (h : x ≤ y) (hy : Small y) (e : ExpNeg x u) (f : ExpNeg y v) :
    x*(1-v) ≤ y*(1-u) := by
  apply compareLimits (scaleLimit (fractionLimit f) hx)
    (scaleLimit (fractionLimit e) (lt_of_lt_of_le hx h))
  intro n
  cases n with
  | zero =>
    change x*(1-1) ≤ y*(1-1)
    rw [sub_self,mul_zero,mul_zero]; exact le_refl _
  | succ n =>
    rw [fractionStep,fractionStep,← mul_assoc,← mul_assoc,mul_comm y x]
    exact mul_le_mul_left (decreasing (le_of_lt hx) h hy n 1)
      (mul_nonneg (le_of_lt hx) hy.1)

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

theorem fractionPositive {x u : α} (p : 0 < x) (h : Small x) (e : ExpNeg x u) :
    0 < 1-u := by
  have t := subReverse (limitBracket h e 1).2 1
  change 1-trunc x 2 0 ≤ _ at t
  rw [fractionStep] at t
  exact lt_of_lt_of_le (mul_pos p
    (lt_of_lt_of_le p (le_trans (halfRange h) (truncRange h 1 1).1))) t

theorem scaledGap {x y : α} (h : Within y x) {m : α} (p : 0 < m) :
    Within (m*y) (m*x) := by
  have t := mul_lt_mul_left h.2.2 p
  rw [swap_scale,mul_sub] at t
  exact ⟨mul_pos p h.1,mul_le_mul_left h.2.1 (le_of_lt p),t⟩

theorem tighten {x y a b : α} (g : Within y x) (p : 0 < a) (l : a ≤ b)
    (r : x*b ≤ y*a) : Within b a := by
  have s := add_le_add_right r (-(x*a))
  change x*b - x*a ≤ y*a - x*a at s
  rw [← mul_sub,← sub_mul] at s
  have q := mul_le_mul_left s (embedNonneg (n := 10000) (by decide))
  rw [swap_scale,← mul_assoc (ofInt 10000)] at q
  have t := mul_lt_mul_left g.2.2 p
  rw [mul_comm a,mul_comm a x] at t
  exact ⟨p,l,removeScale g.1 (lt_of_le_of_lt q t)⟩

/-- Relative accuracy transfers from log-mass loss to actual expelled
propellant, at any positive initial mass. -/
theorem propellant_gap {x y u v m : α} (g : Within y x) (h : Small y)
    (e : ExpNeg x u) (f : ExpNeg y v) (hm : 0 < m) :
    Within (m*(1-v)) (m*(1-u)) :=
  scaledGap (tighten g (fractionPositive g.1
    (subinterval h (le_of_lt g.1) g.2.1) e)
    (fractionMono (le_of_lt g.1) g.2.1 h e f) (fractionRatio g.1 g.2.1 h e f)) hm

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

def logLoss (c : CertPacket) (q : Nat → α) := massCost (model c.problem) * sum q 32

def lowerLoss (c : CertPacket) : α :=
  massCost (model c.problem) * dualValue (mission c) (dual c)

theorem lossBounded {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q) :
    Small (logLoss c q) := by
  have p := h.massDomain (α := α) (Nat.le_refl 32)
  have b := mul_le_mul_left (tickTotals h r (Nat.le_refl 32)).2 (le_of_lt zScalePos)
  rw [costScale c.problem] at b
  exact subinterval (smallDelta p.1 p.2)
    (mul_nonneg (le_of_lt (massCostPos _)) (sum_nonneg fun k hk => (r k hk).1.1)) b

theorem normGap {c : CertPacket} (pass : checkFlightGateInt c = true) {q : Nat → α} (r : ExactRate c q) :
    Within (logLoss c q) (lowerLoss c) :=
  scaledGap (norm_within pass q (fun k hk => ⟨(r k hk).1,(r k hk).2.symm⟩))
    (massCostPos c.problem)

theorem logEnd (c : CertPacket) (q : Nat → α) :
    dropAt c q 31 dt = logLoss c q := by
  unfold logLoss
  change _ = massCost _ * (sum q 31 + q 31)
  rw [mul_add]; rfl

theorem normTilt {c : CertPacket} (h : Checked c) {q : Nat → α} (r : Rates c q)
    {k : Nat} (hk : k < 32) :
    (model c.problem).tiltP * q k ≤
      (model c.problem).tiltQ * ((path c).j k).u.z := by
  have t := (parameters (α := α) h).tiltP
  exact le_trans (mul_le_mul_left (r k hk).2 (le_of_lt t))
    (tiltSI (f := state c k) (h.interval k hk).2.1)

/-- This lower bound applies even to trajectories with different
positions or throttle histories. Only the velocity data matter. -/
theorem massLower {c : CertPacket} (h : Checked c) {u : α} (e : ExpNeg (lowerLoss c) u)
    {s : Trajectory α} (initial : (s.x 0).v = (mission c).start.v)
    (final : (s.x 32).v = origin α) (dyn : ∀ k, k < 32 →
      (s.x (k+1)).v = velocityStep dt (model c.problem).gravity (s.x k).v (s.j k).u)
    (q : Nat → α) (cone : ∀ k, k < 32 → InCone3 (s.j k).u (q k))
    (d : Small (logLoss c q)) {v m₀ : α} (f : ExpNeg (logLoss c q) v) (p : 0 < m₀) :
    m₀*(1-u) ≤ m₀*(1-v) := by
  have a := velocity_lower (t := s) h initial final dyn q cone
  have z := le_of_lt (massCostPos (α := α) c.problem)
  have x := mul_nonneg z (le_of_lt (dualPositive (α := α) h))
  exact mul_le_mul_left (fractionMono x (mul_le_mul_left a z) d e f) (le_of_lt p)

end Mass

end GFold

namespace GFold

namespace Mass
open OField Flight

variable {α : Type} [OField α]

open SOCP

theorem dryDomain {c : CertPacket} (h : Checked c) {q : Nat → α}
    (a : ∀ k, k < 32 → 0 ≤ q k)
    (b : (mission c).dry ≤ (mission c).start.z - logLoss c q) : Small (logLoss c q) := by
  have t := subReverse b (mission c).start.z
  rw [sub_reverse,add_comm,add_sub_cancel] at t
  change _ ≤ (point c.problem (launch c.problem)).z - zScale * ofInt c.problem.dry at t
  rw [launchZ,← mul_sub,← embedSub] at t
  have x := le_trans t (deltaOrder (ofInt_le h.start.1.2.2.2.2.2))
  have p := mul_nonneg (le_of_lt (massCostPos c.problem)) (sum_nonneg a)
  exact subinterval (smallDelta (embedNonneg (by decide)) (le_refl _)) p x

/-- Conditions for an independent competitor in the physical model.
No glide restriction or linearized throttle approximation is necessary
for the lower bound. -/
structure Competes (c : CertPacket) (s : Trajectory α) (q : Nat → α) : Prop where
  initial : (s.x 0).v = (mission c).start.v
  final : (s.x 32).v = origin α
  dyn : ∀ k, k < 32 → (s.x (k+1)).v =
    velocityStep dt (model c.problem).gravity (s.x k).v (s.j k).u
  cone : ∀ k, k < 32 → InCone3 (s.j k).u (q k)
  reserve : (mission c).dry ≤ (mission c).start.z - logLoss c q

theorem normCompetes {c : CertPacket} (h : Checked c) {q : Nat → α} (r : ExactRate c q) :
    Competes c (path c) q := by
  have a := normRates h r
  have d := dryBetween h a (k := 31) (by decide) (le_of_lt dtPos) (le_refl _)
  rw [logEnd] at d
  exact ⟨rfl,(feasible h).velocity,accepted_velocity c,fun k hk => (a k hk).1,d⟩

theorem lowerForAll {c : CertPacket} (h : Checked c) {u : α} (e : ExpNeg (lowerLoss c) u)
    {s : Trajectory α} {q : Nat → α} (k : Competes c s q) {v m₀ : α}
    (f : ExpNeg (logLoss c q) v) (p : 0 < m₀) : m₀*(1-u) ≤ m₀*(1-v) :=
  massLower h e k.initial k.final k.dyn q k.cone
    (dryDomain h (fun i hi => (k.cone i hi).1) k.reserve) f p

end Mass

end GFold

namespace GFold

open OField SOCP Flight Mass

/-- All rates and costs in this theorem use the actual control magnitude.
The comparison covers every 32-step velocity history obeying the same
time, gravity and reserve conditions. -/
structure PhysicalResult {α : Type} [OField α] (c : CertPacket) (q : Nat → α)
    (u v : α) : Prop where
  arcs : HoldGuarantee α c
  magnitude : ExactRate c q
  unique : ∀ r, ExactRate c r → ∀ k, k < 32 → r k = q k
  candidate : Competes c (path c) q
  pointing : ∀ k, k < 32 → (model c.problem).tiltP * q k ≤
      (model c.problem).tiltQ * ((path c).j k).u.z
  interval : ∀ k, k < 32 → ∀ t : α, 0 ≤ t → t ≤ dt →
    (mission c).dry ≤ (mission c).start.z - dropAt c q k t ∧
    ∃ w, ExpNeg (dropAt c q k t) w ∧ ∀ m, 0 < m → PhysicalForce c k m w
  lowerRatio : ExpNeg (lowerLoss c) u
  endpointRatio : ExpNeg (logLoss c q) v
  precision : ∀ m, 0 < m → Within (m*(1-v)) (m*(1-u))
  lower : ∀ s : Trajectory α, ∀ r, Competes c s r → ∀ w, ExpNeg (logLoss c r) w →
    ∀ m, 0 < m → m*(1-u) ≤ m*(1-w)

/-- Existence of the physical trajectory and its relative propellant
certificate in an order-complete field. No radical operation is required. -/
theorem continuous_physical_cost {α : Type} [OField α] {c : CertPacket}
    (pass : checkContinuous c = true) (full : Complete α) :
    ∃ q, ∃ u v : α, PhysicalResult c q u v := by
  have g := continuous_gate_soundness (α := α) pass
  have h := (holdChecks pass).basic
  obtain ⟨q,r⟩ := exact_rate_exists full c
  have a := g.actual q r
  have b := normGap (unpackAnd pass).1 r
  have s := lossBounded h a
  obtain ⟨u,e,_⟩ := exponential full (subinterval s (le_of_lt b.1) b.2.1)
  obtain ⟨v,f,_⟩ := exponential full s
  refine ⟨q,u,v,g,r,fun _ e _ hk => exact_rate_unique e r hk,normCompetes h r,
    fun _ hk => normTilt h a hk,?_,e,f,fun _ p => propellant_gap b s e f p,
    fun _ _ z _ w _ p => lowerForAll h e z w p⟩
  intro k hk t ht he
  have m := g.burn q a k hk t ht he
  obtain ⟨w,z,_⟩ := m.2.2 full
  exact ⟨m.1,w,z,m.2.1 w z⟩

end GFold

/-! ## Polar projection and the signed integer rounding rule -/

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

def diff (x y : Vec3 α) : Vec3 α := ⟨x.x - y.x, x.y - y.y, x.z - y.z⟩

/-- The polar candidate is (b, -h). -/
def distance (a : Vec3 α) (t : α) (b : Vec3 α) (h : α) :=
  normSq (diff a b) + sq (t + h)

def Closest (a : Vec3 α) (t : α) (b : Vec3 α) (h : α) : Prop :=
  InCone3 b h ∧ ∀ z q, InCone3 z q →
    distance a t b h + (normSq (diff b z) + sq (q - h)) ≤ distance a t z q

theorem polar_iff (b : Vec3 α) (h : α) :
    InCone3 b h ↔ ∀ z q, InCone3 z q → dot b z ≤ h * q := by
  refine ⟨fun hb _ _ e => (lorentz3 hb e).1, ?_⟩
  intro u
  apply (lorentz3_iff b h).mpr
  intro z q e
  have v : InCone3 (times (-1) z) q := by
    refine ⟨e.1, ?_⟩
    rw [norm_times, sq_neg, sq_one, one_mul]
    exact e.2
  have p := sub_nonneg (u _ _ v)
  rw [dot_times, neg_mul, one_mul, sub_eq_add_neg, neg_neg] at p
  exact p

theorem diff_restore (x y : Vec3 α) : plus (diff x y) y = x := by
  change (⟨x.x - y.x + y.x, x.y - y.y + y.y, x.z - y.z + y.z⟩ : Vec3 α) = x
  rw [sub_add_cancel, sub_add_cancel, sub_add_cancel]

theorem dot_diff (x y z : Vec3 α) : dot x (diff y z) = dot x y - dot x z := by
  apply add_right_cancel (c := dot x z)
  rw [← dot_plus, diff_restore, sub_add_cancel]

theorem split_diff (a b z : Vec3 α) : diff a z = plus (diff a b) (diff b z) := by
  have t (r s u : α) : r - u = r - s + (s - u) := by
    rw [add_sub_assoc, sub_add_cancel]
  exact vecEq (t a.x b.x z.x) (t a.y b.y z.y) (t a.z b.z z.z)

theorem norm_plus (x y : Vec3 α) :
    normSq (plus x y) = normSq x + normSq y + (dot x y + dot x y) := by
  unfold normSq
  rw [plus_dot, dot_plus, dot_plus, dot_comm y x, add_comm (dot x y) (dot y y), add4]

theorem distance_decomposition (a b z : Vec3 α) (t h q : α) :
    let r := dot (diff a b) (diff b z) + (t+h) * (q-h)
    distance a t z q = distance a t b h + (normSq (diff b z) + sq (q-h)) + (r + r) := by
  have e : t + q = t + h + (q - h) := by
    rw [add_sub_assoc, exchange t h, add_sub_cancel]
  unfold distance
  rw [split_diff a b z, e, norm_plus, sq_add]
  unfold twiceProd
  rw [add4 (_ + normSq (diff b z)), add4 (normSq (diff a b)),
    add4 (dot (diff a b) (diff b z))]

theorem polar_projection {a b : Vec3 α} {t h : α} (hb : InCone3 b h)
    (hr : InCone3 (diff a b) (t + h)) (hc : dot (diff a b) b = (t + h) * h) :
    Closest a t b h := by
  refine ⟨hb, ?_⟩
  intro z q hz
  have u : 0 ≤ dot (diff a b) (diff b z) + (t+h) * (q-h) := by
    rw [dot_diff, hc, mul_sub, sum_differences, add_comm (_ * h), sub_cancel_right]
    exact sub_nonneg (lorentz3 hr hz).1
  rw [distance_decomposition a b z]
  exact le_add_of_nonneg_right (add_nonneg u u)

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

def radius (n t : α) := (n - t) * inv (1 + 1)

theorem twice_radius (n t : α) : radius n t + radius n t = n - t := by
  have e := mul_inv _ (ne_zero_of_pos (Magnitude.positiveTwo (α := α)))
  rw [add_mul, one_mul] at e
  unfold radius
  rw [← mul_add, e, mul_one]

theorem join_radius (n t : α) : t + radius n t + radius n t = n := by
  rw [add_assoc, twice_radius, add_comm, sub_add_cancel]

theorem twice_order {x y : α} (e : x + x ≤ y + y) : x ≤ y := by
  apply le_of_mul_le_mul_left _ Magnitude.positiveTwo
  rw [add_mul, add_mul, one_mul, one_mul]
  exact e

theorem inner_signs {n t : α} (lo : -n ≤ t) (hi : t ≤ n) :
    0 ≤ radius n t ∧ 0 ≤ t + radius n t := by
  have p := mul_nonneg (sub_nonneg hi) (le_of_lt (recipPos Magnitude.positiveTwo))
  refine ⟨p, twice_order ?_⟩
  have e := add_le_add_left lo n
  rw [add_neg] at e
  rw [zero_add, ← add_assoc, exchange (t + _), join_radius]
  exact e

theorem normalized {a : Vec3 α} {n : α} (hn : 0 < n) (e : normSq a = sq n) :
    normSq (times (inv n) a) = 1 := by
  rw [norm_times, e, ← sq_mul, mul_comm, mul_inv n (ne_zero_of_pos hn), sq_one]

theorem unit_cone {d : Vec3 α} {s : α} (e : normSq d = 1) (hs : 0 ≤ s) :
    InCone3 (times s d) s := by
  refine ⟨hs, ?_⟩
  rw [norm_times, e, mul_one]
  exact le_refl _

theorem ray_residual (d : Vec3 α) (s h : α) :
    diff (times (s + h) d) (times h d) = times s d := by
  have e (x : α) : (s + h) * x - h * x = s * x := by rw [add_mul, add_sub_cancel]
  exact vecEq (e d.x) (e d.y) (e d.z)

theorem central {a : Vec3 α} {n t : α} (hn : 0 < n) (e : normSq a = sq n)
    (lo : -n ≤ t) (hi : t ≤ n) :
    Closest a t (times (radius n t) (times (inv n) a)) (radius n t) := by
  let d := times (inv n) a
  let h := radius n t
  have u := normalized hn e
  have p := inner_signs lo hi
  have r : diff a (times h d) = times (t + h) d := by
    have z := ray_residual d (t+h) h
    change diff (times (t + radius n t + radius n t) (times (inv n) a)) _ = _ at z
    rw [join_radius, times_inv a (ne_zero_of_pos hn)] at z
    exact z
  apply polar_projection (unit_cone u p.1)
  · rw [r]
    exact unit_cone u p.2
  · rw [r, dot_times, dot_comm, dot_times]
    change h * ((t+h) * normSq d) = (t+h) * h
    rw [u, mul_one, mul_comm]

theorem zero_cone : InCone3 (origin α) 0 := by
  refine ⟨le_refl _, ?_⟩
  rw [normSq, dot_origin, sq_zero]
  exact le_refl _

theorem zero_branch {a : Vec3 α} {t : α} (e : InCone3 a t) :
    Closest a t (origin α) 0 := by
  have s (x : α) := sub_zero x
  have z : diff a (origin α) = a := vecEq (s a.x) (s a.y) (s a.z)
  apply polar_projection zero_cone
  · rw [z, add_zero]
    exact e
  · rw [dot_origin, mul_zero]

theorem fixed_branch {a : Vec3 α} {t : α} (e : InCone3 a (-t)) :
    Closest a t a (-t) := by
  have z : diff a a = origin α := vecEq (sub_self a.x) (sub_self a.y) (sub_self a.z)
  apply polar_projection e
  · rw [z, add_neg]
    exact zero_cone
  · rw [z, dot_comm, dot_origin, add_neg, zero_mul]

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

theorem component_bound (a : Vec3 α) :
    sq a.x ≤ normSq a ∧ sq a.y ≤ normSq a ∧ sq a.z ≤ normSq a :=
  ⟨le_trans (le_add_of_nonneg_right (sq_nonneg a.y)) (le_add_of_nonneg_right (sq_nonneg a.z)),
   le_trans (le_add_of_nonneg_left (sq_nonneg a.x)) (le_add_of_nonneg_right (sq_nonneg a.z)),
   le_add_of_nonneg_left (add_nonneg (sq_nonneg a.x) (sq_nonneg a.y))⟩

theorem difference_zero {x y : α} (e : sq (x-y) ≤ 0) : x = y := by
  have t : sq (x-y) ≤ sq 0 := by rw [sq_zero]; exact e
  have s := two_sided_of_sq (le_refl 0) t
  have z := s.2
  rw [zero_add] at z
  exact le_antisymm (Magnitude.nonpositive_difference s.1) (le_of_sub_nonneg z)

theorem equality_case {a b z : Vec3 α} {t h q : α} (hp : Closest a t b h)
    (hz : InCone3 z q) (e : distance a t z q ≤ distance a t b h) :
    b = z ∧ h = q := by
  have p := le_trans (hp.2 z q hz) e
  have d : normSq (diff b z) + sq (q-h) ≤ 0 := by
    apply cancel_leading (x := distance a t b h)
    rw [add_zero]
    exact p
  have u := le_trans (le_add_of_nonneg_right (sq_nonneg _)) d
  have v := le_trans (le_add_of_nonneg_left (normSq_nonneg _)) d
  have w := component_bound (diff b z)
  exact ⟨vecEq (difference_zero (le_trans w.1 u)) (difference_zero (le_trans w.2.1 u))
    (difference_zero (le_trans w.2.2 u)), (difference_zero v).symm⟩

theorem positive_norm {n t : α} (a : -n < t) (b : t < n) : 0 < n := by
  cases le_total 0 t with
  | inl h => exact lt_of_le_of_lt h b
  | inr h =>
    have e := flipLt (lt_of_lt_of_le a h)
    rw [neg_neg, negZero] at e
    exact e

theorem exists_closest (full : Complete α) (a : Vec3 α) (t : α) :
    ∃ b h, Closest a t b h := by
  obtain ⟨n, hn, e, _⟩ := nonnegative_magnitude full (normSq_nonneg a)
  cases le_or_gt n t with
  | inl z =>
    have u := sq_mono z hn
    rw [e] at u
    exact ⟨_, _, zero_branch ⟨le_trans hn z, u⟩⟩
  | inr z =>
    cases le_or_gt t (-n) with
    | inl w =>
      have d := negLe w
      rw [neg_neg] at d
      have u := sq_mono d hn
      rw [e] at u
      exact ⟨_, _, fixed_branch ⟨le_trans hn d, u⟩⟩
    | inr w =>
      exact ⟨_, _, central (positive_norm w z) e.symm (le_of_lt w) (le_of_lt z)⟩

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

def HalfClose (x y : α) := x + x ≤ y + y + 1 ∧ y + y ≤ x + x + 1
def UnitClose (x y : α) := x < y + 1 ∧ y < x + 1
def TwoClose (x y : α) := x < y + (1 + 1) ∧ y < x + (1 + 1)

theorem right_lt {x y : α} (e : x < y) (a : α) : x + a < y + a :=
  lt_iff.mpr ⟨add_le_add_right (le_of_lt e) a, fun t => ne_of_lt e (add_right_cancel t)⟩

theorem cancel_lt {x y z : α} (e : x + z < y + z) : x < y :=
  (le_or_gt y x).elim (fun h => False.elim (not_le_of_lt e (add_le_add_right h z))) id

theorem cancel_right {x y z : α} (e : x + z ≤ y + z) : x ≤ y := by
  rw [add_comm x, add_comm y] at e
  exact cancel_leading e

theorem double_lt {x y : α} (e : x + x < y + y) : x < y :=
  (le_or_gt y x).elim (fun h => False.elim (not_le_of_lt e (add_le_add h h))) id

theorem plus_one (x : α) : x < x + 1 := by
  have t := Mass.strictShift zero_lt_one x
  rw [add_zero] at t
  exact t

/-- Here n is the exact spatial length and r its integer ceiling.
The last two inequalities describe flooring (r - t) / 2. -/
structure Middle (n t r h : α) : Prop where
  ceiling : n ≤ r
  close : r < n + 1
  upper : t + 1 ≤ r
  lower : -t + 1 ≤ r
  down : h + h ≤ r - t
  up : r - t ≤ h + h + 1

theorem central_range {n t r h : α} (e : Middle n t r h) :
    0 < n ∧ -n < t ∧ t < n := by
  have hi := cancel_lt (lt_of_le_of_lt e.upper e.close)
  have lo := flipLt (cancel_lt (lt_of_le_of_lt e.lower e.close))
  rw [neg_neg] at lo
  exact ⟨positive_norm lo hi, lo, hi⟩

theorem rounded_range {n t r h : α} (e : Middle n t r h) : 0 ≤ h ∧ h ≤ r := by
  have a := add_le_add_right e.upper (-t)
  rw [exchange, add_neg, zero_add] at a
  have z := le_trans a e.up
  have u := le_trans (le_add_of_nonneg_right zero_le_one) e.lower
  refine ⟨twice_order ?_, twice_order (le_trans e.down (add_le_add_left u r))⟩
  apply cancel_right (z := 1)
  rw [zero_add, zero_add]
  exact z

theorem radius_accuracy {n t r h : α} (e : Middle n t r h) : HalfClose h (radius n t) := by
  have d := right_lt e.close (-t)
  rw [exchange n] at d
  unfold HalfClose
  rw [twice_radius]
  exact ⟨le_trans e.down (le_of_lt d), le_trans (add_le_add_right e.ceiling (-t)) e.up⟩

theorem lower_component {x y d : α} (e : x + x ≤ y + y + d + 1) (hd : d < 1) :
    x < y + 1 := by
  apply double_lt
  rw [add4, ← add_assoc]
  exact lt_of_le_of_lt e (right_lt (Mass.strictShift hd _) _)

theorem unit_adjusted {x y h d : α} (e : x + x + d ≤ h + h + 1)
    (hxy : h ≤ y + d) (hd : d < 1) : x < y + 1 := by
  apply lower_component _ hd
  apply cancel_right (z := d)
  rw [exchange (_ + d) 1 d, add_assoc (y + y) d, ← add4 y d y d]
  exact le_trans e (add_le_add_right (add_le_add hxy hxy) _)

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

theorem denom_positive {n t r h : α} (e : Middle n t r h) : 0 < r :=
  lt_of_lt_of_le (central_range e).1 e.ceiling

theorem fraction_bounds {n t r h : α} (e : Middle n t r h) :
    0 ≤ Magnitude.quotient h r ∧ Magnitude.quotient h r ≤ 1 := by
  have p := denom_positive e
  refine ⟨mul_nonneg (rounded_range e).1 (le_of_lt (recipPos p)), ?_⟩
  apply le_of_mul_le_mul_left _ p
  rw [mul_comm r (Magnitude.quotient _ _), Magnitude.low_product (x := h) p, mul_one]
  exact (rounded_range e).2

theorem adjusted_bounds {n t r h : α} (e : Middle n t r h) :
    Magnitude.quotient h r * n ≤ h ∧ h ≤ Magnitude.quotient h r * n + (r - n) := by
  have f := fraction_bounds e
  have a := mul_le_mul_left e.ceiling f.1
  have b := mul_le_mul_right f.2 (sub_nonneg e.ceiling)
  rw [Magnitude.low_product (x := h) (denom_positive e)] at a
  rw [mul_sub, Magnitude.low_product (x := h) (denom_positive e), one_mul] at b
  have t := add_le_add_right b (Magnitude.quotient h r * n)
  rw [sub_add_cancel, add_comm (r - n)] at t
  exact ⟨a, t⟩

theorem adjusted_accuracy {n t r h : α} (e : Middle n t r h) :
    UnitClose (Magnitude.quotient h r * n) (radius n t) := by
  have g := adjusted_bounds e
  constructor
  · apply lt_of_le_of_lt g.1
    apply lower_component (d := 0) _ zero_lt_one
    rw [add_zero]
    exact (radius_accuracy e).1
  · have u := right_lt e.close (-n)
    rw [exchange n, add_neg, zero_add] at u
    apply unit_adjusted _ g.2 u
    rw [twice_radius, sum_differences, add_comm n r, sub_cancel_right]
    exact e.up

/-- A nonnegative quotient with an explicit remainder below the divisor. -/
def Cell (r h x b : α) := 0 ≤ x ∧ 0 ≤ b ∧ r * b ≤ h * x ∧ h * x < r * (b + 1)

def Truncated (r h x b : α) := Cell r h x b ∨ Cell r h (-x) (-b)

theorem cell_bounds {r h x b : α} (hr : 0 < r) (e : Cell r h x b) :
    b ≤ Magnitude.quotient h r * x ∧ Magnitude.quotient h r * x < b + 1 := by
  have a : r * (Magnitude.quotient h r * x) = h * x := by
    rw [← mul_assoc, mul_comm r, Magnitude.low_product (x := h) hr]
  constructor
  · apply le_of_mul_le_mul_left _ hr
    rw [a]
    exact e.2.2.1
  · apply removeScale hr
    rw [a]
    exact e.2.2.2

theorem trunc_square {r h x b : α} (hr : 0 < r) (e : Truncated r h x b) :
    sq b ≤ sq (Magnitude.quotient h r * x) := by
  cases e with
  | inl a => exact sq_mono (cell_bounds hr a).1 a.2.1
  | inr a =>
    have u := sq_mono (cell_bounds hr a).1 a.2.1
    rw [mul_neg, sq_neg, sq_neg] at u
    exact u

theorem fraction_cancel {n : α} (f x : α) (hn : 0 < n) :
    f * n * (inv n * x) = f * x := by
  rw [mul_assoc, ← mul_assoc n, mul_inv n (ne_zero_of_pos hn), one_mul]

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

theorem scale_error {d x y : α} (hd : 0 ≤ d) (hu : d ≤ 1) (e : x < y + 1) :
    x * d ≤ y * d + 1 := by
  have b := mul_le_mul_right (le_of_lt e) hd
  rw [add_mul, one_mul] at b
  exact le_trans b (add_le_add_left hu _)

theorem one_coordinate {p g d b : α} (hd : 0 ≤ d) (hu : d ≤ 1)
    (e : UnitClose g p) (tr : b ≤ g * d ∧ g * d < b + 1) :
    TwoClose b (p * d) := by
  unfold TwoClose
  rw [← add_assoc, ← add_assoc]
  exact ⟨lt_of_le_of_lt (le_trans tr.1 (scale_error hd hu e.1)) (plus_one _),
    lt_of_le_of_lt (scale_error hd hu e.2) (right_lt tr.2 _)⟩

theorem coordinate_nonnegative {n t r h x b : α} (e : Middle n t r h) (hx : sq x ≤ sq n)
    (tr : Cell r h x b) : TwoClose b (radius n t * (inv n * x)) := by
  have p := (central_range e).1
  have g := mul_le_mul_left (le_of_sq_le_sq (le_of_lt p) hx) (le_of_lt (recipPos p))
  rw [mul_comm (inv n) n, mul_inv n (ne_zero_of_pos p)] at g
  apply one_coordinate (mul_nonneg (le_of_lt (recipPos p)) tr.1) g (adjusted_accuracy e)
  rw [fraction_cancel _ _ p]
  exact cell_bounds (denom_positive e) tr

theorem reverse_sign {x y k : α} (e : -x < -y + k) : y < x + k := by
  have a := right_lt e y
  rw [exchange, neg_add, zero_add] at a
  have b := Mass.strictShift a x
  rw [← add_assoc, add_neg, zero_add] at b
  exact b

theorem coordinate_error {n t r h x b : α} (e : Middle n t r h) (hx : sq x ≤ sq n)
    (tr : Truncated r h x b) : TwoClose b (radius n t * (inv n * x)) := by
  cases tr with
  | inl a => exact coordinate_nonnegative e hx a
  | inr a =>
    have u : sq (-x) ≤ sq n := by rw [sq_neg]; exact hx
    have d := coordinate_nonnegative e u a
    rw [mul_neg, mul_neg] at d
    exact ⟨reverse_sign d.2, reverse_sign d.1⟩

def Rounded (a b : Vec3 α) (r h : α) : Prop :=
  Truncated r h a.x b.x ∧ Truncated r h a.y b.y ∧ Truncated r h a.z b.z

def CoordinateError (b y : Vec3 α) : Prop :=
  TwoClose b.x y.x ∧ TwoClose b.y y.y ∧ TwoClose b.z y.z

theorem inward {a b : Vec3 α} {n t r h : α}
    (e : Middle n t r h) (ha : normSq a = sq n) (tr : Rounded a b r h) : InCone3 b h := by
  have p := denom_positive e
  have z : normSq b ≤ normSq (times (Magnitude.quotient h r) a) :=
    add_le_add (add_le_add (trunc_square p tr.1) (trunc_square p tr.2.1)) (trunc_square p tr.2.2)
  rw [norm_times, ha, ← sq_mul] at z
  exact ⟨(rounded_range e).1, le_trans z (sq_mono (adjusted_bounds e).1
    (mul_nonneg (fraction_bounds e).1 (le_of_lt (central_range e).1)))⟩

/-- In the central branch each spatial component misses the exact
projection by less than two ticks. The scalar miss is at most half a tick. -/
theorem central_rounding {a b : Vec3 α} {n t r h : α}
    (e : Middle n t r h) (ha : normSq a = sq n) (tr : Rounded a b r h) :
    let y := times (radius n t) (times (inv n) a)
    InCone3 b h ∧ Closest a t y (radius n t) ∧ HalfClose h (radius n t) ∧ CoordinateError b y := by
  have p := central_range e
  have q := component_bound a
  rw [ha] at q
  exact ⟨inward e ha tr, central p.1 ha (le_of_lt p.2.1) (le_of_lt p.2.2), radius_accuracy e,
    coordinate_error e q.1 tr.1, coordinate_error e q.2.1 tr.2.1,
    coordinate_error e q.2.2 tr.2.2⟩

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

def ticks (n : Nat) : α := ofInt (Int.ofNat n)

theorem ticks_add (m n : Nat) : (ticks (m+n) : α) = ticks m + ticks n :=
  ofInt_add (Int.ofNat m) (Int.ofNat n)

theorem ticks_mul (m n : Nat) : (ticks (m*n) : α) = ticks m * ticks n :=
  ofInt_mul (Int.ofNat m) (Int.ofNat n)

theorem ticks_nonnegative (n : Nat) : (0 : α) ≤ ticks n :=
  embedNonneg (Int.natCast_nonneg _)

theorem ticks_le {m n : Nat} (e : m ≤ n) : (ticks m : α) ≤ ticks n := by
  obtain ⟨k, u⟩ := Nat.le.dest e
  rw [← u, ticks_add]
  exact le_add_of_nonneg_right (ticks_nonnegative _)

theorem ticks_lt {m n : Nat} (e : m < n) : (ticks m : α) < ticks n := by
  have t := ticks_le (α := α) (m := m+1) e
  have a : (ticks 1 : α) = 1 := ofInt_one
  rw [ticks_add, a] at t
  exact lt_of_lt_of_le (plus_one _) t

theorem floor_bounds {r : Nat} (hr : 0 < r) (n : Nat) :
    r * (n/r) ≤ n ∧ n < r * (n/r + 1) := by
  have t := Words.splitNat n r hr
  rw [Nat.add_comm] at t
  constructor
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq t)
  · rw [Nat.mul_succ]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq t.symm) (Nat.add_lt_add_left (Nat.mod_lt n hr) _)

theorem quotient_cell {r : Nat} (hr : 0 < r) (x h : Nat) :
    Cell (ticks r : α) (ticks h) (ticks x) (ticks (x * h / r)) := by
  have d := floor_bounds hr (x*h)
  have a := ticks_le (α := α) d.1
  have b := ticks_lt (α := α) d.2
  have u : (ticks 1 : α) = 1 := ofInt_one
  rw [ticks_mul, ticks_mul x h, mul_comm (ticks x)] at a
  rw [ticks_mul x h, mul_comm (ticks x), ticks_mul r, ticks_add, u] at b
  exact ⟨ticks_nonnegative _, ticks_nonnegative _, a, b⟩

theorem negative_quotient {r : Nat} (hr : 0 < r) (n : Nat) :
    Int.tdiv (-Int.ofNat n) (Int.ofNat r) = -Int.ofNat (n/r) := by
  cases n with
  | succ n => rfl
  | zero =>
    have e : 0 / r = 0 := by
      change Nat.div 0 r = 0
      unfold Nat.div
      split
      · rw [Nat.div.go]
        split
        · exact False.elim (Nat.not_le_of_lt hr (by assumption))
        · rfl
      · contradiction
    change Int.ofNat (0 / r) = -Int.ofNat (0 / r)
    rw [e]
    rfl

def quotient (x : Int) (h r : Nat) := Int.tdiv (x * Int.ofNat h) (Int.ofNat r)

theorem quotient_signed {r : Nat} (hr : 0 < r) (x : Int) (h : Nat) :
    Truncated (ticks r : α) (ticks h) (ofInt x) (ofInt (quotient x h r)) := by
  cases x with
  | ofNat x => exact Or.inl (quotient_cell hr x h)
  | negSucc x =>
    apply Or.inr
    change Cell (ticks r : α) (ticks h) (-ofInt (-Int.ofNat (x+1)))
      (-ofInt (Int.tdiv (-Int.ofNat ((x+1)*h)) (Int.ofNat r)))
    rw [negative_quotient hr, ofInt_neg, ofInt_neg, neg_neg, neg_neg]
    exact quotient_cell hr (x+1) h

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

def newRadius (r : Nat) (t : Int) := (Int.ofNat r - t).toNat / 2

def roundedVector (a : Vec3 Int) (r : Nat) (t : Int) : Vec3 Int :=
  let h := newRadius r t
  ⟨quotient a.x h r, quotient a.y h r, quotient a.z h r⟩

def Ceiling (a : Vec3 Int) (r : Nat) : Prop :=
  idot a a ≤ isq (Int.ofNat r) ∧ (0 < r → isq (Int.ofNat r - 1) < idot a a)

theorem ceil_cone {a : Vec3 Int} {r : Nat} (e : Ceiling a r) :
    InCone3 (vec a : Vec3 α) (ticks r) := by
  have b := ofInt_le (α := α) e.1
  rw [embedDot, embedSq] at b
  exact ⟨ticks_nonnegative _, b⟩

theorem ticks_cast {i : Int} (h : (0 : α) ≤ ofInt i) :
    ticks i.toNat = (ofInt i : α) := by
  cases i with
  | ofNat x => rfl
  | negSucc x =>
    have e : (ofInt (.negSucc x) : α) = -ticks (x+1) := ofInt_neg (Int.ofNat (x+1))
    rw [e] at h
    have a := negLe h
    rw [neg_neg, negZero] at a
    have v := ticks_lt (α := α) (Nat.zero_lt_succ x)
    have z : (ticks 0 : α) = 0 := ofInt_zero
    rw [z] at v
    exact False.elim (not_le_of_lt v a)

theorem half_floor (n : Nat) :
    ticks (n/2) + ticks (n/2) ≤ (ticks n : α) ∧
    (ticks n : α) ≤ ticks (n/2) + ticks (n/2) + 1 := by
  have e := Words.splitNat n 2 (by decide)
  have t := Nat.le_of_lt_succ (Nat.mod_lt n (show (0 : Nat) < 2 from by decide))
  rw [Nat.add_comm, Nat.two_mul] at e
  have z : (ticks 1 : α) = 1 := ofInt_one
  rw [← ticks_add, ← z, ← ticks_add]
  exact ⟨ticks_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)),
    ticks_le (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_left t _))⟩

theorem radius_cells {r : Nat} {t : Int} {n : α}
    (hi : t < Int.ofNat r) (lo : -Int.ofNat r < t)
    (e : n ≤ ticks r) (u : ticks r < n + 1) :
    Middle n (ofInt t) (ticks r) (ticks (newRadius r t)) := by
  have p := ofInt_le (α := α) (a := t+1) (b := Int.ofNat r) hi
  have q := ofInt_le (α := α) (a := -Int.ofNat r+1) (b := t) lo
  rw [ofInt_add, ofInt_one] at p
  rw [ofInt_add, ofInt_neg, ofInt_one] at q
  have b := add_le_add_right (negLe q) 1
  rw [neg_add_distrib, neg_neg, add_assoc, neg_add, add_zero] at b
  have d : (0 : α) ≤ ofInt (Int.ofNat r - t) := by
    rw [embedSub]
    exact sub_nonneg (le_of_lt (ofInt_lt hi))
  have w := half_floor (α := α) (Int.ofNat r - t).toNat
  rw [ticks_cast d, embedSub] at w
  exact ⟨e, u, p, b, w.1, w.2⟩

theorem radius_positive {r : Nat} {t : Int} (hi : t < Int.ofNat r) (lo : -Int.ofNat r < t) :
    0 < r := by
  cases r with
  | succ r => exact Nat.zero_lt_succ r
  | zero =>
    cases t with
    | ofNat x =>
      change Int.NonNeg (.negSucc x) at hi
      cases hi
    | negSucc x =>
      change Int.NonNeg (.negSucc (x+1)) at lo
      cases lo

theorem rounded_cells (a : Vec3 Int) (t : Int) (r : Nat) (hr : 0 < r) :
    Rounded (vec a : Vec3 α) (vec (roundedVector a r t)) (ticks r) (ticks (newRadius r t)) :=
  ⟨quotient_signed hr a.x _, quotient_signed hr a.y _, quotient_signed hr a.z _⟩

end GFold.Project

namespace GFold.Project

open OField

variable {α : Type} [OField α]

open SOCP Mass Flight

theorem upper_branch {a : Vec3 Int} {r : Nat} {t : Int}
    (e : Ceiling a r) (ht : Int.ofNat r ≤ t) :
    Closest (vec a : Vec3 α) (ofInt t) (origin α) 0 := by
  have b := ceil_cone (α := α) e
  have u := ofInt_le (α := α) ht
  exact zero_branch ⟨le_trans b.1 u, le_trans b.2 (sq_mono u b.1)⟩

theorem lower_branch {a : Vec3 Int} {r : Nat} {t : Int}
    (e : Ceiling a r) (ht : t ≤ -Int.ofNat r) :
    Closest (vec a : Vec3 α) (ofInt t) (vec a) (-ofInt t) := by
  have b := ceil_cone (α := α) e
  have u := negLe (ofInt_le (α := α) ht)
  rw [ofInt_neg, neg_neg] at u
  exact fixed_branch ⟨le_trans b.1 u, le_trans b.2 (sq_mono u b.1)⟩

theorem length_bounds {a : Vec3 Int} {r : Nat} {n : α}
    (e : Ceiling a r) (hr : 0 < r) (hn : 0 ≤ n) (eq : normSq (vec a) = sq n) :
    n ≤ ticks r ∧ ticks r < n + 1 := by
  have p := ceil_cone (α := α) e
  have u := p.2
  rw [eq] at u
  have b := ofInt_lt (α := α) (e.2 hr)
  rw [embedSq, embedSub, ofInt_one, embedDot] at b
  change sq (ticks r - 1) < normSq (vec a : Vec3 α) at b
  rw [eq] at b
  refine ⟨le_of_sq_le_sq p.1 u, ?_⟩
  cases le_or_gt n (ticks r - 1) with
  | inl z => exact False.elim (not_le_of_lt b (sq_mono z hn))
  | inr z =>
    have t := right_lt z 1
    rw [sub_add_cancel] at t
    exact t

/-- Polar containment for the integer quotient rule is independent of
the existence of an exact spatial length in the coefficient field. -/
theorem integer_containment {a : Vec3 Int} {r : Nat} {t : Int}
    (e : Ceiling a r) (hi : t < Int.ofNat r) (lo : -Int.ofNat r < t) :
    InCone3 (vec (roundedVector a r t) : Vec3 α) (ticks (newRadius r t)) := by
  let h := ticks (newRadius r t) (α := α)
  let f := Magnitude.quotient h (ticks r)
  have p := radius_cells hi lo (le_refl (ticks r : α)) (plus_one _)
  have v := denom_positive p
  have tr := rounded_cells (α := α) a t r (radius_positive hi lo)
  have z : normSq (vec (roundedVector a r t) : Vec3 α) ≤ normSq (times f (vec a)) :=
    add_le_add (add_le_add (trunc_square v tr.1) (trunc_square v tr.2.1)) (trunc_square v tr.2.2)
  have b := scaleCone3 (ceil_cone e) (fraction_bounds p).1
  rw [Magnitude.low_product (x := h) v] at b
  exact ⟨b.1, le_trans z b.2⟩

/-- Given the checked integer ceiling, the radius uses natural division
and each signed coordinate uses truncating integer division. -/
theorem integer_projection (full : Complete α) {a : Vec3 Int} {r : Nat} {t : Int}
    (e : Ceiling a r) (hi : t < Int.ofNat r) (lo : -Int.ofNat r < t) :
    let b := vec (roundedVector a r t) (α := α)
    let h := ticks (newRadius r t) (α := α)
    ∃ y p, InCone3 b h ∧ Closest (vec a) (ofInt t) y p ∧ HalfClose h p ∧ CoordinateError b y := by
  obtain ⟨n, hn, eq, _⟩ := nonnegative_magnitude full (normSq_nonneg (vec a))
  have hr := radius_positive hi lo
  have w := length_bounds e hr hn eq.symm
  have s := radius_cells hi lo w.1 w.2
  exact ⟨_, _, central_rounding s eq.symm (rounded_cells a t r hr)⟩

end GFold.Project

/-! ## One-word arithmetic and control checks -/

namespace GFold

namespace Words

abbrev signedLimit : Nat := 9223372036854775808

theorem subExact (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a-b).toNat = a.toNat-b.toNat := by
  have t : width - b.toNat + a.toNat = a.toNat - b.toNat + width*1 := by
    have e : width-b.toNat+b.toNat = width :=
      (Nat.add_comm ..).trans (restore (Nat.le_of_lt b.toNat_lt))
    calc
      _ = width - b.toNat + (b.toNat + (a.toNat - b.toNat)) :=
        congrArg (width - b.toNat + ·) (restore h).symm
      _ = _ := by rw [← Nat.add_assoc,e,Nat.mul_one,Nat.add_comm]
  change (width-b.toNat+a.toNat) % width = _
  rw [t,remainder (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.toNat_lt)]

theorem signedMul {x y : UInt64} {a b : Nat} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (p : a*b < signedLimit) :
    (x*y).toNat = x.toNat*y.toNat ∧ (x*y).toNat ≤ a*b := by
  have u := Nat.mul_le_mul hx hy
  have b := mulExact x y (Nat.lt_of_le_of_lt u (Nat.lt_trans p (by decide)))
  exact ⟨b,Nat.le_trans (Nat.le_of_eq b) u⟩

theorem signedAdd {x y : UInt64} {a b : Nat} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (p : a+b < signedLimit) :
    (x+y).toNat = x.toNat+y.toNat ∧ (x+y).toNat ≤ a+b := by
  have u := Nat.add_le_add hx hy
  have b := addExact x y (Nat.lt_of_le_of_lt u (Nat.lt_trans p (by decide)))
  exact ⟨b,Nat.le_trans (Nat.le_of_eq b) u⟩

def squared (x : UInt64) := x*x

def energy (x y z : UInt64) := squared x + squared y + squared z

abbrev Control (x : UInt64) := x.toNat ≤ 25000000

theorem squareBound {x : UInt64} (h : Control x) :
    (squared x).toNat = x.toNat*x.toNat ∧ (squared x).toNat ≤ 625000000000000 :=
  signedMul h h (by decide)

theorem energy_exact {x y z : UInt64} (hx : Control x) (hy : Control y) (hz : Control z) :
    (energy x y z).toNat = x.toNat*x.toNat + y.toNat*y.toNat + z.toNat*z.toNat ∧
    (energy x y z).toNat ≤ 1875000000000000 := by
  have a := squareBound hx
  have b := squareBound hy
  have c := squareBound hz
  have d := signedAdd a.2 b.2 (by decide)
  have f := signedAdd d.2 c.2 (by decide)
  refine ⟨?_,f.2⟩
  unfold energy
  rw [f.1,d.1,a.1,b.1,c.1]

end Words

end GFold

namespace GFold

namespace Words

def lowerSquare (s : UInt64) := squared (s-1)

def coneStatus (e s : UInt64) : UInt32 :=
  if squared s < e then 12 else if e ≤ lowerSquare s then 13 else 0

def dualBall (x y z : UInt64) : UInt32 :=
  if 1000000000000 < energy x y z then 7 else 0

theorem lowerSquare_exact {s : UInt64} (h : Control s) (p : 0 < s.toNat) :
    (lowerSquare s).toNat = (s.toNat-1)*(s.toNat-1) := by
  have t := subExact s 1 p
  have u : Control (s-1) := Nat.le_trans (Nat.le_of_eq t) (Nat.le_trans (Nat.sub_le ..) h)
  exact (squareBound u).1.trans (congrArg (fun z => z*z) t)

theorem cone_exact {e s : UInt64} (h : Control s) (p : 0 < s.toNat) :
    coneStatus e s = 0 ↔
      e.toNat ≤ s.toNat*s.toNat ∧ (s.toNat-1)*(s.toNat-1) < e.toNat := by
  rw [← (squareBound h).1,← lowerSquare_exact h p]
  unfold coneStatus
  split
  · next t =>
      exact ⟨fun q => False.elim ((by decide : (12 : UInt32) ≠ 0) q),
        fun u => False.elim (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp t) u.1)⟩
  · next t =>
      split
      · next a =>
          exact ⟨fun q => False.elim ((by decide : (13 : UInt32) ≠ 0) q),
            fun u => False.elim (Nat.not_le_of_gt u.2 (UInt64.le_iff_toNat_le.mp a))⟩
      · next a =>
          exact ⟨fun _ => ⟨Nat.le_of_not_gt fun q => t (UInt64.lt_iff_toNat_lt.mpr q),
            Nat.lt_of_not_ge fun q => a (UInt64.le_iff_toNat_le.mpr q)⟩,fun _ => rfl⟩

theorem dual_exact {x y z : UInt64} (hx : Control x) (hy : Control y) (hz : Control z) :
    dualBall x y z = 0 ↔
      x.toNat*x.toNat + y.toNat*y.toNat + z.toNat*z.toNat ≤ 1000000000000 := by
  rw [← (energy_exact hx hy hz).1]
  unfold dualBall
  split
  · next t =>
      exact ⟨fun q => False.elim ((by decide : (7 : UInt32) ≠ 0) q),
        fun u => False.elim (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp t) u)⟩
  · next t =>
      exact ⟨fun _ => Nat.le_of_not_gt fun q => t (UInt64.lt_iff_toNat_lt.mpr q),fun _ => rfl⟩

end Words

end GFold

namespace GFold

namespace Words

def guardPair (a b c d : UInt64) (first second : UInt32) : UInt32 :=
  if b < a then first else if d < c then second else 0

theorem pairGuard (a b c d : UInt64) {i j : UInt32} (fi : i ≠ 0) (fj : j ≠ 0) :
    guardPair a b c d i j = 0 ↔ a.toNat ≤ b.toNat ∧ c.toNat ≤ d.toNat := by
  unfold guardPair
  split
  · next t =>
      exact ⟨fun q => False.elim (fi q),
        fun u => False.elim (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp t) u.1)⟩
  · next t =>
      split
      · next h =>
          exact ⟨fun q => False.elim (fj q),
            fun u => False.elim (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp h) u.2)⟩
      · next h =>
          exact ⟨fun _ => ⟨Nat.le_of_not_gt fun q => t (UInt64.lt_iff_toNat_lt.mpr q),
            Nat.le_of_not_gt fun q => h (UInt64.lt_iff_toNat_lt.mpr q)⟩,fun _ => rfl⟩

def tilt (p q z s : UInt64) : UInt32 :=
  if q*z < p*s then 14 else 0

theorem tilt_exact {p q z s : UInt64} (hp : p.toNat ≤ 1000) (hq : q.toNat ≤ 1000)
    (hz : Control z) (hs : Control s) :
    tilt p q z s = 0 ↔ p.toNat*s.toNat ≤ q.toNat*z.toNat := by
  rw [← (signedMul hp hs (by decide)).1,← (signedMul hq hz (by decide)).1]
  unfold tilt
  split
  · next t =>
      exact ⟨fun e => False.elim ((by decide : (14 : UInt32) ≠ 0) e),
        fun u => False.elim (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp t) u)⟩
  · next t => exact ⟨fun _ =>
      Nat.le_of_not_gt fun e => t (UInt64.lt_iff_toNat_lt.mpr e),fun _ => rfl⟩

abbrev MaxForce (x : UInt64) := x.toNat ≤ 20000000
abbrev MaxFuel (f : UInt64) := f.toNat ≤ 600000000

def massTicks (f : UInt64) := 2400000000 + f
def required (x f : UInt64) := x * massTicks f
def available (s : UInt64) := s * 2400000000

def linearStatus (lo hi f s : UInt64) : UInt32 :=
  guardPair (required lo f) (available s) (available s) (required hi f) 15 16

theorem required_exact {a f : UInt64} (ha : MaxForce a) (hf : MaxFuel f) :
    (required a f).toNat = a.toNat * (2400000000 + f.toNat) := by
  have t := signedAdd (x := 2400000000) (a := 2400000000) (Nat.le_refl _) hf (by decide)
  exact (signedMul ha t.2 (by decide)).1.trans (congrArg (a.toNat * ·) t.1)

theorem linear_exact {lo hi f s : UInt64} (hl : MaxForce lo) (hu : MaxForce hi)
    (hf : MaxFuel f) (hs : Control s) :
    linearStatus lo hi f s = 0 ↔
      lo.toNat * (2400000000 + f.toNat) ≤ s.toNat*2400000000 ∧
      s.toNat*2400000000 ≤ hi.toNat * (2400000000 + f.toNat) := by
  have p := pairGuard (required lo f) (available s) (available s) (required hi f)
    (i := 15) (j := 16) (by decide) (by decide)
  have t : (available s).toNat = s.toNat*2400000000 :=
    (signedMul (y := 2400000000) (b := 2400000000) hs (Nat.le_refl _) (by decide)).1
  rw [required_exact hl hf,required_exact hu hf,t] at p
  exact p

end Words

end GFold

namespace GFold

namespace Words

theorem naturalLE (n m : Nat) :
    n ≤ m ↔ Int.ofNat n ≤ Int.ofNat m := by
  cases n with
  | zero => exact ⟨fun _ => Int.natCast_nonneg m,fun _ => Nat.zero_le _⟩
  | succ n =>
    change n+1 ≤ m ↔ Int.NonNeg (Int.subNatNat m (n+1))
    unfold Int.subNatNat
    constructor
    · intro h
      rw [Bounded.sub_of_le h]
      exact .mk _
    · intro h
      cases t : n+1-m with
      | zero =>
        cases Nat.le_total (n+1) m with
        | inl a => exact a
        | inr b =>
          have k := Bounded.restore b
          rw [t,Nat.zero_add] at k
          exact Nat.le_of_eq k.symm
      | succ k => rw [t] at h; cases h

theorem naturalLT (n m : Nat) : n < m ↔ Int.ofNat n < Int.ofNat m := naturalLE (n+1) m

def asInt (x : UInt64) := Int.ofNat x.toNat

theorem wordLE (x y : UInt64) : x ≤ y ↔ asInt x ≤ asInt y :=
  UInt64.le_iff_toNat_le.trans (naturalLE _ _)

end Words

end GFold

namespace GFold

namespace Words

def lowerFactor (f : UInt64) : UInt64 :=
  if f ≤ 150000000 then 93 else if f ≤ 300000000 then 88 else
  if f ≤ 450000000 then 82 else 77

def upperFactor (f : UInt64) : UInt64 :=
  if f ≤ 150000000 then 100 else if f ≤ 300000000 then 94 else
  if f ≤ 450000000 then 89 else 83

theorem band_exact (f : UInt64) :
    (Int.ofNat (lowerFactor f).toNat,Int.ofNat (upperFactor f).toNat)
      = band (Int.ofNat f.toNat) ∧
    (lowerFactor f).toNat ≤ 100 ∧ (upperFactor f).toNat ≤ 100 := by
  have a : f ≤ 150000000 ↔ Int.ofNat f.toNat ≤ 150000000 :=
    wordLE f 150000000
  have b : f ≤ 300000000 ↔ Int.ofNat f.toNat ≤ 300000000 :=
    wordLE f 300000000
  have c : f ≤ 450000000 ↔ Int.ofNat f.toNat ≤ 450000000 :=
    wordLE f 450000000
  unfold lowerFactor upperFactor band
  by_cases h : f ≤ 150000000
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (a.mp h)]
    exact ⟨rfl,by decide,by decide⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (fun e => h (a.mpr e))]
    by_cases k : f ≤ 300000000
    · rw [ite_eq_left k,ite_eq_left k,ite_eq_left (b.mp k)]
      exact ⟨rfl,by decide,by decide⟩
    · rw [ite_eq_right k,ite_eq_right k,ite_eq_right (fun e => k (b.mpr e))]
      by_cases m : f ≤ 450000000
      · rw [ite_eq_left m,ite_eq_left m,ite_eq_left (c.mp m)]
        exact ⟨rfl,by decide,by decide⟩
      · rw [ite_eq_right m,ite_eq_right m,ite_eq_right (fun e => m (c.mpr e))]
        exact ⟨rfl,by decide,by decide⟩

end Words

end GFold

namespace GFold

namespace Words

def limitSquare (a : UInt64) := 10000*a*a
def weighted (r e : UInt64) := r*r*e

def forceStatus (lo hi first last e : UInt64) : UInt32 :=
  guardPair (limitSquare lo) (weighted (lowerFactor last) e)
    (weighted (upperFactor first) e) (limitSquare hi) 17 18

theorem limit_exact {a : UInt64} (h : MaxForce a) :
    asInt (limitSquare a) = 10000 * asInt a * asInt a := by
  have t := signedMul (x := 10000) (a := 10000) (Nat.le_refl _) h (by decide)
  have f := (signedMul t.2 h (by decide)).1
  unfold asInt limitSquare
  rw [f,t.1]
  rfl

theorem weighted_exact {r e : UInt64} (hr : r.toNat ≤ 100) (he : e.toNat ≤ 625000000000000) :
    asInt (weighted r e) = isq (asInt r) * asInt e := by
  have t := signedMul hr hr (by decide)
  have f := (signedMul t.2 he (by decide)).1
  unfold asInt weighted
  rw [f,t.1]
  rfl

theorem pairGuardInt (a b c d : UInt64) {i j : UInt32} (fi : i ≠ 0) (fj : j ≠ 0) :
    guardPair a b c d i j = 0 ↔ asInt a ≤ asInt b ∧ asInt c ≤ asInt d :=
  (pairGuard a b c d fi fj).trans
    ⟨fun h => ⟨(naturalLE _ _).mp h.1,(naturalLE _ _).mp h.2⟩,
      fun h => ⟨(naturalLE _ _).mpr h.1,(naturalLE _ _).mpr h.2⟩⟩

/-- After the cone check the energy is bounded by the square of the
largest slack. This bound is essential for the signed 64-bit products. -/
theorem force_exact {lo hi e : UInt64} (hl : MaxForce lo) (hu : MaxForce hi)
    (he : e.toNat ≤ 625000000000000) (first last : UInt64) :
    forceStatus lo hi first last e = 0 ↔
      10000 * asInt lo * asInt lo ≤ isq (band (asInt last)).1 * asInt e ∧
      isq (band (asInt first)).2 * asInt e ≤ 10000 * asInt hi * asInt hi := by
  have p := pairGuardInt (limitSquare lo) (weighted (lowerFactor last) e)
    (weighted (upperFactor first) e) (limitSquare hi) (i := 17) (j := 18) (by decide) (by decide)
  have a : asInt (lowerFactor last) = (band (asInt last)).1 := congrArg Prod.fst (band_exact last).1
  have b : asInt (upperFactor first) = (band (asInt first)).2 := congrArg Prod.snd (band_exact first).1
  rw [limit_exact hl,limit_exact hu,weighted_exact (band_exact last).2.1 he,
      weighted_exact (band_exact first).2.2 he,a,b] at p
  exact p

end Words

end GFold

namespace GFold

namespace Words

def primal (f : UInt64) := 1000000 * f

def numeratorGap (f d : UInt64) := 10000 * (primal f - d)

def gapStatus (f d : UInt64) : UInt32 :=
  if d ≤ 0 then 22 else if primal f < d then 22 else
    if numeratorGap f d < d then 0 else 23

theorem primalValue {f : UInt64} (h : MaxFuel f) :
    (primal f).toNat = 1000000 * f.toNat ∧ (primal f).toNat ≤ 600000000000000 :=
  signedMul (x := 1000000) (a := 1000000) (Nat.le_refl _) h (by decide)

theorem gapValue {f d : UInt64} (h : MaxFuel f) (p : d.toNat ≤ (primal f).toNat) :
    (numeratorGap f d).toNat = 10000 * (1000000*f.toNat - d.toNat) := by
  have a := subExact (primal f) d p
  have u := primalValue h
  have v := Nat.le_trans (Nat.le_of_eq a) (Nat.le_trans (Nat.sub_le ..) u.2)
  have w := signedMul (x := 10000) (a := 10000) (Nat.le_refl _) v (by decide)
  unfold numeratorGap
  rw [w.1,a,u.1]
  rfl

theorem gap_exact {f : UInt64} (h : MaxFuel f) (d : UInt64) :
    gapStatus f d = 0 ↔
      0 < d.toNat ∧ d.toNat ≤ 1000000*f.toNat ∧
        10000*(1000000*f.toNat-d.toNat) < d.toNat := by
  have a := (primalValue h).1
  unfold gapStatus
  split
  · next t => exact ⟨fun e => False.elim ((by decide : (22 : UInt32) ≠ 0) e),
      fun u => False.elim (Nat.not_le_of_gt u.1 (UInt64.le_iff_toNat_le.mp t))⟩
  · next t =>
      split
      · next k =>
          rw [← a]
          exact ⟨fun e => False.elim ((by decide : (22 : UInt32) ≠ 0) e),
            fun u => False.elim (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp k) u.2.1)⟩
      · next k =>
          have hd : 0 < d.toNat := Nat.lt_of_not_ge fun q => t (UInt64.le_iff_toNat_le.mpr q)
          have b : d.toNat ≤ (primal f).toNat :=
            Nat.le_of_not_gt fun q => k (UInt64.lt_iff_toNat_lt.mpr q)
          rw [← gapValue h b,← a]
          split
          · next v => exact ⟨fun _ => ⟨hd,b,UInt64.lt_iff_toNat_lt.mp v⟩,fun _ => rfl⟩
          · next v => exact ⟨fun e => False.elim ((by decide : (23 : UInt32) ≠ 0) e),
              fun u => False.elim (v (UInt64.lt_iff_toNat_lt.mpr u.2.2))⟩

end Words

end GFold

namespace GFold

namespace Words

/-- A magnitude is taken only after the signed coordinate passed its
range check. No signed minimum is negated by the gate. -/
def Magnitude (v : Int) (x : UInt64) := v.natAbs = x.toNat

theorem absSquare (v : Int) : isq v = Int.ofNat (v.natAbs*v.natAbs) := by
  cases v with
  | ofNat n => rfl
  | negSucc n => rfl

theorem wordSquare {v : Int} {x : UInt64} (h : Magnitude v x) :
    isq v = Int.ofNat (x.toNat*x.toNat) := by
  unfold Magnitude at h
  rw [absSquare,h]

theorem signedEnergy {x y z : UInt64} {u : Vec3 Int}
    (hx : Control x) (hy : Control y) (hz : Control z)
    (a : Magnitude u.x x) (b : Magnitude u.y y) (c : Magnitude u.z z) :
    asInt (energy x y z) = idot u u := by
  change Int.ofNat (energy x y z).toNat = isq u.x + isq u.y + isq u.z
  rw [(energy_exact hx hy hz).1,wordSquare a,wordSquare b,wordSquare c]
  rfl

theorem glide_exact {x y z : UInt64} {p : FlightProblem} {r : Vec3 Int}
    (hx : SafePosition x) (hy : SafePosition y) (hz : SafePosition z)
    (a : Magnitude (r.x*p.glideQ) x) (b : Magnitude (r.y*p.glideQ) y)
    (c : Magnitude (r.z*p.glideP) z) (hg : 0 ≤ r.z) :
    positionOK x y z = true ↔ AtKnot p r := by
  have t := (position_check_exact hx hy hz).trans (naturalLE _ _)
  unfold AtKnot
  rw [wordSquare a,wordSquare b,wordSquare c]
  exact ⟨fun v => ⟨hg,t.mp v⟩,fun v => t.mpr v.2⟩

theorem naturalSub {m n : Nat} (h : n ≤ m) :
    Int.ofNat (m - n) = Int.ofNat m - Int.ofNat n := by
  cases n with
  | zero => rfl
  | succ n =>
    change Int.ofNat _ = Int.subNatNat m (n+1)
    unfold Int.subNatNat
    rw [Bounded.sub_of_le h]

end Words

end GFold

namespace GFold

namespace Words

theorem signedCone {e s : UInt64} (h : Control s) (p : 0 < s.toNat) :
    coneStatus e s = 0 ↔
      asInt e ≤ isq (asInt s) ∧ isq (asInt s-1) < asInt e := by
  have t : Int.ofNat (s.toNat-1) = asInt s - 1 := naturalSub p
  rw [← t]
  exact (cone_exact h p).trans
    ⟨fun a => ⟨(naturalLE _ _).mp a.1,(naturalLT _ _).mp a.2⟩,
      fun a => ⟨(naturalLE _ _).mpr a.1,(naturalLT _ _).mpr a.2⟩⟩

theorem signedGap {f : UInt64} (h : MaxFuel f) (d : UInt64) :
    gapStatus f d = 0 ↔
      0 < asInt d ∧ asInt d ≤ scale * asInt f ∧
        10000 * (scale * asInt f - asInt d) < asInt d := by
  apply (gap_exact h d).trans
  constructor
  · intro g
    have t : Int.ofNat (1000000*f.toNat-d.toNat) = scale * asInt f - asInt d :=
      naturalSub g.2.1
    rw [← t]
    exact ⟨(naturalLT _ _).mp g.1,(naturalLE _ _).mp g.2.1,(naturalLT _ _).mp g.2.2⟩
  · intro g
    have s : d.toNat ≤ 1000000*f.toNat := (naturalLE _ _).mpr g.2.1
    have t : Int.ofNat (1000000*f.toNat-d.toNat) = scale * asInt f - asInt d :=
      naturalSub s
    rw [← t] at g
    exact ⟨(naturalLT _ _).mpr g.1,s,(naturalLT _ _).mpr g.2.2⟩

theorem signedLinear {lo hi f s : UInt64} (hl : MaxForce lo) (hu : MaxForce hi)
    (hf : MaxFuel f) (hs : Control s) :
    linearStatus lo hi f s = 0 ↔
      asInt lo * (logScale + asInt f) ≤ asInt s*logScale ∧
      asInt s*logScale ≤ asInt hi * (logScale + asInt f) :=
  (linear_exact hl hu hf hs).trans
    ⟨fun a => ⟨(naturalLE _ _).mp a.1,(naturalLE _ _).mp a.2⟩,
      fun a => ⟨(naturalLE _ _).mpr a.1,(naturalLE _ _).mpr a.2⟩⟩

theorem energyBound {e s : UInt64} (h : Control s) (p : 0 < s.toNat)
    (t : coneStatus e s = 0) : e.toNat ≤ 625000000000000 :=
  Nat.le_trans ((cone_exact h p).mp t).1 (Nat.mul_le_mul h h)

end Words

end GFold

namespace GFold

namespace Words

/-- Magnitudes after the range checks. A negative vertical component
cannot pass the positive pointing inequality. -/
def pulseStatus (x y z s p q lo hi f : UInt64) : UInt32 :=
  let e := energy x y z
  let a := coneStatus e s
  if a = 0 then
    let b := tilt p q z s
    if b = 0 then
      let c := linearStatus lo hi f s
      if c = 0 then forceStatus lo hi f f e else c
    else b
  else a

theorem priorityZero (a b : UInt32) :
    (if a = 0 then b else a) = 0 ↔ a = 0 ∧ b = 0 := by
  split
  · next h => exact ⟨fun p => ⟨h,p⟩,fun p => p.2⟩
  · next h => exact ⟨fun p => False.elim (h p),fun p => p.1⟩

theorem pulseZero (x y z s p q lo hi f : UInt64) :
    pulseStatus x y z s p q lo hi f = 0 ↔
      coneStatus (energy x y z) s = 0 ∧ tilt p q z s = 0 ∧
      linearStatus lo hi f s = 0 ∧ forceStatus lo hi f f (energy x y z) = 0 := by
  unfold pulseStatus
  constructor
  · intro h
    have a := (priorityZero _ _).mp h
    have b := (priorityZero _ _).mp a.2
    exact ⟨a.1,b.1,(priorityZero _ _).mp b.2⟩
  · intro h
    exact (priorityZero _ _).mpr ⟨h.1,(priorityZero _ _).mpr
      ⟨h.2.1,(priorityZero _ _).mpr h.2.2⟩⟩

structure PulseInputs (m : FlightProblem) (w : Pulse) (x y z s p q lo hi f : UInt64) : Prop where
  xBound : Control x
  yBound : Control y
  zBound : Control z
  sBound : Control s
  sPositive : 0 < s.toNat
  pBound : p.toNat ≤ 1000
  qBound : q.toNat ≤ 1000
  low : MaxForce lo
  high : MaxForce hi
  burn : MaxFuel f
  xValue : Magnitude w.u.x x
  yValue : Magnitude w.u.y y
  zValue : w.u.z = asInt z
  slack : w.sigma = asInt s
  tiltP : m.tiltP = asInt p
  tiltQ : m.tiltQ = asInt q
  floor : m.floor = asInt lo
  ceiling : m.ceiling = asInt hi

theorem signedTilt {p q z s : UInt64} (hp : p.toNat ≤ 1000) (hq : q.toNat ≤ 1000)
    (hz : Control z) (hs : Control s) :
    tilt p q z s = 0 ↔ asInt p * asInt s ≤ asInt q * asInt z :=
  (tilt_exact hp hq hz hs).trans (naturalLE _ _)

end Words

end GFold

namespace GFold

namespace Words

variable {m : FlightProblem} {w : Pulse} {x y z s p q lo hi f : UInt64}

theorem pulseEnergy (h : PulseInputs m w x y z s p q lo hi f) :
    asInt (energy x y z) = idot w.u w.u := by
  apply signedEnergy h.xBound h.yBound h.zBound h.xValue h.yValue
  rw [h.zValue]
  rfl

theorem pulseForce (h : PulseInputs m w x y z s p q lo hi f)
    (t : coneStatus (energy x y z) s = 0) :
    forceStatus lo hi f f (energy x y z) = 0 ↔ ForceStep m (asInt f) w := by
  have r := force_exact h.low h.high (energyBound h.sBound h.sPositive t) f f
  rw [pulseEnergy h,← h.floor,← h.ceiling] at r
  exact r

theorem pulseLinear (h : PulseInputs m w x y z s p q lo hi f) :
    tilt p q z s = 0 ∧ linearStatus lo hi f s = 0 ↔ LinearStep m (asInt f) w := by
  have t := signedTilt h.pBound h.qBound h.zBound h.sBound
  have u := signedLinear h.low h.high h.burn h.sBound
  rw [← h.tiltP,← h.tiltQ,← h.zValue,← h.slack] at t
  rw [← h.floor,← h.ceiling,← h.slack] at u
  exact ⟨fun a => ⟨t.mp a.1,u.mp a.2⟩,fun a => ⟨t.mpr a.1,u.mpr a.2⟩⟩

theorem pulse_cone (h : PulseInputs m w x y z s p q lo hi f) :
    coneStatus (energy x y z) s = 0 ↔ idot w.u w.u ≤ isq w.sigma ∧
      isq (w.sigma-1) < idot w.u w.u := by
  have t := signedCone (e := energy x y z) h.sBound h.sPositive
  rw [pulseEnergy h,← h.slack] at t
  exact t

/-- Equivalence with the integer predicates for all range-checked inputs,
including all equality and one-tick cases. -/
theorem pulse_exact (h : PulseInputs m w x y z s p q lo hi f)
    (box : Box 25000000 w.u) :
    pulseStatus x y z s p q lo hi f = 0 ↔
      ConeStep w ∧ LinearStep m (asInt f) w ∧ ForceStep m (asInt f) w := by
  apply (pulseZero ..).trans
  constructor
  · intro a
    have pos : 0 < w.sigma := by rw [h.slack]; exact (naturalLT _ _).mp h.sPositive
    have bound : w.sigma ≤ 25000000 := by rw [h.slack]; exact (naturalLE _ _).mp h.sBound
    exact ⟨⟨box,pos,bound,(pulse_cone h).mp a.1⟩,
      (pulseLinear h).mp ⟨a.2.1,a.2.2.1⟩,(pulseForce h a.1).mp a.2.2.2⟩
  · intro a
    have t := (pulse_cone h).mpr a.1.2.2.2
    have u := (pulseLinear h).mpr a.2.1
    exact ⟨t,u.1,u.2,(pulseForce h t).mpr a.2.2⟩

end Words

end GFold

/-! ## Transverse maneuvers and a binding upper bound -/

namespace GFold

def bindingProblem : FlightProblem :=
  ⟨⟨11200000000,0,46400000000⟩,⟨-70000000,4000000,-300000000⟩,
   0,-600000000,9810000,4749980,11874950,1,1,966,1000⟩

def bindingCommands : List Pulse :=
  [⟨⟨437419,-98439,11866482⟩,11874950⟩,
   ⟨⟨437455,-93627,11855653⟩,11864091⟩,
   ⟨⟨437479,-88793,11843844⟩,11852254⟩,
   ⟨⟨437481,-83991,11832012⟩,11840395⟩,
   ⟨⟨437495,-79177,11820153⟩,11828512⟩,
   ⟨⟨437495,-74389,11808333⟩,11816669⟩,
   ⟨⟨437501,-69596,11796538⟩,11804854⟩,
   ⟨⟨437511,-64808,11784759⟩,11793056⟩,
   ⟨⟨437504,-60063,11772954⟩,11781234⟩,
   ⟨⟨437517,-55288,11761160⟩,11769425⟩,
   ⟨⟨437515,-50552,11749406⟩,11757658⟩,
   ⟨⟨437530,-45816,11737591⟩,11745833⟩,
   ⟨⟨437517,-41080,11725833⟩,11734065⟩,
   ⟨⟨437531,-36359,11714064⟩,11722289⟩,
   ⟨⟨437525,-31656,11702353⟩,11710572⟩,
   ⟨⟨437529,-26952,11690586⟩,11698802⟩,
   ⟨⟨437522,-22263,11678877⟩,11687091⟩,
   ⟨⟨437530,-17576,11667111⟩,11675326⟩,
   ⟨⟨437515,-12905,11655398⟩,11663614⟩,
   ⟨⟨437527,-8248,11643671⟩,11651892⟩,
   ⟨⟨437524,-3592,11631959⟩,11640186⟩,
   ⟨⟨437527,1079,11620286⟩,11628521⟩,
   ⟨⟨437527,5705,11608565⟩,11616809⟩,
   ⟨⟨437504,10334,11596903⟩,11605158⟩,
   ⟨⟨437511,14961,11585239⟩,11593507⟩,
   ⟨⟨437498,19544,11573559⟩,11581842⟩,
   ⟨⟨437490,24151,11561887⟩,11570187⟩,
   ⟨⟨437492,28728,11550218⟩,11558537⟩,
   ⟨⟨437464,33327,11538598⟩,11546936⟩,
   ⟨⟨437463,37887,11526980⟩,11535341⟩,
   ⟨⟨437448,42454,11515296⟩,11523681⟩,
   ⟨⟨437454,47000,11503732⟩,11512143⟩]

def bindingCert : CertPacket :=
  ⟨bindingProblem,readPulse bindingCommands,⟨37414,-2137,999297⟩⟩

theorem bindingTotals :
    (state bindingCert 32).fuel = 374185430 ∧
    (state bindingCert 32).dual = 374182639840000 := ⟨rfl,rfl⟩

end GFold

namespace GFold

def eastProblem : FlightProblem :=
  ⟨⟨16834150400,7350528000,198889267200⟩,⟨-90823680,-23657600,-858378240⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def eastPulses : List Pulse :=
  [⟨⟨394835,-234154,10555075⟩,10565053⟩,
   ⟨⟨394835,-212412,10555075⟩,10564593⟩,
   ⟨⟨394835,-190670,10555075⟩,10564179⟩,
   ⟨⟨394835,-168928,10555075⟩,10563809⟩,
   ⟨⟨394835,-147186,10555075⟩,10563483⟩,
   ⟨⟨394835,-125444,10555075⟩,10563203⟩,
   ⟨⟨394835,-103702,10555075⟩,10562967⟩,
   ⟨⟨394835,-81960,10555075⟩,10562776⟩,
   ⟨⟨394835,-60218,10555075⟩,10562629⟩,
   ⟨⟨394835,-38476,10555075⟩,10562528⟩,
   ⟨⟨394835,-16735,10555075⟩,10562471⟩,
   ⟨⟨394835,5007,10555075⟩,10562459⟩,
   ⟨⟨394835,26749,10555075⟩,10562492⟩,
   ⟨⟨394835,48491,10555075⟩,10562569⟩,
   ⟨⟨394835,70233,10555075⟩,10562691⟩,
   ⟨⟨394835,91975,10555075⟩,10562858⟩,
   ⟨⟨394835,113717,10555075⟩,10563070⟩,
   ⟨⟨703932,215972,18818118⟩,18832518⟩,
   ⟨⟨782703,258232,20923903⟩,20940130⟩,
   ⟨⟨782703,279974,20923903⟩,20940409⟩,
   ⟨⟨782703,301716,20923903⟩,20940711⟩,
   ⟨⟨782702,323459,20923903⟩,20941036⟩,
   ⟨⟨782703,345200,20923903⟩,20941383⟩,
   ⟨⟨782703,366941,20923903⟩,20941753⟩,
   ⟨⟨782703,388683,20923903⟩,20942145⟩,
   ⟨⟨782703,410425,20923903⟩,20942560⟩,
   ⟨⟨782703,432167,20923902⟩,20942996⟩,
   ⟨⟨782703,453909,20923903⟩,20943457⟩,
   ⟨⟨782703,475651,20923903⟩,20943940⟩,
   ⟨⟨782703,497393,20923903⟩,20944445⟩,
   ⟨⟨827383,530773,22118326⟩,22140159⟩,
   ⟨⟨528791,474738,14136094⟩,14153945⟩]

def eastCert : CertPacket :=
  ⟨eastProblem,readPulse eastPulses,⟨37379,9736,999253⟩⟩

theorem eastTotals :
    (state eastCert 32).fuel = 486005417 ∧
    (state eastCert 32).dual = 485957953796608 := ⟨rfl,rfl⟩

end GFold

namespace GFold

def westProblem : FlightProblem :=
  ⟨⟨16834150400,7350528000,198889267200⟩,⟨-90823680,-55657600,-858378240⟩,
   0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩

def westPulses : List Pulse :=
  [⟨⟨396993,580279,10612667⟩,10635931⟩,
   ⟨⟨396989,558535,10612667⟩,10634767⟩,
   ⟨⟨396989,536795,10612667⟩,10633648⟩,
   ⟨⟨396989,515053,10612667⟩,10632572⟩,
   ⟨⟨396989,493311,10612667⟩,10631541⟩,
   ⟨⟨396989,471569,10612667⟩,10630555⟩,
   ⟨⟨396989,449827,10612667⟩,10629612⟩,
   ⟨⟨396989,428085,10612667⟩,10628714⟩,
   ⟨⟨396989,406343,10612667⟩,10627861⟩,
   ⟨⟨396989,384601,10612667⟩,10627052⟩,
   ⟨⟨396989,362859,10612667⟩,10626287⟩,
   ⟨⟨396989,341117,10612667⟩,10625567⟩,
   ⟨⟨396989,319375,10612667⟩,10624891⟩,
   ⟨⟨396989,297634,10612667⟩,10624260⟩,
   ⟨⟨396989,275892,10612667⟩,10623673⟩,
   ⟨⟨396989,254150,10612667⟩,10623131⟩,
   ⟨⟨396989,232408,10612667⟩,10622633⟩,
   ⟨⟨644857,362562,17238898⟩,17254765⟩,
   ⟨⟨782535,425190,20919407⟩,20938356⟩,
   ⟨⟨782535,403448,20919407⟩,20937926⟩,
   ⟨⟨782535,381706,20919407⟩,20937518⟩,
   ⟨⟨782535,359964,20919407⟩,20937133⟩,
   ⟨⟨782535,338222,20919407⟩,20936771⟩,
   ⟨⟨782535,316480,20919407⟩,20936431⟩,
   ⟨⟨782535,294738,20919407⟩,20936113⟩,
   ⟨⟨782535,272997,20919407⟩,20935819⟩,
   ⟨⟨782535,251255,20919407⟩,20935546⟩,
   ⟨⟨782535,229513,20919406⟩,20935296⟩,
   ⟨⟨782535,207771,20919407⟩,20935070⟩,
   ⟨⟨782535,186029,20919407⟩,20934865⟩,
   ⟨⟨827205,191661,22113573⟩,22129870⟩,
   ⟨⟨553437,2151,14794955⟩,14805303⟩]

def westCert : CertPacket :=
  ⟨westProblem,readPulse westPulses,⟨37371,22901,999038⟩⟩

theorem westTotals :
    (state westCert 32).fuel = 486109477 ∧
    (state westCert 32).dual = 486062262275200 := ⟨rfl,rfl⟩

end GFold

namespace GFold

def constantCert : CertPacket :=
  ⟨⟨⟨11182899200,4882944000,47815065600⟩,⟨-69893120,-30518400,-298844160⟩,
      0,-600000000,9810000,8000000,20000000,1,1,966,1000⟩,
    fun _ => ⟨⟨436832,190740,11677776⟩,11687500⟩,⟨37376,16320,999168⟩⟩

theorem constantTotals :
    (state constantCert 32).fuel = 374000000 ∧
    (state constantCert 32).dual = 374000000000000 := ⟨rfl,rfl⟩

theorem constantHold : checkContinuous constantCert = true := rfl

theorem bindingHold :
    checkContinuous bindingCert = true ∧
    (bindingCert.control 0).sigma = bindingCert.problem.ceiling := ⟨rfl,rfl⟩

theorem transverseHolds :
    checkContinuous eastCert = true ∧ checkContinuous westCert = true := ⟨rfl,rfl⟩

open SOCP Flight

/-- Two variants differ by 8 m/s in initial lateral velocity.
The first command of the binding case attains the affine upper bound. -/
theorem extra_holds {α : Type} [OField α] :
    HoldGuarantee α constantCert ∧ HoldGuarantee α bindingCert ∧
    HoldGuarantee α eastCert ∧ HoldGuarantee α westCert ∧
    (eastCert.problem.v0.y - westCert.problem.v0.y = 32000000) ∧
    (bindingCert.control 0).sigma = bindingCert.problem.ceiling ∧
    (∀ s : Trajectory α, Feasible (mission constantCert) s →
      fuel (mission constantCert) (path constantCert) ≤ fuel (mission constantCert) s) :=
  ⟨continuous_gate_soundness constantHold,continuous_gate_soundness bindingHold.1,
    continuous_gate_soundness transverseHolds.1,continuous_gate_soundness transverseHolds.2,
    rfl,bindingHold.2,exactMinimum (checks (unpackAnd constantHold).1)
      (by rw [constantTotals.1,constantTotals.2]; rfl)⟩

end GFold

namespace GFold

/-- Physical existence and a relative fuel bound for the diversion
whose first affine upper throttle bound is active. -/
theorem binding_physical {α : Type} [OField α] (full : Mass.Complete α) :
    ∃ q, ∃ u v : α, PhysicalResult bindingCert q u v :=
  continuous_physical_cost bindingHold.1 full

end GFold

/-! ## Reachable frame ranges and word comparison -/

namespace GFold

namespace Words

theorem deltaAbs (m n : Nat) : (Int.subNatNat m n).natAbs ≤ m+n := by
  unfold Int.subNatNat
  cases h : n-m with
  | zero => exact Nat.le_trans (Nat.sub_le m n) (Nat.le_add_right ..)
  | succ k =>
    have e : k+1 ≤ n := h ▸ Nat.sub_le n m
    exact Nat.le_trans e (Nat.le_add_left ..)

theorem absAdd (x y : Int) : (x+y).natAbs ≤ x.natAbs+y.natAbs := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact Nat.le_refl _
    | negSucc n => exact deltaAbs m (n+1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      have t := deltaAbs n (m+1)
      rw [Nat.add_comm n] at t
      exact t
    | negSucc n =>
      change m+n+1+1 ≤ (m+1)+(n+1)
      rw [Nat.succ_add m (n+1)]
      exact Nat.le_refl _

theorem absMul (x y : Int) : (x*y).natAbs = x.natAbs*y.natAbs := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n => exact Int.natAbs_neg (Int.ofNat (m*(n+1)))
  | negSucc m =>
    cases y with
    | ofNat n => exact Int.natAbs_neg (Int.ofNat ((m+1)*n))
    | negSucc n => rfl

theorem absSub (x y : Int) : (x-y).natAbs ≤ x.natAbs+y.natAbs := by
  have t := absAdd x (-y)
  rw [Int.natAbs_neg] at t
  exact t

theorem sumBound {x y : Int} {m n : Nat} (h : x.natAbs ≤ m) (k : y.natAbs ≤ n) :
    (x+y).natAbs ≤ m+n := Nat.le_trans (absAdd x y) (Nat.add_le_add h k)

theorem prodBound {x y : Int} {m n : Nat} (h : x.natAbs ≤ m) (k : y.natAbs ≤ n) :
    (x*y).natAbs ≤ m*n := by rw [absMul]; exact Nat.mul_le_mul h k

theorem timesBound (a : Nat) {x : Int} {m : Nat} (h : x.natAbs ≤ m) :
    (Int.ofNat a*x).natAbs ≤ a*m := prodBound (Nat.le_refl _) h

end Words

end GFold

namespace GFold

namespace Words

theorem rangeAbs {m : Nat} {v : Int} (h : InRange (Int.ofNat m) v) : v.natAbs ≤ m := by
  cases v with
  | ofNat n => exact (naturalLE _ _).mpr h.2
  | negSucc n =>
    have e : Int.NonNeg (Int.negSucc n + -(-Int.ofNat m)) := h.1
    rw [Int.neg_neg] at e
    exact (naturalLE (n+1) m).mpr e

theorem positiveAbs {v : Int} {n : Nat} (h : 0 < v) (k : v ≤ Int.ofNat n) :
    v.natAbs ≤ n := by
  cases v with
  | ofNat m => exact (naturalLE _ _).mpr k
  | negSucc m =>
    change Int.NonNeg (Int.negSucc (m+1)) at h
    cases h

abbrev Bound3 (m : Nat) (v : Vec3 Int) :=
  v.x.natAbs ≤ m ∧ v.y.natAbs ≤ m ∧ v.z.natAbs ≤ m

theorem boundedBox {v : Vec3 Int} {n : Nat} (h : Box (Int.ofNat n) v) : Bound3 n v :=
  ⟨rangeAbs h.1,rangeAbs h.2.1,rangeAbs h.2.2⟩

theorem dotBound {m n : Nat} {v u : Vec3 Int}
    (x : Bound3 m v) (y : Bound3 n u) :
    (idot v u).natAbs ≤ m*n+m*n+m*n :=
  sumBound (sumBound (prodBound x.1 y.1) (prodBound x.2.1 y.2.1)) (prodBound x.2.2 y.2.2)

end Words

end GFold

namespace GFold

namespace Words

theorem positiveForm {x : Int} (h : 0 < x) :
    ∃ n : Nat, x = Int.ofNat n ∧ 0 < n := by
  cases x with
  | ofNat m => exact ⟨m,rfl,(naturalLT _ _).mpr h⟩
  | negSucc m =>
    change Int.NonNeg (Int.negSucc (m+1)) at h
    cases h

theorem positiveUpper {x y : Int} (h : 0 < x) (t : x < y) : 0 < y := by
  obtain ⟨m,rfl,p⟩ := positiveForm h
  cases y with
  | ofNat n => exact (naturalLT _ _).mp (Nat.lt_trans p ((naturalLT _ _).mpr t))
  | negSucc n =>
    change Int.NonNeg (Int.negSucc (n+m+1)) at t
    cases t

theorem nonnegativeThrust {p : FlightProblem} {f : Int} {w : Pulse}
    (c : Coefficients p) (e : ConeStep w) (t : LinearStep p f w) :
    ∃ n : Nat, w.u.z = Int.ofNat n := by
  have a := c.2.2.2.2.2.2.2.2.2.1
  have b := positiveUpper a c.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨m,u,hu⟩ := positiveForm a
  obtain ⟨n,v,hv⟩ := positiveForm b
  obtain ⟨k,s,hk⟩ := positiveForm e.2.1
  have h := t.1
  rw [u,v,s] at h
  cases eq : w.u.z with
  | ofNat z => exact ⟨z,rfl⟩
  | negSucc z =>
    rw [eq] at h
    change Int.NonNeg (Int.negOfNat (n*(z+1)) + Int.negOfNat (m*k)) at h
    have r := Nat.mul_pos hu hk
    have l := Nat.mul_pos hv (Nat.succ_pos z)
    cases e1 : n*(z+1) with
    | zero => rw [e1] at l; exact False.elim (Nat.not_lt_zero _ l)
    | succ i =>
      cases e2 : m*k with
      | zero => rw [e2] at r; exact False.elim (Nat.not_lt_zero _ r)
      | succ j =>
        rw [e1,e2] at h
        change Int.NonNeg (Int.negSucc (i+j+1)) at h
        cases h

end Words

end GFold

namespace GFold

namespace Words

theorem absDiff {a b t : Nat} (e : a ≤ t) (f : b ≤ t) :
    (Int.ofNat a - Int.ofNat b).natAbs ≤ t := by
  cases b with
  | zero => exact e
  | succ b =>
    change (Int.subNatNat a (b+1)).natAbs ≤ t
    unfold Int.subNatNat
    cases r : b+1-a with
    | zero => exact Nat.le_trans (Nat.sub_le ..) e
    | succ k =>
      have s : k+1 ≤ b+1 := r ▸ Nat.sub_le (b+1) a
      exact Nat.le_trans s f

theorem acceleration {p : FlightProblem} {f : Int} {w : Pulse}
    (c : Coefficients p) (e : ConeStep w) (t : LinearStep p f w) :
    Bound3 25000000 (net p w.u) := by
  have b := boundedBox (n := 25000000) e.1
  obtain ⟨n,en⟩ := nonnegativeThrust c e t
  obtain ⟨m,em,_⟩ := positiveForm c.1
  have h := b.2.2
  have q := c.2.1
  rw [en] at h
  rw [em] at q
  refine ⟨b.1,b.2.1,?_⟩
  change (w.u.z - p.gravity).natAbs ≤ _
  rw [en,em]
  exact absDiff h ((naturalLE _ _).mpr q)

def speedCap (k : Nat) := 40000000000 + 125000000*k
def positionCap (k : Nat) := 10000000000000 + 440625000000*k

theorem speedMax {k : Nat} (hk : k ≤ 32) : speedCap k ≤ 44000000000 :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 125000000 hk) 40000000000

theorem positionMax {k : Nat} (hk : k ≤ 32) : positionCap k ≤ 24100000000000 :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 440625000000 hk) 10000000000000

theorem speedStep {v a : Int} {k : Nat} (hv : v.natAbs ≤ speedCap k)
    (ha : a.natAbs ≤ 25000000) : (nextVel v a).natAbs ≤ speedCap (k+1) := by
  unfold speedCap
  rw [Nat.mul_succ,← Nat.add_assoc]
  exact sumBound hv (timesBound 5 ha)

theorem positionStep {r v a : Int} {k : Nat} (hk : k ≤ 32)
    (hr : r.natAbs ≤ positionCap k) (hv : v.natAbs ≤ speedCap k)
    (ha : a.natAbs ≤ 25000000) : (nextPos r v a).natAbs ≤ positionCap (k+1) := by
  unfold positionCap
  rw [Nat.mul_succ,← Nat.add_assoc]
  exact sumBound hr (sumBound (timesBound 10 (Nat.le_trans hv (speedMax hk)))
    (timesBound 25 ha))

end Words

end GFold

namespace GFold

namespace Words

/-- Conditions known immediately before integrating step n−1. They do
not assume that the endpoint passes any position or reserve check. -/
def Prefix (c : CertPacket) (n : Nat) : Prop :=
  Initial c ∧ ∀ k, k < n →
    ConeStep (c.control k) ∧ LinearStep c.problem (state c k).fuel (c.control k)

structure Caps (s : Frame) (n : Nat) : Prop where
  position : Bound3 (positionCap n) s.r
  speed : Bound3 (speedCap n) s.v
  fuel : s.fuel.natAbs ≤ 25000000*n
  dual : s.dual.natAbs ≤ 75000000000000*n

theorem prefixBounds {c : CertPacket} {n : Nat} (h : Prefix c n) (hn : n ≤ 32) :
    Caps (state c n) n := by
  induction n with
  | zero =>
    have u := h.1.1
    exact ⟨boundedBox (n := 10000000000000) u.1,boundedBox (n := 40000000000) u.2.1,
      Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have e := Nat.le_of_succ_le hn
    have old := ih ⟨h.1,fun k hk => h.2 k (Nat.lt_succ_of_lt hk)⟩ e
    have s := h.2 n (Nat.lt_succ_self _)
    have a := acceleration h.1.2.1 s.1 s.2
    have u := old.position
    have v := old.speed
    have t := dotBound (boundedBox (n := 1000000) h.1.2.2.1) (boundedBox (n := 25000000) s.1.1)
    refine ⟨⟨positionStep e u.1 v.1 a.1,positionStep e u.2.1 v.2.1 a.2.1,
      positionStep e u.2.2 v.2.2 a.2.2⟩,
      ⟨speedStep v.1 a.1,speedStep v.2.1 a.2.1,speedStep v.2.2 a.2.2⟩,?_,?_⟩
    · rw [Nat.mul_succ]
      exact sumBound old.fuel (positiveAbs (n := 25000000) s.1.2.1 s.1.2.2.1)
    · rw [Nat.mul_succ]
      exact sumBound old.dual t

theorem boundedMore {m n : Nat} {u : Vec3 Int} (h : Bound3 m u) (k : m ≤ n) : Bound3 n u :=
  ⟨Nat.le_trans h.1 k,Nat.le_trans h.2.1 k,Nat.le_trans h.2.2 k⟩

theorem frameBounds {c : CertPacket} {n : Nat} (h : Prefix c n) (hn : n ≤ 32) :
    let s := state c n
    Bound3 24100000000000 s.r ∧ Bound3 44000000000 s.v ∧
    s.fuel.natAbs ≤ 800000000 ∧ s.dual.natAbs ≤ 2400000000000000 :=
  let b := prefixBounds h hn
  ⟨boundedMore b.position (positionMax hn),boundedMore b.speed (speedMax hn),
    Nat.le_trans b.fuel (Nat.mul_le_mul_left 25000000 hn),
    Nat.le_trans b.dual (Nat.mul_le_mul_left 75000000000000 hn)⟩

end Words

end GFold

namespace GFold

namespace Words

def magnitudeWord (x : Int) := x.natAbs.toUInt64

theorem encoded {v : Int} (h : v.natAbs < 36028797018963968) :
    Magnitude v (magnitudeWord v) ∧ SafePosition (magnitudeWord v) := by
  have t : (magnitudeWord v).toNat = v.natAbs :=
    short (Nat.lt_trans h (show 36028797018963968 < width from by decide))
  exact ⟨t.symm,Nat.lt_of_le_of_lt (Nat.le_of_eq t) h⟩

theorem weightedMagnitude {v p : Int} (hv : v.natAbs ≤ 24320000000000)
    (a : 0 < p) (b : p ≤ 1000) :
    Magnitude (v*p) (magnitudeWord (v*p)) ∧ SafePosition (magnitudeWord (v*p)) :=
  encoded (Nat.lt_of_le_of_lt (prodBound hv (positiveAbs (n := 1000) a b)) (by decide))

def glideWords (p : FlightProblem) (r : Vec3 Int) : Bool :=
  if 0 ≤ r.z then positionOK (magnitudeWord (r.x*p.glideQ))
    (magnitudeWord (r.y*p.glideQ)) (magnitudeWord (r.z*p.glideP))
  else false

theorem glideWordMap {p : FlightProblem} {r : Vec3 Int}
    (m : Coefficients p) (h : Bound3 24320000000000 r) :
    glideWords p r = true ↔ AtKnot p r := by
  have t := m.2.2.2.2.2
  have a := weightedMagnitude h.1 t.2.2.1 t.2.2.2.1
  have b := weightedMagnitude h.2.1 t.2.2.1 t.2.2.2.1
  have c := weightedMagnitude h.2.2 t.1 t.2.1
  unfold glideWords
  split
  · next z => exact glide_exact a.2 b.2 c.2 a.1 b.1 c.1 z
  · next z => exact ⟨fun q => (by cases q),fun u => False.elim (z u.1)⟩

theorem handleBound {s : Frame} (r : Bound3 24100000000000 s.r)
    (v : Bound3 44000000000 s.v) : Bound3 24320000000000 (handle s) :=
  ⟨sumBound r.1 (timesBound 5 v.1),sumBound r.2.1 (timesBound 5 v.2.1),
    sumBound r.2.2 (timesBound 5 v.2.2)⟩

/-- All positions actually visited by the check, including the first
failing position, fit the two-word algorithm. -/
theorem glide_replay {c : CertPacket} {n : Nat} (h : Prefix c n) (hn : n ≤ 32) :
    let s := state c n
    (glideWords c.problem s.r = true ↔ AtKnot c.problem s.r) ∧
    (glideWords c.problem (handle s) = true ↔ AtKnot c.problem (handle s)) := by
  have b := frameBounds h hn
  exact ⟨glideWordMap h.1.2.1 (boundedMore b.1 (by decide)),
    glideWordMap h.1.2.1 (handleBound b.1 b.2.1)⟩

end Words

end GFold

/-! ## Integer endpoint equations and divisibility obstructions -/

namespace GFold.Grid

open Int (ofNat subNatNat)

theorem shrink (m n : Nat) : subNatNat (m+1) (n+1) = subNatNat m n := by
  unfold subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem trim (m n k : Nat) : subNatNat (m+k) (n+k) = subNatNat m n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, Nat.add_succ, shrink, ih]

theorem nonnegative (n : Nat) : subNatNat n 0 = ofNat n := by
  unfold subNatNat
  rw [Nat.zero_sub]
  rfl

theorem nonpositive (n : Nat) : subNatNat 0 n = -ofNat n := by
  cases n <;> rfl

theorem difference (x : Int) : ∃ a b, x = subNatNat a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (nonnegative a).symm⟩
  | negSucc b => exact ⟨0, b+1, rfl⟩

theorem opposite (m n : Nat) : -subNatNat m n = subNatNat n m := by
  induction m generalizing n with
  | zero => rw [nonpositive, nonnegative, Int.neg_neg]
  | succ m ih =>
    cases n with
    | zero => rw [nonnegative, nonpositive]
    | succ n => rw [shrink, shrink, ih]

theorem commute (x y : Int) : x + y = y + x := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact congrArg ofNat (Nat.add_comm m n)
    | negSucc n => rfl
  | negSucc m =>
    cases y with
    | ofNat n => rfl
    | negSucc n => exact congrArg (fun t => Int.negSucc (t+1)) (Nat.add_comm m n)

theorem add_nat (m n k : Nat) :
    subNatNat m n + ofNat k = subNatNat (m+k) n := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add]
    cases n with
    | zero => rw [nonnegative, nonnegative, commute]; exact Int.add_zero _
    | succ n => rfl
  | succ m ih =>
    cases n with
    | zero => rw [nonnegative, nonnegative]; rfl
    | succ n => rw [shrink, Nat.succ_add, shrink, ih]

theorem sub_nat (m n k : Nat) :
    subNatNat m n + -ofNat k = subNatNat m (n+k) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rw [Nat.zero_add, nonnegative, nonpositive, commute]; exact Int.add_zero _
    | succ n =>
      cases k with
      | zero => exact Int.add_zero _
      | succ k => rw [Nat.succ_add n]; rfl
  | succ m ih =>
    cases n with
    | zero =>
      rw [nonnegative, Nat.zero_add]
      cases k with
      | zero => rw [nonnegative]; rfl
      | succ k => rfl
    | succ n => rw [shrink, Nat.succ_add, shrink, ih]

theorem add_differences (a b m n : Nat) :
    subNatNat a b + subNatNat m n = subNatNat (a+m) (b+n) := by
  induction m generalizing n with
  | zero => rw [nonpositive, sub_nat, Nat.add_zero]
  | succ m ih =>
    cases n with
    | zero => rw [nonnegative, add_nat, Nat.add_zero b]
    | succ n => rw [shrink, Nat.add_succ, Nat.add_succ, shrink, ih]

theorem associate (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a, b, rfl⟩ := difference x
  obtain ⟨c, d, rfl⟩ := difference y
  obtain ⟨e, f, rfl⟩ := difference z
  rw [add_differences, add_differences, add_differences, add_differences,
    Nat.add_assoc, Nat.add_assoc]

theorem cancel (x : Int) : x + -x = 0 := by
  obtain ⟨a, b, rfl⟩ := difference x
  rw [opposite, add_differences, Nat.add_comm b, ← Nat.zero_add (a+b), trim]
  rfl

end GFold.Grid

namespace GFold.Grid

open Int (ofNat subNatNat)

theorem zero_add (x : Int) : 0+x = x := (commute 0 x).trans (Int.add_zero _)

theorem add_four (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
  rw [← associate, associate a b, commute b c, ← associate, associate]

theorem neg_sum (x y : Int) : -(x+y) = -x + -y := by
  obtain ⟨a, b, rfl⟩ := difference x
  obtain ⟨c, d, rfl⟩ := difference y
  rw [add_differences, opposite, opposite, opposite, add_differences]

theorem sub_add (x y : Int) : x-y+y = x := by
  rw [Int.sub_eq_add_neg, associate, commute (-y), cancel, Int.add_zero]

theorem add_sub (x y : Int) : x+y-y = x := by
  rw [Int.sub_eq_add_neg, associate, cancel, Int.add_zero]

theorem sub_eq {x y z : Int} : x-y = z ↔ x = z+y :=
  ⟨fun h => (sub_add x y).symm.trans (congrArg (· + y) h),
    fun h => h ▸ add_sub z y⟩

theorem swap (x y : Int) : x*y = y*x := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact congrArg ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg (fun t => -ofNat t) (Nat.mul_comm m (n+1))
  | negSucc m =>
    cases y with
    | ofNat n => exact congrArg (fun t => -ofNat t) (Nat.mul_comm (m+1) n)
    | negSucc n => exact congrArg ofNat (Nat.mul_comm (m+1) (n+1))

theorem zero_mul (x : Int) : 0*x = 0 := (swap 0 x).trans (Int.mul_zero _)

theorem mul_neg (x y : Int) : x * -y = -(x*y) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero => rw [show ofNat 0 = 0 from rfl, Int.neg_zero, Int.mul_zero]; rfl
    | succ n =>
      cases x with
      | ofNat m => rfl
      | negSucc m => exact (Int.neg_neg (ofNat ((m+1)*(n+1)))).symm
  | negSucc n =>
    cases x with
    | ofNat m => exact (Int.neg_neg (ofNat (m*(n+1)))).symm
    | negSucc m => rfl

theorem neg_mul (x y : Int) : -x * y = -(x*y) := by
  rw [swap, mul_neg, swap]

theorem signed (x : Int) : ∃ a, x = ofNat a ∨ x = -ofNat a := by
  cases x with
  | ofNat n => exact ⟨n, Or.inl rfl⟩
  | negSucc n => exact ⟨n+1, Or.inr rfl⟩

theorem group (x y z : Int) : x*y*z = x*(y*z) := by
  obtain ⟨m, hm⟩ := signed x
  obtain ⟨n, hn⟩ := signed y
  obtain ⟨k, hk⟩ := signed z
  have t : ofNat m * ofNat n * ofNat k = ofNat m * (ofNat n * ofNat k) :=
    congrArg ofNat (Words.regroup m n k)
  cases hm with
  | inl a =>
    cases hn with
    | inl b =>
      cases hk with
      | inl c => rw [a,b,c,t]
      | inr c => rw [a,b,c,mul_neg,mul_neg,mul_neg,t]
    | inr b =>
      cases hk with
      | inl c => rw [a,b,c,mul_neg,neg_mul,neg_mul,mul_neg,t]
      | inr c => rw [a,b,c,mul_neg,neg_mul,mul_neg,neg_mul,mul_neg,mul_neg,mul_neg,t]
  | inr a =>
    cases hn with
    | inl b =>
      cases hk with
      | inl c => rw [a,b,c,neg_mul,neg_mul,neg_mul,t]
      | inr c => rw [a,b,c,neg_mul,neg_mul,mul_neg,neg_mul,mul_neg,mul_neg,t]
    | inr b =>
      cases hk with
      | inl c => rw [a,b,c,neg_mul,mul_neg,neg_mul,neg_mul,neg_mul,neg_mul,mul_neg,t]
      | inr c =>
        rw [a,b,c,neg_mul,mul_neg,neg_mul,neg_mul,mul_neg,neg_mul,neg_mul,mul_neg,
          mul_neg,mul_neg,t]

theorem scale_diff (k a b : Nat) :
    ofNat k * subNatNat a b = subNatNat (k*a) (k*b) := by
  induction a generalizing b with
  | zero =>
    rw [nonpositive, mul_neg, Nat.mul_zero, nonpositive]
    rfl
  | succ a ih =>
    cases b with
    | zero => rw [nonnegative, Nat.mul_zero, nonnegative]; rfl
    | succ b => rw [shrink, Nat.mul_succ, Nat.mul_succ, trim, ih]

theorem distribute (x y z : Int) : x * (y+z) = x*y + x*z := by
  obtain ⟨k, h⟩ := signed x
  obtain ⟨a,b,rfl⟩ := difference y
  obtain ⟨c,d,rfl⟩ := difference z
  have t : ofNat k * (subNatNat a b + subNatNat c d) =
      ofNat k * subNatNat a b + ofNat k * subNatNat c d := by
    rw [add_differences, scale_diff, scale_diff, scale_diff, add_differences,
      Nat.mul_add, Nat.mul_add]
  cases h with
  | inl e => rw [e, t]
  | inr e => rw [e, neg_mul, neg_mul, neg_mul, t, neg_sum]

theorem expand (x y z : Int) : (x+y)*z = x*z + y*z := by
  rw [swap, distribute, swap z x, swap z y]

theorem sub_mul (x y z : Int) : (x-y)*z = x*z-y*z := by
  rw [Int.sub_eq_add_neg, expand, neg_mul, Int.sub_eq_add_neg]

theorem mul_sub (x y z : Int) : x*(y-z) = x*y-x*z := by
  rw [Int.sub_eq_add_neg, distribute, mul_neg, Int.sub_eq_add_neg]

end GFold.Grid

namespace GFold.Grid

open Int (ofNat tdiv tmod)

/-- The two divisions below truncate towards zero on signed operands. -/
theorem signed_division (x : Int) {d : Nat} (hd : 0 < d) :
    tmod x (ofNat d) + ofNat d * tdiv x (ofNat d) = x := by
  cases x with
  | ofNat n => exact congrArg ofNat (Words.splitNat n d hd)
  | negSucc n =>
    change -ofNat ((n+1)%d) + ofNat d * -ofNat ((n+1)/d) = -ofNat (n+1)
    rw [mul_neg, ← neg_sum]
    exact congrArg (fun t => -ofNat t) (Words.splitNat (n+1) d hd)

theorem exact_factor {x : Int} {d : Nat} (hd : 0 < d) (h : tmod x (ofNat d) = 0) :
    ofNat d * tdiv x (ofNat d) = x := by
  have t := signed_division x hd
  rw [h, zero_add] at t
  exact t

theorem natural_factor (n : Nat) {d : Nat} (hd : 0 < d) : d*n/d = n := by
  have t := Project.floor_bounds hd (d*n)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    exact fun b => Nat.not_lt_of_le t.1 (Nat.mul_lt_mul_of_pos_left b hd)
  · apply Nat.le_of_not_gt
    exact fun b => Nat.not_le_of_gt t.2 (Nat.mul_le_mul_left d b)

theorem recover_factor (x : Int) {d : Nat} (hd : 0 < d) :
    tdiv (ofNat d * x) (ofNat d) = x := by
  cases x with
  | ofNat n => exact congrArg ofNat (natural_factor n hd)
  | negSucc n =>
    change tdiv (-ofNat (d*(n+1))) (ofNat d) = -ofNat (n+1)
    rw [Project.negative_quotient hd, natural_factor _ hd]

theorem exact_multiple (x : Int) {d : Nat} (hd : 0 < d) :
    tmod (ofNat d * x) (ofNat d) = 0 := by
  have t := signed_division (ofNat d*x) hd
  rw [recover_factor x hd] at t
  have q := congrArg (· - ofNat d*x) t
  rw [add_sub, Int.sub_eq_add_neg, cancel] at q
  exact q

end GFold.Grid

namespace GFold.Grid

open Int (ofNat)

/-- The centred moment weights run from -31 to 31 in steps of two. -/
def weight (k : Nat) := 2 * ofNat k - 31
def lever (k : Nat) := 5 * (1 - weight k)

theorem weight_step (k : Nat) : weight (k+1) = weight k + 2 := by
  change 2 * (ofNat k + 1) - 31 = 2 * ofNat k - 31 + 2
  rw [distribute, Int.sub_eq_add_neg, Int.sub_eq_add_neg, associate,
    commute (2*1), ← associate]
  rfl

theorem weight_odd (k : Nat) : 1 + weight k = 2 * (ofNat k - 15) := by
  unfold weight
  rw [Int.sub_eq_add_neg, ← associate, commute 1, associate, mul_sub,
    Int.sub_eq_add_neg]
  rfl

theorem lever_step (k : Nat) : lever (k+1) = -(5 * (1 + weight k)) := by
  unfold lever
  rw [weight_step, Int.sub_eq_add_neg, neg_sum, commute (-weight k),
    ← associate, ← mul_neg, neg_sum]
  rfl

theorem lever_velocity (k : Nat) : 10 + lever (k+1) = lever k := by
  rw [lever_step, distribute, neg_sum, ← associate, lever, Int.sub_eq_add_neg,
    distribute, mul_neg]
  rfl

theorem lever_acceleration (k : Nat) : 25 + lever (k+1) * 5 = -(25 * weight k) := by
  rw [lever_step, swap (-(5 * _)), mul_neg, ← group, distribute, neg_sum,
    ← associate, show 25 + -(5 * 5 * 1 : Int) = 0 from rfl, zero_add]
  rfl

/-- Subtracting the weighted change in velocity leaves only the
centred acceleration moment. -/
theorem lever_identity (k : Nat) (r v a : Int) :
    nextPos r v a + lever (k+1) * nextVel v a =
    r + lever k * v - 25 * (weight k * a) := by
  unfold nextPos nextVel
  rw [associate, distribute, ← group (lever _), add_four, ← expand, ← expand,
    lever_velocity, lever_acceleration, neg_mul, group, ← associate]
  rfl

def accum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => accum f n + f n

def moment (u : Nat → Int) (n : Nat) := accum (fun i => weight i * u i) n

theorem accum_sub (f g : Nat → Int) (n : Nat) :
    accum (fun i => f i - g i) n = accum f n - accum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accum, accum, accum, ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, neg_sum, add_four]
    
theorem accum_constant (g : Int) (n : Nat) :
    accum (fun _ => g) n = ofNat n * g := by
  induction n with
  | zero => exact (zero_mul g).symm
  | succ n ih =>
    rw [accum, ih, show ofNat (n+1) = ofNat n+1 from rfl, expand, Int.one_mul]

theorem moment_net (u : Nat → Int) (g : Int) (n : Nat) :
    moment (fun i => u i - g) n = moment u n - accum weight n * g := by
  induction n with
  | zero => rw [moment, moment, accum, accum, accum, zero_mul]; rfl
  | succ n ih =>
    change moment (fun i => u i - g) n + weight n * (u n - g) =
      moment u n + weight n * u n - (accum weight n + weight n)*g
    rw [ih, mul_sub, expand, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, neg_sum, add_four]

theorem parity_identity (u : Nat → Int) (n : Nat) :
    accum u n + moment u n = 2 * accum (fun k => (ofNat k-15)*u k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change accum u n + u n + (moment u n + weight n * u n) =
      2 * (accum (fun k => (ofNat k-15)*u k) n + (ofNat n-15)*u n)
    rw [add_four, ih, distribute, ← group 2, ← weight_odd, expand, Int.one_mul]

end GFold.Grid

namespace GFold.Grid

def impulse (v g : Int) := 160*g-v
def offset (r v : Int) := r+160*v

abbrev Motion (r v u : Nat → Int) (g : Int) :=
  ∀ k, r (k+1) = nextPos (r k) (v k) (u k-g) ∧ v (k+1) = nextVel (v k) (u k-g)

theorem velocity_sum {r v u : Nat → Int} {g : Int} (h : Motion r v u g) (n : Nat) :
    v n = v 0 + 5 * accum (fun i => u i-g) n := by
  induction n with
  | zero => rw [accum, Int.mul_zero, Int.add_zero]
  | succ n ih => rw [(h n).2, nextVel, ih, associate, accum, distribute]

theorem position_sum {r v u : Nat → Int} {g : Int} (h : Motion r v u g) (n : Nat) :
    r n + lever n * v n + 25 * moment (fun i => u i-g) n = offset (r 0) (v 0) := by
  induction n with
  | zero => rw [moment, accum, Int.mul_zero, Int.add_zero]; rfl
  | succ n ih =>
    change r (n+1) + lever (n+1) * v (n+1) +
      25 * (moment (fun i => u i-g) n + weight n * (u n-g)) = _
    rw [(h n).1, (h n).2, lever_identity, distribute, commute (25 * moment _ _),
      ← associate, sub_add, ih]

theorem velocity_row {r v u : Nat → Int} {g : Int} (h : Motion r v u g) :
    v 32 + impulse (v 0) g = 5 * accum u 32 := by
  have t := velocity_sum h 32
  rw [accum_sub u (fun _ => g), accum_constant, mul_sub, ← group 5,
    show (5 : Int) * Int.ofNat 32 = 160 from rfl, Int.sub_eq_add_neg,
    commute (v 0), associate] at t
  rw [t, impulse, Int.sub_eq_add_neg, associate, add_four (-(160*g)), cancel,
    commute (-(160*g)), cancel, zero_add, Int.add_zero]

theorem position_row {r v u : Nat → Int} {g : Int} (h : Motion r v u g) :
    r 32 + lever 32 * v 32 + 25 * moment u 32 = offset (r 0) (v 0) := by
  have t := position_sum h 32
  rw [moment_net, show accum weight 32 = 0 from rfl, zero_mul,
    Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero] at t
  exact t

abbrev Equations (r v g : Int) (u : Nat → Int) :=
  impulse v g = 5 * accum u 32 ∧ offset r v = 25 * moment u 32

theorem zero_left {a b : Int} (h : a+b = b) : a = 0 := by
  have e := congrArg (· - b) h
  rw [add_sub, Int.sub_eq_add_neg, cancel] at e
  exact e

/-- Exact elimination of the two integer state recurrences. -/
theorem row_equations {r v u : Nat → Int} {g : Int} (h : Motion r v u g) :
    r 32 = 0 ∧ v 32 = 0 ↔ Equations (r 0) (v 0) g u := by
  have a := velocity_row h
  have b := position_row h
  constructor
  · intro y
    rw [y.2, zero_add] at a
    rw [y.1, y.2, Int.mul_zero, zero_add, zero_add] at b
    exact ⟨a, b.symm⟩
  · intro y
    have e := zero_left (a.trans y.1.symm)
    rw [e, Int.mul_zero, Int.add_zero] at b
    exact ⟨zero_left (b.trans y.2), e⟩

end GFold.Grid

namespace GFold.Grid

open Int (ofNat tdiv tmod)

/-- Divisibility and parity are evaluated with the signed C remainder. -/
abbrev OnGrid (j p : Int) :=
  tmod j 5 = 0 ∧ tmod p 25 = 0 ∧ tmod (tdiv j 5 + tdiv p 25) 2 = 0

def rowReason (j p : Int) : Nat :=
  if tmod j 5 ≠ 0 then 6 else
  if tmod p 25 ≠ 0 then 7 else
  if tmod (tdiv j 5 + tdiv p 25) 2 ≠ 0 then 8 else 0

theorem row_reason (j p : Int) : rowReason j p = 0 ↔ OnGrid j p := by
  unfold rowReason
  split
  · next e => exact ⟨fun h => False.elim (by contradiction), fun h => False.elim (e h.1)⟩
  · next e =>
    split
    · next a => exact ⟨fun h => False.elim (by contradiction), fun h => False.elim (a h.2.1)⟩
    · next a =>
      split
      · next b => exact ⟨fun h => False.elim (by contradiction), fun h => False.elim (b h.2.2)⟩
      · next b => exact ⟨fun _ => ⟨Decidable.byContradiction e, Decidable.byContradiction a,
          Decidable.byContradiction b⟩, fun _ => rfl⟩

theorem equations_grid {r v g : Int} {u : Nat → Int} (e : Equations r v g u) :
    OnGrid (impulse v g) (offset r v) := by
  rw [e.1, e.2]
  refine ⟨exact_multiple _ (d := 5) (by decide), exact_multiple _ (d := 25) (by decide), ?_⟩
  have a : tdiv (5 * accum u 32) 5 = accum u 32 := recover_factor _ (d := 5) (by decide)
  have b : tdiv (25 * moment u 32) 25 = moment u 32 := recover_factor _ (d := 25) (by decide)
  rw [a, b, parity_identity]
  exact exact_multiple _ (d := 2) (by decide)

/-- Slots 15 and 16 have weights -1 and 1. This inverse enforces only
the two endpoint rows, without any thrust or path inequalities. -/
def pair (s h : Int) (k : Nat) :=
  cond (decide (k = 15)) (s-h) (cond (decide (k = 16)) h 0)

def inverse (j p : Int) :=
  pair (tdiv j 5) (tdiv (tdiv j 5 + tdiv p 25) 2)

theorem tail_zero (s h : Int) (k : Nat) : pair s h (17+k) = 0 := by
  have a : 17+k ≠ 15 := fun e => Nat.not_lt_of_le (Nat.le_of_eq e)
    (Nat.lt_of_lt_of_le (by decide : 15 < 17) (Nat.le_add_right _ _))
  have b : 17+k ≠ 16 := fun e => Nat.not_lt_of_le (Nat.le_of_eq e)
    (Nat.lt_of_lt_of_le (by decide : 16 < 17) (Nat.le_add_right _ _))
  unfold pair
  rw [decide_eq_false a, decide_eq_false b]
  rfl

theorem pair_rows (s h : Int) (n : Nat) :
    accum (pair s h) (17+n) = s ∧ moment (pair s h) (17+n) = 2*h-s := by
  induction n with
  | zero =>
    constructor
    · change 0+(s-h)+h = s
      rw [zero_add, sub_add]
    · change 0+(-1)*(s-h)+1*h = 2*h-s
      rw [zero_add, neg_mul, Int.one_mul, Int.one_mul, Int.sub_eq_add_neg, neg_sum,
        Int.neg_neg, associate, commute (-s), ← Int.one_mul h, ← expand, Int.one_mul]
      rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change accum (pair s h) (17+n) + pair s h (17+n) = s ∧
      moment (pair s h) (17+n) + weight (17+n)*pair s h (17+n) = _
    rw [tail_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
    exact ih

theorem inverse_rows {j p : Int} (g : OnGrid j p) :
    j = 5 * accum (inverse j p) 32 ∧ p = 25 * moment (inverse j p) 32 := by
  have a : 5 * tdiv j 5 = j := exact_factor (d := 5) (by decide) g.1
  have b : 25 * tdiv p 25 = p := exact_factor (d := 25) (by decide) g.2.1
  have c : 2 * tdiv (tdiv j 5 + tdiv p 25) 2 = tdiv j 5 + tdiv p 25 :=
    exact_factor (d := 2) (by decide) g.2.2
  have d : accum (inverse j p) 32 = tdiv j 5 ∧
      moment (inverse j p) 32 = 2 * tdiv (tdiv j 5 + tdiv p 25) 2 - tdiv j 5 :=
    pair_rows _ _ 15
  rw [d.1, d.2, c, commute (tdiv j 5), add_sub]
  exact ⟨a.symm, b.symm⟩

end GFold.Grid

namespace GFold.Grid

abbrev Terminal (c : CertPacket) := ZeroAt (state c 32).r ∧ ZeroAt (state c 32).v

abbrev Rows (c : CertPacket) :=
  Equations c.problem.r0.x c.problem.v0.x 0 (fun k => (c.control k).u.x) ∧
  Equations c.problem.r0.y c.problem.v0.y 0 (fun k => (c.control k).u.y) ∧
  Equations c.problem.r0.z c.problem.v0.z c.problem.gravity (fun k => (c.control k).u.z)

/-- Each coordinate uses exactly the integer recurrence of the packet evaluator. -/
theorem endpoint_equations (c : CertPacket) : Terminal c ↔ Rows c := by
  have x : Motion (fun k => (state c k).r.x) (fun k => (state c k).v.x)
      (fun k => (c.control k).u.x) 0 := by
    intro k
    rw [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero]
    exact ⟨rfl, rfl⟩
  have y : Motion (fun k => (state c k).r.y) (fun k => (state c k).v.y)
      (fun k => (c.control k).u.y) 0 := by
    intro k
    rw [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero]
    exact ⟨rfl, rfl⟩
  have z : Motion (fun k => (state c k).r.z) (fun k => (state c k).v.z)
      (fun k => (c.control k).u.z) c.problem.gravity := fun _ => ⟨rfl, rfl⟩
  constructor
  · intro h
    exact ⟨(row_equations x).mp ⟨h.1.1, h.2.1⟩,
      (row_equations y).mp ⟨h.1.2.1, h.2.2.1⟩, (row_equations z).mp ⟨h.1.2.2, h.2.2.2⟩⟩
  · intro h
    have a := (row_equations x).mpr h.1
    have b := (row_equations y).mpr h.2.1
    have d := (row_equations z).mpr h.2.2
    exact ⟨⟨a.1, b.1, d.1⟩, a.2, b.2, d.2⟩

abbrev Aligned (p : FlightProblem) :=
  OnGrid (impulse p.v0.x 0) (offset p.r0.x p.v0.x) ∧
  OnGrid (impulse p.v0.y 0) (offset p.r0.y p.v0.y) ∧
  OnGrid (impulse p.v0.z p.gravity) (offset p.r0.z p.v0.z)

theorem necessary {c : CertPacket} (h : Terminal c) : Aligned c.problem :=
  let e := (endpoint_equations c).mp h
  ⟨equations_grid e.1, equations_grid e.2.1, equations_grid e.2.2⟩

/-- This witness solves the two terminal equations only. -/
def witness (p : FlightProblem) : CertPacket :=
  ⟨p, fun k => ⟨⟨inverse (impulse p.v0.x 0) (offset p.r0.x p.v0.x) k,
    inverse (impulse p.v0.y 0) (offset p.r0.y p.v0.y) k,
    inverse (impulse p.v0.z p.gravity) (offset p.r0.z p.v0.z) k⟩, 0⟩, ⟨0, 0, 0⟩⟩

theorem sufficient {p : FlightProblem} (h : Aligned p) : Terminal (witness p) :=
  (endpoint_equations _).mpr ⟨inverse_rows h.1, inverse_rows h.2.1, inverse_rows h.2.2⟩

def firstReason (a b : Nat) := if a = 0 then b else a

theorem first_clear (a b : Nat) : firstReason a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold firstReason
  split
  · next e => exact ⟨fun h => ⟨e, h⟩, fun h => h.2⟩
  · next e => exact ⟨fun h => False.elim (e h), fun h => h.1⟩

/-- Codes 6, 7 and 8 concern only the integer endpoint tests. -/
def reason (p : FlightProblem) :=
  firstReason (rowReason (impulse p.v0.x 0) (offset p.r0.x p.v0.x))
    (firstReason (rowReason (impulse p.v0.y 0) (offset p.r0.y p.v0.y))
      (rowReason (impulse p.v0.z p.gravity) (offset p.r0.z p.v0.z)))

theorem clear (p : FlightProblem) : reason p = 0 ↔ Aligned p := by
  unfold reason
  constructor
  · intro h
    have a := (first_clear _ _).mp h
    have b := (first_clear _ _).mp a.2
    exact ⟨(row_reason _ _).mp a.1, (row_reason _ _).mp b.1, (row_reason _ _).mp b.2⟩
  · intro h
    exact (first_clear _ _).mpr ⟨(row_reason _ _).mpr h.1, (first_clear _ _).mpr
      ⟨(row_reason _ _).mpr h.2.1, (row_reason _ _).mpr h.2.2⟩⟩

/-- Solvability over unbounded integer controls, with no inequalities. -/
theorem integer_endpoints (p : FlightProblem) :
    reason p = 0 ↔ ∃ c : CertPacket, c.problem = p ∧ Terminal c := by
  constructor
  · intro h
    exact ⟨witness p, rfl, sufficient ((clear p).mp h)⟩
  · intro h
    obtain ⟨c, rfl, hc⟩ := h
    exact (clear _).mpr (necessary hc)

/-- The three grid aborts rule out every packet reaching the terminal state.
This says nothing about reachability using arbitrary real controls. -/
theorem off_grid {p : FlightProblem} (e : reason p ≠ 0) (c : CertPacket)
    (same : c.problem = p) : ¬ Terminal c :=
  fun h => e ((integer_endpoints p).mpr ⟨c, same, h⟩)

theorem no_certificate {p : FlightProblem} (e : reason p ≠ 0) (c : CertPacket)
    (same : c.problem = p) : checkFlightGateInt c ≠ true :=
  fun h => off_grid e c same ⟨(checks h).finish.1, (checks h).finish.2.1⟩

end GFold.Grid

namespace GFold

/-- Every accepted frame lies within the same bounds as a partial check. -/
theorem valid_frame_range {c : CertPacket} (pass : checkFlightGateInt c = true)
    {k : Nat} (hk : k ≤ 32) :
    let s := state c k
    Words.Bound3 24100000000000 s.r ∧ Words.Bound3 44000000000 s.v ∧
    s.fuel.natAbs ≤ 800000000 ∧ s.dual.natAbs ≤ 2400000000000000 :=
  let h := checks pass
  Words.frameBounds ⟨h.start,fun i hi =>
    let a := h.interval i (Nat.lt_of_lt_of_le hi hk)
    ⟨a.1,a.2.1⟩⟩ hk

end GFold

/-! ## Quantization and exact restoration of the endpoint equations -/

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

def addAt (x : Nat → Int) (i : Nat) (a : Int) (k : Nat) :=
  cond (decide (k = i)) (x k + a) (x k)

theorem unchanged {k i : Nat} (h : k ≠ i) (x : Nat → Int) (a : Int) :
    addAt x i a k = x k := by
  unfold addAt
  rw [decide_eq_false h]
  rfl

theorem before (x : Nat → Int) (i : Nat) (a : Int) {n : Nat} (h : n ≤ i) :
    accum (addAt x i a) n = accum x n ∧ moment (addAt x i a) n = moment x n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e := ih (Nat.le_of_succ_le h)
    change accum (addAt x i a) n + addAt x i a n = accum x n + x n ∧
      moment (addAt x i a) n + weight n * addAt x i a n = moment x n + weight n * x n
    rw [e.1, e.2, unchanged (Nat.ne_of_lt h)]
    exact ⟨rfl, rfl⟩

theorem rotate (a b c : Int) : a+b+c = a+c+b := by
  rw [associate, commute b c, ← associate]

theorem after (x : Nat → Int) {i : Nat} (a : Int) {n : Nat} (h : i < n) :
    accum (addAt x i a) n = accum x n + a ∧
    moment (addAt x i a) n = moment x n + weight i * a := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    change accum (addAt x i a) n + addAt x i a n = accum x n + x n + a ∧
      moment (addAt x i a) n + weight n * addAt x i a n =
      moment x n + weight n * x n + weight i * a
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl t =>
      have e := ih t
      rw [e.1, e.2, unchanged (Ne.symm (Nat.ne_of_lt t)), rotate (accum _ _),
        rotate (moment _ _)]
      exact ⟨rfl, rfl⟩
    | inr t =>
      subst n
      have e := before x i a (Nat.le_refl i)
      have v : addAt x i a i = x i + a := by
        unfold addAt
        rw [decide_eq_true rfl]
        rfl
      rw [e.1, e.2, v, distribute, associate, associate (moment _ _)]
      exact ⟨rfl, rfl⟩

theorem remainder_abs (x : Int) {d : Nat} (hd : 0 < d) :
    (tmod x (ofNat d)).natAbs < d := by
  cases x with
  | ofNat n => exact Nat.mod_lt n hd
  | negSucc n =>
    change (-ofNat ((n+1)%d)).natAbs < d
    rw [Int.natAbs_neg]
    exact Nat.mod_lt (n+1) hd

theorem signed_slot (x : Int) : ofNat x.natAbs * x.sign = x := by
  rw [swap]
  exact Int.sign_mul_natAbs x

end GFold.Repair

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

def edgeMove (x : Nat → Int) (s q : Int) := addAt (addAt x 31 q) 0 (s-q)
def unitMove (x : Nat → Int) (r : Int) := addAt (addAt x r.natAbs r.sign) 0 (-r.sign)

def twice (s t : Int) := t + 31*s
def jump (s t : Int) := tdiv (twice s t) 2

/-- Truncating division by 31 leaves a signed displacement of magnitude
at most 30. A zero displacement also gives two zero updates. -/
def repair (x : Nat → Int) (s t : Int) :=
  unitMove (edgeMove x s (tdiv (jump s t) 31)) (tmod (jump s t) 31)

theorem double (x : Int) : x+x = 2*x := by
  rw [← Int.one_mul x, ← expand, Int.one_mul]
  rfl

theorem edge_rows (x : Nat → Int) (s q : Int) :
    accum (edgeMove x s q) 32 = accum x 32 + s ∧
    moment (edgeMove x s q) 32 = moment x 32 + (2*(31*q)-31*s) := by
  have a := after x q (by decide : 31 < 32)
  have b := after (addAt x 31 q) (s-q) (by decide : 0 < 32)
  unfold edgeMove
  rw [b.1, b.2, a.1, a.2, associate, commute q, sub_add, associate (moment x 32),
    show weight 0 = -31 from rfl, show weight 31 = 31 from rfl, neg_mul, mul_sub,
    Int.sub_eq_add_neg, neg_sum, Int.neg_neg, commute (-(31*s)), ← associate (31*q), double]
  exact ⟨rfl,rfl⟩

theorem unit_rows (x : Nat → Int) {r : Int} (h : r.natAbs < 31) :
    accum (unitMove x r) 32 = accum x 32 ∧
    moment (unitMove x r) 32 = moment x 32 + 2*r := by
  have a := after x r.sign (Nat.lt_succ_of_lt h)
  have b := after (addAt x r.natAbs r.sign) (-r.sign) (by decide : 0 < 32)
  unfold unitMove
  rw [b.1, b.2, a.1, a.2, associate, cancel, Int.add_zero, associate (moment x 32),
    show weight 0 = -31 from rfl, neg_mul, mul_neg, Int.neg_neg, weight, sub_mul, sub_add,
    group, signed_slot]
  exact ⟨rfl,rfl⟩

theorem restore_moment {s t : Int} (e : tmod (twice s t) 2 = 0) :
    2*(31*tdiv (jump s t) 31) - 31*s + 2*tmod (jump s t) 31 = t := by
  have a : 2*jump s t = t + 31*s := exact_factor (d := 2) (by decide) e
  have b : tmod (jump s t) 31 + 31*tdiv (jump s t) 31 = jump s t :=
    signed_division _ (d := 31) (by decide)
  rw [Int.sub_eq_add_neg, rotate, ← distribute, commute (31*_ ), b, a, associate, cancel,
    Int.add_zero]

theorem repair_rows (x : Nat → Int) {s t : Int} (e : tmod (twice s t) 2 = 0) :
    accum (repair x s t) 32 = accum x 32 + s ∧
    moment (repair x s t) 32 = moment x 32 + t := by
  have hr : (tmod (jump s t) 31).natAbs < 31 :=
    remainder_abs _ (d := 31) (by decide)
  have a := edge_rows x s (tdiv (jump s t) 31)
  have b := unit_rows (edgeMove x s (tdiv (jump s t) 31)) hr
  unfold repair
  rw [b.1, b.2, a.1, a.2, associate, restore_moment e]
  exact ⟨rfl, rfl⟩

theorem even_jump {a b : Int} (h : tmod (a+b) 2 = 0) (x : Nat → Int) :
    tmod (twice (a - accum x 32) (b - moment x 32)) 2 = 0 := by
  let s := a - accum x 32
  let t := b - moment x 32
  have u : twice s t = (s+t) + 30*s := by
    rw [twice, commute s, associate]
    have w : s + 30 * s = 31 * s := by
      rw [show 31*s=(1+30)*s from rfl, expand, Int.one_mul]
    rw [w]
  have v : s+t = a+b - (accum x 32 + moment x 32) := by
    unfold s t
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum, add_four]
  have z : a+b = 2*tdiv (a+b) 2 := (exact_factor (d := 2) (by decide) h).symm
  rw [u, v, parity_identity, z, ← mul_sub, show 30*s = 2*(15*s) from group 2 15 s, ← distribute]
  exact exact_multiple _ (d := 2) (by decide)

end GFold.Repair

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

/-- Nearest integer quotient by 10912. Ties are rounded away from zero. -/
def nearest (x : Int) := tdiv (x + (if x < 0 then -5456 else 5456)) 10912

theorem central_bound {a b c : Nat} (lo : a ≤ c+b) (hi : b ≤ c+a) :
    (ofNat a - ofNat b).natAbs ≤ c := by
  rw [Int.sub_eq_add_neg, ← nonnegative a, sub_nat, Nat.zero_add]
  unfold Int.subNatNat
  cases t : b-a with
  | zero => exact Bounded.sub_le lo
  | succ k =>
    have u := Bounded.sub_le hi
    rw [t] at u
    exact u

theorem natural_rounding (n : Nat) :
    (ofNat n - ofNat 10912 * ofNat ((n+5456)/10912)).natAbs ≤ 5456 := by
  have t := Project.floor_bounds (r := 10912) (by decide) (n+5456)
  apply central_bound
  · have b := Nat.le_of_lt t.2
    rw [Nat.mul_succ, show 10912 = (5456:Nat)+5456 from rfl, ← Nat.add_assoc] at b
    rw [Nat.add_comm 5456]
    exact Bounded.cancelLE b
  · rw [Nat.add_comm 5456 n]
    exact t.1

theorem neg_lt (n : Nat) : Int.negSucc n < 0 := by
  change Int.NonNeg (0 + -Int.subNatNat (0+1) (n+1))
  rw [shrink, nonpositive, Int.neg_neg, Grid.zero_add]
  exact .mk _

theorem positive_nearest (n : Nat) : nearest (ofNat n) = ofNat ((n+5456)/10912) := by
  unfold nearest
  split
  · next h =>
      change Int.NonNeg (Int.negSucc n) at h
      cases h
  · rfl

theorem negative_nearest (n : Nat) : nearest (Int.negSucc n) = -ofNat ((n+1+5456)/10912) := by
  unfold nearest
  split
  · change tdiv (-ofNat (n+1) + -ofNat 5456) (ofNat 10912) = _
    rw [← neg_sum]
    exact Project.negative_quotient (r := 10912) (by decide) (n+1+5456)
  · next h => exact False.elim (h (neg_lt n))

theorem rounding (x : Int) : (x - 10912 * nearest x).natAbs ≤ 5456 := by
  cases x with
  | ofNat n => rw [positive_nearest]; exact natural_rounding n
  | negSucc n =>
    rw [negative_nearest, mul_neg]
    change (-ofNat (n+1) - -(10912 * ofNat ((n+1+5456)/10912))).natAbs ≤ 5456
    rw [Int.sub_eq_add_neg, ← neg_sum, Int.natAbs_neg]
    exact natural_rounding (n+1)

end GFold.Repair

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

def ideal (a b : Int) (k : Nat) := 341*a + weight k*b
def correction (a b : Int) (k : Nat) := nearest (ideal a b k)
def errorTerm (a b : Int) (k : Nat) := ideal a b k - 10912*correction a b k

theorem plus_rows (x y : Nat → Int) (n : Nat) :
    accum (fun i => x i + y i) n = accum x n + accum y n ∧
    moment (fun i => x i + y i) n = moment x n + moment y n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    change accum (fun i => x i + y i) n + (x n + y n) =
        accum x n + x n + (accum y n + y n) ∧
      moment (fun i => x i + y i) n + weight n*(x n+y n) =
        moment x n + weight n*x n + (moment y n + weight n*y n)
    rw [ih.1, ih.2, distribute, add_four, add_four (moment x n)]
    exact ⟨rfl, rfl⟩

theorem ideal_prefix (a b : Int) (n : Nat) :
    accum (ideal a b) n = ofNat n * (341*a) + accum weight n * b ∧
    moment (ideal a b) n = accum weight n * (341*a) + moment weight n * b := by
  induction n with
  | zero =>
    change 0 = 0 * (341*a) + 0*b ∧ 0 = 0 * (341*a) + 0*b
    rw [zero_mul, zero_mul, Grid.zero_add]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    change accum (ideal a b) n + (341*a + weight n*b) =
        (ofNat n + 1) * (341*a) + (accum weight n + weight n)*b ∧
      moment (ideal a b) n + weight n*(341*a + weight n*b) =
        (accum weight n + weight n)*(341*a) + (moment weight n + weight n * weight n)*b
    rw [ih.1, ih.2, expand, Int.one_mul, expand, expand, expand, distribute, ← group (weight n) (weight n) b,
      add_four, add_four (accum weight n * (341*a))]
    exact ⟨rfl, rfl⟩

theorem ideal_rows (a b : Int) :
    accum (ideal a b) 32 = 10912*a ∧ moment (ideal a b) 32 = 10912*b := by
  have t := ideal_prefix a b 32
  rw [show accum weight 32 = 0 from rfl, show moment weight 32 = 10912 from rfl,
    zero_mul, zero_mul, Int.add_zero, Grid.zero_add, ← group] at t
  exact t

theorem subtract_pair (a b c d : Int) : a - b + (c - d) = a + c - (b + d) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum, add_four]

theorem error_prefix (a b : Int) (n : Nat) :
    accum (errorTerm a b) n = accum (ideal a b) n - 10912*accum (correction a b) n ∧
    moment (errorTerm a b) n = moment (ideal a b) n - 10912*moment (correction a b) n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change accum (errorTerm a b) n + (ideal a b n - 10912*correction a b n) =
        accum (ideal a b) n + ideal a b n - 10912*(accum (correction a b) n + correction a b n) ∧
      moment (errorTerm a b) n + weight n * (ideal a b n - 10912*correction a b n) =
        moment (ideal a b) n + weight n*ideal a b n -
        10912*(moment (correction a b) n + weight n * correction a b n)
    rw [ih.1, ih.2, distribute, distribute, mul_sub, ← group (weight n), swap (weight n) 10912,
      group 10912, subtract_pair, subtract_pair (moment _ _)]
    exact ⟨rfl,rfl⟩

theorem residual_identity (a b : Int) :
    accum (errorTerm a b) 32 = 10912*(a - accum (correction a b) 32) ∧
    moment (errorTerm a b) 32 = 10912*(b - moment (correction a b) 32) := by
  have h := error_prefix a b 32
  rw [(ideal_rows a b).1, (ideal_rows a b).2, ← mul_sub, ← mul_sub] at h
  exact h

end GFold.Repair

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

def weightMass : Nat → Nat
  | 0 => 0
  | n+1 => weightMass n + (weight n).natAbs

theorem error_limits (a b : Int) (n : Nat) :
    (accum (errorTerm a b) n).natAbs ≤ n*5456 ∧
    (moment (errorTerm a b) n).natAbs ≤ weightMass n*5456 := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    have e : (errorTerm a b n).natAbs ≤ 5456 := rounding _
    rw [Nat.succ_mul, weightMass, Bounded.times_right]
    exact ⟨Words.sumBound ih.1 e, Words.sumBound ih.2
      (Words.prodBound (Nat.le_refl (weight n).natAbs) e)⟩

theorem unscale {x : Int} {n : Nat} (h : (10912*x).natAbs ≤ 10912*n) : x.natAbs ≤ n := by
  rw [Words.absMul] at h
  exact Nat.le_of_not_gt fun t =>
    Nat.not_lt_of_le h (Nat.mul_lt_mul_of_pos_left t (by decide : 0 < 10912))

theorem correction_limits (a b : Int) :
    (a - accum (correction a b) 32).natAbs ≤ 16 ∧
    (b - moment (correction a b) 32).natAbs ≤ 256 := by
  have t := error_limits a b 32
  have e := residual_identity a b
  rw [e.1, e.2, show weightMass 32 = 512 from rfl] at t
  exact ⟨unscale t.1, unscale t.2⟩

def provisional (x : Nat → Int) (a b : Int) (k : Nat) :=
  x k + correction (a - accum x 32) (b - moment x 32) k

def projectAxis (x : Nat → Int) (a b : Int) :=
  let y := provisional x a b
  repair y (a-accum y 32) (b-moment y 32)

theorem sub_twice (a b c : Int) : a - b - c = a - (b + c) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum, associate]

theorem residual_limits (x : Nat → Int) (a b : Int) :
    (a - accum (provisional x a b) 32).natAbs ≤ 16 ∧
    (b - moment (provisional x a b) 32).natAbs ≤ 256 := by
  have e := plus_rows x (correction (a - accum x 32) (b - moment x 32)) 32
  unfold provisional
  rw [e.1, e.2, ← sub_twice, ← sub_twice]
  exact correction_limits _ _

abbrev Safe (s t : Int) := s.natAbs ≤ 16 ∧ t.natAbs ≤ 256 ∧ tmod (twice s t) 2 = 0

/-- All three entry guards of the repair procedure follow from the
single parity condition on its requested rows. -/
theorem guards (x : Nat → Int) {a b : Int} (h : tmod (a+b) 2 = 0) :
    Safe (a - accum (provisional x a b) 32) (b - moment (provisional x a b) 32) :=
  ⟨(residual_limits x a b).1, (residual_limits x a b).2, even_jump h _⟩

/-- The arithmetic update solves both equalities. A subsequent bound on
the resulting control is a separate acceptance test. -/
theorem project_axis (x : Nat → Int) {a b : Int} (h : tmod (a+b) 2 = 0) :
    accum (projectAxis x a b) 32 = a ∧ moment (projectAxis x a b) 32 = b := by
  let y := provisional x a b
  have e := repair_rows y (guards x h).2.2
  rw [commute (accum y 32), commute (moment y 32), sub_add, sub_add] at e
  exact e

theorem project_on_grid {r v g : Int} (h : OnGrid (impulse v g) (offset r v))
    (x : Nat → Int) :
    Equations r v g (projectAxis x (tdiv (impulse v g) 5) (tdiv (offset r v) 25)) := by
  have e := project_axis x h.2.2
  unfold Equations
  rw [e.1, e.2]
  exact ⟨(exact_factor (d := 5) (by decide) h.1).symm,
    (exact_factor (d := 25) (by decide) h.2.1).symm⟩

end GFold.Repair

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

theorem quotient_limit {x : Int} {d n : Nat} (hd : 0 < d)
    (h : x.natAbs < d*(n+1)) : (tdiv x (ofNat d)).natAbs ≤ n := by
  have t := Project.floor_bounds hd x.natAbs
  have e : x.natAbs / d ≤ n := Nat.le_of_not_gt fun b =>
    Nat.not_le_of_gt h (Nat.le_trans (Nat.mul_le_mul_left d b) t.1)
  cases x with
  | ofNat a => exact e
  | negSucc a =>
    change (-ofNat ((a+1)/d)).natAbs ≤ n
    rw [Int.natAbs_neg]
    exact e

theorem jump_size {s t : Int} (hs : s.natAbs ≤ 16) (ht : t.natAbs ≤ 256) :
    (twice s t).natAbs ≤ 752 ∧ (jump s t).natAbs ≤ 376 ∧
    (tdiv (jump s t) 31).natAbs ≤ 12 := by
  have a : (twice s t).natAbs ≤ 752 := Words.sumBound ht (Words.timesBound 31 hs)
  have b : (jump s t).natAbs ≤ 376 :=
    quotient_limit (d := 2) (by decide) (Nat.lt_of_le_of_lt a (by decide))
  exact ⟨a, b, quotient_limit (d := 31) (by decide) (Nat.lt_of_le_of_lt b (by decide))⟩

theorem difference_zero (x : Int) : x-x = 0 := cancel x

theorem add_at (x : Nat → Int) (a : Int) (i : Nat) : addAt x i a i = x i + a := by
  unfold addAt
  rw [decide_eq_true rfl]
  rfl

theorem add_limit (x : Nat → Int) (a : Int) (k i : Nat) :
    (addAt x i a k - x k).natAbs ≤ a.natAbs := by
  cases Decidable.em (k = i) with
  | inl h =>
    subst k
    rw [add_at, commute, add_sub]
    exact Nat.le_refl _
  | inr h =>
    rw [unchanged h, difference_zero]
    exact Nat.zero_le _

theorem edge_limit {s q : Int} (hs : s.natAbs ≤ 16) (hq : q.natAbs ≤ 12)
    (x : Nat → Int) (k : Nat) : (edgeMove x s q k - x k).natAbs ≤ 28 := by
  unfold edgeMove
  cases k with
  | zero =>
    rw [add_at, unchanged (by decide : 0 ≠ 31), commute, add_sub]
    exact Nat.le_trans (Words.absSub ..) (Nat.add_le_add hs hq)
  | succ k =>
    rw [unchanged (show k+1 ≠ 0 from fun e => nomatch e)]
    exact Nat.le_trans (add_limit x q (k+1) 31) (Nat.le_trans hq (by decide))

theorem sign_bound (r : Int) : r.sign.natAbs ≤ 1 := by
  cases r with
  | ofNat n =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.le_refl _
  | negSucc n => exact Nat.le_refl _

theorem add_zero (x : Nat → Int) (k i : Nat) : addAt x i 0 k = x k := by
  unfold addAt
  rw [Int.add_zero]
  cases decide (k = i) <;> rfl

theorem unit_limit (x : Nat → Int) (r : Int) (k : Nat) :
    (unitMove x r k - x k).natAbs ≤ 1 := by
  unfold unitMove
  cases k with
  | zero =>
    rw [add_at]
    cases e : r.natAbs with
    | zero =>
      have s : r.sign = 0 := by
        cases r with
        | ofNat n => change n = 0 at e; subst n; rfl
        | negSucc n => cases e
      rw [s, Int.neg_zero, Int.add_zero, add_zero, difference_zero]
      exact Nat.zero_le _
    | succ n =>
      rw [unchanged (show 0 ≠ n+1 from fun e => nomatch e), commute, add_sub, Int.natAbs_neg]
      exact sign_bound _
  | succ k =>
    rw [unchanged (show k+1 ≠ 0 from fun e => nomatch e)]
    exact Nat.le_trans (add_limit x _ _ _) (sign_bound _)

theorem join (a b c : Int) : a-b+(b-c) = a-c := by
  change a-b+(b + -c) = _
  rw [← associate, sub_add]
  rfl

theorem repair_size (x : Nat → Int) {s t : Int} (hs : s.natAbs ≤ 16)
    (ht : t.natAbs ≤ 256) (k : Nat) : (repair x s t k - x k).natAbs ≤ 29 := by
  let y := edgeMove x s (tdiv (jump s t) 31)
  have e := Words.sumBound (unit_limit y (tmod (jump s t) 31) k)
    (edge_limit hs (jump_size hs ht).2.2 x k)
  rw [join] at e
  exact e

end GFold.Repair

namespace GFold.Repair

open Grid
open Int (ofNat tdiv tmod)

theorem collected_error (x d z a : Int) :
    10912*(z-(x+d))-(a-10912*d) = 10912*(z-x)-a := by
  rw [← sub_twice z, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, neg_sum, Int.neg_neg, commute (-a), ← associate, ← distribute,
    associate, commute (-d), cancel, Int.add_zero]
  rfl

/-- Componentwise difference from the exact affine projection is at most
29.5 ticks, expressed in units of 1/10912 tick. -/
theorem projection_error (x : Nat → Int) (a b : Int) (k : Nat) :
    (10912*(projectAxis x a b k - x k) -
      ideal (a - accum x 32) (b - moment x 32) k).natAbs ≤ 321904 := by
  have limits := residual_limits x a b
  have m := Words.timesBound 10912 (repair_size (provisional x a b) limits.1 limits.2 k)
  have e := rounding (ideal (a - accum x 32) (b - moment x 32) k)
  rw [← collected_error (x k) (correction (a - accum x 32) (b - moment x 32) k)]
  exact Nat.le_trans (Words.absSub ..) (Nat.add_le_add m e)

theorem agree {x y : Nat → Int} (h : ∀ i, x i = y i) (n : Nat) :
    accum x n = accum y n ∧ moment x n = moment y n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    change accum x n + x n = accum y n + y n ∧
      moment x n + weight n*x n = moment y n + weight n*y n
    rw [ih.1, ih.2, h]
    exact ⟨rfl,rfl⟩

theorem repair_zero (x : Nat → Int) (k : Nat) : repair x 0 0 k = x k := by
  change addAt (addAt (addAt (addAt x 31 0) 0 0) 0 0) 0 0 k = _
  rw [add_zero, add_zero, add_zero, add_zero]

theorem fixed_point {x : Nat → Int} {a b : Int} (ha : accum x 32 = a)
    (hb : moment x 32 = b) (k : Nat) : projectAxis x a b k = x k := by
  have t : ∀ i, provisional x a b i = x i := by
    intro i
    unfold provisional correction ideal
    rw [ha, hb, difference_zero, difference_zero, Int.mul_zero, Int.mul_zero,
      Int.add_zero, show nearest 0 = 0 from rfl, Int.add_zero]
  have z := agree t 32
  change repair (provisional x a b) (a - accum (provisional x a b) 32)
    (b - moment (provisional x a b) 32) k = x k
  rw [z.1, z.2, ha, hb, difference_zero, difference_zero, repair_zero, t]

theorem idempotent (x : Nat → Int) {a b : Int} (h : tmod (a+b) 2 = 0) (k : Nat) :
    projectAxis (projectAxis x a b) a b k = projectAxis x a b k :=
  fixed_point (project_axis x h).1 (project_axis x h).2 k

def adjusted (c : CertPacket) : CertPacket :=
  let p := c.problem
  let row := fun (x : Nat → Int) r v g =>
    projectAxis x (tdiv (impulse v g) 5) (tdiv (offset r v) 25)
  let x := row (fun k => (c.control k).u.x) p.r0.x p.v0.x 0
  let y := row (fun k => (c.control k).u.y) p.r0.y p.v0.y 0
  let z := row (fun k => (c.control k).u.z) p.r0.z p.v0.z p.gravity
  ⟨p, fun k => ⟨⟨x k, y k, z k⟩, (c.control k).sigma⟩, c.d⟩

/-- The arithmetic update on all three axes reaches the integer terminal
position and velocity. All other constraints remain the gate's responsibility. -/
theorem projected_endpoint (c : CertPacket) (e : reason c.problem = 0) :
    Terminal (adjusted c) :=
  let h := (clear _).mp e
  (endpoint_equations _).mpr ⟨project_on_grid h.1 (fun k => (c.control k).u.x),
    project_on_grid h.2.1 (fun k => (c.control k).u.y),
    project_on_grid h.2.2 (fun k => (c.control k).u.z)⟩

end GFold.Repair

/-! ## A linearly varying dual direction and the position moment -/

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight Separation

/-- The factor 31 is retained, so both integer endpoint vectors can be used
without intermediate division. -/
def direction (l r : Vec3 α) (k : Nat) :=
  plus (times (ofInt (31 - Int.ofNat k)) l) (times (ofInt (Int.ofNat k)) r)

theorem direction_cone {l r : Vec3 α} (hl : InCone3 l (ofInt scale))
    (hr : InCone3 r (ofInt scale)) {k : Nat} (hk : k < 32) :
    InCone3 (direction l r k) (ofInt 31 * ofInt scale) := by
  have b := ofInt_le (α := α) ((Words.naturalLE k 31).mp (Nat.le_of_lt_succ hk))
  have a : (0 : α) ≤ ofInt (31 - Int.ofNat k) := by
    rw [embedSub]
    exact sub_nonneg b
  have t := add_cone (scaleCone3 hl a) (scaleCone3 hr (embedNonneg (n := Int.ofNat k) (Int.natCast_nonneg k)))
  rw [← add_mul, embedSub, sub_add_cancel] at t
  unfold direction
  rw [embedSub]
  exact t

abbrev Kinematics (p : FlightProblem) (s : Trajectory α) :=
  ∀ k, k < 32 → (s.x (k+1)).r = (step (model p) (s.x k) (s.j k)).r ∧
    (s.x (k+1)).v = (step (model p) (s.x k) (s.j k)).v

abbrev SameEnds (t s : Trajectory α) :=
  (s.x 0).r = (t.x 0).r ∧ (s.x 0).v = (t.x 0).v ∧
  (s.x 32).r = (t.x 32).r ∧ (s.x 32).v = (t.x 32).v

theorem kinematics {c : CertPacket} {t : Trajectory α} (h : Feasible (mission c) t) :
    Kinematics c.problem t :=
  fun k hk => ⟨congrArg Point.r (h.dynamics k hk), congrArg Point.v (h.dynamics k hk)⟩

theorem same_ends {c : CertPacket} {t s : Trajectory α} (ht : Feasible (mission c) t)
    (hs : Feasible (mission c) s) : SameEnds t s :=
  ⟨congrArg Point.r (hs.initial.trans ht.initial.symm), congrArg Point.v
    (hs.initial.trans ht.initial.symm), hs.position.trans ht.position.symm,
    hs.velocity.trans ht.velocity.symm⟩

theorem projected_position (p : FlightProblem) (s : Trajectory α)
    (d : Vec3 α) (k : Nat) :
    dot d (step (model p) (s.x k) (s.j k)).r =
    dot d (s.x k).r + dt * dot d (s.x k).v + halfSquare dt *
      (dot d (s.j k).u - d.z * (model p).gravity) := by
  unfold step
  change dot d (plus (plus (s.x k).r (times dt (s.x k).v))
    (times (halfSquare dt) (netForce (model p) (s.j k).u))) = _
  rw [dot_plus, dot_plus, dot_times, dot_times, dot_netForce]

def linear (d : Vec3 α) (t : Trajectory α) (k : Nat) := dot d (t.j k).u

theorem total_common {p : FlightProblem} {t s : Trajectory α} (d : Vec3 α)
    (same : SameEnds t s) (ht : Kinematics p t) (hs : Kinematics p s) :
    sum (linear d t) 32 = sum (linear d s) 32 :=
  common_projection (g := (model p).gravity) (v := fun k => (t.x k).v)
    (v' := fun k => (s.x k).v) (u := fun k => (t.j k).u) (u' := fun k => (s.j k).u)
    d dtPos (fun k hk => (ht k hk).2) (fun k hk => (hs k hk).2) same.2.1 same.2.2.2

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight Separation

def indexTerm (f : Nat → α) (k : Nat) := ofInt (Int.ofNat k) * f k
def centeredTerm (f : Nat → α) (k : Nat) := ofInt (weight k) * f k

theorem projected_moment {p : FlightProblem} {s : Trajectory α} (d : Vec3 α)
    (h : Kinematics p s) :
    dot d (s.x 32).r + lever 32 * dot d (s.x 32).v =
    dot d (s.x 0).r + lever 0 * dot d (s.x 0).v -
    halfSquare dt * sum (centeredTerm (linear d s)) 32 := by
  have t := moment_sum (x := fun k => dot d (s.x k).r) (v := fun k => dot d (s.x k).v)
    (u := linear d s) (g := d.z * (model p).gravity) (n := 32)
    (fun k hk => (congrArg (dot d) (h k hk).1).trans (projected_position p s d k))
    (fun k hk => (congrArg (dot d) (h k hk).2).trans
      (dot_velocityStep d (s.x k).v (s.j k).u dt (model p).gravity))
  rw [centered_force] at t
  exact t

theorem moment_common {p : FlightProblem} {t s : Trajectory α} (d : Vec3 α)
    (same : SameEnds t s) (ht : Kinematics p t) (hs : Kinematics p s) :
    sum (centeredTerm (linear d t)) 32 = sum (centeredTerm (linear d s)) 32 := by
  have e := projected_moment d hs
  rw [same.1, same.2.1, same.2.2.1, same.2.2.2, projected_moment d ht] at e
  have h : (0 : α) < halfSquare dt := by
    rw [halfRatio]
    exact mul_pos (embedPos (by decide)) (Mass.recipPos (embedPos (by decide)))
  exact mul_left_cancel (ne_zero_of_pos h) (cancel_sub e)

theorem index_weight (k : Nat) :
    ofInt 2 * ofInt (Int.ofNat k) = ofInt (weight k) + (ofInt 31 : α) := by
  have h : ofInt (lag (k+1)) + ofInt (Int.ofNat k) = (ofInt 15 : α) := by
    change ofInt (16 - (Int.ofNat k + 1)) + _ = _
    rw [embedSub, ofInt_add, add_comm (ofInt (Int.ofNat k)), ← sub_twice, sub_add_cancel,
      ← embedSub]
    rfl
  have a : (ofInt 31 : α) =
      1 + (ofInt (lag (k+1)) + ofInt (lag (k+1))) +
      (ofInt (Int.ofNat k) + ofInt (Int.ofNat k)) := by
    rw [add_assoc, add4, h, ← ofInt_add, ← ofInt_one, ← ofInt_add]
    rfl
  rw [a, weight, ofInt_neg, ofInt_add, ofInt_add, ofInt_one, ← add_assoc, neg_add, zero_add,
    show (ofInt 2 : α) = 1+1 from (ofInt_add 1 1).trans
      (congrArg (fun z : α => z+z) ofInt_one), add_mul, one_mul]

theorem index_identity (f : Nat → α) (n : Nat) :
    ofInt 2 * sum (indexTerm f) n = sum (centeredTerm f) n + ofInt 31 * sum f n := by
  induction n with
  | zero =>
    change ofInt 2 * (0 : α) = 0 + ofInt 31 * 0
    rw [mul_zero, mul_zero, zero_add]
  | succ n ih =>
    change ofInt 2 * (sum (indexTerm f) n + ofInt (Int.ofNat n)*f n) =
      sum (centeredTerm f) n + ofInt (weight n)*f n + ofInt 31 * (sum f n + f n)
    rw [mul_add, ih, ← mul_assoc (ofInt 2), index_weight, add_mul, mul_add, add4]

theorem index_common {p : FlightProblem} {t s : Trajectory α} (d : Vec3 α)
    (same : SameEnds t s) (ht : Kinematics p t) (hs : Kinematics p s) :
    sum (indexTerm (linear d t)) 32 = sum (indexTerm (linear d s)) 32 := by
  apply mul_left_cancel (ne_zero_of_pos (embedPos (α := α) (by decide : (0 : Int) < 2)))
  rw [index_identity, index_identity, total_common d same ht hs, moment_common d same ht hs]

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight Separation

theorem decomposition (l r : Vec3 α) (t : Trajectory α) (n : Nat) :
    sum (fun k => dot (direction l r k) (t.j k).u) n =
    ofInt 31 * sum (linear l t) n - sum (indexTerm (linear l t)) n +
      sum (indexTerm (linear r t)) n := by
  induction n with
  | zero =>
    change (0 : α) = ofInt 31 * 0 - 0 + 0
    rw [mul_zero, sub_self, zero_add]
  | succ n ih =>
    have e : dot (direction l r n) (t.j n).u =
        ofInt 31 * linear l t n - indexTerm (linear l t) n + indexTerm (linear r t) n := by
      unfold direction
      rw [plus_dot, ← move_scale, ← move_scale, dot_times, dot_times, embedSub, sub_mul]
      rfl
    change sum _ n + dot (direction l r n) (t.j n).u =
      ofInt 31 * (sum (linear l t) n + linear l t n) -
      (sum (indexTerm (linear l t)) n + indexTerm (linear l t) n) +
      (sum (indexTerm (linear r t)) n + indexTerm (linear r t) n)
    rw [ih, e, add4, sum_differences, mul_add]

/-- Every trajectory with the same position and velocity endpoints has the
same pairing with each affine sequence of directions. -/
theorem common_value {p : FlightProblem} {t s : Trajectory α} (l r : Vec3 α)
    (same : SameEnds t s) (ht : Kinematics p t) (hs : Kinematics p s) :
    sum (fun k => dot (direction l r k) (t.j k).u) 32 =
      sum (fun k => dot (direction l r k) (s.j k).u) 32 := by
  rw [decomposition, decomposition, total_common l same ht hs,
    index_common l same ht hs, index_common r same ht hs]

theorem self_lower (t : Trajectory α) {l r : Vec3 α} (hl : InCone3 l (ofInt scale))
    (hr : InCone3 r (ofInt scale)) (q : Nat → α)
    (hq : ∀ k, k < 32 → InCone3 (t.j k).u (q k)) :
    sum (fun k => dot (direction l r k) (t.j k).u) 32 ≤ (ofInt 31 * ofInt scale) * sum q 32 := by
  rw [← sum_scale]
  exact sum_mono (fun k hk => (lorentz3 (direction_cone hl hr hk) (hq k hk)).1)

/-- The competitor needs only the two kinematic equations, matching
position and velocity endpoints, and a majorant of each thrust norm. -/
theorem lower {c : CertPacket} {t s : Trajectory α} {l r : Vec3 α}
    (ht : Feasible (mission c) t) (hl : InCone3 l (ofInt scale)) (hr : InCone3 r (ofInt scale))
    (same : SameEnds t s) (dyn : Kinematics c.problem s) (q : Nat → α)
    (hq : ∀ k, k < 32 → InCone3 (s.j k).u (q k)) :
    sum (fun k => dot (direction l r k) (t.j k).u) 32 ≤ (ofInt 31 * ofInt scale) * sum q 32 := by
  rw [common_value l r same (kinematics ht) dyn]
  exact self_lower s hl hr q hq

theorem feasible_lower {c : CertPacket} {t s : Trajectory α} {l r : Vec3 α}
    (ht : Feasible (mission c) t) (hl : InCone3 l (ofInt scale)) (hr : InCone3 r (ofInt scale))
    (hs : Feasible (mission c) s) :
    sum (fun k => dot (direction l r k) (t.j k).u) 32 ≤
      (ofInt 31 * ofInt scale) * fuel (mission c) s :=
  lower ht hl hr (same_ends ht hs) (kinematics hs) (fun k => (s.j k).σ)
    (fun k hk => (hs.intervals k hk).thrust)

end GFold.Affine

namespace GFold

namespace Affine

structure Endpoints where
  left : Vec3 Int
  right : Vec3 Int

def line (a b : Int) (k : Nat) := (31 - Int.ofNat k)*a + Int.ofNat k*b

def weights (e : Endpoints) (k : Nat) : Vec3 Int :=
  ⟨line e.left.x e.right.x k,line e.left.y e.right.y k,line e.left.z e.right.z k⟩

/-- Each contribution shares a denominator of 31. -/
def ledger (c : CertPacket) (e : Endpoints) : Nat → Int
  | 0 => 0
  | k+1 => ledger c e k + idot (weights e k) (c.control k).u

def bill (c : CertPacket) := 31 * (scale * (state c 32).fuel)

abbrev EndpointOK (v : Vec3 Int) := Box scale v ∧ idot v v ≤ isq scale
abbrev LedgerOK (p d : Int) := 0 < d ∧ d ≤ p ∧ 10000*(p-d) < d

abbrev AffineOK (c : CertPacket) (e : Endpoints) :=
  EndpointOK e.left ∧ EndpointOK e.right ∧ LedgerOK (bill c) (ledger c e 32)

def checkAffine (c : CertPacket) (e : Endpoints) : Bool :=
  decide (Initial c) && verifyIntervals c 32 && decide (Landed (state c 32)) &&
    decide (AffineOK c e)

def checkAffineContinuous (c : CertPacket) (e : Endpoints) : Bool :=
  checkAffine c e && verifyHold c 32

theorem unpackAffine {c : CertPacket} {e : Endpoints} (h : checkAffine c e = true) :
    Checked c ∧ AffineOK c e := by
  have a := unpackAnd h
  have b := unpackAnd a.1
  have t := unpackAnd b.1
  exact ⟨⟨certified t.1,verifiedAt t.2,certified b.2⟩,certified a.2⟩

theorem affineHold {c : CertPacket} {e : Endpoints} (h : checkAffineContinuous c e = true) :
    HoldChecked c ∧ AffineOK c e :=
  let t := unpackAnd h
  let a := unpackAffine t.1
  ⟨⟨a.1,holdAt t.2⟩,a.2⟩

end Affine

end GFold

namespace GFold

namespace Affine

open Words

theorem floorLaw {x d b : Nat} (hb : 0 < b) (hd : 0 < d) :
    x ≤ (d-1)/b ↔ b*x < d := by
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero _ hd)
  | succ n =>
    rw [Nat.succ_sub_one]
    constructor
    · intro t
      have p := Nat.le_trans (Nat.mul_le_mul_left b t) (Nat.le_add_left _ (n%b))
      rw [splitNat _ _ hb] at p
      exact Nat.succ_le_succ p
    · intro t
      apply Nat.le_of_not_gt
      intro q
      have a := Nat.add_lt_add_right (Nat.mod_lt n hb) (b*(n/b))
      rw [splitNat _ _ hb,Nat.add_comm b,← Nat.mul_succ] at a
      exact Nat.not_le_of_gt a (Nat.le_trans (Nat.mul_le_mul_left b q) (Nat.le_of_lt_succ t))

/-- The potentially large gap product need never be formed. -/
theorem gap_quotient {p d : Nat} (hd : 0 < d) (hp : d ≤ p) :
    p-d ≤ (d-1)/10000 ↔ LedgerOK (Int.ofNat p) (Int.ofNat d) := by
  have t := (floorLaw (x := p-d) (b := 10000) (by decide) hd).trans
    (naturalLT _ _)
  have f : p-d ≤ (d-1)/10000 ↔
      10000*(Int.ofNat p-Int.ofNat d) < Int.ofNat d := by
    rw [← naturalSub hp]
    exact t
  exact f.trans ⟨fun v => ⟨(naturalLT _ _).mp hd,(naturalLE _ _).mp hp,v⟩,
    fun v => v.2.2⟩

end Affine

end GFold

namespace GFold

namespace Affine

open OField Flight SOCP

variable {α : Type} [OField α]

def divisor : α := ofInt 31 * ofInt scale

theorem divisorPos : (0 : α) < divisor :=
  mul_pos (embedPos (by decide)) scalePos

def value (c : CertPacket) (e : Endpoints) : α :=
  inv divisor * sum (fun k => dot (direction (vec e.left) (vec e.right) k)
    ((path c).j k).u) 32

theorem normalize (c : CertPacket) (e : Endpoints) :
    divisor * (value c e : α) =
      sum (fun k => dot (direction (vec e.left) (vec e.right) k) ((path c).j k).u) 32 := by
  unfold value
  rw [← mul_assoc,mul_inv _ (ne_zero_of_pos divisorPos),one_mul]

theorem endpoint_cone {d : Vec3 Int} (h : EndpointOK d) :
    InCone3 (vec d : Vec3 α) (ofInt scale) := by
  have t := ofInt_le (α := α) h.2
  rw [embedDot,embedSq] at t
  exact ⟨le_of_lt scalePos,t⟩

theorem weightSI (e : Endpoints) (k : Nat) :
    (vec (weights e k) : Vec3 α) = direction (vec e.left) (vec e.right) k := by
  unfold vec weights direction line plus times
  rw [ofInt_add,ofInt_add,ofInt_add,ofInt_mul,ofInt_mul,ofInt_mul,
    ofInt_mul,ofInt_mul,ofInt_mul]

theorem ledgerSI (c : CertPacket) (e : Endpoints) (n : Nat) :
    (ofInt scale : α) * sum (fun k => dot (direction (vec e.left) (vec e.right) k)
      ((path c).j k).u) n = ofInt (ledger c e n) := by
  induction n with
  | zero => exact (mul_zero _).trans ofInt_zero.symm
  | succ n ih =>
    rw [sum,ledger,mul_add,ih,← weightSI,ofInt_add]
    exact congrArg (ofInt (ledger c e n) + ·) (dotScale (weights e n) (c.control n))

theorem stored (c : CertPacket) (e : Endpoints) :
    (ofInt scale : α) * divisor * value c e = ofInt (ledger c e 32) := by
  rw [mul_assoc,normalize,ledgerSI]

theorem cost (c : CertPacket) :
    (ofInt scale : α) * divisor * fuel (mission c) (path c) = ofInt (bill c) := by
  unfold divisor bill
  rw [swap_scale, mul_assoc (ofInt 31)]
  change ofInt 31 * (sq (ofInt scale) * fuel (mission c) (path c)) = (ofInt _ : α)
  rw [primalValue, ← ofInt_mul]

end Affine

end GFold

namespace GFold

namespace Affine

open OField Flight SOCP

variable {α : Type} [OField α]

variable {c : CertPacket} {e : Endpoints}

theorem objective_bound (h : Checked c) (a : AffineOK c e) {s : Trajectory α}
    (hs : Feasible (mission c) s) :
    value c e ≤ fuel (mission c) s := by
  apply le_of_mul_le_mul_left _ divisorPos
  rw [normalize]
  exact feasible_lower (feasible h) (endpoint_cone a.1) (endpoint_cone a.2.1) hs

theorem kinematic_bound (h : Checked c) (a : AffineOK c e) {s : Trajectory α}
    (hs : SameEnds (path c) s) (dyn : Kinematics c.problem s)
    (q : Nat → α) (hq : ∀ k, k < 32 → InCone3 (s.j k).u (q k)) : value c e ≤ sum q 32 := by
  apply le_of_mul_le_mul_left _ divisorPos
  rw [normalize]
  exact lower (feasible h) (endpoint_cone a.1) (endpoint_cone a.2.1) hs dyn q hq

theorem accuracy (h : Checked c) (a : AffineOK c e) :
    Within (fuel (mission c : Mission α) (path c)) (value c e) := by
  have p := mul_pos (scalePos (α := α)) divisorPos
  refine ⟨removeScale p ?_,objective_bound h a (feasible h),removeScale p ?_⟩
  · rw [mul_zero,stored]
    exact embedPos a.2.2.1
  · rw [swap_scale,mul_sub,cost,stored,← embedSub,← ofInt_mul]
    exact ofInt_lt a.2.2.2.2

theorem actual_accuracy (h : Checked c) (a : AffineOK c e)
    {q : Nat → α} (r : Mass.Rates c q) : Within (sum q 32) (value c e) := by
  have g := accuracy (α := α) h a
  have b : sum q 32 ≤ fuel (mission c) (path c) := sum_mono fun k hk => (r k hk).2
  have t := kinematic_bound (α := α) h a (s := path c)
    ⟨rfl,rfl,rfl,rfl⟩ (kinematics (feasible h)) q (fun k hk => (r k hk).1)
  exact ⟨g.1,t,lt_of_le_of_lt (mul_le_mul_left (add_le_add_right b _)
    (embedNonneg (by decide))) g.2.2⟩

end Affine

end GFold

namespace GFold

namespace Affine

open OField Flight SOCP

variable {α : Type} [OField α]

open Mass
variable {c : CertPacket} {e : Endpoints}

structure Guarantee (α : Type) [OField α] (c : CertPacket) (e : Endpoints) : Prop where
  setup : ParameterBounds (mission c : Mission α)
  primal : Feasible (mission c : Mission α) (path c)
  cone : ∀ k, k < 32 → InCone3 (direction (vec e.left) (vec e.right) k) (divisor : α)
  nonlinear : ∀ k, k < 32 → ∀ m v : α, 0 < m → ExpNeg (drop c k) v → PhysicalForce c k m v
  precision : Within (fuel (mission c : Mission α) (path c)) (value c e)
  accounting : (ofInt scale : α) * divisor * value c e = ofInt (ledger c e 32)
  lowerBound : ∀ s : Trajectory α, Feasible (mission c) s → value c e ≤ fuel (mission c) s
  rateBound : ∀ q : Nat → α, Rates c q → Within (sum q 32) (value c e)
  competing : ∀ s : Trajectory α, SameEnds (path c) s → Kinematics c.problem s →
    ∀ q : Nat → α, (∀ k, k < 32 → InCone3 (s.j k).u (q k)) → value c e ≤ sum q 32

/-- Two certified endpoint directions use both endpoint moments. The
fixed-direction accuracy condition is unnecessary for this certificate. -/
theorem affine_gate_soundness (pass : checkAffine c e = true) : Guarantee α c e :=
  let t := unpackAffine pass
  let h := t.1
  let a := t.2
  ⟨parameters h,feasible h,fun _ hk => direction_cone (endpoint_cone a.1) (endpoint_cone a.2.1) hk,
    fun _ hk _ _ hm v => forceSI h hk hm v,accuracy h a,stored c e,
    fun _ hs => objective_bound h a hs,fun _ r => actual_accuracy h a r,
    fun _ hs dyn q hq => kinematic_bound h a hs dyn q hq⟩

def minimumLoss (c : CertPacket) (e : Endpoints) : α :=
  massCost (model c.problem) * value c e

theorem affine_mass_lower (h : Checked c) (a : AffineOK c e)
    {u : α} (hu : ExpNeg (minimumLoss c e) u) {s : Trajectory α} {r : Nat → α}
    (hs : SameEnds (path c) s) (dyn : Kinematics c.problem s)
    (rs : Competes c s r) {v : α} (hv : ExpNeg (logLoss c r) v) {m : α} (hm : 0 < m) :
    m*(1-u) ≤ m*(1-v) := by
  have b := kinematic_bound h a hs dyn r rs.cone
  have f := le_of_lt (massCostPos (α := α) c.problem)
  have x := mul_nonneg f (le_of_lt (accuracy (α := α) h a).1)
  have d := dryDomain h (fun k hk => (rs.cone k hk).1) rs.reserve
  exact mul_le_mul_left (fractionMono x (mul_le_mul_left b f) d hu hv) (le_of_lt hm)

end Affine

end GFold

namespace GFold

namespace Affine

open OField Flight SOCP

variable {α : Type} [OField α]

open Mass
variable {c : CertPacket} {e : Endpoints}

structure Continuous (α : Type) [OField α] (c : CertPacket) (e : Endpoints) : Prop
    extends Guarantee α c e, ArcGuarantee α c

theorem affine_continuous (pass : checkAffineContinuous c e = true) : Continuous α c e :=
  ⟨affine_gate_soundness (unpackAnd pass).1,holds_safe (affineHold pass).1⟩

structure Physical {α : Type} [OField α] (c : CertPacket) (e : Endpoints) (q : Nat → α)
    (u v : α) : Prop where
  proof : Continuous α c e
  actual : ExactRate c q
  candidate : Competes c (path c) q
  pointing : ∀ k, k < 32 → (model c.problem).tiltP * q k ≤
      (model c.problem).tiltQ * ((path c).j k).u.z
  low : ExpNeg (minimumLoss c e) u
  final : ExpNeg (logLoss c q) v
  precision : ∀ m, 0 < m → Within (m*(1-v)) (m*(1-u))
  lower : ∀ s : Trajectory α, SameEnds (path c) s → Kinematics c.problem s →
    ∀ r, Competes c s r → ∀ w, ExpNeg (logLoss c r) w → ∀ m, 0 < m → m*(1-u) ≤ m*(1-w)

/-- An affine packet certifies the mass objective even when the
unweighted velocity bound is too weak to certify the requested gap. -/
theorem affine_physical_cost (pass : checkAffineContinuous c e = true) (full : Complete α) :
    ∃ q, ∃ u v : α, Physical c e q u v := by
  have t := affineHold pass
  have g := affine_continuous (α := α) pass
  have h := t.1.basic
  obtain ⟨q,r⟩ := exact_rate_exists full c
  have k := g.actual q r
  have a : Within (logLoss c q) (minimumLoss c e) :=
    scaledGap (g.rateBound q k) (massCostPos c.problem)
  have s := lossBounded h k
  obtain ⟨u,b,_⟩ := exponential full (subinterval s (le_of_lt a.1) a.2.1)
  obtain ⟨v,f,_⟩ := exponential full s
  exact ⟨q,u,v,g,r,normCompetes h r,fun _ hk => normTilt h k hk,b,f,
    fun _ p => propellant_gap a s b f p,
    fun _ hs dyn _ rs _ w _ p => affine_mass_lower h t.2 b hs dyn rs w p⟩

end Affine

end GFold

/-! ## Reflected diversions and the strict gap boundary -/

namespace GFold

namespace Affine

def reverseSide (v : Vec3 Int) : Vec3 Int := ⟨v.x,-v.y,v.z⟩

def reflect (c : CertPacket) : CertPacket :=
  ⟨{c.problem with r0 := reverseSide c.problem.r0, v0 := reverseSide c.problem.v0},
    fun i => ⟨reverseSide (c.control i).u,(c.control i).sigma⟩,reverseSide c.d⟩

def reflected (e : Endpoints) := Endpoints.mk (reverseSide e.left) (reverseSide e.right)

/-- Both lateral signs are replayed. A rejection in the last two fields
is a failure of the fixed-direction bound for the given packet. -/
def Replayed (c : CertPacket) (e : Endpoints) (f d : Int) (fixed : Bool) : Prop :=
  (state c 32).fuel = f ∧ ledger c e 32 = d ∧
  checkAffineContinuous c e = true ∧ checkAffineContinuous (reflect c) (reflected e) = true ∧
  checkFlightGateInt c = fixed ∧ checkFlightGateInt (reflect c) = fixed

end Affine

end GFold

namespace GFold.Affine

def fourControls : List Pulse :=
  [⟨⟨728344,-541583,19453125⟩,19474288⟩,
   ⟨⟨728348,-517379,19453125⟩,19473630⟩,
   ⟨⟨728348,-493179,19453125⟩,19473002⟩,
   ⟨⟨728348,-468979,19453125⟩,19472404⟩,
   ⟨⟨340551,-207964,9095625⟩,9104374⟩,
   ⟨⟨340551,-196649,9095625⟩,9104123⟩,
   ⟨⟨340551,-185334,9095625⟩,9103885⟩,
   ⟨⟨340551,-174018,9095625⟩,9103662⟩,
   ⟨⟨340551,-162703,9095625⟩,9103453⟩,
   ⟨⟨340551,-151388,9095625⟩,9103257⟩,
   ⟨⟨340551,-140073,9095625⟩,9103076⟩,
   ⟨⟨340551,-128758,9095625⟩,9102909⟩,
   ⟨⟨340551,-117443,9095625⟩,9102756⟩,
   ⟨⟨340551,-106128,9095625⟩,9102617⟩,
   ⟨⟨340551,-94813,9095625⟩,9102492⟩,
   ⟨⟨340551,-83498,9095625⟩,9102382⟩,
   ⟨⟨340551,-72183,9095625⟩,9102285⟩,
   ⟨⟨340551,-60867,9095625⟩,9102202⟩,
   ⟨⟨340551,-49552,9095625⟩,9102133⟩,
   ⟨⟨340551,-38237,9095625⟩,9102079⟩,
   ⟨⟨340551,-26922,9095625⟩,9102038⟩,
   ⟨⟨340551,-15607,9095625⟩,9102012⟩,
   ⟨⟨340551,-4292,9095625⟩,9102000⟩,
   ⟨⟨340551,7023,9095625⟩,9102001⟩,
   ⟨⟨340551,18338,9095625⟩,9102017⟩,
   ⟨⟨340551,29654,9095625⟩,9102047⟩,
   ⟨⟨340551,40969,9095625⟩,9102091⟩,
   ⟨⟨340551,52284,9095625⟩,9102149⟩,
   ⟨⟨728348,136021,19453125⟩,19467231⟩,
   ⟨⟨728348,160221,19453125⟩,19467415⟩,
   ⟨⟨728348,184421,19453125⟩,19467629⟩,
   ⟨⟨728344,208618,19453125⟩,19467873⟩]

def fourCert : CertPacket :=
  ⟨{benchmarkProblem with v0 := ⟨-70000000,16000000,-300000000⟩},
    readPulse fourControls,⟨37413,-8551,999263⟩⟩

def fourEnds : Endpoints :=
  ⟨⟨37409,-17377,999148⟩,⟨37414,275,999299⟩⟩

theorem fourResults :
    Replayed fourCert fourEnds 374227512 11600507817320000 true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GFold.Affine

namespace GFold.Affine

def fiveControls : List Pulse :=
  [⟨⟨728344,-676978,19453125⟩,19478523⟩,
   ⟨⟨728348,-646724,19453125⟩,19477496⟩,
   ⟨⟨728348,-616474,19453125⟩,19476515⟩,
   ⟨⟨728348,-586225,19453125⟩,19475581⟩,
   ⟨⟨340551,-259955,9095625⟩,9105710⟩,
   ⟨⟨340551,-245811,9095625⟩,9105317⟩,
   ⟨⟨340551,-231667,9095625⟩,9104946⟩,
   ⟨⟨340551,-217523,9095625⟩,9104597⟩,
   ⟨⟨340551,-203379,9095625⟩,9104270⟩,
   ⟨⟨340551,-189235,9095625⟩,9103966⟩,
   ⟨⟨340551,-175091,9095625⟩,9103683⟩,
   ⟨⟨340551,-160947,9095625⟩,9103421⟩,
   ⟨⟨340551,-146804,9095625⟩,9103182⟩,
   ⟨⟨340551,-132660,9095625⟩,9102965⟩,
   ⟨⟨340551,-118516,9095625⟩,9102770⟩,
   ⟨⟨340551,-104372,9095625⟩,9102597⟩,
   ⟨⟨340551,-90228,9095625⟩,9102446⟩,
   ⟨⟨340551,-76084,9095625⟩,9102317⟩,
   ⟨⟨340551,-61940,9095625⟩,9102209⟩,
   ⟨⟨340551,-47796,9095625⟩,9102124⟩,
   ⟨⟨340551,-33653,9095625⟩,9102061⟩,
   ⟨⟨340551,-19509,9095625⟩,9102019⟩,
   ⟨⟨340551,-5365,9095625⟩,9102000⟩,
   ⟨⟨340551,8779,9095625⟩,9102003⟩,
   ⟨⟨340551,22923,9095625⟩,9102027⟩,
   ⟨⟨340551,37067,9095625⟩,9102074⟩,
   ⟨⟨340551,51211,9095625⟩,9102143⟩,
   ⟨⟨340551,65355,9095625⟩,9102233⟩,
   ⟨⟨728348,170026,19453125⟩,19467498⟩,
   ⟨⟨728348,200276,19453125⟩,19467786⟩,
   ⟨⟨728348,230526,19453125⟩,19468121⟩,
   ⟨⟨728344,260773,19453125⟩,19468502⟩]

def fiveCert : CertPacket :=
  ⟨{benchmarkProblem with v0 := ⟨-70000000,20000000,-300000000⟩},
    readPulse fiveControls,⟨37412,-10689,999242⟩⟩

def fiveEnds : Endpoints :=
  ⟨⟨37406,-21719,999064⟩,⟨37414,344,999299⟩⟩

theorem fiveResults :
    Replayed fiveCert fiveEnds 374253102 11601005562880000 false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GFold.Affine

namespace GFold.Affine

def fastControls : List Pulse :=
  [⟨⟨728344,-785294,19453125⟩,19482589⟩,
   ⟨⟨728348,-750200,19453125⟩,19481206⟩,
   ⟨⟨728348,-715110,19453125⟩,19479886⟩,
   ⟨⟨728348,-680020,19453125⟩,19478630⟩,
   ⟨⟨340551,-301547,9095625⟩,9106992⟩,
   ⟨⟨340551,-285141,9095625⟩,9106464⟩,
   ⟨⟨340551,-268735,9095625⟩,9105965⟩,
   ⟨⟨340551,-252327,9095625⟩,9105495⟩,
   ⟨⟨340551,-235920,9095625⟩,9105056⟩,
   ⟨⟨340551,-219513,9095625⟩,9104645⟩,
   ⟨⟨340551,-203106,9095625⟩,9104264⟩,
   ⟨⟨340551,-186699,9095625⟩,9103913⟩,
   ⟨⟨340551,-170292,9095625⟩,9103591⟩,
   ⟨⟨340551,-153885,9095625⟩,9103299⟩,
   ⟨⟨340551,-137478,9095625⟩,9103037⟩,
   ⟨⟨340551,-121071,9095625⟩,9102804⟩,
   ⟨⟨340551,-104665,9095625⟩,9102600⟩,
   ⟨⟨340551,-88258,9095625⟩,9102426⟩,
   ⟨⟨340551,-71851,9095625⟩,9102282⟩,
   ⟨⟨340551,-55444,9095625⟩,9102167⟩,
   ⟨⟨340551,-39037,9095625⟩,9102082⟩,
   ⟨⟨340551,-22630,9095625⟩,9102027⟩,
   ⟨⟨340551,-6223,9095625⟩,9102001⟩,
   ⟨⟨340551,10184,9095625⟩,9102004⟩,
   ⟨⟨340551,26591,9095625⟩,9102037⟩,
   ⟨⟨340551,42998,9095625⟩,9102100⟩,
   ⟨⟨340551,59405,9095625⟩,9102192⟩,
   ⟨⟨340551,75811,9095625⟩,9102314⟩,
   ⟨⟨728348,197230,19453125⟩,19467755⟩,
   ⟨⟨728348,232320,19453125⟩,19468142⟩,
   ⟨⟨728348,267410,19453125⟩,19468592⟩,
   ⟨⟨728344,302497,19453125⟩,19469106⟩]

def fastCert : CertPacket :=
  ⟨{benchmarkProblem with v0 := ⟨-70000000,23200000,-300000000⟩},
    readPulse fastControls,⟨37412,-12399,999222⟩⟩

def fastEnds : Endpoints :=
  ⟨⟨37403,-25192,998982⟩,⟨37414,400,999299⟩⟩

theorem fastResults :
    Replayed fastCert fastEnds 374277663 11601475368280000 false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GFold.Affine

namespace GFold

namespace Affine

def criticalY (t : Int) (k : Nat) : Int :=
  if k = 6 then 360*t else if k = 7 then 362*t else if k = 8 then 361*t
  else if k = 11 then 320 else if k = 12 then 492
  else if k = 29 ∨ k = 30 then -372*t else if k = 31 then -385*t else 0

def critical (t : Int) : CertPacket :=
  ⟨{benchmarkProblem with
    r0 := ⟨4344550400,491500-1316200*t,56064000000+96300*t⟩,
    v0 := ⟨-27153440,-4060+230*t,-350400000-3210*t⟩},
   fun k =>
     let z := 12000000 + if k < 6 then t*107 else 0
     ⟨⟨169709,criticalY t k,z⟩,z+1200⟩,⟨0,0,scale⟩⟩

def criticalEnds : Endpoints := ⟨⟨70,1400,999999⟩,⟨71,1399,999999⟩⟩

def ThresholdTest (t : Int) (affine fixed : Bool) : Prop :=
  let c := critical t
  let d := ledger c criticalEnds 32
  d = 11904000000000000 + 19900009999*t ∧
  10000*(bill c - d)-d = t ∧
  checkAffineContinuous c criticalEnds = affine ∧ checkFlightGateInt c = fixed

/-- At the strict tolerance, changing the residual by one unit changes
the decision. The constant and affine certificates are independent. -/
theorem one_tick :
    ThresholdTest (-1) true false ∧ ThresholdTest 0 false false ∧
      ThresholdTest 1 false true :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

end Affine

end GFold

/-! ## All-input equivalence of the word and integer comparisons -/

namespace GFold

namespace Words

/-- A nonnegative integer on a declared range has a lossless word encoding. -/
theorem magnitudeExact {v : Int} {n : Nat} (h : v.natAbs ≤ n) (p : n < width) :
    (magnitudeWord v).toNat = v.natAbs :=
  short (Nat.lt_of_le_of_lt h p)

theorem nonnegativeForm {v : Int} (a : 0 ≤ v) : v = Int.ofNat v.natAbs := by
  cases v with
  | ofNat n => rfl
  | negSucc n =>
    change Int.NonNeg (Int.negSucc n) at a
    cases a

theorem toUnsigned {v : Int} {n : Nat} (a : 0 ≤ v) (b : v ≤ Int.ofNat n) (p : n < width) :
    v = asInt (magnitudeWord v) ∧ (magnitudeWord v).toNat ≤ n := by
  have t := nonnegativeForm a
  have d := b
  rw [t] at d
  have e := (naturalLE _ _).mpr d
  unfold asInt
  rw [magnitudeExact e p]
  exact ⟨t,e⟩

theorem positiveWord {v : Int} {n : Nat} (a : 0 < v) (b : v ≤ Int.ofNat n) (p : n < width) :
    v = asInt (magnitudeWord v) ∧ (magnitudeWord v).toNat ≤ n ∧
      0 < (magnitudeWord v).toNat := by
  obtain ⟨m,rfl,h⟩ := positiveForm a
  have t := toUnsigned (Int.natCast_nonneg m) b p
  have d : 0 < asInt (magnitudeWord (Int.ofNat m)) := t.1 ▸ a
  exact ⟨t.1,t.2,(naturalLT _ _).mpr d⟩

theorem boundedTransit {m n : Nat} {b : Int} (l : Int.ofNat m ≤ b) (u : b ≤ Int.ofNat n) :
    m ≤ n := by
  cases b with
  | ofNat r => exact Nat.le_trans ((naturalLE _ _).mpr l) ((naturalLE _ _).mpr u)
  | negSucc r =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ i =>
      change Int.NonNeg (Int.negSucc (r+i+1)) at l
      cases l

theorem positiveTransit {v b : Int} {n : Nat} (a : 0 < v) (l : v ≤ b) (u : b ≤ Int.ofNat n) :
    v ≤ Int.ofNat n := by
  obtain ⟨m,rfl,_⟩ := positiveForm a
  exact (naturalLE _ _).mp (boundedTransit l u)

end Words

end GFold

namespace GFold

namespace Words

abbrev PulseRange (w : Pulse) :=
  Box 25000000 w.u ∧ 0 < w.sigma ∧ w.sigma ≤ 25000000 ∧ 0 ≤ w.u.z

abbrev FuelRange (f : Int) := 0 ≤ f ∧ f ≤ 600000000

def command (m : FlightProblem) (f : Int) (w : Pulse) : UInt32 :=
  pulseStatus (magnitudeWord w.u.x) (magnitudeWord w.u.y) (magnitudeWord w.u.z)
    (magnitudeWord w.sigma) (magnitudeWord m.tiltP) (magnitudeWord m.tiltQ)
    (magnitudeWord m.floor) (magnitudeWord m.ceiling) (magnitudeWord f)

theorem tiltWord {x y : Int} (a : 0 < x) (t : x < y) (b : y ≤ 1000) :
    x = asInt (magnitudeWord x) ∧ (magnitudeWord x).toNat ≤ 1000 ∧
    y = asInt (magnitudeWord y) ∧ (magnitudeWord y).toNat ≤ 1000 := by
  obtain ⟨m,rfl,_⟩ := positiveForm a
  obtain ⟨n,rfl,_⟩ := positiveForm (positiveUpper a t)
  have l := Nat.le_trans (Nat.le_of_lt ((naturalLT _ _).mpr t))
    ((naturalLE n 1000).mpr b)
  have p := toUnsigned (Int.natCast_nonneg m) ((naturalLE _ _).mp l) (by decide)
  have q := toUnsigned (n := 1000) (Int.natCast_nonneg n) b (by decide)
  exact ⟨p.1,p.2,q⟩

theorem data {m : FlightProblem} {f : Int} {w : Pulse}
    (c : Coefficients m) (b : FuelRange f) (p : PulseRange w) :
    PulseInputs m w (magnitudeWord w.u.x) (magnitudeWord w.u.y) (magnitudeWord w.u.z)
      (magnitudeWord w.sigma) (magnitudeWord m.tiltP) (magnitudeWord m.tiltQ)
      (magnitudeWord m.floor) (magnitudeWord m.ceiling) (magnitudeWord f) := by
  have x := boundedBox (n := 25000000) p.1
  have a := (magnitudeExact x.1 (by decide)).symm
  have d := (magnitudeExact x.2.1 (by decide)).symm
  have z := toUnsigned (n := 25000000) p.2.2.2 p.1.2.2.2 (by decide)
  have s := positiveWord (n := 25000000) p.2.1 p.2.2.1 (by decide)
  have t := c.2.2.2.2.2.2.2.2.2
  have k := tiltWord t.1 t.2.1 t.2.2
  have j := c.2.2
  have lo := positiveWord j.1 (positiveTransit (n := 20000000) j.1 j.2.1 j.2.2.1) (by decide)
  have l : 0 ≤ m.ceiling := by
    obtain ⟨r,h,_⟩ := positiveForm j.1
    have e := j.2.1
    rw [h] at e
    generalize m.ceiling = v at e ⊢
    cases v with
    | ofNat n => exact Int.natCast_nonneg n
    | negSucc n =>
      cases r with
      | zero => exact e
      | succ i =>
        change Int.NonNeg (Int.negSucc (n+i+1)) at e
        cases e
  have hi := toUnsigned (n := 20000000) l j.2.2.1 (by decide)
  have f' := toUnsigned (n := 600000000) b.1 b.2 (by decide)
  exact ⟨Nat.le_trans (Nat.le_of_eq a.symm) x.1,
    Nat.le_trans (Nat.le_of_eq d.symm) x.2.1,z.2,s.2.1,s.2.2,k.2.1,k.2.2.2,
    lo.2.1,hi.2,f'.2,a,d,z.1,s.1,k.1,k.2.2.1,lo.1,hi.1⟩

end Words

end GFold

namespace GFold

namespace Words

abbrev PulseValid (m : FlightProblem) (f : Int) (w : Pulse) :=
  ConeStep w ∧ LinearStep m f w ∧ ForceStep m f w

def wordControl (m : FlightProblem) (f : Int) (w : Pulse) : Bool :=
  if PulseRange w then decide (command m f w = 0) else false

theorem decideT {P : Prop} [d : Decidable P] (h : P) : decide P = true := by
  cases d with
  | isTrue _ => rfl
  | isFalse e => exact False.elim (e h)

theorem pulseRangeOf {m : FlightProblem} {f : Int} {w : Pulse}
    (c : Coefficients m) (t : ConeStep w) (a : LinearStep m f w) : PulseRange w := by
  obtain ⟨n,e⟩ := nonnegativeThrust c t a
  exact ⟨t.1,t.2.1,t.2.2.1,by rw [e]; exact Int.natCast_nonneg n⟩

theorem command_correct {m : FlightProblem} {f : Int} {w : Pulse}
    (c : Coefficients m) (b : FuelRange f) (p : PulseRange w) :
    command m f w = 0 ↔ PulseValid m f w := by
  have t := pulse_exact (data c b p) p.1
  have q := (toUnsigned (n := 600000000) b.1 b.2 (by decide)).1
  rw [← q] at t
  exact t

theorem control_replay {m : FlightProblem} {f : Int} {w : Pulse}
    (c : Coefficients m) (b : FuelRange f) :
    wordControl m f w = true ↔ PulseValid m f w := by
  unfold wordControl
  split
  · next p =>
      have t := command_correct c b p
      exact ⟨fun h => t.mp (certified h),fun h => decideT (t.mpr h)⟩
  · next p =>
      exact ⟨fun t => (by cases t),fun h => False.elim (p (pulseRangeOf c h.1 h.2.1))⟩

theorem andT {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha,hb]; rfl

end Words

end GFold

namespace GFold

namespace Words

abbrev Settings (c : CertPacket) :=
  StartRange c.problem ∧ Coefficients c.problem ∧ Box scale c.d

def dualStatus (d : Vec3 Int) : UInt32 :=
  dualBall (magnitudeWord d.x) (magnitudeWord d.y) (magnitudeWord d.z)

def startWords (c : CertPacket) : Bool :=
  if Settings c then decide (dualStatus c.d = 0) && glideWords c.problem c.problem.r0
  else false

theorem encodedThrust {v : Int} (h : v.natAbs ≤ 1000000) :
    Control (magnitudeWord v) ∧ Magnitude v (magnitudeWord v) :=
  let t := magnitudeExact h (by decide)
  ⟨Nat.le_trans (Nat.le_of_eq t) (Nat.le_trans h (by decide)),t.symm⟩

theorem dual_correct {v : Vec3 Int} (h : Box scale v) :
    dualStatus v = 0 ↔ idot v v ≤ isq scale := by
  have t := boundedBox (n := 1000000) h
  have a := encodedThrust t.1
  have b := encodedThrust t.2.1
  have c := encodedThrust t.2.2
  have d := (dual_exact a.1 b.1 c.1).trans (naturalLE _ _)
  rw [← (energy_exact a.1 b.1 c.1).1] at d
  rw [← signedEnergy a.1 b.1 c.1 a.2 b.2 c.2]
  exact d

theorem start_replay (c : CertPacket) : startWords c = true ↔ Initial c := by
  unfold startWords
  split
  · next h =>
      have t := glideWordMap h.2.1 (boundedMore (boundedBox (n := 10000000000000)
        h.1.1) (by decide))
      have d := dual_correct h.2.2
      exact ⟨fun a => ⟨h.1,h.2.1,h.2.2,d.mp (certified (unpackAnd a).1),
        t.mp (unpackAnd a).2⟩,
        fun a => andT (decideT (d.mpr a.2.2.2.1)) (t.mpr a.2.2.2.2)⟩
  · next h =>
      exact ⟨fun a => (by cases a),fun t => False.elim (h ⟨t.1,t.2.1,t.2.2.1⟩)⟩

end Words

end GFold

namespace GFold

namespace Words

structure Reached (c : CertPacket) (n : Nat) : Prop where
  start : Initial c
  tests : verifyIntervals c n = true

variable {c : CertPacket} {n : Nat}

theorem prefixOf (h : Reached c n) : Prefix c n :=
  ⟨h.start,fun k hk =>
    let t := verifiedAt h.tests k hk
    ⟨t.1,t.2.1⟩⟩

theorem reachedNext (h : Reached c n) (e : IntervalOK c n) : Reached c (n+1) :=
  ⟨h.start,andT h.tests (decideT e)⟩

theorem previous (h : Reached c (n+1)) : Reached c n :=
  ⟨h.start,(unpackAnd h.tests).1⟩

theorem previousOK (h : Reached c (n+1)) : IntervalOK c n :=
  certified (unpackAnd h.tests).2

theorem fuelForm (h : Reached c n) :
    ∃ a : Nat, (state c n).fuel = Int.ofNat a := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨a,u⟩ := ih (previous h)
    obtain ⟨b,v,_⟩ := positiveForm (previousOK h).1.2.1
    refine ⟨a+b,?_⟩
    change (state c n).fuel + (c.control n).sigma = _
    rw [u,v]; rfl

theorem fuelRange (h : Reached c n) : FuelRange (state c n).fuel := by
  cases n with
  | zero => exact (by decide : FuelRange 0)
  | succ n =>
    have t := (previousOK h).2.2.2.1
    obtain ⟨a,u⟩ := fuelForm h
    rw [u] at t ⊢
    exact ⟨Int.natCast_nonneg a,(naturalLE a 600000000).mp
      (boundedTransit t h.start.1.2.2.2.2.2)⟩

theorem advanceInputs (h : Reached c n) (u : PulseValid c.problem
    (state c n).fuel (c.control n)) : Prefix c (n+1) := by
  refine ⟨h.start,?_⟩
  intro k hk
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
  | inl p => exact (prefixOf h).2 k p
  | inr e => subst k; exact ⟨u.1,u.2.1⟩

end Words

end GFold

namespace GFold

namespace Words

def stepWords (c : CertPacket) (k : Nat) : Bool :=
  wordControl c.problem (state c k).fuel (c.control k) &&
    decide ((state c (k+1)).fuel ≤ c.problem.z0 - c.problem.dry) &&
    glideWords c.problem (state c (k+1)).r

def runWords (c : CertPacket) : Nat → Bool
  | 0 => startWords c
  | k+1 => runWords c k && stepWords c k

variable {c : CertPacket} {n : Nat}

theorem step_replay (h : Reached c n) (hn : n < 32) :
    stepWords c n = true ↔ IntervalOK c n := by
  have t := control_replay (w := c.control n) h.start.2.1 (fuelRange h)
  constructor
  · intro p
    have e := unpackAnd p
    have u := unpackAnd e.1
    have a := t.mp u.1
    exact ⟨a.1,a.2.1,a.2.2,certified u.2,(glide_replay (advanceInputs h a) hn).1.mp e.2⟩
  · intro a
    have p : PulseValid c.problem (state c n).fuel (c.control n) := ⟨a.1,a.2.1,a.2.2.1⟩
    exact andT (andT (t.mpr p) (decideT a.2.2.2.1))
      ((glide_replay (advanceInputs h p) hn).1.mpr a.2.2.2.2)

theorem run_replay (c : CertPacket) (hn : n ≤ 32) : runWords c n = true ↔ Reached c n := by
  induction n with
  | zero => exact ⟨fun h => ⟨(start_replay c).mp h,rfl⟩,fun h => (start_replay c).mpr h.start⟩
  | succ n ih =>
    have t := ih (Nat.le_of_succ_le hn)
    constructor
    · intro a
      have u := unpackAnd a
      have p := t.mp u.1
      exact reachedNext p ((step_replay p hn).mp u.2)
    · intro h
      have p := previous h
      exact andT (t.mpr p) ((step_replay p hn).mpr (previousOK h))

end Words

end GFold

namespace GFold

namespace Words

def terminalWords (s : Frame) : Bool :=
  if ZeroAt s.r ∧ ZeroAt s.v ∧ 0 < s.dual then
    decide (gapStatus (magnitudeWord s.fuel) (magnitudeWord s.dual) = 0)
  else false

def checkWords (c : CertPacket) := runWords c 32 && terminalWords (state c 32)

theorem terminal_replay {c : CertPacket} (h : Reached c 32) :
    terminalWords (state c 32) = true ↔ Finish (state c 32) := by
  unfold terminalWords
  split
  · next valid =>
      have t := fuelRange h
      have u := toUnsigned (n := 600000000) t.1 t.2 (by decide)
      have v := (frameBounds (prefixOf h) (Nat.le_refl 32)).2.2.2
      have e := magnitudeExact v (by decide)
      obtain ⟨n,d,_⟩ := positiveForm valid.2.2
      have q : asInt (magnitudeWord (state c 32).dual) = (state c 32).dual := by
        unfold asInt
        rw [e,d]
        rfl
      have a := signedGap u.2 (magnitudeWord (state c 32).dual)
      rw [q,← u.1] at a
      exact ⟨fun f => ⟨valid.1,valid.2.1,a.mp (certified f)⟩,fun f => decideT (a.mpr f.2.2)⟩
  · next invalid =>
      exact ⟨fun e => (by cases e),fun v => False.elim (invalid ⟨v.1,v.2.1,v.2.2.1⟩)⟩

/-- All input packets, including rejected ones. State transitions use
the integer recurrence. Reachable values are bounded by frameBounds.
Energy, glide, tilt, throttle and gap are evaluated with word kernels. -/
theorem flight_gate_equivalence (c : CertPacket) :
    checkWords c = true ↔ checkFlightGateInt c = true := by
  have t := run_replay c (Nat.le_refl 32)
  constructor
  · intro h
    have e := unpackAnd h
    have p := t.mp e.1
    exact andT (andT (decideT p.start) p.tests) (decideT ((terminal_replay p).mp e.2))
  · intro h
    have e := unpackAnd h
    have a := unpackAnd e.1
    have p : Reached c 32 := ⟨certified a.1,a.2⟩
    exact andT (t.mpr p) ((terminal_replay p).mpr (certified e.2))

theorem words_sound {α : Type} [OField α] {c : CertPacket} (pass : checkWords c = true) :
    FlightGuarantee α c := flight_gate_soundness ((flight_gate_equivalence c).mp pass)

end Words

end GFold

namespace GFold

namespace Words

theorem earliest_range {f : Int} (h : FuelRange f) (n : Nat) :
    FuelRange (earliest f n) := by
  obtain ⟨a,u⟩ : ∃ a : Nat, f = Int.ofNat a := ⟨_,nonnegativeForm h.1⟩
  subst f
  unfold earliest
  split
  · exact (by decide : FuelRange 0)
  · next e =>
      have t := Nat.le_of_lt (Nat.lt_of_not_ge (fun a => e ((naturalLE _ _).mp a)))
      rw [← naturalSub t]
      exact ⟨Int.natCast_nonneg _, (naturalLE _ _).mp
        (Nat.le_trans (Nat.sub_le _ _) ((naturalLE a 600000000).mpr h.2))⟩

def holdWord (c : CertPacket) (k : Nat) : Bool :=
  let w := (c.control k).u
  let e := energy (magnitudeWord w.x) (magnitudeWord w.y) (magnitudeWord w.z)
  let a := magnitudeWord (earliest (state c k).fuel k)
  let b := magnitudeWord (state c (k+1)).fuel
  glideWords c.problem (handle (state c k)) &&
    decide (forceStatus (magnitudeWord c.problem.floor)
      (magnitudeWord c.problem.ceiling) a b e = 0)

theorem hold_replay {c : CertPacket} {k : Nat} (h : Reached c (k+1)) (hk : k < 32) :
    holdWord c k = true ↔ Swept c k := by
  have g := (glide_replay (prefixOf (previous h)) (Nat.le_of_lt hk)).2
  have t := previousOK h
  have a := pulseRangeOf h.start.2.1 t.1 t.2.1
  have r := fuelRange (previous h)
  have p := data h.start.2.1 r a
  have b := energyBound p.sBound p.sPositive ((pulse_cone p).mpr t.1.2.2.2)
  have u := earliest_range r k
  have f := (toUnsigned (n := 600000000) u.1 u.2 (by decide)).1
  have l := fuelRange h
  have d := (toUnsigned (n := 600000000) l.1 l.2 (by decide)).1
  have z := force_exact p.low p.high b (magnitudeWord (earliest (state c k).fuel k))
    (magnitudeWord (state c (k+1)).fuel)
  rw [pulseEnergy p,← p.floor,← p.ceiling,← f,← d] at z
  exact ⟨fun v => ⟨g.mp (unpackAnd v).1,z.mp (certified (unpackAnd v).2)⟩,
    fun v => andT (g.mpr v.1) (decideT (z.mpr v.2))⟩

end Words

end GFold

namespace GFold

namespace Words

def holdWords (c : CertPacket) : Nat → Bool
  | 0 => true
  | k+1 => holdWords c k && holdWord c k

def checkContinuousWords (c : CertPacket) := checkWords c && holdWords c 32

theorem holds_replay {c : CertPacket} {n : Nat} (h : Reached c n) (hn : n ≤ 32) :
    holdWords c n = true ↔ verifyHold c n = true := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    have u := ih (previous h) (Nat.le_of_succ_le hn)
    have t := hold_replay h hn
    constructor
    · intro p
      have v := unpackAnd p
      exact andT (u.mp v.1) (decideT (t.mp v.2))
    · intro p
      have v := unpackAnd p
      exact andT (u.mpr v.1) (t.mpr (certified v.2))

theorem reachedLanding {c : CertPacket} (h : checkFlightGateInt c = true) : Reached c 32 :=
  let v := unpackAnd (unpackAnd h).1
  ⟨certified v.1,v.2⟩

theorem continuous_equivalence (c : CertPacket) :
    checkContinuousWords c = true ↔ checkContinuous c = true := by
  have t := flight_gate_equivalence c
  constructor
  · intro p
    have e := unpackAnd p
    have f := t.mp e.1
    exact andT f ((holds_replay (reachedLanding f) (Nat.le_refl 32)).mp e.2)
  · intro p
    have e := unpackAnd p
    exact andT (t.mpr e.1) ((holds_replay (reachedLanding e.1) (Nat.le_refl 32)).mpr e.2)

theorem hold_sound {α : Type} [OField α] {c : CertPacket}
    (pass : checkContinuousWords c = true) : HoldGuarantee α c :=
  continuous_gate_soundness ((continuous_equivalence c).mp pass)

end Words

end GFold

namespace GFold

theorem diversion_words :
    Words.checkContinuousWords benchmarkCert = true ∧
    Words.checkContinuousWords corruptedConeCert = false := ⟨rfl,rfl⟩

end GFold

/-! ## Affine directions as adjoints with nonzero position costate -/

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem scale_sum (c : α) (x y : Vec3 α) :
    times c (plus x y) = plus (times c x) (times c y) :=
  vecEq (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)

theorem sum_scale_vec (a b : α) (x : Vec3 α) :
    plus (times a x) (times b x) = times (a+b) x :=
  vecEq (add_mul _ _ _).symm (add_mul _ _ _).symm (add_mul _ _ _).symm

theorem scale_square (c : α) (x : Vec3 α) : times c (times c x) = times (sq c) x :=
  vecEq (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

theorem scale_inj {a : α} (ha : a ≠ 0) {x y : Vec3 α} (h : times a x = times a y) :
    x = y := vecEq (mul_left_cancel ha (congrArg Vec3.x h))
      (mul_left_cancel ha (congrArg Vec3.y h)) (mul_left_cancel ha (congrArg Vec3.z h))

theorem associate_vec (x y z : Vec3 α) :
    plus (plus x y) z = plus x (plus y z) :=
  vecEq (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)

theorem commute_vec (x y : Vec3 α) : plus x y = plus y x :=
  vecEq (add_comm _ _) (add_comm _ _) (add_comm _ _)

def unitDirection (l r : Vec3 α) (k : Nat) : Vec3 α :=
  times (inv divisor) (direction l r k)

def slope (l r : Vec3 α) : Vec3 α := times (inv divisor) (Project.diff l r)

theorem line_step (x y : α) (k : Nat) :
    ofInt (31 - Int.ofNat k) * x + ofInt (Int.ofNat k) * y =
    (x-y) + (ofInt (31 - Int.ofNat (k+1)) * x + ofInt (Int.ofNat (k+1)) * y) := by
  rw [show Int.ofNat (k+1) = Int.ofNat k + 1 from rfl, embedSub, embedSub, ofInt_add,
    ofInt_one, ← Separation.sub_twice, sub_mul _ 1, one_mul, add_mul, one_mul,
    sub_eq_add_neg x y, add4 x, add_comm x, sub_add_cancel,
    add_comm (ofInt (Int.ofNat k) * y), ← add_assoc (-y), neg_add, zero_add]

theorem direction_step (l r : Vec3 α) (k : Nat) :
    unitDirection l r k = plus (slope l r) (unitDirection l r (k+1)) := by
  unfold unitDirection slope
  rw [← scale_sum]
  exact congrArg (times (inv divisor)) (vecEq (line_step l.x r.x k)
    (line_step l.y r.y k) (line_step l.z r.z k))

/-- The spatial costate is constant. The velocity costate is sampled at
the half-step shift that matches the exact position update. -/
def spatial (l r : Vec3 α) := times (inv (sq dt)) (slope l r)
def shiftVec (l r : Vec3 α) := times (halfSquare dt) (spatial l r)
def costate (l r : Vec3 α) (k : Nat) : Point α :=
  ⟨spatial l r, times (inv dt) (plus (unitDirection l r k) (shiftVec l r)), 0⟩
def adjoint (l r : Vec3 α) : Certificate α :=
  ⟨costate l r, fun _ => inactive α⟩

theorem spatial_scale (l r : Vec3 α) : times (sq dt) (spatial l r) = slope l r :=
  times_inv _ (ne_zero_of_pos (mul_pos dtPos dtPos))

theorem twice_shift (l r : Vec3 α) : plus (shiftVec l r) (shiftVec l r) = slope l r := by
  unfold shiftVec
  rw [sum_scale_vec, Separation.twice_half, spatial_scale]

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem velocity_scale (l r : Vec3 α) (k : Nat) :
    times dt (costate l r k).v = plus (unitDirection l r k) (shiftVec l r) :=
  times_inv _ (ne_zero_of_pos dtPos)

theorem velocity_adjoint (l r : Vec3 α) (k : Nat) :
    (costate l r k).v = plus (times dt (spatial l r)) (costate l r (k+1)).v := by
  apply scale_inj (ne_zero_of_pos dtPos)
  rw [velocity_scale, scale_sum, scale_square, spatial_scale, velocity_scale,
    direction_step l r k, associate_vec]

theorem backward_step (p : FlightProblem) (b : Reference α) (l r : Vec3 α) (k : Nat) :
    costate l r k = backward (model p) b (inactive α) (costate l r (k+1)) := by
  change (⟨spatial l r, (costate l r k).v, 0⟩ : Point α) =
    ⟨plus (spatial l r) (glideGradient (model p) (inactive α)),
      plus (times dt (spatial l r)) (costate l r (k+1)).v, 0 + shift b (inactive α)⟩
  rw [inactive_glide, plus_origin, inactive_shift, add_zero, velocity_adjoint l r k]

theorem affine_primer (p : FlightProblem) (l r : Vec3 α) (k : Nat) :
    primer (model p) (costate l r (k+1)) = unitDirection l r k := by
  change plus (shiftVec l r) (times dt (costate l r (k+1)).v) = _
  rw [velocity_scale, commute_vec (unitDirection l r (k+1)), ← associate_vec, twice_shift,
    ← direction_step]

theorem affine_effective (c : CertPacket) (l r : Vec3 α) (k : Nat) :
    effective (mission c).model ((adjoint l r).y k) ((adjoint l r).p (k+1)) =
      unitDirection l r k := by
  change effective (model c.problem) (inactive α) (costate l r (k+1)) = _
  unfold effective
  rw [affine_primer]
  let w := unitDirection l r k
  change (⟨w.x,w.y,w.z + 0 * (model c.problem).tiltQ⟩ : Vec3 α) = w
  rw [zero_mul, add_zero]

theorem affine_price (c : CertPacket) (l r : Vec3 α) (k : Nat) :
    price (mission c).model ((adjoint l r).y k) ((adjoint l r).p (k+1)) = 1 :=
  static_price (model c.problem) l

/-- Linear interpolation between two admissible endpoint directions
defines a full feasible dual with inactive state and throttle multipliers. -/
theorem adjoint_feasible (c : CertPacket) {l r : Vec3 α}
    (hl : InCone3 l (ofInt scale)) (hr : InCone3 r (ofInt scale)) :
    DualFeasible (mission c) (adjoint l r) := by
  refine ⟨fun k _ => backward_step c.problem (reference c.problem) l r k,
    ?_, le_refl 0⟩
  intro k hk
  have z : InCone2 (0 : α) 0 0 := by
    refine ⟨le_refl 0, ?_⟩
    rw [sq_zero, add_zero]
    exact le_refl 0
  refine ⟨?_,z,le_refl 0,le_refl 0,le_refl 0⟩
  rw [affine_effective, affine_price]
  exact unit_rescale divisorPos (direction_cone hl hr hk)

def certificate (e : Endpoints) : Certificate α := adjoint (vec e.left) (vec e.right)

theorem certificate_feasible (c : CertPacket) {e : Endpoints}
    (hl : EndpointOK e.left) (hr : EndpointOK e.right) :
    DualFeasible (mission c) (certificate e : Certificate α) :=
  adjoint_feasible c (endpoint_cone hl) (endpoint_cone hr)

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem affine_slack (c : CertPacket) (l r : Vec3 α) (t : Trajectory α) (k : Nat) :
    slack (mission c) (adjoint l r) t k =
      (t.j k).σ - inv divisor * dot (direction l r k) (t.j k).u := by
  let m := (model c.problem : Model α)
  let b := (reference c.problem : Reference α)
  have v : massPrice m (costate l r (k+1)) = 0 := zero_mul _
  have g : glideSlack m (inactive α) (t.x k) = 0 := by
    unfold glideSlack
    rw [inactive_glide, dot_comm, dot_origin]
  change stageSlack m b (inactive α) (costate l r (k+1)) (t.x k) (t.j k) = _
  rw [stage_collect, inactive_shift, v, g, zero_mul, zero_mul, zero_mul,
    add_zero, add_zero, add_zero, add_zero]
  unfold m
  rw [affine_primer, unitDirection, ← move_scale, dot_times]

/-- The full dual objective equals the normalized pairing for every
feasible control, even when the directions differ. -/
theorem adjoint_objective {c : CertPacket} {t : Trajectory α} {l r : Vec3 α}
    (ht : Feasible (mission c) t) (hl : InCone3 l (ofInt scale)) (hr : InCone3 r (ofInt scale)) :
    dualValue (mission c) (adjoint l r) =
      inv divisor * sum (fun k => dot (direction l r k) (t.j k).u) 32 := by
  have e := gap_identity ht (adjoint_feasible c hl hr)
  have z : drySlack (mission c) (adjoint l r) t = 0 := zero_mul _
  have s := sum_of_differences (f := slack (mission c) (adjoint l r) t)
    (g := fun k => (t.j k).σ) (h := fun k => inv divisor * dot (direction l r k) (t.j k).u)
    (affine_slack c l r t) (mission c : Mission α).n
  unfold slackTotal at e
  rw [z, zero_add, s, sum_scale] at e
  exact cancel_sub e

theorem certificate_value {c : CertPacket} {e : Endpoints} (h : Checked c)
    (hl : EndpointOK e.left) (hr : EndpointOK e.right) :
    dualValue (mission c) (certificate e : Certificate α) = value c e :=
  adjoint_objective (feasible h) (endpoint_cone hl) (endpoint_cone hr)

/-- The integer ledger stores the exact dual objective in units of 1/(31 S²). -/
theorem certificate_ledger {c : CertPacket} {e : Endpoints} (h : Checked c)
    (hl : EndpointOK e.left) (hr : EndpointOK e.right) :
    (ofInt scale : α) * divisor * dualValue (mission c) (certificate e) =
      ofInt (ledger c e 32) := by
  rw [certificate_value h hl hr, stored]

/-- Every stage of a competing trajectory inherits a cone-defect estimate
from its excess cost over the ledger value. The local price is one. -/
theorem affine_defect {c : CertPacket} {t : Trajectory α} {e : Endpoints} (h : Checked c)
    (hl : EndpointOK e.left) (hr : EndpointOK e.right)
    (ht : Feasible (mission c) t) {k : Nat} (hk : k < 32) :
    sq (t.j k).σ - normSq (t.j k).u ≤
    ((t.j k).σ + dot (unitDirection (vec e.left) (vec e.right) k) (t.j k).u) *
      (fuel (mission c) t - value c e) := by
  have a := path_cone_defect ht (certificate_feasible c hl hr) (k := k) hk
  dsimp only at a
  rw [certificate_value h hl hr] at a
  unfold certificate at a
  rw [affine_effective, affine_price, sq_one, one_mul, one_mul] at a
  exact a

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight

theorem difference_positive {l r : Vec3 α} (e : l ≠ r) : 0 < normSq (Project.diff l r) := by
  cases le_or_gt (normSq (Project.diff l r)) 0 with
  | inl h =>
    have t := Project.component_bound (Project.diff l r)
    exact False.elim (e (vecEq (Project.difference_zero (le_trans t.1 h))
      (Project.difference_zero (le_trans t.2.1 h)) (Project.difference_zero (le_trans t.2.2 h))))
  | inr h => exact h

theorem positive_scale {x : Vec3 α} {s : α} (hs : 0 < s) (h : 0 < normSq x) :
    0 < normSq (times s x) := by
  rw [norm_times]
  exact mul_pos (mul_pos hs hs) h

/-- Distinct endpoint directions always activate the position costate. -/
theorem spatial_positive {l r : Vec3 α} (e : l ≠ r) : 0 < normSq (spatial l r) :=
  positive_scale (Mass.recipPos (mul_pos dtPos dtPos))
    (positive_scale (Mass.recipPos divisorPos) (difference_positive e))

theorem upward {z : Vec3 α} (h : 0 < z.z) : 0 < normSq z :=
  lt_of_lt_of_le (mul_pos h h) (Project.component_bound z).2.2

theorem scalar_lower {l r : α} (h : l ≤ r) (k : Nat) :
    ofInt 31*l ≤ ofInt (31 - Int.ofNat k)*l + ofInt (Int.ofNat k)*r := by
  have t := ofInt_le (α := α) (a := 0) (b := Int.ofNat k) (Int.natCast_nonneg k)
  rw [ofInt_zero] at t
  have a := add_le_add_left (mul_le_mul_left h t) ((ofInt 31 - ofInt (Int.ofNat k))*l)
  rw [← add_mul, sub_add_cancel] at a
  rw [embedSub]
  exact a

theorem vertical_lower {l r : Vec3 α} (h : l.z ≤ r.z) (b : r.z ≤ ofInt 31*l.z)
    (k : Nat) : inv divisor * r.z ≤ (unitDirection l r k).z :=
  mul_le_mul_left (le_trans b (scalar_lower h k)) (le_of_lt (Mass.recipPos divisorPos))

theorem vertical_velocity {l r : Vec3 α} (a : 0 < l.z) (h : l.z ≤ r.z)
    (b : r.z ≤ ofInt 31*l.z) (k : Nat) :
    0 < (unitDirection l r k).z ∧ 0 < (costate l r k).v.z := by
  have g := vertical_lower h b k
  have s := Mass.recipPos (divisorPos (α := α))
  have p := lt_of_lt_of_le (mul_pos s (lt_of_lt_of_le a h)) g
  have e : (shiftVec l r).z + (shiftVec l r).z = inv divisor * (l.z-r.z) :=
    congrArg Vec3.z (twice_shift l r)
  have f := add_le_add_right g ((shiftVec l r).z + (shiftVec l r).z)
  have w : inv divisor * r.z + ((shiftVec l r).z + (shiftVec l r).z) = inv divisor * l.z := by
    rw [e, ← mul_add, add_comm r.z, sub_add_cancel]
  rw [w] at f
  have t := lt_of_lt_of_le (mul_pos s a) f
  have u : 0 < (unitDirection l r k).z + (shiftVec l r).z := by
    apply Project.double_lt
    rw [zero_add, add4, add_assoc]
    exact lt_of_lt_of_le p (le_add_of_nonneg_right (le_of_lt t))
  exact ⟨p, mul_pos (Mass.recipPos dtPos) u⟩

/-- A sufficient integer test for all samples, including both endpoint
costates. The upward component can increase by up to a factor of 31. -/
abbrev Rising (e : Endpoints) :=
  e.left.x < e.right.x ∧ 0 < e.left.z ∧ e.left.z ≤ e.right.z ∧ e.right.z ≤ 31*e.left.z

structure Active (α : Type) [OField α] (c : CertPacket) (e : Endpoints) : Prop where
  position : ∀ k, 0 < normSq (((certificate e : Certificate α).p k).r)
  velocity : ∀ k, 0 < normSq (((certificate e : Certificate α).p k).v)
  primer : ∀ k, 0 < normSq (effective (mission c).model ((certificate e).y k)
    ((certificate e : Certificate α).p (k+1)))

theorem active (c : CertPacket) {e : Endpoints} (h : Rising e) : Active α c e := by
  have a : (vec e.left : Vec3 α) ≠ vec e.right :=
    fun t => ne_of_lt (ofInt_lt (α := α) h.1) (congrArg Vec3.x t)
  have b := ofInt_le (α := α) h.2.2.2
  rw [ofInt_mul] at b
  have g := vertical_velocity (l := (vec e.left : Vec3 α)) (r := vec e.right)
    (embedPos h.2.1) (ofInt_le h.2.2.1) b
  refine ⟨fun _ => spatial_positive a, fun k => upward (g k).2, ?_⟩
  intro k
  unfold certificate
  rw [affine_effective]
  exact upward (g k).1

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight

variable {c : CertPacket} {e : Endpoints}

theorem exact_contact (h : Checked c) (a : AffineOK c e) (rise : Rising e)
    {t : Trajectory α} (ht : Feasible (mission c) t)
    (hg : fuel (mission c) t = value c e) {k : Nat} (hk : k < 32) :
    normSq (t.j k).u = sq (t.j k).σ ∧
    sq (minThrottle (reference c.problem) (t.x k).z) ≤ normSq (t.j k).u ∧
    normSq (t.j k).u ≤ sq (maxThrottle (reference c.problem) (t.x k).z) := by
  have g : fuel (mission c) t = dualValue (mission c) (certificate e) :=
    hg.trans (certificate_value h a.1 a.2.1).symm
  have low : 0 ≤ minThrottle (reference c.problem) (t.x k).z := by
    unfold minThrottle
    rw [Separation.factor_at ht (Nat.le_of_lt hk)]
    exact mul_nonneg (mul_nonneg (le_of_lt uScalePos)
      (le_of_lt (embedPos h.start.2.1.2.2.1)))
      (add_nonneg zero_le_one (mul_nonneg (le_of_lt (massCostPos _))
        (Separation.used_nonneg ht (Nat.le_of_lt hk))))
  exact lossless_at_optimum ht (certificate_feasible c a.1 a.2.1) g hk
    ((active c rise).primer k) low

/-- The gate's strict relative tolerance transfers to a bound on the
squared cone defect at each stage. -/
theorem local_accuracy (h : Checked c) (a : AffineOK c e) {k : Nat} (hk : k < 32) :
    let j := (path c : Trajectory α).j k
    ofInt 10000 * (sq j.σ - normSq j.u) < (j.σ+j.σ) * value c e := by
  let j := (path c : Trajectory α).j k
  let u := unitDirection (vec e.left) (vec e.right) k (α := α)
  have f := feasible (α := α) h
  have g := accuracy (α := α) h a
  have b := affine_defect h a.1 a.2.1 f hk
  have d : InCone3 u 1 :=
    unit_rescale divisorPos (direction_cone (endpoint_cone a.1) (endpoint_cone a.2.1) hk)
  have t : dot u j.u ≤ j.σ := by
    have q := (lorentz3 d (f.intervals k hk).thrust).1
    rw [one_mul] at q
    exact q
  have w := mul_le_mul_right (add_le_add_left t j.σ) (sub_nonneg g.2.1)
  have p := mul_le_mul_left (le_trans b w)
    (embedNonneg (α := α) (by decide : (0 : Int) ≤ 10000))
  have s : 0 < j.σ := mul_pos uScalePos (embedPos (h.interval k hk).1.2.1)
  rw [swap_scale (ofInt 10000) (j.σ+j.σ)] at p
  exact lt_of_le_of_lt p (mul_lt_mul_left g.2.2
    (lt_of_lt_of_le s (le_add_of_nonneg_right (le_of_lt s))))

structure ActiveCertificate (α : Type) [OField α] (c : CertPacket) (e : Endpoints) : Prop
    extends Active α c e where
  primal : Feasible (mission c : Mission α) (path c)
  dual : DualFeasible (mission c) (certificate e : Certificate α)
  priceOne : ∀ k, price (mission c).model ((certificate e).y k)
    ((certificate e : Certificate α).p (k+1)) = 1
  objective : dualValue (mission c) (certificate e : Certificate α) = value c e
  ledgerValue : (ofInt scale : α) * divisor * dualValue (mission c) (certificate e) =
    ofInt (ledger c e 32)
  defect : ∀ k, k < 32 → let j := (path c : Trajectory α).j k
    ofInt 10000 * (sq j.σ - normSq j.u) < (j.σ+j.σ) * value c e

theorem active_certificate (pass : checkAffine c e = true) (rise : Rising e) :
    ActiveCertificate α c e :=
  let h := (unpackAffine pass).1
  let a := (unpackAffine pass).2
  ⟨active c rise, feasible h, certificate_feasible c a.1 a.2.1,
    fun k => affine_price c (vec e.left) (vec e.right) k, certificate_value h a.1 a.2.1,
    certificate_ledger h a.1 a.2.1, fun _ hk => local_accuracy h a hk⟩

end GFold.Affine

namespace GFold.Affine

open OField

variable {α : Type} [OField α]

open SOCP Flight

abbrev BothActive (α : Type) [OField α] (c : CertPacket) (e : Endpoints) :=
  ActiveCertificate α c e ∧ ActiveCertificate α (reflect c) (reflected e)

theorem replay_active {c : CertPacket} {e : Endpoints} {f d : Int} {fixed : Bool}
    (pass : Replayed c e f d fixed) (rise : Rising e) : BothActive α c e :=
  ⟨active_certificate (unpackAnd pass.2.2.1).1 rise,
    active_certificate (unpackAnd pass.2.2.2.1).1 rise⟩

theorem active_four : BothActive α fourCert fourEnds :=
  replay_active fourResults (by decide)

theorem active_five : BothActive α fiveCert fiveEnds :=
  replay_active fiveResults (by decide)

theorem active_fast : BothActive α fastCert fastEnds :=
  replay_active fastResults (by decide)

theorem active_critical : ActiveCertificate α (critical (-1)) criticalEnds :=
  active_certificate (unpackAnd one_tick.1.2.2.1).1 (by decide)

end GFold.Affine

/-! ## An obstruction applying to every fixed direction -/

namespace GFold.FixedCut

open Grid
open Int (ofNat)

theorem nonnegative_witness {v : Int} (h : Int.NonNeg v) : ∃ n, v = ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

theorem le_form {a b : Int} : a ≤ b ↔ ∃ n, b = a + ofNat n := by
  constructor
  · intro h
    obtain ⟨n, e⟩ := nonnegative_witness (v := b-a) h
    exact ⟨n, (sub_eq.mp e).trans (commute _ _)⟩
  · intro h
    obtain ⟨n, e⟩ := h
    change Int.NonNeg (b-a)
    rw [e, commute a, add_sub]
    exact .mk _

theorem lt_form {a b : Int} : a < b ↔ ∃ n, b = a + ofNat (n+1) := by
  constructor
  · intro h
    obtain ⟨n, e⟩ := (le_form (a := a+1) (b := b)).mp h
    rw [associate, commute 1] at e
    exact ⟨n, e⟩
  · intro h
    obtain ⟨n, e⟩ := h
    apply (le_form (a := a+1) (b := b)).mpr
    exact ⟨n, by rw [e, associate, commute 1]; rfl⟩

theorem refl (a : Int) : a ≤ a := le_form.mpr ⟨0, (Int.add_zero _).symm⟩

theorem trans {a b c : Int} (h : a ≤ b) (t : b ≤ c) : a ≤ c := by
  obtain ⟨n, e⟩ := le_form.mp h
  obtain ⟨m, u⟩ := le_form.mp t
  exact le_form.mpr ⟨n+m, by rw [u, e, associate]; rfl⟩

theorem no_reverse {a b : Int} (h : a < b) (t : b ≤ a) : False := by
  obtain ⟨n, e⟩ := lt_form.mp h
  obtain ⟨m, u⟩ := le_form.mp t
  rw [e, associate, commute] at u
  have v := zero_left u.symm
  change ofNat (n+1+m) = 0 at v
  rw [Nat.succ_add] at v
  cases v

theorem weak {a b : Int} (h : a < b) : a ≤ b := by
  obtain ⟨n, e⟩ := lt_form.mp h
  exact le_form.mpr ⟨n+1, e⟩

theorem by_reverse {a b : Int} (h : b < a → False) : a ≤ b := by
  cases e : b-a with
  | ofNat n =>
    change Int.NonNeg (b-a)
    rw [e]
    exact .mk _
  | negSucc n =>
    apply False.elim
    apply h
    apply lt_form.mpr
    refine ⟨n, ?_⟩
    have q : b = -ofNat (n+1) + a := sub_eq.mp e
    rw [q, commute (-(ofNat _)), associate, commute (-(ofNat _)), cancel, Int.add_zero]

theorem add_bounds {a b c d : Int} (h : a ≤ b) (t : c ≤ d) : a+c ≤ b+d := by
  obtain ⟨n, e⟩ := le_form.mp h
  obtain ⟨m, u⟩ := le_form.mp t
  exact le_form.mpr ⟨n+m, by rw [e, u, add_four]; rfl⟩

theorem positive_form {a : Int} (h : 0 < a) : ∃ n, a = ofNat (n+1) := by
  obtain ⟨n, e⟩ := lt_form.mp h
  rw [zero_add] at e
  exact ⟨n,e⟩

theorem natural_form {a : Int} (h : 0 ≤ a) : ∃ n, a = ofNat n := by
  obtain ⟨n,e⟩ := le_form.mp h
  rw [zero_add] at e
  exact ⟨n,e⟩

theorem multiply {a b c : Int} (h : a ≤ b) (z : 0 ≤ c) : c*a ≤ c*b := by
  obtain ⟨n,e⟩ := le_form.mp h
  obtain ⟨m,u⟩ := natural_form z
  exact le_form.mpr ⟨m*n, by rw [e, u, distribute]; rfl⟩

theorem multiply_strict {a b c : Int} (h : a < b) (z : 0 < c) : c*a < c*b := by
  obtain ⟨n,e⟩ := lt_form.mp h
  obtain ⟨m,u⟩ := positive_form z
  apply lt_form.mpr
  refine ⟨(m+1)*n+m, ?_⟩
  rw [e, u, distribute]
  rfl

theorem positive_product {a b : Int} (h : 0 < a) (t : 0 < b) : 0 < a*b := by
  have v := multiply_strict t h
  rw [Int.mul_zero] at v
  exact v

theorem product {a b : Int} (h : 0 ≤ a) (t : 0 ≤ b) : 0 ≤ a*b := by
  have v := multiply t h
  rw [Int.mul_zero] at v
  exact v

theorem remove_factor {a b c : Int} (z : 0 < c) (h : c*a ≤ c*b) : a ≤ b :=
  by_reverse (fun w => no_reverse (multiply_strict w z) h)

theorem square_nonnegative (x : Int) : 0 ≤ isq x := by
  obtain ⟨n,h⟩ := signed x
  cases h with
  | inl e =>
    rw [e]
    exact Int.natCast_nonneg (n*n)
  | inr e =>
    rw [e, isq, neg_mul, mul_neg, Int.neg_neg]
    exact Int.natCast_nonneg (n*n)

theorem positive_sum {a b : Int} (h : 0 ≤ a) (t : 0 ≤ b) : 0 ≤ a+b := add_bounds h t

end GFold.FixedCut

namespace GFold.FixedCut

open Grid
open Int (ofNat)

def plus (a b : Vec3 Int) : Vec3 Int := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def times (t : Int) (a : Vec3 Int) : Vec3 Int := ⟨t*a.x,t*a.y,t*a.z⟩

theorem swap_dot (a b : Vec3 Int) : idot a b = idot b a := by
  unfold idot
  rw [swap a.x, swap a.y, swap a.z]

theorem dot_plus (a b c : Vec3 Int) : idot a (plus b c) = idot a b + idot a c := by
  change a.x*(b.x+c.x) + a.y*(b.y+c.y) + a.z*(b.z+c.z) = _
  rw [distribute, distribute, distribute, add_four (a.x*b.x), add_four (a.x*b.x + _)]
  rfl

theorem plus_dot (a b c : Vec3 Int) : idot (plus a b) c = idot a c + idot b c := by
  rw [swap_dot, dot_plus, swap_dot c a, swap_dot c b]

theorem times_dot (a b : Vec3 Int) (t : Int) : idot (times t a) b = t * idot a b := by
  change t*a.x*b.x + t*a.y*b.y + t*a.z*b.z = _
  rw [group, group t a.y, group t a.z, ← distribute, ← distribute]
  rfl

theorem dot_times (a b : Vec3 Int) (t : Int) : idot a (times t b) = t * idot a b := by
  rw [swap_dot, times_dot, swap_dot]

theorem energy (a : Vec3 Int) : 0 ≤ idot a a :=
  positive_sum (positive_sum (square_nonnegative a.x) (square_nonnegative a.y))
    (square_nonnegative a.z)

theorem energy_sum (a b : Vec3 Int) :
    idot (plus a b) (plus a b) = idot a a + idot b b + (idot a b + idot a b) := by
  rw [plus_dot, dot_plus, dot_plus, swap_dot b a, commute (idot a b) (idot b b), add_four]

theorem energy_scale (a : Vec3 Int) (t : Int) :
    idot (times t a) (times t a) = isq t * idot a a := by
  rw [times_dot, dot_times, ← group]
  rfl

theorem cross_twice (u b : Vec3 Int) (σ p : Int) :
    idot (times p u) (times (-σ) b) + idot (times p u) (times (-σ) b) =
      -(σ*(2*p*idot b u)) := by
  rw [times_dot, dot_times, swap_dot, neg_mul, mul_neg, ← neg_sum]
  rw [Repair.double, ← group p, swap p σ, group σ, ← group 2, swap 2 σ, group σ, group 2]

theorem remove_difference {a b : Int} (h : 0 ≤ a-b) : b ≤ a := by
  change Int.NonNeg ((a-b)+0) at h
  rw [Int.add_zero] at h
  exact h

theorem support_product (a b σ : Int) :
    a * isq σ + isq σ * b = σ*((a+b)*σ) := by
  rw [swap a, ← distribute, isq, group, swap σ (a+b)]

/-- A division-free quadratic support inequality. The only estimate is
nonnegativity of the squared length of p u minus sigma b. -/
theorem support {u : Vec3 Int} {σ : Int} (h : 0 < σ) (cone : idot u u ≤ isq σ)
    (b : Vec3 Int) (p : Int) :
    2*p*idot b u ≤ (isq p + idot b b)*σ := by
  have e := energy (plus (times p u) (times (-σ) b))
  rw [energy_sum, energy_scale, energy_scale, cross_twice,
    show isq (-σ) = isq σ by rw [isq, neg_mul, mul_neg, Int.neg_neg]; rfl] at e
  have v := add_bounds (multiply cone (square_nonnegative p)) (refl (isq σ*idot b b))
  rw [support_product] at v
  exact remove_factor h (trans (remove_difference e) v)

end GFold.FixedCut

namespace GFold.FixedCut

open Grid
open Int (ofNat)

def total (c : CertPacket) (n : Nat) : Vec3 Int :=
  ⟨accum (fun k => (c.control k).u.x) n, accum (fun k => (c.control k).u.y) n,
    accum (fun k => (c.control k).u.z) n⟩

def centered (c : CertPacket) (n : Nat) : Vec3 Int :=
  ⟨moment (fun k => (c.control k).u.x) n, moment (fun k => (c.control k).u.y) n,
    moment (fun k => (c.control k).u.z) n⟩

def demand (p : FlightProblem) : Vec3 Int :=
  ⟨Int.tdiv (impulse p.v0.x 0) 5, Int.tdiv (impulse p.v0.y 0) 5,
    Int.tdiv (impulse p.v0.z p.gravity) 5⟩

def firstMoment (p : FlightProblem) : Vec3 Int :=
  ⟨Int.tdiv (offset p.r0.x p.v0.x) 25, Int.tdiv (offset p.r0.y p.v0.y) 25,
    Int.tdiv (offset p.r0.z p.v0.z) 25⟩

theorem row_target {r v g : Int} {u : Nat → Int} (e : Equations r v g u) :
    accum u 32 = Int.tdiv (impulse v g) 5 ∧ moment u 32 = Int.tdiv (offset r v) 25 := by
  rw [e.1, e.2]
  exact ⟨(recover_factor _ (d := 5) (by decide)).symm,
    (recover_factor _ (d := 25) (by decide)).symm⟩

theorem totals {c : CertPacket} (h : Checked c) :
    total c 32 = demand c.problem ∧ centered c 32 = firstMoment c.problem := by
  have t := (endpoint_equations c).mp ⟨h.finish.1, h.finish.2.1⟩
  have a := row_target t.1
  have b := row_target t.2.1
  have d := row_target t.2.2
  unfold total centered
  rw [a.1,b.1,d.1,a.2,b.2,d.2]
  exact ⟨rfl,rfl⟩

theorem dot_zero (x : Vec3 Int) : idot x ⟨0,0,0⟩ = 0 := by
  change x.x*0 + x.y*0 + x.z*0 = 0
  rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]
  rfl

theorem ledger (c : CertPacket) (n : Nat) : (state c n).dual = idot c.d (total c n) := by
  induction n with
  | zero => exact (dot_zero _).symm
  | succ n ih =>
    change (state c n).dual + idot c.d (c.control n).u =
      idot c.d (plus (total c n) (c.control n).u)
    rw [dot_plus, ih]

theorem fuel_nonnegative {c : CertPacket} (h : Checked c) {n : Nat} (hn : n ≤ 32) :
    0 ≤ (state c n).fuel := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact positive_sum (ih (Nat.le_of_succ_le hn)) (weak (h.interval n hn).1.2.1)

theorem minimum {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32) :
    c.problem.floor ≤ (c.control k).sigma := by
  have a := add_bounds (refl logScale) (fuel_nonnegative h (Nat.le_of_lt hk))
  rw [Int.add_zero] at a
  have t := trans (multiply a (weak h.start.2.1.2.2.1)) (h.interval k hk).2.1.2.1
  rw [swap _ logScale, swap _ logScale] at t
  exact remove_factor (c := logScale) (by decide) t

end GFold.FixedCut

namespace GFold.FixedCut

open Grid
open Int (ofNat)

def deficit (k : Nat) := 961 - isq (weight k)
def factor (p : Int) (b d : Vec3 Int) := isq p + idot b b + 961 * idot d d

theorem deficit_nonnegative {k : Nat} (hk : k < 32) : 0 ≤ deficit k := by
  have t : (weight k).natAbs ≤ 31 :=
    Repair.central_bound (a := 2*k) (b := 31) (c := 31)
      (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hk)) (Nat.le_add_right ..)
  have e : isq (weight k) ≤ 961 := by
    rw [Words.absSquare]
    exact (Words.naturalLE _ _).mp (Nat.mul_le_mul t t)
  change Int.NonNeg ((961 - isq (weight k))+0)
  rw [Int.add_zero]
  exact e

theorem factor_nonnegative (p : Int) (b d : Vec3 Int) : 0 ≤ factor p b d :=
  positive_sum (positive_sum (square_nonnegative p) (energy b))
    (product (by decide) (energy d))

theorem factor_identity {b d : Vec3 Int} (o : idot b d = 0) (p : Int) (k : Nat) :
    isq p + idot (plus b (times (weight k) d)) (plus b (times (weight k) d)) +
      deficit k * idot d d = factor p b d := by
  rw [energy_sum, dot_times b d, o, Int.mul_zero, Int.add_zero, Int.add_zero,
    energy_scale, ← associate, associate (isq p + _), ← expand, deficit,
    commute (isq (weight k)), sub_add]
  rfl

theorem step_bound {c : CertPacket} (h : Checked c) {b d : Vec3 Int}
    (o : idot b d = 0) (p : Int) {k : Nat} (hk : k < 32) :
    2*p*(idot b (c.control k).u + idot d (times (weight k) (c.control k).u)) +
      deficit k * (idot d d * c.problem.floor) ≤ factor p b d * (c.control k).sigma := by
  have t := (h.interval k hk).1
  have e := support t.2.1 t.2.2.2.1 (plus b (times (weight k) d)) p
  have z := multiply (minimum h hk) (product (deficit_nonnegative hk) (energy d))
  have a := add_bounds e z
  rw [← expand, factor_identity o, plus_dot, times_dot, ← dot_times,
    group (deficit k)] at a
  exact a

theorem interval_bound {c : CertPacket} (h : Checked c) {b d : Vec3 Int}
    (o : idot b d = 0) (p : Int) {n : Nat} (hn : n ≤ 32) :
    2*p*(idot b (total c n) + idot d (centered c n)) +
      accum deficit n * (idot d d * c.problem.floor) ≤ factor p b d * (state c n).fuel := by
  induction n with
  | zero =>
    change 2*p*(idot b ⟨0,0,0⟩ + idot d ⟨0,0,0⟩) +
      0 * (idot d d * c.problem.floor) ≤ factor p b d * 0
    rw [dot_zero, dot_zero, Int.add_zero, Int.mul_zero, Grid.zero_mul, Int.mul_zero,
      Int.add_zero]
    exact refl _
  | succ n ih =>
    have t := add_bounds (ih (Nat.le_of_succ_le hn)) (step_bound h o p hn)
    rw [add_four, ← distribute, add_four (idot b (total c n)), ← dot_plus, ← dot_plus,
      ← expand, ← distribute] at t
    exact t

/-- Only the minimum per-stage throttle and the cone are used to obtain this
moment bound. The remaining endpoint data enter through the two exact rows. -/
theorem moment_bound {c : CertPacket} (h : Checked c) {b d : Vec3 Int}
    (o : idot b d = 0) (p : Int) :
    2*p*(idot b (demand c.problem) + idot d (firstMoment c.problem)) +
      19840 * (idot d d * c.problem.floor) ≤ factor p b d * (state c 32).fuel := by
  have e := interval_bound h o p (Nat.le_refl 32)
  rw [(totals h).1, (totals h).2, show accum deficit 32 = 19840 from rfl] at e
  exact e

end GFold.FixedCut

namespace GFold.FixedCut

open Grid
open Int (ofNat)

theorem gap_limit {a b : Int} (h : 10000*(a-b) < b) : 10000*a ≤ 10001*b := by
  have t := add_bounds (weak h) (refl (10000*b))
  rw [← distribute, sub_add] at t
  rw [show 10001*b = (1+10000)*b from rfl, expand, Int.one_mul]
  exact t

theorem swap_factors (a b c : Int) : a*(b*c) = b*(a*c) := by
  rw [← group, swap a b, group]

theorem remove_scales {H S T D B : Int} (hp : 0 < H) (hs : 0 < S)
    (gap : 10000*(S*T) ≤ 10001*D) (dir : 2*H*D ≤ B*S) (cap : 10001*B ≤ 2*H*(10000*H)) :
    T ≤ H := by
  have h2 := positive_product (by decide : (0 : Int) < 2) hp
  have a := multiply gap (weak h2)
  rw [swap_factors (2*H) 10001] at a
  have m := multiply dir (by decide : (0 : Int) ≤ 10001)
  have b := trans a m
  rw [swap B S, swap_factors 10001 S] at b
  have t := trans b (multiply cap (weak hs))
  rw [swap_factors S (2*H), swap_factors S 10000] at t
  exact remove_factor hs (remove_factor (by decide : (0 : Int) < 10000) (remove_factor h2 t))

/-- A fixed direction under the prescribed relative tolerance gives an
upper bound on the total slack, solely from the required impulse. -/
theorem fixed_upper {c : CertPacket} (pass : checkFlightGateInt c = true)
    {H : Int} (hp : 0 < H)
    (cap : 10001*(isq H + idot (demand c.problem) (demand c.problem)) ≤ 2*H*(10000*H)) :
    (state c 32).fuel ≤ H := by
  have h := checks pass
  have z : Finish (state c 32) := certified (unpackAnd pass).2
  have t := support (by decide : (0 : Int) < scale) h.start.2.2.2.1 (demand c.problem) H
  rw [swap_dot (demand _), ← (totals h).1, ← ledger] at t
  have e := (totals h).1
  rw [e] at t
  exact remove_scales hp (by decide : (0 : Int) < scale) (gap_limit z.2.2.2.2) t cap

abbrev Obstruction (p : FlightProblem) (H a : Int) (b d : Vec3 Int) :=
  0 < H ∧ 10001*(isq H + idot (demand p) (demand p)) ≤ 2*H*(10000*H) ∧
  idot b d = 0 ∧ factor a b d * H <
    2*a*(idot b (demand p) + idot d (firstMoment p)) + 19840 * (idot d d * p.floor)

/-- The fixed-direction gap test is impossible whenever these four
integer inequalities hold. Feasibility itself is not excluded. -/
theorem fixed_exclusion {p : FlightProblem} {H a : Int} {b d : Vec3 Int}
    (cut : Obstruction p H a b d) (c : CertPacket) (same : c.problem = p) :
    checkFlightGateInt c ≠ true := by
  intro pass
  subst p
  have lo := moment_bound (checks pass) cut.2.2.1 a
  have hi := fixed_upper pass cut.1 cut.2.1
  exact no_reverse cut.2.2.2 (trans lo (multiply hi (factor_nonnegative _ _ _)))

end GFold.FixedCut

namespace GFold.FixedCut

open Grid
open Int (ofNat)

open Affine

def horizontal (y z : Int) : Vec3 Int := ⟨0,y,z⟩

abbrev Test (p : FlightProblem) (H y z : Int) :=
  Obstruction p H (4000000*H) (times 4000000 (demand p)) (times H (horizontal y z))

abbrev Separates (c : CertPacket) (e : Endpoints) :=
  checkAffineContinuous c e = true ∧
  ∀ x : CertPacket, x.problem = c.problem → checkFlightGateInt x ≠ true

/-- At either sign of 5 m/s the affine-direction packet passes. No packet
for the same physical data can pass with a fixed direction. -/
theorem five_separation :
    Separates fiveCert fiveEnds ∧ Separates (reflect fiveCert) (reflected fiveEnds) := by
  have a : Test fiveCert.problem 374240800 2337 25 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have b : Test (reflect fiveCert).problem 374240800 (-2337) 25 :=
    ⟨by decide, by decide, rfl, by decide⟩
  exact ⟨⟨fiveResults.2.2.1, fixed_exclusion a⟩,
    fiveResults.2.2.2.1, fixed_exclusion b⟩

/-- The same strict separation holds at either sign of 5.8 m/s. -/
theorem fast_separation :
    Separates fastCert fastEnds ∧ Separates (reflect fastCert) (reflected fastEnds) := by
  have a : Test fastCert.problem 374248200 2337 29 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have b : Test (reflect fastCert).problem 374248200 (-2337) 29 :=
    ⟨by decide, by decide, rfl, by decide⟩
  exact ⟨⟨fastResults.2.2.1, fixed_exclusion a⟩,
    fastResults.2.2.2.1, fixed_exclusion b⟩

end GFold.FixedCut

/-! ## Exact integer norm search on two-word inputs -/

namespace GFold.Words

/-- The cross product must be split before doubling to cover all 64-bit inputs. -/
def crossWord (x : UInt64) := high x * low x
def baseWord (x : UInt64) := low x * low x
def middleWord (x : UInt64) := high (baseWord x) + 2 * low (crossWord x)
def fullLow (x : UInt64) := upperHalf (low (middleWord x)) + low (baseWord x)
def fullHigh (x : UInt64) :=
  high x * high x + 2 * high (crossWord x) + high (middleWord x)

theorem highDigit (x : UInt64) : (high x).toNat < radix :=
  highBound (t := radix) x.toNat_lt

theorem crossValue (x : UInt64) :
    (crossWord x).toNat = (high x).toNat * (low x).toNat :=
  mulExact _ _ (mulBelow (highDigit x) (lowBound x))

theorem doubleDigit {x : UInt64} (h : x.toNat < radix) :
    ((2 : UInt64)*x).toNat = 2*x.toNat :=
  mulExact _ _ (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) (by decide))

theorem middleValue (x : UInt64) :
    (middleWord x).toNat = (high (baseWord x)).toNat + 2 * (low (crossWord x)).toNat := by
  have t := doubleDigit (lowBound (crossWord x))
  have b := Nat.add_le_add (Nat.le_of_lt (highDigit (baseWord x)))
    (Nat.mul_le_mul_left 2 (Nat.le_of_lt (lowBound (crossWord x))))
  unfold middleWord
  rw [addExact _ _ (by rw [t]; exact Nat.lt_of_le_of_lt b (by decide)), t]

/-- The two summands occupy disjoint 32-bit blocks. -/
theorem fullLowValue (x : UInt64) : (fullLow x).toNat =
    (low (baseWord x)).toNat + radix * (low (middleWord x)).toNat := by
  have t : (upperHalf (low (middleWord x))).toNat = radix * (low (middleWord x)).toNat :=
    mulExact _ _ (Nat.mul_lt_mul_of_pos_left (lowBound _) (by decide : 0 < radix))
  have v := packUnder (lowBound (baseWord x)) (lowBound (middleWord x))
  unfold fullLow
  rw [addExact _ _ (by rw [t, Nat.add_comm]; exact v), t, Nat.add_comm]

def topDigits (x : UInt64) :=
  (high x).toNat * (high x).toNat +
  2 * (high (crossWord x)).toNat + (high (middleWord x)).toNat

theorem fullHighValue {x : UInt64} (h : topDigits x < width) :
    (fullHigh x).toNat = topDigits x := by
  have a : (high x * high x).toNat = (high x).toNat * (high x).toNat :=
    mulExact _ _ (mulBelow (highDigit x) (highDigit x))
  have t := doubleDigit (highDigit (crossWord x))
  unfold fullHigh
  rw [addHi _ _ _ (by rw [a, t]; exact h), a, t]
  rfl

end GFold.Words

namespace GFold.Words

theorem collect_middle (q m h a r : Nat) :
    q+r*m+r*r*(a+h) = q+r*(m+r*h)+r*r*a := by
  rw [Nat.mul_add (r*r), Nat.add_comm (r*r*a), ← Nat.add_assoc,
    Nat.add_assoc q (r*m), regroup r r h, ← Nat.mul_add]

theorem spread_cross (q u v p a r : Nat) :
    q+r*(u+2*v)+r*r*(a+2*p) = (q+r*u)+r*r*a+r*(2*(v+r*p)) := by
  rw [Nat.mul_add r, Nat.mul_add (r*r), ← Nat.add_assoc q,
    Nat.add_assoc (q+r*u), Nat.add_left_comm (r*(2*v)), ← Nat.add_assoc,
    regroup r r (2*p), ← Nat.mul_add r (2*v), ← regroup r 2, Nat.mul_comm r 2,
    regroup 2 r, ← Nat.mul_add 2]

theorem full_identity (x : UInt64) :
    (fullLow x).toNat + width * topDigits x = x.toNat*x.toNat := by
  rw [fullLowValue]
  unfold topDigits
  change _ + radix * radix * _ = _
  rw [collect_middle, splitWord, middleValue, spread_cross, splitWord, splitWord, crossValue,
    ← regroup 2]
  change (low x*low x).toNat + _ + _ = _
  rw [lowSquared, binomial, splitWord]

theorem topDigitsFit (x : UInt64) : topDigits x < width := by
  have t := mulBelow x.toNat_lt x.toNat_lt
  rw [← full_identity] at t
  apply Nat.lt_of_not_ge
  intro b
  exact Nat.not_le_of_gt t (Nat.le_trans (Nat.mul_le_mul_left width b) (Nat.le_add_left _ _))

/-- Exact two-limb square of an unrestricted unsigned machine word. -/
theorem full_square (x : UInt64) :
    unpack (fullHigh x) (fullLow x) = x.toNat*x.toNat := by
  unfold unpack
  rw [fullHighValue (topDigitsFit x), full_identity]

end GFold.Words

namespace GFold.Words

/-- The selected prefix has zero low digits and a full block of candidates
fits below the exclusive upper bound. -/
abbrev BitPrefix (x : UInt64) (n L : Nat) :=
  x.toNat + 2^n ≤ L ∧ ∃ p, x.toNat = 2^n * p

theorem shiftValue (m k : Nat) : m <<< k = m * 2^k := by
  induction k generalizing m with
  | zero => rw [Nat.shiftLeft_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
    rw [Nat.shiftLeft_succ, ih, Nat.pow_succ, Nat.mul_comm 2, regroup]

/-- At each step the addend is disjoint from the prefix. This is the
arithmetic form of setting bit k in a word whose low k+1 bits are clear. -/
def trial (x : UInt64) (k : Nat) : UInt64 := x + ((1 : Nat) <<< k).toUInt64

theorem probe_value {x : UInt64} {k L : Nat} (h : BitPrefix x (k+1) L) (hl : L ≤ width) :
    (trial x k).toNat = x.toNat + 2^k := by
  have t := Nat.le_trans h.1 hl
  rw [Bounded.double_power, ← Nat.add_assoc] at t
  have bound : x.toNat+2^k < width :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos k)) t
  have e : (((1 : Nat) <<< k).toUInt64).toNat = 2^k := by
    change ((1 : Nat) <<< k) % width = 2^k
    rw [shiftValue, Nat.one_mul]
    exact short (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound)
  unfold trial
  rw [addExact _ _ (by rw [e]; exact bound), e]

theorem prefix_next {x : UInt64} {k L : Nat} (h : BitPrefix x (k+1) L) (hl : L ≤ width) :
    BitPrefix x k L ∧ BitPrefix (trial x k) k L := by
  have t := h.1
  rw [Bounded.double_power, ← Nat.add_assoc] at t
  obtain ⟨p,e⟩ := h.2
  rw [Nat.pow_succ, regroup] at e
  refine ⟨⟨Nat.le_trans (Nat.le_add_right _ _) t, 2*p, e⟩, ?_⟩
  unfold BitPrefix
  rw [probe_value h hl]
  exact ⟨t, 2*p+1, by rw [e, Nat.mul_succ]⟩

theorem split_digits {d a p : Nat} (ha : a < d) :
    (a+d*p)%d = a ∧ (a+d*p)/d = p := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have f := Project.floor_bounds hd (a+d*p)
  have e : (a+d*p)/d = p := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro b
      have t := Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (d*p))
        (show d+d*p ≤ d*((a+d*p)/d) from by
          rw [Nat.add_comm, ← Nat.mul_succ]
          exact Nat.mul_le_mul_left d b)
      exact Nat.not_le_of_gt t f.1
    · apply Nat.le_of_not_gt
      intro b
      exact Nat.not_le_of_gt f.2 (Nat.le_trans (Nat.mul_le_mul_left d b) (Nat.le_add_left _ _))
  have g := splitNat (a+d*p) d hd
  rw [e] at g
  exact ⟨Bounded.cancelEq g, e⟩

/-- Setting the trial bit changes no higher digit and leaves every lower
digit zero. This also certifies that the word addition cannot wrap. -/
theorem trial_bit {x : UInt64} {k L : Nat} (h : BitPrefix x (k+1) L) (hl : L ≤ width) :
    x.toNat % 2^(k+1) = 0 ∧ (trial x k).toNat % 2^(k+1) = 2^k ∧
    (trial x k).toNat / 2^(k+1) = x.toNat / 2^(k+1) := by
  obtain ⟨p,e⟩ := h.2
  have m := split_digits (p := p) (a := 0) (Nat.two_pow_pos (k+1))
  rw [Nat.zero_add] at m
  have z : 2^k < (2^(k+1) : Nat) := by
    rw [Bounded.double_power]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos k)
  have v := split_digits (p := p) z
  rw [probe_value h hl, e, Nat.add_comm (_ * p)]
  exact ⟨m.1, v.1, v.2.trans m.2.symm⟩

end GFold.Words

namespace GFold.Words

abbrev SquareTest (accept : UInt64 → Bool) (x L : Nat) :=
  ∀ y : UInt64, y.toNat < L → (accept y = true ↔ y.toNat*y.toNat ≤ x)

def smallTest (a y : UInt64) := decide (y*y ≤ a)
def largeTest (hi lo y : UInt64) := wideLE (fullHigh y) hi (fullLow y) lo

theorem smallTest_exact (a : UInt64) : SquareTest (smallTest a) a.toNat radix := by
  intro y h
  have t := UInt64.le_iff_toNat_le (a := y*y) (b := a)
  rw [mulExact y y (mulBelow h h)] at t
  exact ⟨fun e => t.mp (of_decide_eq_true e), fun e => decide_eq_true (t.mpr e)⟩

theorem largeTest_exact (hi lo : UInt64) : SquareTest (largeTest hi lo) (unpack hi lo) width := by
  intro y _
  have t := compareWords (fullHigh y) hi (fullLow y) lo
  rw [full_square] at t
  exact t

abbrev FloorCell (x r : Nat) := r*r ≤ x ∧ x < (r+1)*(r+1)

/-- Consume candidate bits in descending order. One square test is made
per digit. The two branches use 32 and 64 digits respectively. -/
def rootLoop (accept : UInt64 → Bool) : Nat → UInt64 → UInt64
  | 0 => fun r => r
  | k+1 => fun r =>
    let t := trial r k
    rootLoop accept k (cond (accept t) t r)

theorem loop_exact {accept : UInt64 → Bool} {x L : Nat} (test : SquareTest accept x L)
    (bound : L ≤ width) {n : Nat} {r : UInt64} (h : BitPrefix r n L)
    (lo : r.toNat*r.toNat ≤ x) (hi : x < (r.toNat + 2^n)*(r.toNat + 2^n)) :
    FloorCell x (rootLoop accept n r).toNat := by
  induction n generalizing r with
  | zero => exact ⟨lo, hi⟩
  | succ k ih =>
    have u := prefix_next h bound
    have d := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos k)) u.2.1
    have v := test (trial r k) d
    change FloorCell x (rootLoop accept k (cond (accept (trial r k)) (trial r k) r)).toNat
    cases e : accept (trial r k) with
    | true =>
      apply ih u.2 (v.mp e)
      rw [probe_value h bound, Nat.add_assoc, ← Bounded.double_power]
      exact hi
    | false =>
      apply ih u.1 lo
      rw [← probe_value h bound]
      exact Nat.lt_of_not_ge (fun t => by have f := v.mpr t; rw [e] at f; cases f)

theorem start_loop {accept : UInt64 → Bool} {x n : Nat} (test : SquareTest accept x (2^n))
    (bound : 2^n ≤ width) (limit : x < 2^n * 2^n) :
    FloorCell x (rootLoop accept n 0).toNat := by
  have h : BitPrefix 0 n (2^n) := by
    change 0+2^n ≤ 2^n ∧ ∃ p, 0 = 2^n*p
    rw [Nat.zero_add]
    exact ⟨Nat.le_refl _, 0, rfl⟩
  apply loop_exact test bound h (Nat.zero_le _)
  change x < (0+2^n)*(0+2^n)
  rw [Nat.zero_add]
  exact limit

theorem unpackBound (hi lo : UInt64) : unpack hi lo < width*width := by
  have t := Nat.add_lt_add_right lo.toNat_lt (width * hi.toNat)
  change lo.toNat + width*hi.toNat < width + width*hi.toNat at t
  rw [Nat.add_comm width, ← Nat.mul_succ] at t
  exact Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left width hi.toNat_lt)

def isqrt (hi lo : UInt64) : UInt64 :=
  if hi = 0 then rootLoop (smallTest lo) 32 0
  else rootLoop (largeTest hi lo) 64 0

/-- All two-word inputs, including zero and the largest 128-bit integer. -/
theorem isqrt_exact (hi lo : UInt64) : FloorCell (unpack hi lo) (isqrt hi lo).toNat := by
  unfold isqrt
  split
  · next e =>
    subst hi
    exact start_loop (n := 32) (smallTest_exact lo) (by decide) lo.toNat_lt
  · exact start_loop (n := 64) (largeTest_exact hi lo) (Nat.le_refl _) (unpackBound hi lo)

end GFold.Words

/-! ## Canonical signed integer records in network byte order -/

namespace GFold

namespace Wire

open Words

abbrev limit : Nat := 9223372036854775807
abbrev top : Nat := 18446744073709551615

def fits : Int → Prop
  | .ofNat n => n ≤ limit
  | .negSucc n => n ≤ limit

/-- Two's complement, expressed without signed overflow or a negative cast. -/
def unsigned : Int → Nat
  | .ofNat n => n
  | .negSucc n => top-n

def signed (n : Nat) : Int :=
  if n ≤ limit then .ofNat n else .negSucc (top-n)

theorem flip {n : Nat} (h : n ≤ top) : top-(top-n) = n :=
  Bounded.cancelEq ((Bounded.restore (Nat.sub_le top n)).trans (restore h).symm)

theorem upper {n : Nat} (h : n ≤ limit) : ¬ top-n ≤ limit := by
  intro u
  have t := Bounded.le_sum u
  have e := Nat.le_trans t (Nat.add_le_add (Nat.le_refl limit) h)
  exact (by decide : ¬ top ≤ limit + limit) e

theorem lower {n : Nat} (h : ¬ n ≤ limit) : top-n ≤ limit :=
  Bounded.sub_le (Nat.le_trans (show top ≤ limit+(limit+1) from by decide)
    (Nat.add_le_add_left (Nat.lt_of_not_ge h) limit))

theorem signed_encoding {z : Int} (h : fits z) :
    unsigned z < width ∧ signed (unsigned z) = z := by
  cases z with
  | ofNat n =>
    have u : n ≤ limit := h
    refine ⟨Nat.lt_of_le_of_lt u (by decide),?_⟩
    change signed n = _
    unfold signed
    split
    · rfl
    · contradiction
  | negSucc n =>
    have u : n ≤ limit := h
    refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le top n) (by decide),?_⟩
    change signed (top-n) = _
    unfold signed
    split
    · next a => exact False.elim (upper u a)
    · rw [flip (Nat.le_trans u (by decide))]

theorem signed_decoding {n : Nat} (h : n < width) :
    fits (signed n) ∧ unsigned (signed n) = n := by
  unfold signed
  split
  · next a => exact ⟨a,rfl⟩
  · next a => exact ⟨lower a,flip (Nat.le_of_lt_succ h)⟩

end Wire

end GFold

namespace GFold

namespace Wire

open Words

def putByte (x : UInt64) : UInt8 := x.toUInt8

def getByte (x : UInt64) (b : UInt8) : UInt64 :=
  x * 256 + b.toUInt64

theorem byte_out (x : UInt64) : (putByte x).toNat = x.toNat % 256 := rfl

theorem word_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y := by
  rcases x with ⟨⟨⟨a,p⟩⟩⟩
  rcases y with ⟨⟨⟨b,q⟩⟩⟩
  change a = b at h
  subst b
  rfl

theorem byte_eq {x y : UInt8} (h : x.toNat = y.toNat) : x = y := by
  rcases x with ⟨⟨⟨a,p⟩⟩⟩
  rcases y with ⟨⟨⟨b,q⟩⟩⟩
  change a = b at h
  subst b
  rfl

theorem get_exact {x : UInt64} {b : UInt8}
    (h : b.toNat + 256*x.toNat < width) :
    (getByte x b).toNat = b.toNat + 256*x.toNat := by
  have t := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [Nat.mul_comm] at t
  unfold getByte
  have l : (x * 256).toNat = x.toNat * 256 := mulExact x 256 t
  have e : (x * 256).toNat + b.toUInt64.toNat = b.toNat + 256*x.toNat := by
    rw [l,Nat.add_comm,Nat.mul_comm]
    rfl
  exact (addExact _ _ (Nat.lt_of_le_of_lt (Nat.le_of_eq e) h)).trans e

theorem digit_in {n : Nat} (h : n < width) :
    getByte (n/256).toUInt64 (putByte n.toUInt64) = n.toUInt64 := by
  have t : n.toUInt64.toNat = n := short h
  have u : (n/256).toUInt64.toNat = n/256 :=
    short (quotientBound (m := width) (by decide)
      (Nat.lt_of_lt_of_le h (by decide)))
  have e : (putByte n.toUInt64).toNat + 256*(n/256).toUInt64.toNat = n := by
    rw [byte_out,t,u,splitNat _ _ (by decide)]
  apply word_eq
  exact (get_exact (Nat.lt_of_le_of_lt (Nat.le_of_eq e) h)).trans (e.trans t.symm)

end Wire

end GFold

namespace GFold

namespace Wire

open Words

abbrev Bytes := List UInt8

def span : Nat → Nat
  | 0 => 1
  | k+1 => 256 * span k

def write : Nat → Nat → Bytes → Bytes
  | 0, _, rest => rest
  | k+1, n, rest => write k (n/256) (putByte n.toUInt64 :: rest)

def read : Nat → UInt64 → Bytes → UInt64 × Bytes
  | 0, q, bs => (q,bs)
  | _+1, q, [] => (q,[])
  | k+1, q, b :: bs => read k (getByte q b) bs

theorem span_bound {k : Nat} (h : k ≤ 8) : span k ≤ width := by
  have t : ∀ i j, i ≤ j → span i ≤ span j := by
    intro i j e
    induction e with
    | refl => exact Nat.le_refl _
    | step e ih =>
      apply Nat.le_trans ih
      rw [span]
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul_right _ (by decide : 1 ≤ 256))
  exact t k 8 h

theorem read_next : ∀ j (a : UInt64) z, read (j+1) a z =
    match read j a z with
    | (w,[]) => (w,[])
    | (w,b::r) => (getByte w b,r) := by
  intro j
  induction j with
  | zero => intro a z; cases z <;> rfl
  | succ j ih =>
    intro a z
    cases z with
    | nil => rfl
    | cons b r => exact ih _ _

theorem octets {k n : Nat} (h : n < span k) (s : k ≤ 8) (bs : Bytes) :
    read k 0 (write k n bs) = (n.toUInt64,bs) := by
  induction k generalizing n bs with
  | zero =>
    have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst n
    rfl
  | succ k ih =>
    rw [write]
    have q := quotientBound (b := 256) (m := span k) (x := n) (by decide) h
    have v := ih q (Nat.le_of_succ_le s) (putByte n.toUInt64 :: bs)
    rw [read_next,v]
    change (getByte _ (putByte n.toUInt64),bs) = _
    rw [digit_in (Nat.lt_of_lt_of_le h (span_bound s))]

def emit (v : Int) (bs : Bytes) := write 8 (unsigned v) bs

def parse (bs : Bytes) : Int × Bytes :=
  let t := read 8 0 bs
  (signed t.1.toNat,t.2)

theorem read_after_write {v : Int} (h : fits v) (bs : Bytes) :
    parse (emit v bs) = (v,bs) := by
  have t := signed_encoding h
  have a : (unsigned v).toUInt64.toNat = unsigned v := short t.1
  unfold parse emit
  rw [octets (k := 8) t.1 (Nat.le_refl 8) bs]
  change (signed (unsigned v).toUInt64.toNat,bs) = _
  rw [a,t.2]

end Wire

end GFold

namespace GFold

namespace Wire

open Words

theorem one_more {x k : Nat} (h : x < span k) (b : UInt8) :
    b.toNat + 256*x < span (k+1) := by
  have t := Nat.add_lt_add_right b.toNat_lt (256*x)
  change b.toNat + 256*x < 256 + 256*x at t
  rw [Nat.add_comm 256,← Nat.mul_succ] at t
  exact Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left 256 h)

theorem inverse {n : Nat} {b : UInt8} {x : UInt64}
    (h : n = b.toNat + 256*x.toNat) :
    n/256 = x.toNat ∧ n%256 = b.toNat := by
  have t : n < 256*(x.toNat+1) := by
    rw [h,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_lt_add_left b.toNat_lt _
  have g : n/256 = x.toNat := by
    apply Nat.le_antisymm (Nat.le_of_lt_succ (quotientBound (by decide) t))
    apply Nat.le_of_not_gt
    intro u
    have d := Nat.add_lt_add_right (Nat.mod_lt n (by decide : 0 < 256)) (256*(n/256))
    rw [splitNat _ _ (by decide),Nat.add_comm 256,← Nat.mul_succ] at d
    have e : 256*x.toNat ≤ n := by rw [h]; exact Nat.le_add_left _ _
    exact Nat.not_le_of_gt d (Nat.le_trans (Nat.mul_le_mul_left 256 u) e)
  have f := (splitNat n 256 (by decide)).trans h
  rw [g] at f
  exact ⟨g,Bounded.cancelEq f⟩

theorem extract {x : UInt64} {b : UInt8}
    (h : b.toNat + 256*x.toNat < width) :
    let n := (getByte x b).toNat
    n/256 = x.toNat ∧ putByte n.toUInt64 = b := by
  have t := inverse (get_exact h)
  have u : (getByte x b).toNat.toUInt64.toNat = (getByte x b).toNat :=
    short (getByte x b).toNat_lt
  exact ⟨t.1,byte_eq ((byte_out _).trans ((congrArg (· % 256) u).trans t.2))⟩

end Wire

end GFold

namespace GFold

namespace Wire

open Words

theorem roundtrip {k : Nat} {xs : Bytes} (s : k ≤ 8) (l : k ≤ xs.length) :
    let p := read k 0 xs
    p.1.toNat < span k ∧ write k p.1.toNat p.2 = xs ∧ p.2.length+k = xs.length := by
  induction k with
  | zero => exact ⟨Nat.lt_succ_self 0,rfl,rfl⟩
  | succ k ih =>
    have t := ih (Nat.le_of_succ_le s) (Nat.le_of_succ_le l)
    rw [read_next]
    generalize e : read k 0 xs = p at t ⊢
    obtain ⟨x,ys⟩ := p
    have d : ys.length+k = xs.length := t.2.2
    cases ys with
    | nil =>
      change 0+k = xs.length at d
      rw [Nat.zero_add] at d
      rw [← d] at l
      exact False.elim (Nat.not_succ_le_self _ l)
    | cons b r =>
      have f := one_more (x := x.toNat) t.1 b
      have g := Nat.lt_of_lt_of_le f (span_bound s)
      have a : (getByte x b).toNat < span (k+1) := by
        rw [get_exact g]
        exact f
      have v := extract g
      refine ⟨a,?_,?_⟩
      · change write (k+1) (getByte x b).toNat r = xs
        rw [write,v.1,v.2]
        exact t.2.1
      · change r.length+(k+1) = xs.length
        change r.length+1+k = _ at d
        rw [Nat.succ_add] at d
        exact d

/-- All eight-byte prefixes are canonical, including the representation
of the most negative signed word. The suffix is untouched. -/
theorem write_after_read {xs : Bytes} (l : 8 ≤ xs.length) :
    fits (parse xs).1 ∧ emit (parse xs).1 (parse xs).2 = xs ∧
    (parse xs).2.length+8 = xs.length := by
  have t := roundtrip (Nat.le_refl 8) l
  have a := signed_decoding (n := (read 8 0 xs).1.toNat) t.1
  refine ⟨a.1,?_,t.2.2⟩
  change write 8 (unsigned (signed (read 8 0 xs).1.toNat)) _ = xs
  rw [a.2]
  exact t.2.1

end Wire

end GFold

namespace GFold

namespace Wire

open Words

abbrev Fields := Nat → Int

def dropOne (f : Fields) : Fields := fun i => f (i+1)

def pack : Nat → Fields → Bytes
  | 0, _ => []
  | k+1, f => emit (f 0) (pack k (dropOne f))

def wordAt (xs : Bytes) : Nat → UInt64
  | 0 => (read 8 0 xs).1
  | k+1 => wordAt (read 8 0 xs).2 k

def load (bs : Bytes) : Fields := fun i => signed (wordAt bs i).toNat

def Sized (n : Nat) (f : Fields) : Prop := ∀ i, i < n → fits (f i)

theorem load_pack {n : Nat} {f : Fields} (h : Sized n f) :
    ∀ i, i < n → load (pack n f) i = f i := by
  induction n generalizing f with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have t := read_after_write (h 0 (Nat.zero_lt_succ n)) (pack n (dropOne f))
    intro i hi
    cases i with
    | zero =>
      change (parse (emit (f 0) _)).1 = _
      rw [t]
    | succ i =>
      change load (parse (emit (f 0) _)).2 i = _
      rw [t]
      exact ih (f := dropOne f) (fun j hj => h (j+1) (Nat.succ_lt_succ hj))
        i (Nat.le_of_succ_le_succ hi)

end Wire

end GFold

namespace GFold

namespace Wire

open Words

theorem congruent (n : Nat) (f g : Fields) (h : ∀ i, i < n → f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (Nat.zero_lt_succ n),
      ih (dropOne f) (dropOne g) (fun i a => h (i+1) (Nat.succ_lt_succ a))]

/-- Every string of exactly eight bytes per field is the canonical
encoding of the fields obtained by reading it. -/
theorem pack_load {n : Nat} {xs : Bytes} (h : xs.length = 8*n) :
    Sized n (load xs) ∧ pack n (load xs) = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨fun i a => False.elim (Nat.not_lt_zero i a),rfl⟩
    | cons b r => cases h
  | succ n ih =>
    rw [Nat.mul_succ] at h
    have d := write_after_read (xs := xs) (by rw [h]; exact Nat.le_add_left _ _)
    have t := ih (xs := (parse xs).2) (Bounded.cancelEq (d.2.2.trans h))
    constructor
    · intro i a
      cases i with
      | zero => exact d.1
      | succ i => exact t.1 i (Nat.le_of_succ_le_succ a)
    · rw [pack,congruent n (dropOne (load xs)) (load (parse xs).2) (fun _ _ => rfl),t.2]
      exact d.2.1

theorem byte_equality {n : Nat} {a b : Bytes} (ha : a.length = 8*n) (hb : b.length = 8*n) :
    a = b ↔ ∀ i, i < n → load a i = load b i :=
  ⟨fun e _ _ => by rw [e],fun h => (pack_load ha).2.symm.trans
    ((congruent n _ _ h).trans (pack_load hb).2)⟩

end Wire

end GFold

namespace GFold

namespace Wire

open Words

def triple (f : Fields) (i : Nat) : Vec3 Int := ⟨f i, f (i+1), f (i+2)⟩

def problem (f : Fields) : FlightProblem :=
  ⟨triple f 0,triple f 3,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14⟩

def pulse (f : Fields) (k : Nat) : Pulse := ⟨triple f (15+3*k),f (111+k)⟩

def decode (bs : Bytes) : CertPacket :=
  let f := load bs
  ⟨problem f,pulse f,triple f 143⟩

def ends (bs : Bytes) : Affine.Endpoints :=
  ⟨triple (load bs) 146,triple (load bs) 149⟩

def Before (f g : Fields) (n : Nat) := ∀ i, i < n → f i = g i

variable {f g : Fields} {n : Nat}

theorem extend (a : Before f g n) (b : f n = g n) : Before f g (n+1) := by
  intro i hi
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
  | inl t => exact a i t
  | inr e => subst i; exact b

theorem extend3 (a : Before f g n) (b : triple f n = triple g n) : Before f g (n+3) :=
  extend (extend (extend a (congrArg Vec3.x b)) (congrArg Vec3.y b)) (congrArg Vec3.z b)

theorem initial_prefix (h : problem f = problem g) : Before f g 15 :=
  let t : Before f g 0 := fun i a => False.elim (Nat.not_lt_zero i a)
  let a := extend3 (extend3 t (congrArg FlightProblem.r0 h)) (congrArg FlightProblem.v0 h)
  let b := extend (extend a (congrArg FlightProblem.z0 h)) (congrArg FlightProblem.dry h)
  let c := extend (extend b (congrArg FlightProblem.gravity h)) (congrArg FlightProblem.floor h)
  let d := extend (extend c (congrArg FlightProblem.ceiling h)) (congrArg FlightProblem.glideP h)
  let e := extend (extend d (congrArg FlightProblem.glideQ h)) (congrArg FlightProblem.tiltP h)
  extend e (congrArg FlightProblem.tiltQ h)

theorem prefix_initial (h : Before f g 15) : problem f = problem g := by
  unfold problem triple
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
    h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),
    h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide)]

end Wire

end GFold

namespace GFold

namespace Wire

open Words

variable {packet y : Bytes}

theorem certificate_words (h : Vote.Same (decode packet) (decode y)) : Before (load packet) (load y) 146 := by
  let f := load packet
  let g := load y
  have accel : ∀ k, k ≤ 32 → Before f g (15+3*k) := by
    intro k hk
    induction k with
    | zero => exact initial_prefix h.1
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact extend3 (ih (Nat.le_of_succ_le hk)) (congrArg Pulse.u (h.2.2 k hk))
  have burn : ∀ k, k ≤ 32 → Before f g (111+k) := by
    intro k hk
    induction k with
    | zero => exact accel 32 (Nat.le_refl _)
    | succ k ih =>
      exact extend (ih (Nat.le_of_succ_le hk)) (congrArg Pulse.sigma (h.2.2 k hk))
  exact extend3 (burn 32 (Nat.le_refl _)) h.2.1

/-- Two well-sized base records match exactly when all problem and
certificate fields match, including all 32 rounded magnitudes. -/
theorem same_record (a : packet.length = 1168) (b : y.length = 1168) :
    packet = y ↔ Vote.Same (decode packet) (decode y) :=
  ⟨fun h => by subst y; exact ⟨rfl,rfl,fun _ _ => rfl⟩,
    fun h => (byte_equality (n := 146) a b).mpr (certificate_words h)⟩

theorem endpoint_words {f g : Fields} (h : Before f g 146)
    (t : Affine.Endpoints.mk (triple f 146) (triple f 149) =
      Affine.Endpoints.mk (triple g 146) (triple g 149)) :
    Before f g 152 :=
  extend3 (extend3 h (congrArg Affine.Endpoints.left t)) (congrArg Affine.Endpoints.right t)

theorem same_affine_record (a : packet.length = 1216) (b : y.length = 1216) :
    packet = y ↔ Vote.Same (decode packet) (decode y) ∧ ends packet = ends y := by
  constructor
  · intro h
    subst y
    exact ⟨⟨rfl,rfl,fun _ _ => rfl⟩,rfl⟩
  · intro t
    have v := endpoint_words (certificate_words t.1) t.2
    exact (byte_equality (n := 152) a b).mpr v

end Wire

end GFold

namespace GFold

namespace Wire

open Words

def takeBytes : Nat → Bytes → Bytes
  | 0, _ => []
  | _+1, [] => []
  | k+1, b::bs => b :: takeBytes k bs

theorem take_write (k n m : Nat) (bs : Bytes) :
    takeBytes (m+k) (write k n bs) = write k n (takeBytes m bs) := by
  induction k generalizing n m bs with
  | zero => rfl
  | succ k ih =>
    rw [write,write,Nat.add_succ,← Nat.succ_add,ih]
    rfl

theorem prefix_pack {n : Nat} {xs : Bytes} (h : 8*n ≤ xs.length) :
    takeBytes (8*n) xs = pack n (load xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    have d := write_after_read (xs := xs) (Nat.le_trans (Nat.le_add_left _ _) h)
    have t := ih (xs := (parse xs).2) (Bounded.cancelLE
      (Nat.le_trans h (Nat.le_of_eq d.2.2.symm)))
    have e := congrArg (takeBytes (8*n+8)) d.2.1
    unfold emit at e
    rw [take_write,t] at e
    rw [pack,congruent n (dropOne (load xs)) (load (parse xs).2) (fun _ _ => rfl)]
    exact e.symm

/-- The first fifteen words must encode the trusted common input,
even when all three lanes agree on the wrong problem. -/
theorem problem_match {p payload : Bytes} (a : p.length = 120) (b : 120 ≤ payload.length) :
    takeBytes 120 payload = p ↔ (decode payload).problem = problem (load p) := by
  have t := prefix_pack (n := 15) b
  have u := pack_load (n := 15) a
  have fitsAt : ∀ i, i < 15 → fits (load payload i) := by
    intro i hi
    have f : ∀ z : Bytes, ∀ j, fits (load z j) := by
      intro z j
      induction j generalizing z with
      | zero => exact (signed_decoding (read 8 0 z).1.toNat_lt).1
      | succ j ih => exact ih (parse z).2
    exact f payload i
  constructor
  · intro e
    have s : Sized 15 (load payload) := fitsAt
    apply prefix_initial
    intro i hi
    rw [← load_pack s i hi,← t,e]
  · intro e
    exact t.trans ((congruent 15 _ _ (initial_prefix e)).trans u.2)

end Wire

end GFold

/-! ## Integrity and rechecking after a single faulty lane -/

namespace GFold

namespace Wire

open Words

def agreeByte (a b : UInt8) (rest : Bool) : Bool :=
  if a = b then rest else false

def compareBytes : Bytes → Bytes → Bool
  | [], t => match t with
    | [] => true
    | _::_ => false
  | b::r, t => match t with
    | [] => false
    | c::s => agreeByte b c (compareBytes r s)

theorem identical (x y : Bytes) : compareBytes x y = true ↔ x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons b r => exact ⟨fun e => (by cases e),fun e => by cases e⟩
  | cons b r ih =>
    cases y with
    | nil => exact ⟨fun e => (by cases e),fun e => by cases e⟩
    | cons c s =>
      change agreeByte b c (compareBytes r s) = true ↔ _
      unfold agreeByte
      split
      · next h =>
        subst c
        exact ⟨fun g => congrArg (b :: ·) ((ih s).mp g),
          fun g => (ih s).mpr (by cases g; rfl)⟩
      · next h => exact ⟨fun g => (by cases g),fun e => False.elim (h (by cases e; rfl))⟩

abbrev Ready (p : Bytes) (n : Nat) (x : Bytes) :=
  x.length = n ∧ takeBytes 120 x = p

def pair (p : Bytes) (n : Nat) (x y : Bytes) : Bool :=
  if x.length = n then compareBytes (takeBytes 120 x) p && compareBytes x y else false

theorem pair_iff {p x y : Bytes} {n : Nat} :
    pair p n x y = true ↔ Ready p n x ∧ x = y := by
  unfold pair
  split
  · next a =>
    exact ⟨fun v => ⟨⟨a,(identical _ _).mp (unpackAnd v).1⟩,
      (identical _ _).mp (unpackAnd v).2⟩,
      fun v => andT ((identical _ _).mpr v.1.2) ((identical _ _).mpr v.2)⟩
  · next a => exact ⟨fun e => (by cases e),fun v => False.elim (a v.1.1)⟩

end Wire

end GFold

namespace GFold

namespace Wire

open Words

/-- No lane is released without a successful independent recheck. -/
def releaseLane (i : UInt32) (ok : Bool) : UInt32 := if ok then i else 3

def choose (p : Bytes) (n : Nat) (x y z : Bytes) : UInt32 :=
  Vote.pick (pair p n x y) (pair p n x z) (pair p n y z)

def record (lane : UInt32) (x y : Bytes) : Bytes :=
  if lane = 0 then x else y

def vote (p : Bytes) (n : Nat) (gate : Bytes → Bool) (x y z : Bytes) : UInt32 :=
  let i := choose p n x y z
  if i = 3 then 3 else releaseLane i (gate (record i x y))

abbrev Chosen (i : UInt32) (x y z : Bytes) :=
  (i = 0 ∧ (x = y ∨ x = z)) ∨ (i = 1 ∧ y = z)

structure Verdict (p : Bytes) (n : Nat) (gate : Bytes → Bool) (x y z : Bytes)
    (i : UInt32) : Prop where
  identity : Chosen i x y z
  trusted : Ready p n (record i x y)
  checked : gate (record i x y) = true

variable {p x y z : Bytes} {n : Nat}

theorem provenance (good : choose p n x y z ≠ 3) :
    Chosen (choose p n x y z) x y z ∧ Ready p n (record (choose p n x y z) x y) := by
  unfold choose
  cases Vote.priority (pair p n x y) (pair p n x z) (pair p n y z) 0 0 with
  | inl a =>
    rw [a.1]
    cases a.2.2 with
    | inl t =>
      have h := pair_iff.mp t
      exact ⟨.inl ⟨rfl,.inl h.2⟩,h.1⟩
    | inr t =>
      have h := pair_iff.mp t
      exact ⟨.inl ⟨rfl,.inr h.2⟩,h.1⟩
  | inr a =>
    cases a with
    | inl t =>
      rw [t.1]
      have h := pair_iff.mp t.2.2
      exact ⟨.inr ⟨rfl,h.2⟩,h.1⟩
    | inr t => exact False.elim (good t.1)

theorem rechecked {gate : Bytes → Bool} (got : vote p n gate x y z ≠ 3) :
    Verdict p n gate x y z (vote p n gate x y z) := by
  unfold vote at got ⊢
  dsimp only at got ⊢
  split
  · next e => exact False.elim (got (by rw [ite_eq_left e]))
  · next e =>
    have v := provenance e
    rw [ite_eq_right e] at got
    cases t : gate (record (choose p n x y z) x y) with
    | false => rw [t] at got; exact False.elim (got rfl)
    | true => exact ⟨v.1,v.2,t⟩

end Wire

end GFold

namespace GFold

namespace Wire

open Words

abbrev Majority (r x y z : Bytes) :=
  (x = r ∧ y = r) ∨ (x = r ∧ z = r) ∨ (y = r ∧ z = r)

variable {r p x y z : Bytes} {n : Nat}

theorem selected (h : Ready p n r) (q : Majority r x y z) :
    choose p n x y z ≠ 3 := by
  have t : pair p n r r = true := pair_iff.mpr ⟨h,rfl⟩
  unfold choose Vote.pick
  cases q with
  | inl a => rw [a.1,a.2,t]; exact (by decide : (0 : UInt32) ≠ 3)
  | inr a =>
    cases a with
    | inl b =>
      rw [b.1,b.2,t]
      cases pair p n r y <;> exact (by decide : (0 : UInt32) ≠ 3)
    | inr b =>
      rw [b.1,b.2,t]
      cases pair p n x r <;> decide

theorem same_majority {i : UInt32} (q : Majority r x y z) (v : Chosen i x y z) :
    record i x y = r := by
  cases v with
  | inl a =>
    rw [a.1]
    change x = r
    cases q with
    | inl b => exact b.1
    | inr b =>
      cases b with
      | inl t => exact t.1
      | inr t => exact a.2.elim (fun e => e.trans t.1) (fun e => e.trans t.2)
  | inr a =>
    rw [a.1]
    change y = r
    cases q with
    | inl b => exact b.2
    | inr b => exact b.elim (fun e => a.2.trans e.2) (fun e => e.1)

/-- The third lane can be absent, truncated, or arbitrary. A repeated
invalid record is rejected even if the third lane would pass alone. -/
theorem one_fault (gate : Bytes → Bool) (h : Ready p n r) (q : Majority r x y z) :
    (vote p n gate x y z ≠ 3 ↔ gate r = true) ∧
    (vote p n gate x y z ≠ 3 → record (vote p n gate x y z) x y = r) := by
  have t := selected h q
  have u := same_majority q (provenance t).1
  unfold vote
  dsimp only
  rw [ite_eq_right t,u]
  cases gate r with
  | false => exact ⟨⟨fun g => False.elim (g rfl),fun g => (by cases g)⟩,
      fun g => False.elim (g rfl)⟩
  | true => exact ⟨⟨fun _ => rfl,fun _ => t⟩,fun _ => u⟩

end Wire

end GFold

namespace GFold

namespace Wire

open Words

abbrev regular (payload : Bytes) := checkContinuousWords (decode payload)

abbrev varying (payload : Bytes) := Affine.checkAffineContinuous (decode payload) (ends payload)

variable {α : Type} [OField α] {p x y z : Bytes}

structure Verified (α : Type) [OField α] (p x y z : Bytes) (i : UInt32) : Prop where
  twoOfThree : Chosen i x y z
  common : (decode (record i x y)).problem = problem (load p)
  safety : HoldGuarantee α (decode (record i x y))

theorem verified_vote (a : p.length = 120) (t : vote p 1168 regular x y z ≠ 3) :
    Verified α p x y z (vote p 1168 regular x y z) :=
  let v := rechecked t
  let h := Nat.le_trans (show 120 ≤ 1168 by decide) (Nat.le_of_eq v.trusted.1.symm)
  ⟨v.identity,(problem_match a h).mp v.trusted.2,hold_sound v.checked⟩

structure VerifiedAffine (α : Type) [OField α] (p x y z : Bytes) (i : UInt32) : Prop where
  twoOfThree : Chosen i x y z
  common : (decode (record i x y)).problem = problem (load p)
  safety : Affine.Continuous α (decode (record i x y)) (ends (record i x y))

theorem verified_affine (a : p.length = 120) (t : vote p 1216 varying x y z ≠ 3) :
    VerifiedAffine α p x y z (vote p 1216 varying x y z) :=
  let v := rechecked t
  let h := Nat.le_trans (show 120 ≤ 1216 by decide) (Nat.le_of_eq v.trusted.1.symm)
  ⟨v.identity,(problem_match a h).mp v.trusted.2,Affine.affine_continuous v.checked⟩

end Wire

end GFold

/-! ## Endpoint separation beyond six metres per second -/

namespace GFold.Affine

def sixControls : List Pulse :=
  [⟨⟨747665,-822317,19969049⟩,19999954⟩,
   ⟨⟨747719,-785860,19970517⟩,19999956⟩,
   ⟨⟨747772,-749396,19971921⟩,19999960⟩,
   ⟨⟨747822,-712924,19973257⟩,19999963⟩,
   ⟨⟨382306,-345793,10210838⟩,10223842⟩,
   ⟨⟨321685,-275252,8591735⟩,8602160⟩,
   ⟨⟨321704,-259556,8592225⟩,8602163⟩,
   ⟨⟨321720,-243858,8592685⟩,8602163⟩,
   ⟨⟨321736,-228157,8593116⟩,8602164⟩,
   ⟨⟨321751,-212455,8593519⟩,8602165⟩,
   ⟨⟨321765,-196749,8593892⟩,8602164⟩,
   ⟨⟨340061,-191328,9082547⟩,9090925⟩,
   ⟨⟨340074,-174727,9082881⟩,9090925⟩,
   ⟨⟨340085,-158124,9083186⟩,9090926⟩,
   ⟨⟨340095,-141518,9083459⟩,9090926⟩,
   ⟨⟨340104,-124912,9083703⟩,9090926⟩,
   ⟨⟨340112,-108305,9083916⟩,9090927⟩,
   ⟨⟨340119,-91696,9084099⟩,9090927⟩,
   ⟨⟨340125,-75086,9084251⟩,9090927⟩,
   ⟨⟨340129,-58477,9084373⟩,9090927⟩,
   ⟨⟨340133,-41865,9084465⟩,9090927⟩,
   ⟨⟨340135,-25254,9084526⟩,9090927⟩,
   ⟨⟨340136,-8642,9084556⟩,9090926⟩,
   ⟨⟨340136,7969,9084557⟩,9090926⟩,
   ⟨⟨340135,24580,9084527⟩,9090926⟩,
   ⟨⟨340133,41192,9084467⟩,9090926⟩,
   ⟨⟨340130,57803,9084377⟩,9090926⟩,
   ⟨⟨340125,74413,9084254⟩,9090924⟩,
   ⟨⟨392272,104980,10477024⟩,10484891⟩,
   ⟨⟨840725,266054,22454577⟩,22471886⟩,
   ⟨⟨840706,307106,22454051⟩,22471883⟩,
   ⟨⟨840685,348154,22453450⟩,22471880⟩]

def sixCert : CertPacket :=
  ⟨{benchmarkProblem with v0 := ⟨-70000000,24000000,-300000000⟩},
    readPulse sixControls,⟨37411,-12826,999217⟩⟩

def sixEnds : Endpoints :=
  ⟨⟨37392,-26053,998961⟩,⟨37408,389,999300⟩⟩

theorem sixResults :
    Replayed sixCert sixEnds 374282938 11601612920560000 false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GFold.Affine

namespace GFold.Affine

def edgeControls : List Pulse :=
  [⟨⟨747664,-823004,19969022⟩,19999955⟩,
   ⟨⟨747719,-786514,19970493⟩,19999957⟩,
   ⟨⟨747771,-750019,19971897⟩,19999959⟩,
   ⟨⟨747821,-713517,19973235⟩,19999962⟩,
   ⟨⟨382311,-346086,10210981⟩,10223995⟩,
   ⟨⟨321684,-275481,8591729⟩,8602162⟩,
   ⟨⟨321703,-259773,8592218⟩,8602162⟩,
   ⟨⟨321720,-244061,8592679⟩,8602163⟩,
   ⟨⟨321736,-228347,8593111⟩,8602164⟩,
   ⟨⟨321751,-212631,8593516⟩,8602166⟩,
   ⟨⟨321765,-196912,8593889⟩,8602165⟩,
   ⟨⟨340061,-191487,9082543⟩,9090924⟩,
   ⟨⟨340074,-174872,9082878⟩,9090925⟩,
   ⟨⟨340085,-158255,9083183⟩,9090925⟩,
   ⟨⟨340095,-141636,9083457⟩,9090925⟩,
   ⟨⟨340104,-125016,9083701⟩,9090926⟩,
   ⟨⟨340112,-108395,9083915⟩,9090927⟩,
   ⟨⟨340119,-91772,9084098⟩,9090927⟩,
   ⟨⟨340125,-75149,9084250⟩,9090926⟩,
   ⟨⟨340129,-58525,9084373⟩,9090927⟩,
   ⟨⟨340133,-41900,9084465⟩,9090927⟩,
   ⟨⟨340135,-25275,9084526⟩,9090927⟩,
   ⟨⟨340136,-8650,9084556⟩,9090926⟩,
   ⟨⟨340136,7976,9084557⟩,9090926⟩,
   ⟨⟨340135,24601,9084527⟩,9090926⟩,
   ⟨⟨340133,41226,9084467⟩,9090926⟩,
   ⟨⟨340130,57851,9084376⟩,9090926⟩,
   ⟨⟨340125,74475,9084254⟩,9090925⟩,
   ⟨⟨392273,105067,10477039⟩,10484907⟩,
   ⟨⟨840725,266275,22454572⟩,22471883⟩,
   ⟨⟨840707,307362,22454047⟩,22471883⟩,
   ⟨⟨840683,348444,22453446⟩,22471881⟩]

def edgeCert : CertPacket :=
  ⟨{benchmarkProblem with v0 := ⟨-70000000,24020000,-300000000⟩},
    readPulse edgeControls,⟨37411,-12837,999217⟩⟩

def edgeEnds : Endpoints :=
  ⟨⟨37395,-26087,998960⟩,⟨37408,389,999300⟩⟩

theorem edgeResults :
    Replayed edgeCert edgeEnds 374283105 11601616204340000 false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GFold.Affine

namespace GFold.FixedCut

open Grid
open Int (ofNat)

open Affine

theorem six_separation :
    Separates sixCert sixEnds ∧ Separates (reflect sixCert) (reflected sixEnds) := by
  have a : Test sixCert.problem 374250240 2337 30 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have b : Test (reflect sixCert).problem 374250240 (-2337) 30 :=
    ⟨by decide, by decide, rfl, by decide⟩
  exact ⟨⟨sixResults.2.2.1, fixed_exclusion a⟩,
    sixResults.2.2.2.1, fixed_exclusion b⟩

abbrev EdgeTest (p : FlightProblem) (y : Int) :=
  Obstruction p 374250300 (160000000*374250300)
    (times 160000000 (demand p)) (times 374250300 (horizontal y 1201))

/-- The gap separation persists at both signs of 6.005 m/s. -/
theorem edge_separation :
    Separates edgeCert edgeEnds ∧ Separates (reflect edgeCert) (reflected edgeEnds) := by
  have a : EdgeTest edgeCert.problem 93480 := ⟨by decide, by decide, rfl, by decide⟩
  have b : EdgeTest (reflect edgeCert).problem (-93480) := ⟨by decide, by decide, rfl, by decide⟩
  exact ⟨⟨edgeResults.2.2.1, fixed_exclusion a⟩,
    edgeResults.2.2.2.1, fixed_exclusion b⟩

theorem active_six {α : Type} [OField α] : BothActive α sixCert sixEnds :=
  replay_active sixResults (by decide)

theorem active_edge {α : Type} [OField α] : BothActive α edgeCert edgeEnds :=
  replay_active edgeResults (by decide)

end GFold.FixedCut

/-! ## Rounded norms from integer roots and polar projection -/

namespace GFold.Words

abbrev CeilingCell (x r : Nat) := x ≤ r*r ∧ (0 < r → (r-1)*(r-1) < x)

theorem exact_cell (r : Nat) : CeilingCell (r*r) r := by
  refine ⟨Nat.le_refl _, ?_⟩
  intro h
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ k =>
    rw [Nat.succ_sub_one]
    exact mulBelow (Nat.lt_succ_self k) (Nat.lt_succ_self k)

theorem compare_squares {a b : Nat} (h : a*a ≤ b*b) : a ≤ b :=
  Nat.le_of_not_gt fun t => Nat.not_le_of_gt (mulBelow t t) h

theorem floor_unique {x r s : Nat} (a : FloorCell x r) (b : FloorCell x s) : r = s :=
  Nat.le_antisymm (Nat.le_of_not_gt fun t =>
    Nat.not_le_of_gt b.2 (Nat.le_trans (Nat.mul_le_mul t t) a.1))
    (Nat.le_of_not_gt fun t => Nat.not_le_of_gt a.2 (Nat.le_trans (Nat.mul_le_mul t t) b.1))

theorem square_inverse (x : UInt64) : isqrt (fullHigh x) (fullLow x) = x := by
  have t := isqrt_exact (fullHigh x) (fullLow x)
  rw [full_square] at t
  exact UInt64.toNat_inj.mp (floor_unique t
    ⟨Nat.le_refl _, mulBelow (Nat.lt_succ_self _) (Nat.lt_succ_self _)⟩)

/-- Increment exactly when the radicand exceeds the floor root squared. -/
def roundUp (hi lo : UInt64) :=
  let r := isqrt hi lo
  cond (wideLE hi (fullHigh r) lo (fullLow r)) r (r+1)

/-- The ceiling is exact over its entire representable domain. -/
theorem roundUp_exact {hi lo : UInt64}
    (bound : unpack hi lo ≤ (width-1)*(width-1)) :
    CeilingCell (unpack hi lo) (roundUp hi lo).toNat := by
  let r := isqrt hi lo
  have t : FloorCell (unpack hi lo) r.toNat := isqrt_exact hi lo
  have e := compareWords hi (fullHigh r) lo (fullLow r)
  rw [full_square] at e
  change CeilingCell (unpack hi lo)
    (cond (wideLE hi (fullHigh r) lo (fullLow r)) r (r+1)).toNat
  cases q : wideLE hi (fullHigh r) lo (fullLow r) with
  | true =>
    have u := Nat.le_antisymm (e.mp q) t.1
    rw [u]
    exact exact_cell _
  | false =>
    have u : r.toNat*r.toNat < unpack hi lo := by
      apply Nat.lt_of_not_ge
      intro v
      have z := e.mpr v
      rw [q] at z
      cases z
    have d : r.toNat < width-1 := Nat.lt_of_not_ge fun v =>
      Nat.not_le_of_gt u (Nat.le_trans bound (Nat.mul_le_mul v v))
    change CeilingCell (unpack hi lo) (r+1).toNat
    have a : (r+1).toNat = r.toNat+1 := addExact _ _ (Nat.succ_lt_succ d)
    rw [a]
    exact ⟨Nat.le_of_lt t.2, fun _ => by rw [Nat.succ_sub_one]; exact u⟩

theorem ceiling_bound {x r b : Nat} (h : CeilingCell x r) (t : x ≤ b*b) : r ≤ b := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ k =>
    have z := h.2 (Nat.zero_lt_succ k)
    rw [Nat.succ_sub_one] at z
    exact Nat.lt_of_not_ge fun v => Nat.not_le_of_gt z (Nat.le_trans t (Nat.mul_le_mul v v))

end GFold.Words

namespace GFold.Words

def jointLow (x y : UInt64) := fullLow x + fullLow y
def jointHigh (x y : UInt64) := upperSum (fullHigh x) (fullHigh y) (fullLow x) (fullLow y)
def threeLow (x y z : UInt64) := jointLow x y + fullLow z
def threeHigh (x y z : UInt64) :=
  upperSum (jointHigh x y) (fullHigh z) (jointLow x y) (fullLow z)

theorem limbBound {hi lo : UInt64} {b : Nat} (h : unpack hi lo < width*b) : hi.toNat < b :=
  Nat.lt_of_not_ge fun t =>
    Nat.not_le_of_gt h (Nat.le_trans (Nat.mul_le_mul_left width t) (Nat.le_add_left _ _))

theorem squareLimb {x : UInt64} (h : SafePosition x) : (fullHigh x).toNat < 70368744177664 :=
  limbBound (lo := fullLow x) (by rw [full_square]; have t := mulBelow h h; exact t)

theorem joint_identity {x y : UInt64} (hx : SafePosition x) (hy : SafePosition y) :
    unpack (jointHigh x y) (jointLow x y) = x.toNat*x.toNat + y.toNat*y.toNat := by
  have t := Nat.add_le_add (Nat.le_of_lt (squareLimb hx)) (Nat.le_of_lt (squareLimb hy))
  have p := Nat.lt_of_le_of_lt (Nat.add_le_add_right t 1) (show
    70368744177664 + 70368744177664 + 1 < width from by decide)
  unfold jointHigh jointLow
  rw [addWords _ _ _ _ p, full_square, full_square]

theorem jointLimb {x y : UInt64} (hx : SafePosition x) (hy : SafePosition y) :
    (jointHigh x y).toNat < 140737488355328 := by
  apply limbBound (lo := jointLow x y)
  rw [joint_identity hx hy]
  have v := Nat.add_lt_add (mulBelow hx hx) (mulBelow hy hy)
  exact v

def normDigits (x y z : UInt64) :=
  x.toNat*x.toNat + y.toNat*y.toNat + z.toNat*z.toNat

theorem three_identity {x y z : UInt64} (hx : SafePosition x) (hy : SafePosition y)
    (hz : SafePosition z) :
    unpack (threeHigh x y z) (threeLow x y z) = normDigits x y z := by
  have t := Nat.add_le_add (Nat.le_of_lt (jointLimb hx hy)) (Nat.le_of_lt (squareLimb hz))
  have p := Nat.lt_of_le_of_lt (Nat.add_le_add_right t 1) (show
    140737488355328 + 70368744177664 + 1 < width from by decide)
  unfold threeHigh threeLow
  rw [addWords _ _ _ _ p, joint_identity hx hy, full_square]
  rfl

theorem norm_bound {x y z : UInt64} (hx : SafePosition x) (hy : SafePosition y)
    (hz : SafePosition z) :
    normDigits x y z ≤ 72057594037927936 * 72057594037927936 := by
  have t := Nat.add_lt_add (Nat.add_lt_add (mulBelow hx hx) (mulBelow hy hy)) (mulBelow hz hz)
  exact Nat.le_trans (Nat.le_of_lt t) (by decide)

def lengthDown (x y z : UInt64) := isqrt (threeHigh x y z) (threeLow x y z)
def lengthUp (x y z : UInt64) := roundUp (threeHigh x y z) (threeLow x y z)

theorem length_cells {x y z : UInt64} (hx : SafePosition x) (hy : SafePosition y)
    (hz : SafePosition z) :
    FloorCell (normDigits x y z) (lengthDown x y z).toNat ∧
    CeilingCell (normDigits x y z) (lengthUp x y z).toNat ∧
    (lengthDown x y z).toNat < signedLimit ∧ (lengthUp x y z).toNat < signedLimit := by
  have a := isqrt_exact (threeHigh x y z) (threeLow x y z)
  have p := norm_bound hx hy hz
  have e := three_identity hx hy hz
  have b := roundUp_exact (hi := threeHigh x y z) (lo := threeLow x y z)
    (by rw [e]; exact Nat.le_trans p (by decide))
  rw [e] at a b
  exact ⟨a, b, Nat.lt_of_le_of_lt (compare_squares (Nat.le_trans a.1 p)) (by decide),
    Nat.lt_of_le_of_lt (ceiling_bound b p) (by decide)⟩

end GFold.Words

namespace GFold.Words

def length (a : Vec3 Int) := lengthUp (magnitudeWord a.x) (magnitudeWord a.y) (magnitudeWord a.z)

abbrev LengthInput (a : Vec3 Int) := Bound3 10000000000000000 a

theorem absWord_valid {x : Int} (h : x.natAbs ≤ 10000000000000000) :
    Magnitude x (magnitudeWord x) ∧ SafePosition (magnitudeWord x) := by
  have t : x.natAbs < width := Nat.lt_of_le_of_lt h (by decide)
  have e : (magnitudeWord x).toNat = x.natAbs := short t
  exact ⟨e.symm, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq e) h) (by decide)⟩

theorem exact_norm {a : Vec3 Int} (h : LengthInput a) :
    idot a a = Int.ofNat (normDigits (magnitudeWord a.x) (magnitudeWord a.y) (magnitudeWord a.z)) := by
  change isq a.x + isq a.y + isq a.z = _
  rw [wordSquare (absWord_valid h.1).1, wordSquare (absWord_valid h.2.1).1,
    wordSquare (absWord_valid h.2.2).1]
  rfl

/-- Conversion back to signed data preserves the ceiling cell. -/
theorem length_exact {a : Vec3 Int} (h : LengthInput a) :
    Project.Ceiling a (length a).toNat ∧ (length a).toNat < signedLimit := by
  have t := length_cells (absWord_valid h.1).2 (absWord_valid h.2.1).2 (absWord_valid h.2.2).2
  have b := t.2.1
  refine ⟨⟨?_, ?_⟩, t.2.2.2⟩
  · rw [exact_norm h]
    exact (naturalLE _ _).mp b.1
  · intro k
    rw [exact_norm h, show (1 : Int) = Int.ofNat 1 from rfl, ← naturalSub k]
    exact (naturalLT _ _).mp (b.2 k)

theorem length_projection {α : Type} [OField α] (full : Mass.Complete α)
    {a : Vec3 Int} (h : LengthInput a) {t : Int}
    (hi : t < asInt (length a)) (lo : -asInt (length a) < t) :
    let b := Flight.vec (Project.roundedVector a (length a).toNat t) (α := α)
    let r := Project.ticks (Project.newRadius (length a).toNat t) (α := α)
    ∃ y p, InCone3 b r ∧ Project.Closest (Flight.vec a) (OField.ofInt t) y p ∧
      Project.HalfClose r p ∧ Project.CoordinateError b y :=
  Project.integer_projection full (length_exact h).1 hi lo

end GFold.Words

/-! ## Word arithmetic for signed state transitions -/

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

abbrev modulus : Int := ofNat width

/-- The arithmetic state uses unsigned words with signed decoding.
All state updates are carried out modulo 2^64. -/
def Represents (x : UInt64) (v : Int) : Prop :=
  ∃ k : Int, v = ofNat x.toNat + modulus*k

theorem digits (x : UInt64) : Represents x (ofNat x.toNat) :=
  ⟨0,by rw [Int.mul_zero,Int.add_zero]⟩

theorem reduce (n : Nat) : Represents n.toUInt64 (ofNat n) :=
  ⟨ofNat (n/width),congrArg ofNat (splitNat n width (by decide)).symm⟩

theorem translate {x : UInt64} {v : Int} (h : Represents x v) (q : Int) :
    Represents x (v + modulus*q) := by
  obtain ⟨k,e⟩ := h
  exact ⟨k+q,by rw [e,associate,distribute]⟩

theorem addition {x y : UInt64} {a b : Int} (h : Represents x a) (g : Represents y b) :
    Represents (x+y) (a+b) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  rw [add_four,← distribute]
  exact translate (reduce (x.toNat + y.toNat)) _

theorem left_mul (x y : UInt64) (m n : Int) :
    (ofNat x.toNat + modulus*m) * (ofNat y.toNat + modulus*n) =
      ofNat (x.toNat*y.toNat) +
      modulus*(n * ofNat x.toNat + m*(ofNat y.toNat + modulus*n)) := by
  rw [expand, distribute (ofNat x.toNat),swap _ (modulus*n),group modulus n,
    group modulus m,associate,← distribute]
  rfl

theorem multiplication {x y : UInt64} {a b : Int} (h : Represents x a) (g : Represents y b) :
    Represents (x*y) (a*b) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  rw [left_mul]
  exact translate (reduce (x.toNat * y.toNat)) _

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

theorem width_exceeds (x : UInt64) : ¬ modulus ≤ ofNat x.toNat :=
  fun h => Nat.not_le_of_gt x.toNat_lt ((naturalLE _ _).mpr h)

theorem large (x : UInt64) (n : Nat) :
    modulus ≤ ofNat x.toNat + modulus * ofNat (n+1) :=
  (naturalLE _ _).mp (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one width).symm)
      (Nat.mul_le_mul_left width (Nat.succ_le_succ (Nat.zero_le n))))
    (Nat.le_add_left _ _))

theorem unique_digit {x y : UInt64} (k : Int)
    (h : ofNat x.toNat = ofNat y.toNat + modulus*k) : x = y := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      rw [show ofNat 0 = 0 from rfl, Int.mul_zero,Int.add_zero] at h
      exact Wire.word_eq (Int.ofNat.inj h)
    | succ n => exact False.elim (width_exceeds x (by rw [h]; exact large y n))
  | negSucc n =>
    change ofNat x.toNat = ofNat y.toNat + modulus * -ofNat (n+1) at h
    rw [mul_neg] at h
    have d : ofNat y.toNat = ofNat x.toNat + modulus*ofNat (n+1) :=
      sub_eq.mp h.symm
    exact False.elim (width_exceeds y (by rw [d]; exact large x n))

theorem unique {x y : UInt64} {v : Int} (a : Represents x v) (b : Represents y v) :
    x = y := by
  obtain ⟨m,e⟩ := a
  obtain ⟨n,t⟩ := b
  apply unique_digit (n-m)
  rw [mul_sub,Int.sub_eq_add_neg, ← associate, ← Int.sub_eq_add_neg]
  exact ((sub_eq.mpr (t.symm.trans e))).symm

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def decode (x : UInt64) := Wire.signed x.toNat

theorem decoded (operand : UInt64) : Represents operand (decode operand) := by
  unfold decode Wire.signed
  split
  · exact digits operand
  · next h =>
    refine ⟨-1,?_⟩
    change -ofNat (Wire.top - operand.toNat + 1) = _
    rw [mul_neg,swap modulus,Int.one_mul]
    have t : operand.toNat + (Wire.top - operand.toNat+1) = width := by
      rw [← Nat.add_assoc,restore (Nat.le_of_lt_succ operand.toNat_lt)]
    have d : ofNat operand.toNat + ofNat (Wire.top - operand.toNat + 1) = modulus :=
      congrArg ofNat t
    rw [← d,commute (ofNat operand.toNat) (ofNat _),neg_sum,commute (-ofNat _),← associate,
      cancel,zero_add]

def invertWord (x : UInt64) : UInt64 := 18446744073709551615 * x

theorem invert {x : UInt64} {v : Int} (h : Represents x v) :
    Represents (invertWord x) (-v) := by
  have t : Represents 18446744073709551615 (-1) := decoded _
  have u := multiplication t h
  rw [neg_mul,Int.one_mul] at u
  exact u

def encode : Int → UInt64
  | .ofNat n => n.toUInt64
  | .negSucc n => invertWord (n+1).toUInt64

theorem encoded (operand : Int) : Represents (encode operand) operand := by
  cases operand with
  | ofNat n => exact reduce n
  | negSucc n => exact invert (reduce (n+1))

theorem decoding {v : Int} {operand : UInt64} (h : Represents operand v)
    (b : Wire.fits v) : decode operand = v := by
  have t := Wire.signed_encoding b
  let z := (Wire.unsigned v).toUInt64
  have u : z.toNat = Wire.unsigned v := short t.1
  have e : decode z = v := (congrArg Wire.signed u).trans t.2
  have f := decoded z
  rw [e] at f
  rw [unique h f]
  exact e

theorem fits_of_abs {v : Int} {m : Nat} (h : v.natAbs ≤ m) (t : m ≤ Wire.limit) :
    Wire.fits v := by
  cases v with
  | ofNat n => exact Nat.le_trans h t
  | negSucc n => exact Nat.le_trans (Nat.le_of_succ_le h) t

theorem decoded_small {operand : UInt64} {v : Int} {m : Nat} (a : Represents operand v)
    (h : v.natAbs ≤ m) (t : m ≤ Wire.limit) :
    decode operand = v := decoding a (fits_of_abs h t)

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def netVertical (u g : UInt64) := u + invertWord g

def drift (r v : UInt64) := r + 5*v

def displacement (v a : UInt64) := 10*v + 25*a

def position (r v a : UInt64) := r + displacement v a

def dot3 (a b c x y z : UInt64) := a*x + b*y + c*z

def credit (d a b c x y z : UInt64) := d + dot3 a b c x y z

def debit (f s : UInt64) := f+s

variable {x y z a b c : UInt64} {r v w u t j : Int}

theorem vertical (e : Represents x r) (g : Represents y v) :
    Represents (netVertical x y) (r-v) :=
  addition e (invert g)

theorem speed (e : Represents x v) (g : Represents y w) :
    Represents (drift x y) (nextVel v w) :=
  addition e (multiplication (digits 5) g)

theorem travel (e : Represents x v) (g : Represents y w) :
    Represents (displacement x y) (10*v + 25*w) :=
  addition (multiplication (digits 10) e) (multiplication (digits 25) g)

theorem location (d : Represents z r) (e : Represents x v) (g : Represents y w) :
    Represents (position z x y) (nextPos r v w) :=
  addition d (travel e g)

theorem product3 (h : Represents a r) (i : Represents b v) (k : Represents c w)
    (e : Represents x u) (f : Represents y t) (g : Represents z j) :
    Represents (dot3 a b c x y z) (r*u + v*t + w*j) :=
  addition (addition (multiplication h e) (multiplication i f)) (multiplication k g)

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

structure Registers where
  r : Vec3 UInt64
  v : Vec3 UInt64
  f : UInt64
  d : UInt64

def push (u : Vec3 Int) : Vec3 UInt64 := ⟨encode u.x,encode u.y,encode u.z⟩

def pull (u : Vec3 UInt64) : Vec3 Int := ⟨decode u.x,decode u.y,decode u.z⟩

def unpackState (w : Registers) : Frame :=
  ⟨pull w.r,pull w.v,decode w.f,decode w.d⟩

def init (c : CertPacket) : Registers :=
  ⟨push c.problem.r0,push c.problem.v0,0,0⟩

def step (s : Registers) (g : UInt64) (u d : Vec3 UInt64) (σ : UInt64) : Registers :=
  let v := s.v
  let r := s.r
  let z := netVertical u.z g
  ⟨⟨position r.x v.x u.x,position r.y v.y u.y,position r.z v.z z⟩,
   ⟨drift v.x u.x,drift v.y u.y,drift v.z z⟩,debit s.f σ,credit s.d d.x d.y d.z u.x u.y u.z⟩

def update (s : Registers) (c : CertPacket) (k : Nat) : Registers :=
  let w := c.control k
  step s (encode c.problem.gravity) (push w.u) (push c.d) (encode w.sigma)

def registers (c : CertPacket) : Nat → Registers
  | 0 => init c
  | k+1 => update (registers c k) c k

abbrev Related (u : Vec3 UInt64) (v : Vec3 Int) :=
  Represents u.x v.x ∧ Represents u.y v.y ∧ Represents u.z v.z

structure Tracks (s : Registers) (f : Frame) : Prop where
  position : Related s.r f.r
  speed : Related s.v f.v
  fuel : Represents s.f f.fuel
  dual : Represents s.d f.dual

theorem packed (v : Vec3 Int) : Related (push v) v :=
  ⟨encoded v.x,encoded v.y,encoded v.z⟩

theorem follows {s : Registers} {f : Frame} (t : Tracks s f) (c : CertPacket) (k : Nat) :
    Tracks (update s c k) (advance c.problem c.d f (c.control k)) :=
  let a := packed (c.control k).u
  let d := packed c.d
  let z := vertical a.2.2 (encoded c.problem.gravity)
  let r := t.position
  let v := t.speed
  ⟨⟨location r.1 v.1 a.1,location r.2.1 v.2.1 a.2.1,location r.2.2 v.2.2 z⟩,
   ⟨speed v.1 a.1,speed v.2.1 a.2.1,speed v.2.2 z⟩,
    addition t.fuel (encoded _),addition t.dual (product3 d.1 d.2.1 d.2.2 a.1 a.2.1 a.2.2)⟩

/-- A congruence valid before range checks, for every input and index. -/
theorem tracks_all (c : CertPacket) (k : Nat) : Tracks (registers c k) (state c k) := by
  induction k with
  | zero => exact ⟨packed _,packed _,digits 0,digits 0⟩
  | succ k ih => exact follows ih c k

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

theorem vector_exact {x : Vec3 UInt64} {v : Vec3 Int} {n : Nat}
    (a : Related x v) (b : Bound3 n v) (t : n ≤ Wire.limit) : pull x = v := by
  unfold pull
  rw [decoded_small a.1 b.1 t,decoded_small a.2.1 b.2.1 t,
    decoded_small a.2.2 b.2.2 t]

variable {c : CertPacket} {k : Nat}

/-- Every position queried by the gate is reconstructed exactly,
including a candidate next state that might fail the next knot test. -/
theorem state_exact (h : Prefix c k) (t : k ≤ 32) :
    unpackState (registers c k) = state c k := by
  have b := frameBounds h t
  have a := tracks_all c k
  unfold unpackState
  rw [vector_exact a.position b.1 (by decide),vector_exact a.speed b.2.1 (by decide),
    decoded_small a.fuel b.2.2.1 (by decide),decoded_small a.dual b.2.2.2 (by decide)]

def midpoint (s : Registers) : Vec3 UInt64 :=
  ⟨drift s.r.x s.v.x,drift s.r.y s.v.y,drift s.r.z s.v.z⟩

theorem handle_exact (h : Prefix c k) (t : k ≤ 32) :
    pull (midpoint (registers c k)) = handle (state c k) :=
  let a := tracks_all c k
  let r := a.position
  let v := a.speed
  let b := frameBounds h t
  vector_exact ⟨speed r.1 v.1,speed r.2.1 v.2.1,speed r.2.2 v.2.2⟩
    (handleBound b.1 b.2.1) (by decide)

end Machine

end GFold

/-! ## Validation of every signed parameter and command -/

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def signOK (x : UInt64) := decide (x ≤ 9223372036854775807)

def absolute (x : UInt64) := if signOK x then x else invertWord x

def positive (x : UInt64) := signOK x && decide (0 < x)

theorem identity (operand : UInt64) : encode (decode operand) = operand :=
  unique (encoded _) (decoded operand)

theorem sign_equiv (operand : UInt64) : signOK operand = true ↔ 0 ≤ decode operand := by
  unfold decode Wire.signed
  split
  · next t => exact ⟨fun _ => Int.natCast_nonneg _,fun _ =>
      decideT (UInt64.le_iff_toNat_le.mpr t)⟩
  · next t =>
    exact ⟨fun h => False.elim (t (UInt64.le_iff_toNat_le.mp (certified h))),
      fun e => (by change Int.NonNeg (Int.negSucc _) at e; cases e)⟩

theorem as_unsigned {operand : UInt64} (h : 0 ≤ decode operand) : decode operand = asInt operand := by
  have t : operand.toNat ≤ Wire.limit := UInt64.le_iff_toNat_le.mp (certified ((sign_equiv operand).mpr h))
  unfold decode Wire.signed
  rw [ite_eq_left t]; rfl

theorem positive_equiv (operand : UInt64) : positive operand = true ↔ 0 < decode operand := by
  constructor
  · intro h
    have t := unpackAnd h
    rw [as_unsigned ((sign_equiv operand).mp t.1)]
    exact (naturalLT _ _).mp (UInt64.lt_iff_toNat_lt.mp (certified t.2))
  · intro h
    have t := FixedCut.weak h
    rw [as_unsigned t] at h
    exact andT ((sign_equiv operand).mpr t)
      (decideT (UInt64.lt_iff_toNat_lt.mpr ((naturalLT _ _).mpr h)))

theorem absolute_exact (operand : UInt64) : absolute operand = magnitudeWord (decode operand) := by
  unfold absolute
  split
  · next h =>
    rw [as_unsigned ((sign_equiv _).mp h)]
    exact Wire.word_eq (short operand.toNat_lt).symm
  · next h =>
    have t := invert (decoded operand)
    generalize u : decode operand = v at t ⊢
    cases v with
    | ofNat n =>
      have e : 0 ≤ decode operand := by rw [u]; exact Int.natCast_nonneg _
      exact False.elim (h ((sign_equiv _).mpr e))
    | negSucc n => exact unique t (reduce (n+1))

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def within (x cap : UInt64) := decide (absolute x ≤ cap)

def inside (x y z cap : UInt64) := within x cap && within y cap && within z cap

def boundedPositive (x cap : UInt64) := positive x && decide (x ≤ cap)

theorem low_magnitude (operand : UInt64) : (decode operand).natAbs < width := by
  have t := (Wire.signed_decoding operand.toNat_lt).1
  change Wire.fits (decode operand) at t
  generalize decode operand = v at t ⊢
  cases v with
  | ofNat n => exact Nat.lt_of_le_of_lt (show n ≤ Wire.limit from t) (by decide)
  | negSucc n =>
    exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (show n ≤ Wire.limit from t)) (by decide)

theorem magnitude (operand : UInt64) : (absolute operand).toNat = (decode operand).natAbs := by
  rw [absolute_exact]
  exact short (low_magnitude operand)

theorem in_range {n : Nat} {x : Int} (h : x.natAbs ≤ n) : InRange (ofNat n) x := by
  cases x with
  | ofNat a =>
    refine ⟨?_,(naturalLE _ _).mp h⟩
    change Int.NonNeg (ofNat a + -(-ofNat n))
    rw [Int.neg_neg]
    exact .mk _
  | negSucc a =>
    constructor
    · change Int.NonNeg (Int.negSucc a + -(-ofNat n))
      rw [Int.neg_neg]
      exact (naturalLE _ _).mp h
    · change Int.NonNeg (ofNat n + -Int.negSucc a)
      exact .mk _

theorem scalar_equiv (operand b : UInt64) :
    within operand b = true ↔ InRange (asInt b) (decode operand) := by
  have t : absolute operand ≤ b ↔ (decode operand).natAbs ≤ b.toNat := by
    rw [← magnitude]
    exact UInt64.le_iff_toNat_le
  exact ⟨fun h => in_range (t.mp (certified h)),fun h => decideT (t.mpr (rangeAbs h))⟩

theorem vector_equiv (v : Vec3 UInt64) (b : UInt64) :
    inside v.x v.y v.z b = true ↔ Box (asInt b) (pull v) :=
  ⟨fun h =>
    let t := unpackAnd h
    let a := unpackAnd t.1
    ⟨(scalar_equiv _ _).mp a.1,(scalar_equiv _ _).mp a.2,(scalar_equiv _ _).mp t.2⟩,
   fun h => andT (andT ((scalar_equiv _ _).mpr h.1) ((scalar_equiv _ _).mpr h.2.1))
     ((scalar_equiv _ _).mpr h.2.2)⟩

theorem bounded_equiv (operand cap : UInt64) :
    boundedPositive operand cap = true ↔ 0 < decode operand ∧ decode operand ≤ asInt cap := by
  constructor
  · intro h
    have d := unpackAnd h
    have a := (positive_equiv _).mp d.1
    exact ⟨a,by rw [as_unsigned (FixedCut.weak a)]; exact (wordLE _ _).mp (certified d.2)⟩
  · intro h
    have t := h.2
    rw [as_unsigned (FixedCut.weak h.1)] at t
    exact andT ((positive_equiv _).mpr h.1) (decideT ((wordLE _ _).mpr t))

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def throttleBounds (lo hi : UInt64) :=
  positive lo && boundedPositive hi 20000000 && decide (lo ≤ hi)

def tiltBounds (p q : UInt64) :=
  positive p && boundedPositive q 1000 && decide (p < q)

def parameterCheck (g lo hi : UInt64) :=
  boundedPositive g 25000000 && throttleBounds lo hi

def rationalCheck (a b p q : UInt64) :=
  boundedPositive a 1000 && boundedPositive b 1000 && tiltBounds p q

theorem orderLE {operand y : UInt64} (a : 0 < decode operand) (b : 0 < decode y) :
    operand ≤ y ↔ decode operand ≤ decode y := by
  rw [as_unsigned (FixedCut.weak a),as_unsigned (FixedCut.weak b)]
  exact wordLE operand y

theorem orderLT {operand y : UInt64} (a : 0 < decode operand) (b : 0 < decode y) :
    operand < y ↔ decode operand < decode y := by
  rw [as_unsigned (FixedCut.weak a),as_unsigned (FixedCut.weak b)]
  exact UInt64.lt_iff_toNat_lt.trans (naturalLT _ _)

theorem throttle_equiv (operand y : UInt64) :
    throttleBounds operand y = true ↔ 0 < decode operand ∧ decode operand ≤ decode y ∧ decode y ≤ 20000000 := by
  constructor
  · intro h
    have u := unpackAnd h
    have v := unpackAnd u.1
    have a := (positive_equiv _).mp v.1
    have b := (bounded_equiv _ _).mp v.2
    exact ⟨a,(orderLE a b.1).mp (certified u.2),b.2⟩
  · intro h
    have b : 0 < decode y := FixedCut.trans h.1 h.2.1
    exact andT (andT ((positive_equiv operand).mpr h.1) ((bounded_equiv _ _).mpr ⟨b,h.2.2⟩))
      (decideT ((orderLE h.1 b).mpr h.2.1))

theorem tilt_equiv (operand y : UInt64) :
    tiltBounds operand y = true ↔ 0 < decode operand ∧ decode operand < decode y ∧ decode y ≤ 1000 := by
  constructor
  · intro h
    have u := unpackAnd h
    have v := unpackAnd u.1
    have a := (positive_equiv _).mp v.1
    have b := (bounded_equiv _ _).mp v.2
    exact ⟨a,(orderLT a b.1).mp (certified u.2),b.2⟩
  · intro h
    have b := positiveUpper h.1 h.2.1
    exact andT (andT ((positive_equiv operand).mpr h.1) ((bounded_equiv _ _).mpr ⟨b,h.2.2⟩))
      (decideT ((orderLT h.1 b).mpr h.2.1))

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

/-- The caller supplies 146 words for a fixed direction and six more
for an affine direction. The initial fifteen words are the problem. -/
abbrev Source := Nat → UInt64

def three (f : Source) (k : Nat) : Vec3 UInt64 := ⟨f k,f (k+1),f (k+2)⟩

def launchWords (f : Source) : Registers := ⟨three f 0,three f 3,0,0⟩

def advanceWords (f : Source) (k : Nat) (s : Registers) : Registers :=
  step s (f 8) (three f (15+3*k)) (three f 143) (f (111+k))

def integerFields (f : Source) : Wire.Fields := fun i => decode (f i)

def plan (f : Source) := Wire.problem (integerFields f)

def packet (f : Source) : CertPacket :=
  ⟨plan f, Wire.pulse (integerFields f),Wire.triple (integerFields f) 143⟩

def direction (f : Source) : Affine.Endpoints :=
  ⟨Wire.triple (integerFields f) 146,Wire.triple (integerFields f) 149⟩

theorem triple_input (f : Source) (k : Nat) :
    push (Wire.triple (integerFields f) k) = three f k := by
  unfold push Wire.triple integerFields
  dsimp only
  rw [identity,identity,identity]
  rfl

theorem launch_input (f : Source) : launchWords f = registers (packet f) 0 :=
  (congrArg (fun r => Registers.mk r (three f 3) 0 0) (triple_input f 0).symm).trans
    (congrArg (fun v => Registers.mk (push (Wire.triple (integerFields f) 0)) v 0 0)
      (triple_input f 3).symm)

theorem advance_input (f : Source) (k : Nat) (s : Registers) :
    advanceWords f k s = update s (packet f) k := by
  change _ = step s (encode (decode (f 8))) (push (Wire.triple (integerFields f) (15+3*k)))
    (push (Wire.triple (integerFields f) 143)) (encode (decode (f (111+k))))
  rw [identity,triple_input,triple_input,identity]
  rfl

theorem parameters (f : Source) :
    (parameterCheck (f 8) (f 9) (f 10) && rationalCheck (f 11) (f 12) (f 13) (f 14)) = true ↔
      Coefficients (plan f) := by
  constructor
  · intro h
    have t := unpackAnd h
    have u := unpackAnd t.1
    have v := unpackAnd t.2
    have a := (bounded_equiv _ _).mp u.1
    have b := (throttle_equiv _ _).mp u.2
    have q := (bounded_equiv _ _).mp (unpackAnd v.1).1
    have r := (bounded_equiv _ _).mp (unpackAnd v.1).2
    exact ⟨a.1,a.2,b.1,b.2.1,b.2.2,q.1,q.2,r.1,r.2,(tilt_equiv _ _).mp v.2⟩
  · intro h
    have t := h.2.2
    have u := t.2.2.2
    have v := u.2.2
    exact andT (andT ((bounded_equiv _ _).mpr ⟨h.1,h.2.1⟩)
      ((throttle_equiv _ _).mpr ⟨t.1,t.2.1,t.2.2.1⟩))
      (andT (andT ((bounded_equiv _ _).mpr ⟨u.1,u.2.1⟩)
      ((bounded_equiv _ _).mpr ⟨v.1,v.2.1⟩)) ((tilt_equiv _ _).mpr v.2.2))

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

abbrev reserve := netVertical

def tickOK (f : UInt64) := signOK f && decide (f ≤ 600000000)

def logCheck (z dry : UInt64) : Bool :=
  within z 153600000000 && within dry 153600000000 && tickOK (reserve z dry)

abbrev Logs (z dry : Int) := InRange 153600000000 z ∧ InRange 153600000000 dry ∧
  dry ≤ z ∧ z - dry ≤ 600000000

theorem tick_equiv (f : UInt64) : tickOK f = true ↔ FuelRange (decode f) := by
  constructor
  · intro h
    have d := unpackAnd h
    have a := (sign_equiv _).mp d.1
    exact ⟨a,by rw [as_unsigned a]; exact (wordLE _ _).mp (certified d.2)⟩
  · intro h
    have t := h.2
    rw [as_unsigned h.1] at t
    exact andT ((sign_equiv _).mpr h.1) (decideT ((wordLE _ _).mpr t))

theorem reserve_value {z d : UInt64} (hz : InRange 153600000000 (decode z))
    (hd : InRange 153600000000 (decode d)) :
    decode (reserve z d) = decode z - decode d :=
  decoded_small (vertical (decoded z) (decoded d))
    (Nat.le_trans (absSub ..) (Nat.add_le_add (rangeAbs (m := 153600000000) hz)
      (rangeAbs (m := 153600000000) hd))) (by decide)

theorem log_equiv (z d : UInt64) : logCheck z d = true ↔ Logs (decode z) (decode d) := by
  constructor
  · intro h
    have u := unpackAnd h
    have t := unpackAnd u.1
    have a := (scalar_equiv _ _).mp t.1
    have b := (scalar_equiv _ _).mp t.2
    have l := (tick_equiv _).mp u.2
    rw [reserve_value a b] at l
    exact ⟨a,b,FixedCut.remove_difference l.1,l.2⟩
  · intro h
    refine andT (andT ((scalar_equiv _ _).mpr h.1)
      ((scalar_equiv _ _).mpr h.2.1)) ((tick_equiv _).mpr ?_)
    rw [reserve_value h.1 h.2.1]
    have t := FixedCut.add_bounds h.2.2.1 (FixedCut.refl (-decode d))
    rw [cancel] at t
    exact ⟨t,h.2.2.2⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def weightedAbs (x p : UInt64) := absolute (x*p)

def conePosition (x y z p q : UInt64) : Bool :=
  signOK z && positionOK (weightedAbs x q) (weightedAbs y q) (weightedAbs z p)

def dualCheck (x y z : UInt64) :=
  inside x y z 1000000 && decide (dualBall (absolute x) (absolute y) (absolute z) = 0)

def stateCheck (a b c u v w : UInt64) :=
  inside a b c 10000000000000 && inside u v w 40000000000

theorem weighted_exact {operand b : UInt64} (h : (decode operand).natAbs ≤ 24320000000000)
    (a : 0 < decode b) (t : decode b ≤ 1000) :
    weightedAbs operand b = magnitudeWord (decode operand * decode b) := by
  have v := decoded_small (multiplication (decoded operand) (decoded b))
    (prodBound h (positiveAbs (n := 1000) a t)) (by decide)
  rw [weightedAbs,absolute_exact,v]

theorem knot_equiv {f : Source} {r : Vec3 UInt64} (m : Coefficients (plan f))
    (h : Bound3 24320000000000 (pull r)) :
    conePosition r.x r.y r.z (f 11) (f 12) = true ↔ AtKnot (plan f) (pull r) := by
  have t := m.2.2.2.2.2
  have a := weightedMagnitude h.1 t.2.2.1 t.2.2.2.1
  have b := weightedMagnitude h.2.1 t.2.2.1 t.2.2.2.1
  have c := weightedMagnitude h.2.2 t.1 t.2.1
  unfold conePosition
  rw [weighted_exact (operand := r.x) (b := f 12) h.1 t.2.2.1 t.2.2.2.1,
    weighted_exact (operand := r.y) (b := f 12) h.2.1 t.2.2.1 t.2.2.2.1,
    weighted_exact (operand := r.z) (b := f 11) h.2.2 t.1 t.2.1]
  constructor
  · intro u
    have d := unpackAnd u
    exact (glide_exact a.2 b.2 c.2 a.1 b.1 c.1 ((sign_equiv _).mp d.1)).mp d.2
  · intro u
    exact andT ((sign_equiv _).mpr u.1) ((glide_exact a.2 b.2 c.2 a.1 b.1 c.1 u.1).mpr u)

theorem dual_equiv (v : Vec3 UInt64) :
    dualCheck v.x v.y v.z = true ↔ Affine.EndpointOK (pull v) := by
  unfold dualCheck
  rw [absolute_exact,absolute_exact,absolute_exact]
  constructor
  · intro h
    have t := unpackAnd h
    have a := (vector_equiv _ _).mp t.1
    exact ⟨a,(dual_correct a).mp (certified t.2)⟩
  · intro h
    exact andT ((vector_equiv _ _).mpr h.1) (decideT ((dual_correct h.1).mpr h.2))

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def start (f : Source) : Bool :=
  stateCheck (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) &&
    logCheck (f 6) (f 7) &&
    (parameterCheck (f 8) (f 9) (f 10) && rationalCheck (f 11) (f 12) (f 13) (f 14)) &&
    dualCheck (f 143) (f 144) (f 145) &&
    conePosition (f 0) (f 1) (f 2) (f 11) (f 12)

theorem boundary (f : Source) :
    (stateCheck (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) && logCheck (f 6) (f 7)) = true ↔
      StartRange (plan f) := by
  have a := vector_equiv (three f 0) 10000000000000
  have b := vector_equiv (three f 3) 40000000000
  have c := log_equiv (f 6) (f 7)
  exact ⟨fun h =>
    let t := unpackAnd h
    let r := unpackAnd t.1
    ⟨a.mp r.1,b.mp r.2,c.mp t.2⟩,
    fun h => andT (andT (a.mpr h.1) (b.mpr h.2.1)) (c.mpr h.2.2)⟩

theorem start_equiv (f : Source) : start f = true ↔ Initial (packet f) := by
  have u := dual_equiv (three f 143)
  have l (h : StartRange (plan f)) (c : Coefficients (plan f)) :=
    knot_equiv (r := three f 0) c
      (boundedMore (boundedBox (n := 10000000000000) h.1) (by decide))
  constructor
  · intro h
    have d := unpackAnd h
    have e := unpackAnd d.1
    have a := unpackAnd e.1
    have t := (boundary f).mp a.1
    have g := (parameters f).mp a.2
    have v := u.mp e.2
    exact ⟨t,g,v.1,v.2,(l t g).mp d.2⟩
  · intro h
    exact andT (andT (andT ((boundary f).mpr h.1) ((parameters f).mpr h.2.1))
      (u.mpr ⟨h.2.2.1,h.2.2.2.1⟩)) ((l h.1 h.2.1).mpr h.2.2.2.2)

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def controlRange (x y z s : UInt64) :=
  inside x y z 25000000 && boundedPositive s 25000000 && signOK z

def control (x y z s p q lo hi burn : UInt64) : Bool :=
  controlRange x y z s &&
    decide (pulseStatus (absolute x) (absolute y) (absolute z)
      (absolute s) (absolute p) (absolute q) (absolute lo) (absolute hi) (absolute burn) = 0)

def testControl (f : Source) (k : Nat) (burn : UInt64) : Bool :=
  let v := three f (15+3*k)
  control v.x v.y v.z (f (111+k)) (f 13) (f 14) (f 9) (f 10) burn

theorem pulse_equiv (u : Vec3 UInt64) (s : UInt64) :
    controlRange u.x u.y u.z s = true ↔ PulseRange ⟨pull u,decode s⟩ := by
  have a := vector_equiv u 25000000
  have b := bounded_equiv s 25000000
  have c := sign_equiv u.z
  exact ⟨fun h =>
    let t := unpackAnd h
    let r := unpackAnd t.1
    let v := b.mp r.2
    ⟨a.mp r.1,v.1,v.2,c.mp t.2⟩,
    fun h => andT (andT (a.mpr h.1) (b.mpr ⟨h.2.1,h.2.2.1⟩)) (c.mpr h.2.2.2)⟩

theorem check_control (f : Source) (k : Nat) (burn : UInt64) (c : Coefficients (plan f))
    (hf : FuelRange (decode burn)) :
    testControl f k burn = true ↔
      PulseValid (plan f) (decode burn) ((packet f).control k) := by
  let w := (packet f).control k
  have a : controlRange (three f (15+3*k)).x (three f (15+3*k)).y
      (three f (15+3*k)).z (f (111+k)) = true ↔ PulseRange w :=
    pulse_equiv _ _
  unfold testControl control
  dsimp only
  rw [absolute_exact,absolute_exact,absolute_exact,absolute_exact,absolute_exact,
      absolute_exact,absolute_exact,absolute_exact,absolute_exact]
  constructor
  · intro h
    have d := unpackAnd h
    exact (command_correct c hf (a.mp d.1)).mp (certified d.2)
  · intro h
    have u := pulseRangeOf c h.1 h.2.1
    exact andT (a.mpr u) (decideT ((command_correct c hf u).mpr h))

end Machine

end GFold

/-! ## End-to-end simulation of the fixed-direction verifier -/

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def nextCheck (f : Source) (s : Registers) : Bool :=
  decide (s.f ≤ reserve (f 6) (f 7)) &&
    conePosition s.r.x s.r.y s.r.z (f 11) (f 12)

variable {f : Source} {k : Nat}

theorem fuel_read (h : Prefix (packet f) k) (t : k ≤ 32) :
    decode (registers (packet f) k).f = (state (packet f) k).fuel :=
  congrArg Frame.fuel (state_exact h t)

theorem reserve_read (h : Initial (packet f)) :
    decode (reserve (f 6) (f 7)) = (plan f).z0 - (plan f).dry :=
  reserve_value h.1.2.2.1 h.1.2.2.2.1

theorem credit_nonnegative (h : Initial (packet f)) :
    0 ≤ decode (reserve (f 6) (f 7)) := by
  rw [reserve_read h]
  have t := FixedCut.add_bounds h.1.2.2.2.2.1 (FixedCut.refl (-(plan f).dry))
  change (plan f).dry + -(plan f).dry ≤ _ at t
  rw [cancel] at t
  exact t

theorem fuel_positive (h : Reached (packet f) k) (a : ConeStep ((packet f).control k)) :
    0 ≤ (state (packet f) (k+1)).fuel :=
  FixedCut.positive_sum (fuelRange h).1 (FixedCut.weak a.2.1)

theorem next_equiv (h : Reached (packet f) k) (hk : k < 32)
    (u : PulseValid (plan f) (state (packet f) k).fuel ((packet f).control k)) :
    nextCheck f (registers (packet f) (k+1)) = true ↔
      (state (packet f) (k+1)).fuel ≤ (plan f).z0 - (plan f).dry ∧
        AtKnot (plan f) (state (packet f) (k+1)).r := by
  have p := advanceInputs h u
  let r := (registers (packet f) (k+1)).r
  have e : pull r = (state (packet f) (k+1)).r := congrArg Frame.r (state_exact p hk)
  have b : Bound3 24320000000000 (pull r) := by
    rw [e]
    exact boundedMore (frameBounds p hk).1 (by decide)
  have a := knot_equiv (f := f) h.start.2.1 b
  rw [e] at a
  have d := fuel_read p hk
  have v := fuel_positive h u.1
  rw [← d] at v
  have l := wordLE (registers (packet f) (k+1)).f (reserve (f 6) (f 7))
  rw [← as_unsigned v,← as_unsigned (credit_nonnegative h.start),d,reserve_read h.start] at l
  exact ⟨fun t => ⟨l.mp (certified (unpackAnd t).1),a.mp (unpackAnd t).2⟩,
    fun t => andT (decideT (l.mpr t.1)) (a.mpr t.2)⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

/-- A failing prefix suppresses later updates. The index is bounded by
32 in the caller. All physical data in this loop are machine words. -/
def run (f : Source) : Nat → Registers × Bool
  | 0 => (launchWords f,start f)
  | k+1 =>
    let t := run f k
    if t.2 && testControl f k t.1.f then
      let s := advanceWords f k t.1
      (s,nextCheck f s)
    else (t.1,false)

variable {f : Source} {k : Nat}

theorem run_next {f : Source} {k : Nat} :
    (run f (k+1)).2 = true ↔
      (run f k).2 = true ∧ testControl f k (run f k).1.f = true ∧
        nextCheck f (advanceWords f k (run f k).1) = true := by
  rw [run]
  dsimp only
  split
  · next t => exact ⟨fun a => ⟨(unpackAnd t).1,(unpackAnd t).2,a⟩,fun a => a.2.2⟩
  · next t => exact ⟨fun h => (by cases h),fun a => False.elim (t (andT a.1 a.2.1))⟩

theorem register_eq (h : (run f k).2 = true) : (run f k).1 = registers (packet f) k := by
  induction k with
  | zero => exact launch_input f
  | succ k ih =>
    have t := run_next.mp h
    rw [run]
    dsimp only
    rw [ite_eq_left (andT t.1 t.2.1),ih t.1,advance_input]
    rfl

theorem valid_control (h : Reached (packet f) k) (t : k ≤ 32) :
    testControl f k (registers (packet f) k).f = true ↔
      PulseValid (plan f) (state (packet f) k).fuel ((packet f).control k) := by
  have g := fuel_read (prefixOf h) t
  have l := fuelRange h
  rw [← g] at l ⊢
  exact check_control f k _ h.start.2.1 l

theorem run_equiv (f : Source) (t : k ≤ 32) :
    (run f k).2 = true ↔ Reached (packet f) k := by
  induction k with
  | zero =>
    exact ⟨fun h => ⟨(start_equiv f).mp h,rfl⟩,fun h => (start_equiv f).mpr h.start⟩
  | succ k ih =>
    have a := Nat.le_of_succ_le t
    have d := ih a
    apply run_next.trans
    constructor
    · intro h
      have g := d.mp h.1
      have b := h.2
      rw [register_eq h.1,advance_input] at b
      have u := (valid_control g a).mp b.1
      have w := (next_equiv g t u).mp b.2
      exact reachedNext g ⟨u.1,u.2.1,u.2.2,w⟩
    · intro h
      have r := previous h
      have j := d.mpr r
      refine ⟨j,?_⟩
      rw [register_eq j,advance_input]
      have g := previousOK h
      have u : PulseValid (plan f) (state (packet f) k).fuel ((packet f).control k) :=
        ⟨g.1,g.2.1,g.2.2.1⟩
      exact ⟨(valid_control r a).mpr u,(next_equiv r t u).mpr g.2.2.2⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def atOrigin (x y z : UInt64) := decide (x = 0) && decide (y = 0) && decide (z = 0)

def atRest (x y z u v w : UInt64) := atOrigin x y z && atOrigin u v w

def objectives (f d : UInt64) := positive d && decide (d ≤ primal f)

def fixedAccuracy (f d : UInt64) := decide (gapStatus f d = 0)

def touchdown (s : Registers) :=
  atRest s.r.x s.r.y s.r.z s.v.x s.v.y s.v.z && objectives s.f s.d

def terminal (s : Registers) := touchdown s && fixedAccuracy s.f s.d

theorem origin (operand : UInt64) : decide (operand = 0) = true ↔ decode operand = 0 := by
  constructor
  · intro h
    rw [certified h]
    rfl
  · intro h
    exact decideT ((identity operand).symm.trans (congrArg encode h))

theorem vector_zero (r : Vec3 UInt64) : atOrigin r.x r.y r.z = true ↔ ZeroAt (pull r) :=
  ⟨fun h =>
    let t := unpackAnd h
    let a := unpackAnd t.1
    ⟨(origin _).mp a.1,(origin _).mp a.2,(origin _).mp t.2⟩,
    fun h => andT (andT ((origin _).mpr h.1) ((origin _).mpr h.2.1)) ((origin _).mpr h.2.2)⟩

theorem unsigned_fuel {operand : UInt64} (h : FuelRange (decode operand)) :
    MaxFuel operand ∧ asInt operand = decode operand := by
  have t := as_unsigned h.1
  have b := h.2
  rw [t] at b
  exact ⟨(naturalLE _ _).mpr b,t.symm⟩

theorem sign_check {f : UInt64} (d : UInt64) (h : FuelRange (decode f)) :
    objectives f d = true ↔ 0 < decode d ∧ decode d ≤ scale * decode f := by
  have r := unsigned_fuel h
  have u : asInt (primal f) = scale * decode f := by
    rw [← r.2]
    exact congrArg ofNat (primalValue r.1).1
  have v := wordLE d (primal f)
  rw [u] at v
  constructor
  · intro t
    have q := unpackAnd t
    have a := (positive_equiv _).mp q.1
    exact ⟨a,by rw [as_unsigned (FixedCut.weak a)]; exact v.mp (certified q.2)⟩
  · intro a
    have t := a.2
    rw [as_unsigned (FixedCut.weak a.1)] at t
    exact andT ((positive_equiv _).mpr a.1) (decideT (v.mpr t))

theorem landing {s : Registers} (h : FuelRange (decode s.f)) :
    touchdown s = true ↔ Landed (unpackState s) :=
  ⟨fun e =>
      let t := unpackAnd e
      let a := unpackAnd t.1
      ⟨(vector_zero _).mp a.1,(vector_zero _).mp a.2,(sign_check _ h).mp t.2⟩,
    fun e => andT (andT ((vector_zero _).mpr e.1) ((vector_zero _).mpr e.2.1))
      ((sign_check _ h).mpr e.2.2)⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

theorem finish {s : Registers} (h : FuelRange (decode s.f)) :
    terminal s = true ↔ Finish (unpackState s) := by
  have t := landing (s := s) h
  have a := signedGap (unsigned_fuel h).1 s.d
  rw [(unsigned_fuel h).2] at a
  constructor
  · intro p
    have u := unpackAnd p
    have q := t.mp u.1
    have m : 0 < decode s.d := q.2.2.1
    rw [← as_unsigned (FixedCut.weak m)] at a
    exact ⟨q.1,q.2.1,a.mp (certified u.2)⟩
  · intro p
    have m : 0 < decode s.d := p.2.2.1
    rw [← as_unsigned (FixedCut.weak m)] at a
    exact andT (t.mpr (landed p)) (decideT (a.mpr p.2.2))

def check (f : Source) : Bool :=
  let t := run f 32
  t.2 && terminal t.1

theorem reached_frame {f : Source} (h : (run f 32).2 = true) :
    unpackState (run f 32).1 = state (packet f) 32 ∧ FuelRange (decode (run f 32).1.f) := by
  have a := (run_equiv _ (Nat.le_refl 32)).mp h
  have b := state_exact (prefixOf a) (Nat.le_refl 32)
  rw [register_eq h]
  exact ⟨b,by rw [fuel_read (prefixOf a) (Nat.le_refl 32)]; exact fuelRange a⟩

/-- All 146-word inputs. The result uses word operations for the
dynamics, accumulated objectives, state constraints and gap test. -/
theorem flight_equivalence (f : Source) :
    check f = true ↔ checkFlightGateInt (packet f) = true := by
  have l := run_equiv f (Nat.le_refl 32)
  constructor
  · intro h
    have g := unpackAnd h
    have p := l.mp g.1
    have e := reached_frame g.1
    have t := (finish (s := (run f 32).1) e.2).mp g.2
    rw [e.1] at t
    exact andT (andT (decideT p.start) p.tests) (decideT t)
  · intro h
    have a := l.mpr (reachedLanding h)
    have e := reached_frame a
    have p := finish (s := (run f 32).1) e.2
    rw [e.1] at p
    exact andT a (p.mpr (certified (unpackAnd h).2))

theorem flight_safe {α : Type} [OField α] {f : Source} (h : check f = true) :
    FlightGuarantee α (packet f) := flight_gate_soundness ((flight_equivalence f).mp h)

end Machine

end GFold

/-! ## Interval verification and affine objectives in machine words -/

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def earliestWord (fuel k : UInt64) :=
  if fuel ≤ k then 0 else fuel-k

def envelope (lo hi burn k last x y z : UInt64) : Bool :=
  let e := energy (absolute x) (absolute y) (absolute z)
  decide (forceStatus (absolute lo) (absolute hi) (earliestWord burn k) last e = 0)

def swept (f : Source) (k : Nat) (s next : Registers) : Bool :=
  let r := midpoint s
  let v := three f (15+3*k)
  conePosition r.x r.y r.z (f 11) (f 12) &&
    envelope (f 9) (f 10) s.f k.toUInt64 next.f v.x v.y v.z

theorem as_magnitude {operand : UInt64} (h : FuelRange (decode operand)) :
    operand = magnitudeWord (decode operand) := by
  rw [as_unsigned h.1]
  exact Wire.word_eq (short operand.toNat_lt).symm

theorem earliest_equiv {operand : UInt64} {k : Nat} (h : FuelRange (decode operand)) (t : k < 32) :
    earliestWord operand k.toUInt64 = magnitudeWord (earliest (decode operand) k) := by
  have a : k.toUInt64.toNat = k := short (Nat.lt_trans t (by decide))
  have b : asInt k.toUInt64 = ofNat k := congrArg ofNat a
  have d := wordLE operand k.toUInt64
  rw [(unsigned_fuel h).2,b] at d
  unfold earliestWord earliest
  split
  · next e => rw [ite_eq_left (d.mp e)]; rfl
  · next e =>
    rw [ite_eq_right (fun v => e (d.mpr v))]
    have q := Nat.le_of_lt (Nat.lt_of_not_ge (fun u => e (UInt64.le_iff_toNat_le.mpr u)))
    rw [← b,← (unsigned_fuel h).2]
    have w : asInt operand - asInt k.toUInt64 = ofNat (operand.toNat - k.toUInt64.toNat) :=
      (naturalSub q).symm
    rw [w]
    apply Wire.word_eq
    exact (subExact _ _ q).trans
      (short (Nat.lt_of_le_of_lt (Nat.sub_le ..) operand.toNat_lt)).symm

theorem midpoint_test {f : Source} {k : Nat} (h : Prefix (packet f) k) (t : k ≤ 32) :
    let r := midpoint (registers (packet f) k)
    conePosition r.x r.y r.z (f 11) (f 12) = true ↔
      glideWords (plan f) (handle (state (packet f) k)) = true := by
  have a := handle_exact h t
  have b := frameBounds h t
  have q := handleBound b.1 b.2.1
  have v := glideWordMap (p := plan f) h.1.2.1 q
  rw [← a] at q v ⊢
  exact (knot_equiv h.1.2.1 q).trans v.symm

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

variable {f : Source} {k : Nat}

theorem swept_equiv (h : Reached (packet f) (k+1)) (t : k < 32) :
    swept f k (registers (packet f) k) (registers (packet f) (k+1)) = true ↔
      Swept (packet f) k := by
  have g := previous h
  have a := Nat.le_of_lt t
  have p := fuel_read (prefixOf g) a
  have q := fuel_read (prefixOf h) t
  have b := fuelRange g
  have d := fuelRange h
  rw [← p] at b
  rw [← q] at d
  have u := earliest_equiv b t
  have v := as_magnitude d
  rw [p] at u
  rw [q] at v
  have l := midpoint_test (prefixOf g) a
  apply Iff.trans _ (hold_replay h t)
  unfold swept envelope
  dsimp only
  rw [u,v,absolute_exact,absolute_exact,absolute_exact,absolute_exact,absolute_exact]
  exact ⟨fun e => andT (l.mp (unpackAnd e).1) (unpackAnd e).2,
    fun e => andT (l.mpr (unpackAnd e).1) (unpackAnd e).2⟩

def replay (f : Source) : Nat → Registers × Bool
  | 0 => (launchWords f,true)
  | k+1 =>
    let t := replay f k
    let s := advanceWords f k t.1
    (s,t.2 && swept f k t.1 s)

theorem replay_state (f : Source) (k : Nat) :
    (replay f k).1 = registers (packet f) k := by
  induction k with
  | zero => exact launch_input f
  | succ k ih =>
    change advanceWords f k (replay f k).1 = _
    rw [ih,advance_input]
    rfl

theorem hold_equivalence (h : Reached (packet f) k) (hk : k ≤ 32) :
    (replay f k).2 = true ↔ verifyHold (packet f) k = true := by
  induction k with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    have u := ih (previous h) (Nat.le_of_succ_le hk)
    have t := swept_equiv h hk
    have d : advanceWords f k (registers (packet f) k) = registers (packet f) (k+1) :=
      advance_input f k _
    rw [replay]
    dsimp only
    rw [replay_state,d]
    exact ⟨fun e => andT (u.mp (unpackAnd e).1) (decideT (t.mp (unpackAnd e).2)),
      fun e => andT (u.mpr (unpackAnd e).1) (t.mpr (certified (unpackAnd e).2))⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def continuous (f : Source) := check f && (replay f 32).2

theorem continuous_equivalence (f : Source) :
    continuous f = true ↔ checkContinuous (packet f) = true := by
  have t := flight_equivalence f
  constructor
  · intro l
    have d := unpackAnd l
    have g := t.mp d.1
    exact andT g ((hold_equivalence (reachedLanding g) (Nat.le_refl 32)).mp d.2)
  · intro l
    have d := unpackAnd l
    exact andT (t.mpr d.1) ((hold_equivalence (reachedLanding d.1) (Nat.le_refl 32)).mpr d.2)

theorem continuous_safe {α : Type} [OField α] {f : Source} (h : continuous f = true) :
    HoldGuarantee α (packet f) :=
  continuous_gate_soundness ((continuous_equivalence f).mp h)

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

/-- The factor 10000 fits the word product exactly up to this limit.
A larger numerator cannot pass, even with the largest denominator. -/
def scaledLess (gap den : UInt64) : Bool :=
  if gap ≤ 1844674407370955 then decide (10000*gap < den) else false

def linearAccuracy (price d : UInt64) :=
  positive d && decide (d ≤ price) && scaledLess (price-d) d

theorem scaled_equiv (x d : UInt64) :
    scaledLess x d = true ↔ 10000*x.toNat < d.toNat := by
  unfold scaledLess
  split
  · next h =>
    have t : x.toNat ≤ 1844674407370955 := UInt64.le_iff_toNat_le.mp h
    have e : (10000*x).toNat = 10000*x.toNat :=
      mulExact 10000 x (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10000 t) (by decide))
    rw [← e]
    exact ⟨fun h => UInt64.lt_iff_toNat_lt.mp (certified h),
      fun h => decideT (UInt64.lt_iff_toNat_lt.mpr h)⟩
  · next h =>
    have t : 1844674407370956 ≤ x.toNat :=
      Nat.lt_of_not_ge (fun a => h (UInt64.le_iff_toNat_le.mpr a))
    have l := Nat.le_trans (show width ≤ 10000*1844674407370956 from by decide)
      (Nat.mul_le_mul_left 10000 t)
    exact ⟨fun u => (by cases u),fun u => False.elim
      (Nat.not_le_of_gt (Nat.lt_trans u d.toNat_lt) l)⟩

theorem quotient_equiv {p d : UInt64} (hd : 0 < d.toNat) (hp : d.toNat ≤ p.toNat) :
    scaledLess (p-d) d = true ↔ p.toNat-d.toNat ≤ (d.toNat-1)/10000 := by
  apply (scaled_equiv _ _).trans
  rw [subExact _ _ hp]
  exact (Affine.floorLaw (by decide) hd).symm

theorem accuracy_equiv {p : UInt64} (hp : 0 ≤ decode p) (d : UInt64) :
    linearAccuracy p d = true ↔ Affine.LedgerOK (decode p) (decode d) := by
  rw [as_unsigned hp]
  constructor
  · intro h
    have v := unpackAnd h
    have u := unpackAnd v.1
    have a := (positive_equiv _).mp u.1
    have e := as_unsigned (FixedCut.weak a)
    rw [e] at a ⊢
    have g := (naturalLT _ _).mpr a
    have l := UInt64.le_iff_toNat_le.mp (certified u.2)
    exact (Affine.gap_quotient g l).mp ((quotient_equiv g l).mp v.2)
  · intro h
    have a := (positive_equiv _).mpr h.1
    have e := as_unsigned (FixedCut.weak h.1)
    rw [e] at h
    have g := (naturalLT _ _).mpr h.1
    have l := (naturalLE _ _).mpr h.2.1
    exact andT (andT a (decideT (UInt64.le_iff_toNat_le.mpr l)))
      ((quotient_equiv g l).mpr ((Affine.gap_quotient g l).mpr h))

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def mix (k a b : UInt64) := netVertical 31 k * a + k*b

def mixDot (k a b c r s t x y z : UInt64) :=
  dot3 (mix k a r) (mix k b s) (mix k c t) x y z

def account (v k a b c r s t x y z : UInt64) :=
  v + mixDot k a b c r s t x y z

def spend (p s : UInt64) := p + 31000000*s

def totals (f : Source) : Nat → UInt64 × UInt64
  | 0 => (0,0)
  | k+1 =>
    let t := totals f k
    let u := three f (15+3*k)
    (spend t.1 (f (111+k)),
      account t.2 k.toUInt64 (f 146) (f 147) (f 148) (f 149) (f 150) (f 151) u.x u.y u.z)

theorem line_rep (k : Nat) (a b : UInt64) :
    Represents (mix k.toUInt64 a b) (Affine.line (decode a) (decode b) k) :=
  addition (multiplication (vertical (digits 31) (reduce k)) (decoded a))
    (multiplication (reduce k) (decoded b))

theorem term_rep (f : Source) (k : Nat) :
    let u := three f (15+3*k)
    Represents (mixDot k.toUInt64 (f 146) (f 147) (f 148) (f 149) (f 150) (f 151)
      u.x u.y u.z) (idot (Affine.weights (direction f) k) ((packet f).control k).u) :=
  product3 (line_rep k (f 146) (f 149)) (line_rep k (f 147) (f 150))
    (line_rep k (f 148) (f 151)) (decoded _) (decoded _) (decoded _)

theorem spend_rep {p σ : UInt64} {t s : Int} (a : Represents p (31000000*t))
    (b : Represents σ s) : Represents (spend p σ) (31000000*(t+s)) := by
  rw [distribute]
  exact addition a (multiplication (digits 31000000) b)

theorem account_rep {v : UInt64} {d : Int} (h : Represents v d) (f : Source) (k : Nat) :
    let u := three f (15+3*k)
    Represents (account v k.toUInt64 (f 146) (f 147) (f 148) (f 149) (f 150) (f 151)
      u.x u.y u.z) (d + idot (Affine.weights (direction f) k) ((packet f).control k).u) :=
  addition h (term_rep f k)

theorem totals_rep (f : Source) (k : Nat) :
    Represents (totals f k).1 (31000000*(state (packet f) k).fuel) ∧
    Represents (totals f k).2 (Affine.ledger (packet f) (direction f) k) := by
  induction k with
  | zero => exact ⟨digits 0,digits 0⟩
  | succ k ih =>
    exact ⟨spend_rep ih.1 (decoded (f (111+k))),account_rep ih.2 f k⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

theorem line_bound {a b : Int} {k : Nat} (l : a.natAbs ≤ 1000000)
    (r : b.natAbs ≤ 1000000) (t : k < 32) :
    (Affine.line a b k).natAbs ≤ 31000000 := by
  have v := Nat.le_of_lt_succ t
  change k ≤ 31 at v
  unfold Affine.line
  rw [show (31:Int) = ofNat 31 from rfl,← naturalSub v]
  have h := sumBound (timesBound (31-k) l) (timesBound k r)
  rw [← Bounded.times_right,Bounded.restore v] at h
  exact h

theorem weight_bound {e : Affine.Endpoints} {k : Nat}
    (l : Affine.EndpointOK e.left) (r : Affine.EndpointOK e.right) (t : k < 32) :
    Bound3 31000000 (Affine.weights e k) :=
  let a := boundedBox (n := 1000000) l.1
  let b := boundedBox (n := 1000000) r.1
  ⟨line_bound a.1 b.1 t,line_bound a.2.1 b.2.1 t,line_bound a.2.2 b.2.2 t⟩

theorem ledger_bound {c : CertPacket} {e : Affine.Endpoints} {k : Nat}
    (l : Affine.EndpointOK e.left) (r : Affine.EndpointOK e.right)
    (p : Prefix c k) (t : k ≤ 32) :
    (Affine.ledger c e k).natAbs ≤ 2325000000000000*k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have u := ih ⟨p.1,fun j g => p.2 j (Nat.lt_succ_of_lt g)⟩ (Nat.le_of_succ_le t)
    have v := boundedBox (n := 25000000) (p.2 k (Nat.lt_succ_self _)).1.1
    rw [Nat.mul_succ]
    exact sumBound u (dotBound (weight_bound (e := e) l r t) v)

theorem totals_exact {f : Source} (p : Reached (packet f) 32)
    (l : Affine.EndpointOK (direction f).left) (r : Affine.EndpointOK (direction f).right) :
    decode (totals f 32).1 = Affine.bill (packet f) ∧
    decode (totals f 32).2 = Affine.ledger (packet f) (direction f) 32 := by
  have z := fuelRange p
  have d := ledger_bound l r (prefixOf p) (Nat.le_refl 32)
  have t := totals_rep f 32
  have b := nonnegativeForm z.1
  have h := z.2
  rw [b] at h
  have a : (state (packet f) 32).fuel.natAbs ≤ 600000000 := (naturalLE _ _).mpr h
  unfold Affine.bill
  rw [← group]
  exact ⟨decoded_small t.1 (timesBound 31000000 a) (by decide),decoded_small t.2 d (by decide)⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

def endCheck (a b c d e g : UInt64) := dualCheck a b c && dualCheck d e g

def testLedger (f : Source) :=
  endCheck (f 146) (f 147) (f 148) (f 149) (f 150) (f 151) &&
    linearAccuracy (totals f 32).1 (totals f 32).2

def affine (f : Source) :=
  let t := run f 32
  t.2 && touchdown t.1 && testLedger f

def affineContinuous (f : Source) := affine f && (replay f 32).2

theorem ledger_test {f : Source} (h : Reached (packet f) 32) :
    testLedger f = true ↔ Affine.AffineOK (packet f) (direction f) := by
  have a := dual_equiv (three f 146)
  have b := dual_equiv (three f 149)
  have s (l : Affine.EndpointOK (direction f).left) (r : Affine.EndpointOK (direction f).right) :
      linearAccuracy (totals f 32).1 (totals f 32).2 = true ↔
        Affine.LedgerOK (Affine.bill (packet f)) (Affine.ledger (packet f) (direction f) 32) := by
    have d := totals_exact h l r
    have t : 0 ≤ decode (totals f 32).1 := by
      rw [d.1]
      exact FixedCut.product (by decide) (FixedCut.product (by decide) (fuelRange h).1)
    have v := accuracy_equiv t (totals f 32).2
    rw [d.1,d.2] at v
    exact v
  constructor
  · intro t
    have d := unpackAnd t
    have v := unpackAnd d.1
    have p := a.mp v.1
    have q := b.mp v.2
    exact ⟨p,q,(s p q).mp d.2⟩
  · intro t
    exact andT (andT (a.mpr t.1) (b.mpr t.2.1)) ((s t.1 t.2.1).mpr t.2.2)

theorem recover_intervals {c : CertPacket} (h : Checked c) {n : Nat} (t : n ≤ 32) :
    Reached c n := by
  induction n with
  | zero => exact ⟨h.start,rfl⟩
  | succ k ih => exact reachedNext (ih (Nat.le_of_succ_le t)) (h.interval k t)

theorem landed_equiv {f : Source} (v : (run f 32).2 = true) :
    touchdown (run f 32).1 = true ↔ Landed (state (packet f) 32) := by
  have b := reached_frame v
  have t := landing (s := (run f 32).1) b.2
  rw [b.1] at t
  exact t

theorem affine_parts (f : Source) :
    affine f = true ↔ Reached (packet f) 32 ∧ Landed (state (packet f) 32) ∧
      Affine.AffineOK (packet f) (direction f) := by
  have d := run_equiv f (Nat.le_refl 32)
  constructor
  · intro h
    have t := unpackAnd h
    have u := unpackAnd t.1
    have q := d.mp u.1
    exact ⟨q,(landed_equiv u.1).mp u.2,(ledger_test q).mp t.2⟩
  · intro h
    have v := d.mpr h.1
    exact andT (andT v ((landed_equiv v).mpr h.2.1)) ((ledger_test h.1).mpr h.2.2)

theorem accept_ledger {c : CertPacket} {e : Affine.Endpoints} (h : Reached c 32)
    (t : Landed (state c 32)) (a : Affine.AffineOK c e) : Affine.checkAffine c e = true :=
  andT (andT (andT (decideT h.start) h.tests) (decideT t)) (decideT a)

theorem affine_equivalence (f : Source) :
    affine f = true ↔ Affine.checkAffine (packet f) (direction f) = true := by
  apply (affine_parts f).trans
  constructor
  · intro t
    exact accept_ledger t.1 t.2.1 t.2.2
  · intro h
    have a := Affine.unpackAffine h
    exact ⟨recover_intervals a.1 (Nat.le_refl 32),a.1.finish,a.2⟩

end Machine

end GFold

namespace GFold

namespace Machine

open Words Grid
open Int (ofNat)

/-- Equivalence for the 152-word variant under piecewise constant
specific thrust. No feasibility or well-formedness is assumed. -/
theorem affine_continuous_equivalence (f : Source) :
    affineContinuous f = true ↔ Affine.checkAffineContinuous (packet f) (direction f) = true := by
  have t := affine_equivalence f
  constructor
  · intro l
    have d := unpackAnd l
    have g := t.mp d.1
    have b := (run_equiv f (Nat.le_refl 32)).mp (unpackAnd (unpackAnd d.1).1).1
    exact andT g ((hold_equivalence b (Nat.le_refl 32)).mp d.2)
  · intro l
    have d := unpackAnd l
    have g := t.mpr d.1
    have b := (run_equiv f (Nat.le_refl 32)).mp (unpackAnd (unpackAnd g).1).1
    exact andT g ((hold_equivalence b (Nat.le_refl 32)).mpr d.2)

theorem affine_safe {α : Type} [OField α] {f : Source} (h : affineContinuous f = true) :
    Affine.Continuous α (packet f) (direction f) :=
  Affine.affine_continuous ((affine_continuous_equivalence f).mp h)

end Machine

end GFold

/-! ## Physical guarantees for the selected byte record -/

namespace GFold

namespace Wire

open Words

def machineFixed (xs : Bytes) := Machine.continuous (wordAt xs)
def machineAffine (xs : Bytes) := Machine.affineContinuous (wordAt xs)

variable {α : Type} [OField α] {p x y z : Bytes}

theorem voted_fixed (a : p.length = 120) (t : vote p 1168 machineFixed x y z ≠ 3) :
    Verified α p x y z (vote p 1168 machineFixed x y z) :=
  let v := rechecked t
  let h := Nat.le_trans (show 120 ≤ 1168 by decide) (Nat.le_of_eq v.trusted.1.symm)
  ⟨v.identity,(problem_match a h).mp v.trusted.2,
    Machine.continuous_safe (f := wordAt _) v.checked⟩

/-- A nonempty decision of the word checker identifies two byte-equal
lanes and implies the affine lower bound and physical interval tests
for the very problem encoded by the trusted 120-byte prefix. -/
theorem voted_affine (a : p.length = 120) (t : vote p 1216 machineAffine x y z ≠ 3) :
    VerifiedAffine α p x y z (vote p 1216 machineAffine x y z) :=
  let v := rechecked t
  let h := Nat.le_trans (show 120 ≤ 1216 by decide) (Nat.le_of_eq v.trusted.1.symm)
  ⟨v.identity,(problem_match a h).mp v.trusted.2,
    Machine.affine_safe (f := wordAt _) v.checked⟩

end Wire

end GFold

/-! ## Maximizing a second moment with time-dependent bounds -/

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

theorem either_order (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases Decidable.em (a ≤ b) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (by_reverse (fun t => h (weak t)))

theorem below_sum {a b : Int} (h : 0 ≤ b) : a ≤ a+b := by
  have t := add_bounds (refl a) h
  rw [Int.add_zero] at t
  exact t

theorem difference_positive {a b : Int} (h : b ≤ a) : 0 ≤ a-b := by
  change Int.NonNeg ((a-b)+0)
  rw [Int.add_zero]
  exact h

theorem cancel_prefix {a b c : Int} (h : a+b ≤ a+c) : b ≤ c := by
  have t := add_bounds h (refl (-a))
  rw [commute a, commute a, associate, associate c, cancel, Int.add_zero, Int.add_zero] at t
  exact t

theorem reverse {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  apply cancel_prefix (a := b+a)
  rw [Repair.rotate b a (-b), cancel, zero_add, associate, cancel, Int.add_zero]
  exact h

theorem negative {a : Int} (h : 0 ≤ a) : -a ≤ 0 := by
  have t := reverse h
  rw [Int.neg_zero] at t
  exact t

theorem positive {a : Int} (h : a ≤ 0) : 0 ≤ -a := by
  have t := reverse h
  rw [Int.neg_zero] at t
  exact t

theorem reverse_difference {a b c : Int} (h : a ≤ b) : c-b ≤ c-a :=
  add_bounds (refl c) (reverse h)

theorem sub_remove (a b : Int) : a - (a+b) = -b := by
  rw [Int.sub_eq_add_neg, neg_sum, ← associate, cancel, zero_add]

theorem sub_undo (a b : Int) : a-(a-b) = b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum, Int.neg_neg,
    ← associate, cancel, zero_add]

theorem sub_zero (a : Int) : a-0 = a := Int.add_zero a

theorem mul_one (a : Int) : a*1 = a := (swap _ _).trans (Int.one_mul _)

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

/-- For a span d between two pivot positions, charge measures the
quadratic deficit at displacement x from the left pivot. -/
def charge (d x : Int) := x*(d-x)

/-- The inequality is kept for every integral translate. At the requested
total the sharp translate is obtained by Euclidean division. -/
def Protected (d m c : Int) : Prop :=
  0 ≤ c ∧ ∀ q : Int, charge d (m-d*q) ≤ c

def Move (d x y : Int) : Prop :=
  ∀ m c : Int, Protected d m c → Protected d (m+x) (c+y)

theorem reflect_charge (d x : Int) : charge d (d-x) = charge d x := by
  unfold charge
  rw [sub_undo, swap]

theorem charge_negative (d x : Int) : charge d (-x) = -(x*(d+x)) := by
  rw [charge, neg_mul, Int.sub_eq_add_neg, Int.neg_neg]

theorem left_of_span {d x : Int} (hd : 0 ≤ d) (hx : 0 ≤ x) : charge d (-x) ≤ 0 := by
  rw [charge_negative]
  exact negative (product hx (positive_sum hd hx))

theorem initial {d : Int} (hd : 0 ≤ d) : Protected d 0 0 := by
  refine ⟨refl _, ?_⟩
  intro q
  rw [Int.sub_eq_add_neg, zero_add]
  cases q with
  | ofNat n => exact left_of_span hd (product hd (Int.natCast_nonneg n))
  | negSucc n =>
    change charge d (-(d * -(ofNat n + 1))) ≤ 0
    rw [mul_neg, Int.neg_neg, distribute, mul_one, ← reflect_charge,
      commute (d*ofNat n), sub_remove]
    exact left_of_span hd (product hd (Int.natCast_nonneg n))

theorem charge_pair (d x y : Int) :
    charge d (x+y) + (x*y + x*y) = charge d x + charge d y := by
  unfold charge
  rw [expand, add_four, ← distribute, swap x y, ← distribute, ← Repair.sub_twice, sub_add,
    Repair.sub_twice, commute x y, ← Repair.sub_twice, sub_add]

theorem charge_plus {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : Int) :
    charge d (x+y) ≤ charge d x + charge d y := by
  have t := product hx hy
  rw [← charge_pair]
  exact below_sum (positive_sum t t)

theorem charge_wrap {d x y : Int} (hx : x ≤ 0) (hy : y ≤ d) :
    charge d (x+y) ≤ charge d (x+d) + charge d y := by
  have t := charge_plus (positive hx) (difference_positive hy) d
  rw [← reflect_charge d (-x), show d- -x = x+d from by rw [Int.sub_eq_add_neg, Int.neg_neg, commute],
    reflect_charge d y] at t
  have e : -x + (d-y) = d-(x+y) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum, ← associate, commute (-x), associate]
  rw [e, reflect_charge] at t
  exact t

theorem interior {d x : Int} (hx : 0 ≤ x) (hd : x ≤ d) : Move d x (charge d x) := by
  intro m c h
  refine ⟨positive_sum h.1 (product hx (difference_positive hd)), ?_⟩
  intro q
  have z : m+x-d*q = (m-d*q)+x := Repair.rotate m x (-(d*q))
  rw [z]
  cases either_order 0 (m-d*q) with
  | inl a => exact FixedCut.trans (charge_plus a hx d) (add_bounds (h.2 q) (refl _))
  | inr a =>
    have t := h.2 (q-1)
    rw [mul_sub, mul_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum,
      Int.neg_neg, ← associate] at t
    exact FixedCut.trans (charge_wrap a hd) (add_bounds t (refl _))

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

theorem add_outside {d c x y : Int} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : charge d y ≤ c) :
    charge d (y+x) ≤ c + x*(d+x) := by
  cases either_order 0 y with
  | inl h =>
    apply FixedCut.trans (charge_plus h hx d)
    exact add_bounds hy (multiply (add_bounds (refl _) (FixedCut.trans (negative hx) hx)) hx)
  | inr h =>
    have u := reverse_difference (c := (y+x)*d) (square_nonnegative (y+x))
    rw [sub_zero, isq, ← mul_sub] at u
    have t := add_bounds h (refl x)
    rw [zero_add] at t
    have s := multiply t hd
    rw [swap, swap d] at s
    have p := add_bounds hc (multiply (below_sum hx) hx (a := d))
    rw [zero_add] at p
    exact FixedCut.trans u (FixedCut.trans s p)

theorem left_outside {d u : Int} (hd : 0 ≤ d) (hu : u ≤ 0) :
    Move d (-u) (-charge d u) := by
  have t := charge_negative d (-u)
  rw [Int.neg_neg] at t
  rw [t, Int.neg_neg]
  intro m c h
  have hx := positive hu
  refine ⟨positive_sum h.1 (product hx (positive_sum hd hx)), ?_⟩
  intro q
  rw [Int.sub_eq_add_neg, Repair.rotate]
  exact add_outside hd h.1 hx (h.2 q)

theorem right_outside {d u : Int} (hd : 0 ≤ d) (hu : d ≤ u) :
    Move d (-u) (-charge d u) := by
  have t : d-u = -(u-d) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum, Int.neg_neg, commute]
  rw [← reflect_charge d u, t, charge_negative, Int.neg_neg]
  intro m c h
  have hx := difference_positive hu
  refine ⟨positive_sum h.1 (product hx (positive_sum hd hx)), ?_⟩
  intro q
  have z := h.2 (q+1)
  rw [← reflect_charge] at z
  have p := add_outside hd h.1 hx z
  have s : d-(m-d*(q+1))+(u-d) = d-(m + -u-d*q) := by
    rw [distribute, mul_one, ← Repair.sub_twice, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      neg_sum, Int.neg_neg, ← associate, associate _ d, commute d (u-d), sub_add,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Repair.rotate m (-u), neg_sum (m+_) (-u), Int.neg_neg, associate]
  rw [s, reflect_charge] at p
  exact p

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

theorem scale_move {d x y : Int} (h : Move d x y) (n : Nat) :
    Move d (x * ofNat n) (y * ofNat n) := by
  induction n with
  | zero =>
    intro m c t
    rw [show ofNat 0 = 0 from rfl, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
    exact t
  | succ n ih =>
    intro m c t
    rw [show ofNat (n+1) = ofNat n + 1 from rfl, distribute, distribute, mul_one, mul_one,
      ← associate, ← associate c]
    exact h _ _ (ih _ _ t)

theorem move_down {d x y z : Int} (h : Move d (-x) (-y)) (hz : z ≤ 0) :
    Move d (x*z) (y*z) := by
  obtain ⟨n, e⟩ := natural_form (positive hz)
  have t := scale_move h n
  rw [← e, mul_neg, mul_neg, neg_mul, neg_mul, Int.neg_neg, Int.neg_neg] at t
  exact t

/-- All capacities count whole units. A lower endpoint may be negative. -/
def Valid (l : Nat → Int) (room : Nat → Nat) (n : Nat) (z : Nat → Int) : Prop :=
  ∀ k, k < n → l k ≤ z k ∧ z k ≤ l k + ofNat (room k)

def coord (i k : Nat) := ofNat k - ofNat i

def baseline (l : Nat → Int) (room : Nat → Nat) (i d k : Nat) : Int :=
  cond (decide (k < i ∨ i+d < k)) (l k + ofNat (room k)) (l k)

theorem outside {i d k : Nat} (l : Nat → Int) (room : Nat → Nat)
    (h : k < i ∨ i+d < k) : baseline l room i d k = l k + ofNat (room k) := by
  unfold baseline
  rw [decide_eq_true h]
  rfl

theorem between {i d k : Nat} (l : Nat → Int) (room : Nat → Nat)
    (h : i ≤ k ∧ k ≤ i+d) : baseline l room i d k = l k := by
  have t : ¬(k < i ∨ i+d < k) := fun z =>
    Or.elim z (Nat.not_lt_of_le h.1) (Nat.not_lt_of_le h.2)
  unfold baseline
  rw [decide_eq_false t]
  rfl

theorem bounded {i d k : Nat} (h : ¬(k < i ∨ i+d < k)) : i ≤ k ∧ k ≤ i+d :=
  ⟨Nat.le_of_not_lt (fun t => h (Or.inl t)), Nat.le_of_not_lt (fun t => h (Or.inr t))⟩

theorem sub_bound {a b c : Int} (h : a ≤ b+c) : a-c ≤ b := by
  have t := add_bounds h (refl (-c))
  rw [associate, cancel, Int.add_zero] at t
  exact t

theorem single_move {l z : Nat → Int} {room : Nat → Nat} {n k : Nat}
    (i d : Nat) (h : Valid l room n z) (hk : k < n) :
    Move (ofNat d)
      (coord i k * (z k - baseline l room i d k))
      (charge (ofNat d) (coord i k) * (z k - baseline l room i d k)) := by
  cases Decidable.em (k < i ∨ i+d < k) with
  | inl t =>
    rw [outside l room t]
    apply move_down
    · cases t with
      | inl a =>
        apply left_outside (Int.natCast_nonneg d)
        apply sub_bound
        rw [zero_add]
        exact (Words.naturalLE _ _).mp (Nat.le_of_lt a)
      | inr a =>
        apply right_outside (Int.natCast_nonneg d)
        have v := add_bounds ((Words.naturalLE _ _).mp (Nat.le_of_lt a)) (refl (-ofNat i))
        change ofNat i + ofNat d + -ofNat i ≤ coord i k at v
        rw [Repair.rotate, cancel, zero_add] at v
        exact v
    · apply sub_bound
      rw [zero_add]
      exact (h k hk).2
  | inr t =>
    have w := bounded t
    rw [between l room w]
    obtain ⟨a,e⟩ := natural_form (difference_positive (h k hk).1)
    rw [e]
    apply scale_move
    apply interior (difference_positive ((Words.naturalLE _ _).mp w.1))
    apply sub_bound
    rw [commute]
    exact (Words.naturalLE _ _).mp w.2

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

def score (f x : Nat → Int) (n : Nat) := accum (fun k => f k * x k) n

def cost (i d k : Nat) := charge (ofNat d) (coord i k)

theorem score_update (f x : Nat → Int) {i : Nat} (a : Int) {n : Nat} (hi : i < n) :
    score f (Repair.addAt x i a) n = score f x n + f i * a := by
  let y (k : Nat) := f k * x k
  have t : ∀ k, f k * Repair.addAt x i a k = Repair.addAt y i (f i*a) k := by
    intro k
    cases Decidable.em (k = i) with
    | inl e =>
      subst k
      rw [Repair.add_at, Repair.add_at, distribute]
    | inr e =>
      rw [Repair.unchanged e, Repair.unchanged e]
  exact ((Repair.agree t n).1).trans (Repair.after y _ hi).1

theorem score_succ (f x : Nat → Int) (n : Nat) :
    score f x (n+1) = score f x n + f n * x n := rfl

/-- Each prefix has nonnegative excess cost. Its excess also bounds the
charge for every integral translate of its excess first moment. -/
theorem prefix_charge {l z : Nat → Int} {room : Nat → Nat} {n : Nat}
    (i d : Nat) (h : Valid l room n z) :
    Protected (ofNat d)
      (score (coord i) z n - score (coord i) (baseline l room i d) n)
      (score (cost i d) z n - score (cost i d) (baseline l room i d) n) := by
  induction n with
  | zero => exact initial (Int.natCast_nonneg d)
  | succ n ih =>
    have u := ih (fun k e => h k (Nat.lt_succ_of_lt e))
    have v := single_move i d h (Nat.lt_succ_self n) _ _ u
    rw [mul_sub, mul_sub, Repair.subtract_pair, Repair.subtract_pair] at v
    exact v

theorem score_center (x : Nat → Int) (i n : Nat) :
    score (coord i) x n = score ofNat x n - ofNat i * accum x n := by
  induction n with
  | zero =>
    change 0 = 0 - ofNat i * 0
    rw [Int.mul_zero]
    rfl
  | succ n ih =>
    rw [score_succ, score_succ ofNat, ih, coord, sub_mul, Repair.subtract_pair,
      ← distribute]
    rfl

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

def unit : Nat → Nat
  | 0 => 0
  | _+1 => 1

def rounded (d v : Nat) := v/d + unit (v%d)

theorem erase_factor {d x y : Nat} (hd : 0 < d) (e : d*x ≤ d*y) : x ≤ y :=
  Nat.le_of_not_gt (fun t => Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left t hd) e)

theorem rounded_low {d : Nat} (v : Nat) (hd : 0 < d) : v ≤ d*rounded d v := by
  have t := Words.splitNat v d hd
  rw [rounded, Nat.mul_add, Nat.add_comm]
  apply Nat.le_trans (Nat.le_of_eq t.symm)
  apply Nat.add_le_add_right
  have z := Nat.mod_lt v hd
  cases h : v%d with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [h] at z
    rw [unit, Nat.mul_one]
    exact Nat.le_of_lt z

theorem rounded_high {d v t : Nat} (hd : 0 < d) (hv : v ≤ d*t) : rounded d v ≤ t := by
  have z := Nat.le_trans (Nat.le_of_eq (Words.splitNat v d hd)) hv
  rw [rounded]
  cases h : v%d with
  | zero => exact erase_factor hd (Nat.le_trans (Nat.le_add_left _ _) z)
  | succ k =>
    rw [h] at z
    change v/d < t
    apply Nat.lt_of_not_ge
    intro ht
    apply Nat.not_le_of_gt (Nat.lt_succ_self (d*(v/d)))
    exact Nat.le_trans (by rw [Nat.add_comm (k+1)]; exact Nat.add_le_add_left (Nat.succ_pos k) _)
      (Nat.le_trans z (Nat.mul_le_mul_left d ht))

/-- The arithmetic tests used at a pair of pivots. The two remainders t
and v count units and first moment measured from the left pivot. -/
structure Guards (room : Nat → Nat) (n i d t v : Nat) : Prop where
  span : 0 < d
  endPoint : i+d < n
  moment : v ≤ d*t
  right : v ≤ d*room (i+d)
  left : d*t-v ≤ d*room i
  repair : 0 < v%d → 0 < room (i+v%d)

theorem guard_bounds {room : Nat → Nat} {n i d t v : Nat} (g : Guards room n i d t v) :
    rounded d v ≤ t ∧ v/d ≤ room (i+d) ∧ t-rounded d v ≤ room i := by
  refine ⟨rounded_high g.span g.moment,
    Nat.le_trans (Nat.le_add_right _ _) (rounded_high g.span g.right), ?_⟩
  apply Bounded.sub_le
  apply erase_factor g.span
  rw [Nat.mul_add]
  exact Nat.le_trans (Bounded.le_sum g.left) (Nat.add_le_add_left (rounded_low v g.span) _)

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

def ends (l : Nat → Int) (room : Nat → Nat) (i d t v : Nat) :=
  Repair.addAt (Repair.addAt (baseline l room i d) i (ofNat (t-rounded d v)))
    (i+d) (ofNat (v/d))

/-- With a nonzero residue one unit goes to the unique interior slot at
the required offset. Otherwise this final update adds zero. -/
def output (l : Nat → Int) (room : Nat → Nat) (i d t v : Nat) :=
  Repair.addAt (ends l room i d t v) (i+v%d) (ofNat (unit (v%d)))

theorem start_valid (l : Nat → Int) (room : Nat → Nat) (n i d : Nat) :
    Valid l room n (baseline l room i d) := by
  intro k _
  have s : l k ≤ l k + ofNat (room k) := below_sum (Int.natCast_nonneg _)
  cases Decidable.em (k < i ∨ i+d < k) with
  | inl t =>
    rw [outside l room t]
    exact ⟨s,refl _⟩
  | inr t =>
    rw [between l room (bounded t)]
    exact ⟨refl _,s⟩

theorem load {l x : Nat → Int} {room : Nat → Nat} {n i a : Nat}
    (h : Valid l room n x) (hi : x i = l i) (ha : a ≤ room i) :
    Valid l room n (Repair.addAt x i (ofNat a)) := by
  intro k hk
  cases Decidable.em (k = i) with
  | inl e =>
    subst k
    rw [Repair.add_at, hi]
    exact ⟨below_sum (Int.natCast_nonneg _), add_bounds (refl _) ((Words.naturalLE _ _).mp ha)⟩
  | inr e =>
    rw [Repair.unchanged e]
    exact h k hk

theorem valid (l : Nat → Int) {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) : Valid l room n (output l room i d t v) := by
  have b := guard_bounds g
  have p := Nat.lt_add_of_pos_right (n := i) g.span
  have e : Valid l room n (ends l room i d t v) := by
    apply load _ _ b.2.1
    · apply load (start_valid _ _ _ _ _) _ b.2.2
      exact between _ _ ⟨Nat.le_refl _,Nat.le_of_lt p⟩
    · rw [Repair.unchanged (Ne.symm (Nat.ne_of_lt p))]
      exact between _ _ ⟨Nat.le_of_lt p,Nat.le_refl _⟩
  cases Nat.eq_zero_or_pos (v%d) with
  | inl z =>
    intro k hk
    rw [output, z, unit, show ofNat 0 = 0 from rfl, Repair.add_zero]
    exact e k hk
  | inr z =>
    apply load e
    · have a := Nat.lt_add_of_pos_right (n := i) z
      have u := Nat.add_lt_add_left (Nat.mod_lt v g.span) i
      rw [ends, Repair.unchanged (Nat.ne_of_lt u),
        Repair.unchanged (Ne.symm (Nat.ne_of_lt a))]
      exact between _ _ ⟨Nat.le_of_lt a,Nat.le_of_lt u⟩
    · have r : unit (v%d) = 1 := by
        cases h : v%d with
        | zero => rw [h] at z; exact False.elim (Nat.lt_irrefl _ z)
        | succ k => rfl
      rw [r]
      exact g.repair z

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

theorem slots {room : Nat → Nat} {n i d t v : Nat} (g : Guards room n i d t v) :
    i < n ∧ i+v%d < n :=
  ⟨Nat.lt_trans (Nat.lt_add_of_pos_right g.span) g.endPoint,
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mod_lt v g.span) i) g.endPoint⟩

theorem units (l : Nat → Int) {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) :
    accum (output l room i d t v) n = accum (baseline l room i d) n + ofNat t := by
  rw [output, ends, (Repair.after _ _ (slots g).2).1,
    (Repair.after _ _ g.endPoint).1, (Repair.after _ _ (slots g).1).1,
    associate, associate]
  exact congrArg (fun x => accum (baseline l room i d) n + ofNat x)
    (Bounded.restore (guard_bounds g).1)

theorem shift (i s : Nat) : coord i (i+s) = ofNat s := by
  change ofNat i + ofNat s - ofNat i = ofNat s
  rw [commute, add_sub]

theorem apply_unit (f : Nat → Int) (i r : Nat) (h : f i = 0) :
    f (i+r) * ofNat (unit r) = f (i+r) := by
  cases r with
  | zero =>
    change f i * 0 = f i
    rw [Int.mul_zero,h]
  | succ k => exact mul_one _

theorem relative (l f : Nat → Int) {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) (h : f i = 0) :
    score f (output l room i d t v) n =
      score f (baseline l room i d) n + (f (i+d) * ofNat (v/d) + f (i+v%d)) := by
  rw [output, ends, score_update _ _ _ (slots g).2,
    score_update _ _ _ g.endPoint, score_update _ _ _ (slots g).1,
    h, zero_mul, Int.add_zero, apply_unit _ _ _ h, associate]

theorem centered (l : Nat → Int) {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) :
    score (coord i) (output l room i d t v) n =
      score (coord i) (baseline l room i d) n + ofNat v := by
  rw [relative l _ g (shift i 0), shift, shift, commute (ofNat d * _)]
  exact congrArg (fun x => score (coord i) (baseline l room i d) n + ofNat x)
    (Words.splitNat v d g.span)

theorem first (l : Nat → Int) {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) :
    score ofNat (output l room i d t v) n =
      score ofNat (baseline l room i d) n + (ofNat i * ofNat t + ofNat v) := by
  have h := centered l g
  rw [score_center, score_center, units l g, distribute] at h
  have b := sub_eq.mp h
  rw [associate, commute (ofNat v), ← associate, ← associate, sub_add, associate] at b
  exact b

theorem cost_at (i d a : Nat) :
    cost i d (i+a) = charge (ofNat d) (ofNat a) := by
  rw [cost, shift]

theorem exact_cost (l : Nat → Int) {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) :
    score (cost i d) (output l room i d t v) n =
      score (cost i d) (baseline l room i d) n + charge (ofNat d) (ofNat (v%d)) := by
  have h : cost i d i = 0 := by
    rw [cost, coord, Repair.difference_zero, charge, zero_mul]
  have z : charge (ofNat d) (ofNat d) = 0 := by
    rw [charge, Repair.difference_zero, Int.mul_zero]
  rw [relative l _ g h, cost_at, cost_at, z, zero_mul, zero_add]

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

theorem compare_cost {l z : Nat → Int} {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) (h : Valid l room n z)
    (ht : accum z n = accum (output l room i d t v) n)
    (hm : score ofNat z n = score ofNat (output l room i d t v) n) :
    score (cost i d) (output l room i d t v) n ≤ score (cost i d) z n := by
  have e : score (coord i) z n = score (coord i) (output l room i d t v) n := by
    rw [score_center, score_center, ht, hm]
  have s := (prefix_charge i d h).2 (ofNat (v/d))
  have b : ofNat v - ofNat d * ofNat (v/d) = ofNat (v%d) :=
    sub_eq.mpr (congrArg ofNat (Words.splitNat v d g.span).symm)
  rw [e, centered l g, commute, add_sub, b] at s
  rw [exact_cost l g, commute]
  have a := add_bounds s (refl (score (cost i d) (baseline l room i d) n))
  rw [sub_add] at a
  exact a

theorem square_sum (b a : Int) :
    isq (b+a) = isq b + (b*a + b*a) + isq a := by
  unfold isq
  rw [expand, distribute, distribute, swap a b, ← associate, associate (b*b)]

theorem square_product (a u : Int) : isq (a*u) = isq a * isq u := by
  unfold isq
  rw [group, ← group u, swap u a, group a u, group a a]

theorem square_charge (d u : Int) : isq u + charge d u = d*u := by
  rw [charge, isq, ← distribute, commute u, sub_add, swap]

def slope (d a b : Int) := b*a + b*a + isq a*d

theorem affine_identity (d a b u : Int) :
    isq (b+a*u) + isq a * charge d u = isq b + slope d a b * u := by
  rw [square_sum, square_product, associate, ← distribute (isq a), square_charge,
    slope, expand, expand, group b, group (isq a), associate]

def squareLine (a b : Int) (k : Nat) := isq (b + a*ofNat k)

theorem at_slot (i d k : Nat) (a b : Int) :
    squareLine a b k + isq a * cost i d k =
    isq (b+a*ofNat i) + slope (ofNat d) a (b+a*ofNat i) * coord i k := by
  rw [← affine_identity, squareLine, associate, ← distribute, coord,
    commute (ofNat i), sub_add]
  rfl

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

theorem balance (i d : Nat) (a b : Int) (z : Nat → Int) (n : Nat) :
    score (squareLine a b) z n + isq a * score (cost i d) z n =
    isq (b+a*ofNat i) * accum z n +
      slope (ofNat d) a (b+a*ofNat i) * score (coord i) z n := by
  induction n with
  | zero =>
    change 0 + isq a * 0 =
      isq (b+a*ofNat i) * 0 + slope (ofNat d) a (b+a*ofNat i) * 0
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]
  | succ n ih =>
    rw [score_succ, score_succ, accum, score_succ, distribute (isq a),
      distribute (isq _), distribute (slope _ _ _), add_four, ih, add_four (isq _ * _) (isq _ * z n),
      ← group (isq a), ← expand, at_slot, expand, group (slope _ _ _)]

/-- A successful pair of pivots simultaneously maximizes every squared
affine weight among all integer rows with the same two moments. The
capacities may differ at each position and may vanish. -/
theorem maximum {l z : Nat → Int} {room : Nat → Nat} {n i d t v : Nat}
    (g : Guards room n i d t v) (h : Valid l room n z)
    (ht : accum z n = accum (output l room i d t v) n)
    (hm : score ofNat z n = score ofNat (output l room i d t v) n)
    (a b : Int) :
    score (squareLine a b) z n ≤ score (squareLine a b) (output l room i d t v) n := by
  have p := compare_cost g h ht hm
  let y := output l room i d t v
  have e : score (coord i) z n = score (coord i) y n := by
    rw [score_center, score_center, ht, hm]
  have s := balance i d a b z n
  rw [ht, e, ← balance] at s
  apply cancel_prefix (a := isq a * score (cost i d) y n)
  rw [commute, commute (isq a * _) (score _ y n), ← s]
  exact add_bounds (refl _) (multiply p (square_nonnegative a))

/-- Evaluate the centered weights
2k-31 by specializing the affine family. -/
theorem weight_score (z : Nat → Int) (n : Nat) :
    score (fun k => isq (weight k)) z n = score (squareLine 2 (-31)) z n := by
  unfold score
  refine (Repair.agree ?_ n).1
  intro k
  change isq (weight k) * z k = squareLine 2 (-31) k * z k
  rw [weight, Int.sub_eq_add_neg, commute]
  rfl

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

def stock (room : Nat → Nat) (k : Nat) := ofNat (room k)

theorem left_prefix (l f : Nat → Int) (room : Nat → Nat) (i d : Nat)
    {k : Nat} (h : k ≤ i) :
    score f (baseline l room i d) k = score f l k + score f (stock room) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [score_succ, score_succ f l, score_succ f (stock room), ih (Nat.le_of_succ_le h),
      outside l room (Or.inl h), distribute, add_four]
    rfl

theorem middle_prefix (l f : Nat → Int) (room : Nat → Nat) (i d : Nat)
    {k : Nat} (a : i ≤ k) (b : k ≤ i+d+1) :
    score f (baseline l room i d) k = score f l k + score f (stock room) i := by
  induction a with
  | refl => exact left_prefix l f room i d (Nat.le_refl i)
  | @step k h ih =>
    rw [score_succ, score_succ f l, ih (Nat.le_of_succ_le b),
      between l room ⟨h,Nat.le_of_succ_le_succ b⟩, Repair.rotate]

theorem right_prefix (l f : Nat → Int) (room : Nat → Nat) (i d : Nat)
    {n : Nat} (h : i+d < n) :
    score f (baseline l room i d) n =
      score f l n + score f (stock room) i + score f (stock room) n -
        score f (stock room) (i+d+1) := by
  induction h with
  | refl =>
    rw [add_sub]
    exact middle_prefix l f room i d
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) (Nat.le_refl _)
  | @step k h ih =>
    rw [score_succ, score_succ f l, score_succ f (stock room), ih,
      outside l room (Or.inr h), distribute, Int.sub_eq_add_neg, Repair.rotate,
      add_four _ (score f (stock room) k), Repair.rotate (score f l k)]
    rfl

/-- This is the target after subtracting the lower bounds and the two
full tails via the prefix arrays. -/
def pending (f l : Nat → Int) (room : Nat → Nat) (n i d : Nat) (target : Int) :=
  target - score f l n - score f (stock room) i - score f (stock room) n +
    score f (stock room) (i+d+1)

theorem after_tails (l f : Nat → Int) (room : Nat → Nat) (i d : Nat)
    {n : Nat} (h : i+d < n) (target : Int) :
    pending f l room n i d target = target - score f (baseline l room i d) n := by
  rw [right_prefix l f room i d h, pending, Repair.sub_twice target, Repair.sub_twice target,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_sum _ (-score _ _ _), Int.neg_neg,
    associate]

theorem unit_score (x : Nat → Int) (n : Nat) : score (fun _ => 1) x n = accum x n := by
  unfold score
  exact (Repair.agree (fun i => Int.one_mul (x i)) n).1

end GFold.Pivot

namespace GFold.Pivot

open Grid FixedCut
open Int (ofNat)

structure Choice (l : Nat → Int) (room : Nat → Nat) (n i d t v : Nat) (s m : Int)
    : Prop extends Guards room n i d t v where
  total : pending (fun _ => 1) l room n i d s = ofNat t
  index : pending ofNat l room n i d m - ofNat i * ofNat t = ofNat v

theorem solve_total {l : Nat → Int} {room : Nat → Nat} {n i d t v : Nat} {s m : Int}
    (c : Choice l room n i d t v s m) :
    accum (output l room i d t v) n = s := by
  have a := c.total
  rw [after_tails _ _ _ _ _ c.endPoint, unit_score] at a
  rw [units l c.toGuards, commute]
  exact (sub_eq.mp a).symm

theorem solve_index {l : Nat → Int} {room : Nat → Nat} {n i d t v : Nat} {s m : Int}
    (c : Choice l room n i d t v s m) :
    score ofNat (output l room i d t v) n = m := by
  have a := sub_eq.mp c.index
  rw [after_tails _ _ _ _ _ c.endPoint, commute (ofNat v)] at a
  rw [first l c.toGuards, commute]
  exact (sub_eq.mp a).symm

/-- The selected row belongs to its box, attains the two targets and
maximizes every squared affine objective. -/
theorem optimal {l : Nat → Int} {room : Nat → Nat} {n i d t v : Nat} {s m : Int}
    (c : Choice l room n i d t v s m) :
    Valid l room n (output l room i d t v) ∧
    accum (output l room i d t v) n = s ∧
    score ofNat (output l room i d t v) n = m ∧
    ∀ z, Valid l room n z → accum z n = s → score ofNat z n = m →
      ∀ a b, score (squareLine a b) z n ≤ score (squareLine a b) (output l room i d t v) n :=
  ⟨valid l c.toGuards, solve_total c, solve_index c,
    fun _ h e f => maximum c.toGuards h (e.trans (solve_total c).symm)
      (f.trans (solve_index c).symm)⟩

theorem index_moment (x : Nat → Int) (n : Nat) :
    moment x n = 2*score ofNat x n - 31*accum x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change moment x n + weight n*x n =
      2*(score ofNat x n + ofNat n*x n) - 31*(accum x n + x n)
    rw [ih, weight, sub_mul, group, Repair.subtract_pair, ← distribute, ← distribute]

def Target (s : Int) := Int.tdiv (31*s) 2

theorem even_target {s : Int} (e : Int.tmod s 2 = 0) : 2*Target s = 31*s := by
  have h : s = 2*Int.tdiv s 2 := (exact_factor (d := 2) (by decide) e).symm
  have t : 31*s = 2*(31*Int.tdiv s 2) := by
    rw [← group 2, swap 2, group 31, ← h]
  rw [Target, t]
  exact congrArg (fun x => 2*x) (recover_factor _ (d := 2) (by decide))

theorem resolve_index {z : Nat → Int} {n : Nat} {s : Int}
    (h : accum z n = s) (e : moment z n = 0) : score ofNat z n = Target s := by
  rw [index_moment, h] at e
  have b := sub_eq.mp e
  rw [zero_add] at b
  rw [Target, ← b]
  exact (recover_factor _ (d := 2) (by decide)).symm

/-- For 32 intervals the vertical target has zero centered moment.
Its requested total is even by the endpoint lattice condition. -/
theorem vertical {l : Nat → Int} {room : Nat → Nat} {i d t v : Nat} {s : Int}
    (e : Int.tmod s 2 = 0) (c : Choice l room 32 i d t v s (Target s)) :
    Valid l room 32 (output l room i d t v) ∧ accum (output l room i d t v) 32 = s ∧
    moment (output l room i d t v) 32 = 0 ∧
    ∀ z, Valid l room 32 z → accum z 32 = s → moment z 32 = 0 →
      score (fun k => isq (weight k)) z 32 ≤
        score (fun k => isq (weight k)) (output l room i d t v) 32 := by
  obtain ⟨h, p, q, f⟩ := optimal c
  refine ⟨h, p, ?_, ?_⟩
  · rw [index_moment, p, q, even_target e, Repair.difference_zero]
  · intro z hz a b
    rw [weight_score, weight_score]
    exact f z hz a (resolve_index a b) 2 (-31)

end GFold.Pivot

/-! ## The last accepted millimetre-per-second sample -/

namespace GFold.Affine

def lastControls : List Pulse :=
  [⟨⟨747637,-823139,19969016⟩,19999953⟩,
   ⟨⟨747715,-786645,19970487⟩,19999956⟩,
   ⟨⟨747752,-750144,19971893⟩,19999959⟩,
   ⟨⟨747801,-713636,19973231⟩,19999961⟩,
   ⟨⟨382564,-346146,10211011⟩,10224037⟩,
   ⟨⟨321665,-275527,8591727⟩,8602160⟩,
   ⟨⟨321678,-259815,8592217⟩,8602161⟩,
   ⟨⟨321699,-244101,8592678⟩,8602162⟩,
   ⟨⟨321729,-228385,8593110⟩,8602164⟩,
   ⟨⟨321738,-212666,8593513⟩,8602163⟩,
   ⟨⟨321755,-196946,8593888⟩,8602164⟩,
   ⟨⟨340047,-191519,9082543⟩,9090924⟩,
   ⟨⟨340053,-174901,9082878⟩,9090924⟩,
   ⟨⟨340075,-158281,9083183⟩,9090925⟩,
   ⟨⟨340086,-141660,9083457⟩,9090925⟩,
   ⟨⟨340087,-125037,9083701⟩,9090925⟩,
   ⟨⟨340103,-108413,9083915⟩,9090926⟩,
   ⟨⟨340108,-91788,9084098⟩,9090926⟩,
   ⟨⟨340102,-75162,9084250⟩,9090925⟩,
   ⟨⟨340112,-58534,9084373⟩,9090926⟩,
   ⟨⟨340110,-41908,9084465⟩,9090926⟩,
   ⟨⟨340123,-25279,9084526⟩,9090926⟩,
   ⟨⟨340124,-8652,9084556⟩,9090925⟩,
   ⟨⟨340114,7977,9084557⟩,9090925⟩,
   ⟨⟨340119,24606,9084527⟩,9090925⟩,
   ⟨⟨340112,41233,9084467⟩,9090925⟩,
   ⟨⟨340120,57861,9084375⟩,9090924⟩,
   ⟨⟨340117,74487,9084254⟩,9090924⟩,
   ⟨⟨392480,105085,10477039⟩,10484915⟩,
   ⟨⟨840711,266319,22454572⟩,22471883⟩,
   ⟨⟨840684,307413,22454047⟩,22471882⟩,
   ⟨⟨840680,348503,22453446⟩,22471881⟩]

def lastCert : CertPacket :=
  ⟨{benchmarkProblem with v0 := ⟨-70000000,24024000,-300000000⟩},
    readPulse lastControls,⟨37411,-12839,999217⟩⟩

theorem lastResults :
    Replayed lastCert edgeEnds 374283127 11601616861888000 false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GFold.Affine

/-! ## Global limits on certificates for lateral diversions -/

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

theorem right_mul {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c := by
  rw [swap, swap b]
  exact multiply h hc

theorem square_bound {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : isq a ≤ isq b :=
  FixedCut.trans (multiply h ha) (right_mul h (FixedCut.trans ha h))

theorem below {a b : Int} (h : a < b) : a ≤ b-1 := by
  have t := add_bounds (show a+1 ≤ b from h) (refl (-1))
  rw [associate, cancel, Int.add_zero] at t
  exact t

theorem before {a b : Int} (h : a+1 ≤ b) : a < b := h

theorem drop_one {a b : Int} (h : a < b) : a+1 ≤ b := h

theorem strict_upper {a b c : Int} (h : a ≤ b) (e : b < c) : a < c := by
  exact FixedCut.trans (add_bounds h (refl 1)) (drop_one e)

theorem strict_lower {a b c : Int} (h : a < b) (e : b ≤ c) : a < c :=
  FixedCut.trans (drop_one h) e

theorem positive_difference {a b : Int} (h : a < b) : 0 < b-a := by
  have t := add_bounds (drop_one h) (refl (-a))
  rw [Repair.rotate, cancel, zero_add] at t
  exact t

theorem negative_multiple {x y z : Int} (v : y ≤ x) (h : z ≤ 0) : z*x ≤ z*y := by
  have t := Pivot.reverse (multiply v (Pivot.positive h))
  rw [neg_mul, neg_mul, Int.neg_neg, Int.neg_neg] at t
  exact t

abbrev Short (x : Vec3 Int) (s : Int) := 0 < s ∧ idot x x ≤ isq s

theorem support_bound {x u : Vec3 Int} {r s : Int} (h : Short x r) (g : Short u s) :
    idot x u ≤ r*s := by
  have t := support g.1 g.2 x r
  have f := right_mul (add_bounds (refl (isq r)) h.2) (weak g.1)
  rw [Repair.double, isq, ← group 2, group (2*r)] at f
  exact remove_factor (positive_product (by decide : (0 : Int) < 2) h.1)
    (FixedCut.trans t f)

def turn (side : Bool) (x : Vec3 Int) := if side then Affine.reverseSide x else x

theorem turn_dot (s : Bool) (u v : Vec3 Int) : idot (turn s u) (turn s v) = idot u v := by
  cases s with
  | false => rfl
  | true =>
    change u.x*v.x + -u.y * -v.y + u.z*v.z = _
    rw [neg_mul, mul_neg, Int.neg_neg]
    rfl

theorem turn_swap (s : Bool) (u v : Vec3 Int) : idot (turn s u) v = idot u (turn s v) := by
  cases s with
  | false => rfl
  | true =>
    change u.x*v.x + -u.y * v.y + u.z*v.z = u.x*v.x + u.y * -v.y + u.z*v.z
    rw [neg_mul, mul_neg]

theorem turn_add (s : Bool) (u v : Vec3 Int) :
    turn s (plus u v) = plus (turn s u) (turn s v) := by
  cases s with
  | false => rfl
  | true =>
    change Vec3.mk (u.x+v.x) (-(u.y+v.y)) (u.z+v.z) = _
    rw [neg_sum]
    rfl

theorem turn_scale (s : Bool) (u : Vec3 Int) (t : Int) :
    turn s (times t u) = times t (turn s u) := by
  cases s with
  | false => rfl
  | true =>
    change Vec3.mk (t*u.x) (-(t*u.y)) (t*u.z) = _
    rw [← mul_neg]
    rfl

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

/-- t is the magnitude of the signed y impulse in specific-thrust ticks.
The corresponding initial velocity is 5t velocity ticks in magnitude. -/
def axis (t : Int) : Vec3 Int := ⟨14000000,-t,373920000⟩
def twist (t : Int) : Vec3 Int := ⟨0,32*t,0⟩

def lateral (v : Int) : FlightProblem :=
  {benchmarkProblem with v0 := ⟨-70000000,v,-300000000⟩}

def velocity (s : Bool) (t : Int) : Int := if s then -(5*t) else 5*t

structure Scene (c : CertPacket) (s : Bool) (t : Int) : Prop where
  hold : HoldChecked c
  problem : c.problem = lateral (velocity s t)

theorem signed_rows (s : Bool) (t : Int) :
    demand (lateral (velocity s t)) = turn s (axis t) ∧
    firstMoment (lateral (velocity s t)) = turn s (twist t) := by
  have x (a : Int) : Int.tdiv (5*a) 5 = a := recover_factor a (d := 5) (by decide)
  have y (a : Int) : Int.tdiv (160*(5*a)) 25 = 32*a := by
    rw [← group, show (160 : Int)*5 = 25*32 from rfl, group]
    exact recover_factor _ (d := 25) (by decide)
  have e (v : Int) :
      demand (lateral v) = Vec3.mk 14000000 (Int.tdiv (-v) 5) 373920000 ∧
      firstMoment (lateral v) = Vec3.mk 0 (Int.tdiv (160*v) 25) 0 := by
    have a : impulse v 0 = -v := zero_add _
    have b : offset 0 v = 160*v := zero_add _
    unfold demand firstMoment lateral
    dsimp only [benchmarkProblem]
    rw [a,b]
    exact ⟨rfl,rfl⟩
  rw [(e _).1, (e _).2]
  cases s with
  | false =>
    change Vec3.mk 14000000 (Int.tdiv (-(5*t)) 5) 373920000 = axis t ∧
      Vec3.mk 0 (Int.tdiv (160*(5*t)) 25) 0 = twist t
    rw [← mul_neg, x, y]
    exact ⟨rfl,rfl⟩
  | true =>
    change Vec3.mk 14000000 (Int.tdiv (- -(5*t)) 5) 373920000 =
      Vec3.mk 14000000 (- -t) 373920000 ∧
      Vec3.mk 0 (Int.tdiv (160* -(5*t)) 25) 0 = Vec3.mk 0 (-(32*t)) 0
    rw [Int.neg_neg, Int.neg_neg, x, ← mul_neg 5, y, mul_neg]
    exact ⟨rfl,rfl⟩

theorem rows {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t) :
    total c 32 = turn s (axis t) ∧ centered c 32 = turn s (twist t) := by
  have p := totals h.hold.basic
  rw [h.problem, (signed_rows s t).1, (signed_rows s t).2] at p
  exact p

theorem labelled {c : CertPacket} {v : Int} (h : HoldChecked c) (p : c.problem = lateral v)
    (wide : 24028000 ≤ v ∨ v ≤ -24028000) :
    ∃ s t, 4805600 ≤ t ∧ Scene c s t := by
  let a := accum (fun k => (c.control k).u.y) 32
  have z := ((endpoint_equations c).mp ⟨h.basic.finish.1,h.basic.finish.2.1⟩).2.1.1
  rw [p] at z
  change 0 + -v = 5*a at z
  rw [zero_add] at z
  have w : v = -(5*a) := (Int.neg_neg _).symm.trans (congrArg Neg.neg z)
  cases wide with
  | inl e =>
    rw [← mul_neg] at w
    rw [w] at e p
    exact ⟨false,-a,remove_factor (by decide : (0 : Int) < 5) e,h,p⟩
  | inr e =>
    have b := Pivot.reverse e
    rw [z] at b
    rw [w] at p
    exact ⟨true,a,remove_factor (by decide : (0 : Int) < 5) b,h,p⟩

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

theorem pulse_short {c : CertPacket} (h : Checked c) {k : Nat} (hk : k < 32) :
    Short (c.control k).u (c.control k).sigma :=
  ⟨(h.interval k hk).1.2.1, (h.interval k hk).1.2.2.2.1⟩

theorem tilt {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {n : Nat} (hn : n ≤ 32) : 966 * (state c n).fuel ≤ 1000 * (total c n).z := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    have u := (h.hold.basic.interval n hn).2.1.1
    rw [h.problem] at u
    change 966 * ((state c n).fuel + (c.control n).sigma) ≤
      1000 * ((total c n).z + (c.control n).u.z)
    rw [distribute, distribute]
    exact add_bounds (ih (Nat.le_of_succ_le hn)) u

theorem burn_ceiling {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t) :
    966 * (state c 32).fuel ≤ 1000 * 373920000 := by
  have a := tilt h (Nat.le_refl 32)
  rw [(rows h).1] at a
  cases s <;> exact a

theorem fuel_grows {c : CertPacket} (h : Checked c) {j n : Nat}
    (hj : j ≤ n) (hn : n ≤ 32) : (state c j).fuel ≤ (state c n).fuel := by
  induction hj with
  | refl => exact refl _
  | @step n _ ih =>
    exact FixedCut.trans (ih (Nat.le_of_succ_le hn))
      (Pivot.below_sum (weak (pulse_short h hn).1))

theorem small_prefix {c : CertPacket} (h : Checked c) {n : Nat} (hn : n ≤ 32) :
    (state c n).fuel ≤ ofNat n * 25000000 := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [show ofNat (n+1) = ofNat n + 1 from rfl, expand, Int.one_mul]
    exact add_bounds (ih (Nat.le_of_succ_le hn)) (h.interval n hn).1.2.2.1

theorem total_bound {c : CertPacket} (h : Checked c) {n : Nat} (hn : n ≤ 32)
    {u : Vec3 Int} {r : Int} (p : Short u r) :
    idot u (total c n) ≤ r * (state c n).fuel := by
  induction n with
  | zero =>
    change idot u ⟨0,0,0⟩ ≤ r*0
    rw [dot_zero, Int.mul_zero]
    exact refl _
  | succ n ih =>
    change idot u (plus (total c n) (c.control n).u) ≤
      r * ((state c n).fuel + (c.control n).sigma)
    rw [dot_plus, distribute]
    exact add_bounds (ih (Nat.le_of_succ_le hn)) (support_bound p (pulse_short h hn))

theorem turn_short {u : Vec3 Int} {r : Int} (s : Bool) (p : Short u r) :
    Short (turn s u) r := by
  refine ⟨p.1, ?_⟩
  rw [turn_dot]
  exact p.2

/-- Above 125 m/s the tilt constraint alone prevents the required impulse. -/
theorem tilt_limit {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    (ht : 100000000 ≤ t) : False := by
  have p : Short (axis 100000000) 387314042 := ⟨by decide,by decide⟩
  have v := total_bound h.hold.basic (Nat.le_refl 32) (turn_short s p)
  rw [(rows h).1, turn_dot] at v
  have a : idot (axis 100000000) (axis 100000000) ≤ idot (axis 100000000) (axis t) := by
    unfold idot axis
    dsimp only
    rw [neg_mul, neg_mul, mul_neg, mul_neg, Int.neg_neg, Int.neg_neg]
    exact add_bounds (add_bounds (refl _) (multiply ht (by decide))) (refl _)
  have b := multiply (FixedCut.trans a v) (by decide : (0 : Int) ≤ 966)
  rw [swap_factors 966] at b
  have z := FixedCut.trans b (multiply (burn_ceiling h) (by decide))
  exact no_reverse (by decide) z

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

theorem low_rule {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {k : Nat} (hk : k < 32) {b l : Int}
    (a : isq (band (state c (k+1)).fuel).1 ≤ isq b)
    (e : isq b * isq (l-1) < 10000*8000000*8000000) :
    l ≤ (c.control k).sigma := by
  apply by_reverse
  intro q
  have v := (h.hold.swept k hk).2.1
  rw [h.problem] at v
  have p := pulse_short h.hold.basic hk
  have r := FixedCut.trans p.2 (square_bound (weak p.1) (below q))
  exact no_reverse e (FixedCut.trans v (FixedCut.trans (right_mul a (energy _))
    (multiply r (square_nonnegative b))))

theorem high_rule {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {k : Nat} (hk : k < 32) {b m : Int}
    (a : isq b ≤ isq (band (state c k).fuel).2)
    (bp : 0 < isq b) (mp : 0 ≤ m)
    (e : 10000*20000000*20000000 ≤ isq b * isq m) :
    (c.control k).sigma ≤ m := by
  apply by_reverse
  intro q
  have v := (h.hold.basic.interval k hk).2.2.1.2
  rw [h.problem] at v
  have p := (h.hold.basic.interval k hk).1.2.2.2.2
  have z := FixedCut.trans (right_mul a (energy _)) v
  have r := FixedCut.trans (remove_factor bp (FixedCut.trans z e))
    (square_bound mp (below q))
  exact no_reverse p r

theorem floor93 (x : Int) : isq (band x).1 ≤ isq 93 := by
  unfold band
  split
  · exact refl _
  · split
    · decide
    · split <;> decide

theorem floor88 {x : Int} (h : 150000000 < x) : isq (band x).1 ≤ isq 88 := by
  unfold band
  rw [ite_eq_right (no_reverse h)]
  split
  · exact refl _
  · split <;> decide

theorem cap89 {x : Int} (h : x ≤ 450000000) : isq 89 ≤ isq (band x).2 := by
  unfold band
  rw [ite_eq_left h]
  split
  · decide
  · split <;> decide

theorem basic_low {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {k : Nat} (hk : k < 32) : 8602151 ≤ (c.control k).sigma :=
  low_rule h hk (floor93 _) (by decide)

theorem later_low {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {k : Nat} (hk : k < 32) (z : 150000000 < (state c (k+1)).fuel) :
    9090910 ≤ (c.control k).sigma :=
  low_rule h hk (floor88 z) (by decide)

theorem basic_high {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {k : Nat} (hk : k < 32) : (c.control k).sigma ≤ 22471911 := by
  have z : (state c 32).fuel ≤ 450000000 :=
    remove_factor (by decide : (0 : Int) < 966)
      (FixedCut.trans (burn_ceiling h) (by decide))
  have p := FixedCut.trans (fuel_grows h.hold.basic (Nat.le_of_lt hk) (Nat.le_refl _)) z
  exact high_rule h hk (cap89 p) (by decide) (by decide) (by decide)

theorem early_high {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {k : Nat} (hk : k < 5) : (c.control k).sigma ≤ 20000000 := by
  have p := fuel_grows h.hold.basic (Nat.le_of_lt_succ hk) (by decide : 4 ≤ 32)
  have f : (state c k).fuel ≤ 150000000 :=
    FixedCut.trans p (FixedCut.trans (small_prefix h.hold.basic (by decide : 4 ≤ 32))
      (by decide))
  have q : isq 100 ≤ isq (band (state c k).fuel).2 := by
    rw [band, ite_eq_left f]
    exact refl _
  exact high_rule h (Nat.lt_trans hk (by decide : 5 < 32)) q (by decide) (by decide) (by decide)

theorem lower_sum {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {n : Nat} (hn : n ≤ 32) : ofNat n * 8602151 ≤ (state c n).fuel := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [show ofNat (n+1) = ofNat n + 1 from rfl, expand, Int.one_mul]
    exact add_bounds (ih (Nat.le_of_succ_le hn)) (basic_low h hn)

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

def low (split k : Nat) : Int :=
  if split = 0 then 8000000 else if k < split then 8602151 else 9090910

def high (split k : Nat) : Int :=
  if split = 0 then 25000000 else if k < 5 then 20000000 else 22471911

abbrev Ranges (c : CertPacket) (split : Nat) :=
  ∀ k, k < 32 → low split k ≤ (c.control k).sigma ∧ (c.control k).sigma ≤ high split k

theorem standard {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t) :
    Ranges c 0 := by
  intro k hk
  exact ⟨FixedCut.trans (by decide : (8000000 : Int) ≤ 8602151) (basic_low h hk),
    (h.hold.basic.interval k hk).1.2.2.1⟩

theorem by_split {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {j : Nat} (hj : j ≠ 0) (e : 150000000 < (state c (j+1)).fuel) :
    Ranges c j := by
  intro k hk
  rw [low, high, ite_eq_right hj, ite_eq_right hj]
  constructor
  · split
    · exact basic_low h hk
    · next q =>
      exact later_low h hk (strict_lower e
        (fuel_grows h.hold.basic (Nat.succ_le_succ (Nat.le_of_not_lt q)) hk))
  · split
    · next q => exact early_high h q
    · exact basic_high h hk

theorem general_split {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t) :
    Ranges c 17 :=
  by_split h (by decide) (strict_lower (by decide)
    (lower_sum h (by decide : 18 ≤ 32)))

def earlyBurn (c : CertPacket) (n : Nat) :=
  (state c (if n ≤ 12 then n else 12)).fuel

def extra (b : Int) (k : Nat) : Int := if k < 12 then b else 0

theorem prefix_step (c : CertPacket) (b : Int) (n : Nat) :
    b * earlyBurn c n + extra b n * (c.control n).sigma = b * earlyBurn c (n+1) := by
  unfold earlyBurn extra
  cases Nat.lt_or_ge n 12 with
  | inl e =>
    rw [ite_eq_left (Nat.le_of_lt e), ite_eq_left e, ite_eq_left (show n+1 ≤ 12 from e), ← distribute]
    rfl
  | inr e =>
    rw [ite_eq_right (Nat.not_lt_of_le e), zero_mul, Int.add_zero,
      ite_eq_right (Nat.not_succ_le_self n ∘ fun k => Nat.le_trans k e)]
    cases Nat.lt_or_eq_of_le e with
    | inl z => rw [ite_eq_right (Nat.not_le_of_lt z)]
    | inr z => subst n; rfl

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

structure Plane where
  q : Vec3 Int
  slope : Vec3 Int
  price : Int
  premium : Int
  split : Nat
  radius : Nat → Int

def normal (a : Plane) (k : Nat) := plus a.q (times (weight k) a.slope)

def validRadii (a : Plane) : Nat → Bool
  | 0 => true
  | n+1 => validRadii a n && decide (Short (normal a n) (a.radius n))

theorem radii {a : Plane} {n : Nat} (h : validRadii a n = true) :
    ∀ k, k < n → Short (normal a k) (a.radius k) := by
  induction n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    have p := unpackAnd h
    intro k hk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl t => exact ih p.1 k t
    | inr e => subst k; exact certified p.2

def diff (a : Plane) (k : Nat) := a.price + extra a.premium k - a.radius k

def extremum (a : Plane) (k : Nat) :=
  diff a k * (if 0 ≤ diff a k then low a.split k else high a.split k)

abbrev Applies (a : Plane) (c : CertPacket) :=
  Ranges c a.split ∧ a.premium * (state c 12).fuel ≤ a.premium * 150000000

theorem coordinate {a : Plane} {c : CertPacket} (h : Applies a c) {k : Nat} (hk : k < 32) :
    extremum a k ≤ diff a k * (c.control k).sigma := by
  unfold extremum
  split
  · next e => exact multiply (h.1 k hk).1 e
  · next e => exact negative_multiple (h.1 k hk).2 (by_reverse (fun m => e (weak m)))

theorem local_support {a : Plane} {c : CertPacket} (g : Checked c) (h : Applies a c)
    (r : validRadii a 32 = true) (s : Bool) {k : Nat} (hk : k < 32) :
    (idot (turn s a.q) (c.control k).u +
      idot (turn s a.slope) (times (weight k) (c.control k).u)) + extremum a k ≤
      a.price * (c.control k).sigma + extra a.premium k * (c.control k).sigma := by
  have p := support_bound (turn_short s (radii r k hk)) (pulse_short g hk)
  have f := add_bounds p (coordinate h hk)
  rw [normal, turn_add, turn_scale, plus_dot, times_dot, ← dot_times,
    ← expand, diff, commute (a.radius k), sub_add, expand] at f
  exact f

theorem plane_sum {a : Plane} {c : CertPacket} (g : Checked c) (h : Applies a c)
    (r : validRadii a 32 = true) (s : Bool) {n : Nat} (hn : n ≤ 32) :
    idot (turn s a.q) (total c n) + idot (turn s a.slope) (centered c n) +
      accum (extremum a) n ≤ a.price * (state c n).fuel + a.premium * earlyBurn c n := by
  induction n with
  | zero =>
    change idot (turn s a.q) ⟨0,0,0⟩ + idot (turn s a.slope) ⟨0,0,0⟩ + 0 ≤
      a.price * 0 + a.premium * 0
    rw [dot_zero, dot_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
    exact refl _
  | succ n ih =>
    have t := add_bounds (ih (Nat.le_of_succ_le hn)) (local_support g h r s hn)
    rw [add_four, add_four (idot _ _), ← dot_plus, ← dot_plus,
      add_four (a.price * _), ← distribute, prefix_step] at t
    exact t

def value (q d : Vec3 Int) (t : Int) := idot q (axis t) + idot d (twist t)

def lower (a : Plane) (t : Int) :=
  value a.q a.slope t + accum (extremum a) 32 - a.premium * 150000000

theorem plane_bound {a : Plane} {c : CertPacket} {s : Bool} {t : Int} (g : Scene c s t)
    (h : Applies a c) (r : validRadii a 32 = true) :
    lower a t ≤ a.price * (state c 32).fuel := by
  have z := plane_sum g.hold.basic h r s (Nat.le_refl 32)
  rw [(rows g).1, (rows g).2, turn_dot, turn_dot] at z
  exact Pivot.sub_bound (FixedCut.trans z (add_bounds (refl _) h.2))

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

def initialWeight (e : Affine.Endpoints) := times 31 (plus e.left e.right)
def slopeWeight (e : Affine.Endpoints) := plus (times (-1) e.left) e.right

theorem affine_line (j : Nat) (a b : Int) :
    2*((31-ofNat j)*a + ofNat j*b) =
      31*(a+b) + weight j*((-1)*a+b) := by
  have x : 31+weight j*(-1) = 2*(31-ofNat j) := by
    rw [mul_neg, Pivot.mul_one, weight, Int.sub_eq_add_neg, neg_sum,
      Int.neg_neg, ← associate, Repair.rotate 31, Repair.double, mul_sub]
    rfl
  have y : 31+weight j = 2*ofNat j := by rw [weight, commute, sub_add]
  rw [distribute, distribute 31, distribute (weight j), ← group (weight j),
    add_four (31*a), ← expand, ← expand, x, y, group, group]

theorem doubled (e : Affine.Endpoints) (j : Nat) (u : Vec3 Int) :
    2 * idot (Affine.weights e j) u =
      idot (initialWeight e) u + idot (slopeWeight e) (times (weight j) u) := by
  change 2*idot (plus (times (31-ofNat j) e.left) (times (ofNat j) e.right)) u = _
  rw [initialWeight, slopeWeight, plus_dot, times_dot, times_dot, times_dot,
    dot_times, plus_dot, plus_dot, times_dot]
  exact affine_line j _ _

theorem ledger_pair (c : CertPacket) (e : Affine.Endpoints) (n : Nat) :
    2 * Affine.ledger c e n =
    idot (initialWeight e) (total c n) + idot (slopeWeight e) (centered c n) := by
  induction n with
  | zero =>
    change 2*0 = idot (initialWeight e) ⟨0,0,0⟩ + idot (slopeWeight e) ⟨0,0,0⟩
    rw [dot_zero, dot_zero]
    rfl
  | succ n ih =>
    rw [Affine.ledger, distribute, ih, doubled, add_four, ← dot_plus, ← dot_plus]
    rfl

def switch (s : Bool) (e : Affine.Endpoints) : Affine.Endpoints :=
  ⟨turn s e.left,turn s e.right⟩

def ledgerAt (e : Affine.Endpoints) := value (initialWeight e) (slopeWeight e)

theorem ledger_value {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    (e : Affine.Endpoints) :
    2*Affine.ledger c e 32 = ledgerAt (switch s e) t := by
  rw [ledger_pair, (rows h).1, (rows h).2, ← turn_swap, ← turn_swap _ _ (twist _),
    initialWeight, slopeWeight, turn_scale, turn_add, turn_add, turn_scale]
  rfl

def minus (t : Int) := plus (times 31 (axis t)) (times (-1) (twist t))
def plusRow (t : Int) := plus (times 31 (axis t)) (twist t)

theorem paired_bound (e : Affine.Endpoints) (t : Int) :
    ledgerAt e t = idot (minus t) e.left + idot (plusRow t) e.right := by
  rw [ledgerAt, value, initialWeight, slopeWeight, times_dot, plus_dot, plus_dot,
    times_dot, distribute, add_four, minus, plusRow, plus_dot, plus_dot,
    times_dot, times_dot, times_dot, swap_dot (axis _), swap_dot (axis _),
    swap_dot (twist _), swap_dot (twist _)]

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

/-- Exact linearity of the change, over signed integers. -/
def Linear (f : Int → Int) : Prop := ∃ d : Int, ∀ x h : Int, f (x+h) = f x + d*h

theorem affine_constant (a : Int) : Linear (fun _ => a) :=
  ⟨0,fun _ h => by rw [Grid.zero_mul, Int.add_zero]⟩

theorem affine_add {f g : Int → Int} (p : Linear f) (q : Linear g) :
    Linear (fun x => f x + g x) := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v⟩ := q
  exact ⟨a+b, fun x h => by dsimp only; rw [u,v,expand,add_four]⟩

theorem affine_sub {f g : Int → Int} (p : Linear f) (q : Linear g) :
    Linear (fun x => f x - g x) := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v⟩ := q
  exact ⟨a-b, fun x h => by dsimp only; rw [u,v,sub_mul,Repair.subtract_pair]⟩

theorem affine_scale {f : Int → Int} (a : Int) (p : Linear f) : Linear (fun x => a*f x) := by
  obtain ⟨b,v⟩ := p
  exact ⟨a*b, fun x h => by dsimp only; rw [v,distribute,group]⟩

theorem affine_value (q r : Vec3 Int) : Linear (value q r) := by
  have neg : Linear (fun t => -t) :=
    ⟨-1,fun x h => by dsimp only; rw [neg_sum, neg_mul, Int.one_mul]⟩
  have pos : Linear (fun t => t) := ⟨1,fun x h => by dsimp only; rw [Int.one_mul]⟩
  exact affine_add
    (affine_add (affine_add (affine_constant (q.x*14000000)) (affine_scale q.y neg))
      (affine_constant (q.z*373920000)))
    (affine_add (affine_add (affine_constant (r.x*0))
      (affine_scale r.y (affine_scale 32 pos))) (affine_constant (r.z*0)))

theorem interpolate {f : Int → Int} (p : Linear f) {a b t : Int}
    (l : 0 < f a) (r : 0 < f b) (lo : a ≤ t) (hi : t ≤ b) : 0 < f t := by
  obtain ⟨d,w⟩ := p
  cases Pivot.either_order 0 d with
  | inl v =>
    obtain ⟨n,e⟩ := le_form.mp lo
    rw [e,w]
    exact strict_lower l (Pivot.below_sum (product v (Int.natCast_nonneg n)))
  | inr v =>
    obtain ⟨n,e⟩ := le_form.mp hi
    rw [e,w] at r
    have z := add_bounds (refl (f t)) (right_mul v (Int.natCast_nonneg n))
    rw [Grid.zero_mul, Int.add_zero] at z
    exact strict_lower r z

def budget : Int := 620000 * scale

def margin (a : Plane) (e : Affine.Endpoints) (t : Int) :=
  budget * lower a t - a.price * (10001 * ledgerAt e t)

theorem affine_margin (a : Plane) (e : Affine.Endpoints) : Linear (margin a e) :=
  affine_sub
    (affine_scale budget
      (affine_sub (affine_add (affine_value a.q a.slope) (affine_constant _))
        (affine_constant _)))
    (affine_scale a.price
      (affine_scale 10001 (affine_value (initialWeight e) (slopeWeight e))))

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

abbrev Directions (e : Affine.Endpoints) := Short e.left scale ∧ Short e.right scale

abbrev Bound (t h l r : Int) :=
  Short (minus t) l ∧ Short (plusRow t) r ∧ 10001*(l+r) ≤ 620000*h

theorem directions {c : CertPacket} {e : Affine.Endpoints}
    (p : Affine.AffineOK c e) (s : Bool) : Directions (switch s e) :=
  ⟨turn_short s ⟨by decide,p.1.2⟩,turn_short s ⟨by decide,p.2.1.2⟩⟩

theorem top {e : Affine.Endpoints} {t h l r : Int} (p : Directions e)
    (b : Bound t h l r) : 10001 * ledgerAt e t ≤ budget * h := by
  have z := add_bounds (support_bound b.1 p.1) (support_bound b.2.1 p.2)
  rw [← paired_bound, ← expand] at z
  have a := multiply z (by decide : (0 : Int) ≤ 10001)
  rw [← group] at a
  have f := right_mul b.2.2 (by decide : (0 : Int) ≤ scale)
  rw [group 620000, swap h, ← group] at f
  exact FixedCut.trans a f

theorem gap {c : CertPacket} {s : Bool} {t : Int} (h : Scene c s t)
    {e : Affine.Endpoints} (p : Affine.AffineOK c e) :
    budget * (state c 32).fuel ≤ 10001 * ledgerAt (switch s e) t := by
  have v := multiply (gap_limit p.2.2.2.2) (by decide : (0 : Int) ≤ 2)
  rw [swap_factors 2 10001, ledger_value h, Affine.bill, ← group, ← group,
    ← group] at v
  exact v

theorem budgetPos : 0 < budget := by decide

theorem margin_at {a : Plane} {e : Affine.Endpoints} {t h l r : Int}
    (p : Directions e) (b : Bound t h l r) (pa : 0 ≤ a.price)
    (m : a.price*h < lower a t) : 0 < margin a e t := by
  have z := multiply (top p b) pa
  rw [swap_factors a.price budget] at z
  exact positive_difference (strict_upper z (multiply_strict m budgetPos))

theorem exclude {a : Plane} {c : CertPacket} {s : Bool} {t : Int}
    (h : Scene c s t) (u : Applies a c) (r : validRadii a 32 = true) (pa : 0 ≤ a.price)
    {e : Affine.Endpoints} (p : Affine.AffineOK c e)
    (m : 0 < margin a (switch s e) t) : False := by
  have z := multiply (plane_bound h u r) (weak budgetPos)
  rw [swap_factors budget] at z
  have v := FixedCut.trans z (multiply (gap h p) pa)
  exact no_reverse m (Pivot.sub_bound (by rw [Grid.zero_add]; exact v))

/-- The gate's two endpoint vectors are held fixed while interpolating.
The affine expression is the difference of the two bounds after clearing
all positive denominators. -/
theorem interval {a : Plane} {c : CertPacket} {s : Bool} {t : Int}
    (h : Scene c s t) (u : Applies a c) (r : validRadii a 32 = true) (pa : 0 ≤ a.price)
    {e : Affine.Endpoints} (p : Affine.AffineOK c e)
    {x y hx hy lx rx ly ry : Int} (ex : Bound x hx lx rx) (ey : Bound y hy ly ry)
    (mx : a.price*hx < lower a x) (my : a.price*hy < lower a y)
    (lo : x ≤ t) (hi : t ≤ y) : False :=
  let d := directions p s
  exclude h u r pa p (interpolate (affine_margin a (switch s e))
    (margin_at d ex pa mx) (margin_at d ey pa my) lo hi)

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

/-- A missing entry cannot pass the strictly positive radius check. -/
def readRadius : List Int → Nat → Int
  | [], _ => 0
  | x :: xs, n => match n with
    | 0 => x
    | k+1 => readRadius xs k

def rapid : Plane :=
  ⟨⟨37441164,-12851947,1000000000⟩,⟨0,915352,10926⟩,1001023903,0,11,
   readRadius
    [1001211407,1001159513,1001110964,1001065762,1001023906,1000985397,1000950236,1000918422,
     1000889956,1000864838,1000843069,1000824648,1000809577,1000797854,1000789481,1000784457,
     1000782782,1000784456,1000789480,1000797853,1000809575,1000824647,1000843067,1000864836,
     1000889954,1000918419,1000950233,1000985394,1001023903,1001065759,1001110961,1001159509]⟩

theorem rapid_radii : validRadii rapid 32 = true := rfl

def steady : Plane :=
  ⟨⟨37441164,-12851947,1000000000⟩,⟨0,915352,4223⟩,1000856454,321425,17,
   readRadius
    [1001418878,1001353613,1001291691,1001233113,1001177879,1001125989,1001077445,1001032247,
     1000990395,1000951889,1000916731,1000884920,1000856456,1000831340,1000809573,1000791154,
     1000776084,1000764362,1000755990,1000750966,1000749291,1000750966,1000755989,1000764361,
     1000776083,1000791153,1000809571,1000831338,1000856454,1000884917,1000916728,1000951886]⟩

theorem steady_radii : validRadii steady 32 = true := rfl

def middle : Plane :=
  ⟨⟨37441164,-32092426,1000000000⟩,⟨0,2285714,68130⟩,1002715696,0,0,
   readRadius
    [1003882889,1003559895,1003257646,1002976160,1002715455,1002475548,1002256453,1002058184,
     1001880753,1001724171,1001588449,1001473594,1001379614,1001306514,1001254300,1001222974,
     1001212538,1001222994,1001254340,1001306574,1001379694,1001473694,1001588569,1001724312,
     1001880913,1002058364,1002256653,1002475769,1002715696,1002976420,1003257926,1003560195]⟩

theorem middle_radii : validRadii middle 32 = true := rfl

def outer : Plane :=
  ⟨⟨37441164,-102695764,1000000000⟩,⟨0,7314286,697647⟩,1021280683,0,0,
   readRadius
    [1033027235,1029782993,1026738838,1023896554,1021257827,1018824239,1016597262,1014578258,
     1012768470,1011169021,1009780911,1008605013,1007642069,1006892691,1006357355,1006036404,
     1005930042,1006038337,1006361221,1006898487,1007649791,1008614656,1009792469,1011182487,
     1012783835,1014595513,1016616396,1018845240,1021280683,1023921251,1026765361,1029811327]⟩

theorem outer_radii : validRadii outer 32 = true := rfl

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

theorem cap6007 : Bound 4805600 374283152 11603592167 11599642883 :=
  ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

theorem cap12 : Bound 9600000 374473638 11615398184 11599645860 :=
  ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

theorem cap34 : Bound 27200000 376250629 11725532691 11599673778 :=
  ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

theorem cap125 : Bound 100000000 400042211 13200064088 11600072927 :=
  ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

theorem no_premium (x : Int) : 0*x ≤ 0*150000000 := by
  rw [Grid.zero_mul,Grid.zero_mul]
  exact refl _

/-- Two disjoint possibilities for fuel at knot 12 suffice throughout
the interval from 6.007 m/s to 12 m/s. -/
theorem first_range {c : CertPacket} {s : Bool} {t : Int}
    (h : Scene c s t) {e : Affine.Endpoints} (p : Affine.AffineOK c e)
    (lo : 4805600 ≤ t) (hi : t ≤ 9600000) : False := by
  cases Decidable.em (150000000 + 1 ≤ (state c 12).fuel) with
  | inl z =>
    have u : Applies rapid c :=
      ⟨by_split h (by decide : 11 ≠ 0) (before z), no_premium _⟩
    exact interval h u rapid_radii (by decide) p cap6007 cap12 (by decide) (by decide) lo hi
  | inr z =>
    have v : (state c 12).fuel ≤ 150000000 := by_reverse z
    have u : Applies steady c := ⟨general_split h,multiply v (by decide)⟩
    exact interval h u steady_radii (by decide) p cap6007 cap12 (by decide) (by decide) lo hi

theorem next_range {c : CertPacket} {s : Bool} {t : Int}
    (h : Scene c s t) {e : Affine.Endpoints} (p : Affine.AffineOK c e)
    (lo : 9600000 ≤ t) (hi : t ≤ 27200000) : False := by
  have u : Applies middle c := ⟨standard h,no_premium _⟩
  exact interval h u middle_radii (by decide) p cap12 cap34 (by decide) (by decide) lo hi

theorem terminal_range {c : CertPacket} {s : Bool} {t : Int}
    (h : Scene c s t) {e : Affine.Endpoints} (p : Affine.AffineOK c e)
    (lo : 27200000 ≤ t) (hi : t ≤ 100000000) : False := by
  have u : Applies outer c := ⟨standard h,no_premium _⟩
  exact interval h u outer_radii (by decide) p cap34 cap125 (by decide) (by decide) lo hi

/-- For the benchmark family, no representable initial lateral speed
of magnitude at least 6.007 m/s admits a continuous affine certificate.
This excludes the certificate, independently of the search algorithm. -/
theorem exclusion {v : Int} (wide : 24028000 ≤ v ∨ v ≤ -24028000)
    (c : CertPacket) (e : Affine.Endpoints) (p : c.problem = lateral v) :
    Affine.checkAffineContinuous c e ≠ true := by
  intro pass
  obtain ⟨h,a⟩ := Affine.affineHold pass
  obtain ⟨s,t,lo,g⟩ := labelled h p wide
  cases Pivot.either_order t 9600000 with
  | inl x => exact first_range g a lo x
  | inr y =>
    cases Pivot.either_order t 27200000 with
    | inl x => exact next_range g a y x
    | inr z =>
      cases Pivot.either_order t 100000000 with
      | inl x => exact terminal_range g a z x
      | inr x => exact tilt_limit g x

end GFold.Crosswind

namespace GFold.Crosswind

open Grid FixedCut
open Int (ofNat)

open Affine

abbrev LastTest (p : FlightProblem) (y : Int) :=
  Obstruction p 374250310 (133333333*374250310)
    (FixedCut.times 133333333 (demand p)) (FixedCut.times 374250310 (horizontal y 1001))

/-- The two limiting whole-millimetre speeds pass the affine test.
A fixed dual direction cannot certify either sign. -/
theorem separation_last :
    Separates lastCert edgeEnds ∧ Separates (reflect lastCert) (reflected edgeEnds) := by
  have a : LastTest lastCert.problem 77900 := ⟨by decide, by decide, rfl, by decide⟩
  have b : LastTest (reflect lastCert).problem (-77900) := ⟨by decide, by decide, rfl, by decide⟩
  exact ⟨⟨lastResults.2.2.1,fixed_exclusion a⟩,lastResults.2.2.2.1,fixed_exclusion b⟩

theorem active_last {α : Type} [OField α] : BothActive α lastCert edgeEnds :=
  replay_active lastResults (by decide)

def Admits (m : Int) : Prop :=
  ∃ (c : CertPacket) (e : Endpoints),
    c.problem = lateral (4000*m) ∧ checkAffineContinuous c e = true

/-- Among whole millimetres per second, the minimum and maximum
certifiable lateral velocities are exactly -6006 and 6006. -/
theorem extreme_speeds :
    Admits (-6006) ∧ Admits 6006 ∧ ∀ m : Int, Admits m → -6006 ≤ m ∧ m ≤ 6006 := by
  refine ⟨⟨reflect lastCert,reflected edgeEnds,rfl,separation_last.2.1⟩,
    ⟨lastCert,edgeEnds,rfl,separation_last.1.1⟩, ?_⟩
  intro m f
  obtain ⟨c,e,p,z⟩ := f
  constructor
  · apply by_reverse
    intro w
    have q := multiply (below w) (by decide : (0 : Int) ≤ 4000)
    exact exclusion (Or.inr q) c e p z
  · apply by_reverse
    intro w
    have q := multiply (drop_one w) (by decide : (0 : Int) ≤ 4000)
    exact exclusion (Or.inl q) c e p z

end GFold.Crosswind
