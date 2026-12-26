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

theorem le_of_add_le_l (a : Nat) {b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem le_of_add_le_r {a b : Nat} (c : Nat) (h : a + c ≤ b + c) : a ≤ b :=
  le_of_add_le_l c (by rw [Nat.add_comm c a, Nat.add_comm c b]; exact h)

theorem pow_pos_w (b : Nat) (hb : 0 < b) : (k : Nat) → 0 < b ^ k
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => Nat.mul_pos (pow_pos_w b hb k) hb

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

theorem u64_mul_noWrap (a b : UInt64) (h : noWrap64 (a.toNat * b.toNat)) :
    (a * b).toNat = a.toNat * b.toNat := by
  change (a.toNat * b.toNat) % 2 ^ 64 = a.toNat * b.toNat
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

theorem CRing.sub_add_cancel {α : Type} (R : CRing α) (a b : α) :
    R.add (R.sub a b) b = a := by
  unfold CRing.sub
  rw [R.add_assoc, R.neg_add, R.add_zero]

theorem CRing.mul_neg {α : Type} (R : CRing α) (a b : α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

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

-- [trism-project] module Core.Bits

/-!
# Core.Bits — L0 Bit Algebra for Unsigned Machine-Word Operators

Lean core builds `^^^`, `&&&`, `|||`, `>>>`, `<<<`, `/` and `%` on `UInt32` and
`UInt64` from `Nat.bitwise` and `BitVec` terms whose definitions already carry
`propext`. This module rebuilds the same operators on `Nat` by structural recursion
on the bit width. Every statement about a C99 unsigned bit trick can then be
stated and proved with an empty ledger.

A width-`w` operator reads the two lowest bits, combines them with a bit function
and recurses on the halves, which is the binary positional definition of the
bitwise operators in ISO/IEC 9899:1999 6.5.10 to 6.5.12.
-/

namespace Core.Bits

open Core.Word

/-! ## 1. Halving primitives -/

theorem div_small {x m : Nat} (h : x < m) : x / m = 0 :=
  (components x m 0 x (Nat.lt_of_le_of_lt (Nat.zero_le x) h) h (Nat.zero_add x)).1

end Core.Bits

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
open Core.Bits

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

/-- A convex combination stays below a common upper bound of its two ends. -/
theorem convex_le {α : Type} (O : OrderedRing α) {lam mu a b M : α}
    (hl : O.le O.zero lam) (hm : O.le O.zero mu) (hsum : O.add lam mu = O.one)
    (ha : O.le a M) (hb : O.le b M) : O.le (O.add (O.mul lam a) (O.mul mu b)) M := by
  have t := add_le_add O (mul_le_mul_left O hl ha) (mul_le_mul_left O hm hb)
  rw [← O.right_distrib, hsum, O.one_mul] at t
  exact t

/-- A convex combination stays above a common lower bound of its two ends. -/
theorem convex_ge {α : Type} (O : OrderedRing α) {lam mu a b m : α}
    (hl : O.le O.zero lam) (hm : O.le O.zero mu) (hsum : O.add lam mu = O.one)
    (ha : O.le m a) (hb : O.le m b) : O.le m (O.add (O.mul lam a) (O.mul mu b)) := by
  have t := add_le_add O (mul_le_mul_left O hl ha) (mul_le_mul_left O hm hb)
  rw [← O.right_distrib, hsum, O.one_mul] at t
  exact t

/-- Value of a piecewise affine profile on cell `k` at barycentric weights `(lam, mu)`:
    the point `lam * x_k + mu * x_(k+1)` between two adjacent grid nodes. -/
def interp {α : Type} (O : OrderedRing α) (val : Nat → α) (k : Nat) (lam mu : α) : α :=
  O.add (O.mul lam (val k)) (O.mul mu (val (k + 1)))

theorem interp_right {α : Type} (O : OrderedRing α) (val : Nat → α) (k : Nat) :
    interp O val k O.zero O.one = val (k + 1) := by
  unfold interp
  rw [O.one_mul, O.zero_mul, O.zero_add]

end Core.IntervalWord

-- [trism-project] module Core.Radix

/-!
# Core.Radix — L0 Information-Space Width, Base-256 Radix & Montgomery/CRT Bridge

Unifies information-space `(N, R)` minimal fixed bit-width `(N + R - 1).bit_length`,
base-256 byte-slice evaluation & conservation sums, and the 32-bit residue / 64-bit
product Montgomery & CRT bridge law (zero axioms).
-/

namespace Core.Radix

open Core.Word

/-! ## 2. Base-`B` & Base-256 Radix Evaluation + Conservation Sum -/

def evalRadix (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + base * evalRadix base ds

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem evalRadix_append (base : Nat) (xs ys : List Nat) :
    evalRadix base (xs ++ ys) = evalRadix base xs + base ^ xs.length * evalRadix base ys := by
  induction xs with
  | nil =>
    change evalRadix base ys = 0 + 1 * evalRadix base ys
    rw [Nat.zero_add, Nat.one_mul]
  | cons d ds ih =>
    change d + base * evalRadix base (ds ++ ys) =
           (d + base * evalRadix base ds) + base ^ (ds.length + 1) * evalRadix base ys
    rw [ih, Nat.mul_add, ← Nat.add_assoc, ← mulA,
        Nat.mul_comm base (base ^ ds.length)]
    rfl

end Core.Radix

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
open Core.Radix

/-! ## 1. Coefficient lists -/

/-- Coefficient `m` of a list, zero beyond its end. -/
def coefL : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, m =>
    match m with
    | 0 => a
    | m + 1 => coefL as m

/-- Coefficientwise sum; the longer list keeps its tail. -/
def addL : List Nat → List Nat → List Nat
  | [], b => b
  | a :: as, b =>
    match b with
    | [] => a :: as
    | b0 :: bs => (a + b0) :: addL as bs

/-- Every coefficient times `k`. -/
def scaleL (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => k * a :: scaleL k as

/-- Schoolbook product of two coefficient lists. -/
def mulL : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, b => addL (scaleL a b) (0 :: mulL as b)

theorem add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d,
    ← Nat.add_assoc]

theorem sub_succ_succ (k j : Nat) : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ_eq_sub k j

theorem eval_addL (X : Nat) (a : List Nat) : ∀ b : List Nat,
    evalRadix X (addL a b) = evalRadix X a + evalRadix X b := by
  induction a with
  | nil => intro b; exact (Nat.zero_add _).symm
  | cons a as ih =>
    intro b
    cases b with
    | nil => exact (Nat.add_zero _).symm
    | cons b0 bs =>
      show (a + b0) + X * evalRadix X (addL as bs) =
        (a + X * evalRadix X as) + (b0 + X * evalRadix X bs)
      rw [ih bs, Nat.mul_add]
      exact add4 a b0 _ _

theorem eval_scaleL (X k : Nat) (a : List Nat) :
    evalRadix X (scaleL k a) = k * evalRadix X a := by
  induction a with
  | nil => exact (Nat.mul_zero k).symm
  | cons a as ih =>
    show k * a + X * evalRadix X (scaleL k as) = k * (a + X * evalRadix X as)
    rw [ih, Nat.mul_add, ← mulA, ← mulA, Nat.mul_comm X k]

/-- M1. The product of two lists evaluates to the product of the evaluations, at every radix. -/
theorem eval_mulL (X : Nat) (a b : List Nat) :
    evalRadix X (mulL a b) = evalRadix X a * evalRadix X b := by
  induction a with
  | nil => exact (Nat.zero_mul _).symm
  | cons a as ih =>
    show evalRadix X (addL (scaleL a b) (0 :: mulL as b)) =
      (a + X * evalRadix X as) * evalRadix X b
    rw [eval_addL, eval_scaleL]
    show a * evalRadix X b + (0 + X * evalRadix X (mulL as b)) = _
    rw [ih, Nat.zero_add, rdistrib, mulA]

theorem coef_addL (a : List Nat) : ∀ (b : List Nat) (m : Nat),
    coefL (addL a b) m = coefL a m + coefL b m := by
  induction a with
  | nil => intro b m; exact (Nat.zero_add _).symm
  | cons a as ih =>
    intro b m
    cases b with
    | nil => exact (Nat.add_zero _).symm
    | cons b0 bs =>
      cases m with
      | zero => rfl
      | succ m => exact ih bs m

theorem coef_scaleL (k : Nat) (a : List Nat) : ∀ m, coefL (scaleL k a) m = k * coefL a m := by
  induction a with
  | nil => intro m; exact (Nat.mul_zero k).symm
  | cons a as ih =>
    intro m
    cases m with
    | zero => rfl
    | succ m => exact ih m

/-! ## 2. Finite sums and the Cauchy formula -/

/-- `f 0 + ... + f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_shift (f : Nat → Nat) : ∀ n, sumTo (n + 1) f = f 0 + sumTo n (fun j => f (j + 1))
  | 0 => by
    show 0 + f 0 = f 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show sumTo (n + 1) f + f (n + 1) = f 0 + (sumTo n (fun j => f (j + 1)) + f (n + 1))
    rw [sumTo_shift f n, Nat.add_assoc]

theorem sumTo_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo n f + f n = sumTo n g + g n
    rw [sumTo_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_zero : ∀ n, sumTo n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun _ => 0) + 0 = 0
    rw [sumTo_zero n]

/-- The Cauchy sum `f 0 * g m + f 1 * g (m - 1) + ... + f m * g 0`. -/
def cauchy (f g : Nat → Nat) (m : Nat) : Nat := sumTo (m + 1) (fun i => f i * g (m - i))

/-- M1. The coefficients of the schoolbook product are the Cauchy sums. -/
theorem coef_mulL (a b : List Nat) : ∀ m, coefL (mulL a b) m = cauchy (coefL a) (coefL b) m := by
  induction a with
  | nil =>
    intro m
    show 0 = sumTo (m + 1) (fun i => coefL [] i * coefL b (m - i))
    exact ((sumTo_congr (m + 1) (fun i _ => Nat.zero_mul (coefL b (m - i)))).trans
      (sumTo_zero (m + 1))).symm
  | cons a as ih =>
    intro m
    show coefL (addL (scaleL a b) (0 :: mulL as b)) m = cauchy (coefL (a :: as)) (coefL b) m
    rw [coef_addL, coef_scaleL]
    unfold cauchy
    rw [sumTo_shift]
    cases m with
    | zero => rfl
    | succ k =>
      show a * coefL b (k + 1) + coefL (mulL as b) k = a * coefL b (k + 1) +
        sumTo (k + 1) (fun j => coefL (a :: as) (j + 1) * coefL b (k + 1 - (j + 1)))
      rw [ih k]
      exact congrArg (fun t => a * coefL b (k + 1) + t)
        (sumTo_congr (k + 1) (fun j _ => by rw [sub_succ_succ]; rfl))

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sumTo n f ≤ sumTo n g
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sumTo_le n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem sumTo_mul_right (f : Nat → Nat) (c : Nat) : ∀ n, sumTo n (fun i => f i * c) = sumTo n f * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sumTo n (fun i => f i * c) + f n * c = (sumTo n f + f n) * c
    rw [sumTo_mul_right f c n, Nat.mul_comm (sumTo n f + f n) c, Nat.mul_add,
      Nat.mul_comm c (sumTo n f), Nat.mul_comm c (f n)]

theorem sumTo_coefL_le (l : List Nat) : ∀ n, sumTo n (coefL l) ≤ listSum l := by
  induction l with
  | nil => intro n; exact Nat.le_of_eq ((sumTo_congr n (fun _ _ => rfl)).trans (sumTo_zero n))
  | cons a as ih =>
    intro n
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [sumTo_shift]
      exact Nat.add_le_add_left (ih n) a

/-- A coefficient of a product is at most the sum of the first factor times the largest
    entry of the second. -/
theorem cauchy_le_sum_max (a b : List Nat) (c : Nat) (hb : ∀ j, coefL b j ≤ c) (k : Nat) :
    cauchy (coefL a) (coefL b) k ≤ listSum a * c := by
  show sumTo (k + 1) (fun i => coefL a i * coefL b (k - i)) ≤ listSum a * c
  exact Nat.le_trans (sumTo_le (k + 1) (fun i _ => Nat.mul_le_mul_left (coefL a i) (hb (k - i))))
    (Nat.le_trans (Nat.le_of_eq (sumTo_mul_right (coefL a) c (k + 1)))
      (Nat.mul_le_mul_right c (sumTo_coefL_le a (k + 1))))

theorem coef_beyond (l : List Nat) : ∀ m, l.length ≤ m → coefL l m = 0 := by
  induction l with
  | nil => intro _ _; rfl
  | cons a as ih =>
    intro m h
    cases m with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ m => exact ih m (Nat.le_of_succ_le_succ h)

/-- M2. Beyond the last index of the product every Cauchy sum is zero. -/
theorem cauchy_beyond (a b : List Nat) (m : Nat) (h : a.length + b.length ≤ m + 1) :
    cauchy (coefL a) (coefL b) m = 0 :=
  (sumTo_congr (m + 1) (fun i hi =>
    Or.elim (Nat.lt_or_ge i a.length)
      (fun hlt => by
        have h1 : i + b.length + 1 ≤ m + 1 := by
          rw [Nat.add_assoc, Nat.add_comm b.length 1, ← Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_of_lt hlt) _) h
        have h2 : b.length + i ≤ m - i + i := by
          rw [putBack (Nat.le_of_lt_succ hi), Nat.add_comm]
          exact Nat.le_of_succ_le_succ h1
        rw [coef_beyond b (m - i) (le_of_add_le_r i h2), Nat.mul_zero])
      (fun hge => by rw [coef_beyond a i hge, Nat.zero_mul]))).trans (sumTo_zero (m + 1))

/-! ## 3. Digits: one evaluation decides every coefficient -/

theorem mul_eq_zero_right {X E : Nat} (hX : 0 < X) (h : X * E = 0) : E = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun hE =>
    Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.mul_pos hX hE) (Nat.le_of_eq h))))

theorem eval_zero_coef (X : Nat) (hX : 0 < X) (b : List Nat) :
    evalRadix X b = 0 → ∀ m, coefL b m = 0 := by
  induction b with
  | nil => intro _ m; rfl
  | cons y bs ih =>
    intro h m
    have h' : y + X * evalRadix X bs = 0 := h
    cases m with
    | zero => exact Nat.eq_zero_of_add_eq_zero_right h'
    | succ m => exact ih (mul_eq_zero_right hX (Nat.eq_zero_of_add_eq_zero_left h')) m

/-- M1. Below the radix, the evaluation determines every coefficient. -/
theorem eval_inj (X : Nat) (hX : 0 < X) (a : List Nat) : ∀ b : List Nat,
    (∀ m, coefL a m < X) → (∀ m, coefL b m < X) → evalRadix X a = evalRadix X b →
      ∀ m, coefL a m = coefL b m := by
  induction a with
  | nil => intro b _ _ e m; exact (eval_zero_coef X hX b e.symm m).symm
  | cons x as ih =>
    intro b ha hb e m
    cases b with
    | nil => exact eval_zero_coef X hX (x :: as) e m
    | cons y bs =>
      have e' : x + X * evalRadix X as = y + X * evalRadix X bs := e
      have c1 := components (x + X * evalRadix X as) X (evalRadix X as) x hX (ha 0)
        (Nat.add_comm _ _)
      have c2 := components (x + X * evalRadix X as) X (evalRadix X bs) y hX (hb 0)
        ((Nat.add_comm _ _).trans e'.symm)
      cases m with
      | zero => exact c1.2.symm.trans c2.2
      | succ m =>
        exact ih bs (fun k => ha (k + 1)) (fun k => hb (k + 1)) (c1.1.symm.trans c2.1) m

/-- The `len` low digits of `n` in radix `X`, lowest first. -/
def digitsL (X : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, n => n % X :: digitsL X len (n / X)

theorem coef_digitsL_lt (X : Nat) (hX : 0 < X) : ∀ len n m, coefL (digitsL X len n) m < X := by
  intro len
  induction len with
  | zero => intro _ _; exact hX
  | succ len ih =>
    intro n m
    cases m with
    | zero => exact rem_lt n X hX
    | succ m => exact ih (n / X) m

theorem div_lt_of_lt_mul {n X Y : Nat} (hX : 0 < X) (h : n < Y * X) : n / X < Y :=
  Or.elim (Nat.lt_or_ge (n / X) Y) id (fun hge => absurd h (Nat.not_lt_of_le
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm Y X))
      (Nat.le_trans (Nat.mul_le_mul_left X hge)
        (Nat.le_trans (Nat.le_add_right _ (n % X)) (Nat.le_of_eq (division n X hX)))))))

theorem eval_digitsL (X : Nat) (hX : 0 < X) : ∀ len n, n < X ^ len →
    evalRadix X (digitsL X len n) = n := by
  intro len
  induction len with
  | zero => intro n h; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
  | succ len ih =>
    intro n h
    show n % X + X * evalRadix X (digitsL X len (n / X)) = n
    rw [ih (n / X) (div_lt_of_lt_mul hX h), Nat.add_comm]
    exact division n X hX

theorem digitsL_length (X : Nat) : ∀ len n, (digitsL X len n).length = len
  | 0, _ => rfl
  | len + 1, n => congrArg (· + 1) (digitsL_length X len (n / X))

/-- The first `n` coefficients of a list of at most `n` entries add up to its sum. -/
theorem sumTo_coefL (l : List Nat) : ∀ n, l.length ≤ n → sumTo n (coefL l) = listSum l := by
  induction l with
  | nil => intro n _; exact (sumTo_congr n (fun _ _ => rfl)).trans (sumTo_zero n)
  | cons a as ih =>
    intro n h
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n =>
      rw [sumTo_shift]
      exact congrArg (fun t => a + t) (ih n (Nat.le_of_succ_le_succ h))

/-- Every one of the `len` low digits of `n` in radix `X` is at most `c`. -/
noncomputable def digitsLe (X c : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | len + 1, n => Nat.ble (n % X) c && digitsLe X c len (n / X)

theorem both_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem coef_le_of_digitsLe (X c : Nat) : ∀ len n m, digitsLe X c len n = true →
    coefL (digitsL X len n) m ≤ c := by
  intro len
  induction len with
  | zero => intro _ _ _; exact Nat.zero_le c
  | succ len ih =>
    intro n m h
    have hs := both_true h
    cases m with
    | zero => exact Nat.le_of_ble_eq_true hs.1
    | succ m => exact ih (n / X) m hs.2

/-! ## 5. Halving: the same certificate for long lists

The checks above walk a packed number digit by digit. For long lists the same facts are read
by halving: a packed number of `2^d` digits is split into its lower and upper half, so the
work per level is linear in the length of the number. -/

theorem div_one_w (n : Nat) : n / 1 = n :=
  (components n 1 n 0 (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
    ((Nat.add_zero _).trans (Nat.one_mul n))).1

theorem mod_mul_split (n a c : Nat) (ha : 0 < a) (hc : 0 < c) :
    n % (a * c) = a * (n / a % c) + n % a := by
  have e := Nat.add_lt_add_left (rem_lt n a ha) (a * (n / a % c))
  rw [← Nat.mul_succ] at e
  exact (components n (a * c) (n / a / c) (a * (n / a % c) + n % a) (Nat.mul_pos ha hc)
    (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left a (rem_lt _ c hc)))
    (by rw [mulA, ← Nat.add_assoc, ← Nat.mul_add, division _ _ hc, division _ _ ha])).2

theorem mod_mul_mod (n a c : Nat) (ha : 0 < a) (hc : 0 < c) : n % (a * c) % a = n % a := by
  rw [mod_mul_split n a c ha hc, add_mul_mod a _ _ ha]
  exact modSmall (rem_lt n a ha)

theorem mod_mul_div (n a c : Nat) (ha : 0 < a) (hc : 0 < c) : n % (a * c) / a = n / a % c :=
  (components (n % (a * c)) a (n / a % c) (n % a) ha (rem_lt n a ha)
    (mod_mul_split n a c ha hc).symm).1

theorem pow_succ_comm (X a : Nat) : X ^ (a + 1) = X * X ^ a :=
  (Nat.pow_succ X a).trans (Nat.mul_comm _ _)

theorem two_pow_succ (d : Nat) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d :=
  (Nat.pow_succ 2 d).trans (Nat.mul_two _)

/-- The low digits do not see the higher part of the number. -/
theorem digitsL_mod (X : Nat) (hX : 0 < X) : ∀ a n, digitsL X a (n % X ^ a) = digitsL X a n := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro n
    show n % X ^ (a + 1) % X :: digitsL X a (n % X ^ (a + 1) / X) = n % X :: digitsL X a (n / X)
    rw [pow_succ_comm, mod_mul_mod n X (X ^ a) hX (pow_pos_w X hX a),
      mod_mul_div n X (X ^ a) hX (pow_pos_w X hX a), ih (n / X)]

theorem coef_digitsL (X : Nat) (hX : 0 < X) : ∀ len n m, m < len →
    coefL (digitsL X len n) m = n / X ^ m % X := by
  intro len
  induction len with
  | zero => intro _ m h; exact absurd h (Nat.not_lt_of_le (Nat.zero_le m))
  | succ len ih =>
    intro n m h
    cases m with
    | zero =>
      show n % X = n / 1 % X
      rw [div_one_w]
    | succ m =>
      show coefL (digitsL X len (n / X)) m = n / X ^ (m + 1) % X
      rw [ih (n / X) m (Nat.lt_of_succ_lt_succ h), quot_quot n X (X ^ m) hX (pow_pos_w X hX m),
        pow_succ_comm]

theorem both_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

theorem digitsLe_join (X c : Nat) (hX : 0 < X) (b : Nat) : ∀ a n,
    digitsLe X c a n = true → digitsLe X c b (n / X ^ a) = true →
      digitsLe X c (a + b) n = true := by
  intro a
  induction a with
  | zero =>
    intro n _ h
    rw [Nat.zero_add]
    have h' : digitsLe X c b (n / 1) = true := h
    rw [div_one_w] at h'
    exact h'
  | succ a ih =>
    intro n h1 h2
    rw [Nat.add_right_comm a 1 b]
    have s := both_true h1
    have h2' : digitsLe X c b (n / X / X ^ a) = true := by
      rw [quot_quot n X (X ^ a) hX (pow_pos_w X hX a), ← pow_succ_comm]
      exact h2
    exact both_intro s.1 (ih (n / X) s.2 h2')

theorem digitsLe_mod (X c : Nat) (hX : 0 < X) : ∀ a n,
    digitsLe X c a (n % X ^ a) = true → digitsLe X c a n = true := by
  intro a
  induction a with
  | zero => intro _ _; rfl
  | succ a ih =>
    intro n h
    have s := both_true h
    have s1 : Nat.ble (n % X ^ (a + 1) % X) c = true := s.1
    have s2 : digitsLe X c a (n % X ^ (a + 1) / X) = true := s.2
    rw [pow_succ_comm, mod_mul_mod n X (X ^ a) hX (pow_pos_w X hX a)] at s1
    rw [pow_succ_comm, mod_mul_div n X (X ^ a) hX (pow_pos_w X hX a)] at s2
    exact both_intro s1 (ih (n / X) s2)

/-- All `2^d` low digits of `n` are at most `c`, read by halving. -/
noncomputable def digitsLeTree (X c : Nat) : Nat → Nat → Bool
  | 0, n => Nat.ble n c
  | d + 1, n => digitsLeTree X c d (n % X ^ 2 ^ d) && digitsLeTree X c d (n / X ^ 2 ^ d)

theorem digitsLeTree_sound (X c : Nat) (hX : 0 < X) (hc : c < X) : ∀ d n,
    digitsLeTree X c d n = true → digitsLe X c (2 ^ d) n = true := by
  intro d
  induction d with
  | zero =>
    intro n h
    have hn : n ≤ c := Nat.le_of_ble_eq_true h
    show (Nat.ble (n % X) c && true) = true
    rw [modSmall (Nat.lt_of_le_of_lt hn hc)]
    exact both_intro h rfl
  | succ d ih =>
    intro n h
    have s := both_true h
    rw [two_pow_succ]
    exact digitsLe_join X c hX (2 ^ d) (2 ^ d) n
      (digitsLe_mod X c hX (2 ^ d) n (ih _ s.1)) (ih _ s.2)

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
open Core.Radix
open Core.Poly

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

/-- `f 0 + ... + f (n - 1)` in the ring. -/
def sumR {α : Type} (O : OrderedRing α) : Nat → (Nat → α) → α
  | 0, _ => O.zero
  | n + 1, f => O.add (sumR O n f) (f n)

theorem sumR_congr {α : Type} (O : OrderedRing α) {f g : Nat → α} (h : ∀ i, f i = g i) :
    ∀ n, sumR O n f = sumR O n g
  | 0 => rfl
  | n + 1 => by
    show O.add (sumR O n f) (f n) = O.add (sumR O n g) (g n)
    rw [sumR_congr O h n, h n]

theorem cast_sumTo {α : Type} (O : OrderedRing α) (f : Nat → Nat) :
    ∀ n, natCast O (sumTo n f) = sumR O n (fun i => natCast O (f i))
  | 0 => rfl
  | n + 1 => by
    show natCast O (sumTo n f + f n) =
      O.add (sumR O n (fun i => natCast O (f i))) (natCast O (f n))
    rw [cast_add, cast_sumTo O f n]

theorem cast_cauchy {α : Type} (O : OrderedRing α) (f g : Nat → Nat) (m : Nat) :
    natCast O (cauchy f g m) =
      sumR O (m + 1) (fun i => O.mul (natCast O (f i)) (natCast O (g (m - i)))) :=
  (cast_sumTo O _ (m + 1)).trans (sumR_congr O (fun i => cast_mul O (f i) (g (m - i))) (m + 1))

/-! ## 5. Word kernels for the same knots (M5) and their truth (M6) -/

/-- M5. One term of a knot sum: the accumulator plus two products. -/
def knotStepWord (acc a b c d : UInt64) : UInt64 := acc + a * b + c * d

/-- M5. The knot test `same ≤ peak + cross` and `cross ≤ same + peak`: 1 inside, 0 outside. -/
def knotInsideWord (same cross peak : UInt64) : UInt64 :=
  if same ≤ peak + cross then (if cross ≤ same + peak then 1 else 0) else 0

/-- The word a checker holds after the first `n` terms of knot `m`. -/
noncomputable def knotAcc (a b c d : Nat → UInt64) (m : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => knotStepWord (knotAcc a b c d m n) (a n) (b (m - n)) (c n) (d (m - n))

/-- M5. One step of the checker is one call of the kernel. -/
theorem knotAcc_step (a b c d : Nat → UInt64) (m n : Nat) :
    knotAcc a b c d m (n + 1) =
      knotStepWord (knotAcc a b c d m n) (a n) (b (m - n)) (c n) (d (m - n)) := rfl

/-- M3/M4. After every prefix of the terms the word is the integer partial sum, as long as
    the sum so far fits in 64 bits: the accumulator never wraps on the way. -/
theorem knotAcc_exact (a b c d : Nat → UInt64) (m : Nat) : ∀ n,
    noWrap64 (sumTo n (fun i => (a i).toNat * (b (m - i)).toNat + (c i).toNat * (d (m - i)).toNat)) →
      (knotAcc a b c d m n).toNat =
        sumTo n (fun i => (a i).toNat * (b (m - i)).toNat + (c i).toNat * (d (m - i)).toNat)
  | 0, _ => rfl
  | n + 1, h => by
    have h' : noWrap64 (sumTo n (fun i => (a i).toNat * (b (m - i)).toNat +
        (c i).toNat * (d (m - i)).toNat) +
        ((a n).toNat * (b (m - n)).toNat + (c n).toNat * (d (m - n)).toNat)) := h
    have ih := knotAcc_exact a b c d m n (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h')
    have hterm := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h'
    have e1 := u64_mul_noWrap (a n) (b (m - n)) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hterm)
    have e2 := u64_mul_noWrap (c n) (d (m - n)) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hterm)
    have h'' := h'
    rw [← Nat.add_assoc] at h''
    have e3 := u64_add_noWrap (knotAcc a b c d m n) (a n * b (m - n)) (by
      rw [ih, e1]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h'')
    have e4 := u64_add_noWrap (knotAcc a b c d m n + a n * b (m - n)) (c n * d (m - n)) (by
      rw [e3, ih, e1, e2]
      exact h'')
    rw [knotAcc_step]
    show (knotAcc a b c d m n + a n * b (m - n) + c n * d (m - n)).toNat = _
    rw [e4, e3, ih, e1, e2, Nat.add_assoc]
    rfl

/-- M6. For all words whose two sums fit: the kernel answers 1 exactly when both integer
    inequalities hold. -/
theorem knotInsideWord_one_iff (same cross peak : UInt64)
    (h1 : noWrap64 (peak.toNat + cross.toNat)) (h2 : noWrap64 (same.toNat + peak.toNat)) :
    knotInsideWord same cross peak = 1 ↔
      (same.toNat ≤ peak.toNat + cross.toNat ∧ cross.toNat ≤ same.toNat + peak.toNat) := by
  have e1 := u64_add_noWrap peak cross h1
  have e2 := u64_add_noWrap same peak h2
  unfold knotInsideWord
  constructor
  · intro h
    by_cases c1 : same ≤ peak + cross
    · rw [ite_t c1] at h
      by_cases c2 : cross ≤ same + peak
      · exact ⟨e1 ▸ UInt64.le_iff_toNat_le.mp c1, e2 ▸ UInt64.le_iff_toNat_le.mp c2⟩
      · rw [ite_f c2] at h
        exact absurd h (by decide)
    · rw [ite_f c1] at h
      exact absurd h (by decide)
  · intro h
    have c1 : same ≤ peak + cross := UInt64.le_iff_toNat_le.mpr (e1 ▸ h.1)
    have c2 : cross ≤ same + peak := UInt64.le_iff_toNat_le.mpr (e2 ▸ h.2)
    rw [ite_t c1, ite_t c2]

/-! ## 6. From the words of a checker to every shift (M7) -/

/-- Word `m` of a list, zero beyond its end. -/
noncomputable def coefW : List UInt64 → Nat → UInt64
  | [], _ => 0
  | a :: as, m =>
    match m with
    | 0 => a
    | m + 1 => coefW as m

/-- The integers a list of words stands for. -/
noncomputable def natsOf : List UInt64 → List Nat
  | [] => []
  | a :: as => a.toNat :: natsOf as

theorem coefW_toNat (l : List UInt64) : ∀ m, (coefW l m).toNat = coefL (natsOf l) m := by
  induction l with
  | nil => intro _; rfl
  | cons a as ih =>
    intro m
    cases m with
    | zero => rfl
    | succ m => exact ih m

theorem natsOf_length : ∀ l : List UInt64, (natsOf l).length = l.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (natsOf_length as)

end Core.StepConv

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
open Core.Radix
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

theorem pow_mul_w (b a : Nat) : ∀ c, (b ^ a) ^ c = b ^ (a * c)
  | 0 => rfl
  | c + 1 => (congrArg (· * b ^ a) (pow_mul_w b a c)).trans (pow_add_w b (a * c) a)

theorem shr_pow (w a n : Nat) : n >>> (w * a) = n / (2 ^ w) ^ a :=
  (shr_eq n (w * a)).trans (congrArg (n / ·) (pow_mul_w 2 w a).symm)

theorem shl_pow (w a n : Nat) : n <<< (w * a) = n * (2 ^ w) ^ a :=
  (shl_eq n (w * a)).trans (congrArg (n * ·) (pow_mul_w 2 w a).symm)

/-- A number with nothing above digit `a` is below `(2^w)^a`. -/
theorem lt_of_shr_zero (w a n : Nat) (h : n >>> (w * a) = 0) : n < (2 ^ w) ^ a := by
  have hK := pow_pos_w (2 ^ w) (pow_pos_w 2 (by decide) w) a
  have d := division n ((2 ^ w) ^ a) hK
  rw [← shr_pow, h, Nat.mul_zero, Nat.zero_add] at d
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq d.symm) (rem_lt n _ hK)

/-! ## 2. The halving tree with shifts -/

/-- All `2^d` low digits of `w` bits of `n` are at most `c`, read by halving with shifts.
    Written with the recursors and the basic functions themselves, so that a kernel takes one
    step per operation: the low half is tested first, the high half only if the low half
    passes. -/
noncomputable def digitsLeShift (w c d : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun n => Nat.ble n c)
    (fun d ih n =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight n (Nat.mul w (Nat.pow 2 d))))
        (ih (Nat.sub n (Nat.shiftLeft (Nat.shiftRight n (Nat.mul w (Nat.pow 2 d)))
          (Nat.mul w (Nat.pow 2 d)))))) d

theorem digitsLeShift_succ (w c d n : Nat) : digitsLeShift w c (d + 1) n =
    (digitsLeShift w c d (n - (n >>> (w * 2 ^ d)) <<< (w * 2 ^ d)) &&
      digitsLeShift w c d (n >>> (w * 2 ^ d))) := rfl

theorem digitsLeShift_eq (w c : Nat) : ∀ d n, digitsLeShift w c d n = digitsLeTree (2 ^ w) c d n
  | 0, _ => rfl
  | d + 1, n => by
    show digitsLeShift w c (d + 1) n =
      (digitsLeTree (2 ^ w) c d (n % (2 ^ w) ^ 2 ^ d) && digitsLeTree (2 ^ w) c d (n / (2 ^ w) ^ 2 ^ d))
    rw [digitsLeShift_succ, low_eq, shr_eq, digitsLeShift_eq w c d, digitsLeShift_eq w c d,
      pow_mul_w 2 w (2 ^ d)]

/-! ## 3. Blocks: every check holds only one block of digits -/

/-- Block `t` of `2^k` digits of `w` bits of `n`. -/
noncomputable def block (w k t n : Nat) : Nat :=
  n >>> (w * (t * 2 ^ k)) - (n >>> (w * (t * 2 ^ k)) >>> (w * 2 ^ k)) <<< (w * 2 ^ k)

theorem block_eq (w k t n : Nat) : block w k t n = n / (2 ^ w) ^ (t * 2 ^ k) % (2 ^ w) ^ 2 ^ k := by
  unfold block
  rw [low_eq, shr_pow, ← pow_mul_w 2 w (2 ^ k)]

/-- Every digit of block `t` of `n` is at most `c`. -/
noncomputable def blockLe (w c k n t : Nat) : Bool := digitsLeShift w c k (block w k t n)

/-- The checks `f 0, ..., f (T - 1)` all pass. -/
def allBlocks (f : Nat → Bool) : Nat → Prop
  | 0 => True
  | T + 1 => allBlocks f T ∧ f T = true

theorem allBlocks_get (f : Nat → Bool) : ∀ T, allBlocks f T → ∀ t, t < T → f t = true
  | 0, _, t, h => absurd h (Nat.not_lt_of_le (Nat.zero_le t))
  | T + 1, h, t, ht =>
    Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht))
      (fun e => (congrArg f e).trans h.2)
      (fun l => allBlocks_get f T h.1 t l)

theorem digitsLe_blocks (X c L : Nat) (hX : 0 < X) : ∀ T n,
    (∀ t, t < T → digitsLe X c L (n / X ^ (t * L) % X ^ L) = true) → digitsLe X c (T * L) n = true
  | 0, n, _ => (congrArg (fun len => digitsLe X c len n) (Nat.zero_mul L)).trans rfl
  | T + 1, n, h => by
    have h0 : digitsLe X c L (n / 1 % X ^ L) = true := by
      have t := h 0 (Nat.zero_lt_succ T)
      rw [Nat.zero_mul] at t
      exact t
    rw [div_one_w] at h0
    have hrest : digitsLe X c (T * L) (n / X ^ L) = true :=
      digitsLe_blocks X c L hX T (n / X ^ L) (fun t ht => by
        have s := h (t + 1) (Nat.succ_lt_succ ht)
        rw [Nat.succ_mul, Nat.add_comm (t * L) L] at s
        rw [quot_quot n (X ^ L) (X ^ (t * L)) (pow_pos_w X hX L) (pow_pos_w X hX (t * L)),
          pow_add_w X L (t * L)]
        exact s)
    rw [Nat.succ_mul, Nat.add_comm (T * L) L]
    exact digitsLe_join X c hX (T * L) L n (digitsLe_mod X c hX L n h0) hrest

/-- M7 for blocks: if every block passes its shift check, every digit is bounded. -/
theorem blocks_digitsLe (w c k n T : Nat) (hc : c < 2 ^ w) (h : allBlocks (blockLe w c k n) T) :
    digitsLe (2 ^ w) c (T * 2 ^ k) n = true :=
  digitsLe_blocks (2 ^ w) c (2 ^ k) (pow_pos_w 2 (by decide) w) T n (fun t ht => by
    have b : digitsLeShift w c k (block w k t n) = true := allBlocks_get _ T h t ht
    rw [digitsLeShift_eq, block_eq] at b
    exact digitsLeTree_sound (2 ^ w) c (pow_pos_w 2 (by decide) w) hc k _ b)

/-! ## 4. Sums of digits -/

theorem listSum_le (X c : Nat) : ∀ len n, digitsLe X c len n = true →
    listSum (digitsL X len n) ≤ len * c
  | 0, _, _ => Nat.zero_le _
  | len + 1, n, h =>
    Nat.le_trans
      (Nat.add_le_add (Nat.le_of_ble_eq_true (both_true h).1)
        (listSum_le X c len (n / X) (both_true h).2))
      (Nat.le_of_eq ((Nat.add_comm c (len * c)).trans (Nat.succ_mul len c).symm))

theorem mod_add_mod_w (a e m : Nat) (hm : 0 < m) : (a + e % m) % m = (a + e) % m := by
  have t := add_mul_mod m (e / m) (a + e % m) hm
  rw [Nat.add_left_comm, division e m hm] at t
  exact t.symm

/-- Casting out `m` in radix `m + 1`: a packed number and the sum of its digits leave the
    same remainder. -/
theorem eval_mod (m : Nat) (hm : 0 < m) : ∀ l : List Nat, evalRadix (m + 1) l % m = listSum l % m
  | [] => rfl
  | a :: l => by
    show (a + (m + 1) * evalRadix (m + 1) l) % m = (a + listSum l) % m
    rw [Nat.succ_mul m, Nat.add_left_comm, add_mul_mod m _ _ hm,
      ← mod_add_mod_w a (evalRadix (m + 1) l) m hm, eval_mod m hm l, mod_add_mod_w a (listSum l) m hm]

end Core.Long

-- [trism-project] module Core.CrossConv

/-!
# Core.CrossConv — L0 cross-convolution of two nonnegative step functions, at every shift

Two step functions on equal cells of width `h` with natural-number heights `a_i` and `b_j` have
the cross-convolution

    (f * g)((k + θ) h) = h ((1 - θ) c_(k-1) + θ c_k),      c_m = a_0 b_m + ... + a_m b_0,

because the overlap of two cells is a tent of the shift. With `b` read from the right end this
is the cross-correlation of the two functions, and with `b_j = D - a_(n-1-j)` it is the overlap
of `f = a / D` with `1 - f`. The module proves, in every ordered commutative ring with `0 ≤ 1`:

* integer bounds on the knots `c_m` bound the profile at every shift, and a bound relative to
  an integer normalisation is decided by one integer inequality;
* the long check: one product of two packed numbers and block-wise digit conditions decide
  every knot, and the mirrored complement is checked by halving with shifts;
* the truth of the word kernels of `Core.StepConv` on the same knots.

Information read later: for each knot only whether it is at most `M` (one bit, combined by
`and`), and for one knot whether it equals `M`. Time is the knot index; it is known before the
pass. Widths: a height is at most `D`, a digit of the packed product is below `2^w`, a knot is
at most `cells * D^2`.
-/

namespace Core.CrossConv

open Core.Word
open Core.Algebra
open Core.IntervalWord
open Core.Radix
open Core.Poly
open Core.StepConv
open Core.Long

/-! ## 1. Knots of the cross-convolution and the profile between them -/

/-- Knot `m` of the cross-convolution, in units of the cell width:
    `a_0 b_m + a_1 b_(m-1) + ... + a_m b_0`. -/
def crossKnot {α : Type} (O : OrderedRing α) (a b : Nat → Nat) (m : Nat) : α :=
  sumR O (m + 1) (fun i => O.mul (natCast O (a i)) (natCast O (b (m - i))))

/-- The values at the grid of shifts: zero where the supports only touch, then the knots. -/
def crossProfile {α : Type} (O : OrderedRing α) (a b : Nat → Nat) : Nat → α
  | 0 => O.zero
  | j + 1 => crossKnot O a b j

/-- Every knot is at most `M`. -/
def Below (a b : Nat → Nat) (M : Nat) : Prop := ∀ m, cauchy a b m ≤ M

/-- M1. A knot is the image of the integer Cauchy sum. -/
theorem crossKnot_eq {α : Type} (O : OrderedRing α) (a b : Nat → Nat) (m : Nat) :
    crossKnot O a b m = natCast O (cauchy a b m) :=
  (cast_cauchy O a b m).symm

/-- M4. Integer knot facts bound every grid value in the ring, from below by zero. -/
theorem crossProfile_bounded {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (a b : Nat → Nat) (M : Nat) (hb : Below a b M) :
    ∀ j, O.le O.zero (crossProfile O a b j) ∧ O.le (crossProfile O a b j) (natCast O M)
  | 0 => ⟨O.le_refl _, cast_nonneg O h01 M⟩
  | j + 1 => by
    show O.le O.zero (crossKnot O a b j) ∧ O.le (crossKnot O a b j) (natCast O M)
    rw [crossKnot_eq]
    exact ⟨cast_nonneg O h01 _, cast_le O h01 (hb j)⟩

/-- M3. At every shift, in every cell: the profile between two adjacent knots stays in
    `[0, M]`. `lam` and `mu` are the barycentric weights of the shift inside its cell. -/
theorem cross_bound {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (a b : Nat → Nat) (M : Nat) (hb : Below a b M) (k : Nat) (lam mu : α)
    (hl : O.le O.zero lam) (hm : O.le O.zero mu) (hs : O.add lam mu = O.one) :
    O.le O.zero (interp O (crossProfile O a b) k lam mu) ∧
      O.le (interp O (crossProfile O a b) k lam mu) (natCast O M) :=
  ⟨convex_ge O hl hm hs (crossProfile_bounded O h01 a b M hb k).1
      (crossProfile_bounded O h01 a b M hb (k + 1)).1,
   convex_le O hl hm hs (crossProfile_bounded O h01 a b M hb k).2
      (crossProfile_bounded O h01 a b M hb (k + 1)).2⟩

/-- M7. The bound relative to an integer normalisation, at every shift: with `C M ≤ B` in the
    integers, `C` times the profile is at most `B`. -/
theorem cross_scaled_bound {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (a b : Nat → Nat) (M C B : Nat) (hb : Below a b M) (hratio : C * M ≤ B)
    (k : Nat) (lam mu : α) (hl : O.le O.zero lam) (hm : O.le O.zero mu)
    (hs : O.add lam mu = O.one) :
    O.le (O.mul (natCast O C) (interp O (crossProfile O a b) k lam mu)) (natCast O B) := by
  have c := cast_le O h01 hratio
  rw [cast_mul] at c
  exact O.le_trans (mul_le_mul_left O (cast_nonneg O h01 C)
    (cross_bound O h01 a b M hb k lam mu hl hm hs).2) c

/-- M2. Where the integer knot equals `M` the profile attains the bound. -/
theorem cross_attains {α : Type} (O : OrderedRing α) (a b : Nat → Nat) (M m : Nat)
    (hpeak : cauchy a b m = M) :
    interp O (crossProfile O a b) m O.zero O.one = natCast O M := by
  rw [interp_right]
  show crossKnot O a b m = natCast O M
  rw [crossKnot_eq, hpeak]

/-- M2. With the exact ratio, `C M = B`, the relative bound is attained too. -/
theorem cross_scaled_attained {α : Type} (O : OrderedRing α) (a b : Nat → Nat) (M C B m : Nat)
    (hratio : C * M = B) (hpeak : cauchy a b m = M) :
    O.mul (natCast O C) (interp O (crossProfile O a b) m O.zero O.one) = natCast O B := by
  rw [cross_attains O a b M m hpeak, ← cast_mul, hratio]

theorem below_mono {a b : Nat → Nat} {M M' : Nat} (h : Below a b M) (hle : M ≤ M') :
    Below a b M' := fun m => Nat.le_trans (h m) hle

/-- M2. Necessary and sufficient: once one knot attains `M`, the knot facts hold for a bound
    `M'` exactly when `M ≤ M'`. -/
theorem below_iff_of_peak (a b : Nat → Nat) (M m : Nat) (hb : Below a b M)
    (hpeak : cauchy a b m = M) (M' : Nat) : Below a b M' ↔ M ≤ M' :=
  ⟨fun h => Nat.le_trans (Nat.le_of_eq hpeak.symm) (h m), fun hle => below_mono hb hle⟩

/-! ## 2. The mirrored complement: the overlap of `f` with `1 - f` -/

/-- The mirrored complement of `a` on `n` cells with ceiling `D`: entry `j` is
    `D - a_(n-1-j)` inside the cells and zero outside. With `f = a / D` these are the heights of
    `1 - f` read from the right end, so the Cauchy sums of `a` with it are the overlaps of `f`
    with `1 - f` at the grid shifts. -/
def comp (a : Nat → Nat) (n D : Nat) (j : Nat) : Nat := if j < n then D - a (n - (j + 1)) else 0

/-- `b` is the mirrored complement of `a` on `n` cells: cell `i` of `a` and cell `j` of `b`
    with `i + j = n - 1` add up to `D`. -/
def Mirror (a b : Nat → Nat) (n D : Nat) : Prop := ∀ i j, i + j + 1 = n → a i + b j = D

theorem mirror_index {i n : Nat} (h : i < n) : i + (n - (i + 1)) + 1 = n :=
  (Nat.add_right_comm i (n - (i + 1)) 1).trans
    ((Nat.add_comm (i + 1) (n - (i + 1))).trans (putBack (Nat.succ_le_of_lt h)))

/-- M4. So does the second. -/
theorem mirror_le_right {a b : Nat → Nat} {n D : Nat} (hm : Mirror a b n D)
    (hz : ∀ j, n ≤ j → b j = 0) (j : Nat) : b j ≤ D :=
  Or.elim (Nat.lt_or_ge j n)
    (fun hlt => Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_of_eq (hm (n - (j + 1)) j (putBack (Nat.succ_le_of_lt hlt)))))
    (fun hge => Nat.le_trans (Nat.le_of_eq (hz j hge)) (Nat.zero_le D))

/-- M1. A mirrored partner that vanishes outside the cells is the complement itself. -/
theorem mirror_comp {a b : Nat → Nat} {n D : Nat} (hm : Mirror a b n D)
    (hz : ∀ j, n ≤ j → b j = 0) (j : Nat) : b j = comp a n D j := by
  unfold comp
  cases Nat.lt_or_ge j n with
  | inl hlt =>
    have t := hm (n - (j + 1)) j (putBack (Nat.succ_le_of_lt hlt))
    rw [ite_t hlt, ← t, add_sub_left]
  | inr hge =>
    rw [ite_f (Nat.not_lt_of_le hge)]
    exact hz j hge

/-- M1. The knots against a mirrored partner are the overlap knots of `a` with its own
    complement. -/
theorem cauchy_mirror {a b : Nat → Nat} {n D : Nat} (hm : Mirror a b n D)
    (hz : ∀ j, n ≤ j → b j = 0) (m : Nat) : cauchy a b m = cauchy a (comp a n D) m :=
  sumTo_congr (m + 1) (fun i _ => congrArg (fun t => a i * t) (mirror_comp hm hz (m - i)))

/-! ## 3. Digits of packed numbers -/

/-- The low digits do not see what lies above them. -/
theorem digit_mod (X : Nat) (hX : 0 < X) (L x r : Nat) (hr : r < L) :
    x % X ^ L / X ^ r % X = x / X ^ r % X := by
  have e : coefL (digitsL X L (x % X ^ L)) r = coefL (digitsL X L x) r :=
    congrArg (fun l => coefL l r) (digitsL_mod X hX L x)
  rw [coef_digitsL X hX L _ r hr, coef_digitsL X hX L _ r hr] at e
  exact e

/-- Digit `r` above the first `L` digits is digit `L + r`. -/
theorem digit_div (X : Nat) (hX : 0 < X) (L x r : Nat) :
    x / X ^ L / X ^ r % X = x / X ^ (L + r) % X := by
  rw [quot_quot x (X ^ L) (X ^ r) (pow_pos_w X hX L) (pow_pos_w X hX r), pow_add_w]

/-- A bound on every digit, read by index, is the digit condition of `Core.Poly`. -/
theorem digitsLe_of_digits (X c : Nat) (hX : 0 < X) : ∀ len n,
    (∀ i, i < len → n / X ^ i % X ≤ c) → digitsLe X c len n = true
  | 0, _, _ => rfl
  | len + 1, n, h => by
    have h0 : n / 1 % X ≤ c := h 0 (Nat.zero_lt_succ len)
    rw [div_one_w] at h0
    exact both_intro (Nat.ble_eq_true_of_le h0)
      (digitsLe_of_digits X c hX len (n / X) (fun i hi => by
        have t := h (i + 1) (Nat.succ_lt_succ hi)
        rw [pow_succ_comm, ← quot_quot n X (X ^ i) hX (pow_pos_w X hX i)] at t
        exact t))

/-- Splitting an index pair `r + s + 1 = A + L` whose first index lies in the low `L`. -/
theorem pair_low {A L r s : Nat} (hlt : r < L) (h : r + s + 1 = A + L) :
    A ≤ s ∧ r + (s - A) + 1 = L := by
  have hs : A ≤ s := Nat.le_of_not_lt (fun hsl => by
    have t1 : s + (r + 1) ≤ s + L := Nat.add_le_add_left (Nat.succ_le_of_lt hlt) s
    have t2 : s + L < A + L := Nat.add_lt_add_right hsl L
    have t3 : r + s + 1 = s + (r + 1) := by rw [Nat.add_comm r s, Nat.add_assoc]
    exact Nat.lt_irrefl (A + L) (Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm)
      (Nat.lt_of_le_of_lt (Nat.le_of_eq t3) (Nat.lt_of_le_of_lt t1 t2))))
  refine ⟨hs, ?_⟩
  have e : r + (s - A) + 1 + A = L + A := by
    rw [Nat.add_right_comm (r + (s - A)) 1 A, Nat.add_assoc r (s - A) A, putBack hs, Nat.add_comm L A]
    exact h
  exact Core.Word.cancelR A e

/-- Splitting an index pair `r + s + 1 = A + L` whose first index lies above the low `L`. -/
theorem pair_high {A L r s : Nat} (hge : L ≤ r) (h : r + s + 1 = A + L) : r - L + s + 1 = A := by
  have e : r - L + s + 1 + L = A + L := by
    rw [Nat.add_right_comm (r - L + s) 1 L, Nat.add_right_comm (r - L) s L, putBack hge]
    exact h
  exact Core.Word.cancelR L e

theorem add_sub_of_le_w {L r : Nat} (h : L ≤ r) : L + (r - L) = r :=
  (Nat.add_comm L (r - L)).trans (putBack h)

/-! ## 4. The mirror check by halving with shifts -/

/-- The `2^d` low digits of `x` and of `y` (digits of `w` bits) are mirror images with sum `D`:
    digit `r` of `x` plus digit `2^d - 1 - r` of `y` is `D`. Read by halving with shifts: the low
    half of `x` meets the high half of `y`. Written with the recursors and the basic functions
    themselves, so that a kernel takes one step per operation. -/
noncomputable def mirrorShift (w D d : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun x y => Nat.beq (Nat.add x y) D)
    (fun d ih x y =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight x (Nat.mul w (Nat.pow 2 d)))
          (Nat.sub y (Nat.shiftLeft (Nat.shiftRight y (Nat.mul w (Nat.pow 2 d)))
            (Nat.mul w (Nat.pow 2 d)))))
        (ih (Nat.sub x (Nat.shiftLeft (Nat.shiftRight x (Nat.mul w (Nat.pow 2 d)))
            (Nat.mul w (Nat.pow 2 d))))
          (Nat.shiftRight y (Nat.mul w (Nat.pow 2 d))))) d

theorem mirrorShift_succ (w D d x y : Nat) : mirrorShift w D (d + 1) x y =
    (mirrorShift w D d (x - (x >>> (w * 2 ^ d)) <<< (w * 2 ^ d)) (y >>> (w * 2 ^ d)) &&
      mirrorShift w D d (x >>> (w * 2 ^ d)) (y - (y >>> (w * 2 ^ d)) <<< (w * 2 ^ d))) := rfl

/-- M7 for one tree: an accepted pair has mirrored digits. The ceiling `D` is below the radix,
    so the two numbers at a leaf are single digits. -/
theorem mirrorShift_sound (w D : Nat) (hD : D < 2 ^ w) : ∀ d x y, mirrorShift w D d x y = true →
    ∀ r s, r + s + 1 = 2 ^ d → x / (2 ^ w) ^ r % 2 ^ w + y / (2 ^ w) ^ s % 2 ^ w = D
  | 0, x, y, h, r, s, hrs => by
    have hxy : x + y = D := Nat.eq_of_beq_eq_true h
    have h0 : r + s = 0 := Nat.succ.inj hrs
    have hr : r = 0 := Nat.eq_zero_of_add_eq_zero_right h0
    have hs : s = 0 := Nat.eq_zero_of_add_eq_zero_left h0
    subst hr
    subst hs
    show x / 1 % 2 ^ w + y / 1 % 2 ^ w = D
    rw [div_one_w, div_one_w,
      modSmall (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq hxy)) hD),
      modSmall (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left y x) (Nat.le_of_eq hxy)) hD)]
    exact hxy
  | d + 1, x, y, h, r, s, hrs => by
    have hX : 0 < 2 ^ w := pow_pos_w 2 (by decide) w
    rw [mirrorShift_succ, low_eq, low_eq, shr_eq, shr_eq, ← pow_mul_w 2 w (2 ^ d)] at h
    have hh := both_true h
    rw [two_pow_succ] at hrs
    cases Nat.lt_or_ge r (2 ^ d) with
    | inl hlt =>
      have p := pair_low hlt hrs
      have ih := mirrorShift_sound w D hD d _ _ hh.1 r (s - 2 ^ d) p.2
      rw [digit_mod (2 ^ w) hX (2 ^ d) x r hlt, digit_div (2 ^ w) hX (2 ^ d) y (s - 2 ^ d),
        add_sub_of_le_w p.1] at ih
      exact ih
    | inr hge =>
      have p := pair_high hge hrs
      have hs : s < 2 ^ d := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_left (s + 1) (r - 2 ^ d))
        (Nat.le_of_eq ((Nat.add_assoc (r - 2 ^ d) s 1).symm.trans p)))
      have ih := mirrorShift_sound w D hD d _ _ hh.2 (r - 2 ^ d) s p
      rw [digit_div (2 ^ w) hX (2 ^ d) x (r - 2 ^ d), add_sub_of_le_w hge,
        digit_mod (2 ^ w) hX (2 ^ d) y s hs] at ih
      exact ih

/-- Block `t` of `x` against block `T - 1 - t` of `y`, each of `2^k` digits. -/
noncomputable def mirrorBlock (w D k T x y t : Nat) : Bool :=
  mirrorShift w D k (block w k t x) (block w k (T - (t + 1)) y)

theorem block_succ (w k t x : Nat) : block w k (t + 1) x = block w k t (x / (2 ^ w) ^ 2 ^ k) := by
  have hX : 0 < 2 ^ w := pow_pos_w 2 (by decide) w
  rw [block_eq, block_eq, quot_quot x _ _ (pow_pos_w _ hX _) (pow_pos_w _ hX _), pow_add_w,
    Nat.succ_mul, Nat.add_comm (2 ^ k) (t * 2 ^ k)]

/-- M7 for blocks: if every block of `x` passes against the opposite block of `y`, the digits
    of the two numbers are mirror images over all `T * 2^k` cells. -/
theorem mirror_blocks (w D k : Nat) (hD : D < 2 ^ w) : ∀ T x y,
    (∀ t, t < T → mirrorBlock w D k T x y t = true) →
    ∀ i j, i + j + 1 = T * 2 ^ k → x / (2 ^ w) ^ i % 2 ^ w + y / (2 ^ w) ^ j % 2 ^ w = D
  | 0, _, _, _, i, j, hij =>
    absurd (Nat.le_of_eq (hij.trans (Nat.zero_mul _))) (Nat.not_succ_le_zero (i + j))
  | T + 1, x, y, h, i, j, hij => by
    have hX : 0 < 2 ^ w := pow_pos_w 2 (by decide) w
    rw [Nat.succ_mul] at hij
    cases Nat.lt_or_ge i (2 ^ k) with
    | inl hlt =>
      have p := pair_low hlt hij
      have b : mirrorShift w D k (block w k 0 x) (block w k T y) = true := h 0 (Nat.zero_lt_succ T)
      have t := mirrorShift_sound w D hD k _ _ b i (j - T * 2 ^ k) p.2
      rw [block_eq, block_eq, digit_mod (2 ^ w) hX (2 ^ k) _ i hlt,
        digit_mod (2 ^ w) hX (2 ^ k) _ (j - T * 2 ^ k)
          (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_left (j - T * 2 ^ k + 1) i)
            (Nat.le_of_eq ((Nat.add_assoc i (j - T * 2 ^ k) 1).symm.trans p.2)))),
        digit_div (2 ^ w) hX (T * 2 ^ k) y (j - T * 2 ^ k), add_sub_of_le_w p.1, Nat.zero_mul] at t
      have t' : x / 1 / (2 ^ w) ^ i % 2 ^ w + y / (2 ^ w) ^ j % 2 ^ w = D := t
      rw [div_one_w] at t'
      exact t'
    | inr hge =>
      have p := pair_high hge hij
      have ih := mirror_blocks w D k hD T (x / (2 ^ w) ^ 2 ^ k) y (fun t ht => by
        have b : mirrorShift w D k (block w k (t + 1) x) (block w k (T + 1 - (t + 1 + 1)) y) = true :=
          h (t + 1) (Nat.succ_lt_succ ht)
        rw [block_succ, Nat.succ_sub_succ_eq_sub T (t + 1)] at b
        exact b) (i - 2 ^ k) j p
      rw [digit_div (2 ^ w) hX (2 ^ k) x (i - 2 ^ k), add_sub_of_le_w hge] at ih
      exact ih

theorem blocks_mirror (w D k T x y : Nat) (hD : D < 2 ^ w)
    (h : allBlocks (mirrorBlock w D k T x y) T) :
    ∀ i j, i + j + 1 = T * 2 ^ k → x / (2 ^ w) ^ i % 2 ^ w + y / (2 ^ w) ^ j % 2 ^ w = D :=
  mirror_blocks w D k hD T x y (fun t ht => allBlocks_get _ T h t ht)

/-- Mirrored digits are mirrored coefficient lists. -/
theorem digits_mirror (X : Nat) (hX : 0 < X) (n D P R : Nat)
    (h : ∀ i j, i + j + 1 = n → P / X ^ i % X + R / X ^ j % X = D) :
    Mirror (coefL (digitsL X n P)) (coefL (digitsL X n R)) n D := by
  intro i j hij
  rw [coef_digitsL X hX n P i (Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right i j))
      (Nat.le_of_eq hij))),
    coef_digitsL X hX n R j (Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left j i))
      (Nat.le_of_eq hij)))]
  exact h i j hij

/-! ## 5. The long check: one product decides every knot -/

/-- M1. If the Cauchy sums of two lists stay below the radix, the digits of the product of
    the two packed numbers are those sums: one multiplication computes every knot. -/
theorem product_digits (X : Nat) (hX : 0 < X) (pl rl : List Nat) (len B : Nat)
    (hB : ∀ m, cauchy (coefL pl) (coefL rl) m ≤ B) (hBX : B < X)
    (hlt : evalRadix X pl * evalRadix X rl < X ^ len) (m : Nat) :
    coefL (digitsL X len (evalRadix X pl * evalRadix X rl)) m = cauchy (coefL pl) (coefL rl) m := by
  have key := eval_inj X hX (digitsL X len (evalRadix X pl * evalRadix X rl)) (mulL pl rl)
    (coef_digitsL_lt X hX len _)
    (fun k => by
      rw [coef_mulL]
      exact Nat.lt_of_le_of_lt (hB k) hBX)
    (by rw [eval_digitsL X hX len _ hlt, eval_mulL]) m
  rw [coef_mulL] at key
  exact key

/-- What the long check establishes about two packed numbers `P` and `R`: every digit of the
    product is at most `M`, and digit `m` of the product is knot `m` of the two digit lists. -/
def CrossSettled (X M la lb len P R : Nat) : Prop :=
  digitsLe X M len (P * R) = true ∧
    ∀ m, coefL (digitsL X len (P * R)) m =
      cauchy (coefL (digitsL X la P)) (coefL (digitsL X lb R)) m

/-- M7. The long certificate of a cross-convolution. The heights are the digits of `P` (at most
    `ca` each, `la` of them) and of `R` (at most `cb`, `lb` of them). A knot is at most the sum
    of one list times the largest entry of the other, so the digits need only hold
    `la ca cb`. With the block checks of the product `P R` every knot is decided. -/
theorem cross_settled (X w M ca cb la lb T k P R : Nat) (hXw : 2 ^ w = X)
    (hP : P >>> (w * la) = 0) (hR : R >>> (w * lb) = 0)
    (hdigP : digitsLe X ca la P = true) (hdigR : digitsLe X cb lb R = true)
    (hfit : la * ca * cb < X) (hM : M < X)
    (htop : (P * R) >>> (w * (T * 2 ^ k)) = 0)
    (hblk : allBlocks (blockLe w M k (P * R)) T) :
    CrossSettled X M la lb (T * 2 ^ k) P R := by
  subst hXw
  have hX : 0 < 2 ^ w := pow_pos_w 2 (by decide) w
  have eP := eval_digitsL (2 ^ w) hX la P (lt_of_shr_zero w la P hP)
  have eR := eval_digitsL (2 ^ w) hX lb R (lt_of_shr_zero w lb R hR)
  refine ⟨blocks_digitsLe w M k _ T hM hblk, fun m => ?_⟩
  have key := product_digits (2 ^ w) hX (digitsL (2 ^ w) la P) (digitsL (2 ^ w) lb R) (T * 2 ^ k)
    (la * ca * cb)
    (fun j => Nat.le_trans
      (cauchy_le_sum_max _ _ cb (fun i => coef_le_of_digitsLe (2 ^ w) cb lb R i hdigR) j)
      (Nat.mul_le_mul_right cb (listSum_le (2 ^ w) ca la P hdigP)))
    hfit (by
      rw [eP, eR]
      exact lt_of_shr_zero w _ _ htop) m
  rw [eP, eR] at key
  exact key

/-- The sum of the heights is the remainder of the packed number modulo `X - 1`. -/
theorem digits_sum (X m w c n P : Nat) (hXw : 2 ^ w = X) (hXm : X = m + 1) (hm : 0 < m)
    (hP : P >>> (w * n) = 0) (hdig : digitsLe X c n P = true) (hsmall : n * c < m) :
    listSum (digitsL X n P) = P % m := by
  have hlt : P < X ^ n := by
    rw [← hXw]
    exact lt_of_shr_zero w n P hP
  subst hXm
  have e := eval_mod m hm (digitsL (m + 1) n P)
  rw [eval_digitsL (m + 1) (Nat.zero_lt_succ m) n P hlt,
    modSmall (Nat.lt_of_le_of_lt (listSum_le (m + 1) c n P hdig) hsmall)] at e
  exact e.symm

/-! ## 6. The long overlap check: heights in a box against their own complement -/

/-- What the long overlap check establishes about the heights (the digits of `P`): they lie in
    the box `[0, D]`, the digits of `R` are their mirrored complement, and the product of the
    two packed numbers is settled. -/
def OverlapSettled (X D M n len P R : Nat) : Prop :=
  (∀ i, coefL (digitsL X n P) i ≤ D) ∧
    Mirror (coefL (digitsL X n P)) (coefL (digitsL X n R)) n D ∧
    digitsLe X D n P = true ∧ CrossSettled X M n n len P R

/-- M7. The long overlap certificate. The heights are the `T0 * 2^k0` digits of `P`; `R` packs
    `D` minus the same heights from the right end, checked block against opposite block by
    halving. The box `0 ≤ height ≤ D` follows from the mirror check, so no separate pass over
    the heights is needed; the digits need only hold `cells * D^2`. -/
theorem overlap_settled (X w D M T0 k0 T k P R : Nat) (hXw : 2 ^ w = X) (hD : D < X)
    (hP : P >>> (w * (T0 * 2 ^ k0)) = 0) (hR : R >>> (w * (T0 * 2 ^ k0)) = 0)
    (hmir : allBlocks (mirrorBlock w D k0 T0 P R) T0)
    (hfit : T0 * 2 ^ k0 * D * D < X) (hM : M < X)
    (htop : (P * R) >>> (w * (T * 2 ^ k)) = 0)
    (hblk : allBlocks (blockLe w M k (P * R)) T) :
    OverlapSettled X D M (T0 * 2 ^ k0) (T * 2 ^ k) P R := by
  subst hXw
  have hX : 0 < 2 ^ w := pow_pos_w 2 (by decide) w
  have dm := blocks_mirror w D k0 T0 P R hD hmir
  have hdigP : digitsLe (2 ^ w) D (T0 * 2 ^ k0) P = true :=
    digitsLe_of_digits (2 ^ w) D hX _ P (fun i hi =>
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (dm i _ (mirror_index hi))))
  have hdigR : digitsLe (2 ^ w) D (T0 * 2 ^ k0) R = true :=
    digitsLe_of_digits (2 ^ w) D hX _ R (fun j hj =>
      Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_of_eq (dm _ j (putBack (Nat.succ_le_of_lt hj)))))
  exact ⟨fun i => coef_le_of_digitsLe (2 ^ w) D _ P i hdigP,
    digits_mirror (2 ^ w) hX _ D P R dm, hdigP,
    cross_settled (2 ^ w) w M D D _ _ T k P R rfl hP hR hdigP hdigR hfit hM htop hblk⟩

/-- M1. In a settled overlap check, digit `m` of the product is overlap knot `m` of the heights
    with their own mirrored complement. -/
theorem overlap_knot (X D M n len P R : Nat) (h : OverlapSettled X D M n len P R) (m : Nat) :
    coefL (digitsL X len (P * R)) m =
      cauchy (coefL (digitsL X n P)) (comp (coefL (digitsL X n P)) n D) m :=
  (h.2.2.2.2 m).trans (cauchy_mirror h.2.1 (fun j hj => coef_beyond _ j (by
    rw [digitsL_length]
    exact hj)) m)

/-- M7. A settled overlap check decides every overlap knot. -/
theorem overlap_below (X D M n len P R : Nat) (h : OverlapSettled X D M n len P R) :
    Below (coefL (digitsL X n P)) (comp (coefL (digitsL X n P)) n D) M := fun m =>
  Nat.le_trans (Nat.le_of_eq (overlap_knot X D M n len P R h m).symm)
    (coef_le_of_digitsLe X M len (P * R) m h.2.2.2.1)

/-- M2. An overlap knot whose product digit is `M` attains the bound. -/
theorem overlap_peak (X w D M n len P R : Nat) (hXw : 2 ^ w = X)
    (h : OverlapSettled X D M n len P R) (j : Nat) (hj : j < len)
    (hd : (P * R) >>> (w * j) % X = M) :
    cauchy (coefL (digitsL X n P)) (comp (coefL (digitsL X n P)) n D) j = M := by
  subst hXw
  have e := overlap_knot (2 ^ w) D M n len P R h j
  rw [coef_digitsL (2 ^ w) (pow_pos_w 2 (by decide) w) len _ j hj, ← shr_pow, hd] at e
  exact e.symm

/-- M3/M7. The long overlap route for all inputs: whenever the pieces of the long overlap check
    hold for a packed number `P`, a ceiling `D` and a packed mirror `R`, the overlap of the step
    function with heights the digits of `P` against its complement `D - height` obeys
    `C profile ≤ B` at every shift, in every ordered commutative ring with `0 ≤ 1`. -/
theorem overlap_every_shift {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (X w D M T0 k0 T k P R C B : Nat) (hXw : 2 ^ w = X) (hD : D < X)
    (hP : P >>> (w * (T0 * 2 ^ k0)) = 0) (hR : R >>> (w * (T0 * 2 ^ k0)) = 0)
    (hmir : allBlocks (mirrorBlock w D k0 T0 P R) T0)
    (hfit : T0 * 2 ^ k0 * D * D < X) (hM : M < X)
    (htop : (P * R) >>> (w * (T * 2 ^ k)) = 0)
    (hblk : allBlocks (blockLe w M k (P * R)) T)
    (hratio : C * M ≤ B)
    (j : Nat) (lam mu : α) (hl : O.le O.zero lam) (hmu : O.le O.zero mu)
    (hs : O.add lam mu = O.one) :
    O.le (O.mul (natCast O C)
        (interp O (crossProfile O (coefL (digitsL X (T0 * 2 ^ k0) P))
          (comp (coefL (digitsL X (T0 * 2 ^ k0) P)) (T0 * 2 ^ k0) D)) j lam mu)) (natCast O B) :=
  cross_scaled_bound O h01 _ _ M C B
    (overlap_below X D M _ (T * 2 ^ k) P R
      (overlap_settled X w D M T0 k0 T k P R hXw hD hP hR hmir hfit hM htop hblk))
    hratio j lam mu hl hmu hs

/-! ## 7. Word kernels on the same knots (M5, M6) and the way to every shift (M7) -/

/-- The word of the products at knot `m`, as a checker accumulates it with the kernel
    `knotStepWord` of `Core.StepConv`; the second product of each step is idle. -/
noncomputable def crossWord (aw bw : List UInt64) (m : Nat) : UInt64 :=
  knotAcc (coefW aw) (coefW bw) (coefW []) (coefW []) m (m + 1)

/-- M6. The word sum of a knot is the integer Cauchy sum when the sum of one list times the
    largest entry of the other fits in 64 bits. -/
theorem crossWord_exact (aw bw : List UInt64) (cb m : Nat)
    (hmax : ∀ j, coefL (natsOf bw) j ≤ cb) (hfit : noWrap64 (listSum (natsOf aw) * cb)) :
    (crossWord aw bw m).toNat = cauchy (coefL (natsOf aw)) (coefL (natsOf bw)) m := by
  have e : sumTo (m + 1) (fun i => (coefW aw i).toNat * (coefW bw (m - i)).toNat +
        (coefW [] i).toNat * (coefW [] (m - i)).toNat) =
      cauchy (coefL (natsOf aw)) (coefL (natsOf bw)) m :=
    sumTo_congr (m + 1) (fun i _ => by
      rw [coefW_toNat aw, coefW_toNat bw]
      rfl)
  unfold crossWord
  rw [knotAcc_exact (coefW aw) (coefW bw) (coefW []) (coefW []) m (m + 1) (by
    rw [e]
    exact Nat.lt_of_le_of_lt (cauchy_le_sum_max _ _ cb hmax m) hfit), e]

/-- M7. If the word kernels accept each of the `2 n - 1` knots of two lists of at most `n`
    words, every knot is at most the bound. -/
theorem words_below (aw bw : List UInt64) (Mw : UInt64) (n cb : Nat)
    (ha : aw.length ≤ n) (hb : bw.length ≤ n)
    (hmax : ∀ j, coefL (natsOf bw) j ≤ cb)
    (hfit : noWrap64 (listSum (natsOf aw) * cb + Mw.toNat))
    (hcheck : ∀ m, m + 1 < 2 * n → knotInsideWord (crossWord aw bw m) 0 Mw = 1) :
    Below (coefL (natsOf aw)) (coefL (natsOf bw)) Mw.toNat := by
  intro m
  cases Nat.lt_or_ge (m + 1) (2 * n) with
  | inl hlt =>
    have ex := crossWord_exact aw bw cb m hmax (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit)
    have t := (knotInsideWord_one_iff (crossWord aw bw m) 0 Mw
      (show noWrap64 (Mw.toNat + 0) from Nat.lt_of_le_of_lt (Nat.le_add_left Mw.toNat _) hfit)
      (by
        show noWrap64 ((crossWord aw bw m).toNat + Mw.toNat)
        rw [ex]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (cauchy_le_sum_max _ _ cb hmax m) _)
          hfit)).mp (hcheck m hlt)
    rw [ex] at t
    exact t.1
  | inr hge =>
    rw [cauchy_beyond _ _ m (by
      rw [natsOf_length, natsOf_length]
      exact Nat.le_trans (Nat.add_le_add ha hb)
        (Nat.le_trans (Nat.le_of_eq (Nat.two_mul n).symm) hge))]
    exact Nat.zero_le _

/-- M7. The same for the overlap problem: if the second word list is the mirrored complement
    of the first with ceiling `D`, the accepted knots bound the overlap of the heights with
    their own complement at every shift. -/
theorem overlap_words_every_shift {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (aw bw : List UInt64) (Mw : UInt64) (n D C B : Nat)
    (ha : aw.length ≤ n) (hb : bw.length ≤ n)
    (hmir : Mirror (coefL (natsOf aw)) (coefL (natsOf bw)) n D)
    (hfit : noWrap64 (listSum (natsOf aw) * D + Mw.toNat))
    (hcheck : ∀ m, m + 1 < 2 * n → knotInsideWord (crossWord aw bw m) 0 Mw = 1)
    (hratio : C * Mw.toNat ≤ B)
    (k : Nat) (lam mu : α) (hl : O.le O.zero lam) (hm : O.le O.zero mu)
    (hs : O.add lam mu = O.one) :
    O.le (O.mul (natCast O C)
        (interp O (crossProfile O (coefL (natsOf aw)) (comp (coefL (natsOf aw)) n D)) k lam mu))
      (natCast O B) := by
  have hz : ∀ j, n ≤ j → coefL (natsOf bw) j = 0 := fun j hj =>
    coef_beyond _ j (by
      rw [natsOf_length]
      exact Nat.le_trans hb hj)
  have hbel := words_below aw bw Mw n D ha hb (mirror_le_right hmir hz) hfit hcheck
  exact cross_scaled_bound O h01 _ _ Mw.toNat C B
    (fun m => Nat.le_trans (Nat.le_of_eq (cauchy_mirror hmir hz m).symm) (hbel m))
    hratio k lam mu hl hm hs

/-! ## 8. The same certificate read from leaves: no long number is divided

The block checks of sections 4 to 6 cut every block out of a packed number with shifts to the
right. Here each packed number is given by its leaves (blocks of `2^k` digits) in a binary
tree. The leaves are joined along the tree by shifts to the left and sums, the product of two
joins is compared with the join of the knot leaves, and every digit is read inside a leaf. A
checker then needs long numbers only for sums, shifts to the left, one product and comparisons;
it never divides a long number, and it reaches every leaf at the depth of the tree. -/

theorem pow_le_pow_w (B : Nat) (hB : 0 < B) {a t : Nat} (h : a ≤ t) : B ^ a ≤ B ^ t :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one (B ^ a)).symm)
    (Nat.le_trans (Nat.mul_le_mul_left (B ^ a) (pow_pos_w B hB (t - a)))
      (Nat.le_of_eq ((pow_add_w B a (t - a)).trans
        (congrArg (fun e => B ^ e) (add_sub_of_le_w h)))))

/-- Below the radix, the evaluation of a list is below the power of the radix by its length. -/
theorem eval_lt_pow (B : Nat) (hB : 0 < B) : ∀ l : List Nat, (∀ i, coefL l i < B) →
    evalRadix B l < B ^ l.length
  | [], _ => Nat.zero_lt_succ 0
  | a :: r, h => by
    have ih : evalRadix B r < B ^ r.length := eval_lt_pow B hB r (fun i => h (i + 1))
    have ha : a < B := h 0
    show a + B * evalRadix B r < B ^ (r.length + 1)
    rw [pow_succ_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (B * evalRadix B r))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm B (B * evalRadix B r)))
        (Nat.mul_le_mul_left B (Nat.succ_le_of_lt ih)))

/-- M1. Below the radix, digit `t` of the evaluation of a list is its entry `t`. -/
theorem eval_digit (B : Nat) (hB : 0 < B) (l : List Nat) (h : ∀ i, coefL l i < B) (t : Nat) :
    evalRadix B l / B ^ t % B = coefL l t := by
  have hlt := eval_lt_pow B hB l h
  cases Nat.lt_or_ge t l.length with
  | inl ht =>
    have e := eval_inj B hB (digitsL B l.length (evalRadix B l)) l
      (coef_digitsL_lt B hB l.length (evalRadix B l)) h (eval_digitsL B hB l.length _ hlt) t
    rw [coef_digitsL B hB l.length _ t ht] at e
    exact e
  | inr hge =>
    rw [coef_beyond l t hge,
      Core.Bits.div_small (Nat.lt_of_lt_of_le hlt (pow_le_pow_w B hB hge))]
    exact modSmall hB

/-- M1. In a number given by leaves of `2^k` digits, block `t` is leaf `t`. -/
theorem leaf_block (w k : Nat) (l : List Nat) (h : ∀ i, coefL l i < (2 ^ w) ^ 2 ^ k) (t : Nat) :
    block w k t (evalRadix ((2 ^ w) ^ 2 ^ k) l) = coefL l t := by
  rw [block_eq, Nat.mul_comm t (2 ^ k), ← pow_mul_w (2 ^ w) (2 ^ k) t]
  exact eval_digit _ (pow_pos_w _ (pow_pos_w 2 (by decide) w) _) l h t

/-- Nothing lies above the leaves. -/
theorem leaves_top (w k : Nat) (l : List Nat) (h : ∀ i, coefL l i < (2 ^ w) ^ 2 ^ k) :
    evalRadix ((2 ^ w) ^ 2 ^ k) l >>> (w * (l.length * 2 ^ k)) = 0 := by
  rw [shr_pow, Nat.mul_comm l.length (2 ^ k), ← pow_mul_w (2 ^ w) (2 ^ k) l.length]
  exact Core.Bits.div_small (eval_lt_pow _ (pow_pos_w _ (pow_pos_w 2 (by decide) w) _) l h)

/-- M1. Digit `t 2^k + r` of a number given by leaves is digit `r` of leaf `t`. -/
theorem leaf_digit (w k : Nat) (l : List Nat) (h : ∀ i, coefL l i < (2 ^ w) ^ 2 ^ k)
    (t r : Nat) (hr : r < 2 ^ k) :
    evalRadix ((2 ^ w) ^ 2 ^ k) l >>> (w * (t * 2 ^ k + r)) % 2 ^ w =
      coefL l t >>> (w * r) % 2 ^ w := by
  have hX : 0 < 2 ^ w := pow_pos_w 2 (by decide) w
  rw [shr_pow, shr_pow, ← digit_div (2 ^ w) hX (t * 2 ^ k) (evalRadix ((2 ^ w) ^ 2 ^ k) l) r,
    ← digit_mod (2 ^ w) hX (2 ^ k) (evalRadix ((2 ^ w) ^ 2 ^ k) l / (2 ^ w) ^ (t * 2 ^ k)) r hr,
    ← block_eq w k t (evalRadix ((2 ^ w) ^ 2 ^ k) l), leaf_block w k l h t]

/-- Every leaf passes `f`. -/
noncomputable def leavesAll (f : Nat → Bool) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun a _ ih => Bool.rec (motive := fun _ => Bool) false ih (f a))

theorem leavesAll_get (f : Nat → Bool) : ∀ (l : List Nat), leavesAll f l = true →
    ∀ t, t < l.length → f (coefL l t) = true
  | [], _, t, ht => absurd ht (Nat.not_lt_zero t)
  | a :: r, h, t, ht => by
    have hh := both_true (h : (f a && leavesAll f r) = true)
    cases t with
    | zero => exact hh.1
    | succ t => exact leavesAll_get f r hh.2 t (Nat.lt_of_succ_lt_succ ht)

/-- The check of a list in parts. -/
theorem leavesAll_append (f : Nat → Bool) : ∀ (a b : List Nat), leavesAll f a = true →
    leavesAll f b = true → leavesAll f (a ++ b) = true
  | [], _, _, hb => hb
  | x :: a, b, ha, hb => by
    have hh := both_true (ha : (f x && leavesAll f a) = true)
    exact both_intro hh.1 (leavesAll_append f a b hh.2 hb)

/-- Leaf `t` of the first list passes `g` against leaf `t` of the second, and the two lists
    have the same length. -/
noncomputable def leavesZip (g : Nat → Nat → Bool) : List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun lq => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) lq)
    (fun a _ ih lq => List.rec (motive := fun _ => Bool) false
      (fun b rq _ => Bool.rec (motive := fun _ => Bool) false (ih rq) (g a b)) lq)

theorem leavesZip_get (g : Nat → Nat → Bool) : ∀ (lp lq : List Nat), leavesZip g lp lq = true →
    lq.length = lp.length ∧ ∀ t, t < lp.length → g (coefL lp t) (coefL lq t) = true := by
  intro lp
  induction lp with
  | nil =>
    intro lq h
    cases lq with
    | nil => exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    | cons b rq => exact Bool.noConfusion h
  | cons a rp ih =>
    intro lq h
    cases lq with
    | nil => exact Bool.noConfusion h
    | cons b rq =>
      have hh := both_true (h : (g a b && leavesZip g rp rq) = true)
      have i := ih rq hh.2
      refine ⟨congrArg Nat.succ i.1, fun t ht => ?_⟩
      cases t with
      | zero => exact hh.1
      | succ t => exact i.2 t (Nat.lt_of_succ_lt_succ ht)

/-- The check of two lists in parts. -/
theorem leavesZip_append (g : Nat → Nat → Bool) : ∀ (a b a' b' : List Nat),
    leavesZip g a b = true → leavesZip g a' b' = true → leavesZip g (a ++ a') (b ++ b') = true := by
  intro a
  induction a with
  | nil =>
    intro b a' b' h h'
    cases b with
    | nil => exact h'
    | cons y b => exact Bool.noConfusion h
  | cons x a ih =>
    intro b a' b' h h'
    cases b with
    | nil => exact Bool.noConfusion h
    | cons y b =>
      have hh := both_true (h : (g x y && leavesZip g a b) = true)
      exact both_intro hh.1 (ih b a' b' hh.2 h')

/-- The leaves in the opposite order, put in front of `acc`. -/
noncomputable def revOnto (l : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun a _ ih acc => ih (List.cons a acc)) l

theorem revOnto_length : ∀ (l acc : List Nat), (revOnto l acc).length = l.length + acc.length
  | [], acc => (Nat.zero_add acc.length).symm
  | a :: r, acc =>
    (revOnto_length r (a :: acc)).trans (Nat.add_right_comm r.length acc.length 1)

theorem coef_revOnto_tail : ∀ (l acc : List Nat) (s : Nat),
    coefL (revOnto l acc) (l.length + s) = coefL acc s
  | [], acc, s => congrArg (coefL acc) (Nat.zero_add s)
  | a :: r, acc, s => by
    show coefL (revOnto r (a :: acc)) (r.length + 1 + s) = coefL acc s
    rw [Nat.add_assoc, Nat.add_comm 1 s]
    exact coef_revOnto_tail r (a :: acc) (s + 1)

/-- Entry `t` of a list is entry `length - 1 - t` of the list in the opposite order. -/
theorem coef_revOnto : ∀ (l acc : List Nat) (t : Nat), t < l.length →
    coefL (revOnto l acc) (l.length - (t + 1)) = coefL l t
  | [], _, t, ht => absurd ht (Nat.not_lt_zero t)
  | a :: r, acc, 0, _ => coef_revOnto_tail r (a :: acc) 0
  | a :: r, acc, t + 1, ht => by
    show coefL (revOnto r (a :: acc)) (r.length + 1 - (t + 1 + 1)) = coefL r t
    rw [sub_succ_succ]
    exact coef_revOnto r (a :: acc) t (Nat.lt_of_succ_lt_succ ht)

theorem flip_flip {j T : Nat} (h : j < T) : T - (T - (j + 1) + 1) = j :=
  (congrArg (fun x => x - (T - (j + 1) + 1))
    ((Nat.add_right_comm (T - (j + 1)) 1 j).trans (putBack (Nat.succ_le_of_lt h))).symm).trans
    (add_sub_left (T - (j + 1) + 1) j)

theorem lt_mul_of_div_lt {n a b : Nat} (ha : 0 < a) (h : n / a < b) : n < a * b :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (division n a ha).symm)
      (Nat.add_lt_add_left (rem_lt n a ha) (a * (n / a))))
    (Nat.mul_le_mul_left a (Nat.succ_le_of_lt h))

/-- A leaf accepted by the digit check has no more than its `2^d` digits. -/
theorem digitsLeShift_lt (w c : Nat) (hc : c < 2 ^ w) : ∀ d n, digitsLeShift w c d n = true →
    n < (2 ^ w) ^ 2 ^ d
  | 0, n, h =>
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h) hc)
      (Nat.le_of_eq (Nat.one_mul (2 ^ w)).symm)
  | d + 1, n, h => by
    rw [digitsLeShift_succ] at h
    have ih := digitsLeShift_lt w c hc d _ (both_true h).2
    rw [shr_pow] at ih
    rw [two_pow_succ, ← pow_add_w]
    exact lt_mul_of_div_lt (pow_pos_w _ (pow_pos_w 2 (by decide) w) _) ih

/-- Two leaves accepted by the mirror check have no more than their `2^d` digits. -/
theorem mirrorShift_lt (w D : Nat) (hD : D < 2 ^ w) : ∀ d x y, mirrorShift w D d x y = true →
    x < (2 ^ w) ^ 2 ^ d ∧ y < (2 ^ w) ^ 2 ^ d
  | 0, x, y, h => by
    have hxy : x + y = D := Nat.eq_of_beq_eq_true h
    have e : 2 ^ w ≤ (2 ^ w) ^ 2 ^ 0 := Nat.le_of_eq (Nat.one_mul (2 ^ w)).symm
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq hxy)) hD) e,
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left y x) (Nat.le_of_eq hxy)) hD) e⟩
  | d + 1, x, y, h => by
    rw [mirrorShift_succ] at h
    have hh := both_true h
    have i1 := (mirrorShift_lt w D hD d _ _ hh.1).2
    have i2 := (mirrorShift_lt w D hD d _ _ hh.2).1
    rw [shr_pow] at i1 i2
    rw [two_pow_succ, ← pow_add_w]
    exact ⟨lt_mul_of_div_lt (pow_pos_w _ (pow_pos_w 2 (by decide) w) _) i2,
      lt_mul_of_div_lt (pow_pos_w _ (pow_pos_w 2 (by decide) w) _) i1⟩

theorem allBlocks_of (f : Nat → Bool) : ∀ T, (∀ t, t < T → f t = true) → allBlocks f T
  | 0, _ => True.intro
  | T + 1, h =>
    ⟨allBlocks_of f T (fun t ht => h t (Nat.lt_succ_of_lt ht)), h T (Nat.lt_succ_self T)⟩

/-- Leaves in a binary tree, lowest first. A stored numeral carries a tag in its low 64 bits;
    the leaf is the numeral above the tag. The tag is not part of any number: it keeps the
    stored numerals apart for a checker that files terms by the low bits of their numerals,
    where the many leaves that begin with the same digit would otherwise meet. -/
inductive LeafTree where
  | leaf (n : Nat)
  | node (lo hi : LeafTree)

/-- The leaves of a tree as a list, lowest first, without their tags. -/
def leavesOf : LeafTree → List Nat
  | LeafTree.leaf n => [n >>> 64]
  | LeafTree.node lo hi => leavesOf lo ++ leavesOf hi

theorem length_append_w : ∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (length_append_w xs ys)).trans (Nat.add_right_comm xs.length ys.length 1)

theorem coef_append_lt : ∀ (xs ys : List Nat) (i : Nat), i < xs.length →
    coefL (xs ++ ys) i = coefL xs i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => coef_append_lt xs ys i (Nat.lt_of_succ_lt_succ h)

theorem coef_append_ge : ∀ (xs ys : List Nat) (j : Nat), coefL (xs ++ ys) (xs.length + j) = coefL ys j
  | [], ys, j => congrArg (coefL ys) (Nat.zero_add j)
  | x :: xs, ys, j => by
    show coefL (x :: (xs ++ ys)) (xs.length + 1 + j) = coefL ys j
    rw [Nat.add_right_comm]
    exact coef_append_ge xs ys j

/-- The number of leaves. -/
noncomputable def sizeT : LeafTree → Nat :=
  LeafTree.rec (motive := fun _ => Nat) (fun _ => 1) (fun _ _ a b => Nat.add a b)

theorem size_leaves : ∀ t : LeafTree, sizeT t = (leavesOf t).length
  | LeafTree.leaf _ => rfl
  | LeafTree.node lo hi => by
    show sizeT lo + sizeT hi = (leavesOf lo ++ leavesOf hi).length
    rw [size_leaves lo, size_leaves hi, length_append_w]

/-- Leaf `i` of a tree, zero beyond its leaves. -/
noncomputable def coefT : LeafTree → Nat → Nat :=
  LeafTree.rec (motive := fun _ => Nat → Nat)
    (fun n i => Nat.rec (motive := fun _ => Nat) (Nat.shiftRight n 64) (fun _ _ => 0) i)
    (fun lo _ a b i => Bool.rec (motive := fun _ => Nat) (b (Nat.sub i (sizeT lo))) (a i)
      (Nat.ble (Nat.succ i) (sizeT lo)))

/-- M1. Leaf `i` of a tree is entry `i` of its list of leaves. -/
theorem coefT_eq : ∀ (t : LeafTree) (i : Nat), coefT t i = coefL (leavesOf t) i
  | LeafTree.leaf _, 0 => rfl
  | LeafTree.leaf _, _ + 1 => rfl
  | LeafTree.node lo hi, i => by
    show Bool.rec (motive := fun _ => Nat) (coefT hi (i - sizeT lo)) (coefT lo i)
      (Nat.ble (i + 1) (sizeT lo)) = coefL (leavesOf lo ++ leavesOf hi) i
    cases Nat.lt_or_ge i (sizeT lo) with
    | inl hlt =>
      rw [Nat.ble_eq_true_of_le hlt]
      rw [size_leaves lo] at hlt
      exact (coefT_eq lo i).trans (coef_append_lt _ _ i hlt).symm
    | inr hge =>
      have hb : Nat.ble (i + 1) (sizeT lo) = false :=
        match hv : Nat.ble (i + 1) (sizeT lo) with
        | true => absurd (Nat.le_of_ble_eq_true hv) (Nat.not_lt_of_le hge)
        | false => rfl
      rw [hb]
      have e := coef_append_ge (leavesOf lo) (leavesOf hi) (i - sizeT lo)
      rw [← size_leaves lo, add_sub_of_le_w hge] at e
      exact (coefT_eq hi (i - sizeT lo)).trans e.symm

/-- Every leaf passes `f`. -/
noncomputable def allT (f : Nat → Bool) : LeafTree → Bool :=
  LeafTree.rec (motive := fun _ => Bool) (fun n => f (Nat.shiftRight n 64))
    (fun _ _ a b => Bool.rec (motive := fun _ => Bool) false b a)

theorem allT_leaves (f : Nat → Bool) : ∀ t : LeafTree, allT f t = true →
    leavesAll f (leavesOf t) = true
  | LeafTree.leaf n, h => both_intro (h : f (n >>> 64) = true) rfl
  | LeafTree.node lo hi, h => by
    have hh := both_true (h : (allT f lo && allT f hi) = true)
    exact leavesAll_append f _ _ (allT_leaves f lo hh.1) (allT_leaves f hi hh.2)

/-- Leaf against leaf through two trees of the same shape. -/
noncomputable def zipT (g : Nat → Nat → Bool) : LeafTree → LeafTree → Bool :=
  LeafTree.rec (motive := fun _ => LeafTree → Bool)
    (fun x u => LeafTree.rec (motive := fun _ => Bool)
      (fun y => g (Nat.shiftRight x 64) (Nat.shiftRight y 64)) (fun _ _ _ _ => false) u)
    (fun _ _ a b u => LeafTree.rec (motive := fun _ => Bool) (fun _ => false)
      (fun c d _ _ => Bool.rec (motive := fun _ => Bool) false (b d) (a c)) u)

theorem zipT_leaves (g : Nat → Nat → Bool) : ∀ (t u : LeafTree), zipT g t u = true →
    leavesZip g (leavesOf t) (leavesOf u) = true := by
  intro t
  induction t with
  | leaf x =>
    intro u h
    cases u with
    | leaf y => exact both_intro (h : g (x >>> 64) (y >>> 64) = true) rfl
    | node c d => exact Bool.noConfusion h
  | node a b iha ihb =>
    intro u h
    cases u with
    | leaf y => exact Bool.noConfusion h
    | node c d =>
      have hh := both_true (h : (zipT g a c && zipT g b d) = true)
      exact leavesZip_append g _ _ _ _ (iha c hh.1) (ihb d hh.2)

/-- The number given by the leaves of `bits` bits, lowest leaf first, with the number of
    leaves. -/
noncomputable def joinT (bits : Nat) : LeafTree → Nat × Nat :=
  LeafTree.rec (motive := fun _ => Nat × Nat) (fun n => (Nat.shiftRight n 64, 1))
    (fun _ _ a b => (Nat.add a.1 (Nat.shiftLeft b.1 (Nat.mul bits a.2)), Nat.add a.2 b.2))

/-- M1. The join along the tree is the evaluation of the leaves in radix `2^bits`. -/
theorem joinT_eval (bits : Nat) : ∀ t : LeafTree,
    (joinT bits t).1 = evalRadix (2 ^ bits) (leavesOf t) ∧ (joinT bits t).2 = (leavesOf t).length
  | LeafTree.leaf _ => ⟨rfl, rfl⟩
  | LeafTree.node lo hi => by
    have a := joinT_eval bits lo
    have b := joinT_eval bits hi
    refine ⟨?_, ?_⟩
    · show (joinT bits lo).1 + (joinT bits hi).1 <<< (bits * (joinT bits lo).2) =
        evalRadix (2 ^ bits) (leavesOf lo ++ leavesOf hi)
      rw [evalRadix_append, shl_pow, a.1, a.2, b.1,
        Nat.mul_comm (evalRadix (2 ^ bits) (leavesOf hi)) ((2 ^ bits) ^ (leavesOf lo).length)]
    · show (joinT bits lo).2 + (joinT bits hi).2 = (leavesOf lo ++ leavesOf hi).length
      rw [a.2, b.2, length_append_w]

/-- The same with the first leaf highest: the number given by the leaves in the opposite
    order. -/
noncomputable def joinBigT (bits : Nat) : LeafTree → Nat × Nat :=
  LeafTree.rec (motive := fun _ => Nat × Nat) (fun n => (Nat.shiftRight n 64, 1))
    (fun _ _ a b => (Nat.add (Nat.shiftLeft a.1 (Nat.mul bits b.2)) b.1, Nat.add a.2 b.2))

/-- The evaluation of a list with its first entry highest. -/
def evalBig (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: r => a * B ^ r.length + evalBig B r

theorem evalBig_append (B : Nat) : ∀ (xs ys : List Nat),
    evalBig B (xs ++ ys) = evalBig B xs * B ^ ys.length + evalBig B ys
  | [], ys => by
    show evalBig B ys = 0 * B ^ ys.length + evalBig B ys
    rw [Nat.zero_mul, Nat.zero_add]
  | a :: xs, ys => by
    show a * B ^ (xs ++ ys).length + evalBig B (xs ++ ys) =
      (a * B ^ xs.length + evalBig B xs) * B ^ ys.length + evalBig B ys
    rw [evalBig_append B xs ys, length_append_w, rdistrib, mulA, pow_add_w, Nat.add_assoc]

theorem eval_revOnto (B : Nat) : ∀ (l acc : List Nat),
    evalRadix B (revOnto l acc) = evalBig B l + B ^ l.length * evalRadix B acc
  | [], acc => by
    show evalRadix B acc = 0 + 1 * evalRadix B acc
    rw [Nat.one_mul, Nat.zero_add]
  | a :: r, acc => by
    show evalRadix B (revOnto r (a :: acc)) =
      a * B ^ r.length + evalBig B r + B ^ r.length * B * evalRadix B acc
    rw [eval_revOnto B r (a :: acc)]
    show evalBig B r + B ^ r.length * (a + B * evalRadix B acc) =
      a * B ^ r.length + evalBig B r + B ^ r.length * B * evalRadix B acc
    rw [Nat.left_distrib, mulA, Nat.mul_comm a (B ^ r.length), ← Nat.add_assoc,
      Nat.add_comm (evalBig B r)]

/-- M1. The evaluation of a list in the opposite order is its evaluation with the first entry
    highest. -/
theorem rev_eval (B : Nat) (l : List Nat) : evalRadix B (revOnto l []) = evalBig B l :=
  eval_revOnto B l []

theorem joinBigT_eval (bits : Nat) : ∀ t : LeafTree,
    (joinBigT bits t).1 = evalBig (2 ^ bits) (leavesOf t) ∧
      (joinBigT bits t).2 = (leavesOf t).length
  | LeafTree.leaf n => ⟨(Nat.mul_one (n >>> 64)).symm, rfl⟩
  | LeafTree.node lo hi => by
    have a := joinBigT_eval bits lo
    have b := joinBigT_eval bits hi
    refine ⟨?_, ?_⟩
    · show (joinBigT bits lo).1 <<< (bits * (joinBigT bits hi).2) + (joinBigT bits hi).1 =
        evalBig (2 ^ bits) (leavesOf lo ++ leavesOf hi)
      rw [evalBig_append, shl_pow, a.1, b.1, b.2]
    · show (joinBigT bits lo).2 + (joinBigT bits hi).2 = (leavesOf lo ++ leavesOf hi).length
      rw [a.2, b.2, length_append_w]

/-- What the leaf checks establish about three lists of leaves: `lp` holds the heights in
    leaves of `2^k0` digits, `lq` the mirrored complement (leaf `t` of `lq` against leaf `t` of
    `lp`, so the complement as a number is `lq` in the opposite order), and `lk` the knots in
    leaves of `2^k` digits. -/
def LeafSettled (w D M k0 k : Nat) (lp lq lk : List Nat) : Prop :=
  lq.length = lp.length ∧
    (∀ t, t < lp.length → mirrorShift w D k0 (coefL lp t) (coefL lq t) = true) ∧
    (∀ t, t < lk.length → digitsLeShift w M k (coefL lk t) = true) ∧
    evalRadix ((2 ^ w) ^ 2 ^ k0) lp * evalRadix ((2 ^ w) ^ 2 ^ k0) (revOnto lq []) =
      evalRadix ((2 ^ w) ^ 2 ^ k) lk

/-- Every leaf of a settled triple is below its radix. -/
theorem leaf_bounds (w D M k0 k : Nat) (lp lq lk : List Nat) (hD : D < 2 ^ w) (hM : M < 2 ^ w)
    (h : LeafSettled w D M k0 k lp lq lk) :
    (∀ i, coefL lp i < (2 ^ w) ^ 2 ^ k0) ∧ (∀ j, coefL (revOnto lq []) j < (2 ^ w) ^ 2 ^ k0) ∧
      (∀ i, coefL lk i < (2 ^ w) ^ 2 ^ k) := by
  have p0 : 0 < (2 ^ w) ^ 2 ^ k0 := pow_pos_w _ (pow_pos_w 2 (by decide) w) _
  have lenr : (revOnto lq []).length = lp.length := (revOnto_length lq []).trans h.1
  refine ⟨fun i => Or.elim (Nat.lt_or_ge i lp.length)
      (fun hi => (mirrorShift_lt w D hD k0 _ _ (h.2.1 i hi)).1)
      (fun hi => Nat.lt_of_le_of_lt (Nat.le_of_eq (coef_beyond lp i hi)) p0),
    fun j => Or.elim (Nat.lt_or_ge j lp.length)
      (fun hj => ?_)
      (fun hj => Nat.lt_of_le_of_lt
        (Nat.le_of_eq (coef_beyond _ j (Nat.le_trans (Nat.le_of_eq lenr) hj))) p0),
    fun i => Or.elim (Nat.lt_or_ge i lk.length)
      (fun hi => digitsLeShift_lt w M hM k _ (h.2.2.1 i hi))
      (fun hi => Nat.lt_of_le_of_lt (Nat.le_of_eq (coef_beyond lk i hi))
        (pow_pos_w _ (pow_pos_w 2 (by decide) w) _))⟩
  have ht : lp.length - (j + 1) < lp.length :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) (Nat.zero_lt_succ j)
  have m := (mirrorShift_lt w D hD k0 _ _ (h.2.1 _ ht)).2
  have c := coef_revOnto lq [] (lp.length - (j + 1)) (Nat.lt_of_lt_of_le ht (Nat.le_of_eq h.1.symm))
  rw [h.1, flip_flip hj] at c
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq c) m

/-- M7. A settled triple of leaf lists is a settled overlap check of the numbers they give:
    the heights are the digits of the evaluation of `lp`, and the knots are decided. -/
theorem overlap_of_leaves (X w D M k0 k : Nat) (lp lq lk : List Nat) (hXw : 2 ^ w = X)
    (hD : D < X) (hM : M < X) (h : LeafSettled w D M k0 k lp lq lk)
    (hfit : lp.length * 2 ^ k0 * D * D < X) :
    OverlapSettled X D M (lp.length * 2 ^ k0) (lk.length * 2 ^ k)
      (evalRadix ((2 ^ w) ^ 2 ^ k0) lp) (evalRadix ((2 ^ w) ^ 2 ^ k0) (revOnto lq [])) := by
  subst hXw
  have b := leaf_bounds w D M k0 k lp lq lk hD hM h
  have lenr : (revOnto lq []).length = lp.length := (revOnto_length lq []).trans h.1
  have hR := leaves_top w k0 (revOnto lq []) b.2.1
  rw [lenr] at hR
  refine overlap_settled (2 ^ w) w D M lp.length k0 lk.length k _ _ rfl hD
    (leaves_top w k0 lp b.1) hR (allBlocks_of _ _ (fun t ht => ?_)) hfit hM ?_
    (allBlocks_of _ _ (fun t ht => ?_))
  · show mirrorShift w D k0 (block w k0 t (evalRadix ((2 ^ w) ^ 2 ^ k0) lp))
      (block w k0 (lp.length - (t + 1)) (evalRadix ((2 ^ w) ^ 2 ^ k0) (revOnto lq []))) = true
    have c := coef_revOnto lq [] t (Nat.lt_of_lt_of_le ht (Nat.le_of_eq h.1.symm))
    rw [h.1] at c
    rw [leaf_block w k0 lp b.1 t, leaf_block w k0 _ b.2.1 (lp.length - (t + 1)), c]
    exact h.2.1 t ht
  · rw [h.2.2.2]
    exact leaves_top w k lk b.2.2
  · show digitsLeShift w M k (block w k t
      (evalRadix ((2 ^ w) ^ 2 ^ k0) lp * evalRadix ((2 ^ w) ^ 2 ^ k0) (revOnto lq []))) = true
    rw [h.2.2.2, leaf_block w k lk b.2.2 t]
    exact h.2.2.1 t ht

/-- Nothing lies above the heights of a settled triple. -/
theorem leaves_height_top (w D M k0 k : Nat) (lp lq lk : List Nat) (hD : D < 2 ^ w) (hM : M < 2 ^ w)
    (h : LeafSettled w D M k0 k lp lq lk) :
    evalRadix ((2 ^ w) ^ 2 ^ k0) lp >>> (w * (lp.length * 2 ^ k0)) = 0 :=
  leaves_top w k0 lp (leaf_bounds w D M k0 k lp lq lk hD hM h).1

/-- M1. In a settled triple, digit `t 2^k + r` of the product is digit `r` of knot leaf `t`. -/
theorem leaves_knot_digit (w D M k0 k : Nat) (lp lq lk : List Nat) (hD : D < 2 ^ w) (hM : M < 2 ^ w)
    (h : LeafSettled w D M k0 k lp lq lk) (t r : Nat) (hr : r < 2 ^ k) :
    (evalRadix ((2 ^ w) ^ 2 ^ k0) lp * evalRadix ((2 ^ w) ^ 2 ^ k0) (revOnto lq [])) >>>
        (w * (t * 2 ^ k + r)) % 2 ^ w = coefL lk t >>> (w * r) % 2 ^ w := by
  rw [h.2.2.2]
  exact leaf_digit w k lk (leaf_bounds w D M k0 k lp lq lk hD hM h).2.2 t r hr

/-- M7. The leaf checks, as a kernel evaluates them on three trees: leaf against leaf for the
    mirror, every knot leaf against the bound, and one product of two joins against the join of
    the knot leaves. -/
theorem leaf_settled (w D M k0 k : Nat) (tp tq tk : LeafTree)
    (hmir : zipT (mirrorShift w D k0) tp tq = true)
    (hout : allT (digitsLeShift w M k) tk = true)
    (hprod : Nat.beq (Nat.mul (joinT (w * 2 ^ k0) tp).1 (joinBigT (w * 2 ^ k0) tq).1)
      (joinT (w * 2 ^ k) tk).1 = true) :
    LeafSettled w D M k0 k (leavesOf tp) (leavesOf tq) (leavesOf tk) := by
  have z := leavesZip_get _ _ _ (zipT_leaves _ tp tq hmir)
  have e : (joinT (w * 2 ^ k0) tp).1 * (joinBigT (w * 2 ^ k0) tq).1 = (joinT (w * 2 ^ k) tk).1 :=
    Nat.eq_of_beq_eq_true hprod
  rw [(joinT_eval _ tp).1, (joinBigT_eval _ tq).1, (joinT_eval _ tk).1,
    ← rev_eval (2 ^ (w * 2 ^ k0)) (leavesOf tq), ← pow_mul_w 2 w (2 ^ k0),
    ← pow_mul_w 2 w (2 ^ k)] at e
  exact ⟨z.1, z.2, leavesAll_get _ _ (allT_leaves _ tk hout), e⟩

/-- The two joins are the numbers given by the lists of leaves. -/
theorem tree_numbers (w k0 : Nat) (tp tq : LeafTree) (P R : Nat)
    (hP : P = (joinT (w * 2 ^ k0) tp).1) (hR : R = (joinBigT (w * 2 ^ k0) tq).1) :
    P = evalRadix ((2 ^ w) ^ 2 ^ k0) (leavesOf tp) ∧
      R = evalRadix ((2 ^ w) ^ 2 ^ k0) (revOnto (leavesOf tq) []) := by
  rw [hP, hR, (joinT_eval _ tp).1, (joinBigT_eval _ tq).1,
    ← rev_eval (2 ^ (w * 2 ^ k0)) (leavesOf tq), ← pow_mul_w 2 w (2 ^ k0)]
  exact ⟨rfl, rfl⟩

/-- M7. Three trees that pass the leaf checks are a settled overlap check of the two joins:
    the heights are the digits of `P`, and every knot is decided. -/
theorem overlap_of_trees (X w D M k0 k : Nat) (tp tq tk : LeafTree) (P R : Nat) (hXw : 2 ^ w = X)
    (hD : D < X) (hM : M < X)
    (hP : P = (joinT (w * 2 ^ k0) tp).1) (hR : R = (joinBigT (w * 2 ^ k0) tq).1)
    (h : LeafSettled w D M k0 k (leavesOf tp) (leavesOf tq) (leavesOf tk))
    (hfit : sizeT tp * 2 ^ k0 * D * D < X) :
    OverlapSettled X D M (sizeT tp * 2 ^ k0) (sizeT tk * 2 ^ k) P R := by
  have n := tree_numbers w k0 tp tq P R hP hR
  rw [size_leaves tp] at hfit
  rw [n.1, n.2, size_leaves tp, size_leaves tk]
  exact overlap_of_leaves X w D M k0 k _ _ _ hXw hD hM h hfit

/-- Nothing lies above the heights. -/
theorem trees_height_top (w D M k0 k : Nat) (tp tq tk : LeafTree) (P : Nat) (hD : D < 2 ^ w)
    (hM : M < 2 ^ w) (hP : P = (joinT (w * 2 ^ k0) tp).1)
    (h : LeafSettled w D M k0 k (leavesOf tp) (leavesOf tq) (leavesOf tk)) :
    P >>> (w * (sizeT tp * 2 ^ k0)) = 0 := by
  rw [(tree_numbers w k0 tp tq P _ hP rfl).1, size_leaves tp]
  exact leaves_height_top w D M k0 k _ _ _ hD hM h

/-- M1. Digit `i 2^k + r` of the product of the two joins is digit `r` of knot leaf `i`. -/
theorem trees_knot_digit (w D M k0 k : Nat) (tp tq tk : LeafTree) (P R : Nat) (hD : D < 2 ^ w)
    (hM : M < 2 ^ w) (hP : P = (joinT (w * 2 ^ k0) tp).1) (hR : R = (joinBigT (w * 2 ^ k0) tq).1)
    (h : LeafSettled w D M k0 k (leavesOf tp) (leavesOf tq) (leavesOf tk))
    (i r : Nat) (hr : r < 2 ^ k) :
    (P * R) >>> (w * (i * 2 ^ k + r)) % 2 ^ w = coefT tk i >>> (w * r) % 2 ^ w := by
  have n := tree_numbers w k0 tp tq P R hP hR
  rw [n.1, n.2, coefT_eq tk i]
  exact leaves_knot_digit w D M k0 k _ _ _ hD hM h i r hr

end Core.CrossConv

-- [trism-project] entry ErdosOverlapPure.lean

/-!
# ErdosOverlapPure — a step function on 768 cells whose overlap with its complement is bounded at every shift

The minimum overlap problem asks for the least value of `sup_x ∫ f(t) g(x + t) dt` over
`f : [-1, 1] → [0, 1]` with `∫ f = 1` and `g = 1 - f` on `[-1, 1]`, zero outside. Every such `f`
gives an upper bound for that constant.

Here `f` is a step function on 768 equal cells with heights `h_i / ceiling`, the natural numbers
`h_i` being the digits of `packed` in radix `2^288`; `mirror` packs `ceiling - h_i` from the right
end. The overlap is affine between the grid shifts, where it is `2 / (cells ceiling^2)` times the
knot `Σ_i h_i (ceiling - h_(i-k))`, so its largest value over all real shifts is the largest
knot. The crystal proves, in every ordered commutative ring with `0 ≤ 1`:

    boundDen 2 (overlap profile at any shift) ≤ boundNum cells ceiling^2 ,

where the profile is the affine interpolation of the knots. Read through the interpolation
above, this is `sup_x ∫ f(t) g(x + t) dt ≤ boundNum / boundDen` (below 3808713669 / 10^10); the
passage from the integral to the knots is the content of this paragraph and not a theorem of
the file. The file also proves `0 ≤ h_i ≤ ceiling`, `2 Σ h_i = cells ceiling` (integral one),
and that the bound is attained at knot 698 (the shift of -69 cells).

The check is `Core.CrossConv`, read from leaves: `packed` and `mirror` are joined from binary
trees of leaves of `2^5` cells, the mirror relation is read by halving, leaf against leaf; the
product `packed * mirror` is compared once with the join of the knot leaves (leaves of `2^5`
knots), and every knot is read inside its leaf. No long number is divided.
-/

namespace ErdosOverlapPure

open Core.Algebra
open Core.IntervalWord
open Core.Radix
open Core.Poly
open Core.StepConv
open Core.Long
open Core.CrossConv
open Core.CrossConv.LeafTree

/-- Number of equal cells of `[-1, 1]`. -/
noncomputable def cells : Nat := 768

/-- The common denominator of the heights: `f` has the values `h_i / ceiling`. -/
noncomputable def ceiling : Nat := 1361129467683753853853498429727072845824

noncomputable def hc0 : LeafTree := node (node (node (node (node (leaf (nat_lit 0x3fffffffffffffffffd2e1dfffffd07db0000000000000000000000000000000000000003fffffffffffffffffd422afffffd1ad10000000000000000000000000000000000000003fffffffffffffffffd65f1fffffd3e6e0000000000000000000000000000000000000003fffffffffffffffffd8e33fffffd669a0000000000000000000000000000000000000003fffffffffffffffffda671fffffd7bf10000000000000000000000000000000000000003fffffffffffffffffdb1f2fffffd89e90000000000000000000000000000000000000003fffffffffffffffffdbdd0fffffd97040000000000000000000000000000000000000003fffffffffffffffffdcc77fffffda34b0000000000000000000000000000000000000003fffffffffffffffffddd64fffffdb0e20000000000000000000000000000000000000003fffffffffffffffffde27afffffdb4490000000000000000000000000000000000000003fffffffffffffffffdeac1fffffdbbb90000000000000000000000000000000000000003fffffffffffffffffdebb5fffffdb9dd0000000000000000000000000000000000000003fffffffffffffffffdf306fffffdc1ae0000000000000000000000000000000000000003fffffffffffffffffdf694fffffdc78c0000000000000000000000000000000000000003fffffffffffffffffdfdadfffffdcfed0000000000000000000000000000000000000003fffffffffffffffffdfd9afffffdd1a40000000000000000000000000000000000000003fffffffffffffffffdfeedfffffdd54d0000000000000000000000000000000000000003fffffffffffffffffe04a3fffffddd250000000000000000000000000000000000000003fffffffffffffffffe06a2fffffde2e30000000000000000000000000000000000000003fffffffffffffffffe05c5fffffde3eb0000000000000000000000000000000000000003fffffffffffffffffe1456fffffdf2010000000000000000000000000000000000000003fffffffffffffffffe1f74fffffdfcaa0000000000000000000000000000000000000003fffffffffffffffffe2a3bfffffe07920000000000000000000000000000000000000003fffffffffffffffffe316afffffe10060000000000000000000000000000000000000003fffffffffffffffffe3c5bfffffe1a190000000000000000000000000000000000000003fffffffffffffffffe4a9afffffe27150000000000000000000000000000000000000003fffffffffffffffffe52f4fffffe31c10000000000000000000000000000000000000003fffffffffffffffffe5ba9fffffe3d810000000000000000000000000000000000000003fffffffffffffffffe6654fffffe49b20000000000000000000000000000000000000003fffffffffffffffffe72e5fffffe55be0000000000000000000000000000000000000003fffffffffffffffffe7b60fffffe5ef50000000000000000000000000000000000000003fffffffffffffffffe8159fffffe66d09e3779b97f4a7c15)) (leaf (nat_lit 0x3fffffffffffffffffa1192fffff91e5e0000000000000000000000000000000000000003fffffffffffffffffa8ae0fffff9a8ab0000000000000000000000000000000000000003fffffffffffffffffa846ffffff9b7bf0000000000000000000000000000000000000003fffffffffffffffffa6973fffff9c60d0000000000000000000000000000000000000003fffffffffffffffffac232fffffa142c0000000000000000000000000000000000000003fffffffffffffffffa9109fffffa18e70000000000000000000000000000000000000003fffffffffffffffffa6254fffff9ed310000000000000000000000000000000000000003fffffffffffffffffa3ae6fffff9d91a0000000000000000000000000000000000000003fffffffffffffffff9c21dfffff978d30000000000000000000000000000000000000003fffffffffffffffff94cb5fffff93e9e0000000000000000000000000000000000000003fffffffffffffffff9434efffff964240000000000000000000000000000000000000003fffffffffffffffff828d4fffff8c9430000000000000000000000000000000000000003fffffffffffffffff74577fffff86e030000000000000000000000000000000000000003fffffffffffffffff8a18dfffff954930000000000000000000000000000000000000003fffffffffffffffff873f9fffff954990000000000000000000000000000000000000003fffffffffffffffff7b351fffff923620000000000000000000000000000000000000003fffffffffffffffff83304fffff971360000000000000000000000000000000000000003fffffffffffffffff7f478fffff959cb0000000000000000000000000000000000000003fffffffffffffffff82780fffff9811e0000000000000000000000000000000000000003fffffffffffffffff87280fffff96abe0000000000000000000000000000000000000003fffffffffffffffff91c60fffff9cb3c0000000000000000000000000000000000000003fffffffffffffffff9a77bfffffa09e70000000000000000000000000000000000000003fffffffffffffffffa63b6fffffa8ae60000000000000000000000000000000000000003fffffffffffffffffab0e1fffffab9e10000000000000000000000000000000000000003fffffffffffffffffb2367fffffb02dd0000000000000000000000000000000000000003fffffffffffffffffbb3b2fffffb8e370000000000000000000000000000000000000003fffffffffffffffffc0988fffffbdfc70000000000000000000000000000000000000003fffffffffffffffffc37f2fffffc0a4d0000000000000000000000000000000000000003fffffffffffffffffc74b5fffffc4b990000000000000000000000000000000000000003fffffffffffffffffca9e7fffffc88f80000000000000000000000000000000000000003fffffffffffffffffce24bfffffcc2800000000000000000000000000000000000000003fffffffffffffffffd0dabfffffce6de3c6ef372fe94f82a))) (leaf (nat_lit 0x19fb6256911097eb796c6cd8a87c67c7700000000000000000000000000000000000000024c5b90109a4e7b8d074615d430aaa30400000000000000000000000000000000000000026e5529c41737dd41bd2ddd4d3c95074f00000000000000000000000000000000000000020aa452045d760fc58a21991116693e7d000000000000000000000000000000000000000225255c7e2202c142248b1343d5cf424d0000000000000000000000000000000000000002a43dca9d5ae5671dc59cb098311373de0000000000000000000000000000000000000002f99923866e615f59e131e67572dfdaaf00000000000000000000000000000000000000038ddbe0fbad72ce92df24f44793ae051c0000000000000000000000000000000000000003fffffffffffffffd8c3331fffd89aeaa0000000000000000000000000000000000000003f3abc87b2db807f5dad58b0245d4ca800000000000000000000000000000000000000003f8ee1cc16413c7a0fa7fc3f8653d218f0000000000000000000000000000000000000003f5850efe87e6128181133612a55b5fcc0000000000000000000000000000000000000003fffffffffffffff3a93841fff9bf5e5a0000000000000000000000000000000000000003e3e13b36493806f691a8cd3a8636e7040000000000000000000000000000000000000003fffffffffffffffe952b20fffe5786160000000000000000000000000000000000000003ffffffffffffffff12e954fffef989580000000000000000000000000000000000000003ffffffffffffffff5022f8ffff2b177a0000000000000000000000000000000000000003f5bde1f7d9c3b7b1cadada190cff80e90000000000000000000000000000000000000003ffffffffffffffff8714dafffd08f5be0000000000000000000000000000000000000003ffffffffffffffffcd09d5fffdf3e1bf0000000000000000000000000000000000000003ffffffffffffffffd2aa44fffcb227250000000000000000000000000000000000000003ffffffffffffffffe5907cffff7d25d30000000000000000000000000000000000000003ffffffffffffffffec058affffb38ffb0000000000000000000000000000000000000003fffffffffffffffff113faffffe098340000000000000000000000000000000000000003fffffffffffffffff4770dffffed2ff50000000000000000000000000000000000000003fffffffffffffffff5ea1cfffff10f060000000000000000000000000000000000000003fffffffffffffffff6ab99fffff17fe40000000000000000000000000000000000000003fffffffffffffffff82925fffff3cf790000000000000000000000000000000000000003fffffffffffffffff8ef22fffff5c9550000000000000000000000000000000000000003fffffffffffffffff89d1efffff64b890000000000000000000000000000000000000003fffffffffffffffff99769fffff7ddb60000000000000000000000000000000000000003fffffffffffffffff9f3dafffff8949adaa66d2c7ddf743f))) (node (node (leaf (nat_lit 0x27e325c7239aeae969b9636960b59210000000000000000000000000000000000000000246f52add7ac2776696e7c2a2a29596300000000000000000000000000000000000000003c37d2176704818dcef823d4e598722900000000000000000000000000000000000000009e05c9cbdb5636affde303d69895011c000000000000000000000000000000000000000100698c2abd6a3c8972a1796c94ff1fe20000000000000000000000000000000000000000a21247d92dda30aafcea19dbbe3b5dbc00000000000000000000000000000000000000009c512b0d525c6144c1c5b9fd9be2841d0000000000000000000000000000000000000000ebdcc2fc9891d7fc423662e78ff386ff0000000000000000000000000000000000000000ac5d5ea6bcac94a739fc24cf9578ce3400000000000000000000000000000000000000007ab23685db435753939b12f43d13a6db000000000000000000000000000000000000000100d35078b6f43080ab00da4b4dcbe9890000000000000000000000000000000000000000d89d15962707223e90a0a2e8d9c594c50000000000000000000000000000000000000000dc1e91074e7ec8bfa9f1d1001b2319ff0000000000000000000000000000000000000000d5c51c8ed2d11b5ff6a4236e14b5b2f600000000000000000000000000000000000000009a6c3a1e4b1551297d3923cce520bf5d0000000000000000000000000000000000000000a4ee03184fa32b9d57547592f237de450000000000000000000000000000000000000001183cd9d240cc928e7071599e045fb68b0000000000000000000000000000000000000000c5acb2a2cab71f3d9b829ad2b7cc85bf0000000000000000000000000000000000000000d49cfbec4b264eccf32dc398401bb8ae00000000000000000000000000000000000000012038c9925b41152ce37f5ffd3e94f30100000000000000000000000000000000000000011e16fe6ca95e1e362ca6a4b3d051a7440000000000000000000000000000000000000000edb9245fa65f5c8ed1af8f21d35d08290000000000000000000000000000000000000000be36005bc07c2ce9f24541973f05688b00000000000000000000000000000000000000011fd7ae1455b78afda5fbdb3fdb846ec8000000000000000000000000000000000000000193bd35d83f1c306b74b69cbf0219abff000000000000000000000000000000000000000191eec33a30d9309c25b1b79aa4d07a8d0000000000000000000000000000000000000001665492dc2e5f8a64d3946795fac99792000000000000000000000000000000000000000143bb258a080b39ea6b2e6b419e439d7800000000000000000000000000000000000000013308cbd802e1a47c9b4403038a074a7c000000000000000000000000000000000000000176145ff6100181027f77ef0152a1ae0900000000000000000000000000000000000000015a0774698ddf47a1f8504f42ebfd61660000000000000000000000000000000000000001917272d17d88a7a717d42e14e170199778dde6e5fd29f054)) (leaf (nat_lit 0x3fffffffffffffff6879d27fffe1b615f0000000000000000000000000000000000000003ffffffffffffffffc2200cffff96f4be0000000000000000000000000000000000000003ffffffffffffffffdea8fdffffb389ba0000000000000000000000000000000000000003ffffffffffffffffe3b26affffe06ed20000000000000000000000000000000000000003ffffffffffffffffe3d172ffffe9213a0000000000000000000000000000000000000003ffffffffffffffffe33ef6ffffec51e00000000000000000000000000000000000000003ffffffffffffffffe81e21ffffe9f0380000000000000000000000000000000000000003ffffffffffffffffec3c80ffffe652570000000000000000000000000000000000000003ffffffffffffffffefc6d1ffffebd3a20000000000000000000000000000000000000003ffffffffffffffffefce5cffffef786f0000000000000000000000000000000000000003ffffffffffffffffef4d6ffffff19fd40000000000000000000000000000000000000003fffffffffffffffff2ed52fffff19b7a0000000000000000000000000000000000000003fffffffffffffffff364c8ffffef66f50000000000000000000000000000000000000003fffffffffffffffff05cb0ffffef5ee10000000000000000000000000000000000000003ffffffffffffffffef98d3fffff1cd530000000000000000000000000000000000000003ffffffffffffffffef6233ffffee14540000000000000000000000000000000000000003ffffffffffffffffed403bffffe4a37c0000000000000000000000000000000000000003ffffffffffffffffe88123ffffc4f1b70000000000000000000000000000000000000003ffffffffffffffffd8b66cffffbc28450000000000000000000000000000000000000003ffffffffffffffffce3bcfffffc3ec590000000000000000000000000000000000000003ffffffffffffffffc70c4cffff0e2fd70000000000000000000000000000000000000003ffffffffffffffff65c5edffffa603fb0000000000000000000000000000000000000003a4755b380d3e55270b91bd9cf0ac8bba0000000000000000000000000000000000000002e91146edb1982197d398d46d0dc4c2630000000000000000000000000000000000000001a37e639eb4c728c734ebd44097b0b2250000000000000000000000000000000000000000e34e2da2ff6c02431356c4462d9aaa950000000000000000000000000000000000000000b31c052f7640e47ad9e2c02824cb07fc00000000000000000000000000000000000000005deb377a914e491225fae93b061068be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a116e669e1cca057570fe09f965a35000000000000000000000000000000000000000005b2d8a07d8b95883dd1512831865e5fa000000000000000000000000000000000000000038a1face78b62188667eee4fdd9257a31715609f7c746c69))) (leaf (nat_lit 0x1ef7e20a2c4031cf0884f740226efb917000000000000000000000000000000000000000175421fc26aca1c147d2b0138f572db3100000000000000000000000000000000000000013f9bae76bf96c2b6dc45e3db8788e69400000000000000000000000000000000000000018933cb4aca32419dad2880a5d30ab59b00000000000000000000000000000000000000014414c88ac4f1d63086f5ace892c3ff91000000000000000000000000000000000000000121d20e19283e2a9a774458f5828bd3da0000000000000000000000000000000000000001026636c5821245d9f67a8301f79adeca00000000000000000000000000000000000000014039dca131addfce697770209c4429b400000000000000000000000000000000000000012b6092c2017e6b491a9a041061d4ef25000000000000000000000000000000000000000111376076f0271d777623588480558e680000000000000000000000000000000000000001013f482fe4d71282e9a2930e331ee39f00000000000000000000000000000000000000008474a452623072770313c24cc4b3deb9000000000000000000000000000000000000000074bb40394e3d474872e580d1155063d700000000000000000000000000000000000000009e79de520a21c27c253229aa431f59f700000000000000000000000000000000000000006f95effdbababfba5cddcd2f2bd737b1000000000000000000000000000000000000000081222443bac3b1a8da4832cea7a194ea0000000000000000000000000000000000000000fc54164044dbd6d69474f6b099a20e640000000000000000000000000000000000000000cc1b942402038d8a77b6158aa61b6ae6000000000000000000000000000000000000000100fe15890a141d3260c37927d05e8e310000000000000000000000000000000000000000e2f80ac805aca479fe317db7bbb9bbcd000000000000000000000000000000000000000117a3685d4e6e59121a67fa24e5ea68b8000000000000000000000000000000000000000123f004fd981bceb5bdee7f56d9f5782a00000000000000000000000000000000000000013a073119899ac48c9fac02877cff49c60000000000000000000000000000000000000001b53cfcbd01c277d3f8880cdafd6c90a300000000000000000000000000000000000000029c86e6431e8e8a1ed229db66ae1c70c300000000000000000000000000000000000000031c5d2f73c51efc5835725a34e666091000000000000000000000000000000000000000033a430a58acff9e43c3a542e5e0b132fd0000000000000000000000000000000000000002f3f9782a22c57044a456ae13e0ed1eb70000000000000000000000000000000000000002e862ec91827c117d1458349ea7078e2b00000000000000000000000000000000000000030b6772834295d6187eb05de97085132600000000000000000000000000000000000000030e8a990862ad7f318a37be041f45e8410000000000000000000000000000000000000003a3be27da8d03973524c188122369f7fab54cda58fbbee87e)))) (node (node (node (leaf (nat_lit 0x4f00a5a30157987522df2e380bb6caca00000000000000000000000000000000000000004b93b892bdd3886308a805e1a569872c000000000000000000000000000000000000000004439ab343a09020f9af3b6057b2807d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054e9afbbf183ad00e73262a299d194300000000000000000000000000000000000000004f8b1dd7156e7139dad161c7dd61b8f20000000000000000000000000000000000000000a72f6d7c965f590a202cdece73f83b78000000000000000000000000000000000000000101ddcf2ed803599c14a8ec23d2aed47f0000000000000000000000000000000000000001b6ff89b00cf2e54fb403bf45b1db7ec900000000000000000000000000000000000000020bfe5ec0a3ab00d6f21c7f2f290eabe800000000000000000000000000000000000000023f0504a8dc6971281d6a0a6e8d8725450000000000000000000000000000000000000002343965a56a532091ea7ca305a359c88b0000000000000000000000000000000000000002248a39c83b08ccc24c86060b2b27798500000000000000000000000000000000000000023f9dcd9706e816aa90534185ab3fb6220000000000000000000000000000000000000001fb6f5777c143b26f20260ff167fcc52a000000000000000000000000000000000000000195fa67792f84ce5aa91e27ec5138791d0000000000000000000000000000000000000001cba937e204a67d85282528368244ed750000000000000000000000000000000000000001f0112573627256566d970d3a32d885810000000000000000000000000000000000000001cb3089c0fc630df7cc66cc19a1abfa6b00000000000000000000000000000000000000016b2d7630361ce287fbdc87b06539aa150000000000000000000000000000000000000001876093d37a8520898039dfd8728ddbdf00000000000000000000000000000000000000018702d75f19b5dcd7b67ef119fc6a633500000000000000000000000000000000000000019d38456ace7f16ac74a0d97e969c80a00000000000000000000000000000000000000002282b6fef4a94b9fc67ce569cc4efb99200000000000000000000000000000000000000026628688c53c9bb2a04e1877daa1dde330000000000000000000000000000000000000002d7b9dfdabcb582e44dd0eb0b5f4a4df20000000000000000000000000000000000000002fc7c71351ba65bf8af647339792560d40000000000000000000000000000000000000002ee8844674589a2ad8567e0f4bd1c65580000000000000000000000000000000000000002f3fa7b1e3a70cd7045ed1957920a62540000000000000000000000000000000000000003066e52887540e58d13542f744b7bd98d0000000000000000000000000000000000000002b3c323af65f99a26cc5a6958abbc9f570000000000000000000000000000000000000002a9cde80e1c0e49272c27cbcab86adf35538454127b096493)) (leaf (nat_lit 0x18c362d3072730ad169f1e87c9b2cc4fe0000000000000000000000000000000000000001ccefebdd53e468ef3456c7ad10adb0320000000000000000000000000000000000000001e242d7b68b92e8ac4d093d6ed64d4626000000000000000000000000000000000000000246a5a79c994d36bd30050f28260cddec000000000000000000000000000000000000000251520cc641c2ed344c8c62ef445d3687000000000000000000000000000000000000000233bfaf341e53e77ecb94e47ea21826740000000000000000000000000000000000000002107e82dd4e27543d2bb478ebf8481a650000000000000000000000000000000000000002641ad25e88fdc586ec8bb59ee0946dde0000000000000000000000000000000000000002cddeffced5742965970efc720777eacb0000000000000000000000000000000000000002ef3074cb48b4f84e2389baa0eb6d19990000000000000000000000000000000000000003317d4379a2e8699349287e4a1daa985800000000000000000000000000000000000000037d48052ecf6c20cbedc0bfdadf1e3d51000000000000000000000000000000000000000320357f13fe6806a5b610ca72e7a06e9c0000000000000000000000000000000000000003654e730411acda1df54f3ceefc5b00ec00000000000000000000000000000000000000037b5d8aaea219fce41bd0928f14d1b56a000000000000000000000000000000000000000320b44c879a569b349b95ee2c6bc7e0e70000000000000000000000000000000000000002ac51fc5584cf96f2584f5a1f94bf43ab000000000000000000000000000000000000000267b25b1f87efe909cca20aba8632f9ae000000000000000000000000000000000000000262754c89098c8f9582932a955ea168bd0000000000000000000000000000000000000002380e9ffd5e5e8f500c6325b41438cb8500000000000000000000000000000000000000023c097abc6670bb10f8bd4556957c455a0000000000000000000000000000000000000002387c6c1bd18a52e9d56a27a910760ac700000000000000000000000000000000000000021ca658857eaa699cc4d824eaa55958b70000000000000000000000000000000000000001e795b36cd00ac0bf69c7ad95ff97733c00000000000000000000000000000000000000010d02875bba367398630ed6f7f5c2e8830000000000000000000000000000000000000000be53fedaa43032f36b8f0d78ebc7368000000000000000000000000000000000000000010c1dc348374afc7209c38bf3a12964e50000000000000000000000000000000000000001112f6607ab9a328791b345fc227d38050000000000000000000000000000000000000000fe168ecee3fe553f383a78598666e1200000000000000000000000000000000000000000e4ec8a23550376cc2cd546c20e5d9a250000000000000000000000000000000000000000f423dc312ca249215fcd5c2fce319b3e0000000000000000000000000000000000000000ceff299b4c1a625c2bb0faf3d82774edf1bbcdcbfa53e0a8))) (leaf (nat_lit 0x107c92374de9c068fa418482fbab04eea00000000000000000000000000000000000000011c1d97c47b258c9491e0a30e09aa2fb6000000000000000000000000000000000000000130e9fa846308b2917964c0137824fe7c0000000000000000000000000000000000000001485eb178df2f7b65b269fb34fca411f00000000000000000000000000000000000000001d3a75b94be209ca9b1b1bfc44cb7dd9300000000000000000000000000000000000000019dc04ca89ae8e789f510b651021c74c100000000000000000000000000000000000000019ac873c302dad9f658663d72c0e91f5800000000000000000000000000000000000000018b0ec6198848005aa7c2995e93c19ceb00000000000000000000000000000000000000017816924316c5808c150947d289a48f240000000000000000000000000000000000000001db2ef30bc3085a92157d9841081d72840000000000000000000000000000000000000001f6736fed75062805487201eb7ed7d00800000000000000000000000000000000000000022835f6811837c68a9fdbd2da80bf564e00000000000000000000000000000000000000022c4c84bb7e1614874c6d6792e69ec28b00000000000000000000000000000000000000022627401b7ad58b3e3b1eabe8703c84130000000000000000000000000000000000000001d8729d53c4ea1afefccf58f9c40758ea000000000000000000000000000000000000000182a3f3f7c345dd6b29e9a523ff64d02a0000000000000000000000000000000000000000cef94fd970a556151611d20d2d4cb8f20000000000000000000000000000000000000000bb2a1ebe1becaf394f35348976d56ab800000000000000000000000000000000000000008797109d6d8295aa07d55f27b805489d0000000000000000000000000000000000000000ae7a4670e51c1174b97ddd2b34d2f62c0000000000000000000000000000000000000000a2cc6ceb9ac5f078530ddf5ab9f941650000000000000000000000000000000000000000ab29ce239f9ce7a1b5c6681d6ede719c00000000000000000000000000000000000000005b96218838b165c2b07ef628aab8f3f500000000000000000000000000000000000000009e9395a18fa80aacd496b64100ca31730000000000000000000000000000000000000000f2acc7da638c8d86f00697f55b2d08e30000000000000000000000000000000000000001416cd020a1012905f21f4fc452e82b5d00000000000000000000000000000000000000013ac732861e458d05548c14bcfe40d2fd00000000000000000000000000000000000000013814ecf6c4bd6cf0326a583d82091f3b00000000000000000000000000000000000000016545ce9f44d776923f9f5c8b1abb2f5100000000000000000000000000000000000000015876fb875994cefa11a77c33ff7eddce00000000000000000000000000000000000000014bf782388d4c3722b6546d0e15a29a3500000000000000000000000000000000000000016e1cbbebebd63bda22192ce4630a10d28ff34785799e5cbd))) (node (node (leaf (nat_lit 0x12850a3877edf501ebd728cdf335f8e03000000000000000000000000000000000000000143c40c15c025601f0d43c36508e932dd00000000000000000000000000000000000000013f52059ad40eab0359d5ec20553eb09600000000000000000000000000000000000000016bd2b84ea18ac7a046dfd0a55b767caf0000000000000000000000000000000000000001a0c18c94cd97a3b878e39248a3432b98000000000000000000000000000000000000000179960c91d17ed0f549a5b1ea59966f870000000000000000000000000000000000000001750146e22dc177d483db69e9126260b9000000000000000000000000000000000000000196b96c6bc15c11b09df5c7b69de3663e000000000000000000000000000000000000000156b84e36f2b2c74107a0f4beeedbb7e00000000000000000000000000000000000000001bb40ad1eb12eed093127376332b3af0c0000000000000000000000000000000000000001ce8caf26f9e0202c55404922568f65920000000000000000000000000000000000000001fc5715d7c571681b5bbe088ee9af05420000000000000000000000000000000000000001f4c214ba585d3efab26ffed7f74caf940000000000000000000000000000000000000001fe2938f749294fc9d7544cb0b896786b0000000000000000000000000000000000000001c083d8f1cae75d77b1bd8aa3b6c2120e00000000000000000000000000000000000000012ca890cb4840df5c14c4a19ecc38c00700000000000000000000000000000000000000005f019479bbda219ff7aec743caea88ca0000000000000000000000000000000000000000775bf278005c01ada5c4f2ff690171e4000000000000000000000000000000000000000099473e5bdd3a8f2b455d32989501d14a000000000000000000000000000000000000000103f63943ca2f9bf561d0316bf65ebf030000000000000000000000000000000000000000e44ecdab0e289c7b1e317e257747007e0000000000000000000000000000000000000000aaf8f1f3146274dc8c3eb1f6bd2d61fb000000000000000000000000000000000000000097fa628f98f35c90a981ea94c24f815200000000000000000000000000000000000000005543a75b6893dd0b772cab3b687d32eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ed212dec2ef7f3727c80514dee08b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f78e63023f2401d829ba0b3f1b40b5b2e2ac13ef8e8d8d2)) (leaf (nat_lit 0x2b7da05437e670768ef4232326320d220000000000000000000000000000000000000001dca89b15615f893ac4fe23c0219775140000000000000000000000000000000000000002dc4458519a6cb459c0eb8a56ef652af20000000000000000000000000000000000000002a4830b803b9020c0e76dd6c50c37181100000000000000000000000000000000000000023736513c21a7f734c81571bb48cce14900000000000000000000000000000000000000016bfe58c65504f8b1be31ed99bb658cf20000000000000000000000000000000000000000cd81127747c2765e9451c01810d050cb0000000000000000000000000000000000000000bf9fbe55501c8b76507c0de2a67ced62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088b7d48fec9939e5b43cdab0eb6a4c310000000000000000000000000000000000000000bfc9526e2336e732c45efbcf7e91f7ae0000000000000000000000000000000000000000b00a262f022207004a85f5d92af0dbdf0000000000000000000000000000000000000000f28be4dd2293c0dc4ae6ef9aa3809782000000000000000000000000000000000000000124ada2743c917fc9d8c505dbcbcc05f00000000000000000000000000000000000000000a917b186d684fe8c6869606893721ac70000000000000000000000000000000000000000919bb35ce9da87e892246ace9e1b598a0000000000000000000000000000000000000000bdcce20685d1ed376550cbbfbe1bb007cc623af8783354e7))) (leaf (nat_lit 0x24d91d9fe624f2c9a8895b5906c154400000000000000000000000000000000000000006e4296e885d225a87446102685393008000000000000000000000000000000000000000057a9e2e51294055f218dcbdd1f3ea353000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d478d598b3afaead0ac9dbd97ee1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db7824c7decda8ca98aad23924f6db3a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076c1a0f8abd2aa810c07eb41902cab010000000000000000000000000000000000000000421a92bb09b4eeb719dc127ef565b18b0000000000000000000000000000000000000000000000000000000000000000000000006a99b4b1f77dd0fc))))) (node (node (node (node (leaf (nat_lit 0x8b5b03076144e765cc98b34ec78ab45e000000000000000000000000000000000000000055278674ba60fc939710c6921f8d65040000000000000000000000000000000000000000200bd83e8182c8e61cc354b3ca1a28f2000000000000000000000000000000000000000066e18003ed4e42ba447088ec949d4d0a00000000000000000000000000000000000000002b0661314101a6bbf95043e0eec2aeb5000000000000000000000000000000000000000063b1303f9cc8ad41f8e1ea66d7a5ed2900000000000000000000000000000000000000003ba8b47c52640492cf8462c5e91329cf0000000000000000000000000000000000000000aa3f0e929e07e466b5830479221d7b2c0000000000000000000000000000000000000000aace47a3188175bb8050e860af3981bd00000000000000000000000000000000000000010ab003b3a737d5e953cff6308453c97000000000000000000000000000000000000000012d2d4704c27925f2907d00d974f04ea500000000000000000000000000000000000000012aeb84b149dd6bcada4e1532a9b0a1eb00000000000000000000000000000000000000013163c276d072f54216c539e21e287a0100000000000000000000000000000000000000018f16afc59f0d84818e3c8734fb421e9d00000000000000000000000000000000000000014edafac12a03ecbf2d28e84db4f871810000000000000000000000000000000000000000022a8ffb7a1ccaf004fb4941a83ba535000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0caa083c7c0435dd16215b802a5a100000000000000000000000000000000000000002607cc7b3b11598aac8d502013304fa10000000000000000000000000000000000000000464ce2ab8e62c87c29f8148e91d43ba200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d12e6b76c84d11)) (leaf (nat_lit 0xbdcce20685d1ed376550cbbfbe1bb0070000000000000000000000000000000000000000c1a5a6192cffd6372f56eac3ebc48f5b00000000000000000000000000000000000000007ce80f0d8eb0f60c72d17fa0a35427d4000000000000000000000000000000000000000006ab3b85edb33156f3c9d2067c03b95700000000000000000000000000000000000000005064976644e73dcbd66a188d66f7726800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc992cb9a4836d45de2bd261f5f59830000000000000000000000000000000000000001521991a6c66d25ba04dbe985a0baf26c000000000000000000000000000000000000000140f579fda1e2e12c91a4ab3eb132a5ad0000000000000000000000000000000000000000c1ac206ac3fabf8e500683058005d82300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004be9eb19ae6c3d2d5b6a163ee38760000000000000000000000000000000000000000b6f399d6ef7b190eb73af63817caa7df000000000000000000000000000000000000000223237e66c2af5887d660d2e777c7e3af0000000000000000000000000000000000000001c8784c7b8b32010a4672960f7f6c11b6000000000000000000000000000000000000000147b2bdc9b850d21fdec7b05d2dd60c390000000000000000000000000000000000000000d92a14aa76755dd0ebafac17dbaecf72000000000000000000000000000000000000000103644319e91caf3b19fb4349a8266d9700000000000000000000000000000000000000006b6749a340ffa164b27562f3f43a3621000000000000000000000000000000000000000081df2fbe79dfb9b2dbb84ef1acdff4f0000000000000000000000000000000000000000046222847c7223a7fb0c47351ec0fde2300000000000000000000000000000000000000003d78ea230e7864dac51399c4e87eeab3a708a824f612c926))) (leaf (nat_lit 0x2d8cecd55f7b504bdde45546df89314900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ae55b620e257e29df2546c8c02297c100000000000000000000000000000000000000008091e4e40392afc20739b239f8a60d960000000000000000000000000000000000000000aa355ddf24ae328c97444891596a4bc70000000000000000000000000000000000000000ee2761c291ce5c7336ba43b90d318a8d000000000000000000000000000000000000000111221ac7e4204298c19fc216025ecf11000000000000000000000000000000000000000098ebf88bfdea660f3376aa92ddbd3cd20000000000000000000000000000000000000000775bf278005c01ada5c4f2ff690171e400000000000000000000000000000000000000005f019479bbda219ff7aec743caea88ca00000000000000000000000000000000000000012ca890cb4840df5c14c4a19ecc38c0070000000000000000000000000000000000000001c083d8f1cae75d77b1bd8aa3b6c2120e0000000000000000000000000000000000000001fe2938f749294fc9d7544cb0b896786b0000000000000000000000000000000000000001f4c214ba585d3efab26ffed7f74caf940000000000000000000000000000000000000001fc5715d7c571681b5bbe088ee9af05420000000000000000000000000000000000000001ce8caf26f9e0202c55404922568f65920000000000000000000000000000000000000001bb40ad1eb12eed093127376332b3af0c000000000000000000000000000000000000000165ffd337b749a697f10c4375d1bffd2700000000000000000000000000000000000000018771e76afcc53259b48a78ffbaff20f70000000000000000000000000000000000000001750146e22dc177d483db69e9126260b9000000000000000000000000000000000000000179960c91d17ed0f549a5b1ea59966f870000000000000000000000000000000000000001aa4a42cfeda29d76137f4a1af84345390000000000000000000000000000000000000001904b2f626703bff9c1fb73920fdc93e100000000000000000000000000000000000000012a4406d8b95d901b0c6dd6e71c5485f6000000000000000000000000000000000000000128a77db425118531e5a69e7a244ba1c500000000000000000000000000000000000000012a7a035c4f2053dd1cc06c44478118e9454021de755d453b))) (node (node (leaf (nat_lit 0x16e1cbbebebd63bda22192ce4630a10d200000000000000000000000000000000000000014bf782388d4c3722b6546d0e15a29a3500000000000000000000000000000000000000015876fb875994cefa11a77c33ff7eddce00000000000000000000000000000000000000016545ce9f44d776923f9f5c8b1abb2f5100000000000000000000000000000000000000013814ecf6c4bd6cf0326a583d82091f3b00000000000000000000000000000000000000013ac732861e458d05548c14bcfe40d2fd0000000000000000000000000000000000000001416cd020a1012905f21f4fc452e82b5d0000000000000000000000000000000000000000f2acc7da638c8d86f00697f55b2d08e300000000000000000000000000000000000000009e9395a18fa80aacd496b64100ca317300000000000000000000000000000000000000005b96218838b165c2b07ef628aab8f3f50000000000000000000000000000000000000000ab29ce239f9ce7a1b5c6681d6ede719c0000000000000000000000000000000000000000a2cc6ceb9ac5f078530ddf5ab9f941650000000000000000000000000000000000000000ae7a4670e51c1174b97ddd2b34d2f62c00000000000000000000000000000000000000008797109d6d8295aa07d55f27b805489d0000000000000000000000000000000000000000bb2a1ebe1becaf394f35348976d56ab80000000000000000000000000000000000000000d19c4ee0fe0bce47d78a742197f5be3900000000000000000000000000000000000000018000f4f035df65386871030f94bbcae30000000000000000000000000000000000000001d8729d53c4ea1afefccf58f9c40758ea000000000000000000000000000000000000000224fec095bdde1bf43ed6b10a4857a9e900000000000000000000000000000000000000022d7504413b0d83d148b562710e839cb500000000000000000000000000000000000000022835f6811837c68a9fdbd2da80bf564e0000000000000000000000000000000000000001f6736fed75062805487201eb7ed7d0080000000000000000000000000000000000000001db2ef30bc3085a92157d9841081d728400000000000000000000000000000000000000017816924316c5808c150947d289a48f2400000000000000000000000000000000000000018b0ec6198848005aa7c2995e93c19ceb00000000000000000000000000000000000000019ac873c302dad9f658663d72c0e91f5800000000000000000000000000000000000000019dc04ca89ae8e789f510b651021c74c10000000000000000000000000000000000000001c2a2905b183f89d4cb26931d27be19d400000000000000000000000000000000000000019f986f79b10d72e9f4dfe6c3444591c800000000000000000000000000000000000000018e92abd83430e9c7a00a030bc08c3a7f0000000000000000000000000000000000000001248bce46e82c08bb4d684c50752055440000000000000000000000000000000000000000ad69423238e75e550ab7e87af6560b51e3779b97f4a7c150)) (leaf (nat_lit 0xceff299b4c1a625c2bb0faf3d82774ed0000000000000000000000000000000000000000f423dc312ca249215fcd5c2fce319b3e0000000000000000000000000000000000000000e4ec8a23550376cc2cd546c20e5d9a250000000000000000000000000000000000000000fe168ecee3fe553f383a78598666e1200000000000000000000000000000000000000001112f6607ab9a328791b345fc227d380500000000000000000000000000000000000000010c1dc348374afc7209c38bf3a12964e50000000000000000000000000000000000000000be53fedaa43032f36b8f0d78ebc7368000000000000000000000000000000000000000010d02875bba367398630ed6f7f5c2e8830000000000000000000000000000000000000001e795b36cd00ac0bf69c7ad95ff97733c00000000000000000000000000000000000000021ca658857eaa699cc4d824eaa55958b70000000000000000000000000000000000000002387c6c1bd18a52e9d56a27a910760ac700000000000000000000000000000000000000023c097abc6670bb10f8bd4556957c455a0000000000000000000000000000000000000002380e9ffd5e5e8f500c6325b41438cb85000000000000000000000000000000000000000262754c89098c8f9582932a955ea168bd000000000000000000000000000000000000000267b25b1f87efe909cca20aba8632f9ae0000000000000000000000000000000000000002ac51fc5584cf96f2584f5a1f94bf43ab000000000000000000000000000000000000000320b44c879a569b349b95ee2c6bc7e0e700000000000000000000000000000000000000037b5d8aaea219fce41bd0928f14d1b56a0000000000000000000000000000000000000003654e730411acda1df54f3ceefc5b00eb000000000000000000000000000000000000000320357f13fe6806a5b610ca72e7a06e9c00000000000000000000000000000000000000037d48052ecf6c20cbedc0bfdadf1e3d510000000000000000000000000000000000000003317d4379a2e8699349287e4a1daa98580000000000000000000000000000000000000003027f104ab5f47c50fba5f7c45c2dcb860000000000000000000000000000000000000002ba90644f6834a562bef2bf4e96b738de0000000000000000000000000000000000000002641ad25e88fdc586ec8bb59ee0946dde0000000000000000000000000000000000000002107e82dd4e27543d2bb478ebf8481a65000000000000000000000000000000000000000233bfaf341e53e77ecb94e47ea2182674000000000000000000000000000000000000000251520cc641c2ed344c8c62ef445d3687000000000000000000000000000000000000000246a5a79c994d36bd30050f28260cddec0000000000000000000000000000000000000001e242d7b68b92e8ac4d093d6ed64d46260000000000000000000000000000000000000001ccefebdd53e468ef3456c7ad10adb03200000000000000000000000000000000000000018c362d3072730ad169f1e87c9b2cc4fe81af155173f23d65))) (leaf (nat_lit 0x2a9cde80e1c0e49272c27cbcab86adf350000000000000000000000000000000000000002b3c323af65f99a26cc5a6958abbc9f570000000000000000000000000000000000000003066e52887540e58d13542f744b7bd98d0000000000000000000000000000000000000002f3fa7b1e3a70cd7045ed1957920a62540000000000000000000000000000000000000002ee8844674589a2ad8567e0f4bd1c65580000000000000000000000000000000000000002fc7c71351ba65bf8af647339792560d40000000000000000000000000000000000000002d7b9dfdabcb582e44dd0eb0b5f4a4df200000000000000000000000000000000000000026628688c53c9bb2a04e1877daa1dde330000000000000000000000000000000000000002282b6fef4a94b9fc67ce569cc4efb99200000000000000000000000000000000000000019d38456ace7f16ac74a0d97e969c80a000000000000000000000000000000000000000018702d75f19b5dcd7b67ef119fc6a63350000000000000000000000000000000000000001876093d37a8520898039dfd8728ddbdf00000000000000000000000000000000000000016b2d7630361ce287fbdc87b06539aa150000000000000000000000000000000000000001cb3089c0fc630df7cc66cc19a1abfa6b0000000000000000000000000000000000000001f0112573627256566d970d3a32d885810000000000000000000000000000000000000001cba937e204a67d85282528368244ed75000000000000000000000000000000000000000195fa67792f84ce5aa91e27ec5138791d0000000000000000000000000000000000000001fb6f5777c143b26f20260ff167fcc52a00000000000000000000000000000000000000023f9dcd9706e816aa90534185ab3fb6220000000000000000000000000000000000000002248a39c83b08ccc24c86060b2b2779850000000000000000000000000000000000000002343965a56a532091ea7ca305a359c88b00000000000000000000000000000000000000023f0504a8dc6971281d6a0a6e8d87254500000000000000000000000000000000000000020bfe5ec0a3ab00d6f21c7f2f290eabe80000000000000000000000000000000000000001b6ff89b00cf2e54fb403bf45b1db7ec9000000000000000000000000000000000000000101ddcf2ed803599c14a8ec23d2aed47f0000000000000000000000000000000000000000a72f6d7c965f590a202cdece73f83b7800000000000000000000000000000000000000004f8b1dd7156e7139dad161c7dd61b8f20000000000000000000000000000000000000000054e9afbbf183ad00e73262a299d1943000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004439ab343a09020f9af3b6057b2807d00000000000000000000000000000000000000004b93b892bdd3886308a805e1a569872c00000000000000000000000000000000000000004f00a5a30157987522df2e380bb6caca1fe68f0af33cb97a)))) (node (node (node (leaf (nat_lit 0x3a3be27da8d03973524c188122369f7fa00000000000000000000000000000000000000030e8a990862ad7f318a37be041f45e84100000000000000000000000000000000000000030b6772834295d6187eb05de9708513260000000000000000000000000000000000000002e862ec91827c117d1458349ea7078e2b0000000000000000000000000000000000000002f3f9782a22c57044a456ae13e0ed1eb700000000000000000000000000000000000000033a430a58acff9e43c3a542e5e0b132fd00000000000000000000000000000000000000031c5d2f73c51efc5835725a34e666091000000000000000000000000000000000000000029c86e6431e8e8a1ed229db66ae1c70c30000000000000000000000000000000000000001b53cfcbd01c277d3f8880cdafd6c90a300000000000000000000000000000000000000013a073119899ac48c9fac02877cff49c6000000000000000000000000000000000000000123f004fd981bceb5bdee7f56d9f5782a000000000000000000000000000000000000000117a3685d4e6e59121a67fa24e5ea68b80000000000000000000000000000000000000000e2f80ac805aca479fe317db7bbb9bbcd000000000000000000000000000000000000000100fe15890a141d3260c37927d05e8e310000000000000000000000000000000000000000cc1b942402038d8a77b6158aa61b6ae60000000000000000000000000000000000000000fc54164044dbd6d69474f6b099a20e64000000000000000000000000000000000000000081222443bac3b1a8da4832cea7a194ea00000000000000000000000000000000000000006f95effdbababfba5cddcd2f2bd737b100000000000000000000000000000000000000009e79de520a21c27c253229aa431f59f7000000000000000000000000000000000000000074bb40394e3d474872e580d1155063d700000000000000000000000000000000000000008474a452623072770313c24cc4b3deb90000000000000000000000000000000000000001013f482fe4d71282e9a2930e331ee39f000000000000000000000000000000000000000111376076f0271d777623588480558e6800000000000000000000000000000000000000012b6092c2017e6b491a9a041061d4ef2500000000000000000000000000000000000000014039dca131addfce697770209c4429b40000000000000000000000000000000000000001026636c5821245d9f67a8301f79adeca000000000000000000000000000000000000000121d20e19283e2a9a774458f5828bd3da00000000000000000000000000000000000000014414c88ac4f1d63086f5ace892c3ff9100000000000000000000000000000000000000018933cb4aca32419dad2880a5d30ab59b00000000000000000000000000000000000000013f9bae76bf96c2b6dc45e3db8788e694000000000000000000000000000000000000000175421fc26aca1c147d2b0138f572db310000000000000000000000000000000000000001ef7e20a2c4031cf0884f740226efb917be1e08c47287358f)) (leaf (nat_lit 0x38a1face78b62188667eee4fdd9257a300000000000000000000000000000000000000005b2d8a07d8b95883dd1512831865e5fa00000000000000000000000000000000000000001a116e669e1cca057570fe09f965a35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005deb377a914e491225fae93b061068be0000000000000000000000000000000000000000b31c052f7640e47ad9e2c02824cb07fc0000000000000000000000000000000000000000e34e2da2ff6c02431356c4462d9aaa950000000000000000000000000000000000000001a37e639eb4c728c734ebd44097b0b2250000000000000000000000000000000000000002e91146edb1982197d398d46d0dc4c2630000000000000000000000000000000000000003a4755b380d3e55270b91bd9cf0ac8bba0000000000000000000000000000000000000003ffffffffffffffff65c6effffed71a8d0000000000000000000000000000000000000003ffffffffffffffffc6b739ffffd201ca0000000000000000000000000000000000000003ffffffffffffffffd0f5d3ffffb8cde60000000000000000000000000000000000000003ffffffffffffffffd74873ffffd61a330000000000000000000000000000000000000003ffffffffffffffffe7409bffffec7edf0000000000000000000000000000000000000003ffffffffffffffffec9edcffffebe1170000000000000000000000000000000000000003ffffffffffffffffeec8aeffffe7dcad0000000000000000000000000000000000000003fffffffffffffffff1c0cfffffe5235c0000000000000000000000000000000000000003fffffffffffffffff102afffffea59ad0000000000000000000000000000000000000003fffffffffffffffff1ccc8fffff064210000000000000000000000000000000000000003fffffffffffffffff33725ffffedaaae0000000000000000000000000000000000000003fffffffffffffffff0e8c4ffffe286710000000000000000000000000000000000000003ffffffffffffffffee6d86ffffe5f5170000000000000000000000000000000000000003ffffffffffffffffef8ff6ffffecc40c0000000000000000000000000000000000000003ffffffffffffffffec0c1dffffec10d80000000000000000000000000000000000000003ffffffffffffffffe6be6bffffde5cd10000000000000000000000000000000000000003ffffffffffffffffe69f51ffffc4e8420000000000000000000000000000000000000003ffffffffffffffffe38a94ffffd3f1900000000000000000000000000000000000000003ffffffffffffffffe22fbaffffdf0be60000000000000000000000000000000000000003ffffffffffffffffde6397ffffe5474c0000000000000000000000000000000000000003ffffffffffffffffbdca72ffffcbc8750000000000000000000000000000000000000003fffffffffffffff68c3173fffdf8a1305c55827df1d1b1a4))) (leaf (nat_lit 0x1917272d17d88a7a717d42e14e170199700000000000000000000000000000000000000015a0774698ddf47a1f8504f42ebfd6166000000000000000000000000000000000000000176145ff6100181027f77ef0152a1ae0900000000000000000000000000000000000000013308cbd802e1a47c9b4403038a074a7c000000000000000000000000000000000000000143bb258a080b39ea6b2e6b419e439d780000000000000000000000000000000000000001665492dc2e5f8a64d3946795fac99792000000000000000000000000000000000000000191eec33a30d9309c25b1b79aa4d07a8d000000000000000000000000000000000000000193bd35d83f1c306b74b69cbf0219abff00000000000000000000000000000000000000011fd7ae1455b78afda5fbdb3fdb846ec80000000000000000000000000000000000000000be36005bc07c2ce9f24541973f05688b0000000000000000000000000000000000000000edb9245fa65f5c8ed1af8f21d35d082900000000000000000000000000000000000000011e16fe6ca95e1e362ca6a4b3d051a74400000000000000000000000000000000000000012038c9925b41152ce37f5ffd3e94f3010000000000000000000000000000000000000000d49cfbec4b264eccf32dc398401bb8ae0000000000000000000000000000000000000000c5acb2a2cab71f3d9b829ad2b7cc85bf0000000000000000000000000000000000000001183cd9d240cc928e7071599e045fb68b0000000000000000000000000000000000000000a4ee03184fa32b9d57547592f237de4500000000000000000000000000000000000000009a6c3a1e4b1551297d3923cce520bf5d0000000000000000000000000000000000000000d5c51c8ed2d11b5ff6a4236e14b5b2f60000000000000000000000000000000000000000dc1e91074e7ec8bfa9f1d1001b2319ff0000000000000000000000000000000000000000d89d15962707223e90a0a2e8d9c594c5000000000000000000000000000000000000000100d35078b6f43080ab00da4b4dcbe98900000000000000000000000000000000000000007ab23685db435753939b12f43d13a6db0000000000000000000000000000000000000000ac5d5ea6bcac94a739fc24cf9578ce340000000000000000000000000000000000000000ebdcc2fc9891d7fc423662e78ff386ff00000000000000000000000000000000000000009c512b0d525c6144c1c5b9fd9be2841d0000000000000000000000000000000000000000a21247d92dda30aafcea19dbbe3b5dbc000000000000000000000000000000000000000100698c2abd6a3c8972a1796c94ff1fe200000000000000000000000000000000000000009e05c9cbdb5636affde303d69895011c00000000000000000000000000000000000000003c37d2176704818dcef823d4e59872290000000000000000000000000000000000000000246f52add7ac2776696e7c2a2a2959630000000000000000000000000000000000000000027e325c7239aeae969b9636960b5921fa8cfc37711c2db9))) (node (node (leaf (nat_lit 0x3fffffffffffffffff9a94afffff986230000000000000000000000000000000000000003fffffffffffffffff98b6efffff9900b0000000000000000000000000000000000000003fffffffffffffffff8e841fffff942770000000000000000000000000000000000000003fffffffffffffffff87e9bfffff913a30000000000000000000000000000000000000003fffffffffffffffff73238fffff836e40000000000000000000000000000000000000003fffffffffffffffff6ec3ffffff77b3c0000000000000000000000000000000000000003fffffffffffffffff6ae7dfffff6c2f90000000000000000000000000000000000000003fffffffffffffffff4c86ffffff5cce10000000000000000000000000000000000000003fffffffffffffffff033b6fffff304180000000000000000000000000000000000000003ffffffffffffffffe96e2efffff073670000000000000000000000000000000000000003ffffffffffffffffe19890ffffe9ba650000000000000000000000000000000000000003ffffffffffffffffd90e20ffffe0e9a80000000000000000000000000000000000000003ffffffffffffffffca595effffc92f310000000000000000000000000000000000000003ffffffffffffffff89c316ffff917b210000000000000000000000000000000000000003f5bde1f7d9c3b7b1cae4f91904e0646a0000000000000000000000000000000000000003ffffffffffffffff5022f8ffff2b177a0000000000000000000000000000000000000003ffffffffffffffff12e954fffef989580000000000000000000000000000000000000003fffffffffffffffe952b20fffe5786160000000000000000000000000000000000000003e3e13b36493806f691a8cd3a8636e7040000000000000000000000000000000000000003fffffffffffffff3a93841fff9bf5e5a0000000000000000000000000000000000000003f5850efe87e6128181133612a55b5fcc0000000000000000000000000000000000000003f8ee1cc16413c7a0fa7fc3f8653d218f0000000000000000000000000000000000000003f3abc87b2db807f5dad58b0245d4ca800000000000000000000000000000000000000003fffffffffffffffd8c3331fffd89aeaa00000000000000000000000000000000000000038ddbe0fbad72ce92df24f44793ae051c0000000000000000000000000000000000000002f99923866e615f59e131e67572dfdaaf0000000000000000000000000000000000000002a43dca9d5ae5671dc59cb098311373de000000000000000000000000000000000000000225255c7e2202c142248b1343d5cf424d00000000000000000000000000000000000000020aa452045d760fc58a21991116693e7d00000000000000000000000000000000000000026e5529c41737dd41bd2ddd4d3c95074f00000000000000000000000000000000000000024c5b90109a4e7b8d074615d430aaa30400000000000000000000000000000000000000019fb6256911097eb796c6cd8a87c67c7798c475f0f066a9ce)) (leaf (nat_lit 0x3fffffffffffffffffcf2a3fffffc7f540000000000000000000000000000000000000003fffffffffffffffffcd7cefffffc57e00000000000000000000000000000000000000003fffffffffffffffffca5d0fffffc0c1c0000000000000000000000000000000000000003fffffffffffffffffc5f8efffffba9280000000000000000000000000000000000000003fffffffffffffffffc17cdfffffb46350000000000000000000000000000000000000003fffffffffffffffffbd5fbfffffae6940000000000000000000000000000000000000003fffffffffffffffffba0b8fffffa89a30000000000000000000000000000000000000003fffffffffffffffffb535afffff9f0e50000000000000000000000000000000000000003fffffffffffffffffaeacefffff928310000000000000000000000000000000000000003fffffffffffffffffa9de8fffff8831b0000000000000000000000000000000000000003fffffffffffffffffa018bfffff7ad4e0000000000000000000000000000000000000003fffffffffffffffff97183fffff6b8640000000000000000000000000000000000000003fffffffffffffffff8fb74fffff56f830000000000000000000000000000000000000003fffffffffffffffff89454fffff4601a0000000000000000000000000000000000000003fffffffffffffffff851c7fffff3567e0000000000000000000000000000000000000003fffffffffffffffff890aefffff3332f0000000000000000000000000000000000000003fffffffffffffffff84ff2fffff29e990000000000000000000000000000000000000003fffffffffffffffff877d0fffff3c5e80000000000000000000000000000000000000003fffffffffffffffff8b4fdfffff4e69e0000000000000000000000000000000000000003fffffffffffffffff82a75fffff443dd0000000000000000000000000000000000000003fffffffffffffffff8cfaefffff5629a0000000000000000000000000000000000000003fffffffffffffffff97e47fffff6f5e10000000000000000000000000000000000000003fffffffffffffffff94883fffff6e81a0000000000000000000000000000000000000003fffffffffffffffff9eb11fffff828460000000000000000000000000000000000000003fffffffffffffffffa3f73fffff8bae80000000000000000000000000000000000000003fffffffffffffffffa277efffff8e1e50000000000000000000000000000000000000003fffffffffffffffffa1e60fffff91cc70000000000000000000000000000000000000003fffffffffffffffffa39e7fffff96c780000000000000000000000000000000000000003fffffffffffffffffa215bfffff97cbc0000000000000000000000000000000000000003fffffffffffffffffa9351fffffa1aa60000000000000000000000000000000000000003fffffffffffffffffa91d2fffffa2e130000000000000000000000000000000000000003fffffffffffffffff9bf04fffff96e0436fbefaa6fb125e3))) (leaf (nat_lit 0x3fffffffffffffffffe7e1cfffffe56ac0000000000000000000000000000000000000003fffffffffffffffffe778ffffffe4d810000000000000000000000000000000000000003fffffffffffffffffe6e55fffffe42f60000000000000000000000000000000000000003fffffffffffffffffe61cafffffe35970000000000000000000000000000000000000003fffffffffffffffffe559dfffffe26d10000000000000000000000000000000000000003fffffffffffffffffe4a6afffffe180a0000000000000000000000000000000000000003fffffffffffffffffe406ffffffe0af30000000000000000000000000000000000000003fffffffffffffffffe34dbfffffdff360000000000000000000000000000000000000003fffffffffffffffffe29a6fffffdf3670000000000000000000000000000000000000003fffffffffffffffffe1dfbfffffde54e0000000000000000000000000000000000000003fffffffffffffffffe1132fffffdd7e50000000000000000000000000000000000000003fffffffffffffffffe07a9fffffdce200000000000000000000000000000000000000003fffffffffffffffffdf855fffffdbd590000000000000000000000000000000000000003fffffffffffffffffdf3b4fffffdb7980000000000000000000000000000000000000003fffffffffffffffffded4dfffffdad430000000000000000000000000000000000000003fffffffffffffffffde859fffffda6470000000000000000000000000000000000000003fffffffffffffffffde6c1fffffda2430000000000000000000000000000000000000003fffffffffffffffffdec2efffffda3c60000000000000000000000000000000000000003fffffffffffffffffde879fffffd9af30000000000000000000000000000000000000003fffffffffffffffffddab4fffffd8a3b0000000000000000000000000000000000000003fffffffffffffffffdca5ffffffd7b3e0000000000000000000000000000000000000003fffffffffffffffffdc399fffffd77ba0000000000000000000000000000000000000003fffffffffffffffffdc6b3fffffd7ad10000000000000000000000000000000000000003fffffffffffffffffdca0efffffd7faf0000000000000000000000000000000000000003fffffffffffffffffdbed4fffffd73300000000000000000000000000000000000000003fffffffffffffffffdab14fffffd5ea90000000000000000000000000000000000000003fffffffffffffffffd9ccbfffffd4d5f0000000000000000000000000000000000000003fffffffffffffffffd8c94fffffd3a030000000000000000000000000000000000000003fffffffffffffffffd718dfffffd1d590000000000000000000000000000000000000003fffffffffffffffffd4bd7fffffcf1100000000000000000000000000000000000000003fffffffffffffffffd318afffffcceae0000000000000000000000000000000000000003fffffffffffffffffd1120fffffca32fd5336963eefba1f8)))))

noncomputable def hp0 : LeafTree := hc0

/-- The heights in leaves of `2^5` cells, lowest first: digit `r` of leaf `t` in radix `2^288` is `h_(t 2^5 + r)`. Every stored numeral is the leaf above a tag of 64 bits. -/
noncomputable def heightTree : LeafTree := hp0

noncomputable def mc0 : LeafTree := node (node (node (node (node (leaf (nat_lit 0x17ea600000199300000000000000000000000000000000000000000000000000000000001849f000001a10b00000000000000000000000000000000000000000000000000000000018d1a000001aa42000000000000000000000000000000000000000000000000000000000199ab000001b64e0000000000000000000000000000000000000000000000000000000001a456000001c27f0000000000000000000000000000000000000000000000000000000001ad0b000001ce3f0000000000000000000000000000000000000000000000000000000001b565000001d8eb0000000000000000000000000000000000000000000000000000000001c3a4000001e5e70000000000000000000000000000000000000000000000000000000001ce95000001effa0000000000000000000000000000000000000000000000000000000001d5c4000001f86e0000000000000000000000000000000000000000000000000000000001e08b00000203560000000000000000000000000000000000000000000000000000000001eba90000020dff0000000000000000000000000000000000000000000000000000000001fa3a0000021c150000000000000000000000000000000000000000000000000000000001f95d0000021d1d0000000000000000000000000000000000000000000000000000000001fb5c00000222db000000000000000000000000000000000000000000000000000000000201120000022ab3000000000000000000000000000000000000000000000000000000000202650000022e5c0000000000000000000000000000000000000000000000000000000002025200000230130000000000000000000000000000000000000000000000000000000002096b000002387400000000000000000000000000000000000000000000000000000000020cf90000023e520000000000000000000000000000000000000000000000000000000002144a00000246230000000000000000000000000000000000000000000000000000000002153e000002444700000000000000000000000000000000000000000000000000000000021d850000024bb70000000000000000000000000000000000000000000000000000000002229b0000024f1e000000000000000000000000000000000000000000000000000000000233880000025cb50000000000000000000000000000000000000000000000000000000002422f00000268fc00000000000000000000000000000000000000000000000000000000024e0d00000276170000000000000000000000000000000000000000000000000000000002598e000002840f000000000000000000000000000000000000000000000000000000000271cc000002996600000000000000000000000000000000000000000000000000000000029a0e000002c1920000000000000000000000000000000000000000000000000000000002bdd5000002e52f0000000000000000000000000000000000000000000000000000000002d1e2000002f825736ae31d6e461e0d)) (leaf (nat_lit 0x2f254000003192200000000000000000000000000000000000000000000000000000000031db40000033d8000000000000000000000000000000000000000000000000000000000035618000003770800000000000000000000000000000000000000000000000000000000038b4a000003b4670000000000000000000000000000000000000000000000000000000003c80d000003f5b30000000000000000000000000000000000000000000000000000000003f677000004203900000000000000000000000000000000000000000000000000000000044c4d00000471c90000000000000000000000000000000000000000000000000000000004dc98000004fd2300000000000000000000000000000000000000000000000000000000054f1e000005461f00000000000000000000000000000000000000000000000000000000059c49000005751a00000000000000000000000000000000000000000000000000000000065884000005f6190000000000000000000000000000000000000000000000000000000006e39f00000634c400000000000000000000000000000000000000000000000000000000078d7f00000695420000000000000000000000000000000000000000000000000000000007d87f0000067ee200000000000000000000000000000000000000000000000000000000080b87000006a6350000000000000000000000000000000000000000000000000000000007ccfb0000068eca00000000000000000000000000000000000000000000000000000000084cae000006dc9e00000000000000000000000000000000000000000000000000000000078c06000006ab6700000000000000000000000000000000000000000000000000000000075e72000006ab6d0000000000000000000000000000000000000000000000000000000008ba8800000791fd0000000000000000000000000000000000000000000000000000000007d72b00000736bd0000000000000000000000000000000000000000000000000000000006bcb10000069bdc0000000000000000000000000000000000000000000000000000000006b34a000006c16200000000000000000000000000000000000000000000000000000000063de2000006872d0000000000000000000000000000000000000000000000000000000005c51900000626e600000000000000000000000000000000000000000000000000000000059dab00000612cf00000000000000000000000000000000000000000000000000000000056ef6000005e71900000000000000000000000000000000000000000000000000000000053dcd000005ebd40000000000000000000000000000000000000000000000000000000005968c00000639f300000000000000000000000000000000000000000000000000000000057b9000000648410000000000000000000000000000000000000000000000000000000005751f00000657550000000000000000000000000000000000000000000000000000000005ee6d000006e1a211a25cd6ed909a22))) (leaf (nat_lit 0x60c250000076b6600000000000000000000000000000000000000000000000000000000066896000008224a000000000000000000000000000000000000000000000000000000000762e1000009b477000000000000000000000000000000000000000000000000000000000710dd00000a36ab0000000000000000000000000000000000000000000000000000000007d6da00000c30870000000000000000000000000000000000000000000000000000000009546600000e801c000000000000000000000000000000000000000000000000000000000a15e300000ef0fa000000000000000000000000000000000000000000000000000000000b88f2000012d00b000000000000000000000000000000000000000000000000000000000eec0500001f67cc0000000000000000000000000000000000000000000000000000000013fa7500004c7005000000000000000000000000000000000000000000000000000000001a6f83000082da2d000000000000000000000000000000000000000000000000000000002d55bb00034dd8db0000000000000000000000000000000000000000000000000000000032f62a00020c1e410000000000000000000000000000000000000000000000000000000078eb250002f70a4200000000000000000000000000000000000000000a421e08263c484e352525e6f3007f1700000000000000000000000000000000000000000000000000000000afdd070000d4e88600000000000000000000000000000000000000000000000000000000ed16ab00010676a8000000000000000000000000000000000000000000000000000000016ad4df0001a879ea00000000000000000000000000000000000000001c1ec4c9b6c7f9096e5732c579c918fc0000000000000000000000000000000000000000000000000000000c56c7be000640a1a600000000000000000000000000000000000000000a7af1017819ed7e7eecc9ed5aa4a03400000000000000000000000000000000000000000711e33e9bec385f05803c079ac2de7100000000000000000000000000000000000000000c543784d247f80a252a74fdba2b35800000000000000000000000000000000000000000000000000000000273ccce0002765156000000000000000000000000000000000000000072241f04528d316d20db0bb86c51fae400000000000000000000000000000000000000010666dc79919ea0a61ece198a8d20255100000000000000000000000000000000000000015bc23562a51a98e23a634f67ceec8c220000000000000000000000000000000000000001dadaa381ddfd3ebddb74ecbc2a30bdb30000000000000000000000000000000000000001f55badfba289f03a75de66eee996c183000000000000000000000000000000000000000191aad63be8c822be42d222b2c36af8b10000000000000000000000000000000000000001b3a46fef65b18472f8b9ea2bcf555cfc00000000000000000000000000000000000000026049da96eef681486939327578398389afd9d6906cdb1637))) (node (node (leaf (nat_lit 0x26e8d8d2e82775858e82bd1eb1e8fe6690000000000000000000000000000000000000002a5f88b967220b85e07afb0bd14029e9a000000000000000000000000000000000000000289eba009effe7efd808810fead5e51f70000000000000000000000000000000000000002ccf73427fd1e5b8364bbfcfc75f8b5840000000000000000000000000000000000000002bc44da75f7f4c61594d194be61bc6288000000000000000000000000000000000000000299ab6d23d1a0759b2c6b986a0536686e00000000000000000000000000000000000000026e113cc5cf26cf63da4e48655b2f857300000000000000000000000000000000000000026c42ca27c0e3cf948b496340fde654010000000000000000000000000000000000000002e02851ebaa4875025a0424c0247b9138000000000000000000000000000000000000000341c9ffa43f83d3160dbabe68c0fa977500000000000000000000000000000000000000031246dba059a0a3712e5070de2ca2f7d70000000000000000000000000000000000000002e1e9019356a1e1c9d3595b4c2fae58bc0000000000000000000000000000000000000002dfc7366da4beead31c80a002c16b0cff00000000000000000000000000000000000000032b630413b4d9b1330cd23c67bfe4475200000000000000000000000000000000000000033a534d5d3548e0c2647d652d48337a410000000000000000000000000000000000000002e7c3262dbf336d718f8ea661fba0497500000000000000000000000000000000000000035b11fce7b05cd462a8ab8a6d0dc821bb00000000000000000000000000000000000000036593c5e1b4eaaed682c6dc331adf40a300000000000000000000000000000000000000032a3ae3712d2ee4a0095bdc91eb4a4d0a000000000000000000000000000000000000000323e16ef8b1813740560e2effe4dce60100000000000000000000000000000000000000032762ea69d8f8ddc16f5f5d17263a6b3b0000000000000000000000000000000000000002ff2caf87490bcf7f54ff25b4b23416770000000000000000000000000000000000000003854dc97a24bca8ac6c64ed0bc2ec5925000000000000000000000000000000000000000353a2a15943536b58c603db306a8731cc000000000000000000000000000000000000000314233d03676e2803bdc99d18700c7901000000000000000000000000000000000000000363aed4f2ada39ebb3e3a4602641d7be300000000000000000000000000000000000000035dedb826d225cf550315e62441c4a2440000000000000000000000000000000000000002ff9673d54295c3768d5e86936b00e01e000000000000000000000000000000000000000361fa363424a9c950021cfc29676afee40000000000000000000000000000000000000003c3c82de898fb7e723107dc2b1a678dd70000000000000000000000000000000000000003db90ad522853d889969183d5d5d6a69d0000000000000000000000000000000000000003fd81cda38dc65151696469c969f4a6df4e115049ec25924c)) (leaf (nat_lit 0x3c75e05318749de77998111b0226da85d0000000000000000000000000000000000000003a4d275f82746a77c22eaed7ce79a1a060000000000000000000000000000000000000003e5ee919961e335fa8a8f01f6069a5cb00000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003a214c8856eb1b6edda0516c4f9ef974200000000000000000000000000000000000000034ce3fad089bf1b85261d3fd7db34f80400000000000000000000000000000000000000031cb1d25d0093fdbceca93bb9d265556b00000000000000000000000000000000000000025c819c614b38d738cb142bbf684f4ddb000000000000000000000000000000000000000116eeb9124e67de682c672b92f23b3d9d00000000000000000000000000000000000000005b8aa4c7f2c1aad8f46e42630f537446000000000000000000000000000000000000000000000000000000009a3a12000059fc050000000000000000000000000000000000000000000000000000000038f3b30000f1d0290000000000000000000000000000000000000000000000000000000031c43000003c13a700000000000000000000000000000000000000000000000000000000274993000043d7bb00000000000000000000000000000000000000000000000000000000177edc00003b0e490000000000000000000000000000000000000000000000000000000012bfc400001b5c8400000000000000000000000000000000000000000000000000000000109dcc000011ebac0000000000000000000000000000000000000000000000000000000010672c00000e32ad000000000000000000000000000000000000000000000000000000000fa34f000010a11f000000000000000000000000000000000000000000000000000000000c9b37000010990b000000000000000000000000000000000000000000000000000000000d12ad00000e64860000000000000000000000000000000000000000000000000000000010b29000000e602c000000000000000000000000000000000000000000000000000000001031a300001087910000000000000000000000000000000000000000000000000000000010392e0000142c5e0000000000000000000000000000000000000000000000000000000013c37f000019ada90000000000000000000000000000000000000000000000000000000017e1de0000160fc8000000000000000000000000000000000000000000000000000000001cc109000013ae20000000000000000000000000000000000000000000000000000000001c2e8d000016dec6000000000000000000000000000000000000000000000000000000001c4d9500001f912e0000000000000000000000000000000000000000000000000000000021570200004c7646000000000000000000000000000000000000000000000000000000003ddff30000690b42000000000000000000000000000000000000000000000000000000097862d80001e49ea1ec48ca036b700e61))) (leaf (nat_lit 0x5c41d82572fc68cadb3e77eddc9608060000000000000000000000000000000000000000f17566f79d5280ce75c841fbe0ba17bf0000000000000000000000000000000000000000f4988d7cbd6a29e7814fa2168f7aecda0000000000000000000000000000000000000001179d136e7d83ee82eba7cb6158f871d500000000000000000000000000000000000000010c0687d5dd3a8fbb5ba951ec1f12e1490000000000000000000000000000000000000000c5bcf5a7530061bc3c5abd1a1f4ecd030000000000000000000000000000000000000000e3a2d08c3ae103a7ca8da5cb1999f6f00000000000000000000000000000000000000001637919bce17175e12dd6249951e38f3d00000000000000000000000000000000000000024ac30342fe3d882c0777f32502936f5d0000000000000000000000000000000000000002c5f8cee676653b736053fd788300b63a0000000000000000000000000000000000000002dc0ffb0267e4314a421180a9260a87d60000000000000000000000000000000000000002e85c97a2b191a6ede59805db1a15974800000000000000000000000000000000000000031d07f537fa535b8601ce8248444644330000000000000000000000000000000000000002ff01ea76f5ebe2cd9f3c86d82fa171cf000000000000000000000000000000000000000333e46bdbfdfc72758849ea7559e4951a000000000000000000000000000000000000000303abe9bfbb2429296b8b094f665df19c00000000000000000000000000000000000000037edddbbc453c4e5725b7cd31585e6b160000000000000000000000000000000000000003906a100245454045a32232d0d428c84f0000000000000000000000000000000000000003618621adf5de3d83dacdd655bce0a60900000000000000000000000000000000000000038b44bfc6b1c2b8b78d1a7f2eeaaf9c2900000000000000000000000000000000000000037b8b5bad9dcf8d88fcec3db33b4c21470000000000000000000000000000000000000002fec0b7d01b28ed7d165d6cf1cce11c610000000000000000000000000000000000000002eec89f890fd8e28889dca77b7faa71980000000000000000000000000000000000000002d49f6d3dfe8194b6e565fbef9e2b10db0000000000000000000000000000000000000002bfc6235ece52203196888fdf63bbd64c0000000000000000000000000000000000000002fd99c93a7dedba2609857cfe086521360000000000000000000000000000000000000002de2df1e6d7c1d56588bba70a7d742c260000000000000000000000000000000000000002bbeb37753b0e29cf790a53176d3c006f000000000000000000000000000000000000000276cc34b535cdbe6252d77f5a2cf54a650000000000000000000000000000000000000002c064518940693d4923ba1c247877196c00000000000000000000000000000000000000028abde03d9535e3eb82d4fec70a8d24cf00000000000000000000000000000000000000021081df5d3bfce30f77b08bfdd91046e98a8043bceaba8a76)))) (node (node (node (leaf (nat_lit 0x1563217f1e3f1b6d8d3d83435479520cb00000000000000000000000000000000000000014c3cdc509a0665d933a596a7544360a90000000000000000000000000000000000000000f991ad778abf1a72ecabd08bb484267300000000000000000000000000000000000000010c0584e1c58f328fba12e6a86df59dac00000000000000000000000000000000000000011177bb98ba765d527a981f0b42e39aa8000000000000000000000000000000000000000103838ecae459a407509b8cc686da9f2c000000000000000000000000000000000000000128462025434a7d1bb22f14f4a0b5b20e000000000000000000000000000000000000000199d79773ac3644d5fb1e788255e221cd0000000000000000000000000000000000000001d7d49010b56b46039831a9633b10466e000000000000000000000000000000000000000262c7ba953180e9538b5f268169637f60000000000000000000000000000000000000000278fd28a0e64a232849810ee603959ccb0000000000000000000000000000000000000002789f6c2c857adf767fc620278d722421000000000000000000000000000000000000000294d289cfc9e31d780423784f9ac655eb000000000000000000000000000000000000000234cf763f039cf208339933e65e54059500000000000000000000000000000000000000020feeda8c9d8da9a99268f2c5cd277a7f00000000000000000000000000000000000000023456c81dfb59827ad7dad7c97dbb128b00000000000000000000000000000000000000026a059886d07b31a556e1d813aec786e300000000000000000000000000000000000000020490a8883ebc4d90dfd9f00e98033ad60000000000000000000000000000000000000001c0623268f917e9556facbe7a54c049de0000000000000000000000000000000000000001db75c637c4f7333db379f9f4d4d8867b0000000000000000000000000000000000000001cbc69a5a95acdf6e15835cfa5ca637750000000000000000000000000000000000000001c0fafb5723968ed7e295f5917278dabb0000000000000000000000000000000000000001f401a13f5c54ff290de380d0d6f1541800000000000000000000000000000000000000024900764ff30d1ab04bfc40ba4e2481370000000000000000000000000000000000000002fe2230d127fca663eb5713dc2d512b81000000000000000000000000000000000000000358d0928369a0a6f5dfd321318c07c4880000000000000000000000000000000000000003b074e228ea918ec6252e9e38229e470e0000000000000000000000000000000000000003fab1650440e7c52ff18cd9d5d662e6bd0000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003fbbc654cbc5f6fdf0650c49fa84d7f830000000000000000000000000000000000000003b46c476d422c779cf757fa1e5a9678d40000000000000000000000000000000000000003b0ff5a5cfea8678add20d1c7f449353628b7bd766a05068b)) (leaf (nat_lit 0x33100d664b3e59da3d44f050c27d88b1300000000000000000000000000000000000000030bdc23ced35db6dea032a3d031ce64c200000000000000000000000000000000000000031b1375dcaafc8933d32ab93df1a265db000000000000000000000000000000000000000301e971311c01aac0c7c587a679991ee00000000000000000000000000000000000000002eed099f85465cd786e4cba03dd82c7fb0000000000000000000000000000000000000002f3e23cb7c8b5038df63c740c5ed69b1b000000000000000000000000000000000000000341ac01255bcfcd0c9470f2871438c9800000000000000000000000000000000000000002f2fd78a445c98c679cf129080a3d177d0000000000000000000000000000000000000002186a4c932ff53f409638526a00688cc40000000000000000000000000000000000000001e359a77a815596633b27db155aa6a7490000000000000000000000000000000000000001c78393e42e75ad162a95d856ef89f5390000000000000000000000000000000000000001c3f68543998f44ef0742baa96a83baa60000000000000000000000000000000000000001c7f16002a1a170aff39cda4bebc7347b00000000000000000000000000000000000000019d8ab376f673706a7d6cd56aa15e97430000000000000000000000000000000000000001984da4e0781016f6335df54579cd0652000000000000000000000000000000000000000153ae03aa7b30690da7b0a5e06b40bc550000000000000000000000000000000000000000df4bb37865a964cb646a11d394381f19000000000000000000000000000000000000000084a275515de6031be42f6d70eb2e4a9600000000000000000000000000000000000000009ab18cfbee5325e20ab0c31103a4ff140000000000000000000000000000000000000000dfca80ec0197f95a49ef358d185f9164000000000000000000000000000000000000000082b7fad13093df34123f402520e1c2af0000000000000000000000000000000000000000ce82bc865d17966cb6d781b5e25567a8000000000000000000000000000000000000000110cf8b34b74b07b1dc76455f1492e6670000000000000000000000000000000000000001322100312a8bd69a68f1038df888153500000000000000000000000000000000000000019be52da177023a7913744a611f6b92220000000000000000000000000000000000000001ef817d22b1d8abc2d44b871407b7e59b0000000000000000000000000000000000000001cc4050cbe1ac1881346b1b815de7d98c0000000000000000000000000000000000000001aeadf339be3d12cbb3739d10bba2c9790000000000000000000000000000000000000001b95a586366b2c942cffaf0d7d9f3221400000000000000000000000000000000000000021dbd2849746d1753b2f6c29129b2b9da000000000000000000000000000000000000000233101422ac1b9710cba93852ef524fce000000000000000000000000000000000000000273c9d2cf8d8cf52e960e178364d33b02c6ef372fe94f82a0))) (leaf (nat_lit 0x291e344141429c425dde6d31b9cf5ef2e0000000000000000000000000000000000000002b4087dc772b3c8dd49ab92f1ea5d65cb0000000000000000000000000000000000000002a7890478a66b3105ee5883cc0081223200000000000000000000000000000000000000029aba3160bb28896dc060a374e544d0af0000000000000000000000000000000000000002c7eb13093b42930fcd95a7c27df6e0c50000000000000000000000000000000000000002c538cd79e1ba72faab73eb4301bf2d030000000000000000000000000000000000000002be932fdf5efed6fa0de0b03bad17d4a300000000000000000000000000000000000000030d5338259c7372790ff9680aa4d2f71d0000000000000000000000000000000000000003616c6a5e7057f5532b6949beff35ce8d0000000000000000000000000000000000000003a469de77c74e9a3d4f8109d755470c0b000000000000000000000000000000000000000354d631dc6063185e4a3997e291218e6400000000000000000000000000000000000000035d339314653a0f87acf220a54606be9b00000000000000000000000000000000000000035185b98f1ae3ee8b468222d4cb2d09d400000000000000000000000000000000000000037868ef62927d6a55f82aa0d847fab763000000000000000000000000000000000000000344d5e141e41350c6b0cacb76892a954800000000000000000000000000000000000000033106b0268f5aa9eae9ee2df2d2b3470e00000000000000000000000000000000000000027d5c0c083cba2294d6165adc009b2fd60000000000000000000000000000000000000002278d62ac3b15e5010330a7063bf8a7160000000000000000000000000000000000000001d9d8bfe4852a74c1c4e154178fc37bed0000000000000000000000000000000000000001d3b37b4481e9eb78b392986d19613d750000000000000000000000000000000000000001d7ca097ee7c8397560242d257f40a9b20000000000000000000000000000000000000002098c90128af9d7fab78dfe1481282ff8000000000000000000000000000000000000000224d10cf43cf7a56dea8267bef7e28d7c000000000000000000000000000000000000000287e96dbce93a7f73eaf6b82d765b70dc000000000000000000000000000000000000000274f139e677b7ffa5583d66a16c3e6315000000000000000000000000000000000000000265378c3cfd252609a799c28d3f16e0a80000000000000000000000000000000000000002623fb357651718760aef49aefde38b3f00000000000000000000000000000000000000022c58a46b41df63564e4e403bb348226d0000000000000000000000000000000000000002b7a14e8720d0849a4d9604cb035bee100000000000000000000000000000000000000002cf16057b9cf74d6e869b3fec87db01840000000000000000000000000000000000000002e3e2683b84da736b6e1f5cf1f655d04a0000000000000000000000000000000000000002f836dc8b2163f9705be7b7d0454fb1166526b0e96899feb5))) (node (node (leaf (nat_lit 0x3808719cfdc0dbfe27d645f4c0e4bf4a50000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003fbe12ded213d1080c8d837faeb211f750000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003aabc58a4976c22f488d354c49782cd15000000000000000000000000000000000000000368059d70670ca36f567e156b3db07eae000000000000000000000000000000000000000355070e0ceb9d8b2373c14e0942d29e0500000000000000000000000000000000000000031bb13254f1d76384e1ce81da88b8ff820000000000000000000000000000000000000002fc09c6bc35d0640a9e2fce9409a140fd000000000000000000000000000000000000000366b8c1a422c570d4baa2cd676afe2eb6000000000000000000000000000000000000000388a40d87ffa3fe525a3b0d0096fe8e1c0000000000000000000000000000000000000003a0fe6b864425de60085138bc351577360000000000000000000000000000000000000002d3576f34b7bf20a3eb3b5e6133c73ff900000000000000000000000000000000000000023f7c270e3518a2884e42755c493dedf2000000000000000000000000000000000000000201d6c708b6d6b03628abb34f4769879500000000000000000000000000000000000000020b3deb45a7a2c1054d90012808b3506c000000000000000000000000000000000000000203a8ea283a8e97e4a441f7711650fabe0000000000000000000000000000000000000002317350d9061fdfd3aabfb6dda9709a6e000000000000000000000000000000000000000244bf52e14ed112f6ced8c89ccd4c50f40000000000000000000000000000000000000002a947b1c90d4d38bef85f0b41112448200000000000000000000000000000000000000002694693943ea3ee4f620a3849621c99c200000000000000000000000000000000000000028afeb91dd23e882b7c249616ed9d9f4700000000000000000000000000000000000000028669f36e2e812f0ab65a4e15a669907900000000000000000000000000000000000000025f3e736b32685c47871c6db75cbcd4680000000000000000000000000000000000000002942d47b15e75385fb9202f5aa48983510000000000000000000000000000000000000002c0adfa652bf154fca62a13dfaac14f6a0000000000000000000000000000000000000002bc3bf3ea3fda9fe0f2bc3c9af716cd230000000000000000000000000000000000000002d7af5c788120afe1428d7320cca071fd035e2aa2e7e47aca)) (leaf (nat_lit 0x342331df97a2e12c89aaf344041e44ff900000000000000000000000000000000000000036e644ca3162578176ddb953161e4a676000000000000000000000000000000000000000356e84e79297b017397969f976c8de5390000000000000000000000000000000000000002db525d8bc36e8036273afa243433fa1000000000000000000000000000000000000000030d741b22dd6c3f23b51910655c7f687e00000000000000000000000000000000000000034ff5d9d0fdddf8ffb57a0a26d50f242100000000000000000000000000000000000000034036ad91dcc918cd3ba10430816e0852000000000000000000000000000000000000000377482b701366c61a4bc3254f1495b3cf0000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003406041aaafe37489af83f21d5983129e0000000000000000000000000000000000000003327eed88b83d89a16bae3fe7ef2faf3500000000000000000000000000000000000000029401a739aafb074e41ce1266449a730e0000000000000000000000000000000000000001c8c9aec3de5808cb37ea8e44b7331eb700000000000000000000000000000000000000015b7cf47fc46fdf3f1892293af3c8e7ef000000000000000000000000000000000000000123bba7ae65934ba63f1475a9109ad50e0000000000000000000000000000000000000002235764ea9ea076c53b01dc3fde688aec0000000000000000000000000000000000000003d4825fabc8198f89710bdcdcd9cdf2de000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000a195a45c672ef6df))) (leaf (nat_lit 0x4000000000000000000000000000000000000000000000000000000000000000000000003bde56d44f64b1148e623ed810a9a4e750000000000000000000000000000000000000003893e5f07542d557ef3f814be6fd354ff00000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000032487db382132573567552dc6db0924c60000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003fb2b872a674c505152f5362426811e480000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003a8561d1aed6bfaa0de723422e0c15cad000000000000000000000000000000000000000391bd69177a2dda578bb9efd97ac6cff80000000000000000000000000000000000000003fdb26e26019db0d365776a4a6f93eabc0000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000003fcd1e15e67972f4))))) (node (node (node (node (leaf (nat_lit 0x4000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003b9b31d54719d3783d607eb716e2bc45e0000000000000000000000000000000000000003d9f83384c4eea6755372afdfeccfb05f0000000000000000000000000000000000000003fe4f355f7c383fbca22e9dea47fd5a5f0000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003fdd5700485e3350ffb04b6be57c45acb0000000000000000000000000000000000000002b125053ed5fc1340d2d717b24b078e7f000000000000000000000000000000000000000270e9503a60f27b7e71c378cb04bde1630000000000000000000000000000000000000002ce9c3d892f8d0abde93ac61de1d785ff0000000000000000000000000000000000000002d5147b4eb622943525b1eacd564f5e150000000000000000000000000000000000000002d2d2b8fb3d86da0d6f82ff268b0fb15b0000000000000000000000000000000000000002f54ffc4c58c82a16ac3009cf7bac369000000000000000000000000000000000000000035531b85ce77e8a447faf179f50c67e43000000000000000000000000000000000000000355c0f16d61f81b994a7cfb86dde284d40000000000000000000000000000000000000003c4574b83ad9bfb6d307b9d3a16ecd63100000000000000000000000000000000000000039c4ecfc0633752be071e1599285a12d70000000000000000000000000000000000000003d4f99ecebefe594406afbc1f113d514b0000000000000000000000000000000000000003991e7ffc12b1bd45bb8f77136b62b2f60000000000000000000000000000000000000003dff427c17e7d3719e33cab4c35e5d70e0000000000000000000000000000000000000003aad8798b459f036c68ef396de0729afc000000000000000000000000000000000000000374a4fcf89ebb189a33674cb138754ba2de0497cf65c3ef09)) (leaf (nat_lit 0x3c28715dcf1879b253aec663b1781154d0000000000000000000000000000000000000003b9ddd7b838ddc5804f3b8cae13f021dd00000000000000000000000000000000000000037e20d0418620464d2447b10e53200b1000000000000000000000000000000000000000039498b65cbf005e9b4d8a9d0c0bc5c9df0000000000000000000000000000000000000002fc9bbce616e350c4e604bcb657d99269000000000000000000000000000000000000000326d5eb55898aa22f145053e82451308e0000000000000000000000000000000000000002b84d423647af2de021384fa2d229f3c700000000000000000000000000000000000000023787b38474cdfef5b98d69f08093ee4a0000000000000000000000000000000000000001dcdc81993d50a778299f2d1888381c510000000000000000000000000000000000000003490c66291084e6f148c509c7e83558210000000000000000000000000000000000000003fffb41614e65193c2d2a495e9c11c78a00000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000033e53df953c054071aff97cfa7ffa27dd0000000000000000000000000000000000000002bf0a86025e1d1ed36e5b54c14ecd5a530000000000000000000000000000000000000002ade66e593992da45fb24167a5f450d940000000000000000000000000000000000000003e3366d3465b7c92ba21d42d9e0a0a67d0000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003af9b6899bb18c2342995e77299088d980000000000000000000000000000000000000003f954c47a124ccea90c362df983fc46a900000000000000000000000000000000000000038317f0f2714f09f38d2e805f5cabd82c00000000000000000000000000000000000000033e5a59e6d30029c8d0a9153c143b70a5000000000000000000000000000000000000000342331df97a2e12c89aaf344041e44ff97c3c1188e50e6b1e))) (leaf (nat_lit 0x2d585fca3b0dfac22e33f93bbb87ee7170000000000000000000000000000000000000002d758824bdaee7ace1a596185dbb45e3b0000000000000000000000000000000000000002d5bbf92746a26fe4f3922918e3ab7a0a00000000000000000000000000000000000000026fb4d09d98fc40063e048c6df0236c1f000000000000000000000000000000000000000255b5bd30125d6289ec80b5e507bcbac700000000000000000000000000000000000000028669f36e2e812f0ab65a4e15a669907900000000000000000000000000000000000000028afeb91dd23e882b7c249616ed9d9f470000000000000000000000000000000000000002788e1895033acda64b7587004500df0900000000000000000000000000000000000000029a002cc848b659680ef3bc8a2e4002d9000000000000000000000000000000000000000244bf52e14ed112f6ced8c89ccd4c50f40000000000000000000000000000000000000002317350d9061fdfd3aabfb6dda9709a6e000000000000000000000000000000000000000203a8ea283a8e97e4a441f7711650fabe00000000000000000000000000000000000000020b3deb45a7a2c1054d90012808b3506c000000000000000000000000000000000000000201d6c708b6d6b03628abb34f4769879500000000000000000000000000000000000000023f7c270e3518a2884e42755c493dedf20000000000000000000000000000000000000002d3576f34b7bf20a3eb3b5e6133c73ff90000000000000000000000000000000000000003a0fe6b864425de60085138bc35157736000000000000000000000000000000000000000388a40d87ffa3fe525a3b0d0096fe8e1c000000000000000000000000000000000000000367140774021599f0cc89556d2242c32e0000000000000000000000000000000000000002eedde5381bdfbd673e603de9fda130ef000000000000000000000000000000000000000311d89e3d6e31a38cc945bc46f2ce7573000000000000000000000000000000000000000355caa220db51cd7368bbb76ea695b43900000000000000000000000000000000000000037f6e1b1bfc6d503df8c64dc60759f26a0000000000000000000000000000000000000003a51aa49df1da81d620dab9373fdd683f0000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003d273132aa084afb4221baab92076ceb71a738b426458e733))) (node (node (leaf (nat_lit 0x35296bdcdc718a1aaf548178509a9f4af0000000000000000000000000000000000000002db7431b917d3f744b297b3af8adfaabc0000000000000000000000000000000000000002716d5427cbcf16385ff5fcf43f73c5810000000000000000000000000000000000000002606790864ef28d160b20193cbbba6e3800000000000000000000000000000000000000023d5d6fa4e7c0762b34d96ce2d841e62c0000000000000000000000000000000000000002623fb357651718760aef49aefde38b3f000000000000000000000000000000000000000265378c3cfd252609a799c28d3f16e0a8000000000000000000000000000000000000000274f139e677b7ffa5583d66a16c3e6315000000000000000000000000000000000000000287e96dbce93a7f73eaf6b82d765b70dc000000000000000000000000000000000000000224d10cf43cf7a56dea8267bef7e28d7c0000000000000000000000000000000000000002098c90128af9d7fab78dfe1481282ff80000000000000000000000000000000000000001d7ca097ee7c8397560242d257f40a9b20000000000000000000000000000000000000001d28afbbec4f27c2eb74a9d8ef17c634b0000000000000000000000000000000000000001db013f6a4221e40bc1294ef5b7a856170000000000000000000000000000000000000002278d62ac3b15e5010330a7063bf8a71600000000000000000000000000000000000000027fff0b0fca209ac7978efcf06b44351d00000000000000000000000000000000000000032e63b11f01f431b828758bde680a41c7000000000000000000000000000000000000000344d5e141e41350c6b0cacb76892a954800000000000000000000000000000000000000037868ef62927d6a55f82aa0d847fab76300000000000000000000000000000000000000035185b98f1ae3ee8b468222d4cb2d09d400000000000000000000000000000000000000035d339314653a0f87acf220a54606be9b000000000000000000000000000000000000000354d631dc6063185e4a3997e291218e640000000000000000000000000000000000000003a469de77c74e9a3d4f8109d755470c0b0000000000000000000000000000000000000003616c6a5e7057f5532b6949beff35ce8d00000000000000000000000000000000000000030d5338259c7372790ff9680aa4d2f71d0000000000000000000000000000000000000002be932fdf5efed6fa0de0b03bad17d4a30000000000000000000000000000000000000002c538cd79e1ba72faab73eb4301bf2d030000000000000000000000000000000000000002c7eb13093b42930fcd95a7c27df6e0c500000000000000000000000000000000000000029aba3160bb28896dc060a374e544d0af0000000000000000000000000000000000000002a7890478a66b3105ee5883cc008122320000000000000000000000000000000000000002b4087dc772b3c8dd49ab92f1ea5d65cb000000000000000000000000000000000000000291e344141429c425dde6d31b9cf5ef2eb8ab04fbe3a36348)) (leaf (nat_lit 0x273c9d2cf8d8cf52e960e178364d33b02000000000000000000000000000000000000000233101422ac1b9710cba93852ef524fce00000000000000000000000000000000000000021dbd2849746d1753b2f6c29129b2b9da0000000000000000000000000000000000000001b95a586366b2c942cffaf0d7d9f322140000000000000000000000000000000000000001aeadf339be3d12cbb3739d10bba2c9790000000000000000000000000000000000000001cc4050cbe1ac1881346b1b815de7d98c0000000000000000000000000000000000000001ef817d22b1d8abc2d44b871407b7e59b00000000000000000000000000000000000000019be52da177023a7913744a611f6b92220000000000000000000000000000000000000001456f9bb097cb5a9d410d40b16948c7220000000000000000000000000000000000000000fd80efb54a0b83af045a083ba3d2347a0000000000000000000000000000000000000000ce82bc865d17966cb6d781b5e25567a8000000000000000000000000000000000000000082b7fad13093df34123f402520e1c2af0000000000000000000000000000000000000000dfca80ec0197f95a49ef358d185f916400000000000000000000000000000000000000009ab18cfbee5325e20ab0c31103a4ff15000000000000000000000000000000000000000084a275515de6031be42f6d70eb2e4a960000000000000000000000000000000000000000df4bb37865a964cb646a11d394381f19000000000000000000000000000000000000000153ae03aa7b30690da7b0a5e06b40bc550000000000000000000000000000000000000001984da4e0781016f6335df54579cd065200000000000000000000000000000000000000019d8ab376f673706a7d6cd56aa15e97430000000000000000000000000000000000000001c7f16002a1a170aff39cda4bebc7347b0000000000000000000000000000000000000001c3f68543998f44ef0742baa96a83baa60000000000000000000000000000000000000001c78393e42e75ad162a95d856ef89f5390000000000000000000000000000000000000001e359a77a815596633b27db155aa6a7490000000000000000000000000000000000000002186a4c932ff53f409638526a00688cc40000000000000000000000000000000000000002f2fd78a445c98c679cf129080a3d177d000000000000000000000000000000000000000341ac01255bcfcd0c9470f2871438c9800000000000000000000000000000000000000002f3e23cb7c8b5038df63c740c5ed69b1b0000000000000000000000000000000000000002eed099f85465cd786e4cba03dd82c7fb000000000000000000000000000000000000000301e971311c01aac0c7c587a679991ee000000000000000000000000000000000000000031b1375dcaafc8933d32ab93df1a265db00000000000000000000000000000000000000030bdc23ced35db6dea032a3d031ce64c200000000000000000000000000000000000000033100d664b3e59da3d44f050c27d88b1356e27eb562eddf5d))) (leaf (nat_lit 0x3b0ff5a5cfea8678add20d1c7f44935360000000000000000000000000000000000000003b46c476d422c779cf757fa1e5a9678d40000000000000000000000000000000000000003fbbc654cbc5f6fdf0650c49fa84d7f830000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003fab1650440e7c52ff18cd9d5d662e6bd0000000000000000000000000000000000000003b074e228ea918ec6252e9e38229e470e000000000000000000000000000000000000000358d0928369a0a6f5dfd321318c07c4880000000000000000000000000000000000000002fe2230d127fca663eb5713dc2d512b8100000000000000000000000000000000000000024900764ff30d1ab04bfc40ba4e2481370000000000000000000000000000000000000001f401a13f5c54ff290de380d0d6f154180000000000000000000000000000000000000001c0fafb5723968ed7e295f5917278dabb0000000000000000000000000000000000000001cbc69a5a95acdf6e15835cfa5ca637750000000000000000000000000000000000000001db75c637c4f7333db379f9f4d4d8867b0000000000000000000000000000000000000001c0623268f917e9556facbe7a54c049de00000000000000000000000000000000000000020490a8883ebc4d90dfd9f00e98033ad600000000000000000000000000000000000000026a059886d07b31a556e1d813aec786e300000000000000000000000000000000000000023456c81dfb59827ad7dad7c97dbb128b00000000000000000000000000000000000000020feeda8c9d8da9a99268f2c5cd277a7f000000000000000000000000000000000000000234cf763f039cf208339933e65e540595000000000000000000000000000000000000000294d289cfc9e31d780423784f9ac655eb0000000000000000000000000000000000000002789f6c2c857adf767fc620278d722421000000000000000000000000000000000000000278fd28a0e64a232849810ee603959ccb000000000000000000000000000000000000000262c7ba953180e9538b5f268169637f600000000000000000000000000000000000000001d7d49010b56b46039831a9633b10466e000000000000000000000000000000000000000199d79773ac3644d5fb1e788255e221cd000000000000000000000000000000000000000128462025434a7d1bb22f14f4a0b5b20e000000000000000000000000000000000000000103838ecae459a407509b8cc686da9f2c00000000000000000000000000000000000000011177bb98ba765d527a981f0b42e39aa800000000000000000000000000000000000000010c0584e1c58f328fba12e6a86df59dac0000000000000000000000000000000000000000f991ad778abf1a72ecabd08bb484267300000000000000000000000000000000000000014c3cdc509a0665d933a596a7544360a90000000000000000000000000000000000000001563217f1e3f1b6d8d3d83435479520cbf519f86ee2385b72)))) (node (node (node (leaf (nat_lit 0x21081df5d3bfce30f77b08bfdd91046e900000000000000000000000000000000000000028abde03d9535e3eb82d4fec70a8d24cf0000000000000000000000000000000000000002c064518940693d4923ba1c247877196c000000000000000000000000000000000000000276cc34b535cdbe6252d77f5a2cf54a650000000000000000000000000000000000000002bbeb37753b0e29cf790a53176d3c006f0000000000000000000000000000000000000002de2df1e6d7c1d56588bba70a7d742c260000000000000000000000000000000000000002fd99c93a7dedba2609857cfe086521360000000000000000000000000000000000000002bfc6235ece52203196888fdf63bbd64c0000000000000000000000000000000000000002d49f6d3dfe8194b6e565fbef9e2b10db0000000000000000000000000000000000000002eec89f890fd8e28889dca77b7faa71980000000000000000000000000000000000000002fec0b7d01b28ed7d165d6cf1cce11c6100000000000000000000000000000000000000037b8b5bad9dcf8d88fcec3db33b4c214700000000000000000000000000000000000000038b44bfc6b1c2b8b78d1a7f2eeaaf9c290000000000000000000000000000000000000003618621adf5de3d83dacdd655bce0a6090000000000000000000000000000000000000003906a100245454045a32232d0d428c84f00000000000000000000000000000000000000037edddbbc453c4e5725b7cd31585e6b16000000000000000000000000000000000000000303abe9bfbb2429296b8b094f665df19c000000000000000000000000000000000000000333e46bdbfdfc72758849ea7559e4951a0000000000000000000000000000000000000002ff01ea76f5ebe2cd9f3c86d82fa171cf00000000000000000000000000000000000000031d07f537fa535b8601ce8248444644330000000000000000000000000000000000000002e85c97a2b191a6ede59805db1a1597480000000000000000000000000000000000000002dc0ffb0267e4314a421180a9260a87d60000000000000000000000000000000000000002c5f8cee676653b736053fd788300b63a00000000000000000000000000000000000000024ac30342fe3d882c0777f32502936f5d0000000000000000000000000000000000000001637919bce17175e12dd6249951e38f3d0000000000000000000000000000000000000000e3a2d08c3ae103a7ca8da5cb1999f6f00000000000000000000000000000000000000000c5bcf5a7530061bc3c5abd1a1f4ecd0300000000000000000000000000000000000000010c0687d5dd3a8fbb5ba951ec1f12e1490000000000000000000000000000000000000001179d136e7d83ee82eba7cb6158f871d50000000000000000000000000000000000000000f4988d7cbd6a29e7814fa2168f7aecda0000000000000000000000000000000000000000f17566f79d5280ce75c841fbe0ba17bf00000000000000000000000000000000000000005c41d82572fc68cadb3e77eddc960806935172286182d787)) (leaf (nat_lit 0x973ce8c0002075ed00000000000000000000000000000000000000000000000000000000042358d000034378b00000000000000000000000000000000000000000000000000000000219c6800001ab8b4000000000000000000000000000000000000000000000000000000001dd045000020f41a000000000000000000000000000000000000000000000000000000001c756b00002c0e70000000000000000000000000000000000000000000000000000000001960ae00003b17be00000000000000000000000000000000000000000000000000000000194194000021a32f0000000000000000000000000000000000000000000000000000000013f3e2000013ef28000000000000000000000000000000000000000000000000000000001070090000133bf40000000000000000000000000000000000000000000000000000000011927900001a0ae9000000000000000000000000000000000000000000000000000000000f173b00001d798f000000000000000000000000000000000000000000000000000000000cc8da0000125552000000000000000000000000000000000000000000000000000000000e333700000f9bdf000000000000000000000000000000000000000000000000000000000efd50000015a653000000000000000000000000000000000000000000000000000000000e3f3000001adca4000000000000000000000000000000000000000000000000000000001137510000182353000000000000000000000000000000000000000000000000000000001361230000141ee90000000000000000000000000000000000000000000000000000000018bf6400001381210000000000000000000000000000000000000000000000000000000028b78c000029e5cd000000000000000000000000000000000000000000000000000000002f0a2c000047321a000000000000000000000000000000000000000000000000000000003948c600002dfe36000000000000000000000000000000000000000000000000000000009a3910000128e57300000000000000000000000000000000000000005b8aa4c7f2c1aad8f46e42630f537446000000000000000000000000000000000000000116eeb9124e67de682c672b92f23b3d9d00000000000000000000000000000000000000025c819c614b38d738cb142bbf684f4ddb00000000000000000000000000000000000000031cb1d25d0093fdbceca93bb9d265556b00000000000000000000000000000000000000034ce3fad089bf1b85261d3fd7db34f8040000000000000000000000000000000000000003a214c8856eb1b6edda0516c4f9ef97420000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003e5ee919961e335fa8a8f01f6069a5cb00000000000000000000000000000000000000003a4d275f82746a77c22eaed7ce79a1a060000000000000000000000000000000000000003c75e05318749de77998111b0226da85d3188ebe1e0cd539c))) (leaf (nat_lit 0x3fd81cda38dc65151696469c969f4a6df0000000000000000000000000000000000000003db90ad522853d889969183d5d5d6a69d0000000000000000000000000000000000000003c3c82de898fb7e723107dc2b1a678dd7000000000000000000000000000000000000000361fa363424a9c950021cfc29676afee40000000000000000000000000000000000000002ff9673d54295c3768d5e86936b00e01e00000000000000000000000000000000000000035dedb826d225cf550315e62441c4a244000000000000000000000000000000000000000363aed4f2ada39ebb3e3a4602641d7be3000000000000000000000000000000000000000314233d03676e2803bdc99d18700c7901000000000000000000000000000000000000000353a2a15943536b58c603db306a8731cc0000000000000000000000000000000000000003854dc97a24bca8ac6c64ed0bc2ec59250000000000000000000000000000000000000002ff2caf87490bcf7f54ff25b4b234167700000000000000000000000000000000000000032762ea69d8f8ddc16f5f5d17263a6b3b000000000000000000000000000000000000000323e16ef8b1813740560e2effe4dce60100000000000000000000000000000000000000032a3ae3712d2ee4a0095bdc91eb4a4d0a00000000000000000000000000000000000000036593c5e1b4eaaed682c6dc331adf40a300000000000000000000000000000000000000035b11fce7b05cd462a8ab8a6d0dc821bb0000000000000000000000000000000000000002e7c3262dbf336d718f8ea661fba0497500000000000000000000000000000000000000033a534d5d3548e0c2647d652d48337a4100000000000000000000000000000000000000032b630413b4d9b1330cd23c67bfe447520000000000000000000000000000000000000002dfc7366da4beead31c80a002c16b0cff0000000000000000000000000000000000000002e1e9019356a1e1c9d3595b4c2fae58bc00000000000000000000000000000000000000031246dba059a0a3712e5070de2ca2f7d7000000000000000000000000000000000000000341c9ffa43f83d3160dbabe68c0fa97750000000000000000000000000000000000000002e02851ebaa4875025a0424c0247b913800000000000000000000000000000000000000026c42ca27c0e3cf948b496340fde6540100000000000000000000000000000000000000026e113cc5cf26cf63da4e48655b2f8573000000000000000000000000000000000000000299ab6d23d1a0759b2c6b986a0536686e0000000000000000000000000000000000000002bc44da75f7f4c61594d194be61bc62880000000000000000000000000000000000000002ccf73427fd1e5b8364bbfcfc75f8b584000000000000000000000000000000000000000289eba009effe7efd808810fead5e51f70000000000000000000000000000000000000002a5f88b967220b85e07afb0bd14029e9a00000000000000000000000000000000000000026e8d8d2e82775858e82bd1eb1e8fe669cfc0659b6017cfb1))) (node (node (leaf (nat_lit 0x26049da96eef6814869393275783983890000000000000000000000000000000000000001b3a46fef65b18472f8b9ea2bcf555cfc000000000000000000000000000000000000000191aad63be8c822be42d222b2c36af8b10000000000000000000000000000000000000001f55badfba289f03a75de66eee996c1830000000000000000000000000000000000000001dadaa381ddfd3ebddb74ecbc2a30bdb300000000000000000000000000000000000000015bc23562a51a98e23a634f67ceec8c2200000000000000000000000000000000000000010666dc79919ea0a61ece198a8d202551000000000000000000000000000000000000000072241f04528d316d20db0bb86c51fae40000000000000000000000000000000000000000000000000000000273ccce000276515600000000000000000000000000000000000000000c543784d247f80a252a74fdba2b358000000000000000000000000000000000000000000711e33e9bec385f05803c079ac2de7100000000000000000000000000000000000000000a7af1017819ed7e7eecc9ed5aa4a0340000000000000000000000000000000000000000000000000000000c56c7be000640a1a600000000000000000000000000000000000000001c1ec4c9b6c7f9096e5732c579c918fc000000000000000000000000000000000000000000000000000000016ad4df0001a879ea00000000000000000000000000000000000000000000000000000000ed16ab00010676a800000000000000000000000000000000000000000000000000000000afdd070000d4e88600000000000000000000000000000000000000000a421e08263c484e351b06e6fb1f9b9600000000000000000000000000000000000000000000000000000000763ce900006e84df0000000000000000000000000000000000000000000000000000000035a6a1000036d0cf0000000000000000000000000000000000000000000000000000000026f1df00001f1658000000000000000000000000000000000000000000000000000000001e676f000016459b000000000000000000000000000000000000000000000000000000001691d100000f8c99000000000000000000000000000000000000000000000000000000000fcc4900000cfbe8000000000000000000000000000000000000000000000000000000000b379000000a331f000000000000000000000000000000000000000000000000000000000951820000093d07000000000000000000000000000000000000000000000000000000000913c000000884c40000000000000000000000000000000000000000000000000000000008cdc7000007c91c00000000000000000000000000000000000000000000000000000000078164000006ec5d000000000000000000000000000000000000000000000000000000000717be000006bd89000000000000000000000000000000000000000000000000000000000674910000066ff5000000000000000000000000000000000000000000000000000000000656b500000679dd6df7df54df624bc6)) (leaf (nat_lit 0x640fb00000691fc00000000000000000000000000000000000000000000000000000000056e2d000005d1ed00000000000000000000000000000000000000000000000000000000056cae000005e55a0000000000000000000000000000000000000000000000000000000005dea400000683440000000000000000000000000000000000000000000000000000000005c61800000693880000000000000000000000000000000000000000000000000000000005e19f000006e3390000000000000000000000000000000000000000000000000000000005d8810000071e1b0000000000000000000000000000000000000000000000000000000005c08c0000074518000000000000000000000000000000000000000000000000000000000614ee000007d7ba0000000000000000000000000000000000000000000000000000000006b77c00000917e6000000000000000000000000000000000000000000000000000000000681b80000090a1f0000000000000000000000000000000000000000000000000000000007305100000a9d660000000000000000000000000000000000000000000000000000000007d58a00000bbc2300000000000000000000000000000000000000000000000000000000074b0200000b19620000000000000000000000000000000000000000000000000000000007882f00000c3a180000000000000000000000000000000000000000000000000000000007b00d00000d616700000000000000000000000000000000000000000000000000000000076f5100000cccd10000000000000000000000000000000000000000000000000000000007ae3800000ca98200000000000000000000000000000000000000000000000000000000076bab00000b9fe60000000000000000000000000000000000000000000000000000000007048b00000a907d00000000000000000000000000000000000000000000000000000000068e7c000009479c0000000000000000000000000000000000000000000000000000000005fe7400000852b2000000000000000000000000000000000000000000000000000000000562170000077ce500000000000000000000000000000000000000000000000000000000051531000006d7cf0000000000000000000000000000000000000000000000000000000004aca50000060f1b00000000000000000000000000000000000000000000000000000000045f47000005765d00000000000000000000000000000000000000000000000000000000042a04000005196c0000000000000000000000000000000000000000000000000000000003e832000004b9cb0000000000000000000000000000000000000000000000000000000003a07100000456d800000000000000000000000000000000000000000000000000000000035a2f000003f3e400000000000000000000000000000000000000000000000000000000032831000003a82000000000000000000000000000000000000000000000000000000000030d5c00000380ac0c2f590e5eacc7db))) (leaf (nat_lit 0x2eedf0000035cd10000000000000000000000000000000000000000000000000000000002ce7500000331520000000000000000000000000000000000000000000000000000000002b4280000030ef000000000000000000000000000000000000000000000000000000000028e72000002e2a70000000000000000000000000000000000000000000000000000000002736b000002c5fd00000000000000000000000000000000000000000000000000000000026334000002b2a1000000000000000000000000000000000000000000000000000000000254eb000002a1570000000000000000000000000000000000000000000000000000000002412b0000028cd0000000000000000000000000000000000000000000000000000000000235f100000280510000000000000000000000000000000000000000000000000000000002394c000002852f00000000000000000000000000000000000000000000000000000000023c660000028846000000000000000000000000000000000000000000000000000000000235a000000284c20000000000000000000000000000000000000000000000000000000002254b00000275c500000000000000000000000000000000000000000000000000000000021786000002650d000000000000000000000000000000000000000000000000000000000213d10000025c3a0000000000000000000000000000000000000000000000000000000002193e0000025dbd000000000000000000000000000000000000000000000000000000000217a600000259b9000000000000000000000000000000000000000000000000000000000212b200000252bd00000000000000000000000000000000000000000000000000000000020c4b0000024868000000000000000000000000000000000000000000000000000000000207aa00000242a70000000000000000000000000000000000000000000000000000000001f85600000231e00000000000000000000000000000000000000000000000000000000001eecd000002281b0000000000000000000000000000000000000000000000000000000001e2040000021ab20000000000000000000000000000000000000000000000000000000001d6590000020c990000000000000000000000000000000000000000000000000000000001cb2400000200ca0000000000000000000000000000000000000000000000000000000001bf90000001f50d0000000000000000000000000000000000000000000000000000000001b595000001e7f60000000000000000000000000000000000000000000000000000000001aa62000001d92f00000000000000000000000000000000000000000000000000000000019e35000001ca69000000000000000000000000000000000000000000000000000000000191aa000001bd0a00000000000000000000000000000000000000000000000000000000018870000001b27f000000000000000000000000000000000000000000000000000000000181e3000001a954aa66d2c7ddf743f0)))))

noncomputable def mp0 : LeafTree := mc0

/-- The mirrored complement, leaf against leaf: digit `2^5 - 1 - r` of leaf `t` is `ceiling - h_(t 2^5 + r)`. -/
noncomputable def mirrorTree : LeafTree := mp0

noncomputable def kc0 : LeafTree := node (node (node (node (node (node (leaf (nat_lit 0x10ae9c000012c8373ff7ce65e9c2edfae7ea3e8618fabb482000000000000000000000000ff2e4400011f102fff83d5e37372eeedfb8eb769ef4be916000000000000000000000000f3f4700001124ae7ff8a6857c734fd5b8ed4ec71d8cd11ab000000000000000000000000e923d00001060f27ff9091eb55420ae09ce9537941c0b6ea000000000000000000000000deea080000fa848bff963dd59e181754425e738016470593000000000000000000000000d51c5c0000ef6c97ff9b9561586c231902cb3886906e38bc000000000000000000000000cb8f8c0000e4a213ffa0bc989fa02e6ff27db78ccc6272e5000000000000000000000000c23be00000da1cb7ffa5b70b8b263961ea38e092cfb9b7ab000000000000000000000000b937340000cfe977ffaa799ecb9c43e0484b5f9897a7e13c000000000000000000000000b05f700000c5e833ffaf0d9831734dfefc4d279e2ecbd880000000000000000000000000a77a400000bbd377ffb39a1e78ca58118f3ec7a3c17ac3820000000000000000000000009e88a80000b1b25fffb819c8f9c26209135a4ea945f81edb00000000000000000000000095b2280000a79f57ffbc8948a2c76be6592c01aec1031faf0000000000000000000000008d1cfc00009dc843ffc0d129b7f17570c92413b410ad5b1800000000000000000000000084bee4000094340fffc4fab7951d7eb30e82c2b9359a9d780000000000000000000000007c6fa000008ac327ffc90f9bac5f87bf74fe83be3868c3ea000000000000000000000000740aa80000814c33ffcd27cd0b8f90c8e2e9f3c3342c42d60000000000000000000000006bac10000077e54fffd13673c43299b629b1c1c81ca6260600000000000000000000000063614800006e9a5bffd52fb0e5e4a26fc8410fcce639c8a20000000000000000000000005b301c00006578bbffd91706dfdbaaf814e809d18f53e59300000000000000000000000053117400005c6e1fffdcf3858d88b3649a75cfd62712a1850000000000000000000000004b301c000053a69fffe09e931d27bb67d9843eda86e6f5dd0000000000000000000000004374e800004b0633ffe426726c37c32159cae5dec023e5e10000000000000000000000003becd80000429b6bffe7874815a2ca87baa3f9e2cd19a95d00000000000000000000000034937400003a6907ffeac8a10fe7d1a64c16f4e6b13f2ce50000000000000000000000002d66e400003265dfffede5fb893ed8797759d1ea6e08498f0000000000000000000000002668a400002a91abfff0da4dd632def807eaa3edff59eb100000000000000000000000001f9250000022f1d3fff3b13b2332e530c2e605f1677abebb00000000000000000000000018e8c800001b8d17fff668de3a0aeb1e111869f4a299378c000000000000000000000000126ff40000146373fff8fd4e2a25f0bb973ee4f7b0a09a030000000000000000000000000c294c00000d6f4bfffb6b9eaf62f608f967b8fa949d869400000000000000000000000006078c000006a54ffffdbf350ccdfb1b74d5f7fd58290c40489e4c815d41c005)) (leaf (nat_lit 0x3f2b4bc000524c5bffd0f8846f03e55ab28663c3cf5328109000000000000000000000003d9b0d000050a7dcffd274e98d6df8acc4780e45a9e5f5c76000000000000000000000003c3f81c0004f3361bfd3cd9174082bb45ae20e175dc443298000000000000000000000003ae45640004dba0b3fd5240687342eb75104c0190f183743100000000000000000000000396cad40004c193a3fd685a9f4d6b1d273a04dfacd010be890000000000000000000000037fb2740004a74583fd7dacc666964d885f6c99c827cd63a5000000000000000000000003682bf800048bb89ffd9360f9c1da7eae1bef3be3de374dc200000000000000000000000350c9f400046f4033fda92cdac3a3b061eba801000efbb64500000000000000000000000339c7c40004522bd3fdbef8cd8002e251762c5f1c7cbfbaa200000000000000000000000321740c000432ccebfdd5d71a392316a5034b0e3a3e6d8a4a00000000000000000000000306961c00040e6d53fdee2015d2084e6b047f525a10d56637000000000000000000000002ec8f3c0003ea44d7fe05da48549b84f307f3677932839788000000000000000000000002cfcdf80003bfcf3ffe1fef01c4b3c0edb1b1a59b6d84a5c6000000000000000000000002b077d0000390deb3fe3bf3f0d1d000c703da93bf8c8c3cb1000000000000000000000002934bc8000364792bfe54c49650d23a5bc74c4de0a9e6b19b000000000000000000000002752b0c00033390cbfe6dd6d8150175665bc7460309a04b42000000000000000000000002566ad80002fe0b2ffe87ddf157f3b2f1bcae6226f7a2054000000000000000000000000238ad940002cad7ebfea05d0d1f5decf1d7e67a48dfb6e25000000000000000000000000219f4b400029831e3feb92daf847b26ac7597756a200570cb000000000000000000000001fc4608000269b24bfed0e831fc625cf0c5b94b88eca6b598000000000000000000000001e033dc00023f7057fee739f04c698fc4ec2039a5ad6b5278000000000000000000000001c5f9ec00021a51e7fefb878cd2dabd8188a9c4bf4f0fb339000000000000000000000001ae001c0001f9071fff0de2087d05e6f5a81b89d69bfa5c250000000000000000000000019877c00001db138bff1df8205d2d0b9fe785e8eb65c859f50000000000000000000000018422fc0001bfb44fff2ceeb3a5cc2d8c513835fe8bad1b720000000000000000000000017170680001a777e3ff3a6b151eed4c05a40a580fb3cae0420000000000000000000000015ff34c0001919e6fff466f53915266f97472a51ec6c308fd0000000000000000000000014f4b3c00017d38bfff517c98f8807fabd53ede2c8b754aec0000000000000000000000013faa7400016a5193ff5bbff0e902968c23daa539452f90550000000000000000000000013128b0000158f633ff651f4a7d31ab5cd1bee144cf3e210b00000000000000000000000123bff400014926a3ff6dad82a6ccbe3ea432114f36f12d84000000000000000000000001171f3000013a8623ff7587a54d42cf7cdca99258ac216977e6d5c63adc8c3c1a))) (leaf (nat_lit 0x32397a46dc2a4086eb6e1c4b5559e17c91b4cd6c15dde48fa57553582c2d371f0500000028b852dc806e6681c9d1223a596879ca5c9ac9a622800db034183120621a0dc5a300000021e9c11cc2d7a06ffdf3fcdf10ef3af13de9e39f35c4720182d91b15c2b1a41fb00000001ba315c3d3347fe504edeb43c500ff459ddde604b23a714f8024777b947fa5e86d00000013cda70be4aa58241b1cab698f494d3f6e3e7d14f2600944c0fb27285a566bdf040000000c623c7ddd32632923b49c5e91e5aa8afe5aa09512880603e273c92b5af81a2fe700000006f333a8529df8c59acf3de4ef391daa0addca87b1ce99c3757bc3d7f6d34b21de00000002d998366c577e4302572526f476907877b46b985326ea70a93a121ea64b96b49b000000011107ba5b0d497d4dd51511f7ea8559e5e5cbf72bfaf3ad7b7261df70ac9a1713000000011107ba5b0d497d4405e6e9dc2fbefe1a622a450f9bf1fcca91dd4d9102410db100000000dfb6dc47c4299d1b716690d51d28c07094fedcf571c18c9aedecf58fa0f8613c00000000c36f4f4d5478bb9f5b7f2866a98b6b4e753db887814d5defeb33133c47be43110000000099838b47741105a55fee251af16e4d481d9f12264e5eac577744af17e8d6c1190000000099838b477411057404d1597852b429cb6eeb1ebb11ca30dfdbce92f54dfafc0d000000002908782098f1214e4bc9e4139e0e96c7fd636000a37f5cefa0ed1a56126a3e42000000002908782098f12148a07769a7c18150366804bfa58b0b2c40216e432c8f5fc6d1000000002908782098f12144ec1d734c7b2dc36a85a76e9b234c6921d00a74939f9eb240000000002908782098f121422ca9d7c47bf430d81aeea34a6a4e37c83154efb2dc6c06ea000000000000000000000009585c880009faf53ff85239e53597aa42ce533af759f3365a0000000000000000000000077f68e4000840e1c3f9d50b7c6904bee52b3ad4f449ebfb04000000000000000000000006a8ce600007659e87fa89481a645722b2b59663f59ccde63f0000000000000000000000060d06e40006e94527fb1b406b27e0089414a333c54089f2b00000000000000000000000059369280006902ebbfb811391bdbc74c55610a7db63c5ed820000000000000000000000053921e4000651fc57fbcf50fd4a9d672a48ff8d879ef283ba000000000000000000000004f9f0c000061e0cb7fc0a27d73c1ffa3d8512f4e21eb4e4a0000000000000000000000004cd12800005f5403bfc37a59a983865c630cf7021317d1efa000000000000000000000004a7cc780005d04c1ffc5eda707b50c19b83beec56914f67f9000000000000000000000004837d780005ae390ffc8362b07a281745128f768872049ef000000000000000000000000460465c00058f149ffca44a794089631e0b40bdb4000647a00000000000000000000000044240cc000573632bfcc162cf7500a59e4a3856d9e8ff9fc000000000000000000000000425e1d40005586d07fcddc2d884afe59caab160fdf34b1eaa0000000000000000000000040c0f9000053ead33fcf72ce395201eec65a5381e39675654850d3ff45bd6b82f))) (node (node (leaf (nat_lit 0x1bd3f6f840666872ac0bca8c5b85aea09a7123031ad40004ddc988e7a4024890917000001ad49684d782f6de57b30568ad3ced0c344de5b5583425e8673c1325accf11e42350000019ddb25982f8e1e8354edbf961fddcbdccd764d8387c3cb8124b3d161b0556c7d390000018ecc04e08d2a30898c3fe96e835cddc2b9c52c47d359bbccbd5359aad269b66b4200000181441c07bc9789644c4b94e7f67d5a42544621a6c2ae21091c18ebfe353b28de520000017545c238678d32567227ded2521b9d6c28e4981da3afd1efb0ae2ea38a76f4a24500000167ce0b57cc449b191e2d93a3afca01d41d3e4295d67ac78dc95b170cd89b2c18f60000015a3f5004018e0c9e3146383a67c365f60799c749d7fee03ae73285242190fe56f80000014deec30ff3f053fe225f2626c6a1d198a21e4e20913f7acfc423fe618df60b855b00000140a0388a8ee30650bf5746092bbfa60898da73b5eb52574a5e57ed575cce9e28d9000001328b0164a65013ae0db5e7dbdf432d87b5f1860ae5ac5b5e0da81dc9ce2af44e2d000001268e4ea6892be47010702a382ccd007e4a8732f710f13ac7d7e64a1b530529a42300000119f0c2fce1c800f90ac0fcf0d7a1de23f85b0fb1141dcfc9e35f6abbd5429d3c560000010d613d40ff01fc1c0976a6bb72f30351e130ec79e0899d33660e0cbb704d73505600000100b851b33a4d4089895ed3938f9dc94c4f64471a1950055c558cdf39155042ea03000000f322029bb37995ce2f61c1c53176acbba0b0616e4cac80c74505a21f1ec802d3d4000000e5b5baa814b8227ca4ccce32af5ed141f17aa75f01802efae7736a16c36017cb3e000000da16ae0f5dbb54c6de9adc95aa1ae752b26729b02301fe3db7844b9252796495bf000000cd2d60d9e8e63143d516013a0db9bef9179881936fd36221b4ff0e19b361c8df33000000c07fd4c99a12ca7f08ef7999ff54aaa2621b0b3e8e7a2eca8d7dc32d5df93c0e30000000b500b7efe37fced3bc8927b8e6d13b8fe30a00608fd77a0210cfe7beef0cc92b70000000a97913e99625474c9547562f1e83f582675931f2eb8dd8d32f85ae9ab667e94f5c0000009d2ff87b14bec4bed09a0692625fbc2ea1621b9346d572e29fb2c8099737c13bf30000009028d07c83c0b572786f7102d87df0aaef64345f100b4801d38bf8e6c9f30e7f5100000084a82f34d517939e6f127e30a12ee8cf34d9c6fac444ade91b02099b5d80b214c20000007af7240c361404601cef00c3ed07c39a49b4ce46390a9dfd1f92184dcd7e3bfb4f000000713edf191ed769228d8f4f3540f66f9d99d79f1452a0a209995dce47d4aa03d4c500000066d831648f90e74c20e77953baf8db92f9bf5c75eb51edbcd524bccb64af96a38b0000005be71dfab7b11433ca9e3d6d9f575eebf827c0fe8bcf88a65e465335a25b868e7500000050b3412a17bc9ac5bd154db87e78f3cb5fdac823c998551c272f1988d8bfcbf0fa000000468b92a9effca0c9c71c2d725fe5a1a2d9d7be4ce6ee42fd10fb500e337e2915130000003bf3b07b96341de84f06882202527b95c32866b031565bcdbb092e019e34ec04fc2344b9addb213444)) (leaf (nat_lit 0x231f281f6ccbdf2dd4dc9473236524784e3d89c9dfcaef4bade7cf61f3d3fd50fdc00000231f281f6ccbdf2dd283c4ba4b383aaac9df5dc44b8d6e304ba0d9020f0063e16f200000231f281f6ccbdf2dd27605906f9be1e5fbcaad56da3b26773b6d8b9a85f4fb8fdb600000231f218bb609b3c87331f1c59df5dcf9c3c563702e553f65606b0d9a97f91c156ec00000231f281f6ccbdf2dd26af824b73c906a40a47a923fbf168b2ffd6ffd0e66e8f6a2f00000231f281f6ccbdf2dd2663c3d2612eb84fa5ef79b5132084ee4add4e2b6989cbaf1c00000231f281f6ccbdf2dd261c9f3341c75bc7f432db9d4f05207e5486b6f5f0801ecd7300000231f281f6ccbdf2dd25d3ca82f6e7d7b9bf72d220f998e0a4b9b7d71bb18c26211100000231f281f6ccbdf2dd259f02827d6d6aeb46f9c7edd7dd16841bcf7ca2fbfe6354eb00000231f281f6ccbdf2dd2577efada6015169ad298766cc9eef7a4f72ba942af0af259600000231f281f6ccbdf2dd254c4139e745de64aed430b793d8cb4154cb9502e1fab53a0f00000231f281f6ccbdf2dd252acab043b606f92df22570aacf1f393b1a78c6b628207b5800000231f281f6ccbdf2dd2512c35f00d012bcd4db2a8bb190cb83151ada77c31add6b1f00000231f281f6ccbdf2dd24f534584a571592bb881a71b5c2d000863c99045b92c1e2be00000231f281f6ccbdf2dd24d5baebb3c2e89c710575d064d5498e6585924829be546d3a00000231f281f6ccbdf2dd24b8abaa632731e7dccdb222a45f50a3b9f7c60af89432130a00000231f281f6ccbdf2dd248ff51dd91a39ec72bddc56b683bcdf0f9bc1b958ee05fe6800000231f281f6ccbdf2dd2461e342bc0363b49583c5a54c47908c69163e1d06ed039f6a00000231f281f6ccbdf2dd241f489c15c6521fe0a56e288f8e455a3e24e0240a603eac7700000231f281f6ccbdf2dd239d1acc5ce17be6b1a77313307050f8e9878fcbd44adc5f3d00000231f281f6ccbdf2dd2302c9b3ea02d03038cd3e0fa07c911d7a3fc67f0f85a875b500000231f281f6ccbdf2dd223eb99e53326ee8ba740b9a87eb6b917892a683a6c179c3e800000231f281f6ccbdf2dd1ff5421e1da0afff3a790fa0974a653ba819a360ff528ede5c00000230845763acf2ec31bc43df252dca81cf94d0fe3da22686eb5f17581294ccb0440c0000022c289c7f63b94cb81bb3f1f04f41ada188a81601d895fb051590f7f0d281ba0f1300000222b6960dde8c695b38abeadb16c2e3c1895cca2918ff2dcd3b6fab91c3357478f10000021643cec46a8a1964451e8af0c409e42686f8f7b64657e7a2c712371adefa12c15000000209103ed928631cf630a9d0c20c609ad44f4a1aa96f25329caa6f801362cfd93d72000001fa87ebb712a8561a7963bfe789858b255356c8281ca55d6c31ffc14cc3a876de9e000001ea87ebb712a8561a798477f0c72e14d5adfa97c136c5c7ebe4281e1b888384644d000001daf03170ad20c9428f78971e712dcbfe26c9fb0797161a29060dc79f90d30b506d000001cc5ce798cc83aea49f086dce7289b726e711aafeecfb52ef5a9a82a218998900c7c17c33675a6bb059))) (leaf (nat_lit 0x32862f591a9ba4c8f2f606b302d8ff74596162303a6f9939fee521d71d61b32ee3400000326929e3070e3effe0cf431d6abcb4644715b9f438e6a1649bb925f184fee60833e00000322f097be2096d028e1278a0b9ee88dbe94448266489cf625ee64b991e4b53a696a0000031e2fc744ba5bdec3dcb8576fe24266d23548e44e851976bd961a32a294059b75160000031a8774c5d8d04d3fef80ee41dad1732f1d94df165f2e11aed6a66488ad3da3882e00000316003aebcdc6e93b7391d188a869f33f4f22eb7a4c18fb125999ff1b57314b184d0000031094d7484f85ac4b254c46105a88782a130fa615f1025830b119d2476ed4c16d7c000003098e06309ef7971cea0fcceb423a77823440106c6009c8dd7eb13c5e364fd4be8500000302b02ba9d8e586a7fb1bebb18c01c20ef674cc823a284957d1b60ece0c4575fd0d000002fb0b1163bbd9e8526b950312734435e004df03730ac138cced51d6e7cf00d71102000002f2626f414f87c83767f894dfc42c83ac205e039abc5a5375a72b666166241a9429000002e99b1b46a4647b33999fd32d5cb1652c62136226ec2b93cbec68a84a0e39ccf8b8000002dea5d63b3817de09fc9526fb91094604cd475a1250eb439e3415989d30eb760bc7000002d2b5daf9dad4edba333ea93c807c69b3de21c140d6128c917066ea5f770123b09b000002c68a76580e915f921778042c26ed959df00a5254866287064f8665ca087cab6f42000002b930bfe41c61707d1579ec66042788057ef2b1fa82f0a6fd5116975f5b6bf44486000002ab7ecd468646d53c2e56eab4323a993b5707fd8f99864362ccf46b2e3173c29e840000029f7c0eab41dd05ccdb0958449d0be53f4d7cd7f745f014af85061e5bd35440b79c00000292cda0369825a723f98a531e41511bf2a7bd92822ff31996ec8ee2651546b4d924000002870d3415dee4f60a3197d31567203dc5fd68a3f7cb34521e36c774d1b841dca2f30000027ab7cfee5343f595665a4b071e7ac8224be57d3b54aea1b46895109eb4d505a44a0000026f2e6c69fcfde1a7666f491d201d551933c5853ac7c2b1b8b69a19a9705b48e6f900000263d9ffd1a3c3073fa84731224b64b2208b0b0c49345a10b27d5b120105406d62b700000258c9bd1c77081cbb3ad9a253669b4fd0a9677b4fa2686be6f06f7b1a01b92a466a0000024fa71de56da1a149ef7f1cd0a5efe2015e835ea494ebfebae2b8912b260ec5629b0000024a245b7d99f35bfe7e5e73d7c3fec6ce3c025509bc4f2d27975abbddfe3047b96100000246a1436ce2abd2ab3596e05d7d5d1657176f815df085e0f600eb4628c8e99815cb00000243863be4df02699b1e57ef27ee2cb0fd04960e4be3055012815f8c3e88c01287110000023f59a46a4b35f286da53e28f6e908e0eab0ba977fac53ee59b48425ad6f03cb9260000023afaea24861766600d70985dedf4322407f3e939985572b4e570829a4a9e331e0100000237295ef340ff2e83b1a856d552dcb768eabab516cff3eafd87dec57aa5261ddccd000002336148698c4f28adbb2c18136251ec3440bdd3c7cfb8d31dc2e18bfa1355f000115fb3ad20d9b62c6e)))) (node (node (node (leaf (nat_lit 0x3071141b8a9065b3e06a6ab48161fb70185dccc4b6c491e10af77f7ed7e6d1569a300000303268b4cdca24d2379d8ce2123cbb886cc814838a3a248a62b0cc9ca71f4ef105a000003011220267fbc98bc4dac8ab4f64d4759ebd540136799be26d2777d867aeb24ff62000002fdd5ac445d6cd00e31caeeccc09293fc089397a0c8c12096dc0ed3684c93e57f33000002fa0a464ee9ad7127b47df4e0fcdcb6ed1774c862fe8a98fc2f331e3e4865aa1222000002f64201e8b452e19f98fdf89c4164bbe9b754cbf361b032f0f1e259da9422b66cc6000002f38c4e41626a1c8f22b4ff9f94de45a32f25f468813569fe9498c7e1a5e0cd14f3000002f30c88266f71c91ddc11a82a566b60eb639e7a4f5fbbb5ebb2120e673aaad76d49000002f3e2e12f1d85ccdfec0873bd92c636e66c060ca20ca2681f5ef9af777e8c1250d8000002f6831517a011066504263e60ccf27671da2c6aac1d3666bb0a31ca9efb93e18373000002f9e8b50422c45c066d09f422afef9c551c08b6c61af09fc82831d2cc9ace2c4267000002fe3dee59df06d7be95cab0add84438e50bb2eb9e77bb65ac1f6f77ec842d82921100000300e0a931fd0f4be3bc66d104d0dd5bccdf9c02187dc9a8d2e40ce4a72f6867d5580000030309ccd8ba182ff5a39c603ef49f8dcace1e40fde7bcfd1371f2b8d7681484809800000306be60b32d30c00a3326bec951c9a71c9a8a07a71b6b080124a671439baf71272900000309a543fdd45bd5252dfa7902a03e2c74e4b0048e0b0dd3c136a3711e31d6558c0e0000030a433b98539f2778fdbfd1d8d3988d681d06e1988c5cef80208dcc132a62321e9f0000030b9c0537be2c3bbb93c2543d947f616e1b70459cd8d9ba88111140f159af24d91b0000030c84610065ab6453e21010478f94ab2a9b567a7fe9a51bec16bc7edeabe7d2821b0000030d08a6cb16414075820f4ecbb8d39bd5307fa87e832ac15f0676406eb2b86623d40000030d10dda25a2023e3faf70caff51f53ad1044cd1844b50e8314116496984fef589a0000030cdb1e6c79afcc186c6c5a3a3f748c1771870edd1c941f6e170dbeb4249d6c309b0000030c513a9c6f98a888a163a90949a5bd9d4f63ad54a02a8b7b03892237cd4e3d031c0000030c99657469bd0c306fa3582db856a967531342802c96671f5c4a01054a96ae63ac0000030ee48b5268f4fac964c9c6e87d186cca8560c995899ca75a127a437b85f04a51de000003110dfd570063c6f23ce8e1b66c5fc0799d473b9ee6648569ec469356b188ccdc6f00000314507f519149aaad4b76b26e0079373b2ab505a8a8db46587b1d23484921d265c60000031822288cf0e9f21a4cf38d4222b464fc96e664f144a81efdb7579a5cb21e176e320000031c6fba23f0fd2f96e4c4f7ec7ab367f60bdab30b648dc7566ab038f5e7386e0fce00000320cabe66b0bc523019ccde062059f3751f392a025ec3368c56b3a4ca708d0589ee000003253eb729df7f2a9ea6716b04ac3c662186448c98ee8af706d8d8a7323183b462c60000032734f9b218af293f90e82909d01f10d6c7521ef6c0fdb4c45abe70b3befdf2d5cbfdeb26da5900a883)) (leaf (nat_lit 0x49bc2e311edc1b66acd4c6b0622db3dd00de11a2bd0b0cb1a32f46adbab4ebed6360000048bba07ca7fa5c53f54aef42f6ef01061effd54c6a02b4cc15560a5481a4a951a960000047b4a3aee38d343a916ce068efcba9a52936e56071582e52c11edef4e88a7b304180000046c8055c78a11aef73faa518d60d265972b3b206535410f66f77ef9c555fbdf07a9000004607669763189781238dca8244555e43a17ad023bafba3e8fb92a193b67c5ba73ea000004532a0c6af52ac1c930419643bcc95f9a0587f4ba073c8b8519df0f31e43da222ed00000443f6170920b248e72ea1d5dacf76bac47a5c23b730b66e06c5f7c9ba6b4af73f9e0000043356b18198d24513645f3a6b75873abf206c0fb33a5529c7271db1d8c6065b7b1400000422ed8f5641d53fe17ca661d4070818b3f0b79580a0596de20a4adff07a99176c6800000413e70a2d71f084e64302bbae82cd6b145cee45fd8aa7025bf2e87b719c391bf4f400000406868d5eddca9499f8c44ab85f3e588805290b8bf351199a73d68a58f52d901539000003f9ed3548417465fb00fc8195ad13ed78251470b6129702fcb237b5c78bff5ad82f000003ef24de190481fcff16be16a10aae680e2dd8241727ced974d430130fa8a4f348c6000003e3be27cfb6a3dbf5178a9ab63438582b3781182ec607748cf01ac8333fcd1c8c0e000003d83b610ac2e6b99cea311d87be4ce0a35b70bec1d95bd7336a7b444191ce20ce85000003cc95813e5ffbc9bec282977cbfb8632b81d7d1d81b404020a779da6701586b921c000003c1ff66fb1baa61449541eb22b0dc9efdaa7e909caab296a4f98781180ccb076ce6000003b70cc6678d5aafb3dadefc00cc501912a7156b32cb336b5a1d4b4d1dcfea1c2b02000003aa972658fc8b41bee2e56f42424d179f45f0775efed57c43a9b21d5b0dd14b1de40000039e37cedbd977b9f8b7d2eb0993c9e50edcd96d581d9011899bde49fa7420342cdb000003911fc2515a6c910fe4834ab26fd8f50cabc45342b519c7becccfd38cb527fc71e700000383c58f86cfc7ea4af1bb13032e007def09ffe3d415e383de42bea7ba7587fdf54b0000037720862a56e5b2168ea7abaa45d8ab2e678e5f2381a5a52687d4265c0c4f26debb0000036973075be993a9b6b1558fee91125df7cdd3f7b25d2654c6c7ee24298ccb45af9e0000035bbe43062197e54ce5c6dea68c13b09e5362d0f65c6f7f2e3d4900741593095af60000034d89f860f742f88bcd5e16d64816a0a81988d66d75ffe1345dce8ea7957d358e84000003400543b3d09f39a41ef00931e793912e311af568c5174ada26286eb9ac3307b56c000003336c8a018e2ee0df0779803a620afd4f325f0d77f95040382feb9250ca8f73804200000326ca1a1cc590be2247a06212e7acf0ac8045669ee097136f13e8d169c3927122e70000031b180ad800b572738c6b9593bad3d0c725b74af91c1eed606927e4646abcea1a8c000003120739e55fd4c358304789dcde8b050202c0e6dcc7e792ef40500db3e256eca2c50000030bc3ca0db2cb17b3d8323b6a0decd7331be52fd244e1457a521c6590ccc78ac7899c22a093d84b2498))) (leaf (nat_lit 0x4e44c3f3498420c1e1510dadedf348568669f2a261c8b3d8a164c04caaf19e4f5a1000004e2e40f2227d95bbba4e524b08fda78cb9f2c6af5142c87ef1942376181472ecabf000004e433dd37b87f27caf8e3be15514457480ea3487db75b15f0341d82202f51110d6c000004e733f404306b1632e335eab77e1c5cd3cc3d7658ea4e1563e677565f4639f22f6b000004ea1b8704ad8708a0836e2cce693f821af4ddf2a0210a4c120c54963af98a96135a000004ecd21999fecd332568ffe6716599428a18e94569d89818325ef2b7487b6d739ae9000004f13be62db47eeff373cd0022def39b653b4d3426ef375eb59b0a9a70fd6adba550000004f78688c63950c88ab5028fafeee130a7e171d2ba5c6eae62c4bb79c1ae4e0c61c8000004fdf721dde8c2816239a1a904c33f7c60bdaefe1fa1676a4e3344eb64de74f232c800000504bbd2325ee00ff54eee0df54abf1c1d21a9773604b36eac6c7f19645d2aaa61000000050d1cb71e303fe31ab6a435e2a915566c8e3c3a36fb6ac933962b7622804ba87c2100000516683b8da28c1a701bc3784e06b5e07e4d0347c97038eb8a31b809c2dd84a9ffd600000520cfa94bc36137b5aa75073756b3f996d8181c2d0e20bfb5dcf268096c335cfc8d0000052ba9db5e6c820a15f9367904f3366f204fddfa80fa49e5488f01cd619e944a4a2100000536696843b671e5022c6ddac0ed781c0fda2c2170d437fc606479615ff8895f1d040000053eb8a7d58cd1c8eb99c4de8563e750e4c08612dee59bc434e389a78fca5569770c00000541c343862844dd324d682f6788bce1f6b484be4c5360b433ac7f8b2c0e60185bdb0000053f239b1e959b23ea55403fb7c787fc615c2ae318a6b7e5d27f0ea86b932de49fbc00000538c35d92bd59ad0bbd0dc8eedf023a3c3bdf3bb2a6d44bc18b71b00751f30290aa00000530d2906c483b4fede12584b14795d7661dada04988b319cd80dd7d98fde6d744a7000005291c536e21219623bbade62c0a622df48434ff6e0a6e7f4473f01d1695054013c1000005201d5ad49200c24bdf6cf59ddc12595672d75bbbd88b409f499642882b2ac6ccf70000051652464c54ce6947b99a766b8d8f20deddc223877140a5276fc6794dd6012ebd400000050a863061739497683352ce239806eba6145c97d26fada741b0d8737fa0d3e142cf000004fd927ceac334944cc7a08f0078015dbd425e5e6b0894f82a72543330011ce0570a000004f01a4d9bfc482dc1745bb0c9106319fefb855ab0021822ed0b86c1b3df43166e5e000004e32cac5f78d836ef690e8a8802c62465af86c71dd47b3a7c0cb6ce11a9931d0f6f000004d6f63d6da94906ac039b39677d9eb4839a7a338c8a9db76a842511b5b0e49bd008000004cc25c151789bab767ea81683892690935dbfaebf692dbc0eddc960ef44bab115a5000004c2612aead3509d462bdaad0f408b857a59f927965c178cd9312555584a8a90e5b0000004b7813234cb7a494964e5342a2ccf29e6b9c09fe209173dd042cd1c509597b06e72000004aa28fc37ebbaad6bf8f22ab93328dad3f2e2a2635dc0ddd50f469560cd550d00513a5a1a4d5795a0ad))) (node (node (leaf (nat_lit 0x5c8c77bc8788164392b48ce69045995413b7f05261f415d614e20f476527400a169000005bb41c80b66c966c7fb7d5f86ff8824450ca3b74b2e11cb5e15922aea2ac207cefd000005ad2f6da97dc080d78b7092031a4628cb3bc95a104b6feac53aa99ebc7ad035ce880000059f994ba62080d6a3ddb678d49eb572f4193110f0ea7444eb0c19eae05b0e020618000005931c31ae8a1d3f3d38f08625480d7263394117e5d15175d21e895ef42ae8ac3168000005869f0df868c3ed3896c0dfa799cb996b0fa05f2cf14019d9b1b68b8a1c207c0d8b00000579b36e3c75cca2a4a03789fb79d3c4c7d028713f1f332b555daf2b857afb85a3640000056cfaa9fbfd1371bf479f2bc4f9c613dff29267393d99fb2f0bc58a78389fe925f6000005610e576c76d43cb78e1885c8de923f4d1e2889f443aac94d21358d541d5083ab1e0000055648b505280d656eb907b86552f4751b21133edea7d1d628170e70c0f75b5f274f0000054ba484ff2127d7840b717d2f8337a4c16487f02f3f30c4b5cabaa13d90c319acaf000005415037a35aa814f51358fbd9c92a3ab29a5f8ae167892fba147fe48bbd30f34d6d0000053888dc9e06f090fe105ed013399c675cc645f66bc194d293f43153b42a4d9de977000005300fd3f34aee1390bded4773a5d3e275377150bc90dd1884138dee40938cae444d000005268cd3314186d79a254d6fdb6a2c814bf1b7900d126949955043902c3cbeee0f9e0000051c550f0feaa773005cb91f893f96ddbbd22f8fc3a53e3192ed6c599c1889e586bf000005119c68053f12164cd135ea153017550d572f191f9c0f3081a7741a65fb775020f8000005076f689169d7be5d761ab3e6c9876e472df8ee016f76892ca67eefcfe8f9c6a22c000004ff0c259ae4b2c08e1aaad4793e2748ffd22cacca4cb8d753aa3bdf78f7221e76ae000004f8a35de1a26c6bef5ed0c4fd487125f940a6d4eec8de19a97e5b8a81c2afd21bf7000004f4e96c99760c1f0aa550db0b3a81b5b33c2261038bcf624f4cc5e6fdee9217074b000004f2524530d4a2711176b8b91b3f1e5e0bacd584d836a93fa376e919f6fdd340c6ab000004f0859f321c391cba7ec4d8c15b639f0612445c3aed0b69eb45f7eb51fbded45fed000004eddb13867a736289a3dd8dd6dd0e4bb6f8a2e08705c21c4d0e244311c59329744d000004ec5a1222ab5e4ecb81b5e33bb533130a276c8f5bd304708cc7785e30305868fff1000004ec5a5db50803171132974f8fb47052c823533ab22f8197d6ad9fa3cdb24dfacd49000004ed339edeaee2da82ec22049081cfd714ff0ad1ed1e133b07d043d543acdb952ffb000004ed1b0ddfc783448890036c0e6d8bcf710fe170997eccec53e4914b466e82d7c32c000004ec9c34f223e1819861b163af48fbbcc405fbd4da668e02585c1a5189d8dfc5b09c000004ea9e601384b3ecbe20e6632ead883e9145500d584d907f70b05eeaba1da87a276e000004e903c4877a2ae2328b6fd6158670475dcceee1cbea94018ecd21859cb58cdcd0f6000004e6a35a27bdcaad4802a81be8925a3de23c5e7a2465fc2194af1067c5f5838a032ed8919406d6e01cc2)) (leaf (nat_lit 0x6ce7fff1195776f70015bfe50f2b41a02a80f510f5fac5f5d9972799c3ca905e611000006c63d0bd7713356b12e036bc0c4b59adb61754a89dd26847e8ef3cc11944d3b534e000006c041f7b49af11dbbcd8953248a4676d154fbcfd57573afe122e0ac8d6f0a7a0d25000006bdbb05f4752b373a8d2880ce8033fcc28ceaa39c9340d587b6ee915d8786813f30000006be3ac41f1036d6f2f5d89aecfa6327dc7aa37ba0e2cca597bf3b7d871d5970e74e000006c17daafc16535ee046271f11789753ce02a796bf102961ac77c9d7b0e1c3a272f9000006c32c4cd46bc68c9c4914e7b4a84c9fe9efcf26bdf5ee1ad3cef223d2259feb50b1000006c4dcf4f359e1bfb41d292b08eb45b4f897599352f14a75f8083ba42de226882f4c000006c711ee15e175f9190c4fd34a961b3ac83f3cdea95b9758d27cff5b029d0e2e131a000006c9a716ad620d77e3c9d3e4479b01882024fc1418e413bc58bae01d32a1a3f5e78a000006c4b2c0db443ad788fe4a3554b603cd7c6f4252c00b6b8c1a04742a5b522d8821dd000006bad05a6024c53d457c054f649b4cacb88d75688aaff04a25c9f84a944d2c9db9a4000006afbd2b3a8d3efc6ec5333689ca99074f0478541ca8b7391b25aee627b70f4a1afb000006a68c4b47d1c6481dc034b39a4608ecceb03c195adfbcb6100fef9d953c8eec79510000069f66573e1d50e1aa2409120eaae5af0a0cc5e35d191b412c2f1b61c3e404c963c4000006979ee50041db131f845a81c04c4f5e46d162376a32a79ef1a050c9584850fefc790000068abae5bbd378d4d000451f15ef7ef6ba2022ce457e5c413f8880a1aed17055559a000006802770c007b43e7c15a214405f716f415576af26b4210017995b756f16e8955e7500000676b130d6816019fc07b53b5f980c477657d4b99d8e15c20a922b85c265aebf31be0000066dcc1c4f71e85a975993f005f4480623a8c94257340d446180eccf0dc27fb5b4d3000006658233e16244ffc101a00b4f2159d681b5f54ca8b9d73a97cba34a4273d85f93b90000065d9c0cfbea061764aa7476da90c6209fec33a9483952428cdd2942ce94e0d34e7e000006566e5c72667624062ce1201824a0f6cdae5ea67000f769d81da2c7de789f8b10530000064ec8d5243908d35a57b9b6d680c33f137bd978ec342db67a9268aaa708d4785b2000000644ecb47c4b9e40f2546be0a9182698f39354f26973d61590fd3b7aa8c914e7979f0000063832ee99108d162a40f6470ed08688629d408f592991c5db043262a9512b9c07360000062a5b431a471de0ab0b8bffe339a586f3c0f395c762fc545d4cb80b8cfdf168ca250000061b2720f220caa94d02fd1c292d76effce6e19e034a6a3c44ae65e61be4bb6b47a90000060abf332bbbfb22c8bf064c38687aa71b4fc96170827f59753c029c51e42178042f000005f775bb6ed828c847ca52d99b05e240e4ab53c53fe3ec6de9f9256ff66709c86861000005e60ff253eea772d75db6762bb97e955683de3d8b5c0bacc5a873d261a261a222e2000005d6c430fc9b40bf2df0c7893ebc670b56dc7fbf06dca2817313efb92c9c13fdd60b76c90dc0562a98d7))) (leaf (nat_lit 0x7cfcdb67a88ec07fbf2028820926c2a30277940eadfa869e745486239d153443099000007d94be97b20343bd3b5a5bb3d9acceacdeaa522545b423f5e3c233f7af333b3972d000007e12e1e58f4aa116f200808cdfc7cbb0baaefd0f705f08ddb4b89e83cf3572f2451000007ea036bb34534c4160251e2e27ca4d8744235ef59a9e2c06b4441dee294c70f8322000007f4937d711a6577abe1b6526630246f6d35e21f9cf05a5e16518f672d84f03ea972000007fedf7be1b2c52fa777535fb9dae0655d65a6b694665f86cf674aa573f23a38017300000807f00ba5c924223a9121fe926072412e8e2b3163c1b73d385359110f32d09456380000080f2685fb6cbac337ed6dcb9aab2bbcfbe618557eae63acce4a650691f8ba5f959e000008150356c5fd169617948179478f7a1be3e9b34e7a81c0ee7724480633c59b0f5c7900000816bf480c9dbd17ab2d271f5b762acd96004028150f549e5f7c98069f42ddce3025000008142f4d956d1ea92e46ef0d9480b4c75e8322a865ac7b87b44735ce79b30307a3cf0000080eb95e2914c6a82f97ddebbe4d427477ee8a7a6ea8adef12a6cf87c86c0ce9475300000806268f28549133e063d928be81b301562f5d9194a2507121c60183a51d7a23ed82000007fbc67c73231132123727aff52001448ca804c2f0aa6266554a90560577bd12cbea000007f1f6d32a17b050d98bfeb79bbd354fa56de26847593418f97c3fdf8df4cb7a230a000007e6b35ba0c71e707f01298716a5bda3284df2354b06850d284c27d814846f2f5732000007d7a6bd3cc4ab9ef3f2f38ba4f2c2f7aa47aa511e1885627b791f901401a20df66a000007c47d254af25d599694f8a6aa8b1a1f2b9a8d4c31e2c02fbd7299c6c4f641d5ed48000007b35cdb8a0fc07c2c981a16b85322be935a54fb0ccba9b637c0ae5befb1fc74a8ef000007a3b1bcc402efeec961effac0d2c9d9fc5b1e54750d3663cd254de41e3ef71ddbb300000792ae28f7e8a69d13d83de0aeb01928adc07e64d30e0305dcdec4684565568191b60000078160a6c4598162b97bf403734968c6950f474b8148789caa86dbba83dca699f3700000077173647a594905993545fbe3f79f54b532734f14838a999ef099358f4befa836ce000007630ac40453e3c5655adc78043949264fb6d4b9086a49a3a415d1163ef69341302900000752d114499be828bae41858444bdce066eff1de329ddd74e260c31bdadb7b19750400000741da592e49a0b5bfe32a5d4817e86ff509c439f6a29ea6dce268675ea1ac488e160000072e9c7c85c8dbc9b5c858daf7cddf1f976c27239d74f1f81bf0b2b0b97e7d2a88530000071bff59632bef8b7cba5da00b55464223c085c134dc07e17acaf650ee1052f096420000070880f1aaa2f49572c7b55fdcc977223ce821bf149d80d7387b55f4c14de8bf3aa7000006f741cb74e257469682c8ac4c72a68a018f0ef3329475c9c82e9dbba7dd0a8edb7e000006e6336547c54989b1b36d3a693dc810b45c40fbdcf58b747b3ac86ad36a64f3de7d000006d845b9078d8b0d58d161b2bbb2727639c889d5143dc7c7fb51a05907e6712f39f815008779d57514ec))))) (node (node (node (node (leaf (nat_lit 0x8f0a117ce4f9820cfd474cf18ee98a7df8b7f9d2d279bfde0a19d2354792833fa2c000008e60e51d1ad5e4ec3521bdab1e0028980fc125a62da604fe7551f82f360db726ba9000008d82ce2e754beb8143544ccffad1c1b52fd389d8de972761234cd5b78bfc762ff31000008c8d39ea60d8448c94bf8f4e1276b66e2e8f8b2d1572edcd2cbaf7fd1e40ca3a518000008b6a490e6bb7f460f0fe23f3b61d01a7709c12bdad55b542a1dc5f00713b07b0ed4000008a3d30e0c993f2297248a2bbdc767c3ca776538899a1d7f80c3b6105df5e6a7a01100000891112c6dcc58e0097a2bdc1ed987ed85627ab1135ae44fd86b2221ec44eb1782cd0000087d3eba26843a1fdabb77a6beb6fc2b3a5d8d732c7f11963ebe235ffadc0b5d9b7c000008697446b1ae55480b72cc8163f421abbd147d13e2a063c757a9f50aec3f1b26c7930000085675d156ead225d8a3a37bd0d62b46fc1f21a08cd801b40c037b78abf0f9e396a700000843a09c30d83c212125a82b0aaaff39371d5545aaa0975189987176cae719ddf3db0000082e5889bd480873e663a165201762e2e84bcdd3bae5f6ee3701159b6eb0e5094f12000008178b52f2a2e88d34a87640613393f5d9227c156d45ce14c1e356f56e361392768b0000080126831dd3fa7c37f00a951ba8bd8d2f6fa8e6412fee2c1c4dc732353b129e6e86000007eb6374d3f6f7c1156376b7ef507a19bf1d6909ccce67e10a4033df69a4a75235c2000007d5a97ee0cf6bc22b76ab7679074092d5bdae32ad5996754711b2ee288b1b43a94b000007c67f5311c434e95611c4d14c66649d73dcf80f48ae6e4f5a52ebd378cbdfb3fca3000007b80186b86bd0b09c765a8a07f3ebf67d90035ecee98ac35c1cdd913223a618b4db000007ad5b0184f2b0073ebe3f48ae6889fa4120a835fb1760142f49c66f49c587016ccd000007a3e06b027cd361bca4f8bf16e290fa4bf1730f8af240a9aab14cbde302a90272f9000007996273fa9e413ea51400011e490d22522596bc6da251a8d77459de17fcd73a32a200000790a65d72408e8e0fc8b226bea7b84a718406c33e6f4c74cbe07541f34435f7526f0000078aee3c61f78e99e0b2ce3b15c66d29565810f25ce2e862bb1e95f01755a12079db0000078867053d972e31ac907c5ee5b4f42fe0cbedec870735f78d9e5fd0ee1837b2ff2b0000078996d6afa9d20e65b1a7287b477423b53cd0923c660f691595d1bde1df9f88d28c0000078e301c4a061c2a60348bd60858d59451dd39dbe9e31e6e45a03e3cb8d112db1e1900000796593c909343c2c2100385e56d08868b4651f086095c5c7db86ac0333b899a4fed000007a086eb02e54fbe9d7dea19c825ec5b21619a8b983c9bcc3a2be69b93844b8d455d000007a9c20b89a3711b063c4170977e5287f2b9f48125caec18a1c41afff9b86075415f000007b3a62977ae9c72befc41624f06d5323bc21368eb6aec7e6812e749a60f0d7bf10d000007bd031190aaccaccd53acc26dc8010b936b2eebc993d7f465ccb8aa408aa3394e75000007c5f313dc6b607d34a3083d13bb7d3616e231232dc57ae752d1c29c355efea570b0b338013354bf9101)) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a73577887aa01d7a2d8c3504d9574ae829172d40000092412dc906b6d85800f3b2b6cf56a73577627a563723ec93a1a7253ef144fb93a8a0000092352b4c57a60f046d4c6616d2033ce80319c243a26d52687fffe02798c6cccf8e900000922cb91ef425ae43ed0357bcaf20f6708584c9625f5ca1a7af827c6282e9b7a7c1100000923f31e75618fde1c527ddbb0f195dc1fdc617b38419736810da390166d9c52aaf30000092412dc906b6d85800f3b2b6cf56a7357759f9c6ddd8f5026ba320b9c5560c39ebf00000923c1ce87d3bd85195038079e4f026e9fec4017a046e076434df4eac0d1908117c00000092412dc906b6d85800f3b2b6cf56a7357766ff2f9578a41b7f7f839180606415a72000009237fa427aa650db244014ad5bdfdb3c59acf7c7dd4e250334b9b77bc6ad3749382000009221b4102c24352e8b8f8ac6d8aa468ba9a553cbc63d49532c26d7df0d9ddc9e6db00000922931b55f25effc01df467c249c11489e1d2188acda36dd58f05b0f577f20e671200000922ff80f7111e3252f1783fb2349761284845b0d5afb608ba67ce85b36e01cfaa77000009220130ca12b4d91e5507b029c5484d2507852976f182e007ff4c75a7322a434b2e000009211257eddb31ee198a2a51c72bc1603e4aa25cfc499d08573c9a0e8dc013e8f0980000091f8b9e86430483fa4a471b8f4c341f812af80b557f0ef38990dbb1b3c6150334170000091cdbb3614f1f23ec40f7d949a063c1ebd8604ddd4e66560fd017b07d635e68222700000919472dc6d70b2e3f902774f6c7ec3fd077c0094e9ef97899e67596e754ec91e17500000914a8f8a15214ba2fac6ab5e8a29df357ba7fee4b98472886789ce7a2112f4b0ccc0000090e4740bc333a903392a0896225272fefb88747844c79d51dc99c8f071ae731e4e90000090a7d3623205ee536eb5ab6fa032df3cbfa4e6d97b01f1b3b8300248cadd730f29a0000090978e28e8fa86ea628d4c89bbb7ec10e3b7e3c1ae99a12c938910a166369d1377d0000090b13f54b015fbce6304d0f15475239796da86f45edd5a1d7312f7c5c7081ec00490000090eaa06e66b7f62063f7005d87e197935cf6a93cca15d0389b90b17fd3c3360a3f4000009107e1c07154d773fbf492583126cf63b43ee984385ae9a4e3ca02dda723c3d95070000090ca6903081123d7deecdf1f436966cd296297d065412692f17ba8b5194631276e000000908ce74e1f2db2506efc394d7c974b8afa076ab6c7e5297f296df53b6964b1cefe400000905a1ba615b1dc0f8d0009e3e7dc3d14a06f3566ac0d7f87a4b6cf9f2d236f5d8dd00000903522dd22d5f82e700130e5c4451e518e25d4fc1c044fd0839689e4965959472c300000902331158c45da944b60e985c4699e5889a7013b87dbb019973c1ae8fd77792929400000901718e7c8d288d96354c0a2afcfa7571b953081235bebd530468a1a9dc295c9065000008fd6779e0b1488b5150f1336ea78513317e3a06a5efac23a7a8eac9ee5d0b932954000008f7b78a7f71c2f88557853d79632db8e87130971687bb32f763169d3ff4685266e8516f7aecd40a0d16))) (leaf (nat_lit 0x922c771bee4eca503231c82515228fc3687bb6ae3f20847c35041ac1f98b9b897e700000924124724261040d6fae848f5b4967e0dd3666d41c747e83cedadbcabf841e8821f0000092402b60a31d627479344767c7939ff589adb678fb43aa0e3bf35c9c2fc3c05d3eb0000092412dc906b6d85800f3b2b6cf56a735771ad8308746cf988a1d7e01d1109e6eb8500000923b248f491149039add6170deef8c289e52c21b545571c1ecb554981bddeb7ae3f00000923d5d36f1fd4f8bed1671ee151ff01bc95095dbc0ea0e4a23aa52eb9589b54593f00000923e2944c8c460d178cc0a45fd56a9f54eeea1678fa573d26075879993de8cecd6b0000092412dc906b6d85800f3b2b6cf56a735768351b994bc99994884468fec2e0ba7d370000092412dc906b6d85800f3b2b6cf56a7357675cc85a1d8828b1df0aa63211e7c8bf83000009240cd1089c524ab99277e81ed45f59463a99afa37086e87a64f8f5d63d0ce3dc980000092412dc906b6d85800f3b2b6cf56a7357672df145d549dc15d0666c2a5542ef801a0000092412dc906b6d85800f3b2b6cf56a73576866df62e9545ff9afc4370d53b718499e0000092412dc906b6d85800f3b2b6cf56a735769de5e843602adf7833cd77737d2328a8800000924116f792bf044db9ef3914cde8d61058c83dd77886603f8298c46a27a0717379f0000092412dc906b6d85800f3b2b6cf56a73576c78b5d6cc5a39df4a36483503c12735330000092412dc906b6d85800f3b2b6cf56a73576da8d1f4c6ec648e1d6fab89d1cbdf8d280000092412dc906b6d85800f3b2b6cf56a73576dd9d7264a1d1ad3e6160123cdc5ea6b030000092412dc906b6d85800f3b2b6cf56a73576d714a2de8993fdfa1ed3af01d141cad7f0000092412dc906b6d85800f3b2b6cf56a73576e600dd4a2bb777d3c57c342b3a3715ba90000092412dc906b6d85800f3b2b6cf56a73576fb2f31d24e8fa99422df792b9ea990c9f0000092412dc906b6d85800f3b2b6cf56a735772a853e3c17685cc0f486a9189d960fe830000092412dc906b6d85800f3b2b6cf56a7357744d12f042ef6415942066666d0a35916f0000092412dc906b6d85800f3b2b6cf56a735775ca88de512a7623fff1e974b59eec83de0000092412dc906b6d85800f3b2b6cf56a7357761d2be26291cf1d387f89a5cb833caa7500000923d5be7c685b2a02b3957e3219dee2425aa36ab8c432d7536e1ff5bae2a1003eb70000092412dc906b6d85800f3b2b6cf56a7357773116ba27619fefb065697f28876487070000092412dc906b6d85800f3b2b6cf56a73577512cb7c2a182814cf40abcde8c02106e70000092412dc906b6d85800f3b2b6cf56a735775934d6532498df38623f0129e4a44423100000923ecb9b77eed599918d0bc8dac1672f0f2033d3ceba25d974730f8401122a7648e000009235ad7db2fd775b7b2e44e01f944da942d615b178205c833af662f839bfc1058cf00000923af0fd638423a235419ee56de28833eb0dfd0014dd974fe4531f94677d3d4eaf40000092412dc906b6d85800f3b2b6cf56a73577a5e7801c79a8c24835688fedf60408cf2efa6f4a65354892b))) (node (node (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a735767ad7a7d1ccf40f483aa988b4394b5f5300000092412dc906b6d85800f3b2b6cf56a735766b41dfcdb2264979f485507f43ac6bbc20000092412dc906b6d85800f3b2b6cf56a735765fe06c4fb0a6ce7216674884cc36717ec0000092412dc906b6d85800f3b2b6cf56a735764e9bcb0f75a50384d2a80c95d8d54a2e30000092412dc906b6d85800f3b2b6cf56a73576482117298aaa3830e57594251b4d223060000092412dc906b6d85800f3b2b6cf56a735763eb37f54dcfc0496c3b5b4cb12234ba8b0000092412dc906b6d85800f3b2b6cf56a735763c1ec9e8152cfddf6523036c986c4173a0000092412dc906b6d85800f3b2b6cf56a7357649435a55aa0369410d6a30530115a489e0000092412dc906b6d85800f3b2b6cf56a73576152de16a0e6de9efbc76780aa2fa7951b0000092412dc906b6d85800f3b2b6cf56a73575e7ba4ec47b103c5deef710655039bb9680000092412dc906b6d85800f3b2b6cf56a735760dcb8da597ad1055755eb97e9318ad17b0000092412dc906b6d85800f3b2b6cf56a73575f6b8b1999f0cf5f229392844b066d10c00000092412dc906b6d85800f3b2b6cf56a73575ee0f45bf434dcec0ba9324cb778a47a570000092412dc906b6d85800f3b2b6cf56a73575ef5003349bf61e0eaee7687142bcb1a980000092412dc906b6d85800f3b2b6cf56a735760ea4059af64f4f2729cac0d0272e0af750000092412dc906b6d85800f3b2b6cf56a735762d51146c1261df678971e756fefddc3c7000009240850944d37eb9f443548e4a3bfcf4246b95b1c53b89ad883013d079cedfa621b0000092412dc906b6d85800f3b2b6cf56a73576303cabaa2ddedbef1182f7e560a02eca00000092412dc906b6d85800f3b2b6cf56a735762f07fbf3c2b63eb6a02c52486d64e4e740000092412dc906b6d85800f3b2b6cf56a735763d9bf61cd86f38b801a3f448bc9187ed20000092412dc906b6d85800f3b2b6cf56a735765c31bcc823f16a32bd6813cbcae17e9f80000092412dc906b6d85800f3b2b6cf56a73576843a08764b9435983339d27ac5377c5f70000092412dc906b6d85800f3b2b6cf56a73576c3cfdc0fbc6c30be6443cf2f6e0bb38450000092412dc906b6d85800f3b2b6cf56a735770a3420b6f4a6d91283f519e738f5917720000092412dc906b6d85800f3b2b6cf56a7357722bd05370bf397bbcb27ddfd6b62cb9100000092412dc906b6d85800f3b2b6cf56a735770b4a7ba3f43781ddd2b4546824d298e3a0000092412dc906b6d85800f3b2b6cf56a7357708cd2b1cb17fe33f8e4bdf3386d1514570000092412dc906b6d85800f3b2b6cf56a73576d91f831204aba1f5dab8a38c0196e4ba30000092412dc906b6d85800f3b2b6cf56a73576e1ab732e909126fae5b175b1de0e7537f00000922fa08c54ebd91ed51cb807158dfd4670665a965ab882a1995bc43781b1893f4cd000009218365ffff78f1107930eb6577be3776fcad05eec5d5eb3774776a1e09540d35990000092161ad25f5c4d71fde42ccc06e105ee0c139dda05c96efb50c2f8b760c8a84fe858dde6e5fd29f0540)) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a7357709b3029599efd803617a6d599737bf4510000092412dc906b6d85800f3b2b6cf56a735772797cb7a44b152b2c5ff4f2c7240b25160000092412dc906b6d85800f3b2b6cf56a7357734bb2a308dab3347a4398d40c2db9ba5e0000092412dc906b6d85800f3b2b6cf56a73577421bc49ef3826d8f115ede5a674a00ac00000092412dc906b6d85800f3b2b6cf56a7357725591fa4281dc4e00f209acb71246ac900000092412dc906b6d85800f3b2b6cf56a7357706d7039e7d2a77c48be9ab67799183d1e0000092412dc906b6d85800f3b2b6cf56a73576c39a550d29b234cc40647658247ba85230000092412dc906b6d85800f3b2b6cf56a735768e45096e1ba5ed0737a7018bbbbaa82a50000092412dc906b6d85800f3b2b6cf56a735768f6177ce8aea87d5b302dab53d6ddd2f90000092412dc906b6d85800f3b2b6cf56a735767c518d8609416665da84496e9cb38fa040000092412dc906b6d85800f3b2b6cf56a7357681e90fd6fe55968dd8e233a38cc14ea240000092412dc906b6d85800f3b2b6cf56a735765463ce94081ec70f546ae4bb382f359b30000092412dc906b6d85800f3b2b6cf56a735762353930daa154a23d792140871bafb6bb0000092412dc906b6d85800f3b2b6cf56a7357664de0d8afc539702ff2db95956b9171960000092412dc906b6d85800f3b2b6cf56a735767ab73bc1357a44eb807488d13610f68640000092412dc906b6d85800f3b2b6cf56a73576784ed69b5bc3239e8696835858488f48d0000092412dc906b6d85800f3b2b6cf56a735767c26c66fa55537a964bb4e0700ab2ec360000092412dc906b6d85800f3b2b6cf56a735768431000b78a458ab062f7d8d1b849ac350000092412dc906b6d85800f3b2b6cf56a73576705f70a2812b17178a15b4f803923145f0000092412dc906b6d85800f3b2b6cf56a73576634cbdd39ff834af7d427904df359d84b0000092412dc906b6d85800f3b2b6cf56a7357630cb524e3fbaac5491f9aeb3c612d1c4e0000092412dc906b6d85800f3b2b6cf56a7357637061a548176203bc322c3479a86b62090000092412dc906b6d85800f3b2b6cf56a7357640f44a40026c07b269b19be6fcb591ed800000923c5a2226db8877003daba7867a7708fb0d1bba86cf861e84f329914c7b6ceda960000092412dc906b6d85800f3b2b6cf56a735769ab9fd03ac6cc5419f79334a5525fd1ac0000092412dc906b6d85800f3b2b6cf56a73576d48b81ecdcca746dc221e3b6ad9f3a81e0000092412dc906b6d85800f3b2b6cf56a73576e209c60335b866a3fbc1db173e3c073630000092412dc906b6d85800f3b2b6cf56a73576c4b728fce3ecf3727f3420de21fb345f90000092412dc906b6d85800f3b2b6cf56a73576aba3683cfcafd5b9b0104a1b3d5626b0f0000092412dc906b6d85800f3b2b6cf56a735767d55c7095b5b28580889f58864eb333040000092412dc906b6d85800f3b2b6cf56a735767bfe672f3abeaeb01e16af39ad164d8950000092412dc906b6d85800f3b2b6cf56a735766cbdcbfb3a7e2b798a0d3625e9c5566ba2c15e81951e98155))) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a735761192ff9918230e98a3010107fa0bc6a140000092412dc906b6d85800f3b2b6cf56a73576558774a0d62020d57101a470faad891e70000092412dc906b6d85800f3b2b6cf56a735767cb007377ef73de5d9de4373ca91f50f30000092412dc906b6d85800f3b2b6cf56a7357687068e5ffaf36f8b6be8f5036061c5af20000092412dc906b6d85800f3b2b6cf56a73576994df98c6c19b38bc890dd6f95d14a0db0000092412dc906b6d85800f3b2b6cf56a73576b8147abcf1a75102d83ca7eed32e4b2980000092412dc906b6d85800f3b2b6cf56a73576b35f2249ecd8c5cb142153a73981f0d9f0000092412dc906b6d85800f3b2b6cf56a73576bdbd90053e8505e33883849e8d1b585f90000092412dc906b6d85800f3b2b6cf56a735770ba842d5e0fe59aee9e2bb60171a847e10000092412dc906b6d85800f3b2b6cf56a735770297123f1e7da6e247de20721ccc52e880000092412dc906b6d85800f3b2b6cf56a735776c5f76c78e6cbe71561755c588b756b780000092412dc906b6d85800f3b2b6cf56a7357771b2379743788ab4cec2f6a4e46c504fe0000092412dc906b6d85800f3b2b6cf56a735773fe914357a7db07fda0129260b2384c6e0000092412dc906b6d85800f3b2b6cf56a735773debc9520e66100824bca0f10ded375250000092412dc906b6d85800f3b2b6cf56a735773a6df329231b6424b8919675f6bd742e80000092412dc906b6d85800f3b2b6cf56a735777b48c39bdd779475ebc9fc3014e105b3f0000092412dc906b6d85800f3b2b6cf56a735778ae80ca5834df931fdbb637e0e69d936c0000092412dc906b6d85800f3b2b6cf56a735772bef798a4902009e620f30b29db6daeb20000092412dc906b6d85800f3b2b6cf56a73576e49782833505e4e0291450e305c5dc4940000092412dc906b6d85800f3b2b6cf56a7357704905fc41285b9aac835c78fb1cdb7b550000092412dc906b6d85800f3b2b6cf56a73576fb1c21c072156b565a18809c3c142c2930000092412dc906b6d85800f3b2b6cf56a73576c69f0853722ca704bf21f5a3ad626c58c0000092412dc906b6d85800f3b2b6cf56a73576aa8b3301103cd7984386dbff4e53e24f80000092412dc906b6d85800f3b2b6cf56a73577169d058c92d015f518559f38401403d6b0000092412dc906b6d85800f3b2b6cf56a735774c321fec13d7fa9818d969c6e0260547e0000092412dc906b6d85800f3b2b6cf56a73577a4fbe37835cc9c41e91d8048d9c9ce73d0000092412dc906b6d85800f3b2b6cf56a7357791cb28f583707425f6a4084f7dcb552d70000092412dc906b6d85800f3b2b6cf56a735779762ec38dc92b546a4f053faef254cb120000092412dc906b6d85800f3b2b6cf56a735779f225c1aca9527701327b6cf9738800c30000092412dc906b6d85800f3b2b6cf56a735779054996be4e49c608701707c3715efcb90000092412dc906b6d85800f3b2b6cf56a735776020b34458bddda1b1352f0ba733b9c340000092412dc906b6d85800f3b2b6cf56a735773beb132b4105c9d0d997418e036a1ba39ca4d61d2d133fd6a)))) (node (node (node (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a7357717a1fa5ce69c9d1832570da8cf904af410000092412dc906b6d85800f3b2b6cf56a7357728df29ee02e234618809f0d3bc6b041fc0000092412dc906b6d85800f3b2b6cf56a73577671f3591e0115fc8a786629cca2bea2460000092412dc906b6d85800f3b2b6cf56a735776b2623e53c430d605cdef585659161cee0000092412dc906b6d85800f3b2b6cf56a73577742b41860a68ffcb1f9078fe5c9fe50610000092412dc906b6d85800f3b2b6cf56a7357777fa2fcc206fd71157fca6d3fb30fad940000092412dc906b6d85800f3b2b6cf56a735776d240e87362a274ce71a46db9c8e91fc00000092412dc906b6d85800f3b2b6cf56a73577342ec9b73679f79328c988961640144df0000092412dc906b6d85800f3b2b6cf56a735772fa69fc1f593a19d020b2240f41e870970000092412dc906b6d85800f3b2b6cf56a73576dded28cb478c8fb613869742b46141d0c0000092412dc906b6d85800f3b2b6cf56a73576ed7552800c861a63d5759d7660fa6d8430000092412dc906b6d85800f3b2b6cf56a7357703dc56198e7d654e0acd50af42e7c78110000092412dc906b6d85800f3b2b6cf56a73577122971abacb7fba2f4ff36e008e49983b0000092412dc906b6d85800f3b2b6cf56a73577417c905e048deebebb948e92aa428222a0000092412dc906b6d85800f3b2b6cf56a735778bd9c4f194fb1932fae5c79ec341708890000092412dc906b6d85800f3b2b6cf56a73577c3aaa6536c8bf2dbc7b2fa6e3a21a40530000092412dc906b6d85800f3b2b6cf56a73577c95e38fa1894c190e29e993396150429e0000092412dc906b6d85800f3b2b6cf56a7357784e99551ae44d8bd43af06b79d1ded5f70000092412dc906b6d85800f3b2b6cf56a735779e2e71bdb333758113962decaf8dce0f00000092412dc906b6d85800f3b2b6cf56a73577d0e5c9609702c5e8f7edd2b8fb8153a760000092412dc906b6d85800f3b2b6cf56a73577c43fd5db94887c209eb1486311abc0f840000092412dc906b6d85800f3b2b6cf56a7357797909ff866c39a4c888265e4ffc6dad760000092412dc906b6d85800f3b2b6cf56a7357745f1062726debd21a5ea644b0213e59c90000092412dc906b6d85800f3b2b6cf56a735776175e9de240a346e5622e9b01173684c30000092412dc906b6d85800f3b2b6cf56a735773a7feeaa9cc7301b01b9605d1d84dc2790000092412dc906b6d85800f3b2b6cf56a735777022870b85077cf7f939f9d0341bcd8010000092412dc906b6d85800f3b2b6cf56a73577320782cd646a633c36adca44cdc635c7e0000092412dc906b6d85800f3b2b6cf56a7357718e71344fdb862a2c00016777b3657e040000092412dc906b6d85800f3b2b6cf56a73576e2a17d932245836fe94bf6d8762fd79450000092412dc906b6d85800f3b2b6cf56a735770522b0d1db43943f01e204c5820b356070000092412dc906b6d85800f3b2b6cf56a7357672e39098bf9a057fbb2e3470febf552f70000092412dc906b6d85800f3b2b6cf56a735761b28c634e3f04cda7126f278c9b2a1b6f6884db8c507e797f)) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a73577fc3ac82f3622c97540abc7d046efc60af0000092412dc906b6d85800f3b2b6cf56a735780930fb7b2e5bc2e372682ccc53f4d1a660000092412dc906b6d85800f3b2b6cf56a735782ccfc57d9aea09072e8de0050202892ee0000092412dc906b6d85800f3b2b6cf56a73577ffb44958180982621677b598c61ea2b530000092412dc906b6d85800f3b2b6cf56a73577d6766ee7b2f939f167e4b0227eb03834f0000092412dc906b6d85800f3b2b6cf56a73577b646c29bcd584f819a1fbf0699e5844e10000092412dc906b6d85800f3b2b6cf56a73577947044a2a7de43b6a020021cdb08a5aca0000092412dc906b6d85800f3b2b6cf56a7357779d5183e06ff87248e4d91793fac5af470000092412dc906b6d85800f3b2b6cf56a7357762010adb2a45063ffbd60e798c2fb2d850000092412dc906b6d85800f3b2b6cf56a735774d7ddff9a2befa5a2cb272503c5f1545b0000092412dc906b6d85800f3b2b6cf56a735773c1bbbaae42fc0ad14b2233dcebd20f840000092412dc906b6d85800f3b2764f56daefd2b6f7d4ee6c385e9b02bdc8ec38acd082a0000092412dc906b6d85800f3b2b6cf56a735775a12ce87538e50d710ff6ea72acce5dcd0000092412dc906b6d85800f3193a0f56acc2f2d188c50a1e5d24ccc1a5b5db389a05d8d0000092412dc906b6d85800f374b84f56a64677378e5038b8870238d0e268c3adb4235e80000092412dc906b6d85800f3b2b6cf56a7357707da298d4f75a22149fdb707879eb2f350000092412dc906b6d85800f3b2b6cf56a73576d2945c1fb7edb99661ad501ac4960e3a00000092412dc906b6d85800f3b2b6cf56a73576b010779a85f5b32c44f921396bc6254400000092412dc906b6d85800f389944f569f4c2d67b28a91a3984ff43654db684e3e345c60000092412dc906b6d85800f360148f56a08d7a81777f2d33ad656ea13b02a05006754bb0000092412dc906b6d85800f3b2b6cf56a735770227e0166f7e62b9a5a623759551c57170000092412dc906b6d85800f3b2b6cf56a735770d5ff51cbb007add585831108211211ab0000092412dc906b6d85800f34cca8f56a510bb890d24e1bdf5c1e82543cab95f787f8c80000092412dc906b6d85800f3a5000f56a77191a83641df98daa397a304c00542b256c010000092412dc906b6d85800f3b2b6cf56a735772f66cc2015af0fb8f3518844c708dd2110000092412dc906b6d85800f3b2b6cf56a735770d3c0192e9dd97119829ac5e1efef1fa20000092412dc906b6d85800f3b2b6cf56a73576f87d2903ffabb172f7413519bac21c11d0000092412dc906b6d85800f33ea64f56b2851813ec5f6f67c29846fd13e969293650b320000092412dc906b6d85800f3505dcf56b7d102b242ccb0154fdf9413c40a3cff155f7290000092412dc906b6d85800f3b109cf56b829bdd92ddf74aae375fd132d671e6d501598a0000092412dc906b6d85800f3b2b6cf56a735774af2052f021e39238463176596f2811620000092412dc906b6d85800f3b2b6cf56a7357713a4745f19c46cbb342ad9b7938b1790706bc5545cfc8f594))) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a7357880966f47a90ab9a978e437c17ec7322950000092412dc906b6d85800f3b2b6cf56a7357875ebea1471da30f407f90fc0a433f166f0000092412dc906b6d85800f3b2b6cf56a7357893db231879d74591e25395061b4f114810000092412dc906b6d85800f3b2b6cf56a7357882c0116d91d7a82a24c2710a0654edf210000092412dc906b6d85800f3b2b6cf56a7357879baa7d72375fbc6b1e5f559001fe6d760000092412dc906b6d85800f3b2b6cf56a73578943c0f28aa2ee5857580701a23b4635f50000092412dc906b6d85800f3b2b6cf56a73578713193d5f2ed19be8fbfdf62d678446ff0000092412dc906b6d85800f3b2b6cf56a735783797923bf94dfd1de3bad6c1b3ecdd9a20000092412dc906b6d85800f3b2b6cf56a7357837e35332e14613b4efba4fd34398f04f00000092412dc906b6d85800f3b2b6cf56a7357807995473f5b9717d4c4319985212c29550000092412dc906b6d85800f3b2b6cf56a73578344d2a733c1f4929a7d5f764627583a840000092412dc906b6d85800f3b2b6cf56a73578041e122c878098fa7e8bc4e4acd5776660000092412dc906b6d85800f3b2b6cf56a73577e0fcb24ade20b47daa61b4e725b65a82a0000092412dc906b6d85800f3b2b6cf56a735781487936d35fdfa0ac2827bcd6970c4af30000092412dc906b6d85800f3b2b6cf56a73577dfc25131299e1cc31a7aa5319a6471c0a0000092412dc906b6d85800f3b2b6cf56a735776dd2e15a0e29aef107307aa7e2a39a7500000092412dc906b6d85800f3b2b6cf56a735775be3e01f4f86008d2e2ff1eaad299b9330000092412dc906b6d85800f3b2b6cf56a735772a338e13d8e2ff18c5ff7860ca1b933a10000092412dc906b6d85800f3b2b6cf56a735773e0dc10ddd6ab5c14d35fb28740becb000000092412dc906b6d85800f3b2b6cf56a7357730766b0e1958f406c765714a77b4cfed20000092412dc906b6d85800f3b2b6cf56a7357737fc9dc12519d70b4e80bced239573b410000092412dc906b6d85800f3b2b6cf56a73577703537ba113bbcc5597c728e0d16a29c50000092412dc906b6d85800f3b2b6cf56a735778e297310925ab9700b3950c499f19d6e00000092412dc906b6d85800f3b2b6cf56a73577771fa541c6b01fa8a13ea6bb837af1f550000092412dc906b6d85800f3b2b6cf56a735775703856683ea8f43a81e9638a19f858e60000092412dc906b6d85800f3b2b6cf56a7357780061b3f989d11a00fc2f10492f8778db0000092412dc906b6d85800f3b2b6cf56a73577f0ad0770d47c5bdad85010ed8fbe062b70000092412dc906b6d85800f3b2b6cf56a73578543aa6d6afbcd684b64fa08097175f5ac0000092412dc906b6d85800f3b2b6cf56a735787501a809996ea89e0e66f508385d231260000092412dc906b6d85800f3b2b6cf56a735784aae78c3543151c7609f01bc290c61ac40000092412dc906b6d85800f3b2b6cf56a73578483387535d28cb815dcb485df903e5a1f0000092412dc906b6d85800f3b2b6cf56a735780fd9d818cf62c073b140aa1008df4de88a4f3ceff4f1371a9))) (node (node (leaf (nat_lit 0x92412dc906b6d85800f36aa70f56b9f2d6b7e5a645c60e178996eae6cd86edb015c0000092412dc906b6d85800f37d4b0f56b9b6749af1762057ed37bbfc5779627d385bdd20000092412dc906b6d85800f38049cf56b949df7b0e6a107e0be3596fe23a09f4fbe5c5a0000092412dc906b6d85800f36d810f56b88c239483cc649c14f35059cb30eaea2b489ea0000092412dc906b6d85800f389a2cf56b7b98ffb1a12fce2d7baebc8ea8fa2e1edd0f4f0000092412dc906b6d85800f3b2b6cf56a73578d64eed2b0c22e19a045b6dad66d2292b20000092412dc906b6d85800f3b2b6cf56a7357886cae1101727c1d6d12a61ef3e5861e290000092412dc906b6d85800f3861c4f56b3b3e1e2d8511e2a571ed675a1fd5fdd7b3bca90000092412dc906b6d85800f371c3cf56b18ca6e7b476e1bf54bb09e030f1c49eb5d903d0000092412dc906b6d85800f3a9d4cf56acf1adcf0c7b8399fdb62a9f11e42431366ef780000092412dc906b6d85800f3b2b6cf56a73578454f82d2d89fe3de012dd0c3ce44f0cf30000092412dc906b6d85800f3b2b6cf56a735783841224dade3f11a12ab26791516594670000092412dc906b6d85800f3b2b6cf56a73577f7ab552b4ddf246159ecfff96421455680000092412dc906b6d85800f3b2b6cf56a7357794a4925760ce431f508a9aef54fbdb9bb0000092412dc906b6d85800f3b2b6cf56a735775307e69959b138ca58fc2dc426ad59f310000092412dc906b6d85800f3b2b6cf56a7357744b221ac4d554ff5b87225ec7c858668d0000092412dc906b6d85800f3b2b6cf56a735770eee525fda0234e370145b6b59aa7f0ea0000092412dc906b6d85800f3b2b6cf56a7357714839e096101833772f424abaa87b133d0000092412dc906b6d85800f3b2b6cf56a735770b1af5763a94afff0f6dd60df9d57fc1f0000092412dc906b6d85800f3b2b6cf56a73577278047d974e23b236b4edaca61843c5610000092412dc906b6d85800f3b2b6cf56a735776dbee55d7658c3c36b1c2d0eb669eb3fa0000092412dc906b6d85800f3b2b6cf56a73577645600816ec5689a311052fe7a39cb6330000092412dc906b6d85800f3b2b6cf56a73577178eead61c0c8371c5772d24f5605ec130000092412dc906b6d85800f3b2b6cf56a73577439ee0a6e2f20f94ac29a472ad86fede20000092412dc906b6d85800f3b2b6cf56a735774ba09988e31b5d3b3c9c71ef9bb1707540000092412dc906b6d85800f3b2b6cf56a73577574c7be5dd1537e065a8945b745a1abe60000092412dc906b6d85800f3b2b6cf56a735773963bdd9f488f403efc30eb1aba05d5020000092412dc906b6d85800f3b2b6cf56a735776a54b0996393f64b00aebe4d32438dfd30000092412dc906b6d85800f3b2b6cf56a735777c4ec8f0ddfe72beee37e1d76cb83c2ba0000092412dc906b6d85800f3b2b6cf56a73577c3aff8ffb56ea02dcf66ff59a795d10890000092412dc906b6d85800f3b2b6cf56a73577f4a605d5184accb2079bda7caf4a5446f0000092412dc906b6d85800f3b2b6cf56a735787aede911f940634800e36828d1bcc537d432b48b8ce5dedbe)) (leaf (nat_lit 0x9240c51b3cb5227bacfceba3bf07ac5efbd8c318ff856ac1c48053b56cfd8d28cc10000092412dc906b6d85800f3b2b6cf56a735779239f869b156ae7db0611e6c0e0eda8d500000922e6a512326d88343b7cd32de7b8c80dac74a3b557439a61f9ead70dc56b3e28610000092367c936a4c023ea5ac7897ae6507da3daf8fb1d4f19b90133dd9219d68d6a96910000092412dc906b6d85800f3b2b6cf56a7357837ed38359513686fae7ee143718dba6d90000092412dc906b6d85800f3b2b6cf56a73578afc1917bc347a01f68471d55fae9974540000092412dc906b6d85800f3b2b6cf56a73578bc30d542826a927e25568dc992fc51c7800000923f5ca7326e590a55b9d0a6d9a99108554453bf2908be1ee004057acd581fb67420000092412dc906b6d85800f3b2b6cf56a7357866f0a0fd35177ded6b411ad54685ffc490000092412dc906b6d85800f3b2b6cf56a735783a6f74536cb8cb342e48b092c8b99f0c60000092412dc906b6d85800f3b2b6cf56a735786fbf7f2342c9efbeabb47ddf84c153d710000092412dc906b6d85800f3b2b6cf56a73578a8f30fab29b622afe75a14fa979f1c8690000092412dc906b6d85800f3b2b6cf56a73578a6d684e5fc9327426bd37732897eb36760000092412dc906b6d85800f3b2b6cf56a73578c4fa7e25bae57025ae5a355c3c779db1b0000092412dc906b6d85800f3b2b6cf56a73578b03b69392af9a255f0bb1c1c8dfad30f10000092412dc906b6d85800f3b2b6cf56a735789000fb920b63fbafa3089d91b8482e2850000092412dc906b6d85800f3a5020f56b1b145f293fdf59a764a4ba65410bc0ba968bbd0000092412dc906b6d85800f37dd9cf56b3527858ab543cb39a95138b64315dacffa71db0000092412dc906b6d85800f37ce40f56b4b6248ca9f81e3ba3cb470903d60e6a23cbd440000092412dc906b6d85800f378080f56b5d1a1bac504b4f14dbd6b7902e39224576da100000092412dc906b6d85800f33ec88f56b6dc2b3e161219ccd0a556a21bf813b7b2b05590000092412dc906b6d85800f315120f56b7b5d5b41c9087fa8b6ac5bd997f2450f00e6870000092412dc906b6d85800f30653cf56b851664383bbf0d38615af49be1879022054aa50000092412dc906b6d85800f307604f56b8e70739b2e5bda03a482638cfaac49aa586b4a0000092412dc906b6d85800f2fd234f56b93b2a94baab6714af6b2a66b2c2b68377c55d50000092412dc906b6d85800f2fc000f56b982b70c6196d19d9109dd2fbd1cd9638fd99180000092412dc906b6d85800f30ab58f56b9c58a34e0c74e513fa429cfef45819ce73c7a60000092412dc906b6d85800f3275fcf56ba04927743b787f2312075e8af88a32d75392c40000092412dc906b6d85800f349728f56ba2e7f8cb8546b609376c4df301c0976c6695570000092412dc906b6d85800f35b788f56ba40d397a5c316d9d9336e5a8cad4e82a94e1ab0000092412dc906b6d85800f357c00f56ba2819e743c6e68c9df74b87eb56aa4ef5b182a00000923cd19e3395da523f2c202774bac02ce0ff620ebf6a5b82285a2697c7d68d264e1e162c2724da869d3))) (leaf (nat_lit 0x543c263f625fe7fc08409a528d9b777340a75da4de5c0fb2148a2bdc4bea34ba5b4000005601948913481f3cfba9582e68b5a7097520add1b28560717359b03b377f66a755c0000058f5ddd6df615751fc3676be3442acf812c9838540ec02f912f0edca6f766d91f8a000005c2956c92ee81789543196c465be785fa6297074a95679a9009607642efa6fd9449000005f60f46f3da6e77877028f2d18e2f5d2b95842bd77eccfdb4d675549be31295f7b600000629c88b36dd8f040be7365faeb74b22fcf33a38aeb3e43aa6e9168ec81a821dc7d70000065bf23196917df157502e08a8d695c6841cf63622d3eb9ea85d0ea017efb68ba280000006901d90b5b9a873716e6484d8a4cad61ed716e4c4d046651873a97240e31e37f02c000006c20df599a717efe4c1f9e05aff16c2f19f806d903a77e12b959860a6b1fe18de1a000006f5dc0aded342a5957772fed08b76d9eaf3995ef956cdf58b08e001263b6b3f8aff0000072aad0555a9900a42a18e3f0911443d158f4070ca9aab0164df85e9c37dd0d793f80000075eac608cef6de2802fb22b9de1974a3d0362cdce0f53da1bdf5396248781b429960000078be6ccde2d738d876eff84685b5109115d2faf3964651fdfa4416fa08d0b2632e6000007b4875a14ef3b6fa5a76ad1b74e534391ea8a70fab5a8704a470454b8114d9f2b04000007ddec03635e0e44bd5f3824a3177875e320092c37a9cb91f495c376d7fb659cfd970000080607ca538d7a5a39ab652be2681b98ee6e7cebf8dd80ae0bfcf4b3d1b653cd6c100000082d89f95b225b4d8ded00195d5d1bbd6fc3a146b0343a089541888f2455545e6fcf000008521caffd6a5645cfbdb38c6ec5b41b5ce3de780a9d5419bf9b67f7f2692b96983b0000087571e3760ae37a2241953b83522aedf46ba6116e82e4cc24ac907b66a1ae156381000008980b93eaf64a9d7910c7f23dd5b9ecf2800533da66d8173155e1e5d4c385ce0fa0000008b9ab1927856c32b5a64c26d4d9add3ad74e60a9220b16ef83c89ce405d86395166000008d38b16c3bb0abc4e792345ff150a124ec448f3ea6c648a82bf15e223ea8f14cacf000008ea81584f0f09fa153be19200766f8bc89f593fde0a1dc1fceec68d117138aa0b0200000903002762095362912b8efbaf3789c7c87b95f1f276c6ca7fa635608759d12a0f1500000916fa0eb6931274fa1e28389a822af6eb3dbfaccf38e11afbacf9d0a2071b438542000009218601563e216f17bb4414af60396af782691f892283719ed7b86bbf05fb9987850000092412dc906b6d85800f3b2b6cf56a735774ee3c1d33e69101b872c36ce9603361ff00000923b80715e18e10e4a3abdb98a6fbd087b569206bcfb676c0d2d635ff63c0052f080000092412dc906b6d85800f3b2b6cf56a7357703d3235ecad8ec38d1de38e6a936b35e50000092412dc906b6d85800f3b2b6cf56a73576f24ef42c21f3dbd9d73131fb05090d92700000923d964a989a4cfe7fad1cad1c0055b3eeaeab6477114fa1e2eed1529d56c0313f10000092412dc906b6d85800f3b2b6cf56a7357787dce6ef280b6db8553118eb07bdb857c7f9a3c2bccf2e5e8)))))) (node (node (node (node (node (leaf (nat_lit 0x9240c51b3cb5227bacfc61b2bf07aaee2058c318ff856ac1c48053b56cfd8d28cc10000092412dc906b6d85800f330050f56a5ddc707dce6ef280b6db8553118eb07bdb857c00000923d964a989a4cfe7fac9e235c00546f46eeab6477114fa1e2eed1529d56c0313f10000092412dc906b6d85800f33ab38f56a60426b24ef42c21f3dbd9d73131fb05090d9270000092412dc906b6d85800f341dd0f56a6167703d3235ecad8ec38d1de38e6a936b35e500000923b80715e18e10e4a3a53570a6fbbf9f6d69206bcfb676c0d2d635ff63c0052f080000092412dc906b6d85800f34d9e0f56a636154ee3c1d33e69101b872c36ce9603361ff000009218601563e216f17bb3e0e1360395be2ce691f892283719ed7b86bbf05fb99878500000916fa0eb6931274fa1e22688a822ae896f5bfaccf38e11afbacf9d0a2071b43854200000903002762095362912b8978f73789ba38ff95f1f276c6ca7fa635608759d12a0f15000008ea81584f0f09fa153bdc7e64766f7f1f03593fde0a1dc1fceec68d117138aa0b02000008d38b16c3bb0abc4e791ecf03150a06b52448f3ea6c648a82bf15e223ea8f14cacf000008b9ab1927856c32b5a6483530d9adc90e50e60a9220b16ef83c89ce405d86395166000008980b93eaf64a9d7910c461e1d5b9e331280533da66d8173155e1e5d4c385ce0fa00000087571e3760ae37a224191e393522ae4e577a6116e82e4cc24ac907b66a1ae156381000008521caffd6a5645cfbdb07a7ac5b412fe8bde780a9d5419bf9b67f7f2692b96983b0000082d89f95b225b4d8decfd62cd5d1bb5ceefa146b0343a089541888f2455545e6fcf0000080607ca538d7a5a39ab62cfa2681b9209b27cebf8dd80ae0bfcf4b3d1b653cd6c10000007ddec03635e0e44bd5f3625bb17786fbdec092c37a9cb91f495c376d7fb659cfd97000007b4875a14ef3b6fa5a7691e874e533e19e28a70fab5a8704a470454b8114d9f2b040000078be6ccde2d738d876efe06f85b5104339d2faf3964651fdfa4416fa08d0b2632e60000075eac608cef6de2802fb0e0e1e19745eec762cdce0f53da1bdf5396248781b429960000072aad0555a9900a42a18d2d551144395a674070ca9aab0164df85e9c37dd0d793f8000006f5dc0aded342a59577721e1c8b76d6b8db995ef956cdf58b08e001263b6b3f8aff000006c20df599a717efe4c1f91eb6ff16c03203806d903a77e12b959860a6b1fe18de1a000006901d90b5b9a873716e63e134a4cad3cac716e4c4d046651873a97240e31e37f02c0000065bf23196917df157502d8db0d695c4a094f63622d3eb9ea85d0ea017efb68ba28000000629c88b36dd8f040be73606deb74b2180473a38aeb3e43aa6e9168ec81a821dc7d7000005f60f46f3da6e77877028b2318e2f5c09a9842bd77eccfdb4d675549be31295f7b6000005c2956c92ee81789543193dce5be78528e297074a95679a9009607642efa6fd94490000058f5ddd6df615751fc3674fab442acefacc9838540ec02f912f0edca6f766d91f8a000005601948913481f3cfba9575f28b5a7056c20add1b28560717359b03b377f66a755c1dd1b5e54c3d61fd)) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a73577f7e5a645c60e178996eae6cd86edb015c00000923cd19e3395da523f2c7cdab4baad5b98bf620ebf6a5b82285a2697c7d68d264e10000092412dc906b6d85800f3b2b6cf56a73577a743c6e68c9df74b87eb56aa4ef5b182a0000092412dc906b6d85800f3b2b6cf56a7357797a5c316d9d9336e5a8cad4e82a94e1ab0000092412dc906b6d85800f3b2b6cf56a73577ccb8546b609376c4df301c0976c6695570000092412dc906b6d85800f3b2b6cf56a73577b743b787f2312075e8af88a32d75392c40000092412dc906b6d85800f3b2b6cf56a7357774e0c74e513fa429cfef45819ce73c7a60000092412dc906b6d85800f3b2b6cf56a735774c6196d19d9109dd2fbd1cd9638fd99180000092412dc906b6d85800f3b2b6cf56a7357754baab6714af6b2a66b2c2b68377c55d50000092412dc906b6d85800f3b2b6cf56a7357739b2e5bda03a482638cfaac49aa586b4a0000092412dc906b6d85800f3b2b6cf56a735774383bbf0d38615af49be1879022054aa50000092412dc906b6d85800f3b2b6cf56a73577741c9087fa8b6ac5bd997f2450f00e6870000092412dc906b6d85800f3b2b6cf56a735773e161219ccd0a556a21bf813b7b2b05590000092412dc906b6d85800f3b2b6cf56a735773ac504b4f14dbd6b7902e39224576da100000092412dc906b6d85800f3b2b6cf56a735774ca9f81e3ba3cb470903d60e6a23cbd440000092412dc906b6d85800f3b2b6cf56a7357758ab543cb39a95138b64315dacffa71db0000092412dc906b6d85800f3b2b6cf56a735773293fdf59a764a4ba65410bc0ba968bbd0000092412dc906b6d85800f3a9010f569e492b9000fb920b63fbafa3089d91b8482e2850000092412dc906b6d85800f391ad4f569fc9fef03b69392af9a255f0bb1c1c8dfad30f10000092412dc906b6d85800f376784f56a1124004fa7e25bae57025ae5a355c3c779db1b0000092412dc906b6d85800f3543b4f56a2110ea6d684e5fc9327426bd37732897eb36760000092412dc906b6d85800f33ef28f56a2d5c4a8f30fab29b622afe75a14fa979f1c8690000092412dc906b6d85800f3286e8f56a36ceaafbf7f2342c9efbeabb47ddf84c153d710000092412dc906b6d85800f319e20f56a3eedd3a6f74536cb8cb342e48b092c8b99f0c60000092412dc906b6d85800f30b66cf56a4534966f0a0fd35177ded6b411ad54685ffc4900000923f5ca7326e590a55b91d5a19a98e6aa44453bf2908be1ee004057acd581fb67420000092412dc906b6d85800f304288f56a4d8ecbc30d542826a927e25568dc992fc51c780000092412dc906b6d85800f3110bcf56a517396fc1917bc347a01f68471d55fae9974540000092412dc906b6d85800f319150f56a5483ef7ed38359513686fae7ee143718dba6d90000092367c936a4c023ea5abe43fae650615a0af8fb1d4f19b90133dd9219d68d6a969100000922e6a512326d88343b739e09e7b8adb74c74a3b557439a61f9ead70dc56b3e28610000092412dc906b6d85800f32203cf56a5aab99239f869b156ae7db0611e6c0e0eda8d5bc092f9ecb87de12))) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a7357780966f47a90ab9a978e437c17ec7322950000092412dc906b6d85800f3b2b6cf56a735777aede911f940634800e36828d1bcc537d0000092412dc906b6d85800f3b2b6cf56a73576f4a605d5184accb2079bda7caf4a5446f0000092412dc906b6d85800f3b2b6cf56a73576c3aff8ffb56ea02dcf66ff59a795d10890000092412dc906b6d85800f3b2b6cf56a735767c4ec8f0ddfe72beee37e1d76cb83c2ba0000092412dc906b6d85800f3b2b6cf56a735766a54b0996393f64b00aebe4d32438dfd30000092412dc906b6d85800f3b2b6cf56a735763963bdd9f488f403efc30eb1aba05d5020000092412dc906b6d85800f3b2b6cf56a73576574c7be5dd1537e065a8945b745a1abe60000092412dc906b6d85800f3b2b6cf56a735764ba09988e31b5d3b3c9c71ef9bb1707540000092412dc906b6d85800f3b2b6cf56a73576439ee0a6e2f20f94ac29a472ad86fede20000092412dc906b6d85800f3b2b6cf56a73576178eead61c0c8371c5772d24f5605ec130000092412dc906b6d85800f3b2b6cf56a73576645600816ec5689a311052fe7a39cb6330000092412dc906b6d85800f3b2b6cf56a735766dbee55d7658c3c36b1c2d0eb669eb3fa0000092412dc906b6d85800f3b2b6cf56a73576278047d974e23b236b4edaca61843c5610000092412dc906b6d85800f3b2b6cf56a735760b1af5763a94afff0f6dd60df9d57fc1f0000092412dc906b6d85800f3b2b6cf56a7357614839e096101833772f424abaa87b133d0000092412dc906b6d85800f3b2b6cf56a735760eee525fda0234e370145b6b59aa7f0ea0000092412dc906b6d85800f3b2b6cf56a7357644b221ac4d554ff5b87225ec7c858668d0000092412dc906b6d85800f3b02f0f58aefc961307e69959b138ca58fc2dc426ad59f310000092412dc906b6d85800f304a00f580cdb3d94a4925760ce431f508a9aef54fbdb9bb0000092412dc906b6d85800f3b0bdcf579787e177ab552b4ddf246159ecfff96421455680000092412dc906b6d85800f217c6cf56cbd740f841224dade3f11a12ab26791516594670000092412dc906b6d85800f315c1cf56b0b21c854f82d2d89fe3de012dd0c3ce44f0cf30000092412dc906b6d85800f3b2b6cf56a735770f0c7b8399fdb62a9f11e42431366ef780000092412dc906b6d85800f3b2b6cf56a7357727b476e1bf54bb09e030f1c49eb5d903d0000092412dc906b6d85800f3b2b6cf56a7357722d8511e2a571ed675a1fd5fdd7b3bca90000092412dc906b6d85800f3ae390f56994a1106cae1101727c1d6d12a61ef3e5861e290000092412dc906b6d85800f39e0f8f5697cb3b564eed2b0c22e19a045b6dad66d2292b20000092412dc906b6d85800f3b2b6cf56a73577bb1a12fce2d7baebc8ea8fa2e1edd0f4f0000092412dc906b6d85800f3b2b6cf56a73577d483cc649c14f35059cb30eaea2b489ea0000092412dc906b6d85800f3b2b6cf56a735783b0e6a107e0be3596fe23a09f4fbe5c5a0000092412dc906b6d85800f3b2b6cf56a735781af1762057ed37bbfc5779627d385bdd25a40a9584ad25a27))) (node (node (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a73576fc3ac82f3622c97540abc7d046efc60af0000092412dc906b6d85800f3b2b6cf56a735770fd9d818cf62c073b140aa1008df4de880000092412dc906b6d85800f3b2b6cf56a73577483387535d28cb815dcb485df903e5a1f0000092412dc906b6d85800f3b2b6cf56a735774aae78c3543151c7609f01bc290c61ac40000092412dc906b6d85800f3b2b6cf56a735777501a809996ea89e0e66f508385d231260000092412dc906b6d85800f3b2b6cf56a73577543aa6d6afbcd684b64fa08097175f5ac0000092412dc906b6d85800f3b2b6cf56a73576f0ad0770d47c5bdad85010ed8fbe062b70000092412dc906b6d85800f3b2b6cf56a7357680061b3f989d11a00fc2f10492f8778db0000092412dc906b6d85800f3b2b6cf56a735765703856683ea8f43a81e9638a19f858e60000092412dc906b6d85800f3b2b6cf56a73576771fa541c6b01fa8a13ea6bb837af1f550000092412dc906b6d85800f3b2b6cf56a735768e297310925ab9700b3950c499f19d6e00000092412dc906b6d85800f3b2b6cf56a73576703537ba113bbcc5597c728e0d16a29c50000092412dc906b6d85800f3b2b6cf56a7357637fc9dc12519d70b4e80bced239573b410000092412dc906b6d85800f3b2b6cf56a7357630766b0e1958f406c765714a77b4cfed20000092412dc906b6d85800f3b2b6cf56a735763e0dc10ddd6ab5c14d35fb28740becb000000092412dc906b6d85800f3b2b6cf56a735762a338e13d8e2ff18c5ff7860ca1b933a10000092412dc906b6d85800f3b2b6cf56a735765be3e01f4f86008d2e2ff1eaad299b9330000092412dc906b6d85800f3b2b6cf56a735766dd2e15a0e29aef107307aa7e2a39a7500000092412dc906b6d85800f3b2b6cf56a73576dfc25131299e1cc31a7aa5319a6471c0a0000092412dc906b6d85800f3b2b6cf56a735771487936d35fdfa0ac2827bcd6970c4af30000092412dc906b6d85800f3b2b6cf56a73576e0fcb24ade20b47daa61b4e725b65a82a0000092412dc906b6d85800f3b2b6cf56a73577041e122c878098fa7e8bc4e4acd5776660000092412dc906b6d85800f3b2b6cf56a73577344d2a733c1f4929a7d5f764627583a840000092412dc906b6d85800f3b2b6cf56a7357707995473f5b9717d4c4319985212c29550000092412dc906b6d85800f3b2b6cf56a7357737e35332e14613b4efba4fd34398f04f00000092412dc906b6d85800f3b2b6cf56a735773797923bf94dfd1de3bad6c1b3ecdd9a20000092412dc906b6d85800f3b2b6cf56a73577713193d5f2ed19be8fbfdf62d678446ff0000092412dc906b6d85800f3b2b6cf56a73577943c0f28aa2ee5857580701a23b4635f50000092412dc906b6d85800f3b2b6cf56a7357779baa7d72375fbc6b1e5f559001fe6d760000092412dc906b6d85800f3b2b6cf56a7357782c0116d91d7a82a24c2710a0654edf210000092412dc906b6d85800f3b2b6cf56a7357793db231879d74591e25395061b4f114810000092412dc906b6d85800f3b2b6cf56a7357775ebea1471da30f407f90fc0a433f166ff8782311ca1cd63c)) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a7357617a1fa5ce69c9d1832570da8cf904af410000092412dc906b6d85800f28da3cf56afe581d3a4745f19c46cbb342ad9b7938b179070000092412dc906b6d85800f3a30a4f56a2b0944af2052f021e39238463176596f2811620000092412dc906b6d85800f3b2b6cf56a73576592ddf74aae375fd132d671e6d501598a0000092412dc906b6d85800f3b2b6cf56a735763242ccb0154fdf9413c40a3cff155f7290000092412dc906b6d85800f3b2b6cf56a7357613ec5f6f67c29846fd13e969293650b320000092412dc906b6d85800f34eb08f56a5c03c787d2903ffabb172f7413519bac21c11d0000092412dc906b6d85800f3a69e0f56a8a5164d3c0192e9dd97119829ac5e1efef1fa20000092412dc906b6d85800f3b2b6cf56a735762f66cc2015af0fb8f3518844c708dd2110000092412dc906b6d85800f3b2b6cf56a73576283641df98daa397a304c00542b256c010000092412dc906b6d85800f3b2b6cf56a73576090d24e1bdf5c1e82543cab95f787f8c80000092412dc906b6d85800f3b1cdcf56ad208a4d5ff51cbb007add585831108211211ab0000092412dc906b6d85800f39f590f56ae1cbd4227e0166f7e62b9a5a623759551c57170000092412dc906b6d85800f3b2b6cf56a73575c1777f2d33ad656ea13b02a05006754bb0000092412dc906b6d85800f3b2b6cf56a73575a7b28a91a3984ff43654db684e3e345c60000092412dc906b6d85800f351da4f56b2493cb010779a85f5b32c44f921396bc6254400000092412dc906b6d85800f3783b8f56b3d72692945c1fb7edb99661ad501ac4960e3a00000092412dc906b6d85800f3a0934f56b207c007da298d4f75a22149fdb707879eb2f350000092412dc906b6d85800f3b2b6cf56a73576378e5038b8870238d0e268c3adb4235e80000092412dc906b6d85800f3b2b6cf56a735765188c50a1e5d24ccc1a5b5db389a05d8d0000092412dc906b6d85800f39db28f56a46f979a12ce87538e50d710ff6ea72acce5dcd0000092412dc906b6d85800f3b2b6cf56a7357636f7d4ee6c385e9b02bdc8ec38acd082a0000092412dc906b6d85800f3b2b6cf56a735763c1bbbaae42fc0ad14b2233dcebd20f840000092412dc906b6d85800f3b2b6cf56a735764d7ddff9a2befa5a2cb272503c5f1545b0000092412dc906b6d85800f3b2b6cf56a7357662010adb2a45063ffbd60e798c2fb2d850000092412dc906b6d85800f3b2b6cf56a7357679d5183e06ff87248e4d91793fac5af470000092412dc906b6d85800f3b2b6cf56a73576947044a2a7de43b6a020021cdb08a5aca0000092412dc906b6d85800f3b2b6cf56a73576b646c29bcd584f819a1fbf0699e5844e10000092412dc906b6d85800f3b2b6cf56a73576d6766ee7b2f939f167e4b0227eb03834f0000092412dc906b6d85800f3b2b6cf56a73576ffb44958180982621677b598c61ea2b530000092412dc906b6d85800f3b2b6cf56a735772ccfc57d9aea09072e8de0050202892ee0000092412dc906b6d85800f3b2b6cf56a735770930fb7b2e5bc2e372682ccc53f4d1a6696af9ccb49675251))) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a735751192ff9918230e98a3010107fa0bc6a140000092412dc906b6d85800f3b2b6cf56a735751b28c634e3f04cda7126f278c9b2a1b6f0000092412dc906b6d85800f3b2b6cf56a7357572e39098bf9a057fbb2e3470febf552f70000092412dc906b6d85800f3b2b6cf56a735760522b0d1db43943f01e204c5820b356070000092412dc906b6d85800f3b2b6cf56a73575e2a17d932245836fe94bf6d8762fd79450000092412dc906b6d85800f3b2b6cf56a7357618e71344fdb862a2c00016777b3657e040000092412dc906b6d85800f3b2b6cf56a73576320782cd646a633c36adca44cdc635c7e0000092412dc906b6d85800f3b2b6cf56a735767022870b85077cf7f939f9d0341bcd8010000092412dc906b6d85800f3b2b6cf56a735763a7feeaa9cc7301b01b9605d1d84dc2790000092412dc906b6d85800f3b2b6cf56a735766175e9de240a346e5622e9b01173684c30000092412dc906b6d85800f3b2b6cf56a7357645f1062726debd21a5ea644b0213e59c90000092412dc906b6d85800f3b2b6cf56a7357697909ff866c39a4c888265e4ffc6dad760000092412dc906b6d85800f3b2b6cf56a73576c43fd5db94887c209eb1486311abc0f840000092412dc906b6d85800f3b2b6cf56a73576d0e5c9609702c5e8f7edd2b8fb8153a760000092412dc906b6d85800f3b2b6cf56a735769e2e71bdb333758113962decaf8dce0f00000092412dc906b6d85800f3b2b6cf56a7357684e99551ae44d8bd43af06b79d1ded5f70000092412dc906b6d85800f3b2b6cf56a73576c95e38fa1894c190e29e993396150429e0000092412dc906b6d85800f3b2b6cf56a73576c3aaa6536c8bf2dbc7b2fa6e3a21a40530000092412dc906b6d85800f3b2b6cf56a735768bd9c4f194fb1932fae5c79ec341708890000092412dc906b6d85800f3b2b6cf56a73576417c905e048deebebb948e92aa428222a0000092412dc906b6d85800f3b2b6cf56a73576122971abacb7fba2f4ff36e008e49983b0000092412dc906b6d85800f3b2b6cf56a7357603dc56198e7d654e0acd50af42e7c78110000092412dc906b6d85800f3b2b6cf56a73575ed7552800c861a63d5759d7660fa6d8430000092412dc906b6d85800f3b2b6cf56a73575dded28cb478c8fb613869742b46141d0c0000092412dc906b6d85800f3b2b6cf56a735762fa69fc1f593a19d020b2240f41e870970000092412dc906b6d85800f3b2b6cf56a73576342ec9b73679f79328c988961640144df0000092412dc906b6d85800f3b2b6cf56a735766d240e87362a274ce71a46db9c8e91fc00000092412dc906b6d85800f3b2b6cf56a7357677fa2fcc206fd71157fca6d3fb30fad940000092412dc906b6d85800f3b2b6cf56a73576742b41860a68ffcb1f9078fe5c9fe50610000092412dc906b6d85800f3b2b6cf56a735766b2623e53c430d605cdef585659161cee0000092412dc906b6d85800f3b2b6cf56a73576671f3591e0115fc8a786629cca2bea2460000092412dc906b6d85800f3b2b6cf56a7357628df29ee02e234618809f0d3bc6b041fc34e71684c8b1ce66)))) (node (node (node (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a7357609b3029599efd803617a6d599737bf4510000092412dc906b6d85800f3b2b6cf56a735763beb132b4105c9d0d997418e036a1ba390000092412dc906b6d85800f3b2b6cf56a735766020b34458bddda1b1352f0ba733b9c340000092412dc906b6d85800f3b2b6cf56a735769054996be4e49c608701707c3715efcb90000092412dc906b6d85800f3b2b6cf56a735769f225c1aca9527701327b6cf9738800c30000092412dc906b6d85800f3b2b6cf56a735769762ec38dc92b546a4f053faef254cb120000092412dc906b6d85800f3b2b6cf56a7357691cb28f583707425f6a4084f7dcb552d70000092412dc906b6d85800f3b2b6cf56a73576a4fbe37835cc9c41e91d8048d9c9ce73d0000092412dc906b6d85800f3b2b6cf56a735764c321fec13d7fa9818d969c6e0260547e0000092412dc906b6d85800f3b2b6cf56a73576169d058c92d015f518559f38401403d6b0000092412dc906b6d85800f3b2b6cf56a73575aa8b3301103cd7984386dbff4e53e24f80000092412dc906b6d85800f3b2b6cf56a73575c69f0853722ca704bf21f5a3ad626c58c0000092412dc906b6d85800f3b2b6cf56a73575fb1c21c072156b565a18809c3c142c2930000092412dc906b6d85800f3b2b6cf56a7357604905fc41285b9aac835c78fb1cdb7b550000092412dc906b6d85800f3b2b6cf56a73575e49782833505e4e0291450e305c5dc4940000092412dc906b6d85800f3b2b6cf56a735762bef798a4902009e620f30b29db6daeb20000092412dc906b6d85800f3b2b6cf56a735768ae80ca5834df931fdbb637e0e69d936c0000092412dc906b6d85800f3b2b6cf56a735767b48c39bdd779475ebc9fc3014e105b3f0000092412dc906b6d85800f3b2b6cf56a735763a6df329231b6424b8919675f6bd742e80000092412dc906b6d85800f3b2b6cf56a735763debc9520e66100824bca0f10ded375250000092412dc906b6d85800f3b2b6cf56a735763fe914357a7db07fda0129260b2384c6e0000092412dc906b6d85800f3b2b6cf56a7357671b2379743788ab4cec2f6a4e46c504fe0000092412dc906b6d85800f3b2b6cf56a735766c5f76c78e6cbe71561755c588b756b780000092412dc906b6d85800f3b2b6cf56a735760297123f1e7da6e247de20721ccc52e880000092412dc906b6d85800f3b2b6cf56a735760ba842d5e0fe59aee9e2bb60171a847e10000092412dc906b6d85800f3b2b6cf56a73575bdbd90053e8505e33883849e8d1b585f90000092412dc906b6d85800f3b2b6cf56a73575b35f2249ecd8c5cb142153a73981f0d9f0000092412dc906b6d85800f3b2b6cf56a73575b8147abcf1a75102d83ca7eed32e4b2980000092412dc906b6d85800f3b2b6cf56a73575994df98c6c19b38bc890dd6f95d14a0db0000092412dc906b6d85800f3b2b6cf56a7357587068e5ffaf36f8b6be8f5036061c5af20000092412dc906b6d85800f3b2b6cf56a735757cb007377ef73de5d9de4373ca91f50f30000092412dc906b6d85800f3b2b6cf56a73575558774a0d62020d57101a470faad891e7d31e903e47fc4a7b)) (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a735753ad7a7d1ccf40f483aa988b4394b5f5300000092412dc906b6d85800f3b2b6cf56a735752cbdcbfb3a7e2b798a0d3625e9c5566ba0000092412dc906b6d85800f3b2b6cf56a735753bfe672f3abeaeb01e16af39ad164d8950000092412dc906b6d85800f3b2b6cf56a735753d55c7095b5b28580889f58864eb333040000092412dc906b6d85800f3b2b6cf56a735756ba3683cfcafd5b9b0104a1b3d5626b0f0000092412dc906b6d85800f3b2b6cf56a7357584b728fce3ecf3727f3420de21fb345f90000092412dc906b6d85800f3b2b6cf56a73575a209c60335b866a3fbc1db173e3c073630000092412dc906b6d85800f3b2b6cf56a73575948b81ecdcca746dc221e3b6ad9f3a81e0000092412dc906b6d85800f3b2b6cf56a735755ab9fd03ac6cc5419f79334a5525fd1ac0000092412dc906b6d85800f3b2b6cf56a735750d1bba86cf861e84f329914c7b6ceda960000092412dc906b6d85800f3b2b6cf56a7357500f44a40026c07b269b19be6fcb591ed80000092412dc906b6d85800f3b2b6cf56a73574f7061a548176203bc322c3479a86b62090000092412dc906b6d85800f3b2b6cf56a73574f0cb524e3fbaac5491f9aeb3c612d1c4e0000092412dc906b6d85800f3b2b6cf56a73575234cbdd39ff834af7d427904df359d84b0000092412dc906b6d85800f3b2b6cf56a73575705f70a2812b17178a15b4f803923145f0000092412dc906b6d85800f3b2b6cf56a735758431000b78a458ab062f7d8d1b849ac350000092412dc906b6d85800f3b2b6cf56a735757c26c66fa55537a964bb4e0700ab2ec360000092412dc906b6d85800f3b2b6cf56a73575784ed69b5bc3239e8696835858488f48d0000092412dc906b6d85800f3b2b6cf56a735757ab73bc1357a44eb807488d13610f68640000092412dc906b6d85800f3b2b6cf56a7357564de0d8afc539702ff2db95956b9171960000092412dc906b6d85800f3b2b6cf56a735752353930daa154a23d792140871bafb6bb0000092412dc906b6d85800f3b2b6cf56a735755463ce94081ec70f546ae4bb382f359b30000092412dc906b6d85800f3b2b6cf56a7357581e90fd6fe55968dd8e233a38cc14ea240000092412dc906b6d85800f3b2b6cf56a735757c518d8609416665da84496e9cb38fa040000092412dc906b6d85800f3b2b6cf56a735758f6177ce8aea87d5b302dab53d6ddd2f90000092412dc906b6d85800f3b2b6cf56a735758e45096e1ba5ed0737a7018bbbbaa82a50000092412dc906b6d85800f3b2b6cf56a73575c39a550d29b234cc40647658247ba85230000092412dc906b6d85800f3b2b6cf56a7357606d7039e7d2a77c48be9ab67799183d1e0000092412dc906b6d85800f3b2b6cf56a7357625591fa4281dc4e00f209acb71246ac900000092412dc906b6d85800f3b2b6cf56a73576421bc49ef3826d8f115ede5a674a00ac00000092412dc906b6d85800f3b2b6cf56a7357634bb2a308dab3347a4398d40c2db9ba5e0000092412dc906b6d85800f3b2b6cf56a735762797cb7a44b152b2c5ff4f2c7240b2516715609f7c746c690))) (leaf (nat_lit 0x9240f21a44ffe80c269af5f7f0671a79eb7bb6ae3f20847c35041ac1f98b9b897e70000092412dc906b6d85800f3b2b6cf56a73575539dda05c96efb50c2f8b760c8a84fe850000092412dc906b6d85800f3b2b6cf56a735758ad05eec5d5eb3774776a1e09540d35990000092412dc906b6d85800f3b2b6cf56a73575665a965ab882a1995bc43781b1893f4cd00000923cec96384d60134bba0feba58d68c485e1ab732e909126fae5b175b1de0e7537f0000092412dc906b6d85800f3b2b6cf56a73575991f831204aba1f5dab8a38c0196e4ba30000092412dc906b6d85800f3b2b6cf56a73575c8cd2b1cb17fe33f8e4bdf3386d1514570000092412dc906b6d85800f3b2b6cf56a73575cb4a7ba3f43781ddd2b4546824d298e3a0000092412dc906b6d85800f3b2b6cf56a73575e2bd05370bf397bbcb27ddfd6b62cb9100000092412dc906b6d85800f3b2b6cf56a73575ca3420b6f4a6d91283f519e738f5917720000092412dc906b6d85800f3b2b6cf56a7357583cfdc0fbc6c30be6443cf2f6e0bb38450000092412dc906b6d85800f3b2b6cf56a73575443a08764b9435983339d27ac5377c5f70000092412dc906b6d85800f3b2b6cf56a735751c31bcc823f16a32bd6813cbcae17e9f8000009240e3a925479a7c2e74a0b817ccadfeea7d9bf61cd86f38b801a3f448bc9187ed20000092412dc906b6d85800f3b2b6cf56a73574ef07fbf3c2b63eb6a02c52486d64e4e740000092412dc906b6d85800f3b2b6cf56a73574f03cabaa2ddedbef1182f7e560a02eca00000092412dc906b6d85800f3b2b6cf56a73574eb95b1c53b89ad883013d079cedfa621b0000092412dc906b6d85800f3b2b6cf56a73574ed51146c1261df678971e756fefddc3c70000092412dc906b6d85800f3b2b6cf56a73574cea4059af64f4f2729cac0d0272e0af750000092412dc906b6d85800f3b2b6cf56a73574af5003349bf61e0eaee7687142bcb1a980000092412dc906b6d85800f3b2b6cf56a73574ae0f45bf434dcec0ba9324cb778a47a570000092412dc906b6d85800f3b2b6cf56a73574b6b8b1999f0cf5f229392844b066d10c00000092412dc906b6d85800f3b2b6cf56a73574cdcb8da597ad1055755eb97e9318ad17b0000092412dc906b6d85800f3b2b6cf56a73574a7ba4ec47b103c5deef710655039bb9680000092412dc906b6d85800f3b2b6cf56a73574d52de16a0e6de9efbc76780aa2fa7951b0000092412dc906b6d85800f3b2b6cf56a7357509435a55aa0369410d6a30530115a489e0000092412dc906b6d85800f3b2b6cf56a73574fc1ec9e8152cfddf6523036c986c4173a0000092412dc906b6d85800f3b2b6cf56a73574feb37f54dcfc0496c3b5b4cb12234ba8b0000092412dc906b6d85800f3b2b6cf56a73575082117298aaa3830e57594251b4d223060000092412dc906b6d85800f3b2b6cf56a735750e9bcb0f75a50384d2a80c95d8d54a2e30000092412dc906b6d85800f3b2b6cf56a735751fe06c4fb0a6ce7216674884cc36717ec0000092412dc906b6d85800f3b2b6cf56a735752b41dfcdb2264979f485507f43ac6bbc20f8d83b1469142a5))) (node (node (leaf (nat_lit 0x92412dc906b6d85800f3b2b6cf56a73576487aa01d7a2d8c3504d9574ae829172d4000009240a3711182c817115bdf3ef6119ed2bce5e7801c79a8c24835688fedf60408cf20000092412dc906b6d85800f3b2b6cf56a735764dfd0014dd974fe4531f94677d3d4eaf40000092412dc906b6d85800f3b2b6cf56a735761615b178205c833af662f839bfc1058cf0000092412dc906b6d85800f3b2b6cf56a73575e033d3ceba25d974730f8401122a7648e0000092412dc906b6d85800f3b2b6cf56a73575d934d6532498df38623f0129e4a4442310000092412dc906b6d85800f3b2b6cf56a73575d12cb7c2a182814cf40abcde8c02106e70000092412dc906b6d85800f3b2b6cf56a73575f3116ba27619fefb065697f28876487070000092412dc906b6d85800f3b2b6cf56a73575ea36ab8c432d7536e1ff5bae2a1003eb70000092412dc906b6d85800f3b2b6cf56a73575e1d2be26291cf1d387f89a5cb833caa750000092412dc906b6d85800f3b2b6cf56a73575dca88de512a7623fff1e974b59eec83de0000092412dc906b6d85800f3b2b6cf56a73575c4d12f042ef6415942066666d0a35916f0000092412dc906b6d85800f3b2b6cf56a73575aa853e3c17685cc0f486a9189d960fe830000092412dc906b6d85800f3b2b6cf56a735757b2f31d24e8fa99422df792b9ea990c9f0000092412dc906b6d85800f3b2b6cf56a735756600dd4a2bb777d3c57c342b3a3715ba90000092412dc906b6d85800f3b2b6cf56a735755714a2de8993fdfa1ed3af01d141cad7f0000092412dc906b6d85800f3b2b6cf56a735755d9d7264a1d1ad3e6160123cdc5ea6b030000092412dc906b6d85800f3b2b6cf56a735755a8d1f4c6ec648e1d6fab89d1cbdf8d280000092412dc906b6d85800f3b2b6cf56a73575478b5d6cc5a39df4a36483503c12735330000092412dc906b6d85800f3b2b6cf56a73575483dd77886603f8298c46a27a0717379f00000923df9a219a830389f203874a64178568f9de5e843602adf7833cd77737d2328a8800000923b837d13c746c8a11a1643415bfdb40bc66df62e9545ff9afc4370d53b718499e00000923bb46218c333d9351754dd9ab4ee7998b2df145d549dc15d0666c2a5542ef801a0000092412dc906b6d85800f3b2b6cf56a73574e99afa37086e87a64f8f5d63d0ce3dc98000009240261481ff279c2125e8c4ce116f7d5235cc85a1d8828b1df0aa63211e7c8bf83000009240261481ff279c2125e8c4ce116f7d524351b994bc99994884468fec2e0ba7d3700000923d2190440cb01598fe4053fc11723d2aaea1678fa573d26075879993de8cecd6b00000923c55826d459ed00d48a7fc13dab863a51095dbc0ea0e4a23aa52eb9589b54593f00000923b248f491149039add6170deef8c289cd2c21b545571c1ecb554981bddeb7ae3f0000092412dc906b6d85800f3b2b6cf56a735759ad8308746cf988a1d7e01d1109e6eb850000092402b60a31d627479344767c7939ff5882db678fb43aa0e3bf35c9c2fc3c05d3eb00000924124724261040d6fae848f5b4967e0dbb666d41c747e83cedadbcabf841e8821fadc4fd6ac5dbbeba)) (leaf (nat_lit 0x8e18d8eaf1e0bd3bfb052680965bc94512f7f9d2d279bfde0a19d2354792833fa2c000008e7ae1db7b3fcc9e1c84e8802c6afa9af4930971687bb32f763169d3ff4685266e8000008ec458477d465d3c3c2f76c2ac356c47fca3a06a5efac23a7a8eac9ee5d0b932954000008ee481c54b65e5721dbe361ab5218a6ec4553081235bebd530468a1a9dc295c9065000008ed5c020a608f744ac9dc1a50cbe72e2aa27013b87dbb019973c1ae8fd777929294000008ea6d8d7761ecdb302778a343a2fe94048e5d4fc1c044fd0839689e4965959472c3000008e95871b3e5d143cab3b774757d01c4f7eaf3566ac0d7f87a4b6cf9f2d236f5d8dd000008e766613d56ad649053ff4c4d53fb542ca076ab6c7e5297f296df53b6964b1cefe4000008e41c9b59f6b7b50329efdf11831f5808be297d065412692f17ba8b5194631276e0000008e0158fb840c7cb24b54d5fe14daf8a1737ee984385ae9a4e3ca02dda723c3d9507000008e2d84e9c90c147abe5ab4cecd9834046976a93cca15d0389b90b17fd3c3360a3f4000008eab33b67f244e9c22e40ad7878e9dc5425a86f45edd5a1d7312f7c5c7081ec0049000008f3aa34d9817bdc052a661e5a01474049377e3c1ae99a12c938910a166369d1377d000008fa84b13157a9077486cc487320198f2b8e4e6d97b01f1b3b8300248cadd730f29a000008fefadf458d513acf42c44fe4ae3b96ec608747844c79d51dc99c8f071ae731e4e9000009034a352dee30ba0deecc53c57572afcdde7fee4b98472886789ce7a2112f4b0ccc0000090a73c30199fe7f705a5378168cdd729617c0094e9ef97899e67596e754ec91e1750000090e08489c1212751d0b23dc696554f4b178604ddd4e66560fd017b07d635e68222700000910b833c105f7d52b14731eaf11255246caf80b557f0ef38990dbb1b3c615033417000009123eed289e253f4a545654e6f0b29303eaa25cfc499d08573c9a0e8dc013e8f098000009132dc604d5a82a4f1f33b3498a397feaa7852976f182e007ff4c75a7322a434b2e000009142c1631d4118383bba442d1f98893ede845b0d5afb608ba67ce85b36e01cfaa7700000913bfb090b55250f0e8206ae20eb2474f81d2188acda36dd58f05b0f577f20e67120000091347d63d8536a4198324af8d4f959b803a553cbc63d49532c26d7df0d9ddc9e6db00000914ac39626d585ee30e2d4df582eee68b3acf7c7dd4e250334b9b77bc6ad37493820000091762511d6e133b98703821f77e094f4dda6ff2f9578a41b7f7f839180606415a720000091a10685e8ef016ce7c467a18159b9275084017a046e076434df4eac0d1908117c00000091d219effe2a89f513c73b5be20af5a9c0d9f9c6ddd8f5026ba320b9c5560c39ebf0000091f8a7e1ab441a9f9c188595e51cce7f8dc617b38419736810da390166d9c52aaf300000922dafb304e4829560ad3e647a7859413bc4c9625f5ca1a7af827c6282e9b7a7c110000092412dc906b6d85800f3b2b6cf56a7357619c243a26d52687fffe02798c6cccf8e90000092412dc906b6d85800f3b2b6cf56a73576227a563723ec93a1a7253ef144fb93a8a4bfc772445263acf))) (leaf (nat_lit 0x7e4d950f7a266ddb2f98a474f0fa15a4a077940eadfa869e745486239d153443099000007dafeae5984db52ebaa8ffc4238b26630c231232dc57ae752d1c29c355efea570b0000007d20eac0dc44782845b34819c45363bad4b2eebc993d7f465ccb8aa408aa3394e75000007c8b1c3f4c817487603c9217d840a6255a21368eb6aec7e6812e749a60f0d7bf10d000007becda606bcebf0bd43c92fc5fb87b80c99f48125caec18a1c41afff9b86075415f000007b59bbbc766c41d9137dbfb4d79633b90519a8b983c9bcc3a2be69b93844b8d455d000007ad2717b0b6cf6a4c6bc67fab5a944bba5651f086095c5c7db86ac0333b899a4fed000007a65c9ef5bdf222000cd506fdbade540e3939dbe9e31e6e45a03e3cb8d112db1e19000007a0aa25d0b36e7ae39948791e6f35928310d0923c660f691595d1bde1df9f88d28c0000079ee2352cb3de58c44d6b7a485c68dd701bedec870735f78d9e5fd0ee1837b2ff2b000007a162a926922fa1f7624610f01701cc4f2410f25ce2e862bb1e95f01755a12079db000007a71aca36db2f96267829fc98f84ced6a5006c33e6f4c74cbe07541f34435f7526f000007afd6e0bf38e246bbc377d6f899a1c54af196bc6da251a8d77459de17fcd73a32a2000007ba54d7c7177469d3547094f133259d44bd730f8af240a9aab14cbde302a90272f9000007c3e2c02ce3b3de14286b49b0288498c0cca835fb1760142f49c66f49c587016ccd000007ce8945605cd48771e0868b09b3e694fd3c035ecee98ac35c1cdd913223a618b4db000007dd0711b9b538c02b7bf0d24e265f3bf388f80f48ae6e4f5a52ebd378cbdfb3fca3000007ef9673dbf2025c784b26359ea52e1e2d7dae32ad5996754711b2ee288b1b43a94b0000080014fde414e64baf3b3cd373b793c350d96909ccce67e10a4033df69a4a75235c20000080f9bb16edb6cd0bfc197be833bea2e46b7a8e6412fee2c1c4dc732353b129e6e86000008213af239cf1915e771a854e13e47f508667c156d45ce14c1e356f56e361392768b000008335c7af1af1186ea016a414b57701f8fe3cdd3bae5f6ee3701159b6eb0e5094f1200000843efd8492c3b4f8cf92f13328538b4a4215545aaa0975189987176cae719ddf3db000008529a4d60703474ecd1db241fee5373436321a08cd801b40c037b78abf0f9e396a700000862ed899ca7559148b302e611898cf1fd647d13e2a063c757a9f50aec3f1b26c793000008740f00d732c2498660d7ff5a67defb8dfd8d732c7f11963ebe235ffadc0b5d9b7c00000886f2d04c899779a2d44e232f72c67131c67ab1135ae44fd86b2221ec44eb1782cd0000089825ed2a580a997b76c8eb24c547afc2376538899a1d7f80c3b6105df5e6a7a011000008aa4b567fb546b658723bbd92dbf4fbb3f5c12bdad55b542a1dc5f00713b07b0ed4000008badede3ef7968007c540b114ef3dd2ebacf8b2d1572edcd2cbaf7fd1e40ca3a518000008cb92f9a3277a2ed91a499b8dac06d163fd389d8de972761234cd5b78bfc762ff31000008d92834be99571550c52bd66f9244a0c418125a62da604fe7551f82f360db726ba9ea33f0ddc470b6e4))))) (node (node (node (node (leaf (nat_lit 0x6bf6c75f263eb225fdd39974169d806744c0f510f5fac5f5d9972799c3ca905e611000006cb5f9bf47983d3e64471ae7964b48d7ce489d5143dc7c7fb51a05907e6712f39f8000006d9997c0398050076987208f73cb2c6c55c40fbdcf58b747b3ac86ad36a64f3de7d000006e94d0b0dcc697dd4fc1068803a78f60a530ef3329475c9c82e9dbba7dd0a8edb7e000006fc27b7439cbc05bc2a0ede34439c0379d421bf149d80d7387b55f4c14de8bf3aa700000710523880eabb02610c9c5f7253262e1b8085c134dc07e17acaf650ee1052f09642000007247e2064861a634f227b2208671da343d027239d74f1f81bf0b2b0b97e7d2a885300000738aa9fdef828df6b888ab5e3c8cb4048a9c439f6a29ea6dce268675ea1ac488e160000074c4a573494e871f8244ebcf1e14826a73ff1de329ddd74e260c31bdadb7b1975040000075f2f400dd94614798914205351715296fad4b9086a49a3a415d1163ef69341302900000771c2a092ad48340508cce40bd1d8d02236734f14838a999ef099358f4befa836ce000007866497f8c08a75bd19bcdf9e8976033ca7474b8148789caa86dbba83dca699f3700000079c5dc83f14d725c6a16ff52ebacd27dd047e64d30e0305dcdec4684565568191b6000007b226eb150a624351337d242865f67b13a31e54750d3663cd254de41e3ef71ddbb3000007c80e649a2daf06c66fe0323cba3c68251654fb0ccba9b637c0ae5befb1fc74a8ef000007de6a1a4614f3f3e3697365d02907aa835a8d4c31e2c02fbd7299c6c4f641d5ed48000007ee2e7be4b5af75c95d1f8ca6b2bd9629f3aa511e1885627b791f901401a20df66a000007fd3b1a48b82247546b55881865b841a7f9f2354b06850d284c27d814846f2f5732000008087e91d208b427aef62ab89d7d2fee2519e26847593418f97c3fdf8df4cb7a230a000008123ae937bdb23a28e69f85cf7095e7857404c2f0aa6266554a90560577bd12cbea0000081c9afbecef323bf71350fe98d247a44efb5d9194a2507121c60183a51d7a23ed82000008252dcaedaf67b0464755c1989dd71770ba8a7a6ea8adef12a6cf87c86c0ce947530000082aa3ba5a07bfb144f666e36ed1496a574f22a865ac7b87b44735ce79b30307a3cf0000082d3a77fbba6d3ec2ea163abe1d9f7b25504028150f549e5f7c98069f42ddce30250000082c16a5e706b302957c22c9eab73b8ab1bdb34e7a81c0ee7724480633c59b0f5c79000008275308a72490bad7c5b6fc900d347cb84218557eae63acce4a650691f8ba5f959e0000081ebde6c5ecafc9c4ece4f8584dfe065d9e2b3163c1b73d385359110f32d094563800000813f44ca634398e9b3145413f2e5745cc55a6b694665f86cf674aa573f23a380173000008099f17ee33e04d62e93e1194ad599f8715e21f9cf05a5e16518f672d84f03ea972000007ff0f06305eaf99cd09d9a210f9da088e2235ef59a9e2c06b4441dee294c70f8322000007f639b8d60e24e726278fc7fc79b1eb258aefd0f705f08ddb4b89e83cf3572f2451000007ee5783f839af118abd2d7a6c18021ae7caa522545b423f5e3c233f7af333b3972d886b6a9743bb32f9)) (leaf (nat_lit 0x5c8c77bc8788164392b48ce6904599541277f05261f415d614e20f476527400a169000005d6c430fc9b40bf2df0c7893ebc670b56c87fbf06dca2817313efb92c9c13fdd60b000005e6d01a1edfb40810982b402b8eb53a2db3de3d8b5c0bacc5a873d261a261a222e2000005f78524afe4160d5f04f14417bb586df00f53c53fe3ec6de9f9256ff66709c86861000006065692d10eaceea62e10c9e5c8b1b2f44fc96170827f59753c029c51e42178042f0000061435e3619805c31e3035a67a58bbd7417ee19e034a6a3c44ae65e61be4bb6b47a900000620a9dcf102507260379a725d003eaac8dcf395c762fc545d4cb80b8cfdf168ca250000062b8263261332cc42a1f33d995925645901408f592991c5db043262a9512b9c0736000006361949b70e9192231e97e3c8dd17cbb93354f26973d61590fd3b7aa8c914e7979f0000063ff56a5efbfc248b21e5b9f645b471d91bd978ec342db67a9268aaa708d4785b20000006479af1ad29697536f70d2337e99229934e5ea67000f769d81da2c7de789f8b10530000064ec8a236acf9689574a079fa55b753658c33a9483952428cdd2942ce94e0d34e7e00000656aec91c253850f1cbcc0e6ee64b094755f54ca8b9d73a97cba34a4273d85f93b90000065ef8b18a34dbabc823bff325b93938e948c94257340d446180eccf0dc27fb5b4d300000667ddc61144536b2cd1e13e7f5cfd7a3bf7d4b99d8e15c20a922b85c265aebf31be000006715405facaa78facdfce17602462a206f576af26b4210017995b756f16e8955e750000067be77af6966c2600ca712235b470297fc022ce457e5c413f8880a1aed17055559a0000068640218cddf712fdc6bc1f9d1f241abcf562376a32a79ef1a050c9584850fefc790000069019f5c777678c45d42cd89133fa1606b4c5e35d191b412c2f1b61c3e404c963c40000069693c65609106a5b5ba6451362f4882e443c195adfbcb6100fef9d953c8eec795100000699ee7d857f1269cdc6c48c481061868a0078541ca8b7391b25aee627b70f4a1afb0000069a6fa07d15aa6a2179f8edc7cce44f934575688aaff04a25c9f84a944d2c9db9a400000698e10891697cbd2ea4857c69116d948d374252c00b6b8c1a04742a5b522d8821dd000006993e8a5e8d87cbc8bfd81ea5d6441bfc18fc1418e413bc58bae01d32a1a3f5e78a0000069e87f93f571b709e4771c067e2a425fe673cdea95b9758d27cff5b029d0e2e131a000006a374e14ebdb3ff3d8164e27e75cc507597599352f14a75f8083ba42de226882f4c000006a6e30426f67a0f6e2ccbbdeba78a9397d3cf26bdf5ee1ad3cef223d2259feb50b1000006a8990aa14ae0b7296d8cb3f8d74402b9aea796bf102961ac77c9d7b0e1c3a272f9000006a963b4d0ac68a1f909a61ce17fb0707e82a37ba0e2cca597bf3b7d871d5970e74e000006aa9193cc9e6100c633bfd84ed5522e3d18eaa39c9340d587b6ee915d8786813f30000006af20024bbe0e662e3f8f8be0a618281fa0fbcfd57573afe122e0ac8d6f0a7a0d25000006b6339f0fb36d280d9eccb64a28378ba239754a89dd26847e8ef3cc11944d3b534e26a2e450c305af0e))) (leaf (nat_lit 0x4e593ef1a0353e7dd5ba3b80c937d30d0969f2a261c8b3d8a164c04caaf19e4f5a1000004e6a35a27bdcaad4802a81be8925a3de2245e7a2465fc2194af1067c5f5838a032e000004e903c4877a2ae2328b6fd6158670475db4eee1cbea94018ecd21859cb58cdcd0f6000004ea9e601384b3ecbe20e6632ead883e912d500d584d907f70b05eeaba1da87a276e000004ec9c34f223e1819861b163af48fbbcc3edfbd4da668e02585c1a5189d8dfc5b09c000004ed0a92977c0838ca9326ccee593853eecbe170997eccec53e4914b466e82d7c32c000004ed2323966367cec4ef4565706d7c5b92bb0ad1ed1e133b07d043d543acdb952ffb000004ec49e26cbc880b5335bab06fa01cd745df533ab22f8197d6ad9fa3cdb24dfacd49000004ec4996da5fe3430d84d9441ba0df9787e36c8f5bd304708cc7785e30305868fff1000004ede11f0e498e9d5020a0d124fe1965c80ca2e08705c21c4d0e244311c59329744d000004f02e08c33cfed4cdc0fefb2e1148134836445c3aed0b69eb45f7eb51fbded45fed000004f1f7a071a5a9581b791ef1e25f73c5f500d584d836a93fa376e919f6fdd340c6ab000004f4b62a2aa5219d14881936e8a92ec7c4cc2261038bcf624f4cc5e6fdee9217074b000004f8a4caf8e1e9ac93cf185f1d5f4e384b08a6d4eec8de19a97e5b8a81c2afd21bf7000004ff0c259ae4b2c08e1aaad4793e2748ffba2cacca4cb8d753aa3bdf78f7221e76ae000005076f689169d7be5d761ab3e6c9876e4715f8ee016f76892ca67eefcfe8f9c6a22c000005119c68053f12164cd135ea153017550d3f2f191f9c0f3081a7741a65fb775020f80000051c550f0feaa773005cb91f893f96ddbbba2f8fc3a53e3192ed6c599c1889e586bf000005268cd3314186d79a254d6fdb6a2c814bd9b7900d126949955043902c3cbeee0f9e000005300fd3f34aee1390bded4773a5d3e2751f7150bc90dd1884138dee40938cae444d0000053888dc9e06f090fe105ed013399c675cae45f66bc194d293f43153b42a4d9de977000005415037a35aa814f51358fbd9c92a3ab2825f8ae167892fba147fe48bbd30f34d6d0000054ba484ff2127d7840b717d2f8337a4c14c87f02f3f30c4b5cabaa13d90c319acaf0000055648b505280d656eb907b86552f4751b09133edea7d1d628170e70c0f75b5f274f000005614b758079e69834e9be3303ba1dd062222889f443aac94d21358d541d5083ab1e0000056cfaa9fbfd1371bf479f2bc4f9c613dfda9267393d99fb2f0bc58a78389fe925f600000579b36e3c75cca2a4a03789fb79d3c4c7b828713f1f332b555daf2b857afb85a364000005869f0df868c3ed3896c0dfa799cb996af7a05f2cf14019d9b1b68b8a1c207c0d8b00000593425487769d6b242f5af504916172c9a54117e5d15175d21e895ef42ae8ac3168000005a051505b5c16e66c3a0d563f9adb0bb74d3110f0ea7444eb0c19eae05b0e020618000005ad933a63b0ebcc344691cf19318818e3efc95a104b6feac53aa99ebc7ad035ce88000005bb39228c138862b9020028096b379e1960a3b74b2e11cb5e15922aea2ac207cefdc4da5e0a42502b23))) (node (node (leaf (nat_lit 0x49bc2e311edc1b66acd4c6b0622db3dcff9e11a2bd0b0cb1a32f46adbab4ebed636000004aa28fc37ebbaad6bf8f22ab93328dad3dee2a2635dc0ddd50f469560cd550d0051000004b7813234cb7a494964e5342a2ccf29e6a5c09fe209173dd042cd1c509597b06e72000004c2612aead3509d462bdaad0f408b857a45f927965c178cd9312555584a8a90e5b0000004cc25c151789bab767ea816838926909349bfaebf692dbc0eddc960ef44bab115a5000004d6f63d6da94906ac039b39677d9eb483867a338c8a9db76a842511b5b0e49bd008000004e32cac5f78d836ef690e8a8802c624659b86c71dd47b3a7c0cb6ce11a9931d0f6f000004f01a4d9bfc482dc1745bb0c9106319fee7855ab0021822ed0b86c1b3df43166e5e000004fd927ceac334944cc7a08f0078015dbd2e5e5e6b0894f82a72543330011ce0570a0000050a863061739497683352ce239806eba6005c97d26fada741b0d8737fa0d3e142cf0000051652464c54ce6947b99a766b8d8f20dec9c223877140a5276fc6794dd6012ebd40000005201d5ad49200c24bdf6cf59ddc1259565ed75bbbd88b409f499642882b2ac6ccf7000005291c536e21219623bbade62c0a622df47034ff6e0a6e7f4473f01d1695054013c100000530d2906c483b4fede12584b14795d76609ada04988b319cd80dd7d98fde6d744a700000538c35d92bd59ad0bbd0dc8eedf023a3c27df3bb2a6d44bc18b71b00751f30290aa0000053f239b1e959b23ea55403fb7c787fc61482ae318a6b7e5d27f0ea86b932de49fbc00000541cdcf82467a7713186e11efda67860bbc84be4c5360b433ac7f8b2c0e60185bdb0000053eb8a7d58cd1c8eb99c4de8563e750e4ac8612dee59bc434e389a78fca5569770c00000536696843b671e5022c6ddac0ed781c0fc62c2170d437fc606479615ff8895f1d040000052ba53960558e2c58d14559197a96dbb793ddfa80fa49e5488f01cd619e944a4a2100000520cfa94bc36137b5aa75073756b3f996c4181c2d0e20bfb5dcf268096c335cfc8d00000516683b8da28c1a701bc3784e06b5e07e390347c97038eb8a31b809c2dd84a9ffd60000050d1cb71e303fe31ab6a435e2a915566c7a3c3a36fb6ac933962b7622804ba87c2100000504bbd2325ee00ff54eee0df54abf1c1d0da9773604b36eac6c7f19645d2aaa6100000004fdf721dde8c2816239a1a904c33f7c60a9aefe1fa1676a4e3344eb64de74f232c8000004f78688c63950c88ab5028fafeee130a7cd71d2ba5c6eae62c4bb79c1ae4e0c61c8000004f13be62db47eeff373cd0022def39b65274d3426ef375eb59b0a9a70fd6adba550000004ecd21999fecd332568ffe6716599428a04e94569d89818325ef2b7487b6d739ae9000004e9d773d7c6ef84552fd4001bccab9b0be4ddf2a0210a4c120c54963af98a96135a000004e84cc7cf4d1b09c5a0a595b31aa6fbc41c3d7658ea4e1563e677565f4639f22f6b000004e6c353c82473bc3a8eedfe1ccef093286aa3487db75b15f0341d82202f51110d6c000004e5953e8c9d820a1bd5dd835d17348d42332c6af5142c87ef1942376181472ecabf6311d7c3c19aa738)) (leaf (nat_lit 0x3071141b8a9065b3e06a6ab48161fb70175dccc4b6c491e10af77f7ed7e6d1569a30000030bc3ca0db2cb17b3d8323b6a0decd7330be52fd244e1457a521c6590ccc78ac789000003120739e55fd4c358304789dcde8b0501f2c0e6dcc7e792ef40500db3e256eca2c50000031b180ad800b572738c6b9593bad3d0c715b74af91c1eed606927e4646abcea1a8c00000326ca1a1cc590be2247a06212e7acf0ac7045669ee097136f13e8d169c3927122e7000003336c8a018e2ee0df0779803a620afd4f225f0d77f95040382feb9250ca8f738042000003400543b3d09f39a41ef00931e793912e211af568c5174ada26286eb9ac3307b56c0000034d89f860f742f88bcd5e16d64816a0a80988d66d75ffe1345dce8ea7957d358e840000035bbe43062197e54ce5c6dea68c13b09e4362d0f65c6f7f2e3d4900741593095af60000036973075be993a9b6b1558fee91125df7bdd3f7b25d2654c6c7ee24298ccb45af9e0000037720862a56e5b2168ea7abaa45d8ab2e578e5f2381a5a52687d4265c0c4f26debb00000383c58f86cfc7ea4af1bb13032e007deef9ffe3d415e383de42bea7ba7587fdf54b000003911fc2515a6c910fe4834ab26fd8f50c9bc45342b519c7becccfd38cb527fc71e70000039e37cedbd977b9f8b7d2eb0993c9e50eccd96d581d9011899bde49fa7420342cdb000003aa972658fc8b41bee2e56f42424d179f35f0775efed57c43a9b21d5b0dd14b1de4000003b70cc6678d5aafb3dadefc00cc50191297156b32cb336b5a1d4b4d1dcfea1c2b02000003c1ff66fb1baa61449541eb22b0dc9efd9a7e909caab296a4f98781180ccb076ce6000003cc95813e5ffbc9bec282977cbfb8632b71d7d1d81b404020a779da6701586b921c000003d83b610ac2e6b99cea311d87be4ce0a34b70bec1d95bd7336a7b444191ce20ce85000003e3be27cfb6a3dbf5178a9ab63438582b2381182ec607748cf01ac8333fcd1c8c0e000003ef24de190481fcff16be16a10aae680e19d8241727ced974d430130fa8a4f348c6000003f9ed3548417465fb00fc8195ad13ed78111470b6129702fcb237b5c78bff5ad82f00000406868d5eddca9499f8c44ab85f3e5887f1290b8bf351199a73d68a58f52d9015390000041434449b6fa582f64e632ca310906ddbfcee45fd8aa7025bf2e87b719c391bf4f400000422ed8f5641d53fe17ca661d4070818b3dcb79580a0596de20a4adff07a99176c680000043356b18198d24513645f3a6b75873abf0c6c0fb33a5529c7271db1d8c6065b7b1400000443f6170920b248e72ea1d5dacf76bac4665c23b730b66e06c5f7c9ba6b4af73f9e000004532a0c6af52ac1c930419643bcc95f99f187f4ba073c8b8519df0f31e43da222ed000004607669763189781238dca8244555e43a03ad023bafba3e8fb92a193b67c5ba73ea0000046c8055c78a11aef73faa518d60d26597173b206535410f66f77ef9c555fbdf07a90000047b4a3aee38d343a916ce068efcba9a527f6e56071582e52c11edef4e88a7b304180000048bba07ca7fa5c53f54aef42f6ef01061dbfd54c6a02b4cc15560a5481a4a951a960149517d40e5234d))) (leaf (nat_lit 0x32862f591a9ba4c8f2f606b302d8ff74586162303a6f9939fee521d71d61b32ee340000032734f9b218af293f90e82909d01f10d6b7521ef6c0fdb4c45abe70b3befdf2d5cb000003253eb729df7f2a9ea6716b04ac3c662176448c98ee8af706d8d8a7323183b462c600000320cabe66b0bc523019ccde062059f3750f392a025ec3368c56b3a4ca708d0589ee0000031c6fba23f0fd2f96e4c4f7ec7ab367f5fbdab30b648dc7566ab038f5e7386e0fce0000031822288cf0e9f21a4cf38d4222b464fc86e664f144a81efdb7579a5cb21e176e3200000314507f519149aaad4b76b26e0079373b1ab505a8a8db46587b1d23484921d265c6000003110dfd570063c6f23ce8e1b66c5fc0798d473b9ee6648569ec469356b188ccdc6f0000030ee48b5268f4fac964c9c6e87d186cca7560c995899ca75a127a437b85f04a51de0000030c99657469bd0c306fa3582db856a967431342802c96671f5c4a01054a96ae63ac0000030c513a9c6f98a888a163a90949a5bd9d3f63ad54a02a8b7b03892237cd4e3d031c0000030cdb1e6c79afcc186c6c5a3a3f748c1761870edd1c941f6e170dbeb4249d6c309b0000030d10dda25a2023e3faf70caff51f53ad0044cd1844b50e8314116496984fef589a0000030d08a6cb16414075820f4ecbb8d39bd5207fa87e832ac15f0676406eb2b86623d40000030c84610065ab6453e21010478f94ab2a8b567a7fe9a51bec16bc7edeabe7d2821b0000030b9c0537be2c3bbb93c2543d947f616e0b70459cd8d9ba88111140f159af24d91b0000030a433b98539f2778fdbfd1d8d3988d680d06e1988c5cef80208dcc132a62321e9f00000309a543fdd45bd5252dfa7902a03e2c74d4b0048e0b0dd3c136a3711e31d6558c0e00000306be60b32d30c00a3326bec951c9a71c8a8a07a71b6b080124a671439baf7127290000030309ccd8ba182ff5a39c603ef49f8dcabe1e40fde7bcfd1371f2b8d7681484809800000300e0a931fd0f4be3bc66d104d0dd5bcccf9c02187dc9a8d2e40ce4a72f6867d558000002fe3dee59df06d7be95cab0add84438e4fbb2eb9e77bb65ac1f6f77ec842d829211000002f9e8b50422c45c066d09f422afef9c550c08b6c61af09fc82831d2cc9ace2c4267000002f6831517a011066504263e60ccf27671ca2c6aac1d3666bb0a31ca9efb93e18373000002f3e2e12f1d85ccdfec0873bd92c636e65c060ca20ca2681f5ef9af777e8c1250d8000002f30c88266f71c91ddc11a82a566b60eb539e7a4f5fbbb5ebb2120e673aaad76d49000002f38c4e41626a1c8f22b4ff9f94de45a31f25f468813569fe9498c7e1a5e0cd14f3000002f64201e8b452e19f98fdf89c4164bbe9a754cbf361b032f0f1e259da9422b66cc6000002fa0a464ee9ad7127b47df4e0fcdcb6ed0774c862fe8a98fc2f331e3e4865aa1222000002fdd5ac445d6cd00e31caeeccc09293fbf89397a0c8c12096dc0ed3684c93e57f33000003011220267fbc98bc4dac8ab4f64d4759dbd540136799be26d2777d867aeb24ff6200000303268b4cdca24d2379d8ce2123cbb886bc814838a3a248a62b0cc9ca71f4ef105a9f80cb36c02f9f62)))) (node (node (node (leaf (nat_lit 0x231f281f6ccbdf2dd4dc9473236524784d3d89c9dfcaef4bade7cf61f3d3fd50fdc000002336148698c4f28adbb2c18136251ec3430bdd3c7cfb8d31dc2e18bfa1355f0001100000237295ef340ff2e83b1a856d552dcb768dabab516cff3eafd87dec57aa5261ddccd0000023afaea24861766600d70985dedf43223f7f3e939985572b4e570829a4a9e331e010000023f59a46a4b35f286da53e28f6e908e0e9b0ba977fac53ee59b48425ad6f03cb92600000243863be4df02699b1e57ef27ee2cb0fcf4960e4be3055012815f8c3e88c012871100000246a1436ce2abd2ab3596e05d7d5d1657076f815df085e0f600eb4628c8e99815cb0000024a245b7d99f35bfe7e5e73d7c3fec6ce2c025509bc4f2d27975abbddfe3047b9610000024fa71de56da1a149ef7f1cd0a5efe2014e835ea494ebfebae2b8912b260ec5629b00000258c9bd1c77081cbb3ad9a253669b4fd099677b4fa2686be6f06f7b1a01b92a466a00000263d9ffd1a3c3073fa84731224b64b2207b0b0c49345a10b27d5b120105406d62b70000026f2e6c69fcfde1a7666f491d201d551923c5853ac7c2b1b8b69a19a9705b48e6f90000027ab7cfee5343f595665a4b071e7ac8223be57d3b54aea1b46895109eb4d505a44a000002870d3415dee4f60a3197d31567203dc5ed68a3f7cb34521e36c774d1b841dca2f300000292cda0369825a723f98a531e41511bf297bd92822ff31996ec8ee2651546b4d9240000029f7c0eab41dd05ccdb0958449d0be53f3d7cd7f745f014af85061e5bd35440b79c000002ab7ecd468646d53c2e56eab4323a993b4707fd8f99864362ccf46b2e3173c29e84000002b930bfe41c61707d1579ec66042788056ef2b1fa82f0a6fd5116975f5b6bf44486000002c68a76580e915f921778042c26ed959de00a5254866287064f8665ca087cab6f42000002d2b5daf9dad4edba333ea93c807c69b3ce21c140d6128c917066ea5f770123b09b000002dea5d63b3817de09fc9526fb91094604bd475a1250eb439e3415989d30eb760bc7000002e99b1b46a4647b33999fd32d5cb1652c52136226ec2b93cbec68a84a0e39ccf8b8000002f2626f414f87c83767f894dfc42c83ac105e039abc5a5375a72b666166241a9429000002fb0b1163bbd9e8526b950312734435dff4df03730ac138cced51d6e7cf00d7110200000302b02ba9d8e586a7fb1bebb18c01c20ee674cc823a284957d1b60ece0c4575fd0d000003098e06309ef7971cea0fcceb423a77822440106c6009c8dd7eb13c5e364fd4be850000031094d7484f85ac4b254c46105a88782a030fa615f1025830b119d2476ed4c16d7c00000316003aebcdc6e93b7391d188a869f33f3f22eb7a4c18fb125999ff1b57314b184d0000031a8774c5d8d04d3fef80ee41dad1732f0d94df165f2e11aed6a66488ad3da3882e0000031e2fc744ba5bdec3dcb8576fe24266d22548e44e851976bd961a32a294059b751600000322f097be2096d028e1278a0b9ee88dbe84448266489cf625ee64b991e4b53a696a00000326929e3070e3effe0cf431d6abcb4644615b9f438e6a1649bb925f184fee60833e3db844f03f7a1b77)) (leaf (nat_lit 0x1bd3f6f840666872ac0bca8c5b85aea0997123031ad40004ddc988e7a4024890917000001cc5ce798cc83aea49f086dce7289b726d711aafeecfb52ef5a9a82a218998900c7000001daf03170ad20c9428f78971e712dcbfe16c9fb0797161a29060dc79f90d30b506d000001ea87ebb712a8561a798477f0c72e14d59dfa97c136c5c7ebe4281e1b888384644d000001fa87ebb712a8561a7963bfe789858b254356c8281ca55d6c31ffc14cc3a876de9e00000209103ed928631cf630a9d0c20c609ad43f4a1aa96f25329caa6f801362cfd93d720000021643cec46a8a1964451e8af0c409e42676f8f7b64657e7a2c712371adefa12c15000000222b6960dde8c695b38abeadb16c2e3c1795cca2918ff2dcd3b6fab91c3357478f10000022c289c7f63b94cb81bb3f1f04f41ada178a81601d895fb051590f7f0d281ba0f1300000230845763acf2ec31bc43df252dca81cf84d0fe3da22686eb5f17581294ccb0440c00000231f281f6ccbdf2dd1ff5421e1da0afff2a790fa0974a653ba819a360ff528ede5c00000231f281f6ccbdf2dd223ebda6532f3342f2740b9a87eb6b917892a683a6c179c3e800000231f281f6ccbdf2dd2301796fea02a3d23ccd3e0fa07c911d7a3fc67f0f85a875b500000231f281f6ccbdf2dd23a6b2985ce1230ee9a77313307050f8e9878fcbd44adc5f3d00000231f281f6ccbdf2dd2423288415c6610fd0a56e288f8e455a3e24e0240a603eac7700000231f281f6ccbdf2dd2460c10abc0410d92583c5a54c47908c69163e1d06ed039f6a00000231f281f6ccbdf2dd248c4d69d91b04076ebddc56b683bcdf0f9bc1b958ee05fe6800000231f281f6ccbdf2dd24b29de26327e3243ccdb222a45f50a3b9f7c60af89432130a00000231f281f6ccbdf2dd24d84d13b3c36730f50575d064d5498e6585924829be546d3a00000231f281f6ccbdf2dd24fa5e7c4a5780126f881a71b5c2d000863c99045b92c1e2be00000231f281f6ccbdf2dd25118d8300d0813138db2a8bb190cb83151ada77c31add6b1f00000231f281f6ccbdf2dd252abc2043b665aa61f22570aacf1f393b1a78c6b628207b5800000231f281f6ccbdf2dd25529ffde74600b056d430b793d8cb4154cb9502e1fab53a0f00000231f281f6ccbdf2dd2578cb19a6014da7f5298766cc9eef7a4f72ba942af0af259600000231f281f6ccbdf2dd259f02827d6d6aeb36f9c7edd7dd16841bcf7ca2fbfe6354eb00000231f281f6ccbdf2dd25d308f6f6e7eeb3b372d220f998e0a4b9b7d71bb18c26211100000231f281f6ccbdf2dd26165ecf41c744744c32db9d4f05207e5486b6f5f0801ecd7300000231f281f6ccbdf2dd266b04da612e035585ef79b5132084ee4add4e2b6989cbaf1c00000231f281f6ccbdf2dd26b5a7db73c7fceb4247a923fbf168b2ffd6ffd0e66e8f6a2f00000231f218bb609b3c87331f3729df5cc057c4563702e553f65606b0d9a97f91c156ec00000231f281f6ccbdf2dd275f5e3ef9bdd6118caad56da3b26773b6d8b9a85f4fb8fdb600000231f281f6ccbdf2dd2829fa74b38435ad49f5dc44b8d6e304ba0d9020f0063e16f2dbefbea9bec4978c))) (leaf (nat_lit 0x32397a46dc2a4086eb6e1c4b5559e17c81b4cd6c15dde48fa57553582c2d371f050000003bf3b07b96341de84f06882202527b95b32866b031565bcdbb092e019e34ec04fc000000468b92a9effca0c9c71c2d725fe5a1a2c9d7be4ce6ee42fd10fb500e337e29151300000050b3412a17bc9ac5bd154db87e78f3cb4fdac823c998551c272f1988d8bfcbf0fa0000005be71dfab7b11433ca9e3d6d9f575eebe827c0fe8bcf88a65e465335a25b868e7500000066d831648f90e74c20e77953baf8db92e9bf5c75eb51edbcd524bccb64af96a38b000000713edf191ed769228d8f4f3540f66f9d89d79f1452a0a209995dce47d4aa03d4c50000007af7240c361404601cef00c3ed07c39a39b4ce46390a9dfd1f92184dcd7e3bfb4f00000084a82f34d517939e6f127e30a12ee8cf24d9c6fac444ade91b02099b5d80b214c20000009028d07c83c0b572786f7102d87df0aadf64345f100b4801d38bf8e6c9f30e7f510000009d2ff87b14bec4bed09a0692625fbc2e91621b9346d572e29fb2c8099737c13bf3000000a97913e99625474c9547562f1e83f582575931f2eb8dd8d32f85ae9ab667e94f5c000000b500b7efe37fced3bc8927b8e6d13b8fd30a00608fd77a0210cfe7beef0cc92b70000000c07fd4c99a12ca7f08ef7999ff54aaa2521b0b3e8e7a2eca8d7dc32d5df93c0e30000000cd2d60d9e8e63143d516013a0db9bef9079881936fd36221b4ff0e19b361c8df33000000da16ae0f5dbb54c6de9adc95aa1ae752a26729b02301fe3db7844b9252796495bf000000e5b5baa814b8227ca4ccce32af5ed141e17aa75f01802efae7736a16c36017cb3e000000f322029bb37995ce2f61c1c53176acbb90b0616e4cac80c74505a21f1ec802d3d400000100b851b33a4d4089895ed3938f9dc94c3f64471a1950055c558cdf39155042ea030000010d613d40ff01fc1c0976a6bb72f30351d130ec79e0899d33660e0cbb704d73505600000119f0c2fce1c800f90ac0fcf0d7a1de23e85b0fb1141dcfc9e35f6abbd5429d3c56000001268e4ea6892be47010702a382ccd007e3a8732f710f13ac7d7e64a1b530529a423000001328b0164a65013ae0db5e7dbdf432d87a5f1860ae5ac5b5e0da81dc9ce2af44e2d00000140a0388a8ee30650bf5746092bbfa60888da73b5eb52574a5e57ed575cce9e28d90000014deec30ff3f053fe225f2626c6a1d198921e4e20913f7acfc423fe618df60b855b0000015a3f5004018e0c9e3146383a67c365f5f799c749d7fee03ae73285242190fe56f800000167ce0b57cc449b191e2d93a3afca01d40d3e4295d67ac78dc95b170cd89b2c18f60000017545c238678d32567227ded2521b9d6c18e4981da3afd1efb0ae2ea38a76f4a24500000181441c07bc9789644c4b94e7f67d5a42444621a6c2ae21091c18ebfe353b28de520000018ecc04e08d2a30898c3fe96e835cddc2a9c52c47d359bbccbd5359aad269b66b420000019ddb25982f8e1e8354edbf961fddcbdcbd764d8387c3cb8124b3d161b0556c7d39000001ad49684d782f6de57b30568ad3ced0c334de5b5583425e8673c1325accf11e42357a2738633e0f13a1))) (node (node (leaf (nat_lit 0x3f735b80003f8efd3fd0f8846f03e55ab28663c3cf53281090000000000000000000000040f664c0004169d6bfcf72ce395201eec65a5381e396756540000000000000000000000042908a40004372693fcddc2d884afe59caab160fdf34b1eaa00000000000000000000000446942800045df86ffcc162cf7500a59e4a3856d9e8ff9fc000000000000000000000000462d79c000486d31bfca44a794089631e0b40bdb4000647a00000000000000000000000048233040004b79537fc8362b07a281745128f768872049ef0000000000000000000000004a7849c0004f195a7fc5eda707b50c19b83beec56914f67f9000000000000000000000004cfdc2800052d598ffc37a59a983865c630cf7021317d1efa000000000000000000000004fdfff000057899bbfc0a27d73c1ffa3d8512f4e21eb4e4a000000000000000000000000539b0040005f638ebfbcf50fd4a9d672a48ff8d879ef283ba0000000000000000000000058999d8000727f8fffb811391bdbc74c55610a7db63c5ed82000000000000000000000005f357e400093361b3fb1b406b27e0089414a333c54089f2b0000000000000000000000006a8aed000166ac51ffa89481a645722b2b59663f59ccde63f000000000000000000000007748778001e9b3e23f9d50b7c6904bee52b3ad4f449ebfb0400000000000000000000000958340c002a77672bf85239e53597aa42ce533af759f3365a000000002908782098f121422ca9d7c47bf430c81aeea34a6a4e37c83154efb2dc6c06ea000000002908782098f12144ec1d734c7b2dc35a85a76e9b234c6921d00a74939f9eb240000000002908782098f12148a07769a7c18150266804bfa58b0b2c40216e432c8f5fc6d1000000002908782098f1214e4bc9e4139e0e96b7fd636000a37f5cefa0ed1a56126a3e420000000099838b477411057404d1597852b429bb6eeb1ebb11ca30dfdbce92f54dfafc0d0000000099838b47741105a55fee251af16e4d381d9f12264e5eac577744af17e8d6c11900000000c36f4f4d5478bb9f5b7f2866a98b6b3e753db887814d5defeb33133c47be431100000000dfb6dc47c4299d1b716690d51d28c06094fedcf571c18c9aedecf58fa0f8613c000000011107ba5b0d497d4405e6e9dc2fbefe0a622a450f9bf1fcca91dd4d9102410db1000000011107ba5b0d497d4dd51511f7ea8559d5e5cbf72bfaf3ad7b7261df70ac9a171300000002d998366c577e4302572526f476907867b46b985326ea70a93a121ea64b96b49b00000006f333a8529df8c59acf3de4ef391da9faddca87b1ce99c3757bc3d7f6d34b21de0000000c623c7ddd32632923b49c5e91e5aa8aee5aa09512880603e273c92b5af81a2fe700000013cda70be4aa58241b1cab698f494d3f5e3e7d14f2600944c0fb27285a566bdf040000001ba315c3d3347fe504edeb43c500ff458ddde604b23a714f8024777b947fa5e86d00000021e9c11cc2d7a06ffdf3fcdf10ef3af12de9e39f35c4720182d91b15c2b1a41fb000000028b852dc806e6681c9d1223a596879ca4c9ac9a622800db034183120621a0dc5a3185eb21cbd598fb6)) (leaf (nat_lit 0x1024ab000011575bbff7ce65e9c2edfae7ea3e8618fabb4820000000000000000000000010e1400000121da43ff7587a54d42cf7cdca99258ac2169770000000000000000000000011a8ad000012ed043ff6dad82a6ccbe3ea432114f36f12d8400000000000000000000000127e33000013cac63ff651f4a7d31ab5cd1bee144cf3e210b00000000000000000000000136105800014b7dffff5bbff0e902968c23daa539452f905500000000000000000000000145308c00015b54cbff517c98f8807fabd53ede2c8b754aec000000000000000000000001550a6800016bd5afff466f53915266f97472a51ec6c308fd000000000000000000000001663b9c00017d9cd3ff3a6b151eed4c05a40a580fb3cae04200000000000000000000000179adfc000191915fff2ceeb3a5cc2d8c513835fe8bad1b720000000000000000000000018eea740001a6a9dbff1df8205d2d0b9fe785e8eb65c859f5000000000000000000000001a55b980001bc7e43ff0de2087d05e6f5a81b89d69bfa5c25000000000000000000000001bebda80001d456a7fefb878cd2dabd8188a9c4bf4f0fb339000000000000000000000001da4c240001ed29b7fee739f04c698fc4ec2039a5ad6b5278000000000000000000000001f882200002077ebffed0e831fc625cf0c5b94b88eca6b59800000000000000000000000217e41c0002217a47feb92daf847b26ac7597756a200570cb00000000000000000000000238123800023c131bfea05d0d1f5decf1d7e67a48dfb6e2500000000000000000000000025746240002564e43fe87ddf157f3b2f1bcae6226f7a205400000000000000000000000027878dc000271c0bbfe6dd6d8150175665bc7460309a04b4200000000000000000000000296a8f400028c6e57fe54c49650d23a5bc74c4de0a9e6b19b000000000000000000000002b422bc0002a71c0bfe3bf3f0d1d000c703da93bf8c8c3cb1000000000000000000000002d70cdc0002c563fffe1fef01c4b3c0edb1b1a59b6d84a5c6000000000000000000000002f669880002e23ef3fe05da48549b84f307f3677932839788000000000000000000000003115c4c0002fcae63fdee2015d2084e6b047f525a10d566370000000000000000000000032c2974000317b3ebfdd5d71a392316a5034b0e3a3e6d8a4a0000000000000000000000034520fc000331d09ffdbef8cd8002e251762c5f1c7cbfbaa20000000000000000000000035c356000034a6c37fda92cdac3a3b061eba801000efbb64500000000000000000000000372ac0c000362b773fd9360f9c1da7eae1bef3be3de374dc20000000000000000000000038867e400037a53d7fd7dacc666964d885f6c99c827cd63a50000000000000000000000039d5f180003920327fd685a9f4d6b1d273a04dfacd010be89000000000000000000000003b3b9480003aaeaf3fd5240687342eb75104c0190f1837431000000000000000000000003c9a7880003c40bf7fd3cd9174082bb45ae20e175dc443298000000000000000000000003df7c040003dd694bfd274e98d6df8acc4780e45a9e5f5c76b6962bd63ca40bcb))) (leaf (nat_lit 0x5fa9800000664bffffdbf350ccdfb1b74d5f7fd58290c400000000000000000000000000c0d1400000ce8ebfffb6b9eaf62f608f967b8fa949d869400000000000000000000000012417c00001391f3fff8fd4e2a25f0bb973ee4f7b0a09a0300000000000000000000000018a82800001a6b2bfff668de3a0aeb1e111869f4a299378c0000000000000000000000001f39800000217527fff3b13b2332e530c2e605f1677abebb00000000000000000000000025edac000028ae23fff0da4dd632def807eaa3edff59eb100000000000000000000000002cc34000003011cfffede5fb893ed8797759d1ea6e08498f00000000000000000000000033d1d0000037a96bffeac8a10fe7d1a64c16f4e6b13f2ce50000000000000000000000003b0c2400003f6953ffe7874815a2ca87baa3f9e2cd19a95d0000000000000000000000004263340000474b0bffe426726c37c32159cae5dec023e5e100000000000000000000000049e56000004f5863ffe09e931d27bb67d9843eda86e6f5dd000000000000000000000000519404000057905fffdcf3858d88b3649a75cfd62712a185000000000000000000000000597cec00006000b3ffd91706dfdbaaf814e809d18f53e5930000000000000000000000006162600000687527ffd52fb0e5e4a26fc8410fcce639c8a2000000000000000000000000694fd00000710093ffd13673c43299b629b1c1c81ca62606000000000000000000000000715418000079ab5fffcd27cd0b8f90c8e2e9f3c3342c42d6000000000000000000000000795dac00008264cfffc90f9bac5f87bf74fe83be3868c3ea0000000000000000000000008166f400008b251bffc4fab7951d7eb30e82c2b9359a9d78000000000000000000000000898ca000009406ebffc0d129b7f17570c92413b410ad5b1800000000000000000000000091c08400009d0033ffbc8948a2c76be6592c01aec1031faf0000000000000000000000009a11ac0000a618bfffb819c8f9c26209135a4ea945f81edb000000000000000000000000a266a40000af29dbffb39a1e78ca58118f3ec7a3c17ac382000000000000000000000000aadcb80000b858b7ffaf0d9831734dfefc4d279e2ecbd880000000000000000000000000b367240000c1952fffaa799ecb9c43e0484b5f9897a7e13c000000000000000000000000bc35440000cb0803ffa5b70b8b263961ea38e092cfb9b7ab000000000000000000000000c53e000000d4abf3ffa0bc989fa02e6ff27db78ccc6272e5000000000000000000000000ce76340000de844fff9b9561586c231902cb3886906e38bc000000000000000000000000d7dc6c0000e8948bff963dd59e181754425e738016470593000000000000000000000000e1a39c0000f2fa23ff9091eb55420ae09ce9537941c0b6ea000000000000000000000000ec0bd40000fe006bff8a6857c734fd5b8ed4ec71d8cd11ab000000000000000000000000f703280001099527ff83d5e37372eeedfb8eb769ef4be91654cda58fbbee87e0))))))

noncomputable def kp0 : LeafTree := kc0

/-- The knots in leaves of `2^5`, lowest first. -/
noncomputable def knotTree : LeafTree := kp0

/-- The heights: digit `i` in radix `2^288` is `h_i`. -/
noncomputable def packed : Nat := (joinT (288 * 2 ^ 5) heightTree).1

/-- The complement from the right end: digit `j` in radix `2^288` is `ceiling - h_(cells-1-j)`. -/
noncomputable def mirror : Nat := (joinBigT (288 * 2 ^ 5) mirrorTree).1

/-- The largest knot. -/
noncomputable def peak : Nat := 270962020149696369520527717619068652539484229840692291407670721938075436393337522

/-- A knot where it is attained. -/
noncomputable def peakAt : Nat := 698

/-- The bound `boundNum / boundDen = 2 * peak / (cells * ceiling^2)` in lowest terms. -/
noncomputable def boundNum : Nat := 45160336691616061586754619603178108756580704973448715234611786989679239398889587

noncomputable def boundDen : Nat := 118571099379011784113736688648896417641748464297615937576404566024103044751294464

/-- Radix of the packed certificate, `2^288`, and its predecessor. -/
noncomputable def radix : Nat := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056

noncomputable def radixPred : Nat := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533055

/-- The heights as a list. -/
noncomputable def pos : List Nat := digitsL radix (24 * 2 ^ 5) packed

theorem radix_pow : 2 ^ 288 = radix := by decide +kernel

theorem radix_succ : radix = radixPred + 1 := by decide +kernel

theorem height_count : sizeT heightTree = 24 := by decide +kernel

theorem knot_count : sizeT knotTree = 48 := by decide +kernel

theorem mir0 : zipT (mirrorShift 288 ceiling 5) hp0 mp0 = true := by
  decide +kernel

theorem mirrored : zipT (mirrorShift 288 ceiling 5) heightTree mirrorTree = true :=
  mir0

theorem out0 : allT (digitsLeShift 288 peak 5) kp0 = true := by
  decide +kernel

theorem knots_inside : allT (digitsLeShift 288 peak 5) knotTree = true :=
  out0

/-- The one long product: the join of the heights times the join of the complement is the join
    of the knots. -/
theorem product : Nat.beq (Nat.mul (joinT (288 * 2 ^ 5) heightTree).1
    (joinBigT (288 * 2 ^ 5) mirrorTree).1) (joinT (288 * 2 ^ 5) knotTree).1 = true := by
  decide +kernel

/-- Every leaf check holds. -/
theorem leaves : LeafSettled 288 ceiling peak 5 5 (leavesOf heightTree) (leavesOf mirrorTree)
    (leavesOf knotTree) :=
  leaf_settled 288 ceiling peak 5 5 heightTree mirrorTree knotTree mirrored knots_inside product

/-- Every piece of the long overlap check holds. -/
theorem settled : OverlapSettled radix ceiling peak (24 * 2 ^ 5) (48 * 2 ^ 5) packed mirror := by
  have h := overlap_of_trees radix 288 ceiling peak 5 5 heightTree mirrorTree knotTree packed mirror radix_pow
    (by decide +kernel) (by decide +kernel) rfl rfl leaves (by decide +kernel)
  rw [height_count, knot_count] at h
  exact h

/-- M4. Every height lies in the box `[0, ceiling]`: the function has values in `[0, 1]`. -/
theorem heights_in_box (i : Nat) : coefL pos i ≤ ceiling := settled.1 i

/-- M4. The integral of the function is one: `2 Σ h_i = cells ceiling`. -/
theorem unit_mass : 2 * sumTo (24 * 2 ^ 5) (coefL pos) = cells * ceiling := by
  have top := trees_height_top 288 ceiling peak 5 5 heightTree mirrorTree knotTree packed (by decide +kernel) (by decide +kernel) rfl leaves
  rw [height_count] at top
  have s : listSum pos = packed % radixPred :=
    digits_sum radix radixPred 288 ceiling (24 * 2 ^ 5) packed radix_pow radix_succ (by decide +kernel)
      top settled.2.2.1 (by decide +kernel)
  rw [sumTo_coefL pos _ (Nat.le_of_eq (digitsL_length _ _ _)), s]
  decide +kernel

theorem below : Below (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) peak :=
  overlap_below radix ceiling peak (24 * 2 ^ 5) (48 * 2 ^ 5) packed mirror settled

/-- The digit of knot `peakAt` in the product, read inside knot leaf 21. -/
theorem peak_digit : (packed * mirror) >>> (288 * peakAt) % radix = peak := by
  have t := trees_knot_digit 288 ceiling peak 5 5 heightTree mirrorTree knotTree packed mirror (by decide +kernel) (by decide +kernel) rfl rfl
    leaves 21 26 (by decide +kernel)
  rw [radix_pow] at t
  have e : Nat.beq (coefT knotTree 21 >>> (288 * 26) % radix) peak = true := by decide +kernel
  have a : peakAt = 21 * 2 ^ 5 + 26 := by decide +kernel
  rw [a]
  exact t.trans (Nat.eq_of_beq_eq_true e)

/-- At knot `peakAt` the overlap is exactly `peak`. -/
theorem peak_knot : cauchy (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) peakAt = peak :=
  overlap_peak radix 288 ceiling peak (24 * 2 ^ 5) (48 * 2 ^ 5) packed mirror radix_pow settled peakAt
    (by decide +kernel) peak_digit

theorem ratio_exact : boundDen * 2 * peak = boundNum * (cells * (ceiling * ceiling)) := by
  decide +kernel

theorem ratio_decimal : 10000000000 * 2 * peak ≤ 3808713669 * (cells * (ceiling * ceiling)) := by
  decide +kernel

/-- M2. A number bounds every overlap knot exactly when it is at least `peak`. -/
theorem peak_is_least (M : Nat) :
    Below (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) M ↔ peak ≤ M :=
  below_iff_of_peak (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) peak peakAt below peak_knot M

/-- M3/M7. At every shift, in every ordered commutative ring with `0 ≤ 1`: `boundDen 2` times
    the overlap profile of the step function with its complement is at most
    `boundNum cells ceiling^2`. `k` is the cell of the shift and `lam`, `mu` its barycentric
    weights inside the cell. -/
theorem erdos_overlap_bound {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (k : Nat) (lam mu : α) (hl : O.le O.zero lam) (hm : O.le O.zero mu)
    (hs : O.add lam mu = O.one) :
    O.le (O.mul (natCast O (boundDen * 2))
        (interp O (crossProfile O (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling)) k lam mu))
      (natCast O (boundNum * (cells * (ceiling * ceiling)))) :=
  cross_scaled_bound O h01 (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) peak (boundDen * 2)
    (boundNum * (cells * (ceiling * ceiling))) below (Nat.le_of_eq ratio_exact) k lam mu hl hm hs

/-- The same statement with the printed decimal 3808713669 / 10^10. -/
theorem erdos_overlap_decimal {α : Type} (O : OrderedRing α) (h01 : O.le O.zero O.one)
    (k : Nat) (lam mu : α) (hl : O.le O.zero lam) (hm : O.le O.zero mu)
    (hs : O.add lam mu = O.one) :
    O.le (O.mul (natCast O (10000000000 * 2))
        (interp O (crossProfile O (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling)) k lam mu))
      (natCast O (3808713669 * (cells * (ceiling * ceiling)))) :=
  cross_scaled_bound O h01 (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) peak (10000000000 * 2)
    (3808713669 * (cells * (ceiling * ceiling))) below ratio_decimal k lam mu hl hm hs

/-- M2. The bound is attained at the shift of knot `peakAt`. -/
theorem bound_attained {α : Type} (O : OrderedRing α) :
    O.mul (natCast O (boundDen * 2))
        (interp O (crossProfile O (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling)) peakAt O.zero O.one) =
      natCast O (boundNum * (cells * (ceiling * ceiling))) :=
  cross_scaled_attained O (coefL pos) (comp (coefL pos) (24 * 2 ^ 5) ceiling) peak (boundDen * 2)
    (boundNum * (cells * (ceiling * ceiling))) peakAt ratio_exact peak_knot

end ErdosOverlapPure
