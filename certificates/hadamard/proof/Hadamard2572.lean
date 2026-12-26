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

theorem mul_le_mul_w {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  le_trans_w (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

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

/-! ## 2. Unboxed UInt8 / UInt32 / UInt64 Non-Overflow & M5 Scalar Bridges -/

def noWrap64 (n : Nat) : Prop := n < 2 ^ 64

theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av => cases av with | ofFin af => cases af with | mk an alt =>
  cases b with | ofBitVec bv => cases bv with | ofFin bf => cases bf with | mk bn blt =>
  dsimp [UInt64.toNat, BitVec.toNat] at h
  cases h
  rfl

theorem u64_add_noWrap (a b : UInt64) (h : noWrap64 (a.toNat + b.toNat)) :
    (a + b).toNat = a.toNat + b.toNat := by
  change (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat
  exact modSmall h

theorem u64_mul_noWrap (a b : UInt64) (h : noWrap64 (a.toNat * b.toNat)) :
    (a * b).toNat = a.toNat * b.toNat := by
  change (a.toNat * b.toNat) % 2 ^ 64 = a.toNat * b.toNat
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

/-- Unboxed M5 scalar equality flag (`1` iff equal, `0` otherwise). -/
def eqWord64 (a b : UInt64) : UInt64 :=
  if a < b then 0 else if b < a then 0 else 1

theorem eqWord64_eq_one_iff (a b : UInt64) : eqWord64 a b = 1 ↔ a = b := by
  unfold eqWord64
  cases lt_trichotomy_w a.toNat b.toNat with
  | inl hlt =>
    have h1 : a < b := hlt
    rw [ite_t h1]
    exact ⟨fun h => False.elim (Nat.not_lt_zero 0 (by
        have h0 := congrArg UInt64.toNat h; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_of_eq h0.symm))),
      fun h => False.elim (Nat.lt_irrefl _ (h ▸ hlt))⟩
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have hab : a = b := u64_eq_of_toNat heq
      have hn1 : ¬ (a < b) := fun h => Nat.lt_irrefl b.toNat (hab ▸ h)
      have hn2 : ¬ (b < a) := fun h => Nat.lt_irrefl b.toNat (hab ▸ h)
      rw [ite_f hn1, ite_f hn2]
      exact ⟨fun _ => hab, fun _ => rfl⟩
    | inr hgt =>
      have hn1 : ¬ (a < b) := fun h => Nat.lt_irrefl _ (Nat.lt_trans h hgt)
      have h2 : b < a := hgt
      rw [ite_f hn1, ite_t h2]
      exact ⟨fun h => False.elim (Nat.not_lt_zero 0 (by
          have h0 := congrArg UInt64.toNat h; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_of_eq h0.symm))),
        fun h => False.elim (Nat.lt_irrefl _ (h ▸ hgt))⟩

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

theorem CRing.add_zero {α : Type} (R : CRing α) (a : α) : R.add a R.zero = a :=
  (R.add_comm a R.zero).trans (R.zero_add a)

theorem CRing.neg_add {α : Type} (R : CRing α) (a : α) : R.add (R.neg a) a = R.zero :=
  (R.add_comm (R.neg a) a).trans (R.add_neg a)

theorem CRing.mul_one {α : Type} (R : CRing α) (a : α) : R.mul a R.one = a :=
  (R.mul_comm a R.one).trans (R.one_mul a)

theorem CRing.add_left_cancel {α : Type} (R : CRing α) {a b c : α}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

theorem CRing.mul_zero {α : Type} (R : CRing α) (a : α) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

theorem CRing.mul_neg {α : Type} (R : CRing α) (a b : α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

theorem CRing.neg_mul {α : Type} (R : CRing α) (a b : α) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

end Core.Algebra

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

theorem add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d,
    ← Nat.add_assoc]

/-! ## 2. Finite sums and the Cauchy formula -/

/-- `f 0 + ... + f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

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

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun i => f i + g i) + (f n + g n) = (sumTo n f + f n) + (sumTo n g + g n)
    rw [sumTo_add f g n]
    exact add4 _ _ _ _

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

theorem div_lt_of_lt_mul {n X Y : Nat} (hX : 0 < X) (h : n < Y * X) : n / X < Y :=
  Or.elim (Nat.lt_or_ge (n / X) Y) id (fun hge => absurd h (Nat.not_lt_of_le
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm Y X))
      (Nat.le_trans (Nat.mul_le_mul_left X hge)
        (Nat.le_trans (Nat.le_add_right _ (n % X)) (Nat.le_of_eq (division n X hX)))))))

theorem both_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

end Core.Poly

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
open Core.Radix
open Core.Poly

/-! ## 1. Shifts are divisions and multiplications by powers of two -/

theorem shl_eq (n : Nat) : ∀ k, n <<< k = n * 2 ^ k
  | 0 => (Nat.mul_one n).symm
  | k + 1 => (Nat.shiftLeft_succ n k).trans ((congrArg (2 * ·) (shl_eq n k)).trans
      ((Nat.mul_comm 2 (n * 2 ^ k)).trans (mulA n (2 ^ k) 2)))

theorem add_sub_left : ∀ a b : Nat, a + b - a = b
  | 0, b => congrArg (· - 0) (Nat.zero_add b)
  | a + 1, b => (congrArg (· - (a + 1)) (Nat.add_right_comm a 1 b)).trans
      ((Nat.succ_sub_succ_eq_sub (a + b) a).trans (add_sub_left a b))

theorem pow_mul_w (b a : Nat) : ∀ c, (b ^ a) ^ c = b ^ (a * c)
  | 0 => rfl
  | c + 1 => (congrArg (· * b ^ a) (pow_mul_w b a c)).trans (pow_add_w b (a * c) a)

end Core.Long

-- [trism-project] module Core.CspCert

/-!
# Core.CspCert — L0 packed certificates for arrays of developed blocks

A sequence of bits of length `v` develops into a `v × v` block: row `g` reads the sequence
at `h - g` (a circulant block) or at `h + g` (a back-circulant block), modulo `v`. In an array
of such blocks, with a border of constant rows and columns, the inner product of two rows is
a sum of periodic correlations of the sequences. The module proves

* the sum over one period does not depend on where the period starts, so the inner product
  of two developed rows is a periodic correlation of their sequences (any block length);
* one multiplication of packed numbers yields every periodic correlation at once, and its
  digits are those correlations (no carry mixes them);
* a checker on packed numbers whose acceptance implies that the whole array is a Hadamard
  matrix: any two different rows agree in exactly half of the columns (`checkPackedVM_sound`);
* the same matrix as signs in any commutative ring (orthogonal rows, square norm the order),
  and two word kernels whose run over all pairs of rows accepts exactly the Hadamard matrices.

Bits stand for signs: one for `+1`, zero for `-1`.
-/

namespace Core.CspCert

open Core.Word
open Core.Radix
open Core.Poly
open Core.Long

/-! ## 1. Sums over one period -/

theorem sumTo_append (f : Nat → Nat) (a : Nat) : ∀ b,
    sumTo (a + b) f = sumTo a f + sumTo b (fun i => f (a + i))
  | 0 => (Nat.add_zero _).symm
  | b + 1 => by
    show sumTo (a + b) f + f (a + b) = sumTo a f + (sumTo b (fun i => f (a + i)) + f (a + b))
    rw [sumTo_append f a b, Nat.add_assoc]

/-- A sum over `a` blocks of length `n` is the sum of the block sums. -/
theorem sumTo_blocks (n : Nat) (f : Nat → Nat) : ∀ a,
    sumTo (a * n) f = sumTo a (fun Q => sumTo n (fun h => f (Q * n + h)))
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | a + 1 => by
    rw [Nat.succ_mul, sumTo_append, sumTo_blocks n f a]
    rfl

theorem sumTo_const (c : Nat) : ∀ n, sumTo n (fun _ => c) = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sumTo n (fun _ => c) + c = (n + 1) * c
    rw [sumTo_const c n, Nat.succ_mul]

/-! ## 2. Tables and the correlation coefficient of a product -/

/-- `[g (len - 1), ..., g 1, g 0]`. -/
def tabRev (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => g len :: tabRev g len

theorem tabRev_length (g : Nat → Nat) : ∀ len, (tabRev g len).length = len
  | 0 => rfl
  | len + 1 => congrArg (· + 1) (tabRev_length g len)

theorem coef_tabRev (g : Nat → Nat) : ∀ len j i, i + j + 1 = len → coefL (tabRev g len) j = g i
  | 0, _, _, h => Nat.noConfusion h
  | len + 1, j, i, h => by
    cases j with
    | zero => exact congrArg g (Nat.succ.inj h).symm
    | succ j => exact coef_tabRev g len j i (Nat.succ.inj h)

theorem coef_tabRev_le (g : Nat → Nat) (c : Nat) (hg : ∀ i, g i ≤ c) :
    ∀ len j, coefL (tabRev g len) j ≤ c
  | 0, _ => Nat.zero_le c
  | len + 1, j => by
    cases j with
    | zero => exact hg len
    | succ j => exact coef_tabRev_le g c hg len j

theorem tabRev_congr {g g' : Nat → Nat} : ∀ len, (∀ j, j < len → g j = g' j) →
    tabRev g len = tabRev g' len
  | 0, _ => rfl
  | len + 1, h => by
    show g len :: tabRev g len = g' len :: tabRev g' len
    rw [h len (Nat.lt_succ_self len), tabRev_congr len (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem tabRev_add (g : Nat → Nat) (b : Nat) : ∀ a,
    tabRev g (a + b) = tabRev (fun j => g (j + b)) a ++ tabRev g b
  | 0 => by
    rw [Nat.zero_add]
    rfl
  | a + 1 => by
    rw [Nat.add_right_comm a 1 b]
    show g (a + b) :: tabRev g (a + b) = g (a + b) :: (tabRev (fun j => g (j + b)) a ++ tabRev g b)
    rw [tabRev_add g b a]

/-! ## 3. Digits of an evaluation, and sums of lists -/

/-- A choice by a truth value. -/
def pick {α : Type} (b : Bool) (x y : α) : α :=
  match b with
  | true => x
  | false => y

theorem pick_le (b : Bool) (x c : Nat) (h : x ≤ c) : pick b x 0 ≤ c := by
  cases b with
  | false => exact Nat.zero_le c
  | true => exact h

theorem sumTo_le_const (f : Nat → Nat) (B : Nat) : ∀ n, (∀ i, i < n → f i ≤ B) → sumTo n f ≤ n * B :=
  fun n h => Nat.le_trans (sumTo_le n h) (Nat.le_of_eq (sumTo_const B n))

/-! ## 4. Forms: a bit sequence as a packed number, forwards and reversed -/

theorem eval_tabRev_zero (X : Nat) : ∀ len, evalRadix X (tabRev (fun _ => 0) len) = 0
  | 0 => rfl
  | len + 1 => by
    show 0 + X * evalRadix X (tabRev (fun _ => 0) len) = 0
    rw [eval_tabRev_zero X len, Nat.mul_zero]

/-! ## 6. Blocks along two periods: the product of two developed rows -/

def sameB (a b : Bool) : Bool :=
  match a with
  | true => b
  | false =>
    match b with
    | true => false
    | false => true

def diffB (a b : Bool) : Bool :=
  match a with
  | true =>
    match b with
    | true => false
    | false => true
  | false => b

theorem block_lt {Q a h n : Nat} (hQ : Q < a) (hh : h < n) : Q * n + h < a * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hh (Q * n))
    (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul Q n).symm) (Nat.mul_le_mul_right n hQ))

theorem block_div {Q h n : Nat} (hh : h < n) : (Q * n + h) / n = Q ∧ (Q * n + h) % n = h :=
  components (Q * n + h) n Q h (Nat.lt_of_le_of_lt (Nat.zero_le h) hh) hh
    (congrArg (· + h) (Nat.mul_comm n Q))

/-! ## 7. The certificate, its checker and its array -/

/-- All of `f 0, ..., f (n - 1)` hold. -/
noncomputable def allTo (f : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allTo_get (f : Nat → Bool) : ∀ n, allTo f n = true → ∀ k, k < n → f k = true
  | 0, _, k, h => absurd h (Nat.not_lt_of_le (Nat.zero_le k))
  | n + 1, h, k, hk =>
    Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk))
      (fun e => (congrArg f e).trans (both_true h).1)
      (fun l => allTo_get f n (both_true h).2 k l)

/-- `f n`, with `n` evaluated first. -/
noncomputable def force {α : Type} (f : Nat → α) (n : Nat) : α :=
  Nat.rec (f 0) (fun k _ => f k) (Nat.succ n)

namespace Dev

/-! ## 8. What the checks establish -/

theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem lt_split {a n : Nat} (h : a < n) : a + ((n - (a + 1)) + 1) = n :=
  (Nat.add_left_comm a (n - (a + 1)) 1).trans (putBack h)

/-! ## 9. Rows of the array -/

theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (blt_lt hb) (Nat.not_lt_of_le h)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem sub_lt_of {i a b : Nat} (hle : a ≤ i) (h : i < a + b) : i - a < b :=
  Or.elim (Nat.lt_or_ge (i - a) b) id (fun hge => absurd h (Nat.not_lt_of_le
    (Nat.le_trans (Nat.add_le_add_left hge a)
      (Nat.le_of_eq ((Nat.add_comm _ _).trans (putBack hle))))))

end Dev

/-! ## 10. Hadamard matrices -/

/-- Number of columns in which two rows of bits agree. -/
def agree (n : Nat) (r s : Nat → Nat) : Nat :=
  sumTo n (fun k => r k * s k + (1 - r k) * (1 - s k))

/-- A matrix of bits (one for `+1`, zero for `-1`) is a Hadamard matrix of order `n`: any two
    different rows agree in exactly half of the columns. -/
def Hadamard (n : Nat) (H : Nat → Nat → Nat) : Prop :=
  (∀ i j, i < n → j < n → H i j ≤ 1) ∧
    ∀ i j, i < n → j < n → i ≠ j → 2 * agree n (H i) (H j) = n

theorem bit_cases {a : Nat} (h : a ≤ 1) : a = 0 ∨ a = 1 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a => exact Or.inr (congrArg Nat.succ (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)))

theorem agree_comm (n : Nat) (r s : Nat → Nat) : agree n r s = agree n s r :=
  sumTo_congr n (fun k _ => by rw [Nat.mul_comm (r k), Nat.mul_comm (1 - r k)])

/-! ## 11. The same matrix over any commutative ring (M1) -/

/-- Number of columns in which two rows of bits differ. -/
def differ (n : Nat) (r s : Nat → Nat) : Nat :=
  sumTo n (fun k => r k * (1 - s k) + (1 - r k) * s k)

theorem bit_split {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a * b + (1 - a) * (1 - b) = 1 ∧ a * (1 - b) + (1 - a) * b = 0) ∨
      (a * b + (1 - a) * (1 - b) = 0 ∧ a * (1 - b) + (1 - a) * b = 1) :=
  Or.elim (bit_cases ha)
    (fun h0 => Or.elim (bit_cases hb) (fun h1 => by rw [h0, h1]; exact Or.inl ⟨rfl, rfl⟩)
      (fun h1 => by rw [h0, h1]; exact Or.inr ⟨rfl, rfl⟩))
    (fun h0 => Or.elim (bit_cases hb) (fun h1 => by rw [h0, h1]; exact Or.inr ⟨rfl, rfl⟩)
      (fun h1 => by rw [h0, h1]; exact Or.inl ⟨rfl, rfl⟩))

theorem agree_differ (n : Nat) (r s : Nat → Nat) (hr : ∀ k, k < n → r k ≤ 1)
    (hs : ∀ k, k < n → s k ≤ 1) : agree n r s + differ n r s = n := by
  show sumTo n (fun k => r k * s k + (1 - r k) * (1 - s k)) +
    sumTo n (fun k => r k * (1 - s k) + (1 - r k) * s k) = n
  rw [← sumTo_add, sumTo_congr n (fun k hk => show r k * s k + (1 - r k) * (1 - s k) +
      (r k * (1 - s k) + (1 - r k) * s k) = 1 from
    Or.elim (bit_split (hr k hk) (hs k hk)) (fun e => by rw [e.1, e.2]) (fun e => by rw [e.1, e.2])),
    sumTo_const 1 n, Nat.mul_one]

open Core.Algebra

/-- The sign of a bit in a ring: `1` for one, `-1` for zero. -/
def sgn {α : Type} (R : CRing α) (b : Nat) : α :=
  match b with
  | 0 => R.neg R.one
  | _ + 1 => R.one

/-- A finite sum in a ring. -/
def sumR {α : Type} (R : CRing α) : Nat → (Nat → α) → α
  | 0, _ => R.zero
  | n + 1, f => R.add (sumR R n f) (f n)

/-- `k` times the one of a ring. -/
def ofN {α : Type} (R : CRing α) : Nat → α
  | 0 => R.zero
  | k + 1 => R.add (ofN R k) R.one

theorem neg_unique {α : Type} (R : CRing α) {x y : α} (h : R.add x y = R.zero) : y = R.neg x :=
  R.add_left_cancel (h.trans (R.add_neg x).symm)

theorem neg_neg_w {α : Type} (R : CRing α) (a : α) : R.neg (R.neg a) = a :=
  (neg_unique R (R.neg_add a)).symm

theorem neg_add_w {α : Type} (R : CRing α) (a b : α) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) :=
  (neg_unique R (by
    rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
      R.add_neg b, R.add_zero, R.add_neg])).symm

theorem sgn_mul {α : Type} (R : CRing α) {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a * b + (1 - a) * (1 - b) = 1 ∧ a * (1 - b) + (1 - a) * b = 0 ∧
        R.mul (sgn R a) (sgn R b) = R.one) ∨
      (a * b + (1 - a) * (1 - b) = 0 ∧ a * (1 - b) + (1 - a) * b = 1 ∧
        R.mul (sgn R a) (sgn R b) = R.neg R.one) :=
  Or.elim (bit_cases ha)
    (fun h0 => Or.elim (bit_cases hb)
      (fun h1 => by
        rw [h0, h1]
        exact Or.inl ⟨rfl, rfl, (R.neg_mul R.one (R.neg R.one)).trans
          ((congrArg R.neg (R.one_mul _)).trans (neg_neg_w R R.one))⟩)
      (fun h1 => by
        rw [h0, h1]
        exact Or.inr ⟨rfl, rfl, R.mul_one _⟩))
    (fun h0 => Or.elim (bit_cases hb)
      (fun h1 => by
        rw [h0, h1]
        exact Or.inr ⟨rfl, rfl, R.one_mul _⟩)
      (fun h1 => by
        rw [h0, h1]
        exact Or.inl ⟨rfl, rfl, R.one_mul _⟩))

/-- M1. In any commutative ring the inner product of two rows of signs is the number of
    agreements minus the number of disagreements. -/
theorem sign_sum {α : Type} (R : CRing α) (r s : Nat → Nat) : ∀ n,
    (∀ k, k < n → r k ≤ 1) → (∀ k, k < n → s k ≤ 1) →
    sumR R n (fun k => R.mul (sgn R (r k)) (sgn R (s k))) =
      R.add (ofN R (agree n r s)) (R.neg (ofN R (differ n r s)))
  | 0, _, _ => (R.add_neg R.zero).symm
  | n + 1, hr, hs => by
    have ih := sign_sum R r s n (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      (fun k hk => hs k (Nat.lt_succ_of_lt hk))
    show R.add (sumR R n (fun k => R.mul (sgn R (r k)) (sgn R (s k))))
        (R.mul (sgn R (r n)) (sgn R (s n))) =
      R.add (ofN R (agree n r s + (r n * s n + (1 - r n) * (1 - s n))))
        (R.neg (ofN R (differ n r s + (r n * (1 - s n) + (1 - r n) * s n))))
    rw [ih]
    exact Or.elim (sgn_mul R (hr n (Nat.lt_succ_self n)) (hs n (Nat.lt_succ_self n)))
      (fun e => by
        rw [e.1, e.2.1, e.2.2]
        show R.add (R.add (ofN R (agree n r s)) (R.neg (ofN R (differ n r s)))) R.one =
          R.add (R.add (ofN R (agree n r s)) R.one) (R.neg (ofN R (differ n r s)))
        rw [R.add_assoc, R.add_comm (R.neg _) R.one, ← R.add_assoc])
      (fun e => by
        rw [e.1, e.2.1, e.2.2]
        show R.add (R.add (ofN R (agree n r s)) (R.neg (ofN R (differ n r s)))) (R.neg R.one) =
          R.add (ofN R (agree n r s)) (R.neg (R.add (ofN R (differ n r s)) R.one))
        rw [neg_add_w, R.add_assoc])

/-- M1. The rows of a Hadamard matrix, as signs in any commutative ring, are orthogonal. -/
theorem gram_zero {α : Type} (R : CRing α) (n : Nat) (H : Nat → Nat → Nat) (hH : Hadamard n H)
    (i j : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    sumR R n (fun k => R.mul (sgn R (H i k)) (sgn R (H j k))) = R.zero := by
  have hr : ∀ k, k < n → H i k ≤ 1 := fun k hk => hH.1 i k hi hk
  have hs : ∀ k, k < n → H j k ≤ 1 := fun k hk => hH.1 j k hj hk
  have e : agree n (H i) (H j) = differ n (H i) (H j) := by
    have t := agree_differ n (H i) (H j) hr hs
    have u := hH.2 i j hi hj hne
    rw [Nat.two_mul] at u
    exact cancelL _ (u.trans t.symm)
  rw [sign_sum R (H i) (H j) n hr hs, e]
  exact R.add_neg _

theorem agree_self (n : Nat) (r : Nat → Nat) (hr : ∀ k, k < n → r k ≤ 1) :
    agree n r r = n ∧ differ n r r = 0 := by
  have t : ∀ a : Nat, a ≤ 1 → a * a + (1 - a) * (1 - a) = 1 ∧ a * (1 - a) + (1 - a) * a = 0 :=
    fun a ha => Or.elim (bit_cases ha) (fun h0 => by rw [h0]; exact ⟨rfl, rfl⟩)
      (fun h0 => by rw [h0]; exact ⟨rfl, rfl⟩)
  exact ⟨(sumTo_congr n (fun k hk => (t (r k) (hr k hk)).1)).trans
      ((sumTo_const 1 n).trans (Nat.mul_one n)),
    (sumTo_congr n (fun k hk => (t (r k) (hr k hk)).2)).trans (sumTo_zero n)⟩

/-- M1. Every row of signs has square norm the order. -/
theorem gram_diag {α : Type} (R : CRing α) (n : Nat) (H : Nat → Nat → Nat) (hH : Hadamard n H)
    (i : Nat) (hi : i < n) :
    sumR R n (fun k => R.mul (sgn R (H i k)) (sgn R (H i k))) = ofN R n := by
  have hr : ∀ k, k < n → H i k ≤ 1 := fun k hk => hH.1 i k hi hk
  rw [sign_sum R (H i) (H i) n hr hr, (agree_self n (H i) hr).1, (agree_self n (H i) hr).2]
  show R.add (ofN R n) (R.neg R.zero) = ofN R n
  rw [← neg_unique R (R.zero_add R.zero), R.add_zero]

/-! ## 12. The same count on machine words (M5, M6) and back to the matrix (M7) -/

/-- M5. One column of the agreement count of two rows of bits. -/
def agreeStepWord (acc a b : UInt64) : UInt64 := acc + (a * b + (1 - a) * (1 - b))

/-- M5. Do twice the agreements make the order? One for yes, zero for no. -/
def halfWord (acc n : UInt64) : UInt64 :=
  if acc + acc < n then 0 else if n < acc + acc then 0 else 1

/-- The word a checker holds after the first `n` columns of two rows. -/
noncomputable def agreeAcc (r s : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => agreeStepWord (agreeAcc r s n) (r n) (s n)

/-- M5. One step of the checker is one call of the kernel. -/
theorem agreeAcc_step (r s : Nat → UInt64) (n : Nat) :
    agreeAcc r s (n + 1) = agreeStepWord (agreeAcc r s n) (r n) (s n) := rfl

theorem bit_agree_le {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a * b + (1 - a) * (1 - b) ≤ 1 :=
  Or.elim (bit_split ha hb) (fun e => Nat.le_of_eq e.1)
    (fun e => Nat.le_trans (Nat.le_of_eq e.1) (Nat.zero_le 1))

theorem agree_le (n : Nat) (r s : Nat → Nat) (hr : ∀ k, k < n → r k ≤ 1)
    (hs : ∀ k, k < n → s k ≤ 1) : agree n r s ≤ n :=
  Nat.le_trans (sumTo_le_const _ 1 n (fun k hk => bit_agree_le (hr k hk) (hs k hk)))
    (Nat.le_of_eq (Nat.mul_one n))

/-- M6. For all words: one step of the kernel adds one agreement, without wrapping. -/
theorem agreeStepWord_exact (acc a b : UInt64) (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1)
    (hacc : acc.toNat + 1 < 2 ^ 64) :
    (agreeStepWord acc a b).toNat = acc.toNat + (a.toNat * b.toNat + (1 - a.toNat) * (1 - b.toNat)) := by
  have one : (1 : UInt64).toNat = 1 := rfl
  have small : ∀ x y : Nat, x ≤ 1 → y ≤ 1 → noWrap64 (x * y) := fun x y hx hy =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by decide)
  have e1 := u64_mul_noWrap a b (small _ _ ha hb)
  have e2 : (1 - a).toNat = 1 - a.toNat := u64_sub_noWrap 1 a ha
  have e3 : (1 - b).toNat = 1 - b.toNat := u64_sub_noWrap 1 b hb
  have e4 : ((1 - a) * (1 - b)).toNat = (1 - a.toNat) * (1 - b.toNat) := by
    have t := u64_mul_noWrap (1 - a) (1 - b) (by
      rw [e2, e3]
      exact small _ _ (Nat.sub_le 1 _) (Nat.sub_le 1 _))
    rw [e2, e3] at t
    exact t
  have le1 := bit_agree_le ha hb
  have e5 : (a * b + (1 - a) * (1 - b)).toNat = a.toNat * b.toNat + (1 - a.toNat) * (1 - b.toNat) := by
    have t := u64_add_noWrap (a * b) ((1 - a) * (1 - b)) (by
      rw [e1, e4]
      exact Nat.lt_of_le_of_lt le1 (by decide))
    rw [e1, e4] at t
    exact t
  have t := u64_add_noWrap acc (a * b + (1 - a) * (1 - b)) (by
    rw [e5]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left le1 _) hacc)
  rw [e5] at t
  exact t

/-- M6. After every prefix of the columns the word is the number of agreements so far. -/
theorem agreeAcc_exact (r s : Nat → UInt64) : ∀ n,
    (∀ k, k < n → (r k).toNat ≤ 1) → (∀ k, k < n → (s k).toNat ≤ 1) → n < 2 ^ 64 →
    (agreeAcc r s n).toNat = agree n (fun k => (r k).toNat) (fun k => (s k).toNat)
  | 0, _, _, _ => rfl
  | n + 1, hr, hs, hn => by
    have hr' := fun k (hk : k < n) => hr k (Nat.lt_succ_of_lt hk)
    have hs' := fun k (hk : k < n) => hs k (Nat.lt_succ_of_lt hk)
    have ih := agreeAcc_exact r s n hr' hs' (Nat.lt_of_succ_lt hn)
    have t := agreeStepWord_exact (agreeAcc r s n) (r n) (s n) (hr n (Nat.lt_succ_self n))
      (hs n (Nat.lt_succ_self n)) (by
        rw [ih]
        exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (agree_le n _ _ hr' hs')) hn)
    rw [ih] at t
    exact (congrArg UInt64.toNat (agreeAcc_step r s n)).trans t

/-- M6. For all words: the kernel answers one exactly when twice the count is the order. -/
theorem halfWord_one_iff (acc n : UInt64) (h : noWrap64 (acc.toNat + acc.toNat)) :
    halfWord acc n = 1 ↔ 2 * acc.toNat = n.toNat := by
  have e := u64_add_noWrap acc acc h
  constructor
  · intro hw
    have t := congrArg UInt64.toNat ((eqWord64_eq_one_iff (acc + acc) n).mp hw)
    rw [e] at t
    rw [Nat.two_mul]
    exact t
  · intro hw
    exact (eqWord64_eq_one_iff (acc + acc) n).mpr (u64_eq_of_toNat (by
      rw [e, ← Nat.two_mul]
      exact hw))

/-- M2/M7. The run of the two kernels over all pairs of rows accepts exactly the Hadamard
    matrices. -/
theorem words_hadamard (n : Nat) (nw : UInt64) (hn : nw.toNat = n) (h2 : 2 * n < 2 ^ 64)
    (H : Nat → Nat → UInt64) (hb : ∀ i j, i < n → j < n → (H i j).toNat ≤ 1) :
    (∀ i j, i < n → j < n → i ≠ j → halfWord (agreeAcc (H i) (H j) n) nw = 1) ↔
      Hadamard n (fun i j => (H i j).toNat) := by
  have hlt : n < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left n n) (Nat.le_of_eq (Nat.two_mul n).symm)) h2
  have key : ∀ i j, i < n → j < n →
      (halfWord (agreeAcc (H i) (H j) n) nw = 1 ↔
        2 * agree n (fun k => (H i k).toNat) (fun k => (H j k).toNat) = n) := fun i j hi hj => by
    have ex := agreeAcc_exact (H i) (H j) n (fun k hk => hb i k hi hk) (fun k hk => hb j k hj hk) hlt
    have t := halfWord_one_iff (agreeAcc (H i) (H j) n) nw (by
      rw [ex, ← Nat.two_mul]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
        (agree_le n _ _ (fun k hk => hb i k hi hk) (fun k hk => hb j k hj hk))) h2)
    rw [ex, hn] at t
    exact t
  exact ⟨fun h => ⟨hb, fun i j hi hj hne => (key i j hi hj).mp (h i j hi hj hne)⟩,
    fun h i j hi hj hne => (key i j hi hj).mpr (h.2 i j hi hj hne)⟩

end Core.CspCert

-- [trism-project] module Core.BlockCert

/-!
# Core.BlockCert — L0 packed certificates for bordered arrays of dense blocks

An array of square blocks of order `n`, with a border of constant rows and columns. Every block
is one of a few base tables of bits, read by rows or by columns, possibly complemented, and
possibly with its diagonal lowered from one to zero. Two rows of the array agree in a number of
columns that is a sum, over the blocks they cross, of the agreements of two rows of base
tables, corrected by a constant for a complement and by single entries for a lowered diagonal.
The module proves

* packed numbers with small digits add, scale and compare digit by digit, on one level and on
  two (a row of rows);
* the agreement of two rows of blocks from the agreement of the rows of their base tables, for
  every combination of complements and lowered diagonals;
* a checker on packed numbers whose acceptance implies that the whole array is a Hadamard
  matrix (`checkBlockVM_sound`), and the run of the word kernels of `Core.CspCert` on it.

Bits stand for signs: one for `+1`, zero for `-1`.
-/

namespace Core.BlockCert

open Core.Word
open Core.Radix
open Core.Poly
open Core.Long
open Core.CspCert

/-! ## 1. Packed vectors -/

/-- `a 0, ..., a (L - 1)` as digits in radix `X`, the first one highest. -/
def pack (X L : Nat) (a : Nat → Nat) : Nat := evalRadix X (tabRev a L)

theorem pack_congr {X L : Nat} {a a' : Nat → Nat} (h : ∀ i, i < L → a i = a' i) :
    pack X L a = pack X L a' :=
  congrArg (evalRadix X) (tabRev_congr L h)

theorem pack_add (X : Nat) (a b : Nat → Nat) : ∀ L,
    pack X L a + pack X L b = pack X L (fun i => a i + b i)
  | 0 => rfl
  | L + 1 => by
    show (a L + X * pack X L a) + (b L + X * pack X L b) =
      (a L + b L) + X * pack X L (fun i => a i + b i)
    rw [← pack_add X a b L, Nat.mul_add, add4]

theorem pack_mul (X c : Nat) (a : Nat → Nat) : ∀ L, c * pack X L a = pack X L (fun i => c * a i)
  | 0 => Nat.mul_zero c
  | L + 1 => by
    show c * (a L + X * pack X L a) = c * a L + X * pack X L (fun i => c * a i)
    rw [← pack_mul X c a L, Nat.mul_add, ← mulA, ← mulA, Nat.mul_comm c X]

theorem pack_zero (X : Nat) : ∀ L, pack X L (fun _ => 0) = 0 := eval_tabRev_zero X

theorem pack_sum (X L : Nat) (A : Nat → Nat → Nat) : ∀ n,
    sumTo n (fun q => pack X L (A q)) = pack X L (fun i => sumTo n (fun q => A q i))
  | 0 => (pack_zero X L).symm
  | n + 1 => by
    show sumTo n (fun q => pack X L (A q)) + pack X L (A n) =
      pack X L (fun i => sumTo n (fun q => A q i) + A n i)
    rw [pack_sum X L A n, pack_add]

/-- M3. Packed numbers with digits below the radix are equal only digit by digit. -/
theorem pack_inj (X L c c' : Nat) (hc : c < X) (hc' : c' < X) (a b : Nat → Nat)
    (ha : ∀ i, a i ≤ c) (hb : ∀ i, b i ≤ c') (h : pack X L a = pack X L b) (i : Nat)
    (hi : i < L) : a i = b i := by
  have e := eval_inj X (Nat.lt_of_le_of_lt (Nat.zero_le c) hc) (tabRev a L) (tabRev b L)
    (fun m => Nat.lt_of_le_of_lt (coef_tabRev_le a c ha L m) hc)
    (fun m => Nat.lt_of_le_of_lt (coef_tabRev_le b c' hb L m) hc') h (L - (i + 1))
  have k : i + (L - (i + 1)) + 1 = L := (Nat.add_assoc _ _ _).trans (Dev.lt_split hi)
  rw [coef_tabRev a L (L - (i + 1)) i k, coef_tabRev b L (L - (i + 1)) i k] at e
  exact e

/-- M3. A row of `a` packed rows of `n` digits is one packed row of `a * n` digits. -/
theorem pack_blocks (X n : Nat) (A : Nat → Nat → Nat) : ∀ a,
    pack (X ^ n) a (fun g => pack X n (A g)) = pack X (a * n) (fun i => A (i / n) (i % n))
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | a + 1 => by
    have e0 : (a + 1) * n = n + a * n := (Nat.succ_mul a n).trans (Nat.add_comm _ _)
    have e : tabRev (fun i => A (i / n) (i % n)) (n + a * n) =
        tabRev (A a) n ++ tabRev (fun i => A (i / n) (i % n)) (a * n) :=
      (tabRev_add (fun i => A (i / n) (i % n)) (a * n) n).trans
        (congrArg (· ++ tabRev (fun i => A (i / n) (i % n)) (a * n)) (tabRev_congr n (fun j hj => by
          show A ((j + a * n) / n) ((j + a * n) % n) = A a j
          rw [Nat.add_comm j, (block_div hj).1, (block_div hj).2])))
    show pack X n (A a) + X ^ n * pack (X ^ n) a (fun g => pack X n (A g)) =
      evalRadix X (tabRev (fun i => A (i / n) (i % n)) ((a + 1) * n))
    rw [pack_blocks X n A a, e0, e, evalRadix_append, tabRev_length]
    rfl

/-! ## 2. Loops of the checker -/

/-- `f 0 + ... + f (n - 1)`, one addition per step. -/
noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun k acc => Nat.add acc (f k)) n

theorem sumN_eq (f : Nat → Nat) : ∀ n, sumN n f = sumTo n f
  | 0 => rfl
  | n + 1 => congrArg (· + f n) (sumN_eq f n)

/-- The digits `a 0, ..., a (n - 1)` of `w` bits each, packed by Horner's rule. -/
noncomputable def vecN (w n : Nat) (a : Nat → Nat) : Nat :=
  Nat.rec 0 (fun k acc => Nat.add (Nat.shiftLeft acc w) (a k)) n

theorem vecN_eq (w : Nat) (a : Nat → Nat) : ∀ n, vecN w n a = pack (2 ^ w) n a
  | 0 => rfl
  | n + 1 => by
    show vecN w n a <<< w + a n = a n + 2 ^ w * pack (2 ^ w) n a
    rw [vecN_eq w a n, shl_eq, Nat.add_comm, Nat.mul_comm]

/-- M3. Packed rows stacked in slots of `n` digits are one packed row of `n * n` digits. -/
theorem stack_eq (w n : Nat) (f : Nat → Nat) (A : Nat → Nat → Nat)
    (h : ∀ g, g < n → f g = pack (2 ^ w) n (A g)) :
    vecN (w * n) n f = pack (2 ^ w) (n * n) (fun i => A (i / n) (i % n)) := by
  rw [vecN_eq, pack_congr h, ← pow_mul_w 2 w n, pack_blocks]

/-! ## 3. Rows of bits: agreements, complements and one lowered bit -/

theorem pack_compl (X L : Nat) (y : Nat → Nat) (hy : ∀ i, i < L → y i ≤ 1) :
    pack X L (fun _ => 1) - pack X L y = pack X L (fun i => 1 - y i) := by
  have e : pack X L y + pack X L (fun i => 1 - y i) = pack X L (fun _ => 1) :=
    (pack_add X y (fun i => 1 - y i) L).trans
      (pack_congr (fun i hi => (Nat.add_comm _ _).trans (putBack (hy i hi))))
  rw [← e, add_sub_left]

/-- A bit, complemented when `e` holds. -/
def xb (e : Bool) (a : Nat) : Nat := pick e (1 - a) a

theorem sub_sub_bit {a : Nat} (ha : a ≤ 1) : 1 - (1 - a) = a :=
  Or.elim (bit_cases ha) (fun h => by rw [h]) (fun h => by rw [h])

/-- M3. Complementing rows keeps their agreements when both or neither are complemented, and
    turns them into disagreements otherwise. -/
theorem agree_xb (n : Nat) (f f' : Bool) (r s : Nat → Nat) (hr : ∀ k, k < n → r k ≤ 1)
    (hs : ∀ k, k < n → s k ≤ 1) :
    agree n (fun k => xb f (r k)) (fun k => xb f' (s k)) =
      pick (diffB f f') (differ n r s) (agree n r s) := by
  cases f with
  | false =>
    cases f' with
    | false => rfl
    | true =>
      exact sumTo_congr n (fun k hk => by
        show r k * (1 - s k) + (1 - r k) * (1 - (1 - s k)) = r k * (1 - s k) + (1 - r k) * s k
        rw [sub_sub_bit (hs k hk)])
  | true =>
    cases f' with
    | false =>
      exact sumTo_congr n (fun k hk => by
        show (1 - r k) * s k + (1 - (1 - r k)) * (1 - s k) = r k * (1 - s k) + (1 - r k) * s k
        rw [sub_sub_bit (hr k hk), Nat.add_comm])
    | true =>
      exact sumTo_congr n (fun k hk => by
        show (1 - r k) * (1 - s k) + (1 - (1 - r k)) * (1 - (1 - s k)) =
          r k * s k + (1 - r k) * (1 - s k)
        rw [sub_sub_bit (hr k hk), sub_sub_bit (hs k hk), Nat.add_comm])

/-- One at `g`, zero elsewhere. -/
def dl (g k : Nat) : Nat := pick (Nat.beq k g) 1 0

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem dl_self (g : Nat) : dl g g = 1 := congrArg (fun e => pick e 1 0) (Dev.beq_self g)

theorem dl_ne {g k : Nat} (h : k ≠ g) : dl g k = 0 := congrArg (fun e => pick e 1 0) (beq_ne h)

theorem dl_le (g k : Nat) : dl g k ≤ 1 := pick_le (Nat.beq k g) 1 1 (Nat.le_refl 1)

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

/-- A sum against `dl g` is the term at `g`. -/
theorem sum_dl (g : Nat) (h : Nat → Nat) : ∀ n,
    sumTo n (fun k => dl g k * h k) = pick (Nat.blt g n) (h g) 0
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun k => dl g k * h k) + dl g n * h n = pick (Nat.blt g (n + 1)) (h g) 0
    rw [sum_dl g h n]
    exact Or.elim (lt_trichotomy_w g n)
      (fun hlt => by
        rw [dl_ne (Nat.ne_of_gt hlt), Nat.zero_mul, Nat.add_zero, blt_true hlt,
          blt_true (Nat.lt_succ_of_lt hlt)])
      (fun hge => Or.elim hge
        (fun heq => by
          subst heq
          rw [dl_self, Nat.one_mul, Dev.blt_false (Nat.le_refl g), blt_true (Nat.lt_succ_self g)]
          exact Nat.zero_add _)
        (fun hgt => by
          rw [dl_ne (Nat.ne_of_lt hgt), Nat.zero_mul, Nat.add_zero, Dev.blt_false (Nat.le_of_lt hgt),
            Dev.blt_false hgt]))

/-- A bit and an amount not above it. -/
theorem bit_pair {a ε : Nat} (ha : a ≤ 1) (he : ε ≤ a) :
    (a = 0 ∧ ε = 0) ∨ (a = 1 ∧ ε = 0) ∨ (a = 1 ∧ ε = 1) :=
  Or.elim (bit_cases ha)
    (fun a0 => Or.inl ⟨a0, Nat.eq_zero_of_le_zero (Nat.le_trans he (Nat.le_of_eq a0))⟩)
    (fun a1 => Or.elim (bit_cases (Nat.le_trans he ha))
      (fun e0 => Or.inr (Or.inl ⟨a1, e0⟩)) (fun e1 => Or.inr (Or.inr ⟨a1, e1⟩)))

/-- Lowering two bits by `ε` and `ε'`: the agreement changes by the amounts on the right. -/
theorem ag_cut {a b ε ε' : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (he : ε ≤ a) (he' : ε' ≤ b) :
    (a - ε) * (b - ε') + (1 - (a - ε)) * (1 - (b - ε')) + (ε * (2 * b) + ε' * (2 * a)) =
      a * b + (1 - a) * (1 - b) + (ε * 1 + ε' * 1 + ε' * (ε * 2)) :=
  Or.elim (bit_pair ha he)
    (fun h => Or.elim (bit_pair hb he')
      (fun k => by rw [h.1, h.2, k.1, k.2])
      (fun k => Or.elim k (fun k => by rw [h.1, h.2, k.1, k.2])
        (fun k => by rw [h.1, h.2, k.1, k.2])))
    (fun h => Or.elim h
      (fun h => Or.elim (bit_pair hb he')
        (fun k => by rw [h.1, h.2, k.1, k.2])
        (fun k => Or.elim k (fun k => by rw [h.1, h.2, k.1, k.2])
          (fun k => by rw [h.1, h.2, k.1, k.2])))
      (fun h => Or.elim (bit_pair hb he')
        (fun k => by rw [h.1, h.2, k.1, k.2])
        (fun k => Or.elim k (fun k => by rw [h.1, h.2, k.1, k.2])
          (fun k => by rw [h.1, h.2, k.1, k.2]))))

/-- The row `x` with its bit at `g` lowered by `φ`. -/
def cut (φ g : Nat) (x : Nat → Nat) (k : Nat) : Nat := x k - dl g k * φ

theorem cut_ok (φ g : Nat) (x : Nat → Nat) (hφ : φ ≤ x g) (k : Nat) : dl g k * φ ≤ x k :=
  Or.elim (Decidable.em (k = g))
    (fun e => by
      subst e
      rw [dl_self, Nat.one_mul]
      exact hφ)
    (fun ne => by
      rw [dl_ne ne, Nat.zero_mul]
      exact Nat.zero_le _)

theorem sum3 (n : Nat) (S B1 B2 : Nat → Nat) :
    sumTo n (fun k => S k + (B1 k + B2 k)) = sumTo n S + (sumTo n B1 + sumTo n B2) := by
  rw [sumTo_add S (fun k => B1 k + B2 k) n, sumTo_add B1 B2 n]

theorem sum4 (n : Nat) (S C1 C2 C3 : Nat → Nat) :
    sumTo n (fun k => S k + (C1 k + C2 k + C3 k)) =
      sumTo n S + (sumTo n C1 + sumTo n C2 + sumTo n C3) := by
  rw [sumTo_add S (fun k => C1 k + C2 k + C3 k) n, sumTo_add (fun k => C1 k + C2 k) C3 n,
    sumTo_add C1 C2 n]

/-- M3. Two rows of bits, each with one bit lowered: their agreements against those of the
    rows themselves, by single entries of the rows. -/
theorem agree_cut (n g g' : Nat) (hg : g < n) (hg' : g' < n) (φ φ' : Nat) (x y : Nat → Nat)
    (hx : ∀ k, x k ≤ 1) (hy : ∀ k, y k ≤ 1) (hφ : φ ≤ x g) (hφ' : φ' ≤ y g') :
    agree n (cut φ g x) (cut φ' g' y) + (φ * (2 * y g) + φ' * (2 * x g')) =
      agree n x y + (φ * 1 + φ' * 1 + φ' * (dl g g' * φ * 2)) := by
  have key : sumTo n (fun k => (cut φ g x k * cut φ' g' y k +
        (1 - cut φ g x k) * (1 - cut φ' g' y k)) +
        (dl g k * (φ * (2 * y k)) + dl g' k * (φ' * (2 * x k)))) =
      sumTo n (fun k => (x k * y k + (1 - x k) * (1 - y k)) +
        (dl g k * (φ * 1) + dl g' k * (φ' * 1) + dl g' k * (φ' * (dl g k * φ * 2)))) :=
    sumTo_congr n (fun k _ => by
      have t := ag_cut (hx k) (hy k) (cut_ok φ g x hφ k) (cut_ok φ' g' y hφ' k)
      rw [mulA (dl g k) φ (2 * y k), mulA (dl g' k) φ' (2 * x k), mulA (dl g k) φ 1,
        mulA (dl g' k) φ' 1, mulA (dl g' k) φ' (dl g k * φ * 2)] at t
      exact t)
  rw [sum3, sum4, sum_dl, sum_dl, sum_dl, sum_dl, sum_dl, blt_true hg, blt_true hg'] at key
  exact key

/-- M3. One block against another, complemented or not, each with one bit lowered. -/
theorem seg_agree (n g g' : Nat) (hg : g < n) (hg' : g' < n) (f f' : Bool) (φ φ' : Nat)
    (x y : Nat → Nat) (hx : ∀ k, x k ≤ 1) (hy : ∀ k, y k ≤ 1) (hφ : φ ≤ x g) (hφ' : φ' ≤ y g') :
    agree n (fun k => xb f (cut φ g x k)) (fun k => xb f' (cut φ' g' y k)) +
        pick (diffB f f') (agree n x y + (φ * 1 + φ' * 1 + φ' * (dl g g' * φ * 2)))
          (φ * (2 * y g) + φ' * (2 * x g')) =
      pick (diffB f f') (n * 1 + (φ * (2 * y g) + φ' * (2 * x g')))
        (agree n x y + (φ * 1 + φ' * 1 + φ' * (dl g g' * φ * 2))) := by
  have hc : ∀ k, k < n → cut φ g x k ≤ 1 := fun k _ => Nat.le_trans (Nat.sub_le _ _) (hx k)
  have hc' : ∀ k, k < n → cut φ' g' y k ≤ 1 := fun k _ => Nat.le_trans (Nat.sub_le _ _) (hy k)
  have e2 := agree_cut n g g' hg hg' φ φ' x y hx hy hφ hφ'
  have e3 := agree_differ n (cut φ g x) (cut φ' g' y) hc hc'
  rw [agree_xb n f f' (cut φ g x) (cut φ' g' y) hc hc']
  cases diffB f f' with
  | false => exact e2
  | true =>
    show differ n (cut φ g x) (cut φ' g' y) +
        (agree n x y + (φ * 1 + φ' * 1 + φ' * (dl g g' * φ * 2))) =
      n * 1 + (φ * (2 * y g) + φ' * (2 * x g'))
    rw [← e2, ← Nat.add_assoc, Nat.add_comm (differ n (cut φ g x) (cut φ' g' y)), e3, Nat.mul_one]

/-- A constant row against a block row: the agreements are the ones of the block row, or the
    zeros when they are counted against a zero. -/
theorem agree_bit (n β : Nat) (hβ : β ≤ 1) (f : Bool) (r : Nat → Nat) (hr : ∀ k, k < n → r k ≤ 1) :
    agree n (fun _ => β) (fun k => xb f (r k)) + pick (sameB (Nat.beq β 1) f) (sumTo n r) 0 =
      pick (sameB (Nat.beq β 1) f) (n * 1) (sumTo n r) := by
  have cs : sumTo n (fun k => 1 - r k) + sumTo n r = n * 1 := by
    rw [← sumTo_add (fun k => 1 - r k) r n, sumTo_congr n (fun k hk => putBack (hr k hk)),
      sumTo_const]
  exact Or.elim (bit_cases hβ)
    (fun b0 => by
      subst b0
      cases f with
      | false =>
        have e : agree n (fun _ => 0) (fun k => xb false (r k)) = sumTo n (fun k => 1 - r k) :=
          sumTo_congr n (fun k _ => by
            show 0 * r k + (1 - 0) * (1 - r k) = 1 - r k
            rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul])
        rw [e]
        exact cs
      | true =>
        have e : agree n (fun _ => 0) (fun k => xb true (r k)) = sumTo n r :=
          sumTo_congr n (fun k hk => by
            show 0 * (1 - r k) + (1 - 0) * (1 - (1 - r k)) = r k
            rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul, sub_sub_bit (hr k hk)])
        rw [e]
        rfl)
    (fun b1 => by
      subst b1
      cases f with
      | false =>
        have e : agree n (fun _ => 1) (fun k => xb false (r k)) = sumTo n r :=
          sumTo_congr n (fun k _ => by
            show 1 * r k + (1 - 1) * (1 - r k) = r k
            rw [Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero])
        rw [e]
        rfl
      | true =>
        have e : agree n (fun _ => 1) (fun k => xb true (r k)) = sumTo n (fun k => 1 - r k) :=
          sumTo_congr n (fun k _ => by
            show 1 * (1 - r k) + (1 - 1) * (1 - (1 - r k)) = 1 - r k
            rw [Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero])
        rw [e]
        exact cs)

theorem weight_cut (n g : Nat) (hg : g < n) (φ : Nat) (x : Nat → Nat) (hφ : φ ≤ x g) :
    sumTo n (cut φ g x) + φ * 1 = sumTo n x := by
  have e : sumTo n (fun k => cut φ g x k + dl g k * φ) = sumTo n x :=
    sumTo_congr n (fun k _ => putBack (cut_ok φ g x hφ k))
  rw [sumTo_add (cut φ g x) (fun k => dl g k * φ) n, sum_dl g (fun _ => φ) n, blt_true hg] at e
  rw [Nat.mul_one]
  exact e

/-- M3. A constant row against one block, complemented or not, with one bit lowered. -/
theorem bord_agree (n g : Nat) (hg : g < n) (β : Nat) (hβ : β ≤ 1) (f : Bool) (φ : Nat)
    (x : Nat → Nat) (hx : ∀ k, x k ≤ 1) (hφ : φ ≤ x g) :
    agree n (fun _ => β) (fun k => xb f (cut φ g x k)) +
        pick (sameB (Nat.beq β 1) f) (sumTo n x) (φ * 1) =
      pick (sameB (Nat.beq β 1) f) (n * 1 + φ * 1) (sumTo n x) := by
  have w := weight_cut n g hg φ x hφ
  have ab := agree_bit n β hβ f (cut φ g x) (fun k _ => Nat.le_trans (Nat.sub_le _ _) (hx k))
  revert ab
  cases sameB (Nat.beq β 1) f with
  | false =>
    intro ab
    have ab' : agree n (fun _ => β) (fun k => xb f (cut φ g x k)) = sumTo n (cut φ g x) := ab
    show agree n (fun _ => β) (fun k => xb f (cut φ g x k)) + φ * 1 = sumTo n x
    rw [ab', w]
  | true =>
    intro ab
    have ab' : agree n (fun _ => β) (fun k => xb f (cut φ g x k)) + sumTo n (cut φ g x) = n * 1 := ab
    show agree n (fun _ => β) (fun k => xb f (cut φ g x k)) + sumTo n x = n * 1 + φ * 1
    rw [← w, ← Nat.add_assoc, ab']

theorem cancel_mid {A1 A2 N1 P2 G P1 R : Nat} (e1 : A1 + N1 = G + P1) (e2 : A2 + (G + P2) = R) :
    (A1 + A2) + (N1 + P2) = P1 + R := by
  have t : G + ((A1 + A2) + (N1 + P2)) = G + (P1 + R) := by
    rw [← Nat.add_assoc G P1 R, ← e1, ← e2, add4 A1 N1 A2 (G + P2), Nat.add_left_comm N1 G P2,
      Nat.add_left_comm (A1 + A2) G (N1 + P2)]
  exact cancelL G t

/-- M3. Two blocks side by side. When the same two rows of base tables meet in both and exactly
    one of the two is complemented (`z`), their agreements `G` cancel and need not be known. -/
theorem pair_sum (z D1 D2 : Bool) (A1 A2 G1 G2 P1 P2 N1 N2 n : Nat)
    (hz : z = true → G1 = G2 ∧ diffB D1 D2 = true)
    (e1 : A1 + pick D1 (G1 + P1) N1 = pick D1 (n + N1) (G1 + P1))
    (e2 : A2 + pick D2 (G2 + P2) N2 = pick D2 (n + N2) (G2 + P2)) :
    (A1 + A2) + (pick D1 (pick z 0 G1 + P1) N1 + pick D2 (pick z 0 G2 + P2) N2) =
      pick D1 (n + N1) (pick z 0 G1 + P1) + pick D2 (n + N2) (pick z 0 G2 + P2) := by
  cases z with
  | false =>
    show (A1 + A2) + (pick D1 (G1 + P1) N1 + pick D2 (G2 + P2) N2) =
      pick D1 (n + N1) (G1 + P1) + pick D2 (n + N2) (G2 + P2)
    rw [add4, e1, e2]
  | true =>
    have hG := (hz rfl).1
    have hD := (hz rfl).2
    subst hG
    cases D1 with
    | false =>
      cases D2 with
      | false => exact Bool.noConfusion hD
      | true =>
        have e1' : A1 + N1 = G1 + P1 := e1
        have e2' : A2 + (G1 + P2) = n + N2 := e2
        show (A1 + A2) + (N1 + (0 + P2)) = (0 + P1) + (n + N2)
        rw [Nat.zero_add, Nat.zero_add]
        exact cancel_mid e1' e2'
    | true =>
      cases D2 with
      | false =>
        have e1' : A1 + (G1 + P1) = n + N1 := e1
        have e2' : A2 + N2 = G1 + P2 := e2
        show (A1 + A2) + ((0 + P1) + N2) = (n + N1) + (0 + P2)
        rw [Nat.zero_add, Nat.zero_add, Nat.add_comm A1 A2, Nat.add_comm P1 N2,
          Nat.add_comm (n + N1) P2]
        exact cancel_mid e2' e1'
      | true => exact Bool.noConfusion hD

theorem agree_split (m n b : Nat) (R S : Nat → Nat) :
    agree (m * n + b) R S =
      sumTo m (fun q => agree n (fun k => R (q * n + k)) (fun k => S (q * n + k))) +
        agree b (fun c => R (m * n + c)) (fun c => S (m * n + c)) :=
  (sumTo_append (fun k => R k * S k + (1 - R k) * (1 - S k)) (m * n) b).trans
    (congrArg (· + agree b (fun c => R (m * n + c)) (fun c => S (m * n + c)))
      (sumTo_blocks n (fun k => R k * S k + (1 - R k) * (1 - S k)) m))

theorem agree_congr {n : Nat} {r r' s s' : Nat → Nat} (hr : ∀ k, k < n → r k = r' k)
    (hs : ∀ k, k < n → s k = s' k) : agree n r s = agree n r' s' :=
  sumTo_congr n (fun k hk => by
    show r k * s k + (1 - r k) * (1 - s k) = r' k * s' k + (1 - r' k) * (1 - s' k)
    rw [hr k hk, hs k hk])

theorem sumTo_mul_left (c : Nat) (a : Nat → Nat) (m : Nat) :
    sumTo m (fun q => c * a q) = c * sumTo m a :=
  (sumTo_congr m (fun q _ => Nat.mul_comm c (a q))).trans
    ((sumTo_mul_right a c m).trans (Nat.mul_comm _ _))

theorem xb_le (e : Bool) {a : Nat} (ha : a ≤ 1) : xb e a ≤ 1 := by
  cases e with
  | false => exact ha
  | true => exact Nat.sub_le 1 a

theorem add_congr {a a' b b' : Nat} (h1 : a = a') (h2 : b = b') : a + b = a' + b' := by
  rw [h1, h2]

/-- The balance of two rows: agreements `SA` in the blocks and `BA` in the border, against the
    two sides `SP` and `SN` of the checked equation. -/
theorem balance {SA SN SP BA H : Nat} (e1 : SA + SN = SP) (e2 : SP + BA = SN + H) :
    SA + BA = H :=
  Core.Word.cancelR SN (by rw [Nat.add_right_comm, e1, e2, Nat.add_comm])

/-! ## 4. Numbers that pack digits within a bound -/

/-- `v` packs the digits `a`, none above `c`. -/
def Rep (X L c v : Nat) (a : Nat → Nat) : Prop := v = pack X L a ∧ ∀ i, a i ≤ c

theorem rep_add {X L c c' v v' : Nat} {a a' : Nat → Nat} (h : Rep X L c v a)
    (h' : Rep X L c' v' a') : Rep X L (c + c') (v + v') (fun i => a i + a' i) :=
  ⟨by rw [h.1, h'.1, pack_add], fun i => Nat.add_le_add (h.2 i) (h'.2 i)⟩

theorem rep_mul {X L c v : Nat} {a : Nat → Nat} (k : Nat) (h : Rep X L c v a) :
    Rep X L (k * c) (k * v) (fun i => k * a i) :=
  ⟨by rw [h.1, pack_mul], fun i => Nat.mul_le_mul_left k (h.2 i)⟩

theorem rep_mulr {X L c v : Nat} {a : Nat → Nat} (k : Nat) (h : Rep X L c v a) :
    Rep X L (c * k) (v * k) (fun i => a i * k) :=
  ⟨by
    rw [h.1, Nat.mul_comm, pack_mul]
    exact pack_congr (fun i _ => Nat.mul_comm k (a i)), fun i => Nat.mul_le_mul_right k (h.2 i)⟩

theorem rep_pick {X L c v v' : Nat} {a a' : Nat → Nat} (e : Bool) (h : Rep X L c v a)
    (h' : Rep X L c v' a') : Rep X L c (pick e v v') (fun i => pick e (a i) (a' i)) := by
  cases e with
  | false => exact h'
  | true => exact h

theorem rep_mono {X L c c' v : Nat} {a : Nat → Nat} (hc : c ≤ c') (h : Rep X L c v a) :
    Rep X L c' v a :=
  ⟨h.1, fun i => Nat.le_trans (h.2 i) hc⟩

theorem rep_congr {X L c v : Nat} {a a' : Nat → Nat} (e : ∀ i, a i = a' i) (h : Rep X L c v a) :
    Rep X L c v a' :=
  ⟨h.1.trans (pack_congr (fun i _ => e i)), fun i => Nat.le_trans (Nat.le_of_eq (e i).symm) (h.2 i)⟩

theorem rep_zero (X L c : Nat) : Rep X L c 0 (fun _ => 0) :=
  ⟨(pack_zero X L).symm, fun _ => Nat.zero_le c⟩

theorem rep_sum {X L c : Nat} {f : Nat → Nat} {A : Nat → Nat → Nat}
    (h : ∀ q, Rep X L c (f q) (A q)) (n : Nat) :
    Rep X L (n * c) (sumTo n f) (fun i => sumTo n (fun q => A q i)) :=
  ⟨(sumTo_congr n (fun q _ => (h q).1)).trans (pack_sum X L A n),
    fun i => sumTo_le_const _ c n (fun q _ => (h q).2 i)⟩

/-- M3. Equal numbers whose digits stay below the radix have equal digits. -/
theorem rep_inj {X L c c' v v' : Nat} {a a' : Nat → Nat} (h : Rep X L c v a)
    (h' : Rep X L c' v' a') (hc : c < X) (hc' : c' < X) (e : v = v') (i : Nat) (hi : i < L) :
    a i = a' i :=
  pack_inj X L c c' hc hc' a a' h.2 h'.2 (h.1.symm.trans (e.trans h'.1)) i hi

/-! ## 5. The certificate, its checker and its array -/

/-- A block is named by a code: bit 0 lowers its diagonal, bit 1 complements it, bit 2 reads
    the base table by columns, and the rest is the number of the table. -/
def cFlip (c : Nat) : Nat := Nat.mod c 2
noncomputable def cCmp (c : Nat) : Bool := Nat.beq (Nat.mod (Nat.div c 2) 2) 1
def cOri (c : Nat) : Nat := Nat.mod (Nat.div c 4) 2
def cBase (c : Nat) : Nat := Nat.div (Nat.div c 4) 2

theorem cFlip_le (c : Nat) : cFlip c ≤ 1 := Nat.le_of_lt_succ (rem_lt c 2 (Nat.zero_lt_succ 1))
theorem cOri_le (c : Nat) : cOri c ≤ 1 := Nat.le_of_lt_succ (rem_lt _ 2 (Nat.zero_lt_succ 1))

/-- Two blocks side by side cancel: the same table read the same way in both, for either row,
    and exactly one of the two meetings complemented. -/
noncomputable def cancel (c1 c1' c2 c2' : Nat) : Bool :=
  Nat.beq (Nat.div c1 4) (Nat.div c2 4) && (Nat.beq (Nat.div c1' 4) (Nat.div c2' 4) &&
    diffB (diffB (cCmp c1) (cCmp c1')) (diffB (cCmp c2) (cCmp c2')))

theorem pick_flag {φ : Nat} (h : φ ≤ 1) (a : Nat) : pick (Nat.beq φ 1) a 0 = φ * a :=
  Or.elim (bit_cases h)
    (fun e => by
      subst e
      exact (Nat.zero_mul a).symm)
    (fun e => by
      subst e
      exact (Nat.one_mul a).symm)

/-- Packed data of a bordered array of `2h × 2h` blocks of order `n` with a border of width
    `b`: base tables of `n * n` bits, a code for every block, the bits of the border columns
    (one row of bits for each row of blocks), of the border rows (one bit for each column of
    blocks) and of the corner. Digits of the checker have `w` bits. -/
structure Blk where
  w : Nat
  n : Nat
  h : Nat
  b : Nat
  tabs : Nat
  desc : Nat
  cols : Nat
  rows : Nat
  corner : Nat

/-- The table of a circulant block from its first row `r` of `n` bits: row `g` is `r` turned
    by `g` places. Any number is a table, so nothing has to be proved about this one. -/
noncomputable def circ (n r : Nat) : Nat :=
  Nat.rec 0 (fun g acc => Nat.add acc (Nat.shiftLeft
    (Nat.add (Nat.mod (Nat.shiftLeft r g) (Nat.pow 2 n)) (Nat.shiftRight r (Nat.sub n g)))
    (Nat.mul g n))) n

namespace Blk

noncomputable def X (d : Blk) : Nat := Nat.pow 2 d.w
noncomputable def yb (d : Blk) : Nat := Nat.mul d.w d.n
/-- Blocks in a row of the array. -/
noncomputable def m (d : Blk) : Nat := Nat.mul d.h 2
noncomputable def mn (d : Blk) : Nat := Nat.mul d.m d.n
/-- The order of the array. -/
noncomputable def order (d : Blk) : Nat := Nat.add d.mn d.b
noncomputable def half (d : Blk) : Nat := Nat.div d.order 2
/-- Row `g` of base table `s`, as a number of `n` bits. -/
noncomputable def rowN (d : Blk) (s g : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.tabs (Nat.mul (Nat.add (Nat.mul s d.n) g) d.n)) (Nat.pow 2 d.n)
noncomputable def tbit (d : Blk) (s g k : Nat) : Nat := Nat.mod (Nat.shiftRight (d.rowN s g) k) 2
/-- Table `s` read by rows (`o = 0`) or by columns (`o = 1`): bit `k` of its line `g`. -/
noncomputable def x (d : Blk) (s o g k : Nat) : Nat :=
  pick (Nat.beq o 1) (d.tbit s k g) (d.tbit s g k)
noncomputable def code (d : Blk) (p q : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.desc (Nat.mul d.w (Nat.add (Nat.mul p d.m) q))) d.X
noncomputable def cbit (d : Blk) (p c : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.cols (Nat.add (Nat.mul p d.b) c)) 2
noncomputable def rbit (d : Blk) (r q : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.rows (Nat.add (Nat.mul r d.m) q)) 2
noncomputable def kbit (d : Blk) (r c : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.corner (Nat.add (Nat.mul r d.b) c)) 2
/-- Line `i` of a table, one digit for each bit. A row is read off its own number; a column
    takes one bit from every row. -/
noncomputable def line (d : Blk) (s o i : Nat) : Nat :=
  pick (Nat.beq o 1) (vecN d.w d.n (fun k => Nat.mod (Nat.shiftRight (d.rowN s k) i) 2))
    (force (fun R => vecN d.w d.n (fun k => Nat.mod (Nat.shiftRight R k) 2)) (d.rowN s i))
noncomputable def rep (d : Blk) : Nat := vecN d.w d.n (fun _ => 1)
noncomputable def cline (d : Blk) (s o i : Nat) : Nat := Nat.sub d.rep (d.line s o i)
/-- For line `g` of table `s`: its agreements with all the lines that cross those of table
    `t` read as `oc`, one digit for each. -/
noncomputable def agv (d : Blk) (s o t oc g : Nat) : Nat :=
  pick (Nat.beq o 1)
    (sumN d.n (fun k => Nat.add
      (Nat.mul (Nat.mod (Nat.shiftRight (d.rowN s k) g) 2) (d.line t oc k))
      (Nat.mul (Nat.sub 1 (Nat.mod (Nat.shiftRight (d.rowN s k) g) 2)) (d.cline t oc k))))
    (force (fun R => sumN d.n (fun k => Nat.add
      (Nat.mul (Nat.mod (Nat.shiftRight R k) 2) (d.line t oc k))
      (Nat.mul (Nat.sub 1 (Nat.mod (Nat.shiftRight R k) 2)) (d.cline t oc k)))) (d.rowN s g))
/-- The agreements of every line of table `s` with every line of table `t`. -/
noncomputable def agM (d : Blk) (s o t o' : Nat) : Nat :=
  force (fun oc => vecN d.yb d.n (fun g => d.agv s o t oc g)) (Nat.sub 1 o')
noncomputable def lnM (d : Blk) (s o : Nat) : Nat := vecN d.yb d.n (fun g => d.line s o g)
noncomputable def rep2 (d : Blk) : Nat := vecN d.yb d.n (fun _ => d.rep)
noncomputable def bigD (d : Blk) : Nat := vecN d.yb d.n (fun g => vecN d.w d.n (dl g))
noncomputable def agC (d : Blk) (c c' : Nat) : Nat :=
  force (fun s => force (fun o => force (fun t => force (fun o' => d.agM s o t o') (cOri c'))
    (cBase c')) (cOri c)) (cBase c)
noncomputable def lnC (d : Blk) (s o : Nat) : Nat :=
  force (fun s' => force (fun o' => d.lnM s' o') o) s
/-- Twice the entries that a lowered diagonal of one row meets in the other. -/
noncomputable def flN (d : Blk) (c c' : Nat) : Nat :=
  Nat.add (pick (Nat.beq (cFlip c) 1) (Nat.mul 2 (d.lnC (cBase c') (Nat.sub 1 (cOri c')))) 0)
    (pick (Nat.beq (cFlip c') 1) (Nat.mul 2 (d.lnC (cBase c) (cOri c))) 0)
/-- One for each lowered diagonal, and two where both are lowered in the same column. -/
noncomputable def flP (d : Blk) (c c' : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul (cFlip c) d.rep2) (Nat.mul (cFlip c') d.rep2))
    (Nat.mul (cFlip c') (Nat.mul (Nat.mul d.bigD (cFlip c)) 2))
/-- What one block adds to the side of the agreements (`posB`) and to the other side
    (`negB`) of the balance of two rows; `z` leaves the table of agreements out. -/
noncomputable def posB (d : Blk) (z : Bool) (c c' : Nat) : Nat :=
  pick (diffB (cCmp c) (cCmp c')) (Nat.add (Nat.mul d.n d.rep2) (d.flN c c'))
    (Nat.add (pick z 0 (d.agC c c')) (d.flP c c'))
noncomputable def negB (d : Blk) (z : Bool) (c c' : Nat) : Nat :=
  pick (diffB (cCmp c) (cCmp c')) (Nat.add (pick z 0 (d.agC c c')) (d.flP c c')) (d.flN c c')
noncomputable def pairP (d : Blk) (p p' j : Nat) : Nat :=
  force (fun c1 => force (fun c1' => force (fun c2 => force (fun c2' =>
      Nat.add (d.posB (cancel c1 c1' c2 c2') c1 c1') (d.posB (cancel c1 c1' c2 c2') c2 c2'))
    (d.code p' (Nat.succ (Nat.mul j 2)))) (d.code p (Nat.succ (Nat.mul j 2))))
    (d.code p' (Nat.mul j 2))) (d.code p (Nat.mul j 2))
noncomputable def pairN (d : Blk) (p p' j : Nat) : Nat :=
  force (fun c1 => force (fun c1' => force (fun c2 => force (fun c2' =>
      Nat.add (d.negB (cancel c1 c1' c2 c2') c1 c1') (d.negB (cancel c1 c1' c2 c2') c2 c2'))
    (d.code p' (Nat.succ (Nat.mul j 2)))) (d.code p (Nat.succ (Nat.mul j 2))))
    (d.code p' (Nat.mul j 2))) (d.code p (Nat.mul j 2))
/-- All rows of the row of blocks `p` against all rows of the row of blocks `p'`: one equation
    of packed numbers, a digit for every pair of rows. -/
noncomputable def rowChk (d : Blk) (p p' : Nat) : Bool :=
  Nat.beq (Nat.add (sumTo d.h (fun j => d.pairP p p' j))
      (Nat.mul (agree d.b (d.cbit p) (d.cbit p')) d.rep2))
    (Nat.add (Nat.add (sumTo d.h (fun j => d.pairN p p' j)) (Nat.mul d.half d.rep2))
      (pick (Nat.beq p p') (Nat.mul d.half d.bigD) 0))
/-- The number of ones of every line that crosses the lines `o` of table `s`. -/
noncomputable def wl (d : Blk) (s o : Nat) : Nat := sumN d.n (fun k => d.line s o k)
noncomputable def wC (d : Blk) (c : Nat) : Nat :=
  force (fun s => force (fun o => d.wl s o) (Nat.sub 1 (cOri c))) (cBase c)
noncomputable def bordP (d : Blk) (β c : Nat) : Nat :=
  pick (sameB (Nat.beq β 1) (cCmp c)) (Nat.add (Nat.mul d.n d.rep) (Nat.mul (cFlip c) d.rep))
    (d.wC c)
noncomputable def bordN (d : Blk) (β c : Nat) : Nat :=
  pick (sameB (Nat.beq β 1) (cCmp c)) (d.wC c) (Nat.mul (cFlip c) d.rep)
/-- Border row `r` against all rows of the row of blocks `p`. -/
noncomputable def bordChk (d : Blk) (r p : Nat) : Bool :=
  Nat.beq (Nat.add (sumTo d.m (fun q => force (fun c => d.bordP (d.rbit r q) c) (d.code p q)))
      (Nat.mul (agree d.b (d.kbit r) (d.cbit p)) d.rep))
    (Nat.add (sumTo d.m (fun q => force (fun c => d.bordN (d.rbit r q) c) (d.code p q)))
      (Nat.mul d.half d.rep))
/-- Two border rows. -/
noncomputable def bbChk (d : Blk) (r r' : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.mul d.n (agree d.m (d.rbit r) (d.rbit r')))
    (agree d.b (d.kbit r) (d.kbit r'))) d.half
/-- A lowered diagonal is a diagonal of ones. -/
noncomputable def diagOk (d : Blk) : Bool :=
  allTo (fun p => allTo (fun q => force (fun c => pick (Nat.beq (cFlip c) 1)
    (force (fun s => allTo (fun g => Nat.beq (d.tbit s g g) 1) d.n) (cBase c)) true)
    (d.code p q)) d.m) d.m
noncomputable def sizeOk (d : Blk) : Bool :=
  Nat.beq (Nat.add d.half d.half) d.order &&
    Nat.blt (Nat.add (Nat.mul d.m (Nat.add d.n 4)) (Nat.add d.b d.order)) d.X

/-- The whole check, on packed numbers only. The border rows come first: they evaluate every
    line of the tables once. -/
noncomputable def checkBlockVM (d : Blk) : Bool :=
  d.sizeOk && (d.diagOk &&
    (allTo (fun r => allTo (fun p => d.bordChk r p) d.m && allTo (fun r' => d.bbChk r' r) r) d.b &&
      allTo (fun p' => allTo (fun p => d.rowChk p p') (Nat.succ p')) d.m))

/-- Entry `k` of row `g` of a block with code `c`. -/
noncomputable def seg (d : Blk) (c g k : Nat) : Nat :=
  xb (cCmp c) (cut (cFlip c) g (d.x (cBase c) (cOri c) g) k)
/-- Row `g` of the row of blocks `p`. -/
noncomputable def rowC (d : Blk) (p g j : Nat) : Nat :=
  if j < d.m * d.n then d.seg (d.code p (j / d.n)) g (j % d.n) else d.cbit p (j - d.m * d.n)
/-- Border row `r`. -/
noncomputable def rowB (d : Blk) (r j : Nat) : Nat :=
  if j < d.m * d.n then d.rbit r (j / d.n) else d.kbit r (j - d.m * d.n)
/-- The array: entry `(i, j)` as a bit. -/
noncomputable def ent (d : Blk) (i j : Nat) : Nat :=
  if i < d.m * d.n then d.rowC (i / d.n) (i % d.n) j else d.rowB (i - d.m * d.n) j

/-! ## 6. What the numbers of the checker hold -/

theorem tbit_le (d : Blk) (s g k : Nat) : d.tbit s g k ≤ 1 :=
  Nat.le_of_lt_succ (rem_lt _ 2 (Nat.zero_lt_succ 1))

theorem x_le (d : Blk) (s o g k : Nat) : d.x s o g k ≤ 1 := by
  show pick (Nat.beq o 1) (d.tbit s k g) (d.tbit s g k) ≤ 1
  cases Nat.beq o 1 with
  | false => exact d.tbit_le s g k
  | true => exact d.tbit_le s k g

/-- Reading the other way swaps the two indices. -/
theorem x_swap (d : Blk) (s : Nat) {o : Nat} (ho : o ≤ 1) (a b : Nat) :
    d.x s (1 - o) a b = d.x s o b a :=
  Or.elim (bit_cases ho)
    (fun h => by
      subst h
      rfl)
    (fun h => by
      subst h
      rfl)

theorem x_diag (d : Blk) (s o g : Nat) : d.x s o g g = d.tbit s g g := by
  show pick (Nat.beq o 1) (d.tbit s g g) (d.tbit s g g) = d.tbit s g g
  cases Nat.beq o 1 with
  | false => rfl
  | true => rfl

theorem line_eq (d : Blk) (s o i : Nat) : d.line s o i = pack d.X d.n (d.x s o i) := by
  show pick (Nat.beq o 1) (vecN d.w d.n (fun k => d.tbit s k i))
      (vecN d.w d.n (fun k => d.tbit s i k)) =
    pack d.X d.n (fun k => pick (Nat.beq o 1) (d.tbit s k i) (d.tbit s i k))
  cases Nat.beq o 1 with
  | false => exact vecN_eq d.w (fun k => d.tbit s i k) d.n
  | true => exact vecN_eq d.w (fun k => d.tbit s k i) d.n

theorem rep_eq (d : Blk) : d.rep = pack d.X d.n (fun _ => 1) := vecN_eq d.w (fun _ => 1) d.n

theorem cline_eq (d : Blk) (s o i : Nat) :
    d.cline s o i = pack d.X d.n (fun k => 1 - d.x s o i k) := by
  show d.rep - d.line s o i = _
  rw [d.rep_eq, d.line_eq, pack_compl d.X d.n (d.x s o i) (fun k _ => d.x_le s o i k)]

/-- M3. The digits of `agv` are the agreements of one line with every crossing line. -/
theorem agv_eq (d : Blk) (s o t oc g : Nat) :
    d.agv s o t oc g = pack d.X d.n (fun g' => agree d.n (d.x s o g) (fun k => d.x t oc k g')) := by
  have e : d.agv s o t oc g = sumTo d.n (fun k => d.x s o g k * d.line t oc k +
      (1 - d.x s o g k) * d.cline t oc k) := by
    show pick (Nat.beq o 1)
        (sumN d.n (fun k => d.tbit s k g * d.line t oc k + (1 - d.tbit s k g) * d.cline t oc k))
        (sumN d.n (fun k => d.tbit s g k * d.line t oc k + (1 - d.tbit s g k) * d.cline t oc k)) =
      sumTo d.n (fun k => pick (Nat.beq o 1) (d.tbit s k g) (d.tbit s g k) * d.line t oc k +
        (1 - pick (Nat.beq o 1) (d.tbit s k g) (d.tbit s g k)) * d.cline t oc k)
    cases Nat.beq o 1 with
    | false => exact sumN_eq _ d.n
    | true => exact sumN_eq _ d.n
  have e2 : ∀ k, d.x s o g k * d.line t oc k + (1 - d.x s o g k) * d.cline t oc k =
      pack d.X d.n (fun g' => d.x s o g k * d.x t oc k g' + (1 - d.x s o g k) * (1 - d.x t oc k g')) :=
    fun k => by rw [d.line_eq, d.cline_eq, pack_mul, pack_mul, pack_add]
  exact (e.trans (sumTo_congr d.n (fun k _ => e2 k))).trans
    (pack_sum d.X d.n
      (fun k g' => d.x s o g k * d.x t oc k g' + (1 - d.x s o g k) * (1 - d.x t oc k g')) d.n)

/-- M3. The digits of `agM` are the agreements of every line of one table with every line of
    another. -/
theorem agM_rep (d : Blk) (s o t : Nat) {o' : Nat} (ho' : o' ≤ 1) :
    Rep d.X (d.n * d.n) d.n (d.agM s o t o')
      (fun i => agree d.n (d.x s o (i / d.n)) (d.x t o' (i % d.n))) :=
  ⟨(stack_eq d.w d.n (fun g => d.agv s o t (1 - o') g)
      (fun g g' => agree d.n (d.x s o g) (fun k => d.x t (1 - o') k g'))
      (fun g _ => d.agv_eq s o t (1 - o') g)).trans
      (pack_congr (fun i _ => agree_congr (fun _ _ => rfl)
        (fun k _ => d.x_swap t ho' k (i % d.n)))),
    fun _ => agree_le d.n _ _ (fun k _ => d.x_le s o _ k) (fun k _ => d.x_le t o' _ k)⟩

theorem lnM_rep (d : Blk) (s o : Nat) :
    Rep d.X (d.n * d.n) 1 (d.lnM s o) (fun i => d.x s o (i / d.n) (i % d.n)) :=
  ⟨stack_eq d.w d.n _ (d.x s o) (fun g _ => d.line_eq s o g), fun _ => d.x_le s o _ _⟩

theorem rep2_rep (d : Blk) : Rep d.X (d.n * d.n) 1 d.rep2 (fun _ => 1) :=
  ⟨stack_eq d.w d.n _ (fun _ _ => 1) (fun _ _ => d.rep_eq), fun _ => Nat.le_refl 1⟩

theorem bigD_rep (d : Blk) : Rep d.X (d.n * d.n) 1 d.bigD (fun i => dl (i / d.n) (i % d.n)) :=
  ⟨stack_eq d.w d.n _ dl (fun g _ => vecN_eq d.w (dl g) d.n), fun _ => dl_le _ _⟩

/-- Digits of `flN`, `flP` and of the table of agreements, for a pair of rows `(g, g')`. -/
noncomputable def flNd (d : Blk) (c c' g g' : Nat) : Nat :=
  cFlip c * (2 * d.x (cBase c') (cOri c') g' g) + cFlip c' * (2 * d.x (cBase c) (cOri c) g g')
def flPd (c c' g g' : Nat) : Nat := cFlip c * 1 + cFlip c' * 1 + cFlip c' * (dl g g' * cFlip c * 2)
noncomputable def agd (d : Blk) (c c' g g' : Nat) : Nat :=
  agree d.n (d.x (cBase c) (cOri c) g) (d.x (cBase c') (cOri c') g')
noncomputable def posd (d : Blk) (z : Bool) (c c' g g' : Nat) : Nat :=
  pick (diffB (cCmp c) (cCmp c')) (d.n * 1 + d.flNd c c' g g')
    (pick z 0 (d.agd c c' g g') + flPd c c' g g')
noncomputable def negd (d : Blk) (z : Bool) (c c' g g' : Nat) : Nat :=
  pick (diffB (cCmp c) (cCmp c')) (pick z 0 (d.agd c c' g g') + flPd c c' g g') (d.flNd c c' g g')

theorem flN_rep (d : Blk) (c c' : Nat) :
    Rep d.X (d.n * d.n) 4 (d.flN c c') (fun i => d.flNd c c' (i / d.n) (i % d.n)) := by
  have e : d.flN c c' = cFlip c * (2 * d.lnM (cBase c') (1 - cOri c')) +
      cFlip c' * (2 * d.lnM (cBase c) (cOri c)) := by
    show pick (Nat.beq (cFlip c) 1) (2 * d.lnM (cBase c') (1 - cOri c')) 0 +
      pick (Nat.beq (cFlip c') 1) (2 * d.lnM (cBase c) (cOri c)) 0 = _
    rw [pick_flag (cFlip_le c), pick_flag (cFlip_le c')]
  rw [e]
  exact rep_mono (Nat.add_le_add (Nat.mul_le_mul_right (2 * 1) (cFlip_le c))
      (Nat.mul_le_mul_right (2 * 1) (cFlip_le c')))
    (rep_add (rep_mul (cFlip c) (rep_mul 2 (rep_congr
        (fun i => d.x_swap (cBase c') (cOri_le c') (i / d.n) (i % d.n))
        (d.lnM_rep (cBase c') (1 - cOri c')))))
      (rep_mul (cFlip c') (rep_mul 2 (d.lnM_rep (cBase c) (cOri c)))))

theorem flP_rep (d : Blk) (c c' : Nat) :
    Rep d.X (d.n * d.n) 4 (d.flP c c') (fun i => flPd c c' (i / d.n) (i % d.n)) :=
  rep_mono (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 1 (cFlip_le c))
      (Nat.mul_le_mul_right 1 (cFlip_le c')))
      (mul_le_mul_w (cFlip_le c') (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 1 (cFlip_le c)))))
    (rep_add (rep_add (rep_mul (cFlip c) d.rep2_rep) (rep_mul (cFlip c') d.rep2_rep))
      (rep_mul (cFlip c') (rep_mulr 2 (rep_mulr (cFlip c) d.bigD_rep))))

theorem agC_rep (d : Blk) (c c' : Nat) :
    Rep d.X (d.n * d.n) d.n (d.agC c c') (fun i => d.agd c c' (i / d.n) (i % d.n)) :=
  d.agM_rep (cBase c) (cOri c) (cBase c') (cOri_le c')

theorem posB_rep (d : Blk) (z : Bool) (c c' : Nat) :
    Rep d.X (d.n * d.n) (d.n + 4) (d.posB z c c') (fun i => d.posd z c c' (i / d.n) (i % d.n)) :=
  rep_pick _ (rep_mono (Nat.le_of_eq (congrArg (· + 4) (Nat.mul_one d.n)))
      (rep_add (rep_mul d.n d.rep2_rep) (d.flN_rep c c')))
    (rep_add (rep_pick z (rep_zero _ _ _) (d.agC_rep c c')) (d.flP_rep c c'))

theorem negB_rep (d : Blk) (z : Bool) (c c' : Nat) :
    Rep d.X (d.n * d.n) (d.n + 4) (d.negB z c c') (fun i => d.negd z c c' (i / d.n) (i % d.n)) :=
  rep_pick _ (rep_add (rep_pick z (rep_zero _ _ _) (d.agC_rep c c')) (d.flP_rep c c'))
    (rep_mono (Nat.le_add_left 4 d.n) (d.flN_rep c c'))

/-- The switch of the pair of columns `j`, and the digits of its two sides. -/
noncomputable def zc (d : Blk) (p p' j : Nat) : Bool :=
  cancel (d.code p (j * 2)) (d.code p' (j * 2)) (d.code p (j * 2 + 1)) (d.code p' (j * 2 + 1))
noncomputable def pairPd (d : Blk) (p p' j g g' : Nat) : Nat :=
  d.posd (d.zc p p' j) (d.code p (j * 2)) (d.code p' (j * 2)) g g' +
    d.posd (d.zc p p' j) (d.code p (j * 2 + 1)) (d.code p' (j * 2 + 1)) g g'
noncomputable def pairNd (d : Blk) (p p' j g g' : Nat) : Nat :=
  d.negd (d.zc p p' j) (d.code p (j * 2)) (d.code p' (j * 2)) g g' +
    d.negd (d.zc p p' j) (d.code p (j * 2 + 1)) (d.code p' (j * 2 + 1)) g g'

theorem pairP_rep (d : Blk) (p p' j : Nat) :
    Rep d.X (d.n * d.n) (d.n + 4 + (d.n + 4)) (d.pairP p p' j)
      (fun i => d.pairPd p p' j (i / d.n) (i % d.n)) :=
  rep_add (d.posB_rep (d.zc p p' j) (d.code p (j * 2)) (d.code p' (j * 2)))
    (d.posB_rep (d.zc p p' j) (d.code p (j * 2 + 1)) (d.code p' (j * 2 + 1)))

theorem pairN_rep (d : Blk) (p p' j : Nat) :
    Rep d.X (d.n * d.n) (d.n + 4 + (d.n + 4)) (d.pairN p p' j)
      (fun i => d.pairNd p p' j (i / d.n) (i % d.n)) :=
  rep_add (d.negB_rep (d.zc p p' j) (d.code p (j * 2)) (d.code p' (j * 2)))
    (d.negB_rep (d.zc p p' j) (d.code p (j * 2 + 1)) (d.code p' (j * 2 + 1)))

/-- The two sides of the equation of `rowChk`, digit `(g, g')`. -/
noncomputable def rowPd (d : Blk) (p p' g g' : Nat) : Nat :=
  sumTo d.h (fun j => d.pairPd p p' j g g') + agree d.b (d.cbit p) (d.cbit p') * 1
noncomputable def rowNd (d : Blk) (p p' g g' : Nat) : Nat :=
  sumTo d.h (fun j => d.pairNd p p' j g g') + d.half * 1 +
    pick (Nat.beq p p') (d.half * dl g g') 0

/-- M3. The two sides of the equation of `rowChk` pack the digits `rowPd` and `rowNd`. -/
theorem rowP_rep (d : Blk) (p p' : Nat) :
    Rep d.X (d.n * d.n) (d.h * (d.n + 4 + (d.n + 4)) + agree d.b (d.cbit p) (d.cbit p') * 1)
      (sumTo d.h (fun j => d.pairP p p' j) + agree d.b (d.cbit p) (d.cbit p') * d.rep2)
      (fun i => d.rowPd p p' (i / d.n) (i % d.n)) :=
  rep_add (rep_sum (fun j => d.pairP_rep p p' j) d.h) (rep_mul _ d.rep2_rep)

theorem rowN_rep (d : Blk) (p p' : Nat) :
    Rep d.X (d.n * d.n) (d.h * (d.n + 4 + (d.n + 4)) + d.half * 1 + d.half * 1)
      (sumTo d.h (fun j => d.pairN p p' j) + d.half * d.rep2 +
        pick (Nat.beq p p') (d.half * d.bigD) 0)
      (fun i => d.rowNd p p' (i / d.n) (i % d.n)) :=
  rep_add (rep_add (rep_sum (fun j => d.pairN_rep p p' j) d.h) (rep_mul _ d.rep2_rep))
    (rep_pick _ (rep_mul _ d.bigD_rep) (rep_zero _ _ _))

theorem wl_eq (d : Blk) (s o : Nat) :
    d.wl s o = pack d.X d.n (fun g => sumTo d.n (fun k => d.x s o k g)) :=
  ((sumN_eq _ d.n).trans (sumTo_congr d.n (fun k _ => d.line_eq s o k))).trans
    (pack_sum d.X d.n (fun k g => d.x s o k g) d.n)

/-- M3. The digits of `wC` are the numbers of ones of the lines of a block. -/
theorem wC_rep (d : Blk) (c : Nat) :
    Rep d.X d.n d.n (d.wC c) (fun g => sumTo d.n (d.x (cBase c) (cOri c) g)) :=
  ⟨(d.wl_eq (cBase c) (1 - cOri c)).trans (pack_congr (fun g _ =>
      sumTo_congr d.n (fun k _ => d.x_swap (cBase c) (cOri_le c) k g))),
    fun g => Nat.le_trans (sumTo_le_const _ 1 d.n (fun k _ => d.x_le _ _ g k))
      (Nat.le_of_eq (Nat.mul_one d.n))⟩

theorem rep1 (d : Blk) : Rep d.X d.n 1 d.rep (fun _ => 1) := ⟨d.rep_eq, fun _ => Nat.le_refl 1⟩

noncomputable def bordPd (d : Blk) (β c g : Nat) : Nat :=
  pick (sameB (Nat.beq β 1) (cCmp c)) (d.n * 1 + cFlip c * 1)
    (sumTo d.n (d.x (cBase c) (cOri c) g))
noncomputable def bordNd (d : Blk) (β c g : Nat) : Nat :=
  pick (sameB (Nat.beq β 1) (cCmp c)) (sumTo d.n (d.x (cBase c) (cOri c) g)) (cFlip c * 1)

theorem bordP_rep (d : Blk) (β c : Nat) :
    Rep d.X d.n (d.n + 4) (d.bordP β c) (fun g => d.bordPd β c g) :=
  rep_pick _ (rep_mono (Nat.add_le_add (Nat.le_of_eq (Nat.mul_one d.n))
      (Nat.le_trans (Nat.mul_le_mul_right 1 (cFlip_le c)) (Nat.le_add_left 1 3)))
      (rep_add (rep_mul d.n d.rep1) (rep_mul (cFlip c) d.rep1)))
    (rep_mono (Nat.le_add_right d.n 4) (d.wC_rep c))

theorem bordN_rep (d : Blk) (β c : Nat) :
    Rep d.X d.n (d.n + 4) (d.bordN β c) (fun g => d.bordNd β c g) :=
  rep_pick _ (rep_mono (Nat.le_add_right d.n 4) (d.wC_rep c))
    (rep_mono (Nat.le_trans (Nat.mul_le_mul_right 1 (cFlip_le c))
      (Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 d.n))) (rep_mul (cFlip c) d.rep1))

/-! ## 7. Rows of the array -/

theorem cbit_le (d : Blk) (p c : Nat) : d.cbit p c ≤ 1 :=
  Nat.le_of_lt_succ (rem_lt _ 2 (Nat.zero_lt_succ 1))
theorem rbit_le (d : Blk) (r q : Nat) : d.rbit r q ≤ 1 :=
  Nat.le_of_lt_succ (rem_lt _ 2 (Nat.zero_lt_succ 1))
theorem kbit_le (d : Blk) (r c : Nat) : d.kbit r c ≤ 1 :=
  Nat.le_of_lt_succ (rem_lt _ 2 (Nat.zero_lt_succ 1))

theorem seg_le (d : Blk) (c g k : Nat) : d.seg c g k ≤ 1 :=
  xb_le (cCmp c) (Nat.le_trans (Nat.sub_le _ _) (d.x_le (cBase c) (cOri c) g k))

theorem rowC_core (d : Blk) (p g q k : Nat) (hq : q < d.m) (hk : k < d.n) :
    d.rowC p g (q * d.n + k) = d.seg (d.code p q) g k := by
  show (if q * d.n + k < d.m * d.n then
      d.seg (d.code p ((q * d.n + k) / d.n)) g ((q * d.n + k) % d.n)
    else d.cbit p (q * d.n + k - d.m * d.n)) = _
  rw [ite_t (block_lt hq hk), (block_div hk).1, (block_div hk).2]

theorem rowC_border (d : Blk) (p g c : Nat) : d.rowC p g (d.m * d.n + c) = d.cbit p c := by
  show (if d.m * d.n + c < d.m * d.n then
      d.seg (d.code p ((d.m * d.n + c) / d.n)) g ((d.m * d.n + c) % d.n)
    else d.cbit p (d.m * d.n + c - d.m * d.n)) = _
  rw [ite_f (Nat.not_lt_of_le (Nat.le_add_right _ _)), add_sub_left]

theorem rowB_core (d : Blk) (r q k : Nat) (hq : q < d.m) (hk : k < d.n) :
    d.rowB r (q * d.n + k) = d.rbit r q := by
  show (if q * d.n + k < d.m * d.n then d.rbit r ((q * d.n + k) / d.n)
    else d.kbit r (q * d.n + k - d.m * d.n)) = _
  rw [ite_t (block_lt hq hk), (block_div hk).1]

theorem rowB_border (d : Blk) (r c : Nat) : d.rowB r (d.m * d.n + c) = d.kbit r c := by
  show (if d.m * d.n + c < d.m * d.n then d.rbit r ((d.m * d.n + c) / d.n)
    else d.kbit r (d.m * d.n + c - d.m * d.n)) = _
  rw [ite_f (Nat.not_lt_of_le (Nat.le_add_right _ _)), add_sub_left]

/-- M3. Two rows of blocks agree block by block, and in the border. -/
theorem agree_cc (d : Blk) (p g p' g' : Nat) :
    agree d.order (d.rowC p g) (d.rowC p' g') =
      sumTo d.m (fun q => agree d.n (d.seg (d.code p q) g) (d.seg (d.code p' q) g')) +
        agree d.b (d.cbit p) (d.cbit p') :=
  (agree_split d.m d.n d.b (d.rowC p g) (d.rowC p' g')).trans
    (add_congr (sumTo_congr d.m (fun q hq => agree_congr
        (fun k hk => d.rowC_core p g q k hq hk) (fun k hk => d.rowC_core p' g' q k hq hk)))
      (agree_congr (fun c _ => d.rowC_border p g c) (fun c _ => d.rowC_border p' g' c)))

/-- M3. A border row and a row of blocks, block by block. -/
theorem agree_bc (d : Blk) (r p g : Nat) :
    agree d.order (d.rowB r) (d.rowC p g) =
      sumTo d.m (fun q => agree d.n (fun _ => d.rbit r q) (d.seg (d.code p q) g)) +
        agree d.b (d.kbit r) (d.cbit p) :=
  (agree_split d.m d.n d.b (d.rowB r) (d.rowC p g)).trans
    (add_congr (sumTo_congr d.m (fun q hq => agree_congr
        (fun k hk => d.rowB_core r q k hq hk) (fun k hk => d.rowC_core p g q k hq hk)))
      (agree_congr (fun c _ => d.rowB_border r c) (fun c _ => d.rowC_border p g c)))

/-- M3. Two border rows, block by block. -/
theorem agree_bb (d : Blk) (r r' : Nat) :
    agree d.order (d.rowB r) (d.rowB r') =
      d.n * agree d.m (d.rbit r) (d.rbit r') + agree d.b (d.kbit r) (d.kbit r') :=
  (agree_split d.m d.n d.b (d.rowB r) (d.rowB r')).trans
    (add_congr ((sumTo_congr d.m (fun q hq => (agree_congr
        (fun k hk => d.rowB_core r q k hq hk) (fun k hk => d.rowB_core r' q k hq hk)).trans
          (sumTo_const (d.rbit r q * d.rbit r' q + (1 - d.rbit r q) * (1 - d.rbit r' q)) d.n))).trans
        (sumTo_mul_left d.n
          (fun q => d.rbit r q * d.rbit r' q + (1 - d.rbit r q) * (1 - d.rbit r' q)) d.m))
      (agree_congr (fun c _ => d.rowB_border r c) (fun c _ => d.rowB_border r' c)))

/-! ## 8. What the checks establish -/

theorem chk_parts (d : Blk) (h : d.checkBlockVM = true) :
    d.sizeOk = true ∧ d.diagOk = true ∧
      (∀ r, r < d.b → (∀ p, p < d.m → d.bordChk r p = true) ∧
        ∀ r', r' < r → d.bbChk r' r = true) ∧
      ∀ p' p, p' < d.m → p ≤ p' → d.rowChk p p' = true :=
  ⟨(both_true h).1, (both_true (both_true h).2).1,
    fun r hr =>
      ⟨fun p hp => allTo_get _ d.m
          (both_true (allTo_get _ d.b (both_true (both_true (both_true h).2).2).1 r hr)).1 p hp,
        fun r' hr' => allTo_get _ r
          (both_true (allTo_get _ d.b (both_true (both_true (both_true h).2).2).1 r hr)).2 r' hr'⟩,
    fun p' p hp' hle => allTo_get _ (Nat.succ p')
      (allTo_get _ d.m (both_true (both_true (both_true h).2).2).2 p' hp') p (Nat.lt_succ_of_le hle)⟩

theorem size_facts (d : Blk) (h : d.sizeOk = true) :
    d.half + d.half = d.order ∧ d.m * (d.n + 4) + (d.b + d.order) < d.X :=
  ⟨Nat.eq_of_beq_eq_true (both_true h).1, Dev.blt_lt (both_true h).2⟩

theorem hK (d : Blk) (K : Nat) : d.h * (K + K) = d.m * K := by
  show d.h * (K + K) = d.h * 2 * K
  rw [mulA, Nat.two_mul]

/-- M3. A lowered diagonal bit was a one. -/
theorem diag_ok (d : Blk) (hd : d.diagOk = true) (p q : Nat) (hp : p < d.m) (hq : q < d.m)
    (g : Nat) (hg : g < d.n) :
    cFlip (d.code p q) ≤ d.x (cBase (d.code p q)) (cOri (d.code p q)) g g := by
  have t : pick (Nat.beq (cFlip (d.code p q)) 1)
      (allTo (fun g => Nat.beq (d.tbit (cBase (d.code p q)) g g) 1) d.n) true = true :=
    allTo_get _ d.m (allTo_get _ d.m hd p hp) q hq
  rw [d.x_diag]
  exact Or.elim (bit_cases (cFlip_le (d.code p q)))
    (fun e => Nat.le_trans (Nat.le_of_eq e) (Nat.zero_le _))
    (fun e => by
      rw [e] at t
      exact Nat.le_of_eq (e.trans (Nat.eq_of_beq_eq_true (allTo_get _ d.n t g hg)).symm))

theorem cancel_facts (d : Blk) (c1 c1' c2 c2' g g' : Nat) (h : cancel c1 c1' c2 c2' = true) :
    d.agd c1 c1' g g' = d.agd c2 c2' g g' ∧
      diffB (diffB (cCmp c1) (cCmp c1')) (diffB (cCmp c2) (cCmp c2')) = true := by
  have k1 : c1 / 4 = c2 / 4 := Nat.eq_of_beq_eq_true (both_true h).1
  have k2 : c1' / 4 = c2' / 4 := Nat.eq_of_beq_eq_true (both_true (both_true h).2).1
  refine ⟨?_, (both_true (both_true h).2).2⟩
  show agree d.n (d.x (c1 / 4 / 2) (c1 / 4 % 2) g) (d.x (c1' / 4 / 2) (c1' / 4 % 2) g') =
    agree d.n (d.x (c2 / 4 / 2) (c2 / 4 % 2) g) (d.x (c2' / 4 / 2) (c2' / 4 % 2) g')
  rw [k1, k2]

/-- M3. One block of two rows: its agreements against the digits of the two sides. -/
theorem blk_eq (d : Blk) (c c' g g' : Nat) (hg : g < d.n) (hg' : g' < d.n)
    (hφ : cFlip c ≤ d.x (cBase c) (cOri c) g g) (hφ' : cFlip c' ≤ d.x (cBase c') (cOri c') g' g') :
    agree d.n (d.seg c g) (d.seg c' g') +
        pick (diffB (cCmp c) (cCmp c')) (d.agd c c' g g' + flPd c c' g g') (d.flNd c c' g g') =
      pick (diffB (cCmp c) (cCmp c')) (d.n * 1 + d.flNd c c' g g')
        (d.agd c c' g g' + flPd c c' g g') :=
  seg_agree d.n g g' hg hg' (cCmp c) (cCmp c') (cFlip c) (cFlip c')
    (d.x (cBase c) (cOri c) g) (d.x (cBase c') (cOri c') g')
    (fun k => d.x_le _ _ g k) (fun k => d.x_le _ _ g' k) hφ hφ'

/-- M3. A pair of columns of blocks: the agreements of two rows against the digits. -/
theorem pair_eq (d : Blk) (hd : d.diagOk = true) (p p' j g g' : Nat) (hp : p < d.m)
    (hp' : p' < d.m) (hj : j < d.h) (hg : g < d.n) (hg' : g' < d.n) :
    (agree d.n (d.seg (d.code p (j * 2)) g) (d.seg (d.code p' (j * 2)) g') +
        agree d.n (d.seg (d.code p (j * 2 + 1)) g) (d.seg (d.code p' (j * 2 + 1)) g')) +
      d.pairNd p p' j g g' = d.pairPd p p' j g g' :=
  pair_sum (d.zc p p' j) _ _ _ _ _ _ _ _ _ _ (d.n * 1)
    (fun hz => d.cancel_facts _ _ _ _ g g' hz)
    (d.blk_eq _ _ g g' hg hg' (d.diag_ok hd p (j * 2) hp (block_lt hj (Nat.zero_lt_succ 1)) g hg)
      (d.diag_ok hd p' (j * 2) hp' (block_lt hj (Nat.zero_lt_succ 1)) g' hg'))
    (d.blk_eq _ _ g g' hg hg'
      (d.diag_ok hd p (j * 2 + 1) hp (block_lt hj (Nat.lt_succ_self 1)) g hg)
      (d.diag_ok hd p' (j * 2 + 1) hp' (block_lt hj (Nat.lt_succ_self 1)) g' hg'))

/-- M3. Two different rows of blocks agree in half of the columns. -/
theorem core_core (d : Blk) (h : d.checkBlockVM = true) (p g p' g' : Nat) (hle : p ≤ p')
    (hp' : p' < d.m) (hg : g < d.n) (hg' : g' < d.n) (hne : p = p' → g ≠ g') :
    2 * agree d.order (d.rowC p g) (d.rowC p' g') = d.order := by
  have hs := d.size_facts (d.chk_parts h).1
  have hd := (d.chk_parts h).2.1
  have hp : p < d.m := Nat.lt_of_le_of_lt hle hp'
  have E : d.rowPd p p' ((g * d.n + g') / d.n) ((g * d.n + g') % d.n) =
      d.rowNd p p' ((g * d.n + g') / d.n) ((g * d.n + g') % d.n) :=
    rep_inj (d.rowP_rep p p') (d.rowN_rep p p')
      (Nat.lt_of_le_of_lt (by
        rw [d.hK, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_trans
          (agree_le d.b _ _ (fun c _ => d.cbit_le p c) (fun c _ => d.cbit_le p' c))
          (Nat.le_add_right _ _)) _) hs.2)
      (Nat.lt_of_le_of_lt (by
        rw [d.hK, Nat.mul_one, Nat.add_assoc, hs.1]
        exact Nat.add_le_add_left (Nat.le_add_left _ _) _) hs.2)
      (Nat.eq_of_beq_eq_true ((d.chk_parts h).2.2.2 p' p hp' hle)) (g * d.n + g') (block_lt hg hg')
  rw [(block_div hg').1, (block_div hg').2] at E
  have off : pick (Nat.beq p p') (d.half * dl g g') 0 = 0 :=
    Or.elim (Decidable.em (p = p'))
      (fun e => by
        rw [dl_ne (fun e2 => hne e e2.symm), Nat.mul_zero]
        cases Nat.beq p p' with
        | false => rfl
        | true => rfl)
      (fun ne => by rw [beq_ne ne]; rfl)
  have E' : sumTo d.h (fun j => d.pairPd p p' j g g') + agree d.b (d.cbit p) (d.cbit p') =
      sumTo d.h (fun j => d.pairNd p p' j g g') + d.half := by
    have t : sumTo d.h (fun j => d.pairPd p p' j g g') + agree d.b (d.cbit p) (d.cbit p') * 1 =
        sumTo d.h (fun j => d.pairNd p p' j g g') + d.half * 1 +
          pick (Nat.beq p p') (d.half * dl g g') 0 := E
    rw [off, Nat.mul_one, Nat.mul_one, Nat.add_zero] at t
    exact t
  have S : sumTo d.h (fun j =>
        agree d.n (d.seg (d.code p (j * 2)) g) (d.seg (d.code p' (j * 2)) g') +
        agree d.n (d.seg (d.code p (j * 2 + 1)) g) (d.seg (d.code p' (j * 2 + 1)) g')) +
      sumTo d.h (fun j => d.pairNd p p' j g g') = sumTo d.h (fun j => d.pairPd p p' j g g') :=
    (sumTo_add _ _ d.h).symm.trans
      (sumTo_congr d.h (fun j hj => d.pair_eq hd p p' j g g' hp hp' hj hg hg'))
  have A : agree d.order (d.rowC p g) (d.rowC p' g') = sumTo d.h (fun j =>
        agree d.n (d.seg (d.code p (j * 2)) g) (d.seg (d.code p' (j * 2)) g') +
        agree d.n (d.seg (d.code p (j * 2 + 1)) g) (d.seg (d.code p' (j * 2 + 1)) g')) +
      agree d.b (d.cbit p) (d.cbit p') :=
    (d.agree_cc p g p' g').trans (congrArg (· + agree d.b (d.cbit p) (d.cbit p'))
      ((sumTo_blocks 2 (fun q => agree d.n (d.seg (d.code p q) g) (d.seg (d.code p' q) g')) d.h).trans
        (sumTo_congr d.h (fun j _ => congrArg
          (· + agree d.n (d.seg (d.code p (j * 2 + 1)) g) (d.seg (d.code p' (j * 2 + 1)) g'))
          (Nat.zero_add _)))))
  rw [A, balance S E', Nat.two_mul, hs.1]

/-- M3. A border row and a row of blocks agree in half of the columns. -/
theorem bord_core (d : Blk) (h : d.checkBlockVM = true) (r p g : Nat) (hr : r < d.b)
    (hp : p < d.m) (hg : g < d.n) :
    2 * agree d.order (d.rowB r) (d.rowC p g) = d.order := by
  have hs := d.size_facts (d.chk_parts h).1
  have hd := (d.chk_parts h).2.1
  have E : sumTo d.m (fun q => d.bordPd (d.rbit r q) (d.code p q) g) +
        agree d.b (d.kbit r) (d.cbit p) * 1 =
      sumTo d.m (fun q => d.bordNd (d.rbit r q) (d.code p q) g) + d.half * 1 :=
    rep_inj (rep_add (rep_sum (fun q => d.bordP_rep (d.rbit r q) (d.code p q)) d.m)
        (rep_mul (agree d.b (d.kbit r) (d.cbit p)) d.rep1))
      (rep_add (rep_sum (fun q => d.bordN_rep (d.rbit r q) (d.code p q)) d.m)
        (rep_mul d.half d.rep1))
      (Nat.lt_of_le_of_lt (by
        rw [Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_trans
          (agree_le d.b _ _ (fun c _ => d.kbit_le r c) (fun c _ => d.cbit_le p c))
          (Nat.le_add_right _ _)) _) hs.2)
      (Nat.lt_of_le_of_lt (by
        rw [Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left d.half d.half)
          (Nat.le_trans (Nat.le_of_eq hs.1) (Nat.le_add_left _ _))) _) hs.2)
      (Nat.eq_of_beq_eq_true (((d.chk_parts h).2.2.1 r hr).1 p hp)) g hg
  rw [Nat.mul_one, Nat.mul_one] at E
  have S : sumTo d.m (fun q => agree d.n (fun _ => d.rbit r q) (d.seg (d.code p q) g)) +
        sumTo d.m (fun q => d.bordNd (d.rbit r q) (d.code p q) g) =
      sumTo d.m (fun q => d.bordPd (d.rbit r q) (d.code p q) g) :=
    (sumTo_add _ _ d.m).symm.trans (sumTo_congr d.m (fun q hq =>
      bord_agree d.n g hg (d.rbit r q) (d.rbit_le r q) (cCmp (d.code p q)) (cFlip (d.code p q))
        (d.x (cBase (d.code p q)) (cOri (d.code p q)) g) (fun k => d.x_le _ _ g k)
        (d.diag_ok hd p q hp hq g hg)))
  rw [d.agree_bc r p g, balance S E, Nat.two_mul, hs.1]

/-- M3. Two border rows agree in half of the columns. -/
theorem bord_bord (d : Blk) (h : d.checkBlockVM = true) (r' r : Nat) (hr : r < d.b)
    (hlt : r' < r) : 2 * agree d.order (d.rowB r') (d.rowB r) = d.order := by
  have hs := d.size_facts (d.chk_parts h).1
  have E : d.n * agree d.m (d.rbit r') (d.rbit r) + agree d.b (d.kbit r') (d.kbit r) = d.half :=
    Nat.eq_of_beq_eq_true (((d.chk_parts h).2.2.1 r hr).2 r' hlt)
  rw [d.agree_bb r' r, E, Nat.two_mul, hs.1]

theorem ent_core (d : Blk) (i : Nat) (hi : i < d.m * d.n) (j : Nat) :
    d.ent i j = d.rowC (i / d.n) (i % d.n) j := ite_t hi _ _

theorem ent_border (d : Blk) (i : Nat) (hi : ¬ i < d.m * d.n) (j : Nat) :
    d.ent i j = d.rowB (i - d.m * d.n) j := ite_f hi _ _

theorem rowC_le (d : Blk) (p g j : Nat) : d.rowC p g j ≤ 1 := by
  show (if j < d.m * d.n then d.seg (d.code p (j / d.n)) g (j % d.n)
    else d.cbit p (j - d.m * d.n)) ≤ 1
  exact Or.elim (Decidable.em (j < d.m * d.n))
    (fun c => by rw [ite_t c]; exact d.seg_le _ _ _)
    (fun c => by rw [ite_f c]; exact d.cbit_le _ _)

theorem rowB_le (d : Blk) (r j : Nat) : d.rowB r j ≤ 1 := by
  show (if j < d.m * d.n then d.rbit r (j / d.n) else d.kbit r (j - d.m * d.n)) ≤ 1
  exact Or.elim (Decidable.em (j < d.m * d.n))
    (fun c => by rw [ite_t c]; exact d.rbit_le _ _)
    (fun c => by rw [ite_f c]; exact d.kbit_le _ _)

theorem ent_le (d : Blk) (i j : Nat) : d.ent i j ≤ 1 :=
  Or.elim (Decidable.em (i < d.m * d.n))
    (fun c => Nat.le_trans (Nat.le_of_eq (d.ent_core i c j)) (d.rowC_le _ _ j))
    (fun c => Nat.le_trans (Nat.le_of_eq (d.ent_border i c j)) (d.rowB_le _ j))

/-- Two different rows inside the blocks. -/
theorem rows_cc (d : Blk) (h : d.checkBlockVM = true) (i j : Nat) (hi : i < d.m * d.n)
    (hj : j < d.m * d.n) (hne : i ≠ j) :
    2 * agree d.order (d.rowC (i / d.n) (i % d.n)) (d.rowC (j / d.n) (j % d.n)) = d.order := by
  have hn : 0 < d.n := Nat.pos_of_ne_zero (fun e => by
    rw [e, Nat.mul_zero] at hi
    exact Nat.not_lt_of_le (Nat.zero_le i) hi)
  have same : i / d.n = j / d.n → i % d.n ≠ j % d.n := fun e e2 => hne (by
    have t := division i d.n hn
    rw [e, e2] at t
    exact t.symm.trans (division j d.n hn))
  exact Or.elim (Nat.lt_or_ge (j / d.n) (i / d.n))
    (fun hlt => (congrArg (2 * ·) (agree_comm d.order _ _)).trans
      (d.core_core h (j / d.n) (j % d.n) (i / d.n) (i % d.n) (Nat.le_of_lt hlt)
        (div_lt_of_lt_mul hn hi) (rem_lt j d.n hn) (rem_lt i d.n hn)
        (fun e => absurd e (Nat.ne_of_lt hlt))))
    (fun hge => d.core_core h (i / d.n) (i % d.n) (j / d.n) (j % d.n) hge
      (div_lt_of_lt_mul hn hj) (rem_lt i d.n hn) (rem_lt j d.n hn) same)

/-- M3/M7. Acceptance by the checker implies that the whole array is a Hadamard matrix. -/
theorem checkBlockVM_sound (d : Blk) (h : d.checkBlockVM = true) : Hadamard d.order d.ent :=
  ⟨fun i j _ _ => d.ent_le i j, fun i j hi hj hne =>
    Or.elim (Nat.lt_or_ge i (d.m * d.n))
      (fun ci => Or.elim (Nat.lt_or_ge j (d.m * d.n))
        (fun cj => (congrArg (2 * ·) (agree_congr (fun k _ => d.ent_core i ci k)
            (fun k _ => d.ent_core j cj k))).trans (d.rows_cc h i j ci cj hne))
        (fun cj => (congrArg (2 * ·) ((agree_congr (fun k _ => d.ent_core i ci k)
            (fun k _ => d.ent_border j (Nat.not_lt_of_le cj) k)).trans
              (agree_comm d.order _ _))).trans
          (d.bord_core h (j - d.m * d.n) (i / d.n) (i % d.n) (Dev.sub_lt_of cj hj)
            (div_lt_of_lt_mul (Nat.pos_of_ne_zero (fun e => by
              rw [e, Nat.mul_zero] at ci
              exact Nat.not_lt_of_le (Nat.zero_le i) ci)) ci)
            (rem_lt i d.n (Nat.pos_of_ne_zero (fun e => by
              rw [e, Nat.mul_zero] at ci
              exact Nat.not_lt_of_le (Nat.zero_le i) ci))))))
      (fun ci => Or.elim (Nat.lt_or_ge j (d.m * d.n))
        (fun cj => (congrArg (2 * ·) (agree_congr
            (fun k _ => d.ent_border i (Nat.not_lt_of_le ci) k) (fun k _ => d.ent_core j cj k))).trans
          (d.bord_core h (i - d.m * d.n) (j / d.n) (j % d.n) (Dev.sub_lt_of ci hi)
            (div_lt_of_lt_mul (Nat.pos_of_ne_zero (fun e => by
              rw [e, Nat.mul_zero] at cj
              exact Nat.not_lt_of_le (Nat.zero_le j) cj)) cj)
            (rem_lt j d.n (Nat.pos_of_ne_zero (fun e => by
              rw [e, Nat.mul_zero] at cj
              exact Nat.not_lt_of_le (Nat.zero_le j) cj)))))
        (fun cj => (congrArg (2 * ·) (agree_congr
            (fun k _ => d.ent_border i (Nat.not_lt_of_le ci) k)
            (fun k _ => d.ent_border j (Nat.not_lt_of_le cj) k))).trans
          (Or.elim (lt_trichotomy_w (i - d.m * d.n) (j - d.m * d.n))
            (fun hlt => d.bord_bord h _ _ (Dev.sub_lt_of cj hj) hlt)
            (fun hge => Or.elim hge
              (fun e => absurd ((putBack ci).symm.trans ((congrArg (· + d.m * d.n) e).trans
                (putBack cj))) hne)
              (fun hgt => (congrArg (2 * ·) (agree_comm d.order _ _)).trans
                (d.bord_bord h _ _ (Dev.sub_lt_of ci hi) hgt))))))⟩

end Blk

/-! ## 9. The same count on machine words (M5, M6, M7) -/

/-- M6/M7. On a Hadamard matrix every run of the two word kernels of `Core.CspCert` accepts:
    for all words that hold its bits, all pairs of different rows. -/
theorem words_of_hadamard (n : Nat) (H : Nat → Nat → Nat) (hH : Hadamard n H) (nw : UInt64)
    (hn : nw.toNat = n) (h2 : 2 * n < 2 ^ 64) (Hw : Nat → Nat → UInt64)
    (hw : ∀ i j, i < n → j < n → (Hw i j).toNat = H i j) :
    ∀ i j, i < n → j < n → i ≠ j → halfWord (agreeAcc (Hw i) (Hw j) n) nw = 1 := by
  have hb : ∀ i j, i < n → j < n → (Hw i j).toNat ≤ 1 := fun i j hi hj =>
    Nat.le_trans (Nat.le_of_eq (hw i j hi hj)) (hH.1 i j hi hj)
  exact (words_hadamard n nw hn h2 Hw hb).mpr ⟨hb, fun i j hi hj hne =>
    (congrArg (2 * ·) (agree_congr (fun k hk => hw i k hi hk) (fun k hk => hw j k hj hk))).trans
      (hH.2 i j hi hj hne)⟩

theorem Blk.words_accept (d : Blk) (h : d.checkBlockVM = true) (nw : UInt64)
    (hn : nw.toNat = d.order) (h2 : 2 * d.order < 2 ^ 64) (Hw : Nat → Nat → UInt64)
    (hw : ∀ i j, i < d.order → j < d.order → (Hw i j).toNat = d.ent i j) :
    ∀ i j, i < d.order → j < d.order → i ≠ j →
      halfWord (agreeAcc (Hw i) (Hw j) d.order) nw = 1 :=
  words_of_hadamard d.order d.ent (d.checkBlockVM_sound h) nw hn h2 Hw hw

end Core.BlockCert

-- [trism-project] entry Hadamard2572.lean

/-!
# Hadamard2572 — a Hadamard matrix of order 2572

The matrix is an array of 8 x 8 blocks of order 321 with a border of width 4. Every block is
one of 4 tables of bits, read by rows or by columns, complemented or not, with its diagonal
lowered or not. One evaluation of the packed checker in the kernel establishes that any two
different rows agree in exactly half of the columns.
Order 2572 = 4 * 643: two circulant tables from Yamada sequences over Z_321 and two dense tables from a normalised core of order 321.
Data: K. Kumar, a Hadamard matrix of order 2572, 2026 (Apache-2.0), rewritten as packed tables.
-/

namespace Hadamard2572

open Core.CspCert Core.BlockCert

noncomputable def cat (bits lo hi : Nat) : Nat := Nat.add lo (Nat.shiftLeft hi bits)

/-- The first row of table 0, a circulant. -/
noncomputable def row0 : Nat := nat_lit 0x195711be1c542e5802d69bf9f44e5e48b0ef6cc6318cdbdc3449e9c8be7f65ad0069d0a8e1f623aa7
/-- The first row of table 1, a circulant. -/
noncomputable def row1 : Nat := nat_lit 0x162f7e78ef74b03e9a9dc15b2ac4da104c57f59679a6bfa8c8216c8d536a0ee565f034bbdc79fbd1b
/-- Tables 2, 3: 321 rows of 321 bits each. -/
noncomputable def tab2 : Nat :=
  cat 6144 (nat_lit 0x6917e9e839bda4a8095ffbec8607ba9a59afa04a3a80d3c37d94e72c2a85be0b0286d3ec9a45d5ad7beab3341a3924d89ce9efe1e98919c0f89e55dafa6b69d0810a761b031d6b4b0f2041475fcf760e6daad7e5314201445bd1ce1ab8e64a3c5ee29136676722deee993c21c2054a763c2ff2be236cdaa172036cadcdeff77300593f86ceb19156bee5238a733301e12e9a1e93f5f4d8e4b1fdbd1b1ab40029623c3321f7e030ebcd316916fdf69c32eec5e3660133439ddac5fa50c82c04eec4fb6843a865edf5b96e042871780639ed0dfbde1ba71c37c7386b9eb0561ce5be3bd05d28e6b852d134b492eb6f24c29a0905b61702467fe020bf1a176ebc32b9f9f004cff9a260a9b8bbda47de60a16c6e0ca5d76c643f55ba230123289bede6cab215f690407ff7da8205f7a0147514a0b496008a830d89327f91bbd8be7bd40f7e579d7242da69225b1179c89eaceed048fce66b3689a7b480bb3671d8e855838c46362c11993b64ff61b7375ab7fa359419f28f7c08e78e1112bb9ed072074c63d26c765dec0a648778a03d6717b5d43397b934420c4cb5ad3614f49b52d491543c19726ce8294ffa55bc376c6ff244de18c24b0f88ef0d6535d9c567dd46c509e0f38c6897887ec09d4ab4f53846de917b65b849adf519e845a871e9dd597050644bea5dbdc343709e86b10d0d6a121acc7436b8e86351d0f8cd15fb923bc335f4a46cef4cf517b8a9a873554f85a8d5a8fe07fcfc3d2a77448e47de6871952e1f35308a8238ba6a8dce23314efc486172256876f507c6b8916e8864d7b641f615d1658ae916ecbe6746bea993c52b475b450089137f15dfe16c824f6c7685564d33e870f03c897ad7870ab18fb0be5ca06ccf0c90a72fe7d504b1cf18d059aafdb7a8c44fb865eabdc77197455419c7e391f168347e8ce784bdafeccc7a08860b5895e297a01f8b1904b415d49caed836c4cd74e8430a99b3194c76533f338e4f9f840c78c4a400fdd8d6f40d359d2eeaa5fa4b665dcc36b645118c22b5d649b2bb6572cb7d45552d475e01b421c9ff89d5dc691e0245b2d33a2b13ef) (
  cat 6144 (nat_lit 0x9d2408675f2f346539aa57fd3b27088aa9b26308954c76d32d1b4e58b5ca3e27180fd7e971cee7004a1599f0d7c6466be59bba58e00ba12afa3b02f1d82fadd8dd1c22f1771eed82ba8af85760395dc7ba66ec8c2e08afd2286c61bdd9468fb92658490c4686ffc6ab5d60b380eb68b1eb1af8845fa8aac5fdee1dd30a81c8e80ba771c2b8686d70725af3e4b5c7c92bc28247b5652f0c0b23c5ee562a9eab5d0932ebf2a55c6c7a8cc8347a03f2519c965bff7d986b6242b269a2239d24b95687a9532d9b2c6d5e9770c3a38ab0a84ed83a38fa495ffd95138526d761bc4a01ff29bfcf9180111900455e60723f669a6fb11436adae737b6c530f2bb747c91015343af9da698fa62d329175a05c70711482d2f596f6b75958d867628beab8e273be07742026f9ac9c385f6ecffc094a0315edc777d427d78cda158bd146d646481597f342b40a48f7aae3a1b6a6c0922d78b9054d147ef797267fb681b6666598dd9ac14db24598b9971090e796a2c2f437f629294f8cd3b4ba8828d223a5597fcc34726f8fa25684ac141ff0669c9e60cb0b69ddb7af76054a8553b45d3df8bafc6165d46269eb05d7c42be78b174b07e9b05ec3a47f86409b4c90f49928fd1a4179740a15401e2d57fdd207c00f2f24cf9817218dcbdd838bbce92e1377b37c723411ee9c0e878f5bb685628ed86b419fdc728569c35c85b929f6bab7d04f3a0d723bf30714ba56c901756584d617698cc514b73c95cac47d1a5b1d624ac1c8f8d2fb8f360a621d9b0b75d96dd73a2a35399f091fe0e3aca15a2324c55e2b37073180fde1edc650e8243886888f7037d96ea3ecbcfa0fae234532321b96bba83a43b5ed3cec3d82058a7abc6aa1b24ead97b078f5ea47a41ab168cdaf47ac5ab262c1ef46ac18b261d5a3c6aae1320f64d3b2ecb5dd086890ce2b12e888946de8d580b8f3ac5f4ea388770eb394d45d9fc56d8de4720e4ce79c81c3a9b3c05e67aae4cea5691edbd28692870fe5120fc2dcbf867c653ad0fa15a3b8a61e22ba15cc1f22fc11715bea518f58f6811c97b91fc00735b661f1d7e15e24e71690) (
  cat 6144 (nat_lit 0x787000d1949040a79edc300861bfb6fdf66f2ea3c0e734cedc09bef6ac6780b1dc0525e072b3af683debbb2c5a2169ea9749006c4f9d865a70e361a7f2db370594aa8b0d1d565afe2936e05a2c5283a1a50f4b4b0e9691173d2e7eda58f0b4a9f9357b98d78042261a80cf971fea322a77cbf986772156d56079119a43eac02b012f30f737b4c737dcc13d9d67bb5be829199aaf56c21ffbd1c38250e7d3531a2cbbc624b71a1e322ac614991e277ca336144c38f97c5fb84d99aa4a01891cb67c74f3f2b6c920495ef200712d575eae3c8aa9f42eef058fad0af7770777f57774798604699bd0bce4af504c1074ea14be92fac5498c3b35d63754c1b718942078502d250feede292f49be213e50ae0f0b63f46ca212e5c67ad793875ba2fc919b0612de6396a289d51d890a06ba3646be3da6a1e3ff6c694defbc808155295248f70e854497b5e7e26078af504a2c7d9f5d96ccf329d9c613b38e37275dedce34d48c7571389c0c663828acf13590ea7339c4d75384ae97111d47faddcd3b3469422ab3e249cd3ff04d2c386ca1cb39a45ddc221652a6827be6467367e80a9877438657a40dc44ffe348144606fb38f685b2fa510d25ae3a9b5bb3092e9411bcbfe425c77a0e4717dbd054eafa0d50372cc5b347af49756cd5a322dc1db02cd9a763ed0b162dd1b342e70b146cd3abe6851acc2d7823a5ef1efc09c502d7fc5cf1f2295858158303127b87d090b4f34515ed2ccd776fb887345b31f3f8b4b2fea653a836ddb13b63fecc400f4b00245f45d369a40aca7d241735ceb367ee250e0ba82a85f51125f6f54c55e34d545401a27ecfdd7fcb44e4b1426c182922a1fe8beeb3f23f108e27b05684b65704e3a6118e7e039ef00351788623751564fbf033b522676e408fddc19db3833f76a77ce24cfdbf2c2f74e7610df9c0282e72c20a7830d2987e1b79771f5740ea1bd3a56c52630019b8ddf985d3a5811eb2f3a16420a9cede42e548706dbf3c9796ac2c9b3e3aaac2843401cf4fdf07ee5e847b32c6ad1dcf2cf1945f06c24528cbd1ef713cd80c257d9187bae122f971563e0) (
  cat 6144 (nat_lit 0xed307c02abbb4717688a0629354d9662b90455b30ba6e842ab1a738fa385dc3e73c55ab8cee3824fe54094faed047ebd2220c96ef048eb4e4275a6199179fdbe6eb395026be873059d6a254bbdb992b11679d99047c2776d8bf7215407d16343137cc7d73a4801c77a10ee3760a6433dda204c4e76679476a065799b9058244dfdb948ad2d471f273b9839b68e7f848717261c48a501eb2448456c7d93df3f4a65585e92a4eb6dd864cc2b7f5eab371233f58a4143ede9463c2ca8bf565b245104bbdadf2898a49b9aca7d40910548ec149dd7555b4975b38e6b5f7927297e594000273694b9b9a43934bfb013e416fcd1bdd7c9c660443fbe1c84cbf35d36acaf3eadb12cec2222fb4349f29a8bfd8771fa02ffb45ccfaaba96415d8887bd920c6720595e0035b4106ff9a0de74499bd3c6c78e3ea0cdfb634f1f221890b5944587a5145c91e2cd8d563458f963d59d1a3648f1e6c6ad187d7af7c59c1fbc2c703476f5912c01a41e2f28cd578da588c6c760ee0716f7c0b48ef5e2ea4d0b0c87995afdd286f51b5e8ccdaca36c31feb60c20c9715fe30e6370ae000e692c942da24c97e3ed751fc301f12e413a223e8fdfdbf029e82791b1687b83cc332689d0ba98fe29d9c784f7505b525c24b7565113b44baaf68bf206f620996ae3aaa472924e31fb5eb205133cf6041d07bbb543057ae2f5766bdcdc1fb0d0a9d710d62cc0ba253a2c63b14b3ff54dc53bd2333141ed842d49a3384e2ed77b8f1da5c338bda36b6b76a6778d8cef1b399eb635b166775a9cbc64ba78c910b011e1e724d3e24126848747092bf0aab1ba2f30bf58255d4b85c7faa18dbb981149d2d1a58d7bf1641b28bf1c46cf4231a491cc9e970ce7dcb6b6bef4b978c2400a5f0a1a143e85189d0939bf2dea067c151b7e75abce20b40b9e740fa4e018ca05873a4632d273de87bce59c5ecfc33f62fc0ae91de4e4ed0290ae4036fed6f22b8b185c7516f6a37df7de0f040b2b54495aa45f723a74535560befb25122ed05107334223fb1ef98e96d1b0c1ed55e60977f82f0463a705e62467bee844b6ce80bff61e) (
  cat 6144 (nat_lit 0x209d8a36c67121031deb3757a3af506156eef05c10379e645026bd6fc7feefc018fc03c83990be2bf001287bb60e8af73576921d256d057790f1cdca3f8cae85c8b26619f5b6c3e9ad66847998818142d8d3695dbe74ef873c575be3f49922da149a4b38003a87633863fd475c668fc66e27d65199178510989f82bf892cce62f868592ba3d7b89681f7b4703b8371b188d2d8f55911b3e68d8a6e3a44e346490f363c9339c5cd5fb45ab1b3c789362c5cd5e34f8d163558d9a3c49d16bf924d5fa2deae59953d036abd0cc55e092bfe98c9173d82cffb0416d6003d4d02731824def088dd74a24fc1b7a24dba615e05f0946c4a76a73f6348221b9a46dabe7a9ab65d67e9909c3efe110331c91974b59b88ab49acb4882a462c7c38bb5b7b25f13f4a724f7d6b38e6d7496d5575dc941b89504481c858c94f5f553945211cd0c30f533d21da86b893cbdbe14128d7e624766abd7f6a19930ddb6b92a480c4a27f7a132a15cbeb34d6418d7b159a99c4ea50ff38b6ce0cee727c715a5a894edfd9120d04ece567b750faed446df1be733fa97060f459f8083060092e75f19f64616345f0154277e8db7721f104c2562eeebfc0175921481bcd03388bdc3aadafc56fcf44cc32d721396b8907bb4982225ebf105baf93d68ae5ea1547ca4a5727572f41ac7ecbd8ff92abb2e866d5104ea334d9564a30288b74716eeaa01d1fcdd26cee7f4564f5008b8e42044212d38363fbcc6fb521b4dfee332b92af4df0334d711007f0367bb4c1a78f87b6e1e3530d18cdb2587f92a6195bc3383206b303d1fae457373ba1368e2081ffd214362917d1a6b4e6fa571509e8740a2eb70dc6d97603225cdd37855ebed1e3f441f92270890d7e3c6610fc568cab3d8def4cae178229b095d332e279cab31e3f584887224fc117e3c5bebd50f65d9d2260038c1c392bbff97b095f9faf8635e86155a14b385425ffc08238b642ee767513afc5e066b0260e61f5c77e0511a65d815c5ea94e0e1e0947d59e0eb41607f00447596607d97aa4ea663bfd96c256fb19efe463994dcb2a9b9ee4353cda4e39d4ddb1) (
  cat 6144 (nat_lit 0x85b3166b95b5ecd58236ac6b9c2ec50b3eae59b146873a166c5da34685be372cd9a10b73654601ea753d705cb4ffc1401647543a2c965edf471382f71d213fe9ec414ba4866ed6cae3acda96bcf7d6ab91a5e1087454524747fe88c9bc78e1770ca80bf3673133ef20b2a534221ddd12ce691b904e3718dcec5734dcb651f1dcc367a996e7735c4474ba90e57591ce672b84d6479a8a0e33181c90dec3f1133b5f44ce73967321a6cd258e0fd902dd7cdf1a29057a8f0323f3d6f49150b87789254a7e1235e45d80092be92d7b4a4c0003ba29bed5b7fc55c8a2b4e33da4306cc49fa2ed70e4f5af31d3ad8bf3c4ad026e277e87893f035faf6046453fcad50f02148c76c1957635d66e18c951afa4be942b9db28cf4be9b9d404b907d7b3aa53de6ee24024ec05af8d07bba17caa89e3abd755a470027bd4902496e68444a70748b468e9dd68f9d54fafdbae3e1ac36629f723c4c9431aa263c2c769231ee9a2c65664a6db619698ac86b9dced89d1a63e0967f4c8dc99df67196f677867a406a01abe12cc44f0355b5434ad508d9aa7031d06b7788966d53add6a733354e4fca96878d2dbf3a5e7444b4b869697852c2e0a5d68c3ec7b2e93db09c8c156d833393c1f0fd103a072d30dcf91b004974abcb422d1a6eebde0b7ae6b613f987da1045d37ea6786e92ea700d1842fe7a77dfb6fec308061dbcf2810494c580070f3c37feb9a27acc16366490883ebf3465d64e145ba3777be186c5b4b8cfbc6fe22166704505ba24526fbe835f7adcedb3d4c0920971d96d3e63c91898437b2c471d0c68ea27b5bfb6013a84a05b9393dc4ba81fad97d61e23dd8c6297c3e910abb3c68ec1a2313222f8173ce8168239ead73f6c541f302bda7ece485d9a42a04173ad174d78b5fad63caafec79bae1028bc99c492c62179b11c7e8a6c1347ef58d2c5a5cb3b325eee66f8d9c3cbdb5e6631374f7c5acf489648717090b24123e59273c3c40684498f2e931e9cf82a2684acbe96478805c8c353ffe9b8b9b570da61d2dc78ef75ba390e62c95a10dbc1466625ee512f707589794f8ebc6356cd70) (
  cat 6144 (nat_lit 0x6cbb3002500acf5e33fe07a8806232ce4abda5a350b6ed78f0b81cbbc416271f66f7643a4b9ee8f74e13e89f3dcd120aa864d75ce98ae1b257c7e4b8174f412c5f8a4c9784996c8130ff12e1bd06cbfb5c9aa0b31a226c60f8aa873efebea808425a3fbee550a950377af6ddcb6869833c9cb307fc141a9196c1e10b29bc63a5d90c91e493edb1e1b47fcbea4a37f617a1a2b4f3848474ce8cd126d941acdd8e70f5ed971ee295434edff5597e409eb9004a8e9ec2e3aaf7892816a167f4d4093135b145e8d42d982d6157cd02db0173f809b4eac2f46a703e67558217703ee7238eabe8a3730d8d4d76b7b4d7a5a094b0451ad791d1d26d572f0b39d1db1bc14f826f0a6a78651b6f673adab61446fb2cb37e27033d5100733667b64223b3a4792cd711cfa5d15998b3130baf8e2e0db90a86a8e2e18774bd5b1a6cda654af0be8a1f790822fa2977f210ebf805dfc00b3b8a064f160998af1b1d52a7eba6485d6abcaa353bd1e26c208d892aba37b45d0dd9432b1c48cbdfd473b631c772e80b89c0a865dc3bdfd1aa8afd108fac6bc8bad06ebcba308c8829c26f3e56e34ac61bfd75c6c31b0a25fa883a189bb32ef1dd4e03750fa8aea14ce48475ba5694a970dab06ca02481fe6f7e25e92eecd3eb3131f587ccd4290073b9c74bf5f80c71b341969daf3df891e2805e0cdb4b6c4b15e87a91f52ace53167a7d7308125c83e35474fa243aef0c358f8138f3fc5797d71f8a24902ae550d03f2f14ab1a66f10bd3bf07df979c01610a1aaae3e6c9a1c1f5d69101727114a5d7434734e745ae9949cee12e5d0cfdd8ecc0063251b52e5ec2b81757c774f6863c321c7c64197ac874e990e5ab20cd9249970cf99239f72b77e60e6dcc1ddf8813b732256e607ed99b5bff19105a173219fdff15413d1d569c125beb506f238847e27e6bbe8bfc2a24a0c1b21469391d4615143c1243f7f77e99d20ea63a11eb5e96e450ae838523bf366b9d674125f29a812cb65d17d129f87d9f0bc27b485705e03d9da806415eb41fd29ed16708efb77599a5bd45167968485f0ef246060d1ae39dc11722) (
  cat 6144 (nat_lit 0x24efd4598ea34c9f93c801c7389140bd3bd12dea10ed39f68ddd2be91305074d5dcbc70ad10bcc57dac90ed36f6a6acb210f7e9ed014d455bc71062c893d542ccf7351cdd653587b88f869218c3d9127fb1b761ed5767fdf082f667e02534e407762c38f1cd682b11a21164ef4e615d6f4735e028f7093281bdd371b25f0a9ea4b5e1015497f9b149fc90adfe20965b1cb4d7676c37f936e4cc41a363118e0d50b8dc7366e9473b8e4fdd028ac66cf7390b2d4c0aea497b4a0e1275cf53f7815ef3e8deec4ff2648d860a8803499e330eb90a64943ff9bbd40d0f1f8d739920936fc8a6240622ed57e131b75d2983b1b42833df12dee55f51cbae8b877d570eeaae55b55d29aab967555207436d0482ca1927b6ba4969645a50eb38a5d0790989acadbfed167d537d718854c0e77ef8660f00f470a103b4ed7dbd30ae10b6f91bb901a09852ebb222ec9c8a63d2177cfa71f5bfc46026560827603f7c2661e234a0016ac6c5edfc6938d97d7e4bcd3869339f6404b3f2b4a8312e73f82db9fdb08117bd9da9b602742ad9b623ea7fa1e37295021c21e1c27f33600650fed3f08a6df46d4e20a57bb5b34214653f5aadb383779fd71410278696b5c606c3722d4fca8a108eeddbcb64c18da0d27ae0e3a1afd8e2c1666abef5ad5d12c9be5b0a0683ed0aa1a739b60f741ec4da23d34764a914b2bd803b37761e86ece0bcbf44b04b473923d43f5c7c336d67001fc480e5cb35e3c70ac50c97ae7d6e1d385eb970b93228ee2d42f85ae531f30fe9da1f82453f870a4b0a4c466f5e22524f301c977787e83444873590b64d7d8db51fcdd1594e6b87708e2b97d1ae78e80d5894cb64b4eb179a08986abdeec1ed962d6890e947ab1e2d5c3268c1ab17bc1a326ad1af17ad98b46ac7dce37aebad3420f6b09c9c1d81020d16cd30e235bd6e12e0aeeb4ec262651623af82f9e9be2bb4dc840001b3546fbefdab3467a8e516ee63d041dcf12622d429ae383fc487cce562a2e75db4dd7686ca4d0f6724bf3630ce0b93cb9dfb2ccab4deab506f6945198cb743590d3574049b52e947067ee27582d) (
  cat 6144 (nat_lit 0xd16e67db1408b753a657a7e6f60e556dca27ac788a8a06c29916b14f9840ffa0a1889f9afa6b7da7b826565b21562e92ea06fedd92e8ce30cbf21c4e517e953ac953c2164a5b774221ddb2a611e281bc7635d02f59e6f5072736d01e54d768359ca5e0f86c4de8bbe210c4533c74ff0cb95bce7f92bc86c49e0fe4ad411e134cd938274c7718097447faa23a9ba9af237b51e8a866b3856219c573eb43f404b6e2b233487a225f0b2bcebe4c6bd494df99b9b9f37b7fc6a66cc949d58abbf319b3952b6b2266c7400c849819198336b60a75445ca5fcfafea72ce6de321d033ec28c8baec7a5374256e4472e31a1a7f2579945c182f624a082d035ed0c046624e60dc23f0519867ba38bf1f98a8217d34bef6e752c2ae89603eb9bfe03b9d9181dc5f6982d434b5960c9e0bd7a76ef3b3ea15a0893a6c7a5bac7d5e43c5920eb102c680e2f0fe5adb728e8cca18267b8149b1db0d07ff29b9fa9c6d15c521c471cf71dd677ba58a2e28782ce1c09478062f8fb384ceffba56c8d801d204ca4726d8d67dc14f0c858f66863e246ae04dcdd66fd61ff6e618d1104e6febc8750f3f8493844bee5134926e135731f00f175505ee1c30575a1e6d066ab2df667d6233973c7a2a140d96ec1129d032d3a664a540e90a9192992b3ed6d93cad76737ae4b634c9ede993fb9326b7ae49b6c2db685429302adb58ab46f665d337789362afbe46a2e65a6d1203c4b1dd5c8ffc9c216c03d715a5c734e7226e2cf019170f0cf0a99ab1fb1c971b3692fd2abba5cd65817b58ddf8012918f1810fcee1c67e3c7dc2fb844a44eddc711d84d5787ac67b5d416904c68fc02f4a3d48d6830882f199bfade898cba48ae797c8704b691a769e035f431f61f94b9118af6dfaacd058c79c69055f3fa728498799b0354781bc22e366123fa3d2f889668b62f8d32f6cb79209b43fdd47f644880516d716a51e4cabeb174256adc41f971fbb36b7a1d281f8ef342ac3523b7b70b522743091fb9466239d8ab2e8e20a886567f017d36124aee2094f849293096d3e125af82595f55670aca8ef457997b9b1297d661ee) (
  cat 6144 (nat_lit 0xdd224154d9456d7739bcbf964e038e84eaa2dc1a979f39116493ef5b00512d39d095348b7bba7d932a28458ad3d18d5136fc25d9f77d0d0a6288cf16bab880dff5ad654434076bdd260a2738bfa66a1af7dd4b855415fcc2215a2cee2bf284cb5d97ecfdeec1f3fda2f6b907f5764bdaed177ddb389083c22303885207c8060e99083f02583c2430f9ece52b4c678831819549e5c0595ada6f4fa7b04c2699b5b37121fd799b4fe9e6302de3689ad0341d1f560188f20e6b95f501a9e49c33acf5945da753687409f1253d9fa03a14cf59776ec3a72dce1154d5d231478856295df569c617623f600b44ec5a71c2f7d63a9171869d2c76a90ea1df7b474e056e66fd552423095f5981795f9755e9a911df03da8cd23d326e85d5abae7a40533f4bd036360a0bb59266d59a304e23284014a0e9cb668f48d56af47d19fc3408473b43c77b98b6bdfb7e9ea05d69952a1de8fcd9834cc18a0385ba94b807b48b0b83c6ba7d3496e1a93856b16756f312f1fb53c7f1b36e2aed0281cd8e839b196766900e4c2d1cf8c2b9308473631e6463b8c9c579939be265b9c6cf0f8c1cfd9f3cfc957b2dc560f5e864c1e1621465def551eb8630658ef810c23691bf7e5a3d899122ef54b8d8d538ee92bf720874906206ef6113d3f2426e6307d0fd7cfcc416d640d3ddf4e0feb719478ec44bd91381a0002d7fcca80f5589abd7fea0182b9d2f0372c7a50f07e3f8533f4aea150eea87806230fe8fd297b755c84f16560273da6ff49288257714b0ed1f855474052b79343a6b6f201a470af95df6ce84d3eef1fb8e2cb8b000d2d5d1460dca563b3c49d54785733aac9a82c5a3319f36b8a359ff73d4d63cc2115ed60c22ec85cfaa838cfc69c54266425363de53a650930973d4775e325174770b8633b43dbded9d25d6db6aa5aaf15a65e0b6c3d549d62ad1af5db75a3239526578b0eaa16397c2c33b854e57091ca6140d97a2b9f1f31d46ec8e2e07a626aa4739fe07cc8d88cbbd389a1a3f8a84c9df472076639e021b273188aa7dee248f018e9939044c7fe117899c8fa151d8dbb2ae009fbb8de9) (
  cat 6144 (nat_lit 0x892b89a235677eb23bd2045a75b7e3bab49a2c900321a95103d2a627e5ed0d42d21a9574b509607214e5627b4bc6f58581bbab43f656a784bcafcb7ad6ab05963666f0d38b40ece2280b733eab1cab7a67e7664bd731991a5c38e43387a6be5f09a32aef0a087f8335f1399d878ff0e8237d28c618f6426d94770e104b2055078054888e96e778721f5fdfb2d7f5c99e074f4d9bd34409db6d4083950c1534e2a35ad1e36e5962566da1736860dc3173dcca615fdf5cf07004d66699976b68ff745f65d74a326fe38b75245981d1247d3b1e6eb9849fb0d04c071c80d9e6ed37c3a143d8f026bf632ab07bec94179a05b80dd9045f557728127900d7a57f62eb04f6257c617dd7c018813d8b37f74ddaa0768eb6c6c96effe7ee364a2847a2b200c246b90def8fbb6214b01312d1f84f0fea8607a5bd298a624f14f4af2b24564270a5786a47f8d4b7a02a0fcf5a0f82ecbe275d764aa307c6e0d528b3074be2a5416200d7fff641a35de10cfb8ed10fb20ee74ab5d72a2dc316abb3ef880d9c1290f1155e03ed6f0cc62662269fdfc18dcc64333777319a30903f8fae40ef6fc8b9dc4c5e249a11e54fd56975f1e50e1a7acb63bc6cd08460026e72a77b286de29e3436da040652bde137fc1ece95e09659b6b3a72b0ad3b5422e5a820550226f4bfabdf4205da0b8816d1891b4b1aefe87a0b72eeff4ea0217cc181fe57bbcf4fbe5d3970a642a48754a9f9cbc512454d2214887e3ec179f2c54e8b391de047cbad82382d85da59e3791a98139fc64b6b17c1c2e8c4a52fc8a49bcc7cd7c14da0af537abaf949675392a9a22d496c4b2098905d312cd2e25de4cfafe407ff098ef71575aea969d845f7d0b2ae61257d3bc6b1836431ad86db70f895215550fbf1165acba9bb60709acf2949acbfda4e00a1a9e55e805c4b05e059089caa6b6cbc911e64b7ceaf9f3f71c220e00d1eed2e05e39df8c57465d4fbb8679a0874e6598eba9ff006292ed729617b85f1018ed1ad5576a4da42e0d22812d32fe82d659ceb79552c569f6398baa8a4929798b64b68c921df717f423f43fff3814902) (
  cat 6144 (nat_lit 0x6cf81b0c5ceaa7eb3cb4bfb79dd0aa830f3f84ad3552e1db514753c2bdd4ff61d5c22e753302515c682d6be7c6cefcee33f42a71538a1f31da88540401c9e58096f6bd56672b2b5ea68564786627256a1ec16625fe4961b9ac6757a3613a620c8cac6742f6db88be31dd0f99021a766b3df6e91776656a71f220b812c39be8d295bdd09bff590588d993f73eb841020d79366439104e853c01281dc9d1959f3e5f57bd271925e668f0546764567d9ecdb3ec5ef17e91da1dca12982162ff9420055f68509e9e6c0748b3d72e294b17b53f090dd5c6f2884f568035f75d5629df90146bedcdee01b1fc52b3be22e54069da71913961220ac25a5dd5aca9aba9731297e60f079dce4bbc1e9f340733704cc18a00d885e865b79ebaa5e8dc1764c6d493ce42d7a66d72e17b8b16fa73fc4f53a9628845105bbed0d2bd7642247874bc422e76b8c19d9551d9cd5b3dd10394f78a25b45eb92b36754c159dccd42ae2b9921a2048d9d3667d393bc41f3efa78d83762bc9c9350769d5615fa134f3e3cb071e0163d7d54bc08b7517ef39e9375225a84d5df456418b6af65c21c5274dc6b3f8b154421ec30f20e88adc85bfa2c194428b44f77f707d614cc2f1bd6656d4fca1e180ac6e0f5f682a5f8d3734b5641095a73378c3452b21dcbab0fddf324cd0d9c916d04484ea631bd8374dad0ae14fa6b5738cc157e0ac27b8cbf2a06ce785d1db03e33703c36e1fee1c0c1fb0173911f1f3a0636e46ee8c8c9f95131f3a667e5648655eba900858feb8e79859ba197cc84c24fbcf24aa6d6c9e28e7b4a2b967efa6a105570026a371f68e5341ef11fdc759ca376532d0dd5c056d3b8ea64eafefdb018d6763410d21d4e5f1146ab1b5005e0616b7ee418a8d71c985d0e7fe7260086b4f308a27ffb429865e2e55af2866e9948b1cdf78bca44634bb41d4af67a6d750abc73295c1fef97fbc480da70828463bed6fa223e10a8ecaa95128e8c62953e839ae67b44b2375d5e72048495fcce2edd8c251fe2380f7e7fce118649da4ba45a8ab80a97b483b03bc296fdd2c5201ca48c92fdf3fd5c9dd322af) (
  cat 6144 (nat_lit 0x5d9b6f440801d767612b50ee1e08bbd3fea89cf7d2ab01e9f72538153426e6d12b78d4ccac181bd6e9c459ba5991393a144a2ad3eec48b6d5dcdeaf369285026977b3a72676448163fd49dd137a984c16970b727326321fcfa6532db4c338b1267f34013e334bb3616c5479381e4ff6c6e0f010c5db12e4641d885532e6c9b5feddb6145e83de4dd9d092281effd85f46bb882a82b9764d199ab2241d0c68fbda1164b02269e34396ca9d2d8d8a7d9c64cf54197e2b37775066bf03cdf1018fd6dbea3be37e0d3b972f5c7ff3f24a8f93384c1f264d8314beda8d1834600aa09b3e4fd8df6c0d0920683733f7014a2fbd8345b73eaa85fa5a17488e62daa93fdea121762dc85f89a928439fd5bb280f822097e9859889c40c3f55c7514c156dfe56a21afbcdb3cdf45c6dd6ae65860952251d3ddc8c26522a2ab969dd6f0ddfbe800b2199287752c3cc398a0f4ee4f609ad0c20de12f893c80f01ae61d82cbf7beb7f2c16a03b5bc5911d1fff094f2f8738319700e2c0c1f1e5b38f18f6bd3243d7d9e6cce42ac660ad2750b514a2c2f2fccf6873eb30be732f919d08842dcf5d6617c5fdd2bee7e80f99bf18580846014c81bc96a371bd02e7783de6700bcb6c9f98e16ea3a15f23e09a2720748ad2d91d95723d6b6662960c7551e995f16a5014fc748ab678afbd1d81c74fcec51070202ab7a5aa020fa5708bd0f0cf767838fbbbb4f38d1c37e97f518704d7ddfaa3852d396e1bd9c060398d1338c63d08c4b0cb4e3680cc9af5ceba228bea89c49a2fdc8769f781e9717f1255d38d3d1994ab601fdb0b1d74bfac8096c77468445e1a473a816046e2b16c7b1e31ec44af297e1358d7096d7d8f38529ed7a6a95d15eb0f4f6a6320b81b5814f8325cc6863c5726e70474b8ed8a73944ddfcbf8b79237bc22ba86343783e6d290bc84c4fe803fc4aa8467818313bc2ea65aeba56f7c3cd3834d08530608034682f0edcf9fe477ba66bde827c7996d3169e536837bad47fc5ac7a9b50f55612e8ed23f5faed240792c40f35101c49ac3e91407521e2e75dc1de300f16b2b847802a9a2b0e98) (
  cat 6144 (nat_lit 0x7a5a01865dc6a47fb4759e8142b90c5d08b9f32b793955ce2cd780def41eedc1fd28135cc39a2efe98b7e8ddb47cd92571872634ab3a146de00704c936e01b3270c7d3fe5255ea4aa42ee31ec45971519bc2e33647476daaa65b1409baa2394554a3eb59a822db506770a0d3fd419fcb837f9d06f76a0ca1bc461dc526fda09b525be3ed62aa0870024d3b1976bd8f39029d2555aff9f7caaf2978251524e3330d0a33f3cb88e99ba903dc94eab7316b1be15d3f89ad8ce2d6e8e9ad2ce03e425c32fc878c14c547704d52bd97b8b2b4068aad32e31395a54ae1dcb501e3d58a7c12ab91e2b56948f97e4d6a82d7ce8c480ecbf0ecb45eac85a7f9c3ad984a560fab30e993dae021abdf1d6dc583e274de158cf02c0d6d81fe41614c6371b7999f5b41d51d29a4fa6ba08e56660e3babaea965d0dd45d61cf02cf46792c47241c8f1f13b30512cf53a0f8ea3ac6bb20162cb12e918970e0f884381977326dce7e753f0e54cdfedb089cc81b2d8066fb6640fcc099e81011de2a2780406ed90fd9b663fb4f657691deedfa3c9a767b26fa02485e542fc6615518a1f092692cd72591f2fa577b83a734dae9b42d350782d96f6bc96ee0de26a07ee0ca22bffda8b5644f51f05f2623d04a76107cd090253f71d193a1b791affe329f11e27105f9c952aa5d5787f9f4fd1c2000df57de003be59155e9059cc6455062bf9816dd4524adf4a2a07f371bcb6e2934bb4855317f7781ba56355804999be6fc122b9b376b1e9bfc599e4248b91b2f944a5711f80109c91dcb8880ead7d0e8a33def2b9255433a83d858b8ee18a6276d5ff60bf11a98db0cc19dbd54b268934a00dc20e9ebf69d4a566e7c3960ae2f0a8895095a781d3defdd3eaaf2b8af042f5999f8f46072a533c15a37c394670d28d60ad38c15ab3c0b4eaf5ae14e9596fd6ac93a5e8a54ac85e95f0bc69a951447ae9feda025ff698043b56d4d5c554fa9d8643ded2427e48ceaac7d188d5d754b00148fff183e646af1f8a42a76e75afab649082ba4376c580d1281b6dd3e4e0fbd59b27f68448c53175f74414625174a39595b27a) (
  cat 6144 (nat_lit 0x7b4b2176341e37793c6ad2f995e0e13be1a3768184e5272d5f18943fb13c7f2279fa44e9e8a963631183d22503dcc3afe6281121da5763638f8adae4215b857dfcbf7ed13d04adc3a1a928dfe5319c18d09cb141431a73bc2bd358b8583e6a4e4614d10f47aea71db34a663a7535798baff2ef09091cca10772e2a1f21b0bd96f2d85b3e025283d4437e1398e61face658f6990f91abb537883d8ce33a0ae03cedf70680df48e04eff5dab00f584b3a3865de3f459800d7efe942ede9e90261a7c9742c91d7ea88c36e07ea811afa06dc19d68c678344afe312db50bd8bc0b01e26b948fe4ff80f56f157a13907b5f0c06172ccf8bbadbc9f4bd240262594e49a9e9f4866cbfd99aa8c3b8d8a221fa361403699b506663652bb2b9a7b959476480bee9615f9242ab04d4f6492be68633dd2cbd04c75829b672532d68b27a98c5f7b693ff215fe8d26e66fa4197426a683782643c53622137bc86dd04e6441b004c6fe4d7077ef94f64aedd7172b125b076bd0c3da1a7c5ff34fb35c858656c902a9e42b1d2d92258fb45acf2f43992aba92a1d2d23c6cb6e9a8527a25129b921a03ddc1e0f84753dee455afd5425c1d8a23f1f07b82c203fedb68723d7c8c43add4865c2cc56b3d0264d8c3248da6d5e42eb667511857b154e499664f357379373fc552b796c838586bab07bbf35b471f2d28117b6a040d13a809850d32f174f0cd91e7eacc7ddfd6d1c770cc8eb7d491b58e71c63ca58da6f041e889d61ec3014ff410ed276d01cd4bbb643ca67f51238cd272965fdf0f42bad9887db7494b6e1194fc0fe9181edbb813cce0c4d8ce0f83a097e7602e46c67cccacf91a4a51381e945de68adde82f8f798023afd52d0dc50ad354a9f8c908ebb9a96a81c47fedabc17929851ec9334b14392d1200b5e3a6757b6c123d7f3a3687d7fcb8612f22324f860a0bd725a364b9e94f8dc6e60fc0206a5ee2a8207fa4bd7daeb754620df03ca5abfdf40a1433fa075cee98440467ed417cf54d975fcf753f12f7a902a4c047000f54b0f6131a2186e54d2192aeefba77790f0d50ebc197cd4f56a832c) (
  cat 6144 (nat_lit 0xe6f3548e58df622020c9c37eb965f27c129c0846d9b787425fe6dd0cd39693c580c0f225e9dcaba4382ed12c35fb97b0cb104e239322598a0f85c8a2bd87bcb62c9cd9c713cb7499a4757074565b52684b41b3e55639ec74faf60ce2f25604aa63e0bff12b8cc09e9695016197651f73e72b793fa09ea0ce7bc6e294dd1c5157f2154889b55e404eb3b8e10088d9a77ebb7cfb9dfe100a97efc4111ce3bc9a8d60833a2d81884fb7e66ccb04144f8b5e7275aae9b8c69dccde4c7eec049f7f8b2d8c6e4260b2da4311de119c44bedb0097aeac6b0b9e541110ac6a70585862b088c5c0310a8a74613f6ae3fb59d5fe6b2bbf52577cac3f791d79e1bc105bfd89ed4e4557ce7f465a6bc26164b1ac14c24dea56a53646385734b203b362fb8a78d42e7b2b8b54fc8b9280e0c0c04f0714ffeef21ed3084681dd975fcde7efe00e3ac0c743390e3ded8a86b792258dc8426126083d7266633c2268f7e275b72dd5bbee58b381428d4d7e0dcd8c8edd6cdb09ef503582b1f4cae6d47e6a004d3fed91dda6796237136d3d813381b5699a40364a234def99c8f4fc2ec11e0abfebb033471e877d86aa95d62b5be9d9bbd7088bd160c4698d86ab528bc943880ad073e57f4152e41a11aef99ac9dfa134e117d3874170b1f290bd544195d881eb6dfcb0b16ce21da835b55b9749cf9a7d9634f33469d748d7aca1a7d9234e33ce9e5e50e61ca344394299f2c135e58e678a2dc992498ebb181d59279fd0ca45907d560fa429b51d15bc887ca601e509b6f526bda0f9541e26ee5f4a23b75527d803409a327ad33b42a36887313eadccb9a1acfdb97574f0979895e6667c127568ce6845425dfa7172b13ab70791f4f44512bb6153fa4cb9ac0051333a9b90cbf69b5166ab094cd1d576ef31c3a1b83961c145063b9daadfa176fbefdedb476cc5e377f7c7103c884e6442c9043050458f162553b51cebd75bb0d59bf0199682b4ab0bd96cf34a4a6a280c21a56e285d6bc0aca530c974afbcd3f796437237e6bcf289f43e64e42d78aea7d9e96060ed82f890978e3226179e23c81d3f2d1ca35a4c8d) (
  cat 6144 (nat_lit 0xea3fb2244028b6b8b528f2655f58bacc9ca9e2ca97e14e5a1f035a5ae349563f057b994118af6dfaacd058c79c69055f3fa728498799b0c0f3361c01ce268e27bae38856c7897c175617941457d2df672e07fa16b856e52f9eefa1ccc80a42eb18e89ccb1c6570cff9ab324f335c4d63123992cf25b40b551168ca69fa129c881ffb5b9c39fbc0ca5dd0dab61611920d576625b2bd94f2cbbd49549ddf2351732d368901e258eeae47fe4e10b601eb8b91abae25ba76be7c23d9e6a2889e4cce9dff58886ee441420c89c7ebbe886c1b6100b3a37b08aa77f300fd3cfc5d0e9e6587ed04cc94cf81987f80b58a7f41be87c5aadb15e107d760d2e0bc88085ee6357936857e5238a73f9f31f3847c3df9dd9f79243b7d85d815b31d4739c1cc102c4f0a140d424d07147e34bb84d9c4b2476456aa454c3fcd355ce43274d94822b9b7c8e6ccdd4aad96db20124f19fdc0eb958ba3cbf2dc19b1990b03c385e1e9927922ec372703b309f69ee4e7eb4fe247a0e4424a63b33d204b925494f31e63338db08bcfd271ca75d4bbb287bd656da8b53bab4858dda41d62c29461a88b6cdb564bd72e552d5bbe367f7cad76f868f530108be2ff0a35ee942b583062b040a660c1d2f1e3dd030567e5606a21b77d16c78630651888950e4f9f9748876afa396c62757d3aef8cf1a5b668919c06cae36f156735ad797767ea12a4539b461f247cf5cbf78a104a50c3990e9d2e75d8a7a88953214a35194ebb44b88f066322b7e88ad2cf779c05845793da91448ee5868bbadb7aca099391cd407743b3c2dd579a9bda1277070612c337815eb5c1d0c7f597b0105137960979e3f1d1315a15787cf6c22c347ffe92d0b5ecf02692261a8fb6f3fafe00f164b18722a43290fe4bee9f6ea26be02808e866525bc2eedafc22f35fe9bf0085bb034d93d32851534937cbc242ee13cd8bc3e556c326dab362eadbf4016ffa44a047f9d09cb02a377240b645a0699142db0227f44049ac4bfab917f6e93fe9f2dc93a4bf230177e780eeba9b4c7fe1752b63fcc23c0ce63caca48c807f774de403b2b736a0d360bc) (
  cat 6144 (nat_lit 0x222e0aeeb4ec262651623af82f9e9be2bb4dadeb701235a2f39c3aa91278a0d70a16f17ab72e53e71eb864d183562f783464d5a35e2f5b3168d5ab1e2d055e61570e7e298c25d9472638e56704515b94ccc7f37456539ae1dc238ae5f46b9e3a03562fb1b6ac5294df2f15b20e58661d36cc3a253a724f60ecb5e83d28d6706780b12f03edd603c7ada7af5c4748fb13615badec523cbab41016d6ced8cf78d6094340bb4fb4b8c6dc2bc0a383cc9298ffe03b898fa12fcf1b07365d88976bac06aebc0ef87f0da05544cd57deb5aba25937cb6140d07da15434e72e2c10d983334f5a55c92abcf4ace0529f2b52792745e4fd6ab6ce0dde7f5c50409e1a5ad7181b0dcc28cb007e5ffd34245167e759ac4269db7002f55ae5612b24fec5ea9324ee0ac02f0e46b57ef1ef0e1099a0e9fea63dc3420ebd711b8c660345fc07666792c2661e234a0016ac6c5edfc6938d97d7e4bc81fbe8c236991a8bc3c01572d4567e70042b77e2e11e1ebdf8962504859ea3de920dc88dfcbecf5a3f0bfeb2e9e545efbaebbd30457e686a5ed518bba429d0db4120b28649edae925a5916943ace29741a40e5c2d1a1deed0836955584d36e648727c78083be4edfcee89540f6724516b3e2725ebe6107690add6562a9e219b47df12915ae2c81b7f59077f5f1842a30ac087ea10c172113b00d9b7279f577fcb6f6c8aeea21efe13f45151a72b1ea81acaf208dcf463b127900d9236677cb939dce3e55e8e4719322f28cc3c44eee9e39f1c78845c3c70beb0544ee4a06ed93bd398575bd1cd780a3dc24ca06f74dc6c97c22c9bb034fd90d6a08ed7a4745cf1f465eda9197a371914d653c23b83cb6f39e1376c027244f095633635ca0772cbc4e72ff826dc6d22c170ef74bf208d416ecfaf8b2a23438f52ef433a82536f12c9091344f6b64b696d96fa5a2fb7324b7860fed2c13da531ea6ae21750cd08c9dad0533c23b620574ce2abf5686681bb803a1580f815d81fb10e56f3472b4a3d2b762f3db811ae677189d5345c77d5de6a608ab41ae036b26c889f55b678741545e1ae4d16fecdc904da1fe) (
  cat 6144 (nat_lit 0xec3aa8a457ea703b032882e807abb6be7c9bd72d8df4af90dc77bc269f784c3a749868e13140c06d9394e78708aecdf9839b730777e204edcc895b981fbf32473ee56f02005b1fbbcbffa2b2627c56ee558287c424cc07660031928da972f615c0babe3ba7b6b97433f762d31dc822972ec97bf562533a4a8868a5f936e3962c40f8206863fe9ef5e5551c19365eaa72cc877a61151cbc905fd1db5c5f08c8880f4a2fb679e4de4f4fae61024b907c6a8e9f44875de1bf52ace5311aac055abf9d4686f73a72dfe7a3484080765edcbb3829e0ccaf5bfe3118e2d0281fce3da2265829a3710ab30ef4e9464498f8ecc27a551c9bef435482bbe2f3b22668871158fe45782ba8ae4f393d7688e23850ccdb9c78b12ac09b358718d6f8d5cf7b189c0a865dc3bdfd1aa8afd108fac6bc8e3b97405f1a4ecd341b846c33f0db64a1a0ef63693dc493f9c9c55ab028b36f452a86ab95885c3b30e9f667537d2f26e130861722d4fa3a411bc83d4ef1a1baadbd5e55c7479e22d0a93964c966ad43da0e3a3e4b030eb87a3f7821c420a55e9be4055622fdbd3f0f7b39d6d5b0a237d9659bf13819ea8803a9e1946deda84e2852b4c997851afc14df671a7f298bd58ddc7154175c8cf272b289484b285a5f6bf447e08c6c14600597a751f4ecbf36289800ba2d4deaa1a58edafd2bd301657ed9d949d742e57a4cf3d1c550df2675eca7743a57c2c98e60a8d3e63d80bb7ca05e868ad3ce1211d33a33449b6506b3763c946fec02717155cc5337fdb432a06b4fea872802f6c8fd97e44284911a4bcb3e61b1a67c01f5f2b646abd5ad8e091d1f122272345566e8b1f99193b1a267e65d3a075b3687b66937ecf00ed1e42f9340bf4585fd2a352050bbdb53e0b7ffbf8d702e4030ee756b8d0e1e8fc68877d3b1c13211378b68c22e3caf4913b1148d7892d0c4f14253fc4e2b117d970145d2b9cd22f29bcb2a2fed92b45ae3e6047629f92d75cd6e1bc27bfa72c0805b1d265bc97ed2510186d5dfeb28e3e01dbc198d4eae8c51259144bc9bb6774a24ded39abb2f2c0cf3d3ca60490d83d2717584) (
  cat 6144 (nat_lit 0x47e4b8899cb4e552e02bdc2d8471fa29b04d1fbd634b169729793389258c42f371265e7f7d273c7e6f64c82e99563a1c250999ab0a946049d5f067ea12c098dbd341fa30c5fa5f719e26d9e96d99d36e1c7e010d03baa13179b3402f849fec57b5fa46c6c23b457e05c7179cb8aec2520ebf1a2293c293ea384019b9820cc9977798e16dd03bbd331f75f48bb75b2082f97e793a4b47304397347bd5d0ea856a22bd8ae1c5f7e988445e3ac48090c35fbedace9ffe3c30f20059040920279eff3c7f14dcdd82767b50c54b30383d80eb24767d87e3b45aa1a5ee972c88a10fa428cbe34b3c8c1b93fea3db651bf66a97ecc40bd1a874a51177760a161d3a5e7444b4b869697852c2e0a5a7e54b43c696dfeadf6044f35916cac8bc127a45d342268cab3975b0b7f2bfca83da67761f954957a62098e6909887cef281a08e0c8884171c39d7d99f312f4f31191b6f3957670f4e25b73845974e6a6f933ac11b8766cdcf4a1cb1159114d1bd96d3b3a3493a3cadaab6e5544f1d5ebaad238013dea4812616be341eee85f84af72f6c1f8227416b95245155908847989fe9a6a89ca2991e736ae505b416bd46d787ef5b9c49f680dafa7fd32c4a25a73b648a437e5f085a9661034860d9893f45dae1c9eb5e63a77c55c8a2b4e33849f9ddc81c70e47b095d88a75ab27bc85d4e971aa3c0c8fcf5bd24542e1de249529baf9be34520aeb944d9a37812c1712786e26e0d4dd63e836c1e2053718cc6a3d94dc32baf8e673f1a8eee2d15bc6a7f536ebc0d6f258a1d654b8d207ab216a120dd8998cecc10df4d5acbdde222ed31968f4479abfa064ecc8f0a909ea86fa07b0aa73ad2e401d83dca3963a427fd3d88297490cddad95c75a5edf471382f51a2289c0d566afb55228802d4edd933efecbb46c51a1ce859b1768d1a16f8dcb3668d8a167d5cb361e4f135b00edc497061bccf1ce828d55bf76c8abaccd2dea28b3cb4242f8779230307b459c23beddbf3d64c13f01b881e1a66cec5d8bfc6075513180c9946298beda0d657ed349a2e82edfa8be3d6e20f4b94aa5da423aa285100706b8e) (
  cat 6144 (nat_lit 0x7aff2932dcf4b98fcbae82a4d285a00342b0e1d20a15784d1316ecff3387029edde376c0fba1e4ff03b2e251b0330498db037c6f4cc657227ae30bbe06dd8f76f281c399fe6ed191643d50a0970e664b3f5927962f11e417b22db109af022293afc219188bd92e3befc005bd63cc7cdf94cfc2e051baa9dadafffafa373f5034d8862444ba2620961facf542c83f32ca3bbfe03f28672095bc96402399a8f0542c6fa440cb5010b4ad235d62867ae60c7dda34dae7ebba45c7488aaff31345e64abbec5732c9b910f313b8b5c113fabc0a32ef7174e558934e4a507bb4982225ebf105baf9fe7a266196b909cb5c42296aa93ebca65c6fbb9ef200582f451ca0ba0c441fd57b102e4911bc1df67ff6d18a0e609b9e9cba4a67ee7394f5e0b558a39208784aa81a973fcc505696a253b7f64483413b3a1fe716d9c19dce4f8ebe64de0d7893850fe8bb6cd19973c70765397272aa1404af33679124a36adad0907afb5ca0676e2776b34d078dcfb4b64efa07b2c44175596901c5ccb692aa8a236be476afbb7ee05ac6d8414a638c94cecf62fd683bc8357e430e905f2521e5950b60e9b45302cdec78203ddf99c6fdde465b9254185654adf50dd8fa2bb1747567f0dacf50d59fe6330de01800f53409cc60937bc22379922e7b059ff6082da041c69ab628d9b563ad314878f8fb46c59234fdeaf1a7c68b1aac6cd1e24e8b16ac6cf1e24d8b173a614c022a248be8970eab3cecb79bf5b99f1682df7b4703b8371b188d2d8f55c342c95d1ebdc4b40a76496e7499fc2180923dbad3cbd8341188e95ce6cb698fff8af1398f38057163a8a41c0b66dd25e9d917f04e4f93e362f0bc06e87f021b65e35d1273c38c8d701cd45e8dd3667989512dbc5b525f510de438d51627334915b536ddb55d6f0bed9840fd2f48887d1f7e430cdd7eca1483885322a17142be7aefd5e6c150ffcfbb98ba38866c16a1845905483b0e62c95a10dbc1466625ee51b0e96e3c77badd1cc937678c46ffa98fb2512b7cb3b6d9e0e7a3ad9fb24e787880d08931e5d263d3a48717090b24123e5e56d609d8f3ca9b) (
  cat 6144 (nat_lit 0xd46ff24a0fc6a7e8bd4cf8ac98cb5fea0f10fab1092c72e31df4bf4618bf0597b6320690afcc1f57240c52a7be75d7293c352aa3c31f211d6d31540051df4fed9e84634923993d29d2d1a58d7bf1641b28bf1c46c8eded6058d743a79ec76e5f8ed68f35ad7c2b5cf89049a121d1c24b978c974f192216023c3ce49a13533184dcb5c36d706bcb32f97e66a591a6948c7176bbdc78ed2e1b14ef48ccc507b610b5268ce0bd33cd96ad2dbbf7d09e39758acc72445d81260fbcfa851d0a8994238250a6fd766184fdf17c2225c7c00704d7f4d40ace8dec1e7254df5c5707e4da6115f495b47b6915233ccd9762f456701d62638783b9eb690ac1ca7462b2470ed419f631d1db9c326f4976cda0704a2b8d1d4039e3391ea3ffe32da6e2d5e419920b53b0a79bc9bfe6455c62b3456727805a477af17526858755e3696231b1d83b81c5bdf9f3c483cb2630ebf332573b2238f4f1a54e8544b9d1a3648f1e6c6ad1a2e48f166c6ab1a2c7cb1eab9fd0955be724abe291e484afd51b47d2b7ebe8636820dff341bce8933d8887bd920c6720595e00301b7a043c90c70c581aadafebdedb74c0c778a3ea54d4305493b4c4f77ec733f778083c6f6681945a6b0af7950510015131cd0f4a4b4aaffd6e97f75452638ca50436c6b40efdbbeadc4fad88a2aa92da4bed6101b1a390a9293fa164b27fae654bee66ffc8edcc0a75bebc1216b6ad8a4913cd99ea4050aa51a1842c72dc8d4cc62d72133ce5bddb24e265a6e3e4e7730736d1cff0b9b9058244dfdb948ad2d47228a91e8933133538c2a2224857fcac355b95bf3a72f3b20ce0a316dffcdf707b1124e811bd57f043715e6631daa3d2b9c228a54554dff140752b9dc475a7213ad30cc8bcff3ebb411faf4888325bbc0d3a259e30c72441c6f9c104f3a259a785534291bb2699d46fbaa4cf45919feaa225c744bbafceb65d479982bb6e92861e9c564189ebfe4d24dfac0cfe2b338804d27b5209cc29f80ffbb8a699f826855c55878225bc6a52fdb726e0f4ff328928700e5232bb140e87e653f67c678d7b4007efb8e937a231336897) (
  cat 6144 (nat_lit 0x50de9d2b62931800cd285ee342ade6a43b01426612c56e0708d22a75fced4ef9c499fbf033b522676e408fddc19db3833f715588b605ad9b4be97d48213a1a5100e1339ff43bdc7613ea5f6369d7b27cfadbabc02e822981b83b88814c64c97f33190832a50543532c9dbebafea08ed78fa2bf6e82e8b2596fd4d60b6fa328c5327f56c8415855274bd991547f26e5632f037be9a0676fb887345bc181893dc3e8485a79a28af69666b346ecca35c290e51ecd1ab774cd9356b4663466cd9a757cd0a362cd9a763ed0b162dd1b342e70b142b1aba36c66b8ccc9900300be26f0959c96b7253de8391c5f6f4b5c7536b766125d2823797fc84b8cc816141116d6eaf18ed84aee5f1d79eb75114984c0bfab3c45e2d3196e888f77a6b565f61066e632eb31a192a3c2a44b867ae70cb62a19e36c1b0e29ac7b5168eee2b1f9cce3eba98765378ac6631d94fe3dc69cf15388756deda0a741a2425413561fd56a09458fb3ebb295248f70e854497b5e7e26078a96ad81d79ae2c58a1fe7dde4114ee0194362f540798e5a8a27547dcb8cf5af270eb745f923360c25a62a9d6eb59fca08c21d23a7e226e12e72e409199f2473b5efc3d6c57ad05b414ead9cf1328a722ac131c5df0729bfb675a78bc8b2c6665392978de88f42eef058fad0c9024af79003896abaf571e4554010247d5892f9774860598cac43e6dfbc10eba0f6cdc3b106b993ecace5d34439db48e5e1cdd539eb20faed0543279eac08253bf5973ead84c18eb61bc23212ce3208cbd52553f0ddccb782a7fa9fda1bd0d16fb100d96b0faece076cbc02d3483db6715bf6d2c785a54fcb4a0e86943d2d2c3a5a445cf4b87c7d92ba2157831940373f6f1792d37173c08b3cff93b06279a58fa6284be10a2269d2ef4b0ab45b739e50f5fbaaa8a5b22ba80015095690fc57aaeef9fef3c809204134009e1878fff2e6b6fbf5861215584eef394a90a416722cda52baeb7d409850fe138419c5a4b93cfd3e8209b5dba25f5df1997bb8238941506813002cc4cbee69ff63fdb39fc019f6209486ea3a73d1c740fd45b886c6c4bf5b) (
  cat 6144 (nat_lit 0xb8f3ac5f4ea388770eb394d45d9fc346a34b34d9a1a3c4ee1c2d6ad769469f3e2652a568f1ab562d19b5e8f58b564c583de8d583164c3bfd109e003da537f4c2909a47a713ab000464fef21daf6b65ba8fb2f3e83eb88d14c8c86e5aeea0e9f7ebeb53801bdee730003844cd1397f1d6901df0a5dcdbb27a4513491462eae563307b700f8e29af1d68298d9af56edb16666f0b238826314d89ac24675d693f28dc40cf8eb45a936fe8a9a7b29e896748ea3334a83d517a7b155bf07f3b9715f8ce52345125ea78e8862da3d91099071b97dc22c7e2f0e16818c755b6b2a3e51446ceaa8b9d15167a2e36c07f4345fa0593e84f16e01e6fd92cdbc2d9b5c0b97794be5e41f381469040fc79f0ce5d3c1b9e1cba2b57aac4da9f5f007ccb1b0cf9a7a4b11242844fd557ecb3f6a50c3a214ae711e80476f6577db636806fec5278dd9ac14db24598b9971090e796a2c2f3ef5d0a9681254aaaf8b59aa6c312c2931d49911a1547179e64bd4e85d7253736fd4d0197a97eb6e2a62db43f9770d8a1ea4b3f1c0e85c46ab97e29ba620fc45fadf4b429a425229a9c9e6275d0551c7637448d8864ad1e9bc7c552253c1c2629e18bfdef6c530f2b8022af30391fb34d37d88a1b56d739bdcf4e08d646e4ddb94ec61cb906d3d1d2784b433324f8b8e0b7856acd264d392a1688f3c5c754f57b7e6012eed41d7d281d3f483476617aed01fbc827d5ccdf2e19b8742353aac2a945ed9a281ab547270b5677c7a35a132326d31ede9891ee26d628c158b405d3b8e27ac6be2117ea2ab17f7b8774c2a07224fe9ed565dc4308f6215fa5185423c3b119578972dd7939e4ea2ba83d44fe3511c22cc89b9e8fba80085d3fa18f16dac55d4f0a14e24f3bceb2d6ebb32834c88b78e7f028168e3118ffb5ea660f2839bb6f62d1b24821405fba2cfe1fa58ad0caa3c92e6d194e6a95fb0f75c245f2e2ac7c13a4810cebe5e69473d1fcc9a62c2d063615d2d301c4eff4dde194bdc2669caaf4d93071554f5ef2ff8c2c083e0469e96c1b9443055cd64586b325648fc19363c5e65e8ddf985d3adbcbb8faba07) (
  cat 6144 (nat_lit 0x2e84a026670beef3e94ed43ad0bfc0e9cdf697d45385b51d4b5e3cb843c25a2d79e42e83e4af6396861b33c32429cbf9f5412c73c634166abf6dea3114582eb0ec8c983a369f3a32322f61af075db70776ba35f54c9e295a3ada2804489bf8aeff0b6412709cb275180f1528762c06cd92ba959830b7be2fd220cacf757dc745957231dcceb103b79e8dda978b03ecb715da6d2d96de526fba2e437868ee43f11ea8e65d408db88799416b726216615d08eacaf19762c3fc48b05f6ce1de9d3c85cc2ad52e9926de451212691ed9482b985ee95e38588a9a3ebe6ed05611947dc0c4e48dd932eb9797511f73d2b7a2abe398d521e449c806dd90f39eda783b88794d65131dfa23772b3564ff893203af123d30e377250a3170887d26c765dec0a648778a03d6717b5d43397b93097a5ebd238bc9bacca41b3259caa62827338fdb229e89931c4e2f54f8e77393a7dccd8936013c91a5855106eac3738a2a4d6135ed93b6c6ba0efe9266deda7fdd5f3c9db3601b9109d0610afc206a18b572294eb586633d8cca17de0140f9f83a9e6e880d76a12dc10cfaf49c8f9ad1449cde05522ee7f6ee57863d6c83fbfb1377b601e3fc29d7c8228fd5de04b05d28e6b852d134b492eb6f24c29a0905b6146e74ad060590d84ce964eba42265f32d52357c47a1f8b5e6fa7f62276092f78af3424148d23f7af0055bffd65864f98b3e1cc66b8b940e80dc68a3c7bf027a4fd7d36392c7f6f46c6ad000a588f0cc87734c2479dac75a87305cd9d7713099663d20ecb63210e1ef1efd5ac4e1e806a0ee4992af46fe49a991fd5b08f989185e3cfe35ce112d3dd2b182329d26286761b031d6b4b0f2041475fcf760e6daad7e068a5faf6f039b47098faf6bbe12416116d107ae9068e9ce58550b7c16050da7d9348bab5af7d56675b0f4bbf3556b0ba90e42d736c3949bc0fb08710be323b80ffe329267838a07a876c63a5be5ba059e02717f4fe5c8a3d2f123a3606f0290aec5a8d4b5c475ebcb6bc780d76f81e91a03cc1cd629782f52704ff26d31afcb3331c423282bc89db2cf113882db1be8d580) (
  cat 6144 (nat_lit 0xf31f5ede762109a7a8e1548f1f90cb6097b0e913d5fe827452db333b735d810369b2500e3ff47926428481e69c76dfbc9fe19c228efdb2692ffec1032213a4635c039ff8352fd0293f6cd45ee1717fa3647950a4ba6d357b4246b6a45cab89224f72352c2429475c5eb6ab08b9f54fe6388e2422b1147919ff5e6b4fd8652c3413dd8b38c0e70dc7ef653f228b982a0ed08b7744c39df1d4ca76d769d15eb289132a6a16338fc78485dbfb507138ae4846a975020ab76abcac6ba81648274307f0e2e22e26abc9b32daa2f6192ff90ecf4bb2e82a988fb8b8d0df3d3aec974c885ac639b960e031c72d992ad2c17f6a4ffaa8d36aa7566b74c0537332fb6b5ec88628e4d0f644a66912bd599a9938e33ed0189c41eabe0fd4472b734bd093a0e8d97d03c5300ff9d8eda55478d8ae1d03af3ad2dfa91af197d48763fca9a18c28357080c1bde2e7d78a0f56b7f31589c8b1a8a3097b7425b5032cd9f41df4e433e51176cfa4ed95659b1ac93e3d82832e87665912c89acc91745a32fad045d426cfaa005cee35158bd15f8aeaaafd9e78a5e14b58ae4ddeaf872bdc50c81d559580aa85cb6a301dabe495a45839c6aecd97a136e9fca3edf03f1453606cfd07e4df5c45c080e371a24d09596a2f518e97694534ae7087e1b1e9adf86c299945b1fd0ce99545639e2bbc6f80b17cb31564f4353511781f38816d9dffb62f25ee93460681609f01869171b53b3b10195840ba0d2316eb9f93e9f62fe792e8a5aca86ce79f606aab06db4eff7a7e5d03b1e9df218e69286ac013d328d60092a01e983143898acd3f5e53dafecbde7603e2011c8023e8a71904b57567fb4f9f4bcd40c2490677dcf7dfc6ba08ff90c3ae07ec490d0fc3409f848d1f59897eb61ced242178c8c7f491bb16d3f02fa9fc535a48a4b3916d2b62bb94c1f426db42e7a2522524356e62ad4bd64f4ccfe28ce2ba3af00da10e4ffc4eaee348f0122d9699d1589f752d4664ccf238b877bc75c26d9ab332b0c85c9732607bf3873b5bff0227290bf2ca62d1155a05b49a0f9862702742c5957f2e6281ee60dec8717159c) (
  cat 6144 (nat_lit 0xe6ce55cf9cf79fb80bbf6b007a8c62d718c18e310a5c631320d40a310810a711376d507a15ff4369db54255ef3f1c33a09955c4d7db0a0c9df225dd07f400753c096635d2594c791fa52e153285cdfa2565ee222c8f7b4c878c7ec6b55942b2ea529456ab1715a0f5e6c653d3983145c582a9e5ecf6d4f3363281a5f8c97919e109f70b8ffe08746f77e70d8986948660e67564239f4331245d0f0326a6c6f372d909ff860a4c2e5a978b98fc8bc9cf9f20e9f4d1719c189d366e415875370bcf9e1d446f7a6d5b3a1ca5cf5c965b3f4a2b0830f5624fbaf8a3c950e4062965a33fb860c00b0be27883683a40b725393cd37a2f43aff9d1b689f4635e28d48438f61f04df2dcd4c08f69760fb0879a8bd49ee22cb9ee716b8da2d39951ef62821ec51f39c3ae0c835b112a9a330474e492e9ed557098ebef29b6050623dd2b352e2cf995065264c916bedaf3c924e5976db76f0db2ad4cac133965bb0ad1916e14649f058e243d7baf2158d9fc90451e85ad68722ca5ca7d77e84d4e3318508b9fd4f64825f3792f4e5dc8ca7062f3851d1d65e069a67d5dc36e7757eec551106a8efc47f3535e983a24cf299261228721c8bea92a70fd6757521d0d20f028bd33a2cc888ff112515fa2ca6a378008de56cd7b768763b3ff234076bd6e81aa65e2275cc262abb2318aefed63462d3c73bb0b88b87d599a1de863a9ce156d4ed500cf7fbcce22a049e95426b4fdc55f9051846a4bc31ad2f2e10980533b3b6c2d5fd2d51c51409f4cfbf7d9caf8a98559422bf69e75cd9cab98f8dd07919783d02a19905c5bc2baf711618e0ae19855cc3c98c2bf1156c14c28caadb8c67a6f51cf886b52abb8d54539e856fc693516b9ee9e2b8a05857183bd84dced13c5e057c81200de9c1b6d93e5b5fbdaf89424ad8270026521cbc37edd7e175b7da4cda6814940012f22e913eee4d51631c4fdfb13e189b2e8705cf25664939ba71e8b31416dd1c704f6fdc1e8ff6499fca53feff5b105d827048e71d0ff80ce00b6bfa03ed9c3f7941813d3960a747690438a421fe9b4ae357f45d0bf6936b01c749954) (
  cat 6144 (nat_lit 0xd2ae0c6bbac46c81631c26c9003771cbfdf4c7bf5b3ad041b8ff568080678c0a67017db7c5d6acc3d19d19f5d1ac4c1ddd2f2fe3a6e98ba44b082c489f3399c3015c19d0fb1a72db665cc89c727171b65943f471f40c6e626c50277fe565a4b5966cf2e8bcd4a6a8386a1cb3c83cb86f9c968e96424f302e60c0ad1a8f25b42a3db9df985f26884b87d8c6322af40d146a752bcfb93f3185e5fd7cb02e2d45958c86fcb24d20c7ec2b57632e231dace8277e72285794bfa4d34d433d8c69be1383a0ca573b8d1a1bab15f4d022dfec855f5a833fa37e6f471cd84f41405e32833d7d343a8a89f55088faa93157531b0e90bb773498b36c6743221e061e1366d08d7af16cd92e5608b2769f82543473aa8d5e5e66f4df76d8968a12121a592cc419aa04fd8d3e9aeb761bc09aca635ec90da7abf7acaee4875389b455e3a6d49a0e300b4e18adb2dec4ffc6f56c7485117f340a0fc83a020e4248e1b7ec73feee9b627671631d836a75b93c4911945db08c32b99baafb2172897ba837acebb0817257ed1f0cd981ae9d6fcf24b11159f8e676104f2b3ea5ecb98e0a759a0dda55d0659f2ad6c279e63d188dc77dc0ae181292379768132a6c0535cbb535426a2ee103f8b4f6cade81c9947f242f86c559bbbfdd27448d25d81a05ffc274b103ed20a69ac54f218a5ee0173cd6087984d0f34c21dee9c32cf1835bf30ea7471dce943bfd18743e70c6d71c4f59d0c61a9d20ceae25c96b37679e78e27a0672a33fc809fb6c194bd2457eb71c3053aa2555866958e34e487d48f339feaeca4f314f4954b2ee3074a349c56ecf6b2e4cab4073a2e341a49ec86385bd7d3dc2331d69dfc4a576d6e9ab2ce4f00929a6111bfd147b47929237c4421631337a6d2917f860833c220531b9d0dd9b638cf97827838cb0ebedf15dbe10481ef80fbbf598ec5f7c49a8a44d03ca52d66eb63af25129625b598b181faf00d4ea0ea1f918af8ed6a4a7c623163aa35af69099d3bf87364c31340d2ca5501d27f38d292ac0e71fc776670c0b04b98e1c1f76fe9c9b976b14c64b96a66db9defdcf1bf31a3bf62d) (
  cat 6144 (nat_lit 0x765be5efcfc8ba3283ca68d5a31f243e1a110912c4dd784cf57ae73b6eb9990384042cd332df2de4d01f7a663ca39ae075542239268a6b3c797fa9e5626acb54d397d68e1b9535f69cc8a226cdc53844c34cb6ef56db4b34e279357390afbd313765c4104efbe30ddcb1306599430d2510a91c144f7fceea88ed41df4c579ab0477723ce6a51bc9c017bbd0ce77210cdad799342ab7634b269624cfa9548b528137a5c7d6b46ba63d1e91df33a78c9320de8923683be0bb78794813d03c2a78a60a7845720f9772df11764c9c1836e39ee9fc04231749e17dafb6149ca21b64f8af8c9fb2354e4d8bbf2a78632cb09ddea20192e635d57e1d512ddc5cc107ed7df0691d37611602c045d4dc4997d438b5cca888febacc2a3a57cf88a6eb6fe305944ae6c261c44770cf67f5f2821612abecb700835b6efa41029317bf077ea3379186733a5221866f75227fb2b01eb6c73764a6120aab3204a0edaca4fece42e18aefeee660d564b353aa63e94e0d86bf6d589f8fd862a2fa6146450b543e6805ddeba0f02fe348f7787d2c43a44334b972e5a69685c1ac0d8d5a1f43b43e01684c2ec0d95f8530af67a25e0d44b50ec9fa3e52f47ba7c0be4fc1fe93e9aebda5b42c783ecde8287307c59cfa51abdabf20e98c123d31dd084c22c536930687ca642fafd0011b338df95b0a841dd6a7fdb46a8aa12a394e1c1caa32f6ee3c8f03bad319eb9a9ad5cf893d602f823179ee8babb359efdc41f02c292f99483066213d6fc26278f91de7c67430db22a665b2c190f07e31bf84b95805fd2bbfb3c6592b91cc7ed2e1825395c353212385959ef407b4623fa47f4524073a75e0e60c662b7415a4654a9b1cdba8b1d3fc84887d59d3090297bce4a267367732f1756ad7c6bcdc6872912145749fb19d1afa8d737880901e9a894d9cfe5d52a82951148173575ed39c19d9bdd4d8f659e68230410278badcc014398a3a3344d4a489a85d0c1d7b5e3ff7a037aef3efdee0cf9189bf631376fbce4ee6f0ce60b511bbbecc235a9a935fc140e53cbbd8c26b7f34e9bdb1980f0029ca6e2c00b352c83b8df) (
  cat 6144 (nat_lit 0xd759638cca1f6e45536a32fe471b510d322edbdf5b6a7441b8262f04dd12ea8acb407bc49f170ef678be646cc321239668493132de68758c80cb7b848cd32169e7041e4c1f94cd1e2c9b36535ebc367ef965cbd28b76e51763e42df5dfb2b802336d46b271dfeb8942bca4aa206e7b43ac012ca77076d576c27e624c00a9fab95bfdc477648511f3f80e227682f59ef03aae0449c6eec43e97328666b08d9b3de10cfa22da3b9301f86134c62e71d5fa4e12ce78980d7256159ad067cdbce746a28dc8e695ef9073c3595ef0c73f12c232d966e34f460e014f30ef6b23a3c7911ef6ff022a6309388b1dcd509a60d5dfa08855b80f3dffb48dd0eb8e3e6132e19ac82aa7a658d01ec765eb859fdd41c71effa0f2e95fc1854208a18a3d0a5d8b6bc678153aa6f72f99c70d94c0de12f6d7b94cb5d37559b80e486ac8759e5164e41f8e09246b49b8e5bca2fc74c7d8d19f70c33363921ec705dd8f18af0c7887da720fa0e01e61c2bacb9159c721f10e4de9829dc00ee0395f5c70ce7135138cdfecedddc16f35d95d8f48e6e265c6d3e65222d8257c6a0a186b16c6596b908a27cac3eacb1bbfc2f4ccc7f441394d18300fc4dece3a2f30dde034c095aeba27a78de1fef4190f895e85e0c9e0da6596ab53700a53032e97c136a35fe7e2963ea7a1c2a0b519ab548f8cda78088ff71e3819508b903ddc57a7e1def935677fca2fa87882730eca3986c3ba90e060e3331798006a270ad8d727045f89efd7aa71d39c18b8e07d2815cf1858c5af8b2b55f5bd78736728f8dd02661f70937c24ff4d40eabfef00c52f495571ec4a0903dc5bc0928b384edff3c41ad9079705f53d6b80b33aa17e5f529c6ec5f95d8b92aa97e5d72ccfea13816aa71ad50605a88ccf543996a0b02d44ec5aa8102cb0f3640f5bc02b365bff463ad5f81f665e5a955a9217a45c59867bf5667a51745d0ce3d40a4796b785537ff2693c5b80e5add83accee0b082a37624c76922037d5f0a9619cd7785842f51d2a53d0d28c0a3cf75de25c49396a2d9d2b60047e752bbe44d8b3749e60c7771de9a26e512155f12c) (
  cat 6144 (nat_lit 0xb128f972699246b7e19b77eb1eded6be30afe943a8b850e87a54f884862fbe66bae73eca1a2b8b940ef1efe0810a6a316a40ef72b4b54de3d769302f7457ea94f806e3b320ccde321c3b2d7c5da08f6cb23f7d184dd78323a07a1d29915140016eec9753ede778ac20b6e3fd31774ba6a58070d47b1efefbf256b555a242e3d873284455823016dcdf1e4576ef7d81576976e3538b111d0d7cc4a82feec9eac04ae72c662f6d2ba54f300305540891294352a65f36e28055e9706a09cedc1ead45dc81b45dcb53f2b7e6226e541f246a7d6b8b448fd4d71f63bb3614db24b0157d8af2446d784a2c5c827651fba09d530ea4b9cdf4a9d9639d9188991d74db84bca658faca3ae3f83466326fcf749b8e6ab71a8a29a564f28e08e63431ccb82398f25739e40f70c5158f8f9108f7f300b53b5bbe11a1d27da60fac0c7f80c4a0d9ee583d224dd1d39d11b8397b7f851fb94edcc1d3bdde4b8e472cb2e29011e0e9acc7432ce475a45213dec43e2cbef07455f103de0e425c944120a2f4adf6cf9614a6420ab9364ff93da3a8c3172f6fb2d19ba4e01a19310effd9aef946a815fcd21ce0751bae3344789fd1d7582cf6d624da4e8d5e231a71011a88a32ba9afea2cba0dfa3ae143a0b26a9cbf424fd7867f2eefd911079053c4d326d6890354807c3e8ebf0d3a8fcfdb6a22d827c502056e6d157794e3cc4faf4d3e002bc7a2ffdbe6820d23157cbcf3eb858020875ee939d80a68126fe9b77ab20c716e08eacc3291997b2b32cf4661d8855d33db9be13124ce26798dceb318a92e7192dce109918ec877f7c54ce77ff2bad4a4dad7d42c39451600046b21ad9bd79d797241949b9e94d6022b3c5225f35755a856f320dca18ed67eed8e0c583265cfab52782981d07fe387ddba17e1065615eb90a5daecd487ef00d6b8ce368ebaa060768613bea2536290fa089e1e80a31a8d4b1b2f5aaffc51e769c7a208b388c140544932cf7ac42af3734d5f9b67c3fce2b7ef1d5616cb039260e0dbe7914afd4e16692b3bbf94ecd825f4cebb3017598c218228ccf35653407f5323da92cca93a611d) (
  cat 6144 (nat_lit 0xd8fc5a88a110528c2735cba6b060470cbe96ed8c5a3287279e69928ebdc6ec8d5742a39268b206163d655b971982e19eba3d550bcc9f5aceb479861dc3e9ed79cdc6d474508eaebccd3010bda655949158180dd7de88a8a9d867ff802cd5fcb20e978c84f28dcefb86a796a69c2a01a0727f091f684e52914952655142d53e559da0e6c1d7bdaf7fc67858b1024f5491e4b8cf8b4df9ab10c1f9b820b595ba8836cf05ed7640a9d97c5c85be74d4b8a6dd16296ed7edcfb9ebae53f316afee395ecd52ba9ab539351d448133a526771a0aeab409d52802aa5007708091bc16675f545bf4385cbac7e70815193dfa9a1d14770648fe1e4d40c7deaf5610394d1b8f89e32a20b2807cb77512f96d6b4feae26e924aa2b8f363a868d3796ccf0118cd236de57638c9427248fd964b436349bf8d006c6cf5634e354dc714fe5d5a2a3826d3f3d3919f3a5c47b86064942afa06484ffa6c588656593094fcfe97bf633447a9f9e3152c5c02cb0005cb19a7836f18e02b1ad7a89a5687f5d6ff8df100325a768f32ca437ba66c7a9feb3b8087974cfa4413cac27fc84400dc7a331c269597fbd272716bd1a9634a1a77f89975c7da28a8c8cc3b0252fbd1a943acca3c851313bfbfd07da58bc0079a86147e3c38a4f855cdf8a3f3e1d661c7afcfa75e8e9f51430abad654552420aa78d15490aba12767529a7194b9abf4d162cb7168cc5a2a4c590c33c4b1a49856d2325fee975ce69edb30ec08cf1cc79dac2d2d6a61abbd1418203498ad8153ad4fdca8f865d14f66bf7f2893f5e5818394a83cd5c90277d9d702b7a32305cb5d6f49496178c9c994ff40bf2b4e262f197d094e636a62b541748f0b3c7e5b47c65163c3ab9a7123dd19f4fceaf99fa422999fd48411c2374862e2e3c52ef7a433155ed95701c406c93baaabc3a803e1b1d8cd7b0faa8fc2d708a93065f7a7c9ef9138155e075aff55e3248606aa8f89ce8346714076b4ec3ed2baf02f430885242fb7f2cae578f6b687fa5c6239759824067b0f5be7ab625044920c930c09c75a121ea4449de84a76c186d5e3adcb28e17a79b274) (
  cat 6144 (nat_lit 0xbf0d66c5f2492a49c402e0efd81a58b6b1a7ca32eae489777e84fce0d27ac688c9ff310a3d6d39c6fa410e6101c179ee331af9d138478685d6f6004ddf3973e1f5b07b8d2ac814f852ff58e75ddb5308012adeab09342ddbdea02add2ad108234edb6d2d7a355b287f0ce893dd9027b3205ff606bae6013ddd13f9302cef8cc47f9b09fc223b38c537f8804dc990dbf22135723af372dab25effd5e61b0094815b9079008dab62a34edb61c42d46747f76df501385bba49530a9e7de017020b99bb1def5a56350b1b375a4c297d1670f8ec7926302462fe703ab12c70dccdc76a792347fce06032faeea006b39e96ae49c1097557dbe3e9ccd045157df154205b59d67fe60aa2c727e00abf3c4ea85cfc498eaf1e41287dddf63da43334b302af4991ede3c84365f51c45850436f0669546e3182ef8633f150375fe9eca8ce442bea49c09ec5d3ee744a2fa2ca003dd8ceacd6c258bfc76138e878224f44324292f28eff46277b375b1cf60b634554fecbfb726fa98fce26423522000da165524f3e7fa4727f5af0fec563ff46d3faf50ff50f5fe914980a50b093a1410b13c050ad04ad0e416abe02dc64d8c7bd9a51cc7607821ca2948e03d4a7e28f17784e1dc8f17d06d6e1bd7637d43d93ec1c61a7338f7eefb9d0430fc26d4021949c375cd1e1faeb5b00932b3f052ca3705cc59386d37fcd41bd0e18e42ef12ac93dac60bf837013ff570818e11f0c1cef6b203c47a03c7ff20c147bf3ac727835884b593d6c2e2d23ee9ececa5bf40d11fe83313177e394187d11697f35851be0e409dcda8fc93c49f78220a96d356775808233b9b537a04c07ffaa373a8651a13376bbdb88951adf61e850a189eaf50dbdb8089a9b947744624ad3701eb64757b02458089f833fcafc7780ba5e03a623e16efe5dbf0153c08c6f531bd7155521a9a40b02789086e8296130c301209d24092bfd05defb378db6bc7de4f6f7f135ff836eff30e316ba2efad927109ada0aaf0b3f339d08cda3aae152498e660a9375cdcc0cc32363e9ad74e7da2cb4541326f118bc2bfaf74de890e650befa3ffdc719) (
  nat_lit 0x3cc7db575d0bcc574c3cc5c8d281684f547851139038848830b5b7a8d3c13b37357e11b98f97baef5c5f35a60713b9c7e1b481dc91561db5abe57226a745d0a3b1f82ae03d52fc655d5aa190aa3d3992aee12c8278e8ee68e338383ce6aeb0b64104f9f0d87b46ce3cd8271c6b9d1f1c23459caebaeb2c3c8cfca46a9dd1c575ce1b1ddb2729c137f640821f763acd3f1330e4f19736510e4731a68869f977840b21e600519230da6b938b1b796b57f75ea9719221aeefda5284d055464049cbed4a419a7ddcf6e62e7a6072317a130aef173b53f4c149f729ed4b314d3bf199d02f58831b0485895fb645798b569dd649fa11f9e623f36d4567c0aeefa11f9f06bb2e653ef38315f702078e270bdc401f98590f713414e044cec48a58364625e60ce51ebe806186e72ad55d3b7baacaa4dc6f16f90f70a0bbdf39087a9578e2ca166ba6392d21a199f66c26d0abf4be954561cbeb0459e2b2cc576a0950db2e570741a8fbbe2c84f4e809540364e69979a0cf44f470f4b3dcc156cb47edd7af167aed6a3e6072173e96992079406d1a36f44acb545eeef0f0809bb69d2529e0d)))))))))))))))))))))))))))))))))
/-- For each block: 8 * table + 4 * (read by columns) + 2 * (complemented) + (diagonal lowered). -/
noncomputable def desc : Nat := nat_lit 0x5002003801d000000c02c017004002803a01c001800002e016008004400000300d006c014008008804000600000d806801000a0010004028015005002003801d000800802a014004002803a01c00c006401000a008004400000300c80600140080088040006000
/-- The border columns, the border rows and the corner. -/
noncomputable def cols : Nat := nat_lit 0x22114488
noncomputable def rows : Nat := nat_lit 0xf3fccf3f
noncomputable def corner : Nat := nat_lit 0x6c5f

/-- The packed description of the array. -/
noncomputable def cert : Blk :=
  { w := 13, n := 321, h := 4, b := 4, tabs := cat 103041 (circ 321 row0) (cat 103041 (circ 321 row1) tab2),
    desc := desc, cols := cols, rows := rows, corner := corner }

/-- The checker accepts the description (evaluated in the kernel). -/
theorem accepted : cert.checkBlockVM = true := by decide +kernel

/-- M4. The array is a Hadamard matrix of order 2572. -/
theorem hadamard : Hadamard 2572 cert.ent := cert.checkBlockVM_sound accepted

/-- A Hadamard matrix of order 2572 exists. -/
theorem hadamard_exists : ∃ H : Nat → Nat → Nat, Hadamard 2572 H := ⟨cert.ent, hadamard⟩

/-- M1. As signs in any commutative ring, two different rows are orthogonal. -/
theorem orthogonal {α : Type} (R : Core.Algebra.CRing α) (i j : Nat) (hi : i < 2572) (hj : j < 2572)
    (hne : i ≠ j) :
    sumR R 2572 (fun k => R.mul (sgn R (cert.ent i k)) (sgn R (cert.ent j k))) = R.zero :=
  gram_zero R 2572 cert.ent hadamard i j hi hj hne

/-- M1. Every row has square norm the order. -/
theorem norm {α : Type} (R : Core.Algebra.CRing α) (i : Nat) (hi : i < 2572) :
    sumR R 2572 (fun k => R.mul (sgn R (cert.ent i k)) (sgn R (cert.ent i k))) = ofN R 2572 :=
  gram_diag R 2572 cert.ent hadamard i hi

/-- M6/M7. Every run of the two word kernels over words that hold the bits of the array
    accepts: all pairs of different rows. -/
theorem words_accept (Hw : Nat → Nat → UInt64)
    (hw : ∀ i j, i < 2572 → j < 2572 → (Hw i j).toNat = cert.ent i j) (i j : Nat) (hi : i < 2572)
    (hj : j < 2572) (hne : i ≠ j) : halfWord (agreeAcc (Hw i) (Hw j) 2572) 2572 = 1 :=
  cert.words_accept accepted 2572 rfl (by decide) Hw hw i j hi hj hne

end Hadamard2572
