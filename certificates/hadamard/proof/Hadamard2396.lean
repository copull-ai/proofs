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

theorem mod_add_l (a b m : Nat) (hm : 0 < m) : ((a % m) + b) % m = (a + b) % m := by
  have e : a + b = m * (a / m) + (a % m + b) := by
    rw [← Nat.add_assoc, division a m hm]
  rw [e, add_mul_mod m _ _ hm]

theorem quot_quot (n a c : Nat) (ha : 0 < a) (hc : 0 < c) : n / a / c = n / (a * c) := by
  have e := Nat.add_lt_add_left (rem_lt n a ha) (a * (n / a % c))
  rw [← Nat.mul_succ] at e
  exact (components n (a * c) (n / a / c) (a * (n / a % c) + n % a) (Nat.mul_pos ha hc)
    (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left a (rem_lt _ c hc)))
    (by rw [mulA, ← Nat.add_assoc, ← Nat.mul_add, division _ _ hc, division _ _ ha])).1.symm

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

/-- `len` copies of `c`. -/
def constL (c : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => c :: constL c len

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

theorem coef_constL_le (c : Nat) : ∀ len m, coefL (constL c len) m ≤ c := by
  intro len
  induction len with
  | zero => intro m; exact Nat.zero_le c
  | succ len ih =>
    intro m
    cases m with
    | zero => exact Nat.le_refl c
    | succ m => exact ih m

theorem coef_constL (c : Nat) : ∀ len m, m < len → coefL (constL c len) m = c := by
  intro len
  induction len with
  | zero => intro m h; exact absurd h (Nat.not_lt_of_le (Nat.zero_le m))
  | succ len ih =>
    intro m h
    cases m with
    | zero => rfl
    | succ m => exact ih m (Nat.lt_of_succ_lt_succ h)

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

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun i => f i + g i) + (f n + g n) = (sumTo n f + f n) + (sumTo n g + g n)
    rw [sumTo_add f g n]
    exact add4 _ _ _ _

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

/-! ## 3. Digits: one evaluation decides every coefficient -/

/-- The `len` low digits of `n` in radix `X`, lowest first. -/
def digitsL (X : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, n => n % X :: digitsL X len (n / X)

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

theorem both_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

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

theorem shr_eq (n : Nat) : ∀ k, n >>> k = n / 2 ^ k
  | 0 => (div_one_w n).symm
  | k + 1 => (Nat.shiftRight_succ n k).trans ((congrArg (· / 2) (shr_eq n k)).trans
      (quot_quot n (2 ^ k) 2 (pow_pos_w 2 (by decide) k) (by decide)))

theorem add_sub_left : ∀ a b : Nat, a + b - a = b
  | 0, b => congrArg (· - 0) (Nat.zero_add b)
  | a + 1, b => (congrArg (· - (a + 1)) (Nat.add_right_comm a 1 b)).trans
      ((Nat.succ_sub_succ_eq_sub (a + b) a).trans (add_sub_left a b))

theorem pow_mul_w (b a : Nat) : ∀ c, (b ^ a) ^ c = b ^ (a * c)
  | 0 => rfl
  | c + 1 => (congrArg (· * b ^ a) (pow_mul_w b a c)).trans (pow_add_w b (a * c) a)

theorem shr_pow (w a n : Nat) : n >>> (w * a) = n / (2 ^ w) ^ a :=
  (shr_eq n (w * a)).trans (congrArg (n / ·) (pow_mul_w 2 w a).symm)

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

/-- M3. A sum over one period of a periodic function does not depend on the starting point. -/
theorem sumTo_period (v : Nat) (F : Nat → Nat) (hF : ∀ k, F (k + v) = F k) :
    ∀ c, sumTo v (fun h => F (h + c)) = sumTo v F
  | 0 => sumTo_congr v (fun _ _ => rfl)
  | c + 1 => by
    have e1 : sumTo (v + 1) (fun h => F (h + c)) = F (0 + c) + sumTo v (fun j => F (j + 1 + c)) :=
      sumTo_shift (fun h => F (h + c)) v
    have e2 : sumTo (v + 1) (fun h => F (h + c)) = sumTo v (fun h => F (h + c)) + F (v + c) := rfl
    rw [Nat.zero_add] at e1
    have e3 : F (v + c) = F c := by
      rw [Nat.add_comm v c]
      exact hF c
    have e4 : sumTo v (fun j => F (j + 1 + c)) = sumTo v (fun h => F (h + c)) :=
      cancelL (F c) (e1.symm.trans (e2.trans (by rw [e3, Nat.add_comm])))
    exact (sumTo_congr v (fun j _ => congrArg F (Nat.add_right_comm j 1 c).symm)).trans
      (e4.trans (sumTo_period v F hF c))

theorem add_mod_self (a v : Nat) (hv : 0 < v) : (a + v) % v = a % v := by
  have t := add_mul_mod v 1 a hv
  rw [Nat.mul_one, Nat.add_comm] at t
  exact t

theorem sum_mod_shift (v : Nat) (hv : 0 < v) (K : Nat → Nat) (c : Nat) :
    sumTo v (fun h => K ((h + c) % v)) = sumTo v K :=
  (sumTo_period v (fun k => K (k % v)) (fun k => congrArg K (add_mod_self k v hv)) c).trans
    (sumTo_congr v (fun _ hh => congrArg K (modSmall hh)))

/-- Reindexing by the first of two shifted positions. -/
theorem sum_shift_fst (n : Nat) (hn : 0 < n) (G : Nat → Nat → Nat) (a b t : Nat)
    (h : ∀ x, (x + a + t) % n = (x + b) % n) :
    sumTo n (fun x => G ((x + a) % n) ((x + b) % n)) = sumTo n (fun u => G u ((u + t) % n)) :=
  (sumTo_congr n (fun x _ => by
    show G ((x + a) % n) ((x + b) % n) = G ((x + a) % n) (((x + a) % n + t) % n)
    rw [mod_add_l (x + a) t n hn, h x])).trans
    (sum_mod_shift n hn (fun u => G u ((u + t) % n)) a)

/-- Reindexing by the second of two shifted positions. -/
theorem sum_shift_snd (n : Nat) (hn : 0 < n) (G : Nat → Nat → Nat) (a b t : Nat)
    (h : ∀ x, (x + b + t) % n = (x + a) % n) :
    sumTo n (fun x => G ((x + a) % n) ((x + b) % n)) = sumTo n (fun u => G ((u + t) % n) u) :=
  (sumTo_congr n (fun x _ => by
    show G ((x + a) % n) ((x + b) % n) = G (((x + b) % n + t) % n) ((x + b) % n)
    rw [mod_add_l (x + b) t n hn, h x])).trans
    (sum_mod_shift n hn (fun u => G ((u + t) % n) u) b)

theorem shuffle (n x a g r : Nat) (h : a + g = n) : x + a + (g + r) = x + r + n := by
  rw [Nat.add_assoc x a (g + r), ← Nat.add_assoc a g r, h, Nat.add_comm n r, ← Nat.add_assoc]

/-- Position read in a block sequence: `h - g` in a circulant block, `h + g` in a
    back-circulant one, modulo the block length. -/
def devIdx (n : Nat) (cls : Bool) (g h : Nat) : Nat :=
  match cls with
  | true => (h + (n - g)) % n
  | false => (h + g) % n

/-- M3. Two circulant blocks: the row product is a correlation at the difference of the rows. -/
theorem dev_tt (n : Nat) (hn : 0 < n) (G : Nat → Nat → Nat) (g g' : Nat) (hg : g ≤ n) :
    sumTo n (fun h => G (devIdx n true g h) (devIdx n true g' h)) =
      sumTo n (fun u => G u ((u + (g + (n - g'))) % n)) :=
  sum_shift_fst n hn G (n - g) (n - g') (g + (n - g')) (fun x => by
    rw [shuffle n x (n - g) g (n - g') (putBack hg)]
    exact add_mod_self _ n hn)

/-- Two back-circulant blocks: again a correlation at the difference of the rows. -/
theorem dev_ff (n : Nat) (hn : 0 < n) (G : Nat → Nat → Nat) (g g' : Nat) (hg' : g' ≤ n) :
    sumTo n (fun h => G (devIdx n false g h) (devIdx n false g' h)) =
      sumTo n (fun u => G ((u + (g + (n - g'))) % n) u) :=
  sum_shift_snd n hn G g g' (g + (n - g')) (fun x => by
    rw [Nat.add_comm g (n - g'), shuffle n x g' (n - g') g ((Nat.add_comm _ _).trans (putBack hg'))]
    exact add_mod_self _ n hn)

/-- A circulant and a back-circulant block: a correlation at the sum of the rows. -/
theorem dev_tf (n : Nat) (hn : 0 < n) (G : Nat → Nat → Nat) (g g' : Nat) (hg : g ≤ n) :
    sumTo n (fun h => G (devIdx n true g h) (devIdx n false g' h)) =
      sumTo n (fun u => G u ((u + (g + g')) % n)) :=
  sum_shift_fst n hn G (n - g) g' (g + g') (fun x => by
    rw [shuffle n x (n - g) g g' (putBack hg)]
    exact add_mod_self _ n hn)

theorem dev_ft (n : Nat) (hn : 0 < n) (G : Nat → Nat → Nat) (g g' : Nat) (hg' : g' ≤ n) :
    sumTo n (fun h => G (devIdx n false g h) (devIdx n true g' h)) =
      sumTo n (fun u => G ((u + (g + g')) % n) u) :=
  sum_shift_snd n hn G g (n - g') (g + g') (fun x => by
    rw [Nat.add_comm g g', shuffle n x (n - g') g' g (putBack hg')]
    exact add_mod_self _ n hn)

/-! ## 2. Tables and the correlation coefficient of a product -/

/-- `[f k, f (k + 1), ..., f (k + len - 1)]`. -/
def tab (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, len + 1 => f k :: tab f (k + 1) len

theorem tab_length (f : Nat → Nat) : ∀ len k, (tab f k len).length = len
  | 0, _ => rfl
  | len + 1, k => congrArg (· + 1) (tab_length f len (k + 1))

theorem coef_tab (f : Nat → Nat) : ∀ len k i, i < len → coefL (tab f k len) i = f (k + i)
  | 0, _, i, h => absurd h (Nat.not_lt_of_le (Nat.zero_le i))
  | len + 1, k, i, h => by
    cases i with
    | zero => rfl
    | succ i =>
      show coefL (tab f (k + 1) len) i = f (k + (i + 1))
      rw [coef_tab f len (k + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm k 1 i]
      rfl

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

/-- M3. Against a list twice repeated in reverse, the product coefficient at `n + k` is the
    periodic correlation at lag `τ = n - 1 - k`: no index wraps and no two lags meet. -/
theorem corr_coef (n : Nat) (A : List Nat) (hA : A.length = n) (g : Nat → Nat) (τ k : Nat)
    (hk : τ + (k + 1) = n) :
    cauchy (coefL A) (coefL (tabRev (fun j => g (j % n)) (n + n))) (n + k) =
      sumTo n (fun i => coefL A i * g ((i + τ) % n)) := by
  show sumTo (n + (k + 1)) (fun i => coefL A i *
    coefL (tabRev (fun j => g (j % n)) (n + n)) (n + k - i)) = _
  rw [sumTo_append]
  have z : sumTo (k + 1) (fun i => coefL A (n + i) *
      coefL (tabRev (fun j => g (j % n)) (n + n)) (n + k - (n + i))) = 0 :=
    (sumTo_congr (k + 1) (fun i _ => by
      rw [coef_beyond A (n + i) (Nat.le_trans (Nat.le_of_eq hA) (Nat.le_add_right n i)),
        Nat.zero_mul])).trans (sumTo_zero (k + 1))
  rw [z, Nat.add_zero]
  exact sumTo_congr n (fun i hi => by
    have hle : i ≤ n + k := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_add_right n k)
    have e : i + τ + (n + k - i) + 1 = n + n := by
      rw [Nat.add_right_comm i τ, Nat.add_comm i, putBack hle, Nat.add_right_comm (n + k) τ 1,
        Nat.add_assoc n k, Nat.add_assoc n, Nat.add_comm (k + 1) τ, hk]
    rw [coef_tabRev (fun j => g (j % n)) (n + n) (n + k - i) (i + τ) e])

theorem eval_tabRev_double (X n : Nat) (hn : 0 < n) (g : Nat → Nat) :
    evalRadix X (tabRev (fun j => g (j % n)) (n + n)) =
      evalRadix X (tabRev g n) + X ^ n * evalRadix X (tabRev g n) := by
  have e1 : tabRev (fun j => (fun j => g (j % n)) (j + n)) n = tabRev g n :=
    tabRev_congr n (fun j hj => by
      show g ((j + n) % n) = g j
      rw [add_mod_self j n hn, modSmall hj])
  have e2 : tabRev (fun j => g (j % n)) n = tabRev g n :=
    tabRev_congr n (fun j hj => by
      show g (j % n) = g j
      rw [modSmall hj])
  rw [tabRev_add (fun j => g (j % n)) n n, e1, e2, evalRadix_append, tabRev_length]

/-! ## 3. Digits of an evaluation, and sums of lists -/

/-- M3. When every coefficient is below the radix, each digit of the evaluation is the
    coefficient at that place. -/
theorem digit_of_eval (Y : Nat) (hY : 0 < Y) : ∀ (l : List Nat) (k : Nat),
    (∀ j, coefL l j < Y) → evalRadix Y l / Y ^ k % Y = coefL l k
  | [], k, _ => by
    show 0 / Y ^ k % Y = 0
    have z : 0 / Y ^ k = 0 :=
      (components 0 (Y ^ k) 0 0 (pow_pos_w Y hY k) (pow_pos_w Y hY k) rfl).1
    rw [z]
    exact modSmall hY
  | x :: xs, k, h => by
    have c0 := components (x + Y * evalRadix Y xs) Y (evalRadix Y xs) x hY (h 0) (Nat.add_comm _ _)
    cases k with
    | zero =>
      show (x + Y * evalRadix Y xs) / 1 % Y = x
      rw [div_one_w]
      exact c0.2
    | succ k =>
      show (x + Y * evalRadix Y xs) / Y ^ (k + 1) % Y = coefL xs k
      rw [pow_succ_comm, ← quot_quot _ Y (Y ^ k) hY (pow_pos_w Y hY k), c0.1]
      exact digit_of_eval Y hY xs k (fun j => h (j + 1))

/-- The coefficientwise sum of the lists `Ls 0, ..., Ls (n - 1)`. -/
def sumLists (Ls : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => addL (sumLists Ls n) (Ls n)

theorem eval_sumLists (X : Nat) (Ls : Nat → List Nat) : ∀ n,
    evalRadix X (sumLists Ls n) = sumTo n (fun i => evalRadix X (Ls i))
  | 0 => rfl
  | n + 1 => by
    show evalRadix X (addL (sumLists Ls n) (Ls n)) = sumTo n (fun i => evalRadix X (Ls i)) + _
    rw [eval_addL, eval_sumLists X Ls n]

theorem coef_sumLists (Ls : Nat → List Nat) : ∀ n k,
    coefL (sumLists Ls n) k = sumTo n (fun i => coefL (Ls i) k)
  | 0, _ => rfl
  | n + 1, k => by
    show coefL (addL (sumLists Ls n) (Ls n)) k = sumTo n (fun i => coefL (Ls i) k) + _
    rw [coef_addL, coef_sumLists Ls n k]

/-- A choice by a truth value. -/
def pick {α : Type} (b : Bool) (x y : α) : α :=
  match b with
  | true => x
  | false => y

theorem pick_map {α β : Type} (f : α → β) (b : Bool) (x y : α) :
    f (pick b x y) = pick b (f x) (f y) := by
  cases b with
  | false => rfl
  | true => rfl

theorem pick_le (b : Bool) (x c : Nat) (h : x ≤ c) : pick b x 0 ≤ c := by
  cases b with
  | false => exact Nat.zero_le c
  | true => exact h

theorem pick_mul (b : Bool) (x k : Nat) : pick b x 0 * k = pick b (x * k) 0 := by
  cases b with
  | false => exact Nat.zero_mul k
  | true => rfl

theorem sumTo_le_const (f : Nat → Nat) (B : Nat) : ∀ n, (∀ i, i < n → f i ≤ B) → sumTo n f ≤ n * B :=
  fun n h => Nat.le_trans (sumTo_le n h) (Nat.le_of_eq (sumTo_const B n))

theorem listSum_tab_le (f : Nat → Nat) (B : Nat) (h : ∀ i, f i ≤ B) :
    ∀ len k, listSum (tab f k len) ≤ len * B
  | 0, _ => Nat.zero_le _
  | len + 1, k =>
    Nat.le_trans (Nat.add_le_add (h k) (listSum_tab_le f B h len (k + 1)))
      (Nat.le_of_eq ((Nat.add_comm B (len * B)).trans (Nat.succ_mul len B).symm))

/-! ## 4. Forms: a bit sequence as a packed number, forwards and reversed -/

/-- Digit `u` of `F` among its `v` low digits in radix `X` (zero from `v` on). -/
def dig (X v F u : Nat) : Nat := coefL (digitsL X v F) u

/-- The `len` low digits of `F` in reverse order, as a packed number placed after `acc`. -/
noncomputable def revAcc (X : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | len + 1, F, acc => revAcc X len (F / X) (acc * X + F % X)

theorem revAcc_eq (X : Nat) : ∀ len F acc,
    revAcc X len F acc = acc * X ^ len + evalRadix X (tabRev (dig X len F) len)
  | 0, _, acc => by
    show acc = acc * X ^ 0 + 0
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | len + 1, F, acc => by
    show revAcc X len (F / X) (acc * X + F % X) = _
    rw [revAcc_eq X len (F / X) (acc * X + F % X)]
    have e : tabRev (dig X (len + 1) F) (len + 1) = tabRev (dig X len (F / X)) len ++ [F % X] :=
      tabRev_add (dig X (len + 1) F) 1 len
    rw [e, evalRadix_append, tabRev_length]
    show (acc * X + F % X) * X ^ len + evalRadix X (tabRev (dig X len (F / X)) len) =
      acc * X ^ (len + 1) +
        (evalRadix X (tabRev (dig X len (F / X)) len) + X ^ len * (F % X + X * 0))
    rw [Nat.mul_zero X, Nat.add_zero (F % X), rdistrib, mulA acc X (X ^ len), ← pow_succ_comm,
      Nat.mul_comm (F % X) (X ^ len), Nat.add_assoc, Nat.add_comm (X ^ len * (F % X))]

/-- `F` packs `v` bits and `R` packs the same bits in reverse order. -/
def Form (X v F R : Nat) : Prop :=
  F < X ^ v ∧ digitsLe X 1 v F = true ∧ R = evalRadix X (tabRev (dig X v F) v)

theorem zero_div_w (X : Nat) (hX : 0 < X) : 0 / X = 0 := (components 0 X 0 0 hX hX rfl).1

theorem digitsLe_zero (X c : Nat) (hX : 0 < X) : ∀ len, digitsLe X c len 0 = true
  | 0 => rfl
  | len + 1 => by
    show (Nat.ble (0 % X) c && digitsLe X c len (0 / X)) = true
    rw [modSmall hX, zero_div_w X hX, digitsLe_zero X c hX len]
    rfl

theorem dig_zero (X : Nat) (hX : 0 < X) : ∀ len u, dig X len 0 u = 0
  | 0, _ => rfl
  | len + 1, u => by
    cases u with
    | zero => exact modSmall hX
    | succ u =>
      show coefL (digitsL X len (0 / X)) u = 0
      rw [zero_div_w X hX]
      exact dig_zero X hX len u

theorem eval_tabRev_zero (X : Nat) : ∀ len, evalRadix X (tabRev (fun _ => 0) len) = 0
  | 0 => rfl
  | len + 1 => by
    show 0 + X * evalRadix X (tabRev (fun _ => 0) len) = 0
    rw [eval_tabRev_zero X len, Nat.mul_zero]

/-- The sequence of zeros is a form. -/
theorem form_zero (X v : Nat) (hX : 0 < X) : Form X v 0 0 :=
  ⟨pow_pos_w X hX v, digitsLe_zero X 1 hX v,
    ((congrArg (evalRadix X) (tabRev_congr v (fun j _ => dig_zero X hX v j))).trans
      (eval_tabRev_zero X v)).symm⟩

theorem form_product (X v : Nat) (hX : 0 < X) (hv : 0 < v) (F F' R' : Nat) (hF : F < X ^ v)
    (hR : R' = evalRadix X (tabRev (dig X v F') v)) :
    F * R' * (1 + X ^ v) =
      evalRadix X (mulL (digitsL X v F) (tabRev (fun j => dig X v F' (j % v)) (v + v))) := by
  rw [eval_mulL, eval_digitsL X hX v F hF, eval_tabRev_double X v hv (dig X v F'), ← hR,
    mulA F R' (1 + X ^ v), Nat.mul_add R' 1 (X ^ v), Nat.mul_one, Nat.mul_comm R' (X ^ v)]

/-- M3. The digit of the product at `v + k` counts the places where both sequences have a
    one, the second read `t = v - 1 - k` places further on (cyclically). -/
theorem form_coef (X v F : Nat) (g : Nat → Nat) (t k : Nat) (hk : t + (k + 1) = v) :
    coefL (mulL (digitsL X v F) (tabRev (fun j => g (j % v)) (v + v))) (v + k) =
      sumTo v (fun u => dig X v F u * g ((u + t) % v)) := by
  rw [coef_mulL]
  exact corr_coef v (digitsL X v F) (digitsL_length X v F) g t k hk

theorem form_coef_le (X v F : Nat) (hd : digitsLe X 1 v F = true) (g : Nat → Nat)
    (hg : ∀ i, g i ≤ 1) (len j : Nat) :
    coefL (mulL (digitsL X v F) (tabRev g len)) j ≤ v := by
  rw [coef_mulL]
  exact Nat.le_trans
    (cauchy_le_sum_max (digitsL X v F) (tabRev g len) 1 (coef_tabRev_le g 1 hg len) j)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _))
      (Nat.le_trans (listSum_le X 1 v F hd) (Nat.le_of_eq (Nat.mul_one v))))

/-! ## 5. Two levels: families of sequences along an outer period -/

/-- Two-level periodic correlation: outer lag `τ` (period `c`), inner lag `t` (period `v`). -/
def xc2 (c v : Nat) (f f' : Nat → Nat → Nat) (τ t : Nat) : Nat :=
  sumTo c (fun o => sumTo v (fun u => f o u * f' ((o + τ) % c) ((u + t) % v)))

theorem xc2_mod (c v : Nat) (hc : 0 < c) (hv : 0 < v) (f f' : Nat → Nat → Nat) (τ t : Nat) :
    xc2 c v f f' τ t = xc2 c v f f' (τ % c) (t % v) :=
  sumTo_congr c (fun o _ => sumTo_congr v (fun u _ => by
    rw [mod_add_mod_w o τ c hc, mod_add_mod_w u t v hv]))

/-- The slot of the product of two packed families: the outer correlation of their forms. -/
theorem slot_digit (Y B c m : Nat) (hY : 0 < Y) (act : Nat → Bool) (FL RR : Nat → Nat → Nat)
    (hFL : ∀ q o, FL q o ≤ B) (hRR : ∀ q o, RR q o ≤ B) (hYb : m * (c * B * B) < Y)
    (τ κ : Nat) (hτ : τ + (κ + 1) = c) :
    sumTo m (fun q => pick (act q) (evalRadix Y (tab (FL q) 0 c) *
        evalRadix Y (tabRev (fun j => RR q (j % c)) (c + c))) 0) / Y ^ (c + κ) % Y =
      sumTo m (fun q => pick (act q) (sumTo c (fun o => FL q o * RR q ((o + τ) % c))) 0) := by
  have h1 : sumTo m (fun q => pick (act q) (evalRadix Y (tab (FL q) 0 c) *
        evalRadix Y (tabRev (fun j => RR q (j % c)) (c + c))) 0) =
      evalRadix Y (sumLists (fun q => pick (act q)
        (mulL (tab (FL q) 0 c) (tabRev (fun j => RR q (j % c)) (c + c))) []) m) := by
    rw [eval_sumLists]
    exact sumTo_congr m (fun q _ => by
      rw [pick_map (evalRadix Y), eval_mulL]
      rfl)
  have h2 : ∀ j, coefL (sumLists (fun q => pick (act q)
        (mulL (tab (FL q) 0 c) (tabRev (fun j => RR q (j % c)) (c + c))) []) m) j < Y := fun j => by
    rw [coef_sumLists]
    exact Nat.lt_of_le_of_lt (sumTo_le_const _ (c * B * B) m (fun q _ => by
      rw [pick_map (fun l => coefL l j)]
      exact pick_le (act q) _ _ (by
        rw [coef_mulL]
        exact Nat.le_trans
          (cauchy_le_sum_max (tab (FL q) 0 c) (tabRev (fun j => RR q (j % c)) (c + c)) B
            (coef_tabRev_le _ B (fun i => hRR q (i % c)) (c + c)) j)
          (Nat.mul_le_mul_right B (listSum_tab_le (FL q) B (hFL q) c 0))))) hYb
  rw [h1, digit_of_eval Y hY _ (c + κ) h2, coef_sumLists]
  exact sumTo_congr m (fun q _ => by
    rw [pick_map (fun l => coefL l (c + κ)), coef_mulL,
      corr_coef c (tab (FL q) 0 c) (tab_length (FL q) c 0) (RR q) τ κ hτ]
    exact congrArg (fun x => pick (act q) x 0) (sumTo_congr c (fun o ho => by
      rw [coef_tab (FL q) c 0 o ho, Nat.zero_add])))

/-- M3. The digits of the slot, doubled, are the two-level correlations of the bits. -/
theorem inner_digit (X v c m : Nat) (hX : 0 < X) (hv : 0 < v) (act : Nat → Bool)
    (FL FR RR : Nat → Nat → Nat)
    (hFL : ∀ q o, FL q o < X ^ v ∧ digitsLe X 1 v (FL q o) = true)
    (hFR : ∀ q o, digitsLe X 1 v (FR q o) = true ∧
      RR q o = evalRadix X (tabRev (dig X v (FR q o)) v))
    (hXb : m * (c * v) < X) (τ t k : Nat) (ht : t + (k + 1) = v) :
    sumTo m (fun q => pick (act q) (sumTo c (fun o => FL q o * RR q ((o + τ) % c))) 0) *
        (1 + X ^ v) / X ^ (v + k) % X =
      sumTo m (fun q => pick (act q)
        (xc2 c v (fun o => dig X v (FL q o)) (fun o => dig X v (FR q o)) τ t) 0) := by
  have h1 : sumTo m (fun q => pick (act q) (sumTo c (fun o => FL q o * RR q ((o + τ) % c))) 0) *
        (1 + X ^ v) =
      evalRadix X (sumLists (fun q => pick (act q) (sumLists (fun o =>
        mulL (digitsL X v (FL q o))
          (tabRev (fun j => dig X v (FR q ((o + τ) % c)) (j % v)) (v + v))) c) []) m) := by
    rw [eval_sumLists, ← sumTo_mul_right]
    exact sumTo_congr m (fun q _ => by
      rw [pick_mul, pick_map (evalRadix X), eval_sumLists, ← sumTo_mul_right]
      exact congrArg (fun x => pick (act q) x 0) (sumTo_congr c (fun o _ =>
        form_product X v hX hv (FL q o) (FR q ((o + τ) % c)) (RR q ((o + τ) % c)) (hFL q o).1
          (hFR q ((o + τ) % c)).2)))
  have h2 : ∀ j, coefL (sumLists (fun q => pick (act q) (sumLists (fun o =>
        mulL (digitsL X v (FL q o))
          (tabRev (fun j => dig X v (FR q ((o + τ) % c)) (j % v)) (v + v))) c) []) m) j < X :=
    fun j => by
      rw [coef_sumLists]
      exact Nat.lt_of_le_of_lt (sumTo_le_const _ (c * v) m (fun q _ => by
        rw [pick_map (fun l => coefL l j)]
        exact pick_le (act q) _ _ (by
          rw [coef_sumLists]
          exact sumTo_le_const _ v c (fun o _ =>
            form_coef_le X v (FL q o) (hFL q o).2 _
              (fun i => coef_le_of_digitsLe X 1 v _ (i % v) (hFR q ((o + τ) % c)).1) (v + v) j)))) hXb
  rw [h1, digit_of_eval X hX _ (v + k) h2, coef_sumLists]
  exact sumTo_congr m (fun q _ => by
    rw [pick_map (fun l => coefL l (v + k)), coef_sumLists]
    exact congrArg (fun x => pick (act q) x 0) (sumTo_congr c (fun o _ =>
      form_coef X v (FL q o) (dig X v (FR q ((o + τ) % c))) t k ht)))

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

/-- M3. One group of blocks: the product of two rows, summed over the group, is a two-level
    correlation of the two families, at the difference of the rows when the classes agree
    and at their sum when they differ. -/
theorem block_split (c v : Nat) (hc : 0 < c) (hv : 0 < v) (e e' : Bool) (f f' : Nat → Nat → Nat)
    (γ γ' g g' : Nat) (hγ : γ ≤ c) (hγ' : γ' ≤ c) (hg : g ≤ v) (hg' : g' ≤ v) :
    sumTo c (fun o => sumTo v (fun h =>
        f (devIdx c e γ o) (devIdx v e g h) * f' (devIdx c e' γ' o) (devIdx v e' g' h))) =
      pick (sameB e e') (xc2 c v (pick e f f') (pick e f' f) (γ + (c - γ')) (g + (v - g'))) 0 +
        pick (diffB e e') (xc2 c v (pick e f f') (pick e f' f) (γ + γ') (g + g')) 0 := by
  cases e with
  | true =>
    cases e' with
    | true =>
      exact ((sumTo_congr c (fun o _ => dev_tt v hv
          (fun u u' => f (devIdx c true γ o) u * f' (devIdx c true γ' o) u') g g' hg)).trans
        (dev_tt c hc (fun o o' => sumTo v (fun u => f o u * f' o' ((u + (g + (v - g'))) % v)))
          γ γ' hγ)).trans (Nat.add_zero _).symm
    | false =>
      exact ((sumTo_congr c (fun o _ => dev_tf v hv
          (fun u u' => f (devIdx c true γ o) u * f' (devIdx c false γ' o) u') g g' hg)).trans
        (dev_tf c hc (fun o o' => sumTo v (fun u => f o u * f' o' ((u + (g + g')) % v)))
          γ γ' hγ)).trans (Nat.zero_add _).symm
  | false =>
    cases e' with
    | true =>
      exact (((sumTo_congr c (fun o _ => dev_ft v hv
          (fun u u' => f (devIdx c false γ o) u * f' (devIdx c true γ' o) u') g g' hg')).trans
        (dev_ft c hc (fun o o' => sumTo v (fun u => f o ((u + (g + g')) % v) * f' o' u))
          γ γ' hγ')).trans
        (sumTo_congr c (fun _ _ => sumTo_congr v (fun _ _ => Nat.mul_comm _ _)))).trans
          (Nat.zero_add _).symm
    | false =>
      exact (((sumTo_congr c (fun o _ => dev_ff v hv
          (fun u u' => f (devIdx c false γ o) u * f' (devIdx c false γ' o) u') g g' hg')).trans
        (dev_ff c hc (fun o o' => sumTo v (fun u => f o ((u + (g + (v - g'))) % v) * f' o' u))
          γ γ' hγ')).trans
        (sumTo_congr c (fun _ _ => sumTo_congr v (fun _ _ => Nat.mul_comm _ _)))).trans
          (Nat.add_zero _).symm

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

/-- Packed data of a bordered array of blocks developed along an outer period `c` and an
    inner period `v`: `m` groups of `c` blocks, a border of width `b`, digits of `w` bits. -/
structure Dev where
  w : Nat
  v : Nat
  c : Nat
  m : Nat
  b : Nat
  nf : Nat
  forms : Nat
  revs : Nat
  fams : Nat
  desc : Nat
  bcol : Nat
  bcolR : Nat
  wts : Nat

namespace Dev

noncomputable def X (d : Dev) : Nat := Nat.pow 2 d.w
noncomputable def zb (d : Dev) : Nat := Nat.mul d.w d.v
noncomputable def Z (d : Dev) : Nat := Nat.pow 2 d.zb
noncomputable def yb (d : Dev) : Nat := Nat.mul d.w (Nat.add (Nat.add d.v d.v) 1)
noncomputable def Y (d : Dev) : Nat := Nat.pow 2 d.yb
noncomputable def mc (d : Dev) : Nat := Nat.mul d.m d.c
noncomputable def nrow (d : Dev) : Nat := Nat.add d.mc d.b
/-- The order of the array. -/
noncomputable def order (d : Dev) : Nat := Nat.add (Nat.mul d.mc d.v) d.b
/-- Form `k`: `v` digits of the table. -/
noncomputable def fF (d : Dev) (k : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.forms (Nat.mul d.zb k)) d.Z
noncomputable def fR (d : Dev) (k : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.revs (Nat.mul d.zb k)) d.Z
noncomputable def dsc (d : Dev) (p q : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.desc (Nat.mul d.w (Nat.add (Nat.mul p d.m) q))) d.X
/-- The class of the blocks of group `q` in big row `p`: circulant or back-circulant. -/
noncomputable def cls (d : Dev) (p q : Nat) : Bool := Nat.beq (Nat.mod (d.dsc p q) 2) 1
noncomputable def fam (d : Dev) (p q : Nat) : Nat := Nat.div (d.dsc p q) 2
noncomputable def fidx (d : Dev) (f o : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.fams (Nat.mul d.w (Nat.add (Nat.mul f d.c) o))) d.X
/-- A family packed along the outer period, forwards. -/
noncomputable def AF (d : Dev) (f : Nat) : Nat :=
  evalRadix d.Y (tab (fun o => d.fF (d.fidx f o)) 0 d.c)
/-- A family of reversed forms, packed backwards and twice over. -/
noncomputable def BR (d : Dev) (f : Nat) : Nat :=
  evalRadix d.Y (tabRev (fun j => d.fR (d.fidx f (j % d.c))) (d.c + d.c))
noncomputable def lp (d : Dev) (p p' q : Nat) : Nat := pick (d.cls p q) p p'
noncomputable def rp (d : Dev) (p p' q : Nat) : Nat := pick (d.cls p q) p' p
noncomputable def prod (d : Dev) (p p' q : Nat) : Nat :=
  force (fun f => force (fun f' => Nat.mul (d.AF f) (d.BR f')) (d.fam (d.rp p p' q) q))
    (d.fam (d.lp p p' q) q)
noncomputable def PU (d : Dev) (p p' : Nat) : Nat :=
  sumTo d.m (fun q => pick (sameB (d.cls p q) (d.cls p' q)) (d.prod p p' q) 0)
noncomputable def PV (d : Dev) (p p' : Nat) : Nat :=
  sumTo d.m (fun q => pick (diffB (d.cls p q) (d.cls p' q)) (d.prod p p' q) 0)
/-- The `v` upper digits of the doubled slot for outer lag `τ`. -/
noncomputable def hi (d : Dev) (P τ : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (Nat.mul
      (Nat.mod (Nat.shiftRight P (Nat.mul d.yb (Nat.add d.c (Nat.sub d.c (Nat.succ τ))))) d.Y)
      (Nat.add 1 d.Z)) d.zb) d.Z
noncomputable def hiU (d : Dev) (p p' τ : Nat) : Nat := d.hi (d.PU p p') τ
noncomputable def hiV (d : Dev) (p p' τ : Nat) : Nat := d.hi (d.PV p p') τ
/-- `1 + X + ... + X^(len - 1)`. -/
noncomputable def rep (d : Dev) (len : Nat) : Nat :=
  Nat.rec 0 (fun _ acc => Nat.add (Nat.mul d.X acc) 1) len
noncomputable def bU (d : Dev) (p p' τ : Nat) : Nat := Nat.mod (d.hiU p p' τ) d.X
noncomputable def bV (d : Dev) (p p' τ : Nat) : Nat := Nat.mod (d.hiV p p' τ) d.X
noncomputable def a0 (d : Dev) (p : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (d.hiU p p 0) (Nat.mul d.w (Nat.sub d.v 1))) d.X
noncomputable def vOk (d : Dev) (p p' τ : Nat) : Bool :=
  Nat.beq (d.hiV p p' τ) (Nat.mul (d.bV p p' τ) (d.rep d.v))
noncomputable def uFull (d : Dev) (p p' τ : Nat) : Bool :=
  Nat.beq (d.hiU p p' τ) (Nat.mul (d.bU p p' τ) (d.rep d.v))
noncomputable def uLow (d : Dev) (p : Nat) : Bool :=
  Nat.beq (Nat.mod (d.hiU p p 0) (Nat.pow d.X (Nat.sub d.v 1)))
    (Nat.mul (d.bU p p 0) (d.rep (Nat.sub d.v 1)))
noncomputable def uOk (d : Dev) (p p' τ : Nat) : Bool :=
  pick (Nat.beq p p' && Nat.beq τ 0) (pick (Nat.blt p d.m) (d.uLow p) true) (d.uFull p p' τ)
/-- Outer lags that occur for big row `p`: all of them, or only zero for a border row. -/
noncomputable def cnt (d : Dev) (p : Nat) : Nat := pick (Nat.blt p d.m) d.c 1
noncomputable def patOk (d : Dev) (p p' : Nat) : Bool :=
  allTo (fun τ => d.vOk p p' τ && d.uOk p p' τ) (d.cnt p)
/-- The big row of row block `P`, and its outer position. -/
noncomputable def big (d : Dev) (P : Nat) : Nat :=
  pick (Nat.blt P d.mc) (Nat.div P d.c) (Nat.add d.m (Nat.sub P d.mc))
noncomputable def out (d : Dev) (P : Nat) : Nat := pick (Nat.blt P d.mc) (Nat.mod P d.c) 0
noncomputable def bw (d : Dev) : Nat := Nat.mul d.w d.b
noncomputable def bF (d : Dev) (P : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.bcol (Nat.mul d.bw P)) (Nat.pow 2 d.bw)
noncomputable def bR (d : Dev) (P : Nat) : Nat :=
  Nat.mod (Nat.shiftRight d.bcolR (Nat.mul d.bw P)) (Nat.pow 2 d.bw)
noncomputable def bd (d : Dev) (P P' : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (Nat.mul (d.bF P) (d.bR P')) (Nat.mul d.w (Nat.sub d.b 1))) d.X
noncomputable def wt (d : Dev) (P : Nat) : Nat := Nat.mod (Nat.shiftRight d.wts (Nat.mul d.w P)) d.X
noncomputable def offS (d : Dev) (P P' p p' τu τv : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.mul 4 (Nat.add (Nat.add (d.bU p p' τu) (d.bV p p' τv)) (d.bd P P'))) d.order)
    (Nat.mul 2 (Nat.add (d.wt P) (d.wt P')))
noncomputable def diagS (d : Dev) (P p τv : Nat) : Bool :=
  Nat.beq (d.wt P) (Nat.add (Nat.add (d.a0 p) (d.bV p p τv)) (d.bd P P)) &&
    pick (Nat.blt P d.mc)
      (Nat.beq (Nat.add (Nat.mul 4 (Nat.add (Nat.add (d.bU p p 0) (d.bV p p τv)) (d.bd P P))) d.order)
        (Nat.mul 4 (d.wt P)))
      true
noncomputable def scal (d : Dev) (P P' : Nat) : Bool :=
  force (fun p => force (fun p' => force (fun τu => force (fun τv =>
      pick (Nat.beq P P') (d.diagS P p τv) (d.offS P P' p p' τu τv))
    (Nat.mod (Nat.add (d.out P) (d.out P')) d.c))
    (Nat.mod (Nat.add (d.out P) (Nat.sub d.c (d.out P'))) d.c)) (d.big P')) (d.big P)

/-- One pass over the `len` low digits of `F`: each is at most one, and in reverse order
    (after `acc`) they pack to `R`. -/
noncomputable def formChk (X : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, acc, R => Nat.beq acc R
  | len + 1, F, acc, R => Nat.ble (F % X) 1 && formChk X len (F / X) (acc * X + F % X) R

noncomputable def sizeOk (d : Dev) : Bool :=
  Nat.blt 0 d.v && (Nat.blt 0 d.c &&
    (Nat.blt (Nat.mul d.m (Nat.mul (Nat.mul d.c d.Z) d.Z)) d.Y &&
      (Nat.blt (Nat.mul d.m (Nat.mul d.c d.v)) d.X && (Nat.blt d.b d.X &&
        (Nat.blt d.forms (Nat.pow d.Z d.nf) && Nat.blt d.revs (Nat.pow d.Z d.nf))))))
noncomputable def formsOk (d : Dev) : Bool :=
  allTo (fun k => formChk d.X d.v (d.fF k) 0 (d.fR k)) d.nf
noncomputable def bcolOk (d : Dev) : Bool :=
  allTo (fun P => formChk d.X d.b (d.bF P) 0 (d.bR P)) d.nrow

/-- The whole check, on packed numbers only. -/
noncomputable def checkPackedVM (d : Dev) : Bool :=
  d.sizeOk && (d.formsOk && (d.bcolOk &&
    (allTo (fun p' => allTo (fun p => d.patOk p p') (Nat.succ p')) (Nat.add d.m d.b) &&
      allTo (fun P' => allTo (fun P => d.scal P P') (Nat.succ P')) d.nrow)))

/-- Bit `u` of the block sequence at outer position `o`, group `q`, big row `p`. -/
noncomputable def psi (d : Dev) (p q o u : Nat) : Nat := dig d.X d.v (d.fF (d.fidx (d.fam p q) o)) u
/-- Bit of border column `cb` in row block `P`. -/
noncomputable def beta (d : Dev) (P cb : Nat) : Nat := dig d.X d.b (d.bF P) cb
/-- Entry `j` of row `g` of row block `P`. -/
noncomputable def rowf (d : Dev) (P g j : Nat) : Nat :=
  if j < d.mc * d.v then
    d.psi (d.big P) (j / d.v / d.c)
      (devIdx d.c (d.cls (d.big P) (j / d.v / d.c)) (d.out P) (j / d.v % d.c))
      (devIdx d.v (d.cls (d.big P) (j / d.v / d.c)) g (j % d.v))
  else d.beta P (j - d.mc * d.v)
noncomputable def rb (d : Dev) (i : Nat) : Nat := if i < d.mc * d.v then i / d.v else d.mc + (i - d.mc * d.v)
noncomputable def ro (d : Dev) (i : Nat) : Nat := if i < d.mc * d.v then i % d.v else 0
/-- The array: entry `(i, j)` as a bit. -/
noncomputable def ent (d : Dev) (i j : Nat) : Nat := d.rowf (d.rb i) (d.ro i) j

noncomputable def Wf (d : Dev) (p p' q τ t : Nat) : Nat :=
  xc2 d.c d.v (pick (d.cls p q) (d.psi p q) (d.psi p' q)) (pick (d.cls p q) (d.psi p' q) (d.psi p q)) τ t
noncomputable def UF (d : Dev) (p p' τ t : Nat) : Nat :=
  sumTo d.m (fun q => pick (sameB (d.cls p q) (d.cls p' q)) (d.Wf p p' q τ t) 0)
noncomputable def VF (d : Dev) (p p' τ t : Nat) : Nat :=
  sumTo d.m (fun q => pick (diffB (d.cls p q) (d.cls p' q)) (d.Wf p p' q τ t) 0)
noncomputable def bdF (d : Dev) (P P' : Nat) : Nat := sumTo d.b (fun cb => d.beta P cb * d.beta P' cb)

theorem rowf_core (d : Dev) (P g Q h : Nat) (hQ : Q < d.mc) (hh : h < d.v) :
    d.rowf P g (Q * d.v + h) =
      d.psi (d.big P) (Q / d.c) (devIdx d.c (d.cls (d.big P) (Q / d.c)) (d.out P) (Q % d.c))
        (devIdx d.v (d.cls (d.big P) (Q / d.c)) g h) := by
  unfold rowf
  rw [ite_t (block_lt hQ hh), (block_div hh).1, (block_div hh).2]

theorem rowf_border (d : Dev) (P g i : Nat) : d.rowf P g (d.mc * d.v + i) = d.beta P i := by
  unfold rowf
  rw [ite_f (Nat.not_lt_of_le (Nat.le_add_right _ _)), add_sub_left]

/-- M3. The number of columns where two rows both carry a one: two correlation terms and
    the border. -/
theorem gram_split (d : Dev) (hv : 0 < d.v) (hc : 0 < d.c) (P g P' g' : Nat)
    (hg : g ≤ d.v) (hg' : g' ≤ d.v) (ho : d.out P ≤ d.c) (ho' : d.out P' ≤ d.c) :
    sumTo d.order (fun j => d.rowf P g j * d.rowf P' g' j) =
      d.UF (d.big P) (d.big P') (d.out P + (d.c - d.out P')) (g + (d.v - g')) +
        d.VF (d.big P) (d.big P') (d.out P + d.out P') (g + g') + d.bdF P P' := by
  show sumTo (d.mc * d.v + d.b) (fun j => d.rowf P g j * d.rowf P' g' j) = _
  rw [sumTo_append]
  have hb : sumTo d.b (fun i => d.rowf P g (d.mc * d.v + i) * d.rowf P' g' (d.mc * d.v + i)) =
      d.bdF P P' :=
    sumTo_congr d.b (fun i _ => by rw [rowf_border, rowf_border])
  have h1 : sumTo (d.mc * d.v) (fun j => d.rowf P g j * d.rowf P' g' j) =
      sumTo d.mc (fun Q => sumTo d.v (fun h =>
        d.psi (d.big P) (Q / d.c) (devIdx d.c (d.cls (d.big P) (Q / d.c)) (d.out P) (Q % d.c))
            (devIdx d.v (d.cls (d.big P) (Q / d.c)) g h) *
          d.psi (d.big P') (Q / d.c) (devIdx d.c (d.cls (d.big P') (Q / d.c)) (d.out P') (Q % d.c))
            (devIdx d.v (d.cls (d.big P') (Q / d.c)) g' h))) :=
    (sumTo_blocks d.v _ d.mc).trans (sumTo_congr d.mc (fun Q hQ => sumTo_congr d.v (fun h hh => by
      rw [rowf_core d P g Q h hQ hh, rowf_core d P' g' Q h hQ hh])))
  have h2 : sumTo d.mc (fun Q => sumTo d.v (fun h =>
        d.psi (d.big P) (Q / d.c) (devIdx d.c (d.cls (d.big P) (Q / d.c)) (d.out P) (Q % d.c))
            (devIdx d.v (d.cls (d.big P) (Q / d.c)) g h) *
          d.psi (d.big P') (Q / d.c) (devIdx d.c (d.cls (d.big P') (Q / d.c)) (d.out P') (Q % d.c))
            (devIdx d.v (d.cls (d.big P') (Q / d.c)) g' h))) =
      sumTo d.m (fun q => sumTo d.c (fun o => sumTo d.v (fun h =>
        d.psi (d.big P) q (devIdx d.c (d.cls (d.big P) q) (d.out P) o)
            (devIdx d.v (d.cls (d.big P) q) g h) *
          d.psi (d.big P') q (devIdx d.c (d.cls (d.big P') q) (d.out P') o)
            (devIdx d.v (d.cls (d.big P') q) g' h)))) :=
    (sumTo_blocks d.c _ d.m).trans (sumTo_congr d.m (fun q _ => sumTo_congr d.c (fun o ho2 => by
      rw [(block_div ho2).1, (block_div ho2).2])))
  rw [hb, h1, h2]
  exact congrArg (· + d.bdF P P') ((sumTo_congr d.m (fun q _ =>
    block_split d.c d.v hc hv (d.cls (d.big P) q) (d.cls (d.big P') q) (d.psi (d.big P) q)
      (d.psi (d.big P') q) (d.out P) (d.out P') g g' ho ho' hg hg')).trans (sumTo_add _ _ d.m))

/-! ## 8. What the checks establish -/

theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem pow_le_pow_w (b : Nat) (hb : 0 < b) (a c : Nat) (h : a ≤ c) : b ^ a ≤ b ^ c := by
  have e : b ^ a * b ^ (c - a) = b ^ c := by
    rw [pow_add_w, Nat.add_comm, putBack h]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.le_trans (Nat.mul_le_mul_left _ (pow_pos_w b hb (c - a))) (Nat.le_of_eq e))

theorem div_small {n y : Nat} (h : n < y) : n / y = 0 :=
  (components n y 0 n (Nat.lt_of_le_of_lt (Nat.zero_le n) h) h (by rw [Nat.mul_zero, Nat.zero_add])).1

theorem lt_split {a n : Nat} (h : a < n) : a + ((n - (a + 1)) + 1) = n :=
  (Nat.add_left_comm a (n - (a + 1)) 1).trans (putBack h)

theorem formChk_sound (X : Nat) : ∀ len F acc R, formChk X len F acc R = true →
    digitsLe X 1 len F = true ∧ R = revAcc X len F acc
  | 0, _, _, _, h => ⟨rfl, (Nat.eq_of_beq_eq_true h).symm⟩
  | len + 1, F, acc, R, h =>
    ⟨both_intro (both_true h).1 (formChk_sound X len (F / X) (acc * X + F % X) R (both_true h).2).1,
      (formChk_sound X len (F / X) (acc * X + F % X) R (both_true h).2).2⟩

theorem form_of_chk (X v F R : Nat) (hF : F < X ^ v) (h : formChk X v F 0 R = true) :
    Form X v F R :=
  ⟨hF, (formChk_sound X v F 0 R h).1, by
    rw [(formChk_sound X v F 0 R h).2, revAcc_eq, Nat.zero_mul, Nat.zero_add]⟩

theorem X_pos (d : Dev) : 0 < d.X := pow2_pos d.w
theorem Z_pos (d : Dev) : 0 < d.Z := pow2_pos d.zb
theorem Y_pos (d : Dev) : 0 < d.Y := pow2_pos d.yb
theorem Z_eq (d : Dev) : d.Z = d.X ^ d.v := (pow_mul_w 2 d.w d.v).symm

theorem size_facts (d : Dev) (h : d.sizeOk = true) :
    0 < d.v ∧ 0 < d.c ∧ d.m * (d.c * d.Z * d.Z) < d.Y ∧ d.m * (d.c * d.v) < d.X ∧ d.b < d.X ∧
      d.forms < d.Z ^ d.nf ∧ d.revs < d.Z ^ d.nf :=
  ⟨blt_lt (both_true h).1, blt_lt (both_true (both_true h).2).1,
    blt_lt (both_true (both_true (both_true h).2).2).1,
    blt_lt (both_true (both_true (both_true (both_true h).2).2).2).1,
    blt_lt (both_true (both_true (both_true (both_true (both_true h).2).2).2).2).1,
    blt_lt (both_true (both_true (both_true (both_true (both_true (both_true h).2).2).2).2).2).1,
    blt_lt (both_true (both_true (both_true (both_true (both_true (both_true h).2).2).2).2).2).2⟩

theorem tab_eq (d : Dev) (T k : Nat) :
    Nat.mod (Nat.shiftRight T (Nat.mul d.zb k)) d.Z = T / d.Z ^ k % d.Z :=
  congrArg (fun x => x % d.Z) (shr_pow d.zb k T)

theorem tab_lt (d : Dev) (T k : Nat) : Nat.mod (Nat.shiftRight T (Nat.mul d.zb k)) d.Z < d.X ^ d.v :=
  Nat.lt_of_lt_of_le (rem_lt _ d.Z d.Z_pos) (Nat.le_of_eq d.Z_eq)

theorem tab_zero (d : Dev) (T n k : Nat) (hT : T < d.Z ^ n) (hk : n ≤ k) :
    Nat.mod (Nat.shiftRight T (Nat.mul d.zb k)) d.Z = 0 := by
  rw [tab_eq, div_small (Nat.lt_of_lt_of_le hT (pow_le_pow_w d.Z d.Z_pos n k hk))]
  exact modSmall d.Z_pos

/-- Every index names a form: the table entries are checked and beyond them all is zero. -/
theorem form_all (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (k : Nat) :
    Form d.X d.v (d.fF k) (d.fR k) :=
  Or.elim (Nat.lt_or_ge k d.nf)
    (fun hk => form_of_chk d.X d.v (d.fF k) (d.fR k) (d.tab_lt d.forms k) (allTo_get _ d.nf hf k hk))
    (fun hk => by
      show Form d.X d.v (Nat.mod (Nat.shiftRight d.forms (Nat.mul d.zb k)) d.Z)
        (Nat.mod (Nat.shiftRight d.revs (Nat.mul d.zb k)) d.Z)
      rw [d.tab_zero d.forms d.nf k (size_facts d hs).2.2.2.2.2.1 hk,
        d.tab_zero d.revs d.nf k (size_facts d hs).2.2.2.2.2.2 hk]
      exact form_zero d.X d.v d.X_pos)

theorem mod_pow_digit (X : Nat) (hX : 0 < X) (n k j : Nat) :
    n % X ^ (k + (j + 1)) / X ^ k % X = n / X ^ k % X := by
  rw [← pow_add_w X k (j + 1), mod_mul_div n (X ^ k) (X ^ (j + 1)) (pow_pos_w X hX k)
    (pow_pos_w X hX (j + 1)), pow_succ_comm, mod_mul_mod (n / X ^ k) X (X ^ j) hX (pow_pos_w X hX j)]

theorem hi_digit (X : Nat) (hX : 0 < X) (n v k j : Nat) (hk : k + (j + 1) = v) :
    n / X ^ v % X ^ v / X ^ k % X = n / X ^ (v + k) % X := by
  have e := mod_pow_digit X hX (n / X ^ v) k j
  rw [hk] at e
  rw [e, quot_quot n (X ^ v) (X ^ k) (pow_pos_w X hX v) (pow_pos_w X hX k), pow_add_w]

theorem hi_eq (d : Dev) (P τ : Nat) :
    d.hi P τ = P / d.Y ^ (d.c + (d.c - (τ + 1))) % d.Y * (1 + d.Z) / d.Z % d.Z := by
  show (P >>> (d.yb * (d.c + (d.c - (τ + 1)))) % d.Y * (1 + d.Z)) >>> d.zb % d.Z = _
  rw [shr_pow d.yb (d.c + (d.c - (τ + 1))) P, shr_eq]
  rfl

/-- M3. The digits of the checker's number for outer lag `τ` are the correlation sums of
    the array, one inner lag per digit. -/
theorem mask_digit (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (act : Nat → Bool)
    (p p' τ t k : Nat) (hτ : τ < d.c) (ht : t + (k + 1) = d.v) :
    d.hi (sumTo d.m (fun q => pick (act q) (d.prod p p' q) 0)) τ / d.X ^ k % d.X =
      sumTo d.m (fun q => pick (act q) (d.Wf p p' q τ t) 0) := by
  have hv := (size_facts d hs).1
  have fa := form_all d hs hf
  rw [hi_eq, d.Z_eq, hi_digit d.X d.X_pos _ d.v k t ((Nat.add_left_comm k t 1).trans ht)]
  have s1 := slot_digit d.Y d.Z d.c d.m d.Y_pos act
    (fun q o => d.fF (d.fidx (d.fam (d.lp p p' q) q) o))
    (fun q o => d.fR (d.fidx (d.fam (d.rp p p' q) q) o))
    (fun _ _ => Nat.le_of_lt (rem_lt _ d.Z d.Z_pos)) (fun _ _ => Nat.le_of_lt (rem_lt _ d.Z d.Z_pos))
    (size_facts d hs).2.2.1 τ (d.c - (τ + 1)) (lt_split hτ)
  have s2 := inner_digit d.X d.v d.c d.m d.X_pos hv act
    (fun q o => d.fF (d.fidx (d.fam (d.lp p p' q) q) o))
    (fun q o => d.fF (d.fidx (d.fam (d.rp p p' q) q) o))
    (fun q o => d.fR (d.fidx (d.fam (d.rp p p' q) q) o))
    (fun _ _ => ⟨(fa _).1, (fa _).2.1⟩) (fun _ _ => ⟨(fa _).2.1, (fa _).2.2⟩)
    (size_facts d hs).2.2.2.1 τ t k ht
  have s1' : sumTo d.m (fun q => pick (act q) (d.prod p p' q) 0) /
      d.Y ^ (d.c + (d.c - (τ + 1))) % d.Y = _ := s1
  rw [s1', s2]
  exact sumTo_congr d.m (fun q _ => congrArg (fun x => pick (act q) x 0) (by
    show xc2 d.c d.v (d.psi (pick (d.cls p q) p p') q) (d.psi (pick (d.cls p q) p' p) q) τ t =
      xc2 d.c d.v (pick (d.cls p q) (d.psi p q) (d.psi p' q))
        (pick (d.cls p q) (d.psi p' q) (d.psi p q)) τ t
    rw [pick_map (fun x => d.psi x q), pick_map (fun x => d.psi x q)]))

theorem uf_digit (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (p p' τ t k : Nat)
    (hτ : τ < d.c) (ht : t + (k + 1) = d.v) : d.hiU p p' τ / d.X ^ k % d.X = d.UF p p' τ t :=
  mask_digit d hs hf (fun q => sameB (d.cls p q) (d.cls p' q)) p p' τ t k hτ ht

theorem vf_digit (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (p p' τ t k : Nat)
    (hτ : τ < d.c) (ht : t + (k + 1) = d.v) : d.hiV p p' τ / d.X ^ k % d.X = d.VF p p' τ t :=
  mask_digit d hs hf (fun q => diffB (d.cls p q) (d.cls p' q)) p p' τ t k hτ ht

theorem rep_eq (d : Dev) : ∀ len, d.rep len = evalRadix d.X (constL 1 len)
  | 0 => rfl
  | len + 1 => by
    show d.X * d.rep len + 1 = 1 + d.X * evalRadix d.X (constL 1 len)
    rw [rep_eq d len, Nat.add_comm]

theorem eval_constL_mul (X b : Nat) : ∀ len,
    evalRadix X (constL b len) = b * evalRadix X (constL 1 len)
  | 0 => (Nat.mul_zero b).symm
  | len + 1 => by
    show b + X * evalRadix X (constL b len) = b * (1 + X * evalRadix X (constL 1 len))
    rw [eval_constL_mul X b len, Nat.mul_add, Nat.mul_one, ← mulA, ← mulA, Nat.mul_comm X b]

/-- A digit times the repunit has that digit at every place. -/
theorem const_digits (d : Dev) (b len k : Nat) (hb : b < d.X) (hk : k < len) :
    b * d.rep len / d.X ^ k % d.X = b := by
  rw [rep_eq, ← eval_constL_mul, digit_of_eval d.X d.X_pos (constL b len) k
    (fun j => Nat.lt_of_le_of_lt (coef_constL_le b len j) hb)]
  exact coef_constL b len k hk

/-- Where the checker saw one repeated digit, the correlation sum is that digit at every
    inner lag. -/
theorem vf_const (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (p p' τ t : Nat)
    (hτ : τ < d.c) (ht : t < d.v) (hok : d.vOk p p' τ = true) : d.VF p p' τ t = d.bV p p' τ := by
  rw [← vf_digit d hs hf p p' τ t (d.v - (t + 1)) hτ (lt_split ht), Nat.eq_of_beq_eq_true hok]
  exact const_digits d _ d.v _ (rem_lt _ d.X d.X_pos)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_left _ t)
      (Nat.le_of_eq (lt_split ht))))

theorem uf_const (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (p p' τ t : Nat)
    (hτ : τ < d.c) (ht : t < d.v) (hok : d.uFull p p' τ = true) : d.UF p p' τ t = d.bU p p' τ := by
  rw [← uf_digit d hs hf p p' τ t (d.v - (t + 1)) hτ (lt_split ht), Nat.eq_of_beq_eq_true hok]
  exact const_digits d _ d.v _ (rem_lt _ d.X d.X_pos)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_left _ t)
      (Nat.le_of_eq (lt_split ht))))

theorem uf_low (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (p t0 k : Nat)
    (ht : t0 + 1 + (k + 1) = d.v) (hok : d.uLow p = true) : d.UF p p 0 (t0 + 1) = d.bU p p 0 := by
  have hv1 : d.v - 1 = k + (t0 + 1) := by
    rw [← ht]
    exact (subTail (t0 + 1 + k) 1).trans (Nat.add_comm _ _)
  have e : d.hiU p p 0 % d.X ^ (d.v - 1) = d.bU p p 0 * d.rep (d.v - 1) := Nat.eq_of_beq_eq_true hok
  rw [hv1] at e
  rw [← uf_digit d hs hf p p 0 (t0 + 1) k (size_facts d hs).2.1 ht,
    ← mod_pow_digit d.X d.X_pos (d.hiU p p 0) k t0, e]
  exact const_digits d _ _ k (rem_lt _ d.X d.X_pos)
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t0)) k)

theorem uf_top (d : Dev) (hs : d.sizeOk = true) (hf : d.formsOk = true) (p : Nat) :
    d.UF p p 0 0 = d.a0 p := by
  rw [← uf_digit d hs hf p p 0 0 (d.v - 1) (size_facts d hs).2.1 (lt_split (size_facts d hs).1)]
  show _ = (d.hiU p p 0 >>> (d.w * (d.v - 1))) % d.X
  rw [shr_pow]
  rfl

/-- The middle digit of a number times a reversed number counts the common ones. -/
theorem dot_digit (X : Nat) (hX : 0 < X) : ∀ (b F F' R' : Nat), b < X → F < X ^ b →
    digitsLe X 1 b F = true → digitsLe X 1 b F' = true →
    R' = evalRadix X (tabRev (dig X b F') b) →
    F * R' / X ^ (b - 1) % X = sumTo b (fun i => dig X b F i * dig X b F' i)
  | 0, F, _, R', _, hF, _, _, _ => by
    have hF0 : F = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hF)
    rw [hF0, Nat.zero_mul]
    show 0 / 1 % X = 0
    rw [div_one_w]
    exact modSmall hX
  | b + 1, F, F', R', hb, hF, hd, hd', hR => by
    have e : F * R' =
        evalRadix X (mulL (digitsL X (b + 1) F) (tabRev (dig X (b + 1) F') (b + 1))) := by
      rw [eval_mulL, eval_digitsL X hX (b + 1) F hF, hR]
    rw [e]
    show evalRadix X (mulL (digitsL X (b + 1) F) (tabRev (dig X (b + 1) F') (b + 1))) / X ^ b % X = _
    rw [digit_of_eval X hX _ b (fun j => Nat.lt_of_le_of_lt
      (form_coef_le X (b + 1) F hd (dig X (b + 1) F')
        (fun i => coef_le_of_digitsLe X 1 (b + 1) F' i hd') (b + 1) j) hb), coef_mulL]
    exact sumTo_congr (b + 1) (fun i hi => by
      show coefL (digitsL X (b + 1) F) i * coefL (tabRev (dig X (b + 1) F') (b + 1)) (b - i) = _
      rw [coef_tabRev (dig X (b + 1) F') (b + 1) (b - i) i
        (congrArg (· + 1) ((Nat.add_comm i (b - i)).trans (putBack (Nat.le_of_lt_succ hi))))]
      rfl)

theorem bF_lt (d : Dev) (P : Nat) : d.bF P < d.X ^ d.b :=
  Nat.lt_of_lt_of_le (rem_lt _ _ (pow2_pos d.bw)) (Nat.le_of_eq (pow_mul_w 2 d.w d.b).symm)

theorem bd_eq (d : Dev) (hs : d.sizeOk = true) (hb : d.bcolOk = true) (P P' : Nat)
    (hP : P < d.nrow) (hP' : P' < d.nrow) : d.bd P P' = d.bdF P P' := by
  have c1 := formChk_sound d.X d.b (d.bF P) 0 (d.bR P) (allTo_get _ d.nrow hb P hP)
  have c2 := formChk_sound d.X d.b (d.bF P') 0 (d.bR P') (allTo_get _ d.nrow hb P' hP')
  show (d.bF P * d.bR P') >>> (d.w * (d.b - 1)) % d.X = _
  rw [shr_pow]
  exact dot_digit d.X d.X_pos d.b (d.bF P) (d.bF P') (d.bR P') (size_facts d hs).2.2.2.2.1
    (d.bF_lt P) c1.1 c2.1 (by rw [c2.2, revAcc_eq, Nat.zero_mul, Nat.zero_add])

/-! ## 9. Rows of the array -/

theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (blt_lt hb) (Nat.not_lt_of_le h)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem big_core (d : Dev) (P : Nat) (h : P < d.mc) : d.big P = P / d.c ∧ d.out P = P % d.c := by
  unfold big out
  rw [show Nat.blt P d.mc = true from Nat.ble_eq_true_of_le h]
  exact ⟨rfl, rfl⟩

theorem big_border (d : Dev) (P : Nat) (h : d.mc ≤ P) :
    d.big P = d.m + (P - d.mc) ∧ d.out P = 0 := by
  unfold big out
  rw [blt_false h]
  exact ⟨rfl, rfl⟩

theorem out_lt (d : Dev) (hc : 0 < d.c) (P : Nat) : d.out P < d.c :=
  Or.elim (Nat.lt_or_ge P d.mc)
    (fun h => by rw [(d.big_core P h).2]; exact rem_lt P d.c hc)
    (fun h => by rw [(d.big_border P h).2]; exact hc)

theorem sub_lt_of {i a b : Nat} (hle : a ≤ i) (h : i < a + b) : i - a < b :=
  Or.elim (Nat.lt_or_ge (i - a) b) id (fun hge => absurd h (Nat.not_lt_of_le
    (Nat.le_trans (Nat.add_le_add_left hge a)
      (Nat.le_of_eq ((Nat.add_comm _ _).trans (putBack hle))))))

theorem big_lt (d : Dev) (hc : 0 < d.c) (P : Nat) (hP : P < d.nrow) : d.big P < d.m + d.b :=
  Or.elim (Nat.lt_or_ge P d.mc)
    (fun h => by
      rw [(d.big_core P h).1]
      exact Nat.lt_of_lt_of_le (div_lt_of_lt_mul hc h) (Nat.le_add_right _ _))
    (fun h => by
      rw [(d.big_border P h).1]
      exact Nat.add_lt_add_left (sub_lt_of h hP) d.m)

theorem div_le_div_w (a b c : Nat) (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  have hb : b < (b / c + 1) * c := by
    rw [Nat.succ_mul, Nat.mul_comm (b / c) c]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (division b c hc).symm)
      (Nat.add_lt_add_left (rem_lt b c hc) _)
  exact Nat.le_of_lt_succ (div_lt_of_lt_mul hc (Nat.lt_of_le_of_lt h hb))

theorem big_le (d : Dev) (hc : 0 < d.c) (P P' : Nat) (h : P ≤ P') : d.big P ≤ d.big P' :=
  Or.elim (Nat.lt_or_ge P' d.mc)
    (fun h' => by
      rw [(d.big_core P (Nat.lt_of_le_of_lt h h')).1, (d.big_core P' h').1]
      exact div_le_div_w P P' d.c hc h)
    (fun h' => Or.elim (Nat.lt_or_ge P d.mc)
      (fun h0 => by
        rw [(d.big_core P h0).1, (d.big_border P' h').1]
        exact Nat.le_trans (Nat.le_of_lt (div_lt_of_lt_mul hc h0)) (Nat.le_add_right _ _))
      (fun h0 => by
        rw [(d.big_border P h0).1, (d.big_border P' h').1]
        exact Nat.add_le_add_left (Nat.sub_le_sub_right h d.mc) d.m))

theorem cnt_core (d : Dev) (hc : 0 < d.c) (P : Nat) (h : P < d.mc) :
    Nat.blt (d.big P) d.m = true ∧ d.cnt (d.big P) = d.c := by
  have hb : Nat.blt (d.big P) d.m = true := by
    rw [(d.big_core P h).1]
    exact Nat.ble_eq_true_of_le (div_lt_of_lt_mul hc h)
  unfold cnt
  rw [hb]
  exact ⟨rfl, rfl⟩

theorem cnt_border (d : Dev) (P : Nat) (h : d.mc ≤ P) : d.cnt (d.big P) = 1 := by
  unfold cnt
  rw [(d.big_border P h).1, blt_false (Nat.le_add_right d.m (P - d.mc))]
  rfl

theorem mod_self_w (n : Nat) (hn : 0 < n) : n % n = 0 := by
  have t := add_mul_mod n 1 0 hn
  rw [Nat.mul_one, Nat.add_zero] at t
  exact t.trans (modSmall hn)

theorem lag_self (n a : Nat) (hn : 0 < n) (ha : a ≤ n) : (a + (n - a)) % n = 0 := by
  rw [Nat.add_comm, putBack ha]
  exact mod_self_w n hn

/-- A lag that vanishes modulo the period is the lag between equal positions. -/
theorem lag_zero (n a b : Nat) (ha : a < n) (hb : b < n) (h : (a + (n - b)) % n = 0) : a = b := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hbn : b + (n - b) = n := (Nat.add_comm _ _).trans (putBack (Nat.le_of_lt hb))
  have hs : a + (n - b) < 2 * n := by
    rw [Nat.two_mul, Nat.add_comm a]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha (n - b))
      (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ b) (Nat.le_of_eq hbn)) n)
  have hd := division (a + (n - b)) n hn
  rw [h, Nat.add_zero] at hd
  have hq := div_lt_of_lt_mul hn hs
  cases hq0 : (a + (n - b)) / n with
  | zero =>
    rw [hq0, Nat.mul_zero] at hd
    have z : n - b = 0 := Nat.eq_zero_of_add_eq_zero_left hd.symm
    rw [z, Nat.add_zero] at hbn
    exact absurd hb (Nat.not_lt_of_le (Nat.le_of_eq hbn.symm))
  | succ q =>
    cases q with
    | zero =>
      rw [hq0, Nat.mul_one] at hd
      exact Core.Word.cancelR (n - b) (hd.symm.trans hbn.symm)
    | succ q =>
      rw [hq0] at hq
      exact absurd hq (Nat.not_lt_of_le (Nat.le_add_left 2 q))

theorem lag_range (d : Dev) (hc : 0 < d.c) (P P' : Nat) (hle : P ≤ P') :
    (d.out P + (d.c - d.out P')) % d.c < d.cnt (d.big P) ∧
      (d.out P + d.out P') % d.c < d.cnt (d.big P) :=
  Or.elim (Nat.lt_or_ge P d.mc)
    (fun h => by
      rw [(d.cnt_core hc P h).2]
      exact ⟨rem_lt _ d.c hc, rem_lt _ d.c hc⟩)
    (fun h => by
      rw [d.cnt_border P h, (d.big_border P h).2, (d.big_border P' (Nat.le_trans h hle)).2,
        Nat.zero_add, Nat.zero_add, Nat.sub_zero, mod_self_w d.c hc, modSmall hc]
      exact ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩)

/-- Two rows with the same big row and outer lag zero lie in the same row block. -/
theorem block_inj (d : Dev) (hc : 0 < d.c) (P P' : Nat) (h1 : d.big P = d.big P')
    (h2 : (d.out P + (d.c - d.out P')) % d.c = 0) : P = P' :=
  Or.elim (Nat.lt_or_ge P d.mc)
    (fun h => Or.elim (Nat.lt_or_ge P' d.mc)
      (fun h' => by
        rw [(d.big_core P h).1, (d.big_core P' h').1] at h1
        rw [(d.big_core P h).2, (d.big_core P' h').2] at h2
        have e := lag_zero d.c (P % d.c) (P' % d.c) (rem_lt P d.c hc) (rem_lt P' d.c hc) h2
        have e3 : d.c * (P / d.c) + P % d.c = d.c * (P' / d.c) + P' % d.c := by rw [h1, e]
        exact (division P d.c hc).symm.trans (e3.trans (division P' d.c hc)))
      (fun h' => by
        rw [(d.big_core P h).1, (d.big_border P' h').1] at h1
        exact absurd (div_lt_of_lt_mul hc h)
          (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right d.m _) (Nat.le_of_eq h1.symm)))))
    (fun h => Or.elim (Nat.lt_or_ge P' d.mc)
      (fun h' => by
        rw [(d.big_border P h).1, (d.big_core P' h').1] at h1
        exact absurd (div_lt_of_lt_mul hc h')
          (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right d.m _) (Nat.le_of_eq h1))))
      (fun h' => by
        rw [(d.big_border P h).1, (d.big_border P' h').1] at h1
        exact (putBack h).symm.trans ((congrArg (· + d.mc) (cancelL d.m h1)).trans (putBack h'))))

theorem rb_core (d : Dev) (i : Nat) (h : i < d.mc * d.v) : d.rb i = i / d.v ∧ d.ro i = i % d.v :=
  ⟨ite_t h _ _, ite_t h _ _⟩

theorem rb_border (d : Dev) (i : Nat) (h : ¬ i < d.mc * d.v) :
    d.rb i = d.mc + (i - d.mc * d.v) ∧ d.ro i = 0 :=
  ⟨ite_f h _ _, ite_f h _ _⟩

/-- Every index below the order names a row block and a row inside it. -/
theorem row_ok (d : Dev) (hv : 0 < d.v) (i : Nat) (hi : i < d.order) :
    d.rb i < d.nrow ∧ d.ro i < d.v ∧ (d.mc ≤ d.rb i → d.ro i = 0) :=
  Or.elim (Nat.lt_or_ge i (d.mc * d.v))
    (fun h => by
      rw [(d.rb_core i h).1, (d.rb_core i h).2]
      exact ⟨Nat.lt_of_lt_of_le (div_lt_of_lt_mul hv h) (Nat.le_add_right _ _), rem_lt i d.v hv,
        fun hge => absurd (div_lt_of_lt_mul hv h) (Nat.not_lt_of_le hge)⟩)
    (fun h => by
      rw [(d.rb_border i (Nat.not_lt_of_le h)).1, (d.rb_border i (Nat.not_lt_of_le h)).2]
      exact ⟨Nat.add_lt_add_left (sub_lt_of h hi) d.mc, hv, fun _ => rfl⟩)

theorem row_inj (d : Dev) (hv : 0 < d.v) (i j : Nat) (h1 : d.rb i = d.rb j) (h2 : d.ro i = d.ro j) :
    i = j :=
  Or.elim (Nat.lt_or_ge i (d.mc * d.v))
    (fun h => Or.elim (Nat.lt_or_ge j (d.mc * d.v))
      (fun h' => by
        rw [(d.rb_core i h).1, (d.rb_core j h').1] at h1
        rw [(d.rb_core i h).2, (d.rb_core j h').2] at h2
        have e3 : d.v * (i / d.v) + i % d.v = d.v * (j / d.v) + j % d.v := by rw [h1, h2]
        exact (division i d.v hv).symm.trans (e3.trans (division j d.v hv)))
      (fun h' => by
        rw [(d.rb_core i h).1, (d.rb_border j (Nat.not_lt_of_le h')).1] at h1
        exact absurd (div_lt_of_lt_mul hv h)
          (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right d.mc _) (Nat.le_of_eq h1.symm)))))
    (fun h => Or.elim (Nat.lt_or_ge j (d.mc * d.v))
      (fun h' => by
        rw [(d.rb_border i (Nat.not_lt_of_le h)).1, (d.rb_core j h').1] at h1
        exact absurd (div_lt_of_lt_mul hv h')
          (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right d.mc _) (Nat.le_of_eq h1))))
      (fun h' => by
        rw [(d.rb_border i (Nat.not_lt_of_le h)).1, (d.rb_border j (Nat.not_lt_of_le h')).1] at h1
        exact (putBack h).symm.trans
          ((congrArg (· + d.mc * d.v) (cancelL d.mc h1)).trans (putBack h'))))

theorem UF_mod (d : Dev) (hc : 0 < d.c) (hv : 0 < d.v) (p p' τ t : Nat) :
    d.UF p p' τ t = d.UF p p' (τ % d.c) (t % d.v) :=
  sumTo_congr d.m (fun q _ => congrArg (fun x => pick (sameB (d.cls p q) (d.cls p' q)) x 0)
    (xc2_mod d.c d.v hc hv _ _ τ t))

theorem VF_mod (d : Dev) (hc : 0 < d.c) (hv : 0 < d.v) (p p' τ t : Nat) :
    d.VF p p' τ t = d.VF p p' (τ % d.c) (t % d.v) :=
  sumTo_congr d.m (fun q _ => congrArg (fun x => pick (diffB (d.cls p q) (d.cls p' q)) x 0)
    (xc2_mod d.c d.v hc hv _ _ τ t))

theorem chk_parts (d : Dev) (h : d.checkPackedVM = true) :
    d.sizeOk = true ∧ d.formsOk = true ∧ d.bcolOk = true ∧
      (∀ p' p, p' < d.m + d.b → p ≤ p' → d.patOk p p' = true) ∧
        (∀ P' P, P' < d.nrow → P ≤ P' → d.scal P P' = true) :=
  ⟨(both_true h).1, (both_true (both_true h).2).1, (both_true (both_true (both_true h).2).2).1,
    fun p' p hp' hle => allTo_get _ _ (allTo_get _ _
      (both_true (both_true (both_true (both_true h).2).2).2).1 p' hp') p (Nat.lt_succ_of_le hle),
    fun P' P hP' hle => allTo_get _ _ (allTo_get _ _
      (both_true (both_true (both_true (both_true h).2).2).2).2 P' hP') P (Nat.lt_succ_of_le hle)⟩

theorem two_two (x : Nat) : 2 * (x + x) = 4 * x :=
  (congrArg (2 * ·) (Nat.two_mul x).symm).trans (mulA 2 2 x).symm

/-- The inner product of two rows, row blocks in order, in the checker's own numbers,
    together with the two checks that speak about it. -/
theorem gram_checked (d : Dev) (h : d.checkPackedVM = true) (P g P' g' : Nat) (hle : P ≤ P')
    (hP' : P' < d.nrow) (hg : g < d.v) (hg' : g' < d.v) :
    sumTo d.order (fun j => d.rowf P g j * d.rowf P' g' j) =
        d.UF (d.big P) (d.big P') ((d.out P + (d.c - d.out P')) % d.c) ((g + (d.v - g')) % d.v) +
          d.bV (d.big P) (d.big P') ((d.out P + d.out P') % d.c) + d.bd P P' ∧
      d.uOk (d.big P) (d.big P') ((d.out P + (d.c - d.out P')) % d.c) = true ∧
      pick (Nat.beq P P') (d.diagS P (d.big P) ((d.out P + d.out P') % d.c))
        (d.offS P P' (d.big P) (d.big P') ((d.out P + (d.c - d.out P')) % d.c)
          ((d.out P + d.out P') % d.c)) = true := by
  have c := chk_parts d h
  have hv := (size_facts d c.1).1
  have hc := (size_facts d c.1).2.1
  have hP : P < d.nrow := Nat.lt_of_le_of_lt hle hP'
  have lr := d.lag_range hc P P' hle
  have pat := c.2.2.2.1 (d.big P') (d.big P) (d.big_lt hc P' hP') (d.big_le hc P P' hle)
  refine ⟨?_, (both_true (allTo_get _ _ pat _ lr.1)).2, c.2.2.2.2 P' P hP' hle⟩
  rw [d.gram_split hv hc P g P' g' (Nat.le_of_lt hg) (Nat.le_of_lt hg')
      (Nat.le_of_lt (d.out_lt hc P)) (Nat.le_of_lt (d.out_lt hc P')),
    d.UF_mod hc hv, d.VF_mod hc hv,
    d.vf_const c.1 c.2.1 (d.big P) (d.big P') _ _ (rem_lt _ d.c hc) (rem_lt _ d.v hv)
      (both_true (allTo_get _ _ pat _ lr.2)).1,
    ← d.bd_eq c.1 c.2.2.1 P P' hP hP']

/-- Two rows in different row blocks: four times the common ones plus the order is twice
    the two weights. -/
theorem pair_off (d : Dev) (h : d.checkPackedVM = true) (P g P' g' : Nat) (hle : P ≤ P')
    (hP' : P' < d.nrow) (hg : g < d.v) (hg' : g' < d.v) (hne : P ≠ P') :
    4 * sumTo d.order (fun j => d.rowf P g j * d.rowf P' g' j) + d.order =
      2 * (d.wt P + d.wt P') := by
  have c := chk_parts d h
  have hc := (size_facts d c.1).2.1
  have k := d.gram_checked h P g P' g' hle hP' hg hg'
  have hsc := k.2.2
  rw [k.1]
  cases hbq : Nat.beq P P' with
  | true => exact absurd (Nat.eq_of_beq_eq_true hbq) hne
  | false =>
    rw [hbq] at hsc
    cases hcnd : (Nat.beq (d.big P) (d.big P') &&
        Nat.beq ((d.out P + (d.c - d.out P')) % d.c) 0) with
    | true =>
      exact absurd (d.block_inj hc P P' (Nat.eq_of_beq_eq_true (both_true hcnd).1)
        (Nat.eq_of_beq_eq_true (both_true hcnd).2)) hne
    | false =>
      have hu : d.uFull (d.big P) (d.big P') ((d.out P + (d.c - d.out P')) % d.c) = true := by
        have t := k.2.1
        unfold uOk at t
        rw [hcnd] at t
        exact t
      rw [d.uf_const c.1 c.2.1 (d.big P) (d.big P') _ _ (rem_lt _ d.c hc)
        (rem_lt _ d.v (size_facts d c.1).1) hu]
      exact Nat.eq_of_beq_eq_true hsc

/-- Two different rows of one row block. -/
theorem pair_diag (d : Dev) (h : d.checkPackedVM = true) (P g g' : Nat) (hP : P < d.mc)
    (hg : g < d.v) (hg' : g' < d.v) (hne : g ≠ g') :
    4 * sumTo d.order (fun j => d.rowf P g j * d.rowf P g' j) + d.order =
      2 * (d.wt P + d.wt P) := by
  have c := chk_parts d h
  have hc := (size_facts d c.1).2.1
  have k := d.gram_checked h P g P g' (Nat.le_refl P)
    (Nat.lt_of_lt_of_le hP (Nat.le_add_right _ _)) hg hg'
  have hτ0 : (d.out P + (d.c - d.out P)) % d.c = 0 :=
    lag_self d.c (d.out P) hc (Nat.le_of_lt (d.out_lt hc P))
  have hl : d.uLow (d.big P) = true := by
    have t := k.2.1
    rw [hτ0] at t
    unfold uOk at t
    rw [beq_self, (d.cnt_core hc P hP).1] at t
    exact t
  have hsc := k.2.2
  rw [beq_self] at hsc
  have hd2 := (both_true hsc).2
  rw [show Nat.blt P d.mc = true from Nat.ble_eq_true_of_le hP] at hd2
  rw [k.1, hτ0, two_two]
  cases htu : (g + (d.v - g')) % d.v with
  | zero => exact absurd (lag_zero d.v g g' hg hg' htu) hne
  | succ t0 =>
    have hlt : t0 + 1 < d.v := by
      rw [← htu]
      exact rem_lt _ d.v (size_facts d c.1).1
    rw [d.uf_low c.1 c.2.1 (d.big P) t0 (d.v - (t0 + 1 + 1)) (lt_split hlt) hl]
    exact Nat.eq_of_beq_eq_true hd2

/-- The weight of a row: the checked weight of its row block. -/
theorem weight_eq (d : Dev) (h : d.checkPackedVM = true) (P g : Nat) (hP : P < d.nrow)
    (hg : g < d.v) : sumTo d.order (fun j => d.rowf P g j * d.rowf P g j) = d.wt P := by
  have c := chk_parts d h
  have hc := (size_facts d c.1).2.1
  have k := d.gram_checked h P g P g (Nat.le_refl P) hP hg hg
  have hsc := k.2.2
  rw [beq_self] at hsc
  rw [k.1, lag_self d.c (d.out P) hc (Nat.le_of_lt (d.out_lt hc P)),
    lag_self d.v g (size_facts d c.1).1 (Nat.le_of_lt hg), d.uf_top c.1 c.2.1]
  exact (Nat.eq_of_beq_eq_true (both_true hsc).1).symm

theorem rowf_le (d : Dev) (h : d.checkPackedVM = true) (P g j : Nat) (hP : P < d.nrow) :
    d.rowf P g j ≤ 1 := by
  have c := chk_parts d h
  unfold rowf
  exact Or.elim (Nat.lt_or_ge j (d.mc * d.v))
    (fun hj => by
      rw [ite_t hj]
      exact coef_le_of_digitsLe d.X 1 d.v _ _ (form_all d c.1 c.2.1 _).2.1)
    (fun hj => by
      rw [ite_f (Nat.not_lt_of_le hj)]
      exact coef_le_of_digitsLe d.X 1 d.b _ _
        (formChk_sound d.X d.b (d.bF P) 0 (d.bR P) (allTo_get _ d.nrow c.2.2.1 P hP)).1)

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

theorem bit_term {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    a * b + (1 - a) * (1 - b) + (a + b) = 1 + 2 * (a * b) :=
  Or.elim (bit_cases ha)
    (fun h0 => Or.elim (bit_cases hb) (fun h1 => by rw [h0, h1]) (fun h1 => by rw [h0, h1]))
    (fun h0 => Or.elim (bit_cases hb) (fun h1 => by rw [h0, h1]) (fun h1 => by rw [h0, h1]))

theorem bit_sq {a : Nat} (ha : a ≤ 1) : a * a = a :=
  Or.elim (bit_cases ha) (fun h0 => by rw [h0]) (fun h0 => by rw [h0])

theorem agree_comm (n : Nat) (r s : Nat → Nat) : agree n r s = agree n s r :=
  sumTo_congr n (fun k _ => by rw [Nat.mul_comm (r k), Nat.mul_comm (1 - r k)])

/-- Agreements, weights and common ones of two rows of bits. -/
theorem agree_eq (n : Nat) (r s : Nat → Nat) (hr : ∀ k, k < n → r k ≤ 1)
    (hs : ∀ k, k < n → s k ≤ 1) :
    agree n r s + (sumTo n r + sumTo n s) = n + 2 * sumTo n (fun k => r k * s k) := by
  show sumTo n (fun k => r k * s k + (1 - r k) * (1 - s k)) + (sumTo n r + sumTo n s) = _
  rw [← sumTo_add r s n,
    ← sumTo_add (fun k => r k * s k + (1 - r k) * (1 - s k)) (fun k => r k + s k) n,
    sumTo_congr n (fun k hk => bit_term (hr k hk) (hs k hk)),
    sumTo_add (fun _ => 1) (fun k => 2 * (r k * s k)) n, sumTo_const 1 n, Nat.mul_one,
    sumTo_congr n (fun k _ => Nat.mul_comm 2 (r k * s k)),
    sumTo_mul_right (fun k => r k * s k) 2 n, Nat.mul_comm _ 2]

/-- M2. The orthogonality count: exactly half of the columns agree. -/
theorem half_of (A W n K : Nat) (h1 : A + W = n + 2 * K) (h2 : 4 * K + n = 2 * W) : 2 * A = n := by
  have e1 : 2 * A + 2 * W = 2 * n + 4 * K := by
    have t := congrArg (2 * ·) h1
    rw [Nat.mul_add, Nat.mul_add, ← mulA] at t
    exact t
  have e2 : 2 * A + n + 2 * W = n + n + 2 * W := by
    rw [Nat.add_right_comm, e1, Nat.add_assoc, h2, Nat.two_mul]
  exact Core.Word.cancelR n (Core.Word.cancelR (2 * W) e2)

namespace Dev

theorem rows_agree (d : Dev) (h : d.checkPackedVM = true) (P g P' g' : Nat) (hle : P ≤ P')
    (hP' : P' < d.nrow) (hg : g < d.v) (hg' : g' < d.v) (hbg : d.mc ≤ P → g = 0)
    (hbg' : d.mc ≤ P' → g' = 0) (hne : P = P' → g ≠ g') :
    2 * agree d.order (d.rowf P g) (d.rowf P' g') = d.order := by
  have hP : P < d.nrow := Nat.lt_of_le_of_lt hle hP'
  have w1 : sumTo d.order (d.rowf P g) = d.wt P :=
    (sumTo_congr d.order (fun j _ => (bit_sq (d.rowf_le h P g j hP)).symm)).trans
      (d.weight_eq h P g hP hg)
  have w2 : sumTo d.order (d.rowf P' g') = d.wt P' :=
    (sumTo_congr d.order (fun j _ => (bit_sq (d.rowf_le h P' g' j hP')).symm)).trans
      (d.weight_eq h P' g' hP' hg')
  have a := agree_eq d.order (d.rowf P g) (d.rowf P' g') (fun k _ => d.rowf_le h P g k hP)
    (fun k _ => d.rowf_le h P' g' k hP')
  rw [w1, w2] at a
  exact half_of _ _ _ _ a (Or.elim (Nat.eq_or_lt_of_le hle)
    (fun e => by
      subst e
      exact d.pair_diag h P g g'
        (Or.elim (Nat.lt_or_ge P d.mc) id
          (fun hge => absurd ((hbg hge).trans (hbg' hge).symm) (hne rfl))) hg hg' (hne rfl))
    (fun hlt => d.pair_off h P g P' g' hle hP' hg hg' (Nat.ne_of_lt hlt)))

/-- M3/M7. Acceptance by the checker implies that the whole array is a Hadamard matrix. -/
theorem checkPackedVM_sound (d : Dev) (h : d.checkPackedVM = true) : Hadamard d.order d.ent := by
  have hv := (size_facts d (chk_parts d h).1).1
  exact ⟨fun i j hi _ => d.rowf_le h (d.rb i) (d.ro i) j (d.row_ok hv i hi).1,
    fun i j hi hj hne => Or.elim (Nat.lt_or_ge (d.rb j) (d.rb i))
      (fun hlt => (congrArg (2 * ·) (agree_comm d.order (d.ent i) (d.ent j))).trans
        (d.rows_agree h (d.rb j) (d.ro j) (d.rb i) (d.ro i) (Nat.le_of_lt hlt) (d.row_ok hv i hi).1
          (d.row_ok hv j hj).2.1 (d.row_ok hv i hi).2.1 (d.row_ok hv j hj).2.2
          (d.row_ok hv i hi).2.2 (fun e e2 => hne (d.row_inj hv i j e.symm e2.symm))))
      (fun hge => d.rows_agree h (d.rb i) (d.ro i) (d.rb j) (d.ro j) hge (d.row_ok hv j hj).1
        (d.row_ok hv i hi).2.1 (d.row_ok hv j hj).2.1 (d.row_ok hv i hi).2.2
        (d.row_ok hv j hj).2.2 (fun e e2 => hne (d.row_inj hv i j e e2)))⟩

end Dev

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

/-- M6/M7. On the array of an accepted description, every run of the kernels accepts: for
    all words that hold its bits, all pairs of different rows. -/
theorem Dev.words_accept (d : Dev) (h : d.checkPackedVM = true) (nw : UInt64)
    (hn : nw.toNat = d.order) (h2 : 2 * d.order < 2 ^ 64) (Hw : Nat → Nat → UInt64)
    (hw : ∀ i j, i < d.order → j < d.order → (Hw i j).toNat = d.ent i j) :
    ∀ i j, i < d.order → j < d.order → i ≠ j →
      halfWord (agreeAcc (Hw i) (Hw j) d.order) nw = 1 := by
  have hH := d.checkPackedVM_sound h
  have hb : ∀ i j, i < d.order → j < d.order → (Hw i j).toNat ≤ 1 := fun i j hi hj =>
    Nat.le_trans (Nat.le_of_eq (hw i j hi hj)) (hH.1 i j hi hj)
  exact (words_hadamard d.order nw hn h2 Hw hb).mpr ⟨hb, fun i j hi hj hne => by
    have e : agree d.order (fun k => (Hw i k).toNat) (fun k => (Hw j k).toNat) =
        agree d.order (d.ent i) (d.ent j) :=
      sumTo_congr d.order (fun k hk => by
        show (Hw i k).toNat * (Hw j k).toNat + (1 - (Hw i k).toNat) * (1 - (Hw j k).toNat) = _
        rw [hw i k hi hk, hw j k hj hk])
    show 2 * agree d.order (fun k => (Hw i k).toNat) (fun k => (Hw j k).toNat) = d.order
    rw [e]
    exact hH.2 i j hi hj hne⟩

end Core.CspCert

-- [trism-project] entry Hadamard2396.lean

/-!
# Hadamard2396 — a Hadamard matrix of order 2396

The matrix is an array of 4 x 4 groups of blocks developed along an outer period 18 and
an inner period 33, with a border of width 20. One evaluation of the packed checker in the
kernel establishes that any two different rows agree in exactly half of the columns.
Order 2396 = 4 * 599: a bordered array of four sequences over a group of order 594 (outer 18, inner 33).
Data: Robert Hanson, "A Hadamard Matrix of Order 2396", 2026 (CC BY 4.0), rewritten as packed digits.
-/

namespace Hadamard2396

open Core.CspCert

noncomputable def cat (bits lo hi : Nat) : Nat := Nat.add lo (Nat.shiftLeft hi bits)

/-- The 89 inner sequences, 33 digits of 12 bits each. -/
noncomputable def forms : Nat :=
  cat 3072 (nat_lit 0x1000000001000001001001000001001000001001001001000000001001001001000000001000000000001001001000001000000001000000000001001001000001001000001000000000001001001000001000001000000001001001000000000000000000000001000001000001000001001000001001001001000000000001001000001001001000001000001000001000000001000000000000001001001000000001001000001001000000000001001001001001000000001000001000001000001001001001001001001000000000001001000000001000000001001001000000000000001000001001000000000001001001001001001001000001000001000001000000001000000000000001001001000000001000001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (
  cat 3072 (nat_lit 0x1001001001000001001000001001001000001000000000000001001000000000001001001001000001001000001000001000001000000001000000000000001001001000000001000001001000001000001000001000000001000000000000001001001000000001000000001001000000000001001001001000001000000001001001001000000001000000001001000001000001001001001000001001001001000001000001001000000001000001001001000000000001000001001000001001001000000000001000000001000001001001000000000001000001001000001001001000000000001000000001000001001001000000000001000000001000001001001000000000001000000000000000000000001001000000001000000001000000000000001001000001000000001000000000001000001000000001000000000000001001001000000001000000001001000000000001001001001001001001000001000001000001000000000001001000001001001000001) (
  cat 3072 (nat_lit 0x1000001000001000000001001001001001000000000001001000000001000000001001001000000000000000000000001000001000001000001001001000001001000000001001001001001000001001000001000001001001000001001000001000000001001001001000001000000000000000001001001000000001000000001001000000000001001001001000001001000001000001000001000000001001000000001001001000000000000001000000001000001000001000001001001001001001001000000000001001000000000001001000000001001001001001001001001000001000001001001000001001000001000000001001001001000001000000001001000000000001001001001001001001000001000001000001000000000000000000000001001001000000001001000000001000001000001000001001000001001001001000000000001001000000001000000001001001000000000000001000000001000001001001000001001000001001001001000) (
  cat 3072 (nat_lit 0x1000000001001001000000000000000000000001000001000001000001001000001001001001000000000001001000000001001001001000000000001001000001001000000001001001000000000000000000000001000001000001000001001001000001000000001000001001000001001000001001000000001000001001000001001000000001000001001000000001001001001000001000001000001000000000000000000000001001001000000001001000001001000000000001001001001001001000001001000000000000001000000001000000001001000000000000000000000000001000001000000000001000000001000000001001001000000000000001000000001000001000001000001001000001001001001000000000001001000000001000001001001000000000001000001001000001001001000000000001000000001000001001001000000000001000000000000000000001001001000000001000000001001000000000001001001001001001001) (
  cat 3072 (nat_lit 0x1001000001001000001000000000001000000001000000000000001001000000000000001000001001000000000000001001000001001000000001000001000000000000001000000000000001000001000000001001000000001000001001001000001001000001001001001000000001001001001001001001000001001001000001000000000000000000000001001001000000001000000001001000000000001001001001000001001000001000001000001000000000000001000000000001001001000001000000001000000000001001001000001000000001000000000001001001000001000001000001001001000000000001000000001000001001001000000000001000001001000001001001000000000001000000000000001000000000001000001001001001001000001000000000001000000001000000000000001001000000000000001000001001000000000001001001001001001001000001000001000001000000000000000000000001001001000000001) (
  cat 3072 (nat_lit 0x1000000001001000001001000001001000001000000001000001001000000001001000000000000000000000000001000001000000000001000000001000001001000000000000001000001001001000001000001000001000000000000000000000001001001000000001001000001001000000000001001001001000001000000001001001000000000000000000000001000001000001000001001001001001001001000000000001001000000001001000001000001000001000000001000000000000001001001000000001001000001001000000000001001001001000001001000001000000000001000000001000000000000001001000000000000001000000001000000000001000001001001001000000001001001000000000000001000000001000001000001000001001000001001001001000000000001001000001000000001000001000001000001001000001001001001000000000001001000001001000000001001001000000000000001000000001000000000001) (
  cat 3072 (nat_lit 0x1001001000000000000000000001000000000000001001000001000000001000000000001000001000000001000000000000000001001000000001001000001000000000001001001000001000000001000000000001001001000001001000001000000000001001001000001001000000001000001001001000001001001001001001001000000001001001001000001001000001001001000001000000000000000001000001000001000001001000001001001001000000000001001000000001000000001001001000000000000000000001000000000001001001000001001000001000000000001001001000001000000001000000000001001001000001000000000000000001001000000000000001000000001000000000001000001001001001001000001000000000001000000001000001001000000000001001001001000001001000001000001000001000000000000000000000001001001000000001000001000000001001000001000000001001000001001000) (
  cat 3072 (nat_lit 0x1001000001001000000000001001001001000001001000001000001000001000000001000000000000001001001000000001001001001001001000000000001001000001001000000001001001000000000000000000000001000001000001000001001000000000000000001001001000000001001000001001000000000001001001001001001001000001000001000001000000000001000000001001000000000000000001000000001000001000000000001000000001000001001000000000000001000001001001001001000000000001001000001001000000001001001000000000000001000000001000001000001000001001000000001001000000000001001001001000001001000001000001000001000000000000000000000001001001000000001001001000001001001000001000001001001001001001001001000000001001000001001000001001001001000000001000001000000001000001000001000001001001001001001001000000000001001000001001) (
  cat 3072 (nat_lit 0x1000000000000000000000001001000000000000001000000001000000000001000001001001000001000000000001001001000001001000001000000000001001001000001001000001000000000001001001000001001001000001001001000000000001000000001000001001001000000000001000001001000001001001000000000001000001001001001001000000001001001001000001001000001001001000001000000000000000001000001001001000001001000001000000001001001000000000000001000000001000001000001000001001001001001001001000000000001001000001000001001000000001000001001000000001000000001000001001000000001000000001000000001000001001000001000000000001000001000001000001001001001001001001000000000001001000000001000000001001001000000000000000000001000000001001001001000001001000001001000000001001001001001001001001000001000001001001000) (
  cat 3072 (nat_lit 0x1001001000001001000001001001001000000001001001001000000001001000000000001001001001001001001000001000001000001000000001000000000000001001001000000001001001000001001000001000000001000000001000000001001000001000000001000000001001000001000000001001000000001000001001001001000000001000001001000001001001000001000001001001001001001001001000000001001000000001000000001001001000000000000000000000001000001000001000001001001001001001001000000000001001000001001001001001000000000001001000000001000000001001001000000000000001000000001000001000001000001001000001001001001000000001001001001000001001000001001001000001000000001000000001000001001001000001001000000001001000001000001001001001000001001001001000001000001001000000001000000001001001001000000001000001001000001000000) (
  cat 3072 (nat_lit 0x1001000000000000001001000001000001000000000001000001000000000000000000000000001001000000001000000001000000000000001001000001000001001000001000001000001000000000000000000000001001001000000001000000001001000000000001001001001001001000001001001001000000001000001001000001001001000001000001001000001001001001001000000001001000000001001000001000000000001000000001000000000000001001000000000000000000000001000000000001000001001001001001001001000000000001001000001001000000001001001000000000000001000000001000001000001000001001001001000001001001000000000001000001001000001001001000000000001000001001000001001001000000000001000001000001000000000001001001000001001000001000000000001001001000001000000001000000000001001001000001001001001000001001001000001000000000000000001) (
  nat_lit 0x1000000000000001001000001000000001000000000001000001000000000000000000000000001001000000001001000000000000001001001000000001001000001001000000000001001001001000001001000001000001000001000000001000000000000001001000000000000001000000001000000000001000001001000001001000001000000000001000000001001000000001000001000000000000001000000000000001000001000000001001)))))))))))

/-- The same sequences in reverse order. -/
noncomputable def revs : Nat :=
  cat 3072 (nat_lit 0x1001001000001001000001001001000001000000001000000001000001001001000001001000001000001001001000000000001000001001000001001001000000000001000000001000001001001000000000001000001000001001000000000001001001001000001001000001000001000001000000000000000000000001001001000000001001001001001001000000000001001000001001000000001001001000000000000001000000001000001000001000001001001000000000000001001001000000001000000001001000000000001001001001001001001000001000001000001000000000001000000001001001000000000000001000000001000001000001000001001001001001001001000000000001001000001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (
  cat 3072 (nat_lit 0x1001001001000001001000001001001000001000000000001000000001001001000000000000001000000001000001000001000001001000001001001001000000000001001000000001001001001000000000001001000000001000000001001001000000000000001000000001000001000001000001001000000001001000001000001001001001000001001001001000001000001001000000001000000001001001001000000001001000001000000000001001001000001000000001000000000001001001000001001000001000000000001001001000001000000001000000000001001001000001000000001000000000001001001000001000000001000000000001001001000001001000000001000001000000000001000000001000001001000000000000001000000001000000001001000000000000000000000000001000001000001000001001001001001001001000000000001001000000001000000001001001000000000000000001001001001000000001) (
  cat 3072 (nat_lit 0x1001001000000000000001001001000001000001000001000000000000000000000001001001000000001000000001001000000000001001001001000001000001001001001000000001000001001000001001001000001000001001000001001001001001000000001001000001000000001000001000001000001001000001001001001000000000001001000000001000000001001001000000000000000000001001000000000001001001001001001001000001000001000001000000001000000000000001001001000000001000001000001001001001000000001000001001000001001001000001000001001001001001001001001000000001001000001001000000001001001000000000000000000000001000001000001000001001001001001001001000000000001001000001000000000000001001001000000001000000001001000000000001001001001000001001000001000001000001000000000000000001000001001001000001001000001001001001) (
  cat 3072 (nat_lit 0x1001000000000001001001001000001001000001000001000001000000000000000000000001001001000000001001001001000001000001000001000000000000000000000001001001000000001001000001001000000000001001001001001001000000001001000001000000001001000001001000001000000001001000001001000001001000001000000001000001001001001001000000000001001000001001000000001001001000000000000000000000001000001000001000001001000000001000000000001000001000000000000000000000000001001000000001000000001000000000000001001000001000000001001000000000001001001001000001001000001000001000001000000001000000000000001001001000000001000000001000000000001001001000001000000001000000000001001001000001001000001000000000001001001000001001000000001000001000001000001001001001001001001000000000001001000000001) (
  cat 3072 (nat_lit 0x1000000001000000000001000001001000001001000001000000000001000000001001000000001000001000000000000001000000000000001000001000000001001000001001000000000000001001000000000000001000001001001000001001001001001001001000000001001001001000001001000001001001000001000000000000000001000001000001000001001000001001001001000000000001001000000001000000001001001000000000000000001000001001001000000000001000000001000001001001000000000001000000001000001001001000000000001000000000001000000000001001001000001001000001000000000001001001000001000000001000000000001001001000001001000000000000001001000000000000001000000001000000000001000001001001001001000001000000000001000000000001000000001001001000000000000000000000001000001000001000001001001001001001001000000000001001) (
  cat 3072 (nat_lit 0x1000001001000001001000000001000001001000000001001000001000000000000001001000001000000001000000000001000001000000000000000000000000001001000000001000001001001001000000000001001000001001000000001001001000000000000000000000001000001000001000001001000000001001000000000001001001001001001001000001000001000001000000000000000000000001001001000000001000001001001001000000000001001000001001000000001001001000000000000001000000001000001000001000001001001001001000001000000000001000000001000000000000001001000000000000001000000001000000000001000001001001000001001000000000001001001001000001001000001000001000001000000001000000000000001001001000000001001000000000000001001001000000001001000001001000000000001001001001000001001000001000001000001000000001000000000000001001) (
  cat 3072 (nat_lit 0x1001000001000001000001000000001001000000001001000000000000000001000000001000001000000000001000000001000001001000000000000001000001001000001001001000000000001000001001000001001001000000000001000000001000001001001000000000001000000000000001000001001001000001001000001001001001000000001001001001001001001000001001001000001000000000000000000000001001001000000001000000001001000000000001001001001000001001000001000001000001000000000001000001001001000000000001000000001000001001001000000000001000001001000001001001000000000001000001000000001000000000001000001001001001001000001000000000001000000001000000000000001001000000000000000001000000001001001000000000000000000000001000001000001000001001000001001001001000000000001001000001000001000000001000001001000001001000001001) (
  cat 3072 (nat_lit 0x1000001001000000001001001000000000000001000000001000001000001000001001000001001001001000000000001001000000001001000001000001000001000000000000000000000001001001000000001001000001001000000000001001001001000000000001000001000001000001001001001001001001000000000001001000001001000000001001001000000000000001000001000000000000001001000001000000001000000000001000001000000001000000000000000001001000000001000001001000001000001000001000000001000000000000001001001000000001001000001001000000000001001001001001001000000001001001000000000000000000000001000001000001000001001000001001001001000000000001001000001000001000000001001001001000001001000001001000000001001001001001001001001000001000001001001000001000000000000000001001001000000001001000001001000000000001001001001001) (
  cat 3072 (nat_lit 0x1000000001000000000000001001000000000000000000000001000000000001000001001001001000001001001000000000001000001001000001001001000000000001000001001000001001001000000000001000001000001000000000001001001000001001000001000000000001001001000001000000001000000000001001001000001000001001000001001001000001000000000000000001000001001001000001001000001001001001000000001001001001001000001001000000000001001001001001001001000001000001000001000000001000000000000001001001000000001000001000001001000001000000001000000001000000001001000001000000001000000001001000001000000001001000000000000000000001001001000000001000000001001000000000001001001001001001001000001000001000001000000001001000001001001000001000001001001001001001001001000000001001000001001000001001001001000000) (
  cat 3072 (nat_lit 0x1001001000001000000000000000001000001001001000001001001001000000001001001000000000000001000000001000001000001000001001001001001001001000000000001001000000000001001000000001000001001000000001000000001000001001000000001000000001000000001000001001000001000000001001000000001001001001001001001001000001000001001001000001001000001000000001001001001000001001000001001000000000001001001001001001001000001000001000001000000000000000000000001001001000000001000001001000001000001000001000000001000000000000001001001000000001000000001001000000000001001001001000001001000001001001000001000000001000000001000001001001000001001000001001001001000000001001001001000001000000001001001001000000001000000001001000001000001001001001000001001001001000001000001001000001001001000001000) (
  cat 3072 (nat_lit 0x1000000000000001000001000000001000001000001001000000000000001000000001000000001001000000000000000000000000001000001000000000001000001001001001001000000000001001000000001000000001001001000000000000000000000001000001000001000001001000000001001000000001001001001001000001001000001000001001001000001001000001000000001001001001000001001001001000001000000000001000000000000000000000001001000000000000001000000001000000000001000001001001001001000001000001000001000000001000000000000001001001000000001001000001001000000000001001001001001000001000000000001001001000001001000001000000000001001001000001001000001000000000001001001000001001001000001001001000000000001000000001000001001001000000000001000001001000001001001000000000001000000001001001001000000001001001001000001001) (
  nat_lit 0x1001000000001001000000000000000000000000001000001000000000001000000001000001001000000000000001000001000000001000001000001000001001000001001001001000000000001001000001001000000001001001000000000000001000000001000000000001000001001000001001000001000000000001000000001000000000000001001000000000000001000001001000000000000001001000001001000000001000001000000000000)))))))))))

/-- The 33 families: a sequence index for each outer position. -/
noncomputable def fams : Nat :=
  cat 3072 (nat_lit 0x100100000000000100000100100000000100000100100000000100000100105605703d02903901f01303c05803c01301f03902903d05705605501005205300303400600e05401d05400e00603400305305201000200804c04904d04e04f05005100605105004f04e04d04904c00804b04704801900f01404903801704a01703804901400f01904804704603f04101104204304400404501804500404404304201104103f04003903a03b03c00603403d03e03f03e03d03400603c03b03a03903802a03503602c01800b02803700803702800b01802c03603502a00501b02f02b03003100a03203303403303200a03103002b02f01b02e02602702802902a02b00202c02d02c00202b02a02902802702602501d01e01f02002102202302400b02402302202102001f01e01d01c01401501601700b01801901a01b01a01901800b01701601501401300700d00e00f01001100500301200300501101000f00e00d00700c00300400500600700800900a00b00a009008007006005004003002) (
  cat 3072 (nat_lit 0x1000000001000001001000001001000000000001001001000000000001001001000000000001001000001001000000001000001001000000001000001001000000001000000001000001001000000001000001001000000001000001000001001000001000000001001000001000000001001000001000000001000000001001000001000000001001000001000000001001000000000001001001000000000001001001000000000001001001001001001000000000001001001000000000001001001000000000000001001001000000000001001001000000000001001001000000001000001000000001001000001000000001001000001000000001001001000001000000001001000001000000001001000001000000000001001000000001000001001000000001000001001000000001001000000000001001001000000000001001001000000000001001000000001001000001000000001001000001000000001001000001001000000001001000001000000001001000001000) (
  nat_lit 0x1000001000001000001000001000001000001000001000001000000001001001000000000001001001000000000001001001000001000001000001000001000001000001000001000001000001000001001000000001000001001000000001000001001000000001000000001000001001000000001000001))

/-- For each big row and group: twice the family plus the class. -/
noncomputable def desc : Nat :=
  nat_lit 0x3d04102904103703702104104104104102103f03703d02103303103503702f03503103702301d03502d02501b03102d03b02101f02703902902701f02b03903b02702d03b03901f01b01b03703301d01d03702f03503502d03303103102d02f01f02d01b02302702b02301b02902702502302101f01d01b00101801601401200101000e00c00a001008006004002001

/-- The border columns of each row block. -/
noncomputable def bcol : Nat :=
  cat 3072 (nat_lit 0x1001001001001001001001001001001001001001001001000000000000001001001001001000001000001000001000000000000000001001000000001001000000000000000000000001000001001000001000000000000000000000000000001001001001000000000000001001001001001001001001000000000000000001000001001000001000000000000000000000001001000000001001000000000000000001000001000001000001001001001001001001001001001001001001001001001001001001001001000000000000001001001001001000001000001000001000000000000000001001000000001001000000000000000000000001000001001000001000000000000000000000000000001001001001000000000000001001001001001001001001000000000000000001000001001000001000000000000000000000001001000000001001000000000000000001000001000001000001001001001001001001001001001001001001001001001001001001001001) (
  cat 3072 (nat_lit 0x1001001000000001000001000001001000000001001000001000001001000000001001000000000001001000000001001000000001000001000001001000000001001000000001001000001000001000000000001001000000001001001000000001001000001000000001001000001000001000001001000000000000001001001000000001001000000001000001000001001000000001000001001000001000000001000001000001001001000000000000001001001000000001000001000001001000000001001000001000001001000000001001000000000001001000000000000000001001001001001000001000001000001000000000000000001001000000001001000000000000000000000001000001001000001000000000000000000000000000001001001001000000000000001001001001001001001001000000000000000001000001001000001000000000000000000000001001000000001001000000000000000001000001000001000001001001001001) (
  cat 3072 (nat_lit 0x1000000000000000001000000001001001001000001000001000000001000000000001000001001001000000001000001001000000001001000000000001001001001000000000001001000000001000001000001001000000001001000000001001000001000001000000000001001000000001001001000000001001000001000000001001000001000001000001001000000000000001001001000000001001000000001000001000001001000000001000001001000001000000001000001000001001001000000000000001001001000000001000001000001001000000001001000001000001001000000001001000000000001001000000001001000000001000001000001001000000001001000000001001000001000001000000000001001000000001001001000000001001000001000000001001000001000001000001001000000000000001001001000000001001000000001000001000001001000000001000001001000001000000001000001000001001001000000) (
  cat 3072 (nat_lit 0x1001000000001001000000001000001001000001001001000001000000000000000001000000001001001001000001000001000000001000000000001000001001001000000001000001001000000001001000000000001001001001000000000000001001001000000000001000001001000001001001000000001000001001000000000000000001001000000000001000001001000001001001000001001000000001001000001000000001001001000000001001000000001001000000001000001001000001001001000001000000000000000001000000001001001001000001000001000000001000000000001000001001001000000001000001001000000001001000000000001001001001000000000000001001001000000000001000001001000001001001000000001000001001000000000000000001001000000000001000001001000001001001000001001000000001001000001000000001001001000000001001000000001001000000001000001001000001001001) (
  cat 3072 (nat_lit 0x1001001001001000000001001000001000000000000000001001000000001000001000000001000000001001001000001001000001000000000001000001000001000000001000000000001000001001001000001000001001000000000000001000000001000001000001001001001001001001000000000001000001000001001001001001000001000000000001000000001000001000001000001001001000000000000001000000001000000001001001001001001001001000000001001000001000000000000000001001000000001000001000000001000000001001001000001001000001000000000001000001000001000000001000000000001000001001001000001000001001000000000000001000000001000001000001001001001001001001000000000000001001001000000000001000001001000001001001000000001000001001000000000000000001001000000000001000001001000001001001000001001000000001001000001000000001001001000000) (
  cat 3072 (nat_lit 0x1000001001001000000000001000000001000000001000001001000001000001000000001000000000001000000000000001000001000000001001000001000001000000000000001001001000000000001000000000000001000000000001001000001000000001000001001000000001001001001001000001001001001001000001001001000001001000000000001000001000001001001001001000001000000000001000000001000001000001000001001001000000000000001000000001000000001001001001001001001001000000001001000001000000000000000001001000000001000001000000001000000001001001000001001000001000000000001000001000001000000001000000000001000001001001000001000001001000000000000001000000001000001000001001001001001001001000000000001000001000001001001001001000001000000000001000000001000001000001000001001001000000000000001000000001000000001001001) (
  cat 3072 (nat_lit 0x1001000000000001001000001000001001001000001001001000000001000001000000000000000001000001000000000001001001001001001001001001001000000000001000000000000000000001001001001001001000000000000000000001000001001001001000000001001000000000000001001001000001000001000000000001001000000001001000000000000000000001000000001000001001001000000001000000001000001001000000001000000001000000000000001000000000001001000000001001000001000000000001000001001001000000000001001001001000000001000001001000001000000000001001001001001000000000000001001001000001001001000001001000001001001001001001000001000001000000001001000000000001000000001000001001000001000001000000001001000001000001001000001001000000001001000001000001000001000001000000000001001001000000000001000000001001000001000) (
  nat_lit 0x1000001001001001000000000001000001001001001001001000001000000001001001001001000000001000000001001001000000000001000001001001001000001001000000)))))))

/-- The border columns in reverse order. -/
noncomputable def bcolR : Nat :=
  cat 3072 (nat_lit 0x1001001001001001001001001001001001001001001001000000000000000001000001000001000001001001001001000000000000000001000001001000001000000000000000000000001001000000001001001001001001000000000000001001001001000000000000000000000000000000000000000001000001001000001000000000000000001001001001001000001000001000001000000000000000001001000000001001000000001001001001001001001001001001001001001001001001001001001001000000000000000001000001000001000001001001001001000000000000000001000001001000001000000000000000000000001001000000001001001001001001000000000000001001001001000000000000000000000000000000000000000001000001001000001000000000000000001001001001001000001000001000001000000000000000001001000000001001000000001001001001001001001001001001001001001001001001001001001001) (
  cat 3072 (nat_lit 0x1001000000000000001001001000001000000001001000000000001001000000001001000001000001001000000001000001001000000001001000000001001000001000001000000001001000000001000001001000000001001001000000001001000000000001000001001000000001001001000000000000001001000001000001000001001000001000000001000001001000001000000001001000001000001000000001001000001000001000000001001001000000000000001001001000001000000001001000000000001001000000001001000001000001001000000001000000000000000001000001000001000001001001001001000000000000000001000001001000001000000000000000000000001001000000001001001001001001000000000000001001001001000000000000000000000000000000000000000001000001001000001000000000000000001001001001001000001000001000001000000000000000001001000000001001000000001001001001) (
  cat 3072 (nat_lit 0x1001000001000000001001001001000001000000000001000000001000001000001001001001000000000000001001001001000000000001001000000001001000001000000001000001001000000001001000000001001000001000001000000001001000000001000001001000000001001001000000001001000000000001000001001000000001001001000000000000001001000001000001000001001000001000000001000001001000001000000001001000001000001000000001001000001000001000000001001001000000000000001001001000001000000001001000000000001001000000001001000001000001001000000001000001001000000001001000000001001000001000001000000001001000000001000001001000000001001001000000001001000000000001000001001000000001001001000000000000001001000001000001000001001000001000000001000001001000001000000001001000001000001000000001001000001000001000000001) (
  cat 3072 (nat_lit 0x1001000001000000000000000001000001001001000001001000001000000001001001001000001000000000001000000001000001000001001001001000000000000001001001001000000000001001000000001001000001000000001000001000000001001001000001001000001000000000001001001000000001001001000001001000001000000000001001000000000000000001001000000001001000000001001001000000001000001001000000001001000001000000000000000001000001001001000001001000001000000001001001001000001000000000001000000001000001000001001001001000000000000001001001001000000000001001000000001001000001000000001000001000000001001001000001001000001000000000001001001000000001001001000001001000001000000000001001000000000000000001001000000001001000000001001001000000001000001001000000001001000001000000000000000001000001001001000) (
  cat 3072 (nat_lit 0x1001000000000000000001000001001000000001001001001001001000000000001000001001000001001001000000001000000001000001001001000001000001001001000001000000000001000000001000001000000000001001001001001001001000001000001000000001000000000000000001000000001000000000001000001001001001001000001000001000001001001000000001000000001000000000000001001001000001000001000000001001000000000000000001000001001000000001001001001001001000000000001000001001000001001001000000001000000001000001001001000001000001001001000001000000000001000000001000001000000000001001001001001001001000001000001000000001000000000000000001000000001001001000001001000001000000000001001001000000001001001000001001000001000000000001001000000000000000001001000000001001000000001001001000000001000001001000) (
  cat 3072 (nat_lit 0x1000000000001001001000001000000001000001000001000000000000001000000000001000000001000001000001001000001000000000001001001000000000000001000001000001001000000001000000001001000001000000001000001001000000000001000000000000000000001001000001001001000001001001001001000001001001001001000001000000001000000000001000001001001001001000001000001000001001001000000001000000001000000000000001001001000001000001000000001001000000000000000001000001001000000001001001001001001000000000001000001001000001001001000000001000000001000001001001000001000001001001000001000000000001000000001000001000000000001001001001001001001000001000001000000001000000000000000001000000001000000000001000001001001001001000001000001000001001001000000001000000001000000000000001001001000001000001) (
  cat 3072 (nat_lit 0x1001000000000001001000001001001000001000001000000000000000001000001000000001001001000001001000000000000001000000000001001001001001001001001001001000000001001001001000001000000000000000000001001001001001001000000001001000000000001000001000001001001000000000000001001000000000000001001001000001000000001000000000000000000001001000000000000001000000000000001000000001000000001001000001000000001000000000001001001000001000000000001000001001000000001001000001001001001001000000000001000001001000001000000001001001001001001001001001000001001000001001001000001001001000000000000000001001000001000000001000000000001001000000001000001000001000001001000000001001000001001000001000001001000000001000001001000000001000000000001001001000000000001000001000001000001001000000001) (
  nat_lit 0x1000001001001001001001000001000000000001001001001000001001000001000000000001001001000000001000000001001001001001000001000001000001001000000)))))))

/-- The weight of each row block. -/
noncomputable def wts : Nat :=
  nat_lit 0x4b14af4af4ad4af4af4ad4ab4ab4ad4b14b14ad4af4ad4ad4ab4ad4ab4b34954954954954954954954954954954954954954954954954954954cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4cd4934934934934934934934934934934934934934934934934934934b54b54b54b54b54c14b54b54b54b54b54c14b54b54b54b54b54c1

/-- The packed description of the array. -/
noncomputable def cert : Dev :=
  { w := 12, v := 33, c := 18, m := 4, b := 20, nf := 89, forms := forms, revs := revs,
    fams := fams, desc := desc, bcol := bcol, bcolR := bcolR, wts := wts }

/-- The checker accepts the description (evaluated in the kernel). -/
theorem accepted : cert.checkPackedVM = true := by decide +kernel

/-- M4. The array is a Hadamard matrix of order 2396. -/
theorem hadamard : Hadamard 2396 cert.ent := cert.checkPackedVM_sound accepted

/-- A Hadamard matrix of order 2396 exists. -/
theorem hadamard_exists : ∃ H : Nat → Nat → Nat, Hadamard 2396 H := ⟨cert.ent, hadamard⟩

/-- M1. As signs in any commutative ring, two different rows are orthogonal. -/
theorem orthogonal {α : Type} (R : Core.Algebra.CRing α) (i j : Nat) (hi : i < 2396) (hj : j < 2396)
    (hne : i ≠ j) :
    sumR R 2396 (fun k => R.mul (sgn R (cert.ent i k)) (sgn R (cert.ent j k))) = R.zero :=
  gram_zero R 2396 cert.ent hadamard i j hi hj hne

/-- M1. Every row has square norm the order. -/
theorem norm {α : Type} (R : Core.Algebra.CRing α) (i : Nat) (hi : i < 2396) :
    sumR R 2396 (fun k => R.mul (sgn R (cert.ent i k)) (sgn R (cert.ent i k))) = ofN R 2396 :=
  gram_diag R 2396 cert.ent hadamard i hi

/-- M6/M7. Every run of the two word kernels over words that hold the bits of the array
    accepts: all pairs of different rows. -/
theorem words_accept (Hw : Nat → Nat → UInt64)
    (hw : ∀ i j, i < 2396 → j < 2396 → (Hw i j).toNat = cert.ent i j) (i j : Nat) (hi : i < 2396)
    (hj : j < 2396) (hne : i ≠ j) : halfWord (agreeAcc (Hw i) (Hw j) 2396) 2396 = 1 :=
  cert.words_accept accepted 2396 rfl (by decide) Hw hw i j hi hj hne

end Hadamard2396
