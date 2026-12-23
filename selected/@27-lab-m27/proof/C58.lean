/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Pell dynamics with a sharp finite reserve

The signed norm has an additive form for any commutative semiring with
additive cancellation. Commands may vary in time. A live orbit coincides
with its unrestricted value precisely up to its last admissible index.
The controller preserves both capacities and then the full observation,
including its status, is exact for every initial word pair and every tape.

For units and a nonzero starting pair, the largest possible number of
actual changes over radicands at least two is 34. For two alone it is 25.
After rejection the last state is retained. The unlimited theorem about
positive solutions over the integers remains separate.
-/
set_option genCtorIdx false
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace StructuralKernelSupport
private theorem belowSum (n p : Nat) (hp : 0<p) : n<p+n := by
  calc n = 0+n := (Nat.zero_add n).symm
       _ < p+n := Nat.add_lt_add_right hp n
end StructuralKernelSupport

namespace SequenceKernelSupport
private def listRecExecutable.{u,v} {α : Type u} {C : List α → Sort v} (z : C [])
    (step : (a : α) → (t : List α) → C t → C (a::t)) (xs : List α) : C xs :=
  (measure (List.length (α := α))).wf.fix (C := C) (fun l => match l with
    | [] => fun _ => z
    | a :: t => fun recur => step a t (recur t (Nat.lt_succ_self t.length))) xs

@[implemented_by listRecExecutable] private noncomputable def listRecKernel : type_of% @List.rec := @List.rec
private theorem listRecForm : @List.rec = @listRecKernel := rfl
end SequenceKernelSupport

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 0

namespace CoinArithmetic

/-! ## 1. Natural numbers: the few laws that core proves only with extra assumptions -/
theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]
theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nmul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← nmul_assoc, Nat.mul_comm a b, nmul_assoc]
/-- commutative-semiring normalisation of a goal between natural numbers -/
macro "nring" : tactic => `(tactic| first | rfl | (simp only [-eq_self, Nat.mul_add, nadd_mul, Nat.mul_comm,
  nmul_left_comm, nmul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.zero_mul, Nat.mul_zero, Nat.one_mul,
  Nat.mul_one, Nat.zero_add, Nat.add_zero, Nat.two_mul]; first | done | rfl))
theorem nadd_cancel {a b : Nat} (k : Nat) (h : a + k = b + k) : a = b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.succ.inj h)
theorem nadd_le_cancel {a b : Nat} (k : Nat) (h : a + k ≤ b + k) : a ≤ b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
theorem nsub_add {a b : Nat} (h : a ≤ b) : b - a + a = b := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b => rw [Nat.succ_sub_succ, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

/-! ## 2. Integers as balanced pairs of naturals
`Rep x a b` says `x = a - b`.  Every ring and order law of `Int` used below is reduced to an
identity between natural numbers through this representation. -/
def pp : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0
def nn : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1
def Rep (x : Int) (a b : Nat) : Prop := pp x + b = nn x + a
theorem rep_self (x : Int) : Rep x (pp x) (nn x) := Nat.add_comm _ _
theorem eq_of_parts {x y : Int} (h : pp x + nn y = pp y + nn x) : x = y := by
  cases x with
  | ofNat m =>
    cases y with | ofNat n => exact congrArg Int.ofNat h | negSucc n => exact Nat.noConfusion h
  | negSucc m =>
    cases y with
    | ofNat n => exact Nat.noConfusion h.symm
    | negSucc n =>
      have h' : m + 1 = n + 1 := by rw [← Nat.zero_add (m + 1), ← Nat.zero_add (n + 1)]; exact h.symm
      rw [Nat.succ.inj h']
theorem rep_eq {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) (e : a + d = c + b) :
    x = y := by
  apply eq_of_parts; apply nadd_cancel (b + c)
  calc pp x + nn y + (b + c) = (pp x + b) + (nn y + c) := by nring
    _ = (nn x + a) + (pp y + d) := by rw [hx, ← hy]
    _ = (pp y + nn x) + (a + d) := by nring
    _ = (pp y + nn x) + (c + b) := by rw [e]
    _ = pp y + nn x + (b + c) := by nring
theorem reposition {x : Int} {a b c d : Nat} (h : Rep x a b) (e : a + d = c + b) : Rep x c d := by
  apply nadd_cancel (a + b)
  calc pp x + d + (a + b) = (pp x + b) + (a + d) := by nring
    _ = (nn x + a) + (c + b) := by rw [h, e]
    _ = nn x + c + (a + b) := by nring
theorem rep_subNatNat (a b : Nat) : Rep (Int.subNatNat a b) a b := by
  induction a generalizing b with
  | zero =>
    cases b with | zero => rfl | succ b => show 0 + (b + 1) = (b + 1) + 0; rw [Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero =>
      have e : Int.subNatNat (a + 1) 0 = Int.ofNat (a + 1) := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
      rw [e]; show a + 1 + 0 = 0 + (a + 1); rw [Nat.zero_add]
    | succ b =>
      have e : Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
        unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      rw [e]; exact congrArg Nat.succ (ih b)
theorem rep_negOfNat (a : Nat) : Rep (Int.negOfNat a) 0 a := by
  cases a with | zero => rfl | succ a => show 0 + (a + 1) = (a + 1) + 0; rw [Nat.zero_add]
theorem rep_ofNat (a : Nat) : Rep (Int.ofNat a) a 0 := (Nat.zero_add a).symm
theorem rep_add_self (x y : Int) : Rep (x + y) (pp x + pp y) (nn x + nn y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact rep_ofNat (m + n)
    | negSucc n =>
      exact reposition (rep_subNatNat m (n + 1)) (by show m + (0 + (n + 1)) = m + 0 + (n + 1); nring)
  | negSucc m =>
    cases y with
    | ofNat n =>
      exact reposition (rep_subNatNat n (m + 1)) (by show n + (m + 1 + 0) = 0 + n + (m + 1); nring)
    | negSucc n =>
      show 0 + (m + 1 + (n + 1)) = (m + n + 1 + 1) + (0 + 0); nring
theorem rep_add {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x + y) (a + c) (b + d) := by
  apply reposition (rep_add_self x y); apply nadd_cancel (b + d)
  calc pp x + pp y + (b + d) + (b + d) = (pp x + b) + (pp y + d) + (b + d) := by nring
    _ = (nn x + a) + (nn y + c) + (b + d) := by rw [hx, hy]
    _ = a + c + (nn x + nn y) + (b + d) := by nring
theorem rep_neg_self (x : Int) : Rep (-x) (nn x) (pp x) := by
  cases x with | ofNat m => exact rep_negOfNat m | negSucc m => show m + 1 + 0 = 0 + (m + 1); rw [Nat.zero_add]
theorem rep_neg {x : Int} {a b : Nat} (h : Rep x a b) : Rep (-x) b a :=
  reposition (rep_neg_self x) (h.symm.trans (Nat.add_comm _ _))
theorem rep_mul_self (x y : Int) :
    Rep (x * y) (pp x * pp y + nn x * nn y) (pp x * nn y + nn x * pp y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => show m * n + (m * 0 + 0 * n) = 0 + (m * n + 0 * 0); nring
    | negSucc n =>
      exact reposition (rep_negOfNat (m * (n + 1)))
        (by show 0 + (m * (n + 1) + 0 * 0) = m * 0 + 0 * (n + 1) + m * (n + 1); nring)
  | negSucc m =>
    cases y with
    | ofNat n =>
      exact reposition (rep_negOfNat ((m + 1) * n))
        (by show 0 + (0 * 0 + (m + 1) * n) = 0 * n + (m + 1) * 0 + (m + 1) * n; nring)
    | negSucc n =>
      exact reposition (rep_ofNat ((m + 1) * (n + 1)))
        (by show (m + 1) * (n + 1) + (0 * (n + 1) + (m + 1) * 0) = 0 * 0 + (m + 1) * (n + 1) + 0; nring)
theorem rep_split {x : Int} {a b : Nat} (h : Rep x a b) : ∃ k, a = pp x + k ∧ b = nn x + k := by
  cases x with
  | ofNat m =>
    refine ⟨b, ?_, (Nat.zero_add b).symm⟩; have h' : m + b = 0 + a := h; rw [Nat.zero_add] at h'; exact h'.symm
  | negSucc m =>
    refine ⟨a, (Nat.zero_add a).symm, ?_⟩; have h' : 0 + b = m + 1 + a := h; rw [Nat.zero_add] at h'; exact h'
theorem rep_mul {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x * y) (a * c + b * d) (a * d + b * c) := by
  obtain ⟨k, ha, hb⟩ := rep_split hx; obtain ⟨l, hc, hd⟩ := rep_split hy; apply reposition (rep_mul_self x y)
  rw [ha, hb, hc, hd]; nring

/-! ### Ring laws of `Int` -/
theorem add_comm (x y : Int) : x + y = y + x := rep_eq (rep_add_self x y) (rep_add_self y x) (by nring)
theorem add_assoc (x y z : Int) : x + y + z = x + (y + z) :=
  rep_eq (rep_add (rep_add_self x y) (rep_self z)) (rep_add (rep_self x) (rep_add_self y z)) (by nring)
theorem add_zero (x : Int) : x + 0 = x := Int.add_zero x
theorem zero_add (x : Int) : 0 + x = x := (add_comm 0 x).trans (add_zero x)
theorem add_left_comm (x y z : Int) : x + (y + z) = y + (x + z) := by rw [← add_assoc, add_comm x y, add_assoc]
theorem neg_add_cancel (x : Int) : -x + x = 0 := rep_eq (rep_add (rep_neg_self x) (rep_self x)) (rep_ofNat 0) (by nring)
theorem add_neg_cancel (x : Int) : x + -x = 0 := (add_comm _ _).trans (neg_add_cancel x)
theorem sub_def (x y : Int) : x - y = x + -y := rfl
theorem mul_comm (x y : Int) : x * y = y * x := rep_eq (rep_mul_self x y) (rep_mul_self y x) (by nring)
theorem mul_assoc (x y z : Int) : x * y * z = x * (y * z) :=
  rep_eq (rep_mul (rep_mul_self x y) (rep_self z)) (rep_mul (rep_self x) (rep_mul_self y z)) (by nring)
theorem mul_add (x y z : Int) : x * (y + z) = x * y + x * z :=
  rep_eq (rep_mul (rep_self x) (rep_add_self y z)) (rep_add (rep_mul_self x y) (rep_mul_self x z)) (by nring)
theorem add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]
theorem mul_one (x : Int) : x * 1 = x := rep_eq (rep_mul (rep_self x) (rep_ofNat 1)) (rep_self x) (by nring)
theorem one_mul (x : Int) : 1 * x = x := (mul_comm 1 x).trans (mul_one x)
theorem mul_zero (x : Int) : x * 0 = 0 := Int.mul_zero x
theorem zero_mul (x : Int) : 0 * x = 0 := (mul_comm 0 x).trans (mul_zero x)
theorem mul_left_comm (x y z : Int) : x * (y * z) = y * (x * z) := by rw [← mul_assoc, mul_comm x y, mul_assoc]
theorem neg_mul (x y : Int) : -x * y = -(x * y) :=
  rep_eq (rep_mul (rep_neg_self x) (rep_self y)) (rep_neg (rep_mul_self x y)) (by nring)
theorem neg_add (x y : Int) : -(x + y) = -x + -y :=
  rep_eq (rep_neg (rep_add_self x y)) (rep_add (rep_neg_self x) (rep_neg_self y)) (by nring)
theorem eq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  rw [← add_zero x, ← neg_add_cancel y, ← add_assoc, ← sub_def, h, zero_add]

/-! ### Order of `Int` through balanced pairs -/
theorem nonneg_rep {x : Int} {a b : Nat} (h : Rep x a b) : Int.NonNeg x ↔ b ≤ a := by
  constructor
  · intro hx
    cases hx with
    | mk n =>
      have h' : n + b = 0 + a := h; rw [Nat.zero_add] at h'; exact h' ▸ Nat.le_add_left b n
  · intro hab
    cases x with
    | ofNat n => exact Int.NonNeg.mk n
    | negSucc n =>
      have h' : 0 + b = n + 1 + a := h; rw [Nat.zero_add] at h'; have : n + 1 + a ≤ 0 + a := h' ▸ (Nat.zero_add a).symm ▸ hab
      exact absurd (nadd_le_cancel a this) (Nat.not_succ_le_zero n)
theorem le_rep {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    x ≤ y ↔ a + d ≤ c + b := by
  have h := nonneg_rep (rep_add hy (rep_neg hx)); constructor
  · intro hle; have := h.mp hle; rw [Nat.add_comm d a] at this; exact this
  · intro hle; apply h.mpr; rw [Nat.add_comm d a]; exact hle
theorem lt_rep {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    x < y ↔ a + d + 1 ≤ c + b := by
  have h := le_rep (rep_add hx (rep_ofNat 1)) hy; constructor
  · intro hlt; have := h.mp hlt; rw [Nat.add_zero, Nat.add_right_comm] at this; exact this
  · intro hle; apply h.mpr; rw [Nat.add_zero, Nat.add_right_comm]; exact hle
theorem le_refl (x : Int) : x ≤ x := (le_rep (rep_self x) (rep_self x)).mpr (Nat.le_refl _)
theorem le_trans {x y z : Int} (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z := by
  have a := (le_rep (rep_self x) (rep_self y)).mp h₁; have b := (le_rep (rep_self y) (rep_self z)).mp h₂
  apply (le_rep (rep_self x) (rep_self z)).mpr; apply nadd_le_cancel (pp y + nn y); have := Nat.add_le_add a b
  calc pp x + nn z + (pp y + nn y) = pp x + nn y + (pp y + nn z) := by nring
    _ ≤ pp y + nn x + (pp z + nn y) := this
    _ = pp z + nn x + (pp y + nn y) := by nring
theorem le_antisymm {x y : Int} (h₁ : x ≤ y) (h₂ : y ≤ x) : x = y :=
  rep_eq (rep_self x) (rep_self y)
    (Nat.le_antisymm ((le_rep (rep_self x) (rep_self y)).mp h₁) ((le_rep (rep_self y) (rep_self x)).mp h₂))
theorem add_le_add {x y z w : Int} (h₁ : x ≤ y) (h₂ : z ≤ w) : x + z ≤ y + w := by
  apply (le_rep (rep_add (rep_self x) (rep_self z)) (rep_add (rep_self y) (rep_self w))).mpr
  have := Nat.add_le_add ((le_rep (rep_self x) (rep_self y)).mp h₁) ((le_rep (rep_self z) (rep_self w)).mp h₂)
  calc pp x + pp z + (nn y + nn w) = pp x + nn y + (pp z + nn w) := by nring
    _ ≤ pp y + nn x + (pp w + nn z) := this
    _ = pp y + pp w + (nn x + nn z) := by nring
theorem lt_irrefl (x : Int) : ¬ x < x := fun h =>
  Nat.not_succ_le_self _ ((lt_rep (rep_self x) (rep_self x)).mp h)
theorem le_of_lt {x y : Int} (h : x < y) : x ≤ y :=
  (le_rep (rep_self x) (rep_self y)).mpr (Nat.le_of_succ_le ((lt_rep (rep_self x) (rep_self y)).mp h))
theorem lt_of_not_le {x y : Int} (h : ¬ x ≤ y) : y < x :=
  (lt_rep (rep_self y) (rep_self x)).mpr
    (Nat.succ_le_of_lt (Nat.lt_of_not_le (fun k => h ((le_rep (rep_self x) (rep_self y)).mpr k))))
theorem not_le_of_lt {x y : Int} (h : x < y) : ¬ y ≤ x := fun k =>
  lt_irrefl x (by
    have a := (lt_rep (rep_self x) (rep_self y)).mp h; have b := (le_rep (rep_self y) (rep_self x)).mp k
    apply (lt_rep (rep_self x) (rep_self x)).mpr; apply nadd_le_cancel (pp y + nn y); have := Nat.add_le_add a b
    calc pp x + nn x + 1 + (pp y + nn y) = pp x + nn y + 1 + (pp y + nn x) := by nring
      _ ≤ pp y + nn x + (pp x + nn y) := this
      _ = pp x + nn x + (pp y + nn y) := by nring)
theorem lt_of_lt_of_le {x y z : Int} (h₁ : x < y) (h₂ : y ≤ z) : x < z := le_trans h₁ h₂
theorem lt_of_le_of_lt {x y z : Int} (h₁ : x ≤ y) (h₂ : y < z) : x < z := by
  have := add_le_add h₁ (le_refl 1); exact le_trans this h₂
theorem add_lt_add_of_lt_of_le {x y z w : Int} (h₁ : x < y) (h₂ : z ≤ w) : x + z < y + w := by
  have := add_le_add h₁ h₂; show x + z + 1 ≤ y + w; rw [add_assoc, add_comm z 1, ← add_assoc]; exact this
theorem nonneg_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n := (le_rep (rep_ofNat 0) (rep_ofNat n)).mpr (Nat.zero_le _)
theorem pos_ofNat_succ (n : Nat) : (0 : Int) < Int.ofNat (n + 1) :=
  (lt_rep (rep_ofNat 0) (rep_ofNat (n + 1))).mpr (Nat.succ_le_succ (Nat.zero_le _))
theorem nonneg_cases {x : Int} (h : 0 ≤ x) : ∃ n : Nat, x = Int.ofNat n := by
  cases x with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc n =>
    have := (le_rep (rep_ofNat 0) (rep_self (Int.negSucc n))).mp h; exact absurd this (Nat.not_succ_le_zero _)
theorem pos_cases {x : Int} (h : 0 < x) : ∃ n : Nat, x = Int.ofNat (n + 1) := by
  cases x with
  | ofNat n =>
    cases n with | zero => exact absurd h (lt_irrefl 0) | succ n => exact ⟨n, rfl⟩
  | negSucc n =>
    have := (lt_rep (rep_ofNat 0) (rep_self (Int.negSucc n))).mp h; exact absurd this (Nat.not_succ_le_zero _)
theorem mul_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  obtain ⟨m, rfl⟩ := nonneg_cases hx; obtain ⟨n, rfl⟩ := nonneg_cases hy; exact nonneg_ofNat (m * n)
theorem mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨m, rfl⟩ := pos_cases hx; obtain ⟨n, rfl⟩ := pos_cases hy; show (0 : Int) < Int.ofNat ((m + 1) * (n + 1))
  rw [Nat.mul_succ]; exact pos_ofNat_succ _
theorem neg_pos_of_neg {x : Int} (h : x < 0) : 0 < -x :=
  (lt_rep (rep_ofNat 0) (rep_neg (rep_self x))).mpr
    (by have := (lt_rep (rep_self x) (rep_ofNat 0)).mp h
        rw [Nat.zero_add, Nat.add_zero] at this; rw [Nat.zero_add, Nat.add_zero]; exact this)
theorem le_of_sub_nonneg {x y : Int} (h : 0 ≤ y - x) : x ≤ y := by
  have := add_le_add h (le_refl x); rwa [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at this
theorem sub_pos_of_lt {x y : Int} (h : x < y) : 0 < y - x := by
  have := add_lt_add_of_lt_of_le h (le_refl (-x)); rwa [add_neg_cancel] at this
theorem lt_of_sub_pos {x y : Int} (h : 0 < y - x) : x < y := by
  have := add_lt_add_of_lt_of_le h (le_refl x); rwa [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at this
theorem add_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by have := add_le_add hx hy; rwa [add_zero] at this
theorem add_pos_of_pos_of_nonneg {x y : Int} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have := add_lt_add_of_lt_of_le hx hy; rwa [add_zero] at this
theorem lt_or_ge (x y : Int) : x < y ∨ y ≤ x :=
  match Int.decLe y x with
  | .isTrue h => .inr h
  | .isFalse h => .inl (lt_of_not_le h)

/-! ## 3. A reflective normaliser for commutative-ring identities over `Int`
An expression tree `Ex` is normalised to a sorted list of monomials with nonzero coefficients.
`ring_ok` is the soundness theorem; its hypothesis is a closed Boolean computation that the
kernel evaluates.  Expression trees are produced by instance search (`Reify`). -/
inductive Ex where
  | var (i : Nat)
  | cst (k : Int)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
  | pow (a : Ex) (n : Nat)

private def Ex.recExecutable : type_of% @CoinArithmetic.Ex.rec := by
  intro C case0 case1 case2 case3 case4 case5 case6 x
  exact (measure (fun t : CoinArithmetic.Ex => sizeOf t)).wf.fix (C := C) (fun q => match q with
    | .var v0 => fun _ => case0 v0
    | .cst v0 => fun _ => case1 v0
    | .add v0 v1 => fun recur => case2 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.add v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.add.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _)))) (recur v1 (by change sizeOf v1 < sizeOf (.add v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.add.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v1) _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)))))
    | .sub v0 v1 => fun recur => case3 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.sub v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.sub.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _)))) (recur v1 (by change sizeOf v1 < sizeOf (.sub v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.sub.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v1) _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)))))
    | .mul v0 v1 => fun recur => case4 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.mul v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.mul.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _)))) (recur v1 (by change sizeOf v1 < sizeOf (.mul v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.mul.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v1) _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)))))
    | .neg v0 => fun recur => case5 v0 (recur v0 (by change sizeOf v0 < sizeOf (.neg v0 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.neg.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0))))
    | .pow v0 v1 => fun recur => case6 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.pow v0 v1 : CoinArithmetic.Ex); rw [CoinArithmetic.Ex.pow.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _))))) x

@[implemented_by Ex.recExecutable] private noncomputable def Ex.recKernel : type_of% @CoinArithmetic.Ex.rec := @CoinArithmetic.Ex.rec
private theorem Ex.recForm : @CoinArithmetic.Ex.rec = @Ex.recKernel := rfl
/-- `x ^ n` by structural recursion -/
noncomputable def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow x n * x

private def ipowKernelExecutable : type_of% @CoinArithmetic.ipow :=
  (show { g : type_of% @CoinArithmetic.ipow // @Eq (type_of% @CoinArithmetic.ipow) (@g) (@CoinArithmetic.ipow) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.ipow Nat.brecOn Nat.brecOn.go CoinArithmetic.ipow._f
      rfl).val
attribute [implemented_by ipowKernelExecutable] CoinArithmetic.ipow
noncomputable def Ex.eval (ρ : Nat → Int) : Ex → Int
  | .var i => ρ i
  | .cst k => k
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .neg a => -(a.eval ρ)
  | .pow a n => ipow (a.eval ρ) n

private def evalKernelExecutable : type_of% @CoinArithmetic.Ex.eval :=
  (show { g : type_of% @CoinArithmetic.Ex.eval // @Eq (type_of% @CoinArithmetic.Ex.eval) (@g) (@CoinArithmetic.Ex.eval) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.Ex.eval CoinArithmetic.Ex.brecOn CoinArithmetic.Ex.brecOn.go CoinArithmetic.Ex.eval._f
      rw [CoinArithmetic.Ex.recForm] <;> rfl).val
attribute [implemented_by evalKernelExecutable] CoinArithmetic.Ex.eval
noncomputable def meval (ρ : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: m => ρ i * meval ρ m

private def mevalKernelExecutable : type_of% @CoinArithmetic.meval :=
  (show { g : type_of% @CoinArithmetic.meval // @Eq (type_of% @CoinArithmetic.meval) (@g) (@CoinArithmetic.meval) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.meval List.brecOn List.brecOn.go CoinArithmetic.meval._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by mevalKernelExecutable] CoinArithmetic.meval
noncomputable def minsert (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => bif Nat.ble i j then i :: j :: m else j :: minsert i m

private def minsertKernelExecutable : type_of% @CoinArithmetic.minsert :=
  (show { g : type_of% @CoinArithmetic.minsert // @Eq (type_of% @CoinArithmetic.minsert) (@g) (@CoinArithmetic.minsert) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.minsert List.brecOn List.brecOn.go CoinArithmetic.minsert._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by minsertKernelExecutable] CoinArithmetic.minsert
noncomputable def mmul : List Nat → List Nat → List Nat
  | [], n => n
  | i :: m, n => minsert i (mmul m n)

private def mmulKernelExecutable : type_of% @CoinArithmetic.mmul :=
  (show { g : type_of% @CoinArithmetic.mmul // @Eq (type_of% @CoinArithmetic.mmul) (@g) (@CoinArithmetic.mmul) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.mmul List.brecOn List.brecOn.go CoinArithmetic.mmul._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by mmulKernelExecutable] CoinArithmetic.mmul
noncomputable def meq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: m, j :: n => Nat.beq i j && meq m n

private def meqKernelExecutable : type_of% @CoinArithmetic.meq :=
  (show { g : type_of% @CoinArithmetic.meq // @Eq (type_of% @CoinArithmetic.meq) (@g) (@CoinArithmetic.meq) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.meq List.brecOn List.brecOn.go CoinArithmetic.meq._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by meqKernelExecutable] CoinArithmetic.meq
noncomputable def mlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => Nat.blt i j || (Nat.beq i j && mlt m n)

private def mltKernelExecutable : type_of% @CoinArithmetic.mlt :=
  (show { g : type_of% @CoinArithmetic.mlt // @Eq (type_of% @CoinArithmetic.mlt) (@g) (@CoinArithmetic.mlt) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.mlt List.brecOn List.brecOn.go CoinArithmetic.mlt._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by mltKernelExecutable] CoinArithmetic.mlt
def isZ : Int → Bool
  | .ofNat .zero => true
  | .ofNat (.succ _) => false
  | .negSucc _ => false
abbrev Poly := List (Int × List Nat)
noncomputable def peval (ρ : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: p => c * meval ρ m + peval ρ p

private def pevalKernelExecutable : type_of% @CoinArithmetic.peval :=
  (show { g : type_of% @CoinArithmetic.peval // @Eq (type_of% @CoinArithmetic.peval) (@g) (@CoinArithmetic.peval) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.peval List.brecOn List.brecOn.go CoinArithmetic.peval._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pevalKernelExecutable] CoinArithmetic.peval
noncomputable def pins (c : Int) (m : List Nat) : Poly → Poly
  | [] => bif isZ c then [] else [(c, m)]
  | (d, n) :: p =>
    bif mlt m n then (bif isZ c then (d, n) :: p else (c, m) :: (d, n) :: p)
    else bif meq m n then (bif isZ (c + d) then p else (c + d, n) :: p)
    else (d, n) :: pins c m p

private def pinsKernelExecutable : type_of% @CoinArithmetic.pins :=
  (show { g : type_of% @CoinArithmetic.pins // @Eq (type_of% @CoinArithmetic.pins) (@g) (@CoinArithmetic.pins) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.pins List.brecOn List.brecOn.go CoinArithmetic.pins._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pinsKernelExecutable] CoinArithmetic.pins
noncomputable def padd : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: p, q => pins c m (padd p q)

private def paddKernelExecutable : type_of% @CoinArithmetic.padd :=
  (show { g : type_of% @CoinArithmetic.padd // @Eq (type_of% @CoinArithmetic.padd) (@g) (@CoinArithmetic.padd) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.padd List.brecOn List.brecOn.go CoinArithmetic.padd._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by paddKernelExecutable] CoinArithmetic.padd
noncomputable def pneg : Poly → Poly
  | [] => []
  | (c, m) :: p => (-c, m) :: pneg p

private def pnegKernelExecutable : type_of% @CoinArithmetic.pneg :=
  (show { g : type_of% @CoinArithmetic.pneg // @Eq (type_of% @CoinArithmetic.pneg) (@g) (@CoinArithmetic.pneg) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.pneg List.brecOn List.brecOn.go CoinArithmetic.pneg._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pnegKernelExecutable] CoinArithmetic.pneg
noncomputable def pmulT (c : Int) (m : List Nat) : Poly → Poly → Poly
  | [], acc => acc
  | (d, n) :: q, acc => pins (c * d) (mmul m n) (pmulT c m q acc)

private def pmulTKernelExecutable : type_of% @CoinArithmetic.pmulT :=
  (show { g : type_of% @CoinArithmetic.pmulT // @Eq (type_of% @CoinArithmetic.pmulT) (@g) (@CoinArithmetic.pmulT) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.pmulT List.brecOn List.brecOn.go CoinArithmetic.pmulT._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pmulTKernelExecutable] CoinArithmetic.pmulT
noncomputable def pmul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => pmulT c m q (pmul p q)

private def pmulKernelExecutable : type_of% @CoinArithmetic.pmul :=
  (show { g : type_of% @CoinArithmetic.pmul // @Eq (type_of% @CoinArithmetic.pmul) (@g) (@CoinArithmetic.pmul) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.pmul List.brecOn List.brecOn.go CoinArithmetic.pmul._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pmulKernelExecutable] CoinArithmetic.pmul
noncomputable def ppow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => pmul (ppow p n) p

private def ppowKernelExecutable : type_of% @CoinArithmetic.ppow :=
  (show { g : type_of% @CoinArithmetic.ppow // @Eq (type_of% @CoinArithmetic.ppow) (@g) (@CoinArithmetic.ppow) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.ppow Nat.brecOn Nat.brecOn.go CoinArithmetic.ppow._f
      rfl).val
attribute [implemented_by ppowKernelExecutable] CoinArithmetic.ppow
noncomputable def norm : Ex → Poly
  | .var i => [(1, [i])]
  | .cst k => pins k [] []
  | .add a b => padd (norm a) (norm b)
  | .sub a b => padd (norm a) (pneg (norm b))
  | .mul a b => pmul (norm a) (norm b)
  | .neg a => pneg (norm a)
  | .pow a n => ppow (norm a) n

private def normKernelExecutable : type_of% @CoinArithmetic.norm :=
  (show { g : type_of% @CoinArithmetic.norm // @Eq (type_of% @CoinArithmetic.norm) (@g) (@CoinArithmetic.norm) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.norm CoinArithmetic.Ex.brecOn CoinArithmetic.Ex.brecOn.go CoinArithmetic.norm._f
      rw [CoinArithmetic.Ex.recForm] <;> rfl).val
attribute [implemented_by normKernelExecutable] CoinArithmetic.norm
def isNil : Poly → Bool
  | [] => true
  | _ :: _ => false
theorem isZ_eq {c : Int} (h : isZ c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact Bool.noConfusion h
  | negSucc n => exact Bool.noConfusion h
theorem meq_eq {m n : List Nat} (h : meq m n = true) : m = n := by
  induction m generalizing n with
  | nil => cases n with
    | nil => rfl
    | cons j n => exact Bool.noConfusion h
  | cons i m ih => cases n with
    | nil => exact Bool.noConfusion h
    | cons j n =>
      have h' : (Nat.beq i j && meq m n) = true := h
      cases hb : Nat.beq i j with
      | false => rw [hb] at h'; exact Bool.noConfusion h'
      | true => rw [hb] at h'; rw [Nat.eq_of_beq_eq_true hb, ih h']
theorem meval_minsert (ρ : Nat → Int) (i : Nat) (m : List Nat) :
    meval ρ (minsert i m) = ρ i * meval ρ m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    show meval ρ (bif Nat.ble i j then i :: j :: m else j :: minsert i m) = _
    cases Nat.ble i j with | true => rfl | false => show ρ j * meval ρ (minsert i m) = _; rw [ih, mul_left_comm]; rfl
theorem meval_mmul (ρ : Nat → Int) (m n : List Nat) : meval ρ (mmul m n) = meval ρ m * meval ρ n := by
  induction m with
  | nil => exact (one_mul _).symm
  | cons i m ih =>
    show meval ρ (minsert i (mmul m n)) = (ρ i * meval ρ m) * meval ρ n; rw [meval_minsert, ih, mul_assoc]
theorem peval_pins (ρ : Nat → Int) (c : Int) (m : List Nat) (p : Poly) :
    peval ρ (pins c m p) = c * meval ρ m + peval ρ p := by
  induction p with
  | nil =>
    show peval ρ (bif isZ c then [] else [(c, m)]) = _
    cases hz : isZ c with | true => rw [isZ_eq hz, zero_mul]; rfl | false => rfl
  | cons t p ih =>
    obtain ⟨d, n⟩ := t
    show peval ρ (bif mlt m n then (bif isZ c then (d, n) :: p else (c, m) :: (d, n) :: p)
      else bif meq m n then (bif isZ (c + d) then p else (c + d, n) :: p)
      else (d, n) :: pins c m p) = _
    cases mlt m n with
    | true =>
      cases hz : isZ c with
      | true =>
        show peval ρ ((d, n) :: p) = c * meval ρ m + peval ρ ((d, n) :: p); rw [isZ_eq hz, zero_mul, zero_add]
      | false => rfl
    | false =>
      cases he : meq m n with
      | true =>
        rw [meq_eq he]
        cases hz : isZ (c + d) with
        | true =>
          show peval ρ p = c * meval ρ n + (d * meval ρ n + peval ρ p)
          rw [← add_assoc, ← add_mul, isZ_eq hz, zero_mul, zero_add]
        | false =>
          show (c + d) * meval ρ n + peval ρ p = c * meval ρ n + (d * meval ρ n + peval ρ p); rw [add_mul, add_assoc]
      | false =>
        show d * meval ρ n + peval ρ (pins c m p) = c * meval ρ m + (d * meval ρ n + peval ρ p); rw [ih, add_left_comm]
theorem peval_padd (ρ : Nat → Int) (p q : Poly) : peval ρ (padd p q) = peval ρ p + peval ρ q := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons t p ih =>
    obtain ⟨c, m⟩ := t; show peval ρ (pins c m (padd p q)) = _; rw [peval_pins, ih, ← add_assoc]; rfl
theorem peval_pneg (ρ : Nat → Int) (p : Poly) : peval ρ (pneg p) = -peval ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, m⟩ := t; show -c * meval ρ m + peval ρ (pneg p) = -(c * meval ρ m + peval ρ p); rw [ih, neg_mul, neg_add]
theorem peval_pmulT (ρ : Nat → Int) (c : Int) (m : List Nat) (q acc : Poly) :
    peval ρ (pmulT c m q acc) = c * meval ρ m * peval ρ q + peval ρ acc := by
  induction q with
  | nil => show peval ρ acc = c * meval ρ m * 0 + peval ρ acc; rw [mul_zero, zero_add]
  | cons t q ih =>
    obtain ⟨d, n⟩ := t
    show peval ρ (pins (c * d) (mmul m n) (pmulT c m q acc)) =
      c * meval ρ m * (d * meval ρ n + peval ρ q) + peval ρ acc
    rw [peval_pins, ih, meval_mmul, mul_add, add_assoc]
    have e : c * d * (meval ρ m * meval ρ n) = c * meval ρ m * (d * meval ρ n) := by
      rw [mul_assoc, mul_assoc, mul_left_comm d]
    rw [e]
theorem peval_pmul (ρ : Nat → Int) (p q : Poly) : peval ρ (pmul p q) = peval ρ p * peval ρ q := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons t p ih =>
    obtain ⟨c, m⟩ := t; show peval ρ (pmulT c m q (pmul p q)) = (c * meval ρ m + peval ρ p) * peval ρ q
    rw [peval_pmulT, ih, add_mul]
theorem peval_ppow (ρ : Nat → Int) (p : Poly) (n : Nat) : peval ρ (ppow p n) = ipow (peval ρ p) n := by
  induction n with
  | zero => show 1 * 1 + 0 = 1; rfl
  | succ n ih => show peval ρ (pmul (ppow p n) p) = _; rw [peval_pmul, ih]; rfl
theorem peval_norm (ρ : Nat → Int) (e : Ex) : peval ρ (norm e) = e.eval ρ := by
  induction e with
  | var i => show 1 * (ρ i * 1) + 0 = ρ i; rw [add_zero, mul_one, one_mul]
  | cst k => show peval ρ (pins k [] []) = k; rw [peval_pins]; show k * 1 + 0 = k; rw [add_zero, mul_one]
  | add a b iha ihb => show peval ρ (padd _ _) = _; rw [peval_padd, iha, ihb]; rfl
  | sub a b iha ihb => show peval ρ (padd _ _) = _; rw [peval_padd, peval_pneg, iha, ihb]; rfl
  | mul a b iha ihb => show peval ρ (pmul _ _) = _; rw [peval_pmul, iha, ihb]; rfl
  | neg a iha => show peval ρ (pneg _) = _; rw [peval_pneg, iha]; rfl
  | pow a n iha => show peval ρ (ppow _ n) = _; rw [peval_ppow, iha]; rfl
theorem ring_ok (ρ : Nat → Int) (a b : Ex) (h : isNil (norm (.sub a b)) = true) : a.eval ρ = b.eval ρ := by
  apply eq_of_sub_eq_zero; have e := peval_norm ρ (.sub a b)
  revert e h
  cases norm (.sub a b) with | nil => intro _ e; exact e.symm | cons t p => intro h; exact Bool.noConfusion h

/-! ### Reification by instance search -/
noncomputable def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

private def nthKernelExecutable : type_of% @CoinArithmetic.nth :=
  (show { g : type_of% @CoinArithmetic.nth // @Eq (type_of% @CoinArithmetic.nth) (@g) (@CoinArithmetic.nth) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta CoinArithmetic.nth List.brecOn List.brecOn.go CoinArithmetic.nth._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by nthKernelExecutable] CoinArithmetic.nth
class Find (l : List Int) (x : Int) (i : outParam Nat) : Prop where
  ok : nth l i = x
instance findHead (x : Int) (l : List Int) : Find (x :: l) x 0 := ⟨rfl⟩
instance findTail (x y : Int) (l : List Int) (i : Nat) [f : Find l x i] : Find (y :: l) x (i + 1) := ⟨f.ok⟩
class Reify (l : List Int) (x : Int) (e : outParam Ex) : Prop where
  ok : e.eval (nth l) = x
instance (priority := 10) reifyLit (l : List Int) (x : Int) : Reify l x (.cst x) := ⟨rfl⟩
instance (priority := high) reifyAtom (l : List Int) (x : Int) (i : Nat) [f : Find l x i] :
    Reify l x (.var i) := ⟨f.ok⟩
instance reifyAdd (l : List Int) (a b : Int) (ea eb : Ex) [ra : Reify l a ea] [rb : Reify l b eb] :
    Reify l (a + b) (.add ea eb) := ⟨by show ea.eval (nth l) + eb.eval (nth l) = a + b; rw [ra.ok, rb.ok]⟩
instance reifySub (l : List Int) (a b : Int) (ea eb : Ex) [ra : Reify l a ea] [rb : Reify l b eb] :
    Reify l (a - b) (.sub ea eb) := ⟨by show ea.eval (nth l) - eb.eval (nth l) = a - b; rw [ra.ok, rb.ok]⟩
instance reifyMul (l : List Int) (a b : Int) (ea eb : Ex) [ra : Reify l a ea] [rb : Reify l b eb] :
    Reify l (a * b) (.mul ea eb) := ⟨by show ea.eval (nth l) * eb.eval (nth l) = a * b; rw [ra.ok, rb.ok]⟩
instance reifyNeg (l : List Int) (a : Int) (ea : Ex) [ra : Reify l a ea] :
    Reify l (-a) (.neg ea) := ⟨by show -(ea.eval (nth l)) = -a; rw [ra.ok]⟩
/-- `ring_eq l rfl` proves a commutative-ring identity whose atoms are listed in `l`. -/
theorem ring_eq (l : List Int) {a b : Int} {ea eb : Ex} [ra : Reify l a ea] [rb : Reify l b eb]
    (h : isNil (norm (.sub ea eb)) = true) : a = b := by
  rw [← ra.ok, ← rb.ok]; exact ring_ok _ ea eb h

end CoinArithmetic

namespace Pell
open CoinArithmetic
private theorem members {β : Type} {a z : β} {l : List β} : z∈a::l ↔ z=a ∨ z∈l :=
  ⟨fun h => by cases h with | head => exact .inl rfl | tail _ h => exact .inr h,
   fun h => h.elim (fun e => e ▸ List.Mem.head _) (List.Mem.tail _)⟩
private theorem appendMem {β : Type} {a : β} (l r : List β) : a∈l++r ↔ a∈l ∨ a∈r := by
  induction l with
  | nil => exact ⟨Or.inr,fun h => h.elim (fun v => nomatch v) id⟩
  | cons b l ih =>
    constructor
    · intro h; cases members.mp h with
      | inl e => exact .inl (members.mpr (.inl e))
      | inr k => exact (ih.mp k).elim (fun k => .inl (.tail _ k)) Or.inr
    · intro h; cases h with
      | inr v => exact .tail _ (ih.mpr (.inr v))
      | inl v => cases members.mp v with | inl e => exact members.mpr (.inl e) | inr k => exact .tail _ (ih.mpr (.inl k))
private theorem appendSize {β : Type} (l r : List β) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons b l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem rangeLoop (n : Nat) (l : List Nat) (x : Nat) : x∈List.range.loop n l ↔ x<n ∨ x∈l := by
  induction n generalizing l with
  | zero => exact ⟨Or.inr,fun h => h.elim (fun v => (Nat.not_lt_zero _ v).elim) id⟩
  | succ n ih =>
    change x∈List.range.loop n (n::l) ↔ _
    constructor
    · intro h; cases (ih _).mp h with
      | inl v => exact .inl (Nat.lt_succ_of_lt v)
      | inr v => exact (members.mp v).elim (fun e => .inl (e ▸ Nat.lt_succ_self _)) Or.inr
    · intro h; apply (ih _).mpr; cases h with
      | inr v => exact .inr (.tail _ v)
      | inl v => exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v)).elim Or.inl (fun e => .inr (members.mpr (.inl e)))
private theorem rangeMem {x n : Nat} : x ∈ List.range n ↔ x<n :=
  ⟨fun h => ((rangeLoop n [] x).mp h).elim id (fun e => nomatch e),fun k => (rangeLoop n [] x).mpr (.inl k)⟩
private theorem appendLeft {A : Type} {x : A} {l : List A} (r : List A) (h : x∈l) : x∈l++r := by
  induction h with | head => exact .head _ | tail _ _ ih => exact .tail _ ih
private theorem appendRight {A : Type} {x : A} {r : List A} (l : List A) (h : x∈r) : x∈l++r := by
  induction l with | nil => exact h | cons _ l ih => exact .tail _ ih
private theorem enterFlat {A B : Type} (f : A → List B) {x : A} {y : B} {l : List A}
    (h : x∈l) (hy : y∈f x) : y∈l.flatMap f := by
  induction h with | head => exact appendLeft _ hy | tail a _ ih => exact appendRight (f a) ih
private theorem addP {a b : Int} (h : 0<a) (k : 0<b) : 0<a+b := add_pos_of_pos_of_nonneg h (le_of_lt k)
private theorem enough {a : Int} (h : 0<a) : 1≤a := by obtain ⟨j,e⟩:=pos_cases h; rw [e]; exact (le_rep (rep_ofNat 1) (rep_ofNat _)).mpr (Nat.succ_le_succ (Nat.zero_le _))
private theorem unequal {a b : Int} (h : a<b) : a≠b := fun e => lt_irrefl _ (e ▸ h)
private theorem sideN {a b : Int} (h : ¬a<b) : b≤a := (lt_or_ge a b).elim (fun v => (h v).elim) id

def norm (D x y : Int) := x^2-D*y^2
private theorem sq (x : Int) : x^2=x*x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (congrArg (fun t => t*n) (Nat.one_mul n))
  | negSucc n => exact congrArg Int.ofNat (congrArg (fun t => t*(n+1)) (Nat.one_mul (n+1)))
private theorem grow {a b k : Int} (h : a<b) (hk : 0<k) : a*k<b*k :=
  lt_of_sub_pos ((show b*k-a*k=(b-a)*k from ring_eq [a,b,k] rfl).symm ▸ mul_pos (sub_pos_of_lt h) hk)
private theorem nonnegRight (x : Int) {v : Int} (h : 0≤v) : x≤x+v :=
  le_of_sub_nonneg ((show x+v-x=v from ring_eq [x,v] rfl).symm ▸ h)
theorem brahmagupta (D a b c d : Int) :
    norm D (a*c+D*b*d) (a*d+b*c) = norm D a b * norm D c d := by
  simp only [-eq_self,norm,sq]; exact ring_eq [D,a,b,c,d] rfl
theorem above {D a b : Int} (hD : 0≤D) (ha : 1<a) (hb : 0<b)
    (unit : norm D a b=1) (N : Nat) : ∃ x y : Int,N<x ∧ 0<y ∧ norm D x y=1 := by
  have ap:=lt_of_le_of_lt (by decide : (0:Int)≤1) ha
  induction N with
  | zero => exact ⟨a,b,ap,hb,unit⟩
  | succ N ih =>
    obtain ⟨x,y,hx,hy,h⟩:=ih
    have xp:=lt_of_le_of_lt (nonneg_ofNat N) hx
    have more:=grow ha xp; rw [one_mul] at more
    have extra:=mul_nonneg (mul_nonneg hD (le_of_lt hb)) (le_of_lt hy)
    refine ⟨a*x+D*b*y,a*y+b*x,lt_of_le_of_lt (show Int.ofNat (N+1)≤x from hx) (lt_of_lt_of_le more (nonnegRight _ extra)),addP (mul_pos ap hy) (mul_pos hb xp),?_⟩
    rw [brahmagupta,unit,h]; rfl
theorem sqrtTwo (N : Nat) : ∃ x y : Int, N < x ∧ 0 < y ∧ x^2 - 2*y^2 = 1 :=
  above (a := 3) (b := 2) (by decide) (by decide) (by decide) (by decide) N

/- Consecutive columns straddle the two signs of the quadratic form. Adding the
columns changes the basis without changing its discriminant. -/
private structure Form where
  a : Int
  b : Int
  c : Int

private abbrev turn (t : Form) := t.a + 2*t.b - t.c
private def next (t : Form) : Form :=
  if 0 < turn t then ⟨turn t, t.b-t.c, t.c⟩ else ⟨t.a, t.b+t.a, -turn t⟩
private def back (t : Form) : Form :=
  if 0 < t.a-2*t.b-t.c then ⟨t.a-2*t.b-t.c, t.b+t.c, t.c⟩
  else ⟨t.a, t.b-t.a, t.c+2*t.b-t.a⟩
private def valid (D : Int) (t : Form) := 0 < t.a ∧ 0 < t.c ∧ t.b*t.b+t.a*t.c = D

private theorem feq {a b c d e f : Int} (x : a=d) (y : b=e) (z : c=f) :
    Form.mk a b c=Form.mk d e f := by cases x; cases y; cases z; rfl
private instance : DecidableEq Form := fun x y =>
  if h : x.a=y.a then if k : x.b=y.b then if l : x.c=y.c then
    isTrue (by cases x; cases y; exact feq h k l)
  else isFalse (fun e => l (congrArg Form.c e)) else isFalse (fun e => k (congrArg Form.b e)) else isFalse (fun e => h (congrArg Form.a e))
private theorem ite_pos {α : Type} {p : Prop} [inst : Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x :=
  match inst with | isTrue _ => rfl | isFalse hn => False.elim (hn h)
private theorem ite_neg {α : Type} {p : Prop} [inst : Decidable p] {x y : α} (h : ¬ p) :
    (if p then x else y) = y :=
  match inst with | isTrue hp => False.elim (h hp) | isFalse _ => rfl

private theorem advance {D : Int} (ns : ∀ k, D ≠ k*k) {t : Form} (v : valid D t) :
    valid D (next t) ∧ back (next t) = t := by
  obtain ⟨a,b,c⟩ := t
  change 0 < a ∧ 0 < c ∧ b*b+a*c = D at v
  obtain ⟨ha,hc,disc⟩ := v
  have edge : a+2*b-c ≠ 0 := by
    intro zero
    apply ns (a+b)
    rw [← disc, (eq_of_sub_eq_zero zero).symm]
    exact ring_eq [a,b,c] rfl
  if sign : 0 < a+2*b-c then
    have undo : 0 < a+2*b-c-2*(b-c)-c := (show a+2*b-c-2*(b-c)-c=a from ring_eq [a,b,c] rfl).symm ▸ ha
    dsimp only [next, turn]
    rw [ite_pos (inst := _) sign]
    dsimp only [back, valid]
    rw [ite_pos (inst := _) undo]
    refine ⟨⟨sign, hc, by rw [← disc]; exact ring_eq [a,b,c] rfl⟩, ?_⟩
    exact feq (ring_eq [a,b,c] rfl) (ring_eq [a,b,c] rfl) rfl
  else
    have undo : ¬ 0 < a-2*(b+a)- -(a+2*b-c) := by
      rw [show a-2*(b+a)- -(a+2*b-c)= -c from ring_eq [a,b,c] rfl]
      intro v; have z:=neg_pos_of_neg (x:=-c) (by exact lt_of_sub_pos ((show 0-(-c)=c from ring_eq [c] rfl).symm ▸ hc)); exact (not_le_of_lt (lt_of_sub_pos ((show 0-(-c)=c from ring_eq [c] rfl).symm ▸ hc))) (le_of_lt v)
    have neg := lt_of_not_le (fun h => edge (le_antisymm (sideN sign) h))
    dsimp only [next, turn]
    rw [ite_neg (inst := _) sign]
    dsimp only [back, valid]
    rw [ite_neg (inst := _) undo]
    refine ⟨⟨ha, neg_pos_of_neg neg, by rw [← disc]; exact ring_eq [a,b,c] rfl⟩, ?_⟩
    exact feq rfl (ring_eq [a,b,c] rfl) (ring_eq [a,b,c] rfl)

private noncomputable def forms (D : Int) : Nat → Form
  | 0 => ⟨1,0,D⟩
  | n+1 => next (forms D n)

private theorem validForms {D : Int} (pos : 0 < D) (ns : ∀ k, D ≠ k*k) (n : Nat) :
    valid D (forms D n) := by
  induction n with
  | zero => exact ⟨(by decide : 0 < (1:Int)), pos, by change (0:Int)*0+1*D=D; exact ring_eq [D] rfl⟩
  | succ _ ih => exact (advance ns ih).1

private theorem findMem {α : Type} (P : α → Prop) [DecidablePred P] :
    (l : List α) → (∃ t ∈ l, P t) ∨ (∀ t ∈ l, ¬ P t)
  | [] => .inr (fun _ h => nomatch h)
  | a :: l =>
    if pa : P a then .inl ⟨a, .head _, pa⟩
    else match findMem P l with
      | .inl ⟨t, ht, pt⟩ => .inl ⟨t, .tail _ ht, pt⟩
      | .inr hn => .inr fun t ht pt =>
        (members.mp ht).elim (fun e => pa (e ▸ pt)) (fun m => hn t m pt)

private theorem collision {α : Type} [DecidableEq α] (f : Nat → α) (N : Nat) (box : List α)
    (big : box.length < N) (fits : ∀ i, i < N → f i ∈ box) :
    ∃ i j, i < j ∧ j < N ∧ f i = f j := by
  induction N generalizing box with
  | zero => exact False.elim (Nat.not_lt_zero _ big)
  | succ n ih =>
    rcases findMem (fun i => f i = f n) (List.range n) with ⟨i, hi, eqn⟩ | hn
    · exact ⟨i,n,rangeMem.mp hi,Nat.lt_succ_self _,eqn⟩
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem (fits n (Nat.lt_succ_self _))
      obtain ⟨i,j,hij,hj,e⟩ := ih (l++r) (by
        rw [appendSize] at big ⊢
        exact Nat.lt_of_succ_lt_succ big) (by
        intro i hi
        have mem:=fits i (Nat.lt_trans hi (Nat.lt_succ_self _))
        apply (appendMem l r).mpr
        exact ((appendMem _ _).mp mem).elim Or.inl (fun m => (members.mp m).elim (fun e => False.elim (hn i (rangeMem.mpr hi) e)) Or.inr))
      exact ⟨i,j,hij,Nat.lt_succ_of_lt hj,e⟩

private theorem loop {D : Nat} (pos : 0<(D:Int)) (ns : ∀ k : Int,(D:Int)≠k*k) :
    ∃ n, forms D (n+1)=forms D 0 := by
  let side:=List.range (D+1)
  let pair (x y z : Nat) := [Form.mk x y z, Form.mk x (-(y:Int)) z]
  let box:=side.flatMap (fun (x : Nat) => side.flatMap (fun (y : Nat) => side.flatMap (fun (z : Nat) => pair x y z)))
  have fits (i : Nat) : forms D i ∈ box := by
    have v:=validForms pos ns i
    generalize e : forms (D:Int) i=t at v ⊢
    obtain ⟨a,b,c⟩:=t; obtain ⟨ha,hc,disc⟩:=v; change b*b+a*c=(D:Int) at disc
    obtain ⟨j,ej⟩:=pos_cases ha; obtain ⟨k,ek⟩:=pos_cases hc
    change a=Int.ofNat (j+1) at ej; change c=Int.ofNat (k+1) at ek; rw [ej,ek] at disc ⊢
    have place (m : Nat) (val : m*m+(j+1)*(k+1)=D) (index : Form) (mem : index∈pair (j+1) m (k+1)) : index∈box := by
      have aj : j+1≤D := Nat.le_trans (Nat.le_add_left _ _) (val ▸ Nat.le_add_left _ _)
      have ck : k+1≤D := Nat.le_trans (Nat.le_add_left _ _) ((Nat.mul_comm (j+1) (k+1)) ▸ (val ▸ Nat.le_add_left _ _))
      have mm : m≤m*m := by cases m with | zero => exact Nat.le_refl _ | succ m => exact Nat.le_add_left _ _
      have bm:=Nat.le_trans mm (val ▸ Nat.le_add_right _ _)
      exact enterFlat _ (rangeMem.mpr (Nat.lt_succ_of_le aj)) (enterFlat _ (rangeMem.mpr (Nat.lt_succ_of_le bm)) (enterFlat _ (rangeMem.mpr (Nat.lt_succ_of_le ck)) mem))
    cases b with
    | ofNat b => exact place b (Int.ofNat.inj disc) _ (.head _)
    | negSucc b => exact place (b+1) (Int.ofNat.inj disc) _ (.tail _ (.head _))
  obtain ⟨i,j,hi,_,z⟩:=collision (forms D) (box.length+1) box (Nat.lt_succ_self _) (fun k _ => fits k)
  have cancel (i k : Nat) : forms D i=forms D (i+k) → forms D 0=forms D k := by
    induction i with
    | zero => rw [Nat.zero_add]; exact id
    | succ i ih =>
      rw [Nat.succ_add]; intro h
      exact ih ((advance ns (validForms pos ns i)).2.symm.trans ((congrArg back h).trans (advance ns (validForms pos ns (i+k))).2))
  obtain ⟨k,hk⟩:=Nat.le.dest hi
  have jk : i+(k+1)=j := (Nat.succ_add _ _).symm.trans hk
  exact ⟨k,(cancel i (k+1) (jk.symm ▸ z)).symm⟩
private abbrev Point := Int × Int
private abbrev Basis := Point × Point
private def add (u v : Point) : Point := (u.1+v.1,u.2+v.2)
private def shape (D : Int) : Basis → Form
  | ((x,y),(z,w)) => ⟨norm D x y, x*z-D*(y*w), -norm D z w⟩
private noncomputable def basis (D : Int) : Nat → Basis
  | 0 => ((1,0),(0,1))
  | n+1 => let (u,v) := basis D n
           if 0 < turn (forms D n) then (add u v,v) else (u,add u v)

private theorem represents (D : Int) (n : Nat) : shape D (basis D n)=forms D n := by
  induction n with
  | zero =>
    change Form.mk (norm D 1 0) (1*0-D*(0*1)) (-norm D 0 1)=Form.mk 1 0 D
    apply feq <;> (try simp only [-eq_self,norm,sq]) <;> exact ring_eq [D] rfl
  | succ n ih =>
    rw [basis,forms,←ih,next]; obtain ⟨⟨x,y⟩,z,w⟩:=basis D n
    dsimp only
    split <;> apply feq <;> simp only [-eq_self,shape,add,turn,norm,sq] <;> exact ring_eq [D,x,y,z,w] rfl
private theorem coordinates {D : Int} (hD : 1<D) (n : Nat) :
    let (u,v):=basis D (n+1); 0<u.1 ∧ 0≤u.2 ∧ 0<v.1 ∧ 0<v.2 := by
  induction n with
  | zero =>
    dsimp only [basis]
    split
    · next h =>
        change (0:Int)<1+2*0-D at h
        have bad : 1+2*0-D<0 := lt_of_sub_pos ((show 0-(1+2*0-D)=D-1 from ring_eq [D] rfl).symm ▸ sub_pos_of_lt hD)
        exact False.elim (not_le_of_lt bad (le_of_lt h))
    · exact ⟨(by decide : (0:Int)<1),(by decide : (0:Int)≤0),(by decide : (0:Int)<1),(by decide : (0:Int)<1)⟩
  | succ n ih =>
    rw [basis]; generalize e : basis D (n+1)=b at ih ⊢
    obtain ⟨⟨x,y⟩,z,w⟩:=b; dsimp only at ih ⊢
    obtain ⟨hx,hy,hz,hw⟩:=ih; split
    · exact ⟨addP hx hz,add_nonneg hy (le_of_lt hw),hz,hw⟩
    · refine ⟨hx,hy,addP hx hz,?_⟩
      change 0<y+w
      rw [add_comm y w]
      exact add_pos_of_pos_of_nonneg hw hy
/-- Every nonsquare natural radicand has positive Pell solutions above every height. -/
theorem infinitude {D : Nat} (ns : ∀ k : Nat,D≠k^2) (N : Nat) :
    ∃ x y : Nat, N<x ∧ 0<y ∧ x^2=D*y^2+1 := by
  have big : 1<(D:Int) := (lt_rep (rep_ofNat 1) (rep_ofNat D)).mpr (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (ns 0)) (Ne.symm (ns 1)))
  have natural (n : Nat) : n^2=n*n := congrArg (·*n) (Nat.one_mul n)
  have nonsq (k : Int) (e : (D:Int)=k*k) : False := by
    apply ns k.natAbs; rw [natural]; cases k with | ofNat a => exact Int.ofNat.inj e | negSucc a => exact Int.ofNat.inj e
  have dpos:=lt_of_le_of_lt (by decide : (0:Int)≤1) big
  obtain ⟨k,ret⟩:=loop dpos nonsq
  have e:=(represents D (k+1)).trans ret; have coords:=coordinates big k
  generalize e1 : basis (D:Int) (k+1)=B at coords e
  obtain ⟨⟨a,b⟩,c,d⟩:=B
  change 0<a ∧ 0≤b ∧ 0<c ∧ 0<d at coords; obtain ⟨ha,hb,hc,_⟩:=coords
  have unit : norm D a b=1 := congrArg Form.a e
  have cross : a*c-(D:Int)*(b*d)=0 := congrArg Form.b e
  have bp : 0<b := lt_of_not_le (fun h => by
    have z:=le_antisymm h hb; rw [z] at cross
    exact (unequal (mul_pos ha hc)) ((show a*c=0 by
      calc a*c=a*c-(D:Int)*(0*d) := ring_eq [a,c,(D:Int),d] rfl
           _=0 := cross).symm))
  have ap : 1<a := lt_of_not_le (fun h => by
    have z:=le_antisymm h (enough ha)
    have z2 : (D:Int)*(b*b)=0 := by
      rw [z] at unit; simp only [-eq_self,norm,sq] at unit
      calc (D:Int)*(b*b)=1-(1*1-(D:Int)*(b*b)) := ring_eq [(D:Int),b] rfl
           _=0 := by rw [unit]; rfl
    exact unequal (mul_pos dpos (mul_pos bp bp)) z2.symm)
  obtain ⟨x,y,large,py,unit⟩:=above (le_of_lt dpos) ap bp unit N
  obtain ⟨i,ei⟩:=pos_cases (lt_of_le_of_lt (nonneg_ofNat N) large); obtain ⟨j,ej⟩:=pos_cases py
  rw [ei] at large; rw [ei,ej] at unit
  refine ⟨i+1,j+1,(lt_rep (rep_ofNat N) (rep_ofNat _)).mp large,Nat.succ_pos _,?_⟩
  have one : Int.ofNat ((i+1)^2)=(D:Int)*Int.ofNat ((j+1)^2)+1 := by
    change Int.ofNat ((i+1)^2)-(D:Int)*Int.ofNat ((j+1)^2)=1 at unit
    calc _=(D:Int)*Int.ofNat ((j+1)^2)+(Int.ofNat ((i+1)^2)-(D:Int)*Int.ofNat ((j+1)^2)) :=
           ring_eq [Int.ofNat ((i+1)^2),(D:Int),Int.ofNat ((j+1)^2)] rfl
         _=_ := congrArg ((D:Int)*Int.ofNat ((j+1)^2)+·) unit
  exact Int.ofNat.inj one
end Pell

/-!
# Exact products, quotients and intervals over fixed-width words

The most significant half of a word is recovered by 32 bounded comparisons.
Four half-width products recover the entire product. Two additional unsigned
words fit even when both additions wrap. The resulting recurrence multiplies
arbitrary lists of words in least-significant-first order. The same operations
check a proposed quotient and remainder, signed rational comparisons, and
a signed product in a closed interval with a positive scale.
-/
/-!
# Circuits of additions and multiplications: one transfer principle, many readers

A circuit is built from constants, inputs, `+` and `*` (with shared wires).  A *reader* says what a
constant, a sum and a product are.  The transfer principle (Part 2) states that every correspondence
between two readers that is kept by constants, sums and products is kept by every circuit.  All other
results are instances of it:

* order (Part 3): circuits are monotone, so one evaluation at the upper corner of a box bounds the
  whole box;
* remainders (Part 3): reducing at every gate or once at the end gives the same remainder;
* machine words of 64, 32, 16 and 8 bits (Part 4): the word returned by the machine is the true value
  modulo the word size, whatever happens on the wires; it is the true value exactly when the true
  value fits, and for a box of inputs this is equivalent to the corner fitting in a word;
* polynomials (Part 6): reading a circuit on normal forms decides identities and coefficientwise
  bounds by computation; a decided identity holds on all words and for all moduli;
* signed values (Part 7): a circuit with subtraction is read on pairs of naturals `(pos, neg)` using
  `+` and `*` only; the machine word satisfies `w + neg = pos` modulo `2^64` and is the exact two's
  complement code of `pos - neg` whenever that value lies in the signed window.

Part 8 applies the theorems to ordinary functions on words (multiply-add, a quartic that is one text
read three ways, a shared wire, two identities, a bound, and the orientation test of three integer
points).  Parts 0 and 0b are the shared arithmetic kits (remainders by repeated subtraction; normal
forms of polynomials with natural coefficients).
-/
set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

/-! ## Part 0. Remainders by repeated subtraction (shared kit) -/
namespace WordRecoveryBasis
theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem goSmall {m f x : Nat} (hm : 0 < m) (hf : x < f) (h : x < m) :
    Nat.modCore.go m hm f x hf = x := by
  cases f with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f =>
    change dite _ _ _ = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem goIndependent {m : Nat} (hm : 0 < m) (a b x : Nat) (ha : x<a) (hb : x<b) :
    Nat.modCore.go m hm a x ha = Nat.modCore.go m hm b x hb := by
  induction a generalizing b x with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hb)
    | succ b =>
      change dite _ _ _ = dite _ _ _
      split
      next h => exact ih b _ _ _
      next => rfl

theorem asGo {m : Nat} (hm : 0 < m) (x : Nat) :
    x % m = Nat.modCore.go m hm (x+1) x (Nat.lt_succ_self x) := by
  cases x with
  | zero => exact (goSmall hm _ hm).symm
  | succ x =>
    change (if m ≤ x+1 then Nat.modCore _ m else _) = _
    split
    next h =>
      unfold Nat.modCore
      split
      next => rfl
      next hn => exact False.elim (hn hm)
    next hn => exact (goSmall hm _ (Nat.lt_of_not_ge hn)).symm

theorem dropChunk {m x : Nat} (hm : 0 < m) (hx : m ≤ x) : x % m = (x-m) % m := by
  rw [asGo hm x, asGo hm (x-m)]
  change dite _ _ _ = _
  split
  next => exact goIndependent hm _ _ _ _ _
  next hn => exact False.elim (hn hx)

theorem subTail (x m : Nat) : (x+m)-m=x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem putBack {m x : Nat} (h : m≤x) : (x-m)+m=x := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem period (x m : Nat) (h : 0<m) : (x+m)%m=x%m := by
  rw [dropChunk h (Nat.le_add_left _ _), subTail]

theorem modBound {m : Nat} (hm : 0<m) (x : Nat) : x%m<m := by
  rw [asGo hm x]
  exact Nat.modCoreGo_lt hm _ _

theorem rebuild {m : Nat} (hm : 0<m) (x : Nat) : ∃ k, x%m+k*m=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases Nat.decLe m x with
    | isFalse hn =>
      refine ⟨0, ?_⟩
      rw [modSmall (Nat.lt_of_not_ge hn), Nat.zero_mul, Nat.add_zero]
    | isTrue hx =>
      have lt : x-m<x := Nat.sub_lt (Nat.lt_of_lt_of_le hm hx) hm
      obtain ⟨k,hk⟩ := ih _ lt
      refine ⟨k+1, ?_⟩
      rw [dropChunk hm hx, Nat.succ_mul, ← Nat.add_assoc, hk, putBack hx]

theorem periods (x k m : Nat) (h : 0<m) : (x+k*m)%m=x%m := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, period _ _ h, ih]

theorem addReduce (x y m : Nat) (h : 0<m) : ((x%m)+y)%m=(x+y)%m := by
  obtain ⟨k,hk⟩ := rebuild h x
  calc
    _ = ((x%m+y)+k*m)%m := (periods _ _ _ h).symm
    _ = ((x%m+k*m)+y)%m := congrArg (fun z => z%m) ((Nat.add_assoc ..).trans ((congrArg (fun z => x%m+z) (Nat.add_comm ..)).trans (Nat.add_assoc ..).symm))
    _ = _ := congrArg (fun z => (z+y)%m) hk

theorem addReduceR (x y m : Nat) (h : 0<m) : (x+(y%m))%m=(x+y)%m := by
  rw [Nat.add_comm x (y%m), addReduce _ _ _ h, Nat.add_comm]

theorem natMulAssoc (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem mulReduce (x y m : Nat) (h : 0<m) : ((x%m)*y)%m=(x*y)%m := by
  obtain ⟨k,hk⟩ := rebuild h x
  calc
    _ = ((x%m)*y+(k*y)*m)%m := (periods _ _ _ h).symm
    _ = ((x%m)*y+(k*m)*y)%m := by rw [natMulAssoc k y m, Nat.mul_comm y m, ← natMulAssoc k m y]
    _ = ((x%m+k*m)*y)%m := by rw [Nat.mul_comm (x%m+k*m) y, Nat.mul_add, Nat.mul_comm y (x%m), Nat.mul_comm y (k*m)]
    _ = _ := congrArg (fun z => (z*y)%m) hk

theorem mulReduceR (x y m : Nat) (h : 0<m) : (x*(y%m))%m=(x*y)%m := by
  rw [Nat.mul_comm x (y%m), mulReduce _ _ _ h, Nat.mul_comm]

end WordRecoveryBasis

/-! ## Part 0b. Normal forms of polynomials with natural coefficients (shared kit) -/
namespace NatPoly

theorem mulAssoc (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, mulAssoc a b c]
theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem mulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]
theorem mulFour (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [mulAssoc a b, mulLeftComm b c d, ← mulAssoc a c]
/-- A monomial is a sorted list of atom indices; a polynomial is a list of monomials with coefficients, sorted
by the lexicographic monomial order `cmpMon`. -/
abbrev Mon := List Nat
abbrev Poly := List (Mon × Nat)
noncomputable def monEval (ρ : Nat → Nat) : Mon → Nat
  | [] => 1 | i :: m => ρ i * monEval ρ m
noncomputable def polyEval (ρ : Nat → Nat) : Poly → Nat
  | [] => 0 | (m, c) :: p => c * monEval ρ m + polyEval ρ p
noncomputable def insV (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: m => match Nat.ble i j with | true => i :: j :: m | false => j :: insV i m
noncomputable def mulMon : Mon → Mon → Mon
  | [], m => m | i :: m1, m2 => insV i (mulMon m1 m2)
/-- Lexicographic order on exponent vectors (a monomial order: it is preserved by multiplication). -/
noncomputable def cmpMon : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | a :: as, b :: bs => match Nat.blt a b with
    | true => .lt
    | false => match Nat.blt b a with | true => .gt | false => cmpMon as bs
/-- Merge of two sorted polynomials; the first argument bounds the number of steps. -/
noncomputable def mergeP : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, (m, c) :: p, [] => (m, c) :: p
  | f + 1, (m, c) :: p, (m', c') :: q => match cmpMon m m' with
    | .lt => (m, c) :: mergeP f p ((m', c') :: q)
    | .eq => (m', c + c') :: mergeP f p q
    | .gt => (m', c') :: mergeP f ((m, c) :: p) q
noncomputable def addP (p q : Poly) : Poly := mergeP (p.length + q.length) p q
noncomputable def mulT (m : Mon) (c : Nat) : Poly → Poly
  | [] => [] | (m', c') :: p => (mulMon m m', c * c') :: mulT m c p
noncomputable def mulP : Poly → Poly → Poly
  | [], _ => [] | (m, c) :: p, q => addP (mulT m c q) (mulP p q)
noncomputable def monBEq : Mon → Mon → Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false | a :: as, b :: bs => Nat.beq a b && monBEq as bs
noncomputable def polyBEq : Poly → Poly → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (m, c) :: p, (m', c') :: q => monBEq m m' && (Nat.beq c c' && polyBEq p q)

theorem insV_eval (ρ : Nat → Nat) (i : Nat) : (m : Mon) → monEval ρ (insV i m) = ρ i * monEval ρ m
  | [] => rfl
  | j :: m => by
    unfold insV
    cases Nat.ble i j with
    | true => rfl
    | false =>
      show ρ j * monEval ρ (insV i m) = ρ i * (ρ j * monEval ρ m)
      rw [insV_eval ρ i m, mulLeftComm]
theorem mulMon_eval (ρ : Nat → Nat) : (m1 m2 : Mon) → monEval ρ (mulMon m1 m2) = monEval ρ m1 * monEval ρ m2
  | [], m => by show monEval ρ m = 1 * monEval ρ m; rw [Nat.one_mul]
  | i :: m1, m2 => by
    show monEval ρ (insV i (mulMon m1 m2)) = ρ i * monEval ρ m1 * monEval ρ m2
    rw [insV_eval, mulMon_eval ρ m1 m2, mulAssoc]
theorem nat_eq_of_blt {a b : Nat} (h1 : Nat.blt a b = false) (h2 : Nat.blt b a = false) : a = b := by
  have l1 : b ≤ a := by
    cases Nat.lt_or_ge b (a + 1) with
    | inl h => exact Nat.le_of_lt_succ h
    | inr h => exact absurd ((h1 ▸ Nat.ble_eq_true_of_le h : false = true)) Bool.noConfusion
  have l2 : a ≤ b := by
    cases Nat.lt_or_ge a (b + 1) with
    | inl h => exact Nat.le_of_lt_succ h
    | inr h => exact absurd ((h2 ▸ Nat.ble_eq_true_of_le h : false = true)) Bool.noConfusion
  exact Nat.le_antisymm l2 l1
theorem cmpMon_eq : (m m' : Mon) → cmpMon m m' = .eq → m = m'
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | a :: as, b :: bs, h => by
    unfold cmpMon at h; revert h
    cases h1 : Nat.blt a b with
    | true => intro h; exact Ordering.noConfusion h
    | false => cases h2 : Nat.blt b a with
      | true => intro h; exact Ordering.noConfusion h
      | false => intro h; rw [nat_eq_of_blt h1 h2, cmpMon_eq as bs h]
theorem append_eval (ρ : Nat → Nat) : (p q : Poly) → polyEval ρ (p ++ q) = polyEval ρ p + polyEval ρ q
  | [], q => by show polyEval ρ q = 0 + polyEval ρ q; rw [Nat.zero_add]
  | (m, c) :: p, q => by
    show c * monEval ρ m + polyEval ρ (p ++ q) = c * monEval ρ m + polyEval ρ p + polyEval ρ q
    rw [append_eval ρ p q, Nat.add_assoc]
theorem mergeP_eval (ρ : Nat → Nat) : (f : Nat) → (p q : Poly) →
    polyEval ρ (mergeP f p q) = polyEval ρ p + polyEval ρ q
  | 0, p, q => append_eval ρ p q
  | _ + 1, [], q => by show polyEval ρ q = 0 + polyEval ρ q; rw [Nat.zero_add]
  | _ + 1, (m, c) :: p, [] => rfl
  | f + 1, (m, c) :: p, (m', c') :: q => by
    unfold mergeP
    cases hc : cmpMon m m' with
    | lt =>
      show c * monEval ρ m + polyEval ρ (mergeP f p ((m', c') :: q)) =
        c * monEval ρ m + polyEval ρ p + polyEval ρ ((m', c') :: q)
      rw [mergeP_eval ρ f p ((m', c') :: q), Nat.add_assoc]
    | eq =>
      have e := cmpMon_eq m m' hc; subst e
      show (c + c') * monEval ρ m + polyEval ρ (mergeP f p q) =
        c * monEval ρ m + polyEval ρ p + (c' * monEval ρ m + polyEval ρ q)
      rw [mergeP_eval ρ f p q, addMul, Nat.add_assoc, Nat.add_assoc,
        Nat.add_left_comm (c' * monEval ρ m) (polyEval ρ p)]
    | gt =>
      show c' * monEval ρ m' + polyEval ρ (mergeP f ((m, c) :: p) q) =
        polyEval ρ ((m, c) :: p) + (c' * monEval ρ m' + polyEval ρ q)
      rw [mergeP_eval ρ f ((m, c) :: p) q, Nat.add_left_comm]
theorem addP_eval (ρ : Nat → Nat) (p q : Poly) : polyEval ρ (addP p q) = polyEval ρ p + polyEval ρ q :=
  mergeP_eval ρ _ p q
theorem mulT_eval (ρ : Nat → Nat) (m : Mon) (c : Nat) :
    (p : Poly) → polyEval ρ (mulT m c p) = c * monEval ρ m * polyEval ρ p
  | [] => rfl
  | (m', c') :: p => by
    show c * c' * monEval ρ (mulMon m m') + polyEval ρ (mulT m c p) =
      c * monEval ρ m * (c' * monEval ρ m' + polyEval ρ p)
    rw [mulT_eval ρ m c p, mulMon_eval, Nat.mul_add, mulFour]
theorem mulP_eval (ρ : Nat → Nat) : (p q : Poly) → polyEval ρ (mulP p q) = polyEval ρ p * polyEval ρ q
  | [], q => by show (0 : Nat) = 0 * polyEval ρ q; rw [Nat.zero_mul]
  | (m, c) :: p, q => by
    show polyEval ρ (addP (mulT m c q) (mulP p q)) = (c * monEval ρ m + polyEval ρ p) * polyEval ρ q
    rw [addP_eval, mulT_eval, mulP_eval ρ p q, addMul]
theorem monBEq_eq : (m m' : Mon) → monBEq m m' = true → m = m'
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    have h' : (Nat.beq a b && monBEq as bs) = true := h
    revert h'
    cases h1 : Nat.beq a b with
    | false => intro h; exact Bool.noConfusion h
    | true => intro h; rw [Nat.eq_of_beq_eq_true h1, monBEq_eq as bs h]
theorem polyBEq_eval (ρ : Nat → Nat) : (p q : Poly) → polyBEq p q = true → polyEval ρ p = polyEval ρ q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (m, c) :: p, (m', c') :: q, h => by
    have h' : (monBEq m m' && (Nat.beq c c' && polyBEq p q)) = true := h
    revert h'
    cases h1 : monBEq m m' with
    | false => intro h; exact Bool.noConfusion h
    | true => cases h2 : Nat.beq c c' with
      | false => intro h; exact Bool.noConfusion h
      | true =>
        intro h
        show c * monEval ρ m + polyEval ρ p = c' * monEval ρ m' + polyEval ρ q
        rw [monBEq_eq m m' h1, Nat.eq_of_beq_eq_true h2, polyBEq_eval ρ p q h]
end NatPoly

namespace IntegerCore
open WordRecoveryBasis NatPoly

/-! ## Part 1. Circuits of additions and multiplications -/

/-- A circuit whose only gates are `+` and `*`.  `input i` reads the i-th external input,
    `bind e b` computes `e` once and makes it available to `b` as `wire 0` (older wires shift up). -/
inductive Circuit where
  | const : Nat → Circuit
  | input : Nat → Circuit
  | wire  : Nat → Circuit
  | add   : Circuit → Circuit → Circuit
  | mul   : Circuit → Circuit → Circuit
  | bind  : Circuit → Circuit → Circuit

/-- What a reader of circuits must supply: constants, a sum and a product. -/
structure Alg (α : Type) where
  const : Nat → α
  add : α → α → α
  mul : α → α → α

def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth d l n

/-- The value of a circuit for one reader.  `ρ` gives the inputs, the list holds the wires. -/
def eval {α : Type} (A : Alg α) (ρ : Nat → α) : Circuit → List α → α
  | .const k,  _  => A.const k
  | .input i,  _  => ρ i
  | .wire i,   ws => nth (A.const 0) ws i
  | .add a b,  ws => A.add (eval A ρ a ws) (eval A ρ b ws)
  | .mul a b,  ws => A.mul (eval A ρ a ws) (eval A ρ b ws)
  | .bind e b, ws => eval A ρ b (eval A ρ e ws :: ws)

/-- The value of a closed circuit. -/
def run {α : Type} (A : Alg α) (ρ : Nat → α) (c : Circuit) : α := eval A ρ c []

/-! ## Part 2. The transfer principle

Any correspondence between two readers that is kept by constants, sums and products
is kept by every circuit. -/

theorem transfer {α β : Type} (A : Alg α) (B : Alg β) (R : α → β → Prop)
    (hc : ∀ k, R (A.const k) (B.const k))
    (ha : ∀ a a' b b', R a b → R a' b' → R (A.add a a') (B.add b b'))
    (hm : ∀ a a' b b', R a b → R a' b' → R (A.mul a a') (B.mul b b'))
    (ρ : Nat → α) (σ : Nat → β) (hρ : ∀ i, R (ρ i) (σ i)) :
    ∀ (c : Circuit) (ws : List α) (vs : List β),
      (∀ i, R (nth (A.const 0) ws i) (nth (B.const 0) vs i)) →
      R (eval A ρ c ws) (eval B σ c vs)
  | .const k, _, _, _ => hc k
  | .input i, _, _, _ => hρ i
  | .wire i, _, _, h => h i
  | .add a b, ws, vs, h =>
      ha _ _ _ _ (transfer A B R hc ha hm ρ σ hρ a ws vs h) (transfer A B R hc ha hm ρ σ hρ b ws vs h)
  | .mul a b, ws, vs, h =>
      hm _ _ _ _ (transfer A B R hc ha hm ρ σ hρ a ws vs h) (transfer A B R hc ha hm ρ σ hρ b ws vs h)
  | .bind e b, ws, vs, h =>
      transfer A B R hc ha hm ρ σ hρ b (eval A ρ e ws :: ws) (eval B σ e vs :: vs)
        (fun i => match i with
          | 0 => transfer A B R hc ha hm ρ σ hρ e ws vs h
          | j + 1 => h j)

theorem transfer_run {α β : Type} (A : Alg α) (B : Alg β) (R : α → β → Prop)
    (hc : ∀ k, R (A.const k) (B.const k))
    (ha : ∀ a a' b b', R a b → R a' b' → R (A.add a a') (B.add b b'))
    (hm : ∀ a a' b b', R a b → R a' b' → R (A.mul a a') (B.mul b b'))
    (ρ : Nat → α) (σ : Nat → β) (hρ : ∀ i, R (ρ i) (σ i)) (c : Circuit) :
    R (run A ρ c) (run B σ c) :=
  transfer A B R hc ha hm ρ σ hρ c [] [] (fun _ => hc 0)

/-! ## Part 3. Readers: natural numbers, remainders, order -/

/-- The mathematical reader: unbounded natural numbers. -/
def natAlg : Alg Nat := ⟨fun k => k, fun a b => a + b, fun a b => a * b⟩

/-- Circuits of `+` and `*` are monotone: larger inputs never give a smaller value. -/
theorem run_mono (ρ σ : Nat → Nat) (h : ∀ i, ρ i ≤ σ i) (c : Circuit) :
    run natAlg ρ c ≤ run natAlg σ c :=
  transfer_run natAlg natAlg (fun a b => a ≤ b) (fun k => Nat.le_refl k)
    (fun _ _ _ _ h1 h2 => Nat.add_le_add h1 h2) (fun _ _ _ _ h1 h2 => Nat.mul_le_mul h1 h2) ρ σ h c

theorem addMod (a b m : Nat) (hm : 0 < m) : (a % m + b % m) % m = (a + b) % m :=
  (addReduce a (b % m) m hm).trans (addReduceR a b m hm)

theorem mulMod (a b m : Nat) (hm : 0 < m) : ((a % m) * (b % m)) % m = (a * b) % m :=
  (mulReduce a (b % m) m hm).trans (mulReduceR a b m hm)

/-! ## Part 4. Machine words of 64, 32, 16 and 8 bits

The machine adds and multiplies modulo a power of two.  The value it returns is the remainder
of the true value; it is the true value as soon as the true value fits in a word. -/

def word64 : Alg UInt64 := ⟨UInt64.ofNat, fun a b => a + b, fun a b => a * b⟩

theorem pow64_pos : 0 < 2 ^ 64 := Nat.two_pow_pos 64

/-- The 64-bit result is the remainder of the true result (inputs given by their remainders). -/
theorem word64_run (σ : Nat → UInt64) (ρ : Nat → Nat) (h : ∀ i, (σ i).toNat = ρ i % 2 ^ 64)
    (c : Circuit) : (run word64 σ c).toNat = run natAlg ρ c % 2 ^ 64 :=
  transfer_run natAlg word64 (fun n w => w.toNat = n % 2 ^ 64) (fun _ => rfl)
    (fun n n' _ _ h1 h2 =>
      (congr (congrArg (fun x y => (x + y) % 2 ^ 64) h1) h2).trans (addMod n n' _ pow64_pos))
    (fun n n' _ _ h1 h2 =>
      (congr (congrArg (fun x y => (x * y) % 2 ^ 64) h1) h2).trans (mulMod n n' _ pow64_pos)) ρ σ h c

/-- Unconditional law: a 64-bit run returns the true value modulo `2^64`,
    whatever happens on the wires in between. -/
theorem word64_wrap (σ : Nat → UInt64) (c : Circuit) :
    (run word64 σ c).toNat = run natAlg (fun i => (σ i).toNat) c % 2 ^ 64 :=
  word64_run σ _ (fun i => (modSmall (UInt64.toNat_lt (σ i))).symm) c

/-- If the true value fits in 64 bits, the machine returns exactly the true value. -/
theorem word64_exact (σ : Nat → UInt64) (c : Circuit)
    (fits : run natAlg (fun i => (σ i).toNat) c < 2 ^ 64) :
    (run word64 σ c).toNat = run natAlg (fun i => (σ i).toNat) c :=
  (word64_wrap σ c).trans (modSmall fits)

/-- One evaluation at the upper corner of a box of inputs certifies exactness on the whole box. -/
theorem word64_exact_on_box (b : Nat → Nat) (c : Circuit) (corner : run natAlg b c < 2 ^ 64)
    (σ : Nat → UInt64) (inside : ∀ i, (σ i).toNat ≤ b i) :
    (run word64 σ c).toNat = run natAlg (fun i => (σ i).toNat) c :=
  word64_exact σ c (Nat.lt_of_le_of_lt (run_mono _ _ inside c) corner)

/-! ## Part 5. Inputs given as lists -/

/-- Every word of the first list is at most the bound at the same place of the second. -/
def Within : List UInt64 → List Nat → Prop
  | [] => fun _ => True
  | w :: ws => fun bs =>
    match bs with
    | [] => False
    | b :: bs' => w.toNat ≤ b ∧ Within ws bs'

theorem within_nth : (ws : List UInt64) → (bs : List Nat) → Within ws bs →
    ∀ i, (nth 0 ws i).toNat ≤ nth 0 bs i
  | [], _, _, _ => Nat.zero_le _
  | _ :: _, [], h, _ => False.elim h
  | _ :: _, _ :: _, h, 0 => h.1
  | _ :: ws, _ :: bs, h, i + 1 => within_nth ws bs h.2 i

/-! ## Part 6. The polynomial reader: identities and bounds decided by computation

Reading a circuit on polynomials in normal form gives its polynomial.  Two circuits with the same
normal form are equal on all natural numbers, hence on all remainders and all machine words; a
circuit whose coefficients are dominated is bounded on all natural numbers. -/

noncomputable def polyAlg : Alg Poly :=
  ⟨fun k => match k with | 0 => [] | j + 1 => [([], j + 1)], addP, mulP⟩

noncomputable def atomPoly (i : Nat) : Poly := [([i], 1)]

theorem polyConst_eval (ρ : Nat → Nat) : (k : Nat) → polyEval ρ (polyAlg.const k) = k
  | 0 => rfl
  | j + 1 => by show (j + 1) * 1 + 0 = j + 1; rw [Nat.add_zero, Nat.mul_one]

theorem atomPoly_eval (ρ : Nat → Nat) (i : Nat) : polyEval ρ (atomPoly i) = ρ i := by
  show 1 * (ρ i * 1) + 0 = ρ i; rw [Nat.add_zero, Nat.one_mul, Nat.mul_one]

/-- The polynomial of a circuit evaluates to the value of the circuit. -/
theorem run_poly (ρ : Nat → Nat) (c : Circuit) : polyEval ρ (run polyAlg atomPoly c) = run natAlg ρ c :=
  transfer_run polyAlg natAlg (fun p n => polyEval ρ p = n) (polyConst_eval ρ)
    (fun p q _ _ h1 h2 => h1 ▸ h2 ▸ addP_eval ρ p q)
    (fun p q _ _ h1 h2 => h1 ▸ h2 ▸ mulP_eval ρ p q) atomPoly ρ (atomPoly_eval ρ) c

/-- Equal normal forms: the two circuits agree on all natural numbers. -/
theorem circuit_identity (c₁ c₂ : Circuit)
    (h : polyBEq (run polyAlg atomPoly c₁) (run polyAlg atomPoly c₂) = true) (ρ : Nat → Nat) :
    run natAlg ρ c₁ = run natAlg ρ c₂ :=
  (run_poly ρ c₁).symm.trans ((polyBEq_eval ρ _ _ h).trans (run_poly ρ c₂))

/-! ## Part 7. Subtraction: signed values as differences of two naturals

A circuit with subtraction is read on pairs `(pos, neg)` standing for `pos - neg`; the pair reader
itself uses only `+` and `*`.  The machine word `w` of such a circuit satisfies
`w + neg ≡ pos (mod 2^64)` whatever the wires do, and it is the two's complement code of
`pos - neg` as soon as that true value lies in the signed 64-bit window. -/

theorem nRightDistrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
local macro "nac" : tactic => `(tactic| (simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl))
local macro "nring" : tactic => `(tactic| (simp only [-eq_self, Nat.left_distrib, nRightDistrib,
  Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl))

/-! ## Part 8. Worked examples

Each example states the result for an ordinary function on words; the proof is the general
theorem applied to the circuit, and the kernel checks that the function is that circuit. -/

/-- Multiply and add, on natural numbers and on 64-bit words. -/
def mulAdd (a x b : Nat) : Nat := a * x + b
def mulAddWord (a x b : UInt64) : UInt64 := a * x + b
def mulAddCircuit : Circuit := .add (.mul (.input 0) (.input 1)) (.input 2)

theorem mulAddWord_exact (a x b : UInt64) (ha : a.toNat ≤ 4294967295) (hx : x.toNat ≤ 4294967295)
    (hb : b.toNat ≤ 4294967295) : (mulAddWord a x b).toNat = mulAdd a.toNat x.toNat b.toNat :=
  word64_exact_on_box (nth 0 [4294967295, 4294967295, 4294967295]) mulAddCircuit (by decide)
    (nth 0 [a, x, b])
    (within_nth [a, x, b] [4294967295, 4294967295, 4294967295] (And.intro ha (And.intro hx (And.intro hb trivial))))

end IntegerCore

/-!
# A quotient is accepted by multiplication and comparison

Division, remainder and shifts of machine words are not available without axioms, but they are not
needed to *use* a quotient: a quotient supplied from outside is accepted by a test made of one product,
one difference and comparisons, and an accepted quotient is the true floor quotient.  First use: the
fixed-point product with sixteen fractional bits.  The first part is the shared kit for division with
remainder of natural numbers.
-/
set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

namespace WordArithmetic

private theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

private theorem modSmall (x y : Nat) (h : x<y) : Nat.modCore x y=x := by
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl
  · rfl

private theorem modCore (x y : Nat) (hy : 0<y) : Nat.modCore x y=x%y := by
  cases x with
  | zero => exact modSmall 0 y hy
  | succ n =>
    change Nat.modCore (n+1) y = (if y≤n+1 then Nat.modCore (n+1) y else n+1)
    split
    · rfl
    · exact modSmall _ _ (Nat.lt_of_not_ge (by assumption))

private theorem pairGo (y : Nat) (hy : 0<y) (f x : Nat) (hf : x<f) :
    y * Nat.div.go y hy f x hf + Nat.modCore.go y hy f x hf = x := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero x hf)
  | succ f ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i hx
      rw [Nat.mul_succ,Nat.add_right_comm,ih,subAdd hx]
    · exact Nat.zero_add x

private theorem division (x y : Nat) (hy : 0<y) : y*(x/y)+x%y=x := by
  rw [←modCore x y hy]
  change y*Nat.div x y+Nat.modCore x y=x
  unfold Nat.div Nat.modCore
  split
  · apply pairGo
  · contradiction

private theorem uniqueQuot {y q r q' r' : Nat} (hr : r<y) (hs : r'<y)
    (h : y*q+r=y*q'+r') : q=q' := by
  have forbid : ∀ a b c d : Nat, c<y → a<b → y*a+c≠y*b+d := by
    intro a b c d hc hab e
    have lt : y*a+c<y*(a+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _
    have le := Nat.le_trans (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y*b) d)
    exact Nat.lt_irrefl _ (e ▸ Nat.lt_of_lt_of_le lt le)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hs hab h.symm))
    (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hr hab h))

private theorem remainder_lt (x y : Nat) (hy : 0<y) : x%y<y := by
  rw [←modCore _ _ hy]
  exact Nat.modCore_lt hy

private theorem cancelAdd (a : Nat) {b c : Nat} (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem components (x y q r : Nat) (hy : 0<y) (hr : r<y) (e : y*q+r=x) :
    x/y=q ∧ x%y=r := by
  have k := division x y hy
  have t := k.trans e.symm
  have l := uniqueQuot (remainder_lt _ _ hy) hr t
  rw [l] at t
  exact ⟨l,cancelAdd _ t⟩

end WordArithmetic

namespace ExactProduct

def step (x p t : UInt64) : UInt64 :=
  let q := p + t
  if q * 4294967296 ≤ x then q else p

/-- Most significant half, using only additions, multiplication and comparison. -/
def top (x : UInt64) : UInt64 :=
  let p := (0 : UInt64)
  let p := step x p 2147483648
  let p := step x p 1073741824
  let p := step x p 536870912
  let p := step x p 268435456
  let p := step x p 134217728
  let p := step x p 67108864
  let p := step x p 33554432
  let p := step x p 16777216
  let p := step x p 8388608
  let p := step x p 4194304
  let p := step x p 2097152
  let p := step x p 1048576
  let p := step x p 524288
  let p := step x p 262144
  let p := step x p 131072
  let p := step x p 65536
  let p := step x p 32768
  let p := step x p 16384
  let p := step x p 8192
  let p := step x p 4096
  let p := step x p 2048
  let p := step x p 1024
  let p := step x p 512
  let p := step x p 256
  let p := step x p 128
  let p := step x p 64
  let p := step x p 32
  let p := step x p 16
  let p := step x p 8
  let p := step x p 4
  let p := step x p 2
  let p := step x p 1
  p

def bottom (x : UInt64) : UInt64 := x.toUInt32.toUInt64

def hi (a b : UInt64) : UInt64 :=
  let u := top a
  let v := top b
  let x := bottom a
  let y := bottom b
  let c := u*y + top (x*y)
  let d := x*v + bottom c
  u*v + top c + top d

def carry (x y : UInt64) : UInt64 := if x+y < x then 1 else 0

def highAcc (x y z c : UInt64) : UInt64 :=
  hi x y + carry (x*y) z + carry (x*y+z) c

end ExactProduct

namespace ExactProduct

theorem recover (x y q r : Nat) (hy : 0 < y) (hr : r < y) (e : y*q+r = x) :
    x/y=q ∧ x%y=r :=
  WordArithmetic.components x y q r hy hr e

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open WordRecoveryBasis
namespace ExactProduct

abbrev radix : Nat := 4294967296
abbrev width : Nat := 18446744073709551616

theorem word_bound (x : UInt64) : x.toNat < width := UInt64.toNat_lt x

theorem pair_unique (x p r : Nat) (hr : r < radix) (h : p*radix+r=x) :
    x/radix=p ∧ x%radix=r :=
  recover _ _ _ _ (by decide) hr ((congrArg (· + r) (Nat.mul_comm _ _)).trans h)

def Range (x p : UInt64) (t : Nat) : Prop :=
  p.toNat+t ≤ radix ∧ radix*p.toNat ≤ x.toNat ∧ x.toNat < radix*(p.toNat+t)

theorem start (x : UInt64) : Range x 0 radix := by
  unfold Range
  rw [show (0:UInt64).toNat = 0 from rfl,Nat.mul_zero,Nat.zero_add]
  exact ⟨Nat.le_refl _,Nat.zero_le _,word_bound x⟩

theorem small_mul (x y : UInt64) (h : x.toNat*y.toNat < width) :
    (x*y).toNat = x.toNat*y.toNat := modSmall h

theorem small_add (x y : UInt64) (h : x.toNat+y.toNat < width) :
    (x+y).toNat = x.toNat+y.toNat := modSmall h

theorem scale (p : UInt64) (h : p.toNat < radix) :
    (p*4294967296).toNat = radix*p.toNat := by
  have b : p.toNat*radix < width := Nat.mul_lt_mul_of_pos_right h (by decide : radix > 0)
  rw [small_mul p 4294967296 b]
  exact Nat.mul_comm p.toNat radix

theorem half (x p t : UInt64) (positive : 0 < t.toNat) (r : Range x p (t.toNat + t.toNat)) :
    Range x (step x p t) t.toNat := by
  obtain ⟨size,lo,hi⟩ := r
  rw [←Nat.add_assoc] at size hi
  have small : p.toNat+t.toNat < radix :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) size
  have noAdd : (p+t).toNat = p.toNat+t.toNat :=
    small_add p t (Nat.lt_trans small (by decide : radix < width))
  have noMul : ((p+t)*4294967296).toNat = radix*(p.toNat+t.toNat) := by
    rw [scale (p+t) (noAdd.symm ▸ small),noAdd]
  unfold step
  dsimp only
  split
  · rename_i h
    change ((p+t)*4294967296).toNat ≤ x.toNat at h
    rw [noMul] at h
    unfold Range
    rw [noAdd]
    exact ⟨size,h,hi⟩
  · rename_i h
    change ¬ ((p+t)*4294967296).toNat ≤ x.toNat at h
    rw [noMul] at h
    exact ⟨Nat.le_of_lt small,lo,Nat.lt_of_not_ge h⟩

theorem last (x : UInt64) : Range x (top x) 1 := by
  have h := start x
  have h := half x _ 2147483648 (by decide) h
  have h := half x _ 1073741824 (by decide) h
  have h := half x _ 536870912 (by decide) h
  have h := half x _ 268435456 (by decide) h
  have h := half x _ 134217728 (by decide) h
  have h := half x _ 67108864 (by decide) h
  have h := half x _ 33554432 (by decide) h
  have h := half x _ 16777216 (by decide) h
  have h := half x _ 8388608 (by decide) h
  have h := half x _ 4194304 (by decide) h
  have h := half x _ 2097152 (by decide) h
  have h := half x _ 1048576 (by decide) h
  have h := half x _ 524288 (by decide) h
  have h := half x _ 262144 (by decide) h
  have h := half x _ 131072 (by decide) h
  have h := half x _ 65536 (by decide) h
  have h := half x _ 32768 (by decide) h
  have h := half x _ 16384 (by decide) h
  have h := half x _ 8192 (by decide) h
  have h := half x _ 4096 (by decide) h
  have h := half x _ 2048 (by decide) h
  have h := half x _ 1024 (by decide) h
  have h := half x _ 512 (by decide) h
  have h := half x _ 256 (by decide) h
  have h := half x _ 128 (by decide) h
  have h := half x _ 64 (by decide) h
  have h := half x _ 32 (by decide) h
  have h := half x _ 16 (by decide) h
  have h := half x _ 8 (by decide) h
  have h := half x _ 4 (by decide) h
  have h := half x _ 2 (by decide) h
  have h := half x _ 1 (by decide) h
  exact h

theorem split_top (x : UInt64) :
    x.toNat/radix = (top x).toNat ∧ (top x).toNat*radix+x.toNat%radix=x.toNat := by
  obtain ⟨_,lower,upper⟩ := last x
  rw [Nat.mul_succ] at upper
  obtain ⟨r,rr⟩ := Nat.le.dest lower
  have bound : r < radix := by
    cases Nat.lt_or_ge r radix with
    | inl h => exact h
    | inr h =>
      have bad := Nat.le_trans (Nat.add_le_add_left h (radix*(top x).toNat)) (Nat.le_of_eq rr)
      exact False.elim (Nat.not_le_of_lt upper bad)
  rw [Nat.mul_comm radix] at rr
  obtain ⟨q,m⟩ := pair_unique _ _ _ bound rr
  rw [m]
  exact ⟨q,rr⟩

theorem bottom_value (x : UInt64) : (bottom x).toNat = x.toNat%radix := rfl

theorem halves (x : UInt64) :
    (top x).toNat*radix+(bottom x).toNat = x.toNat := by
  rw [bottom_value]
  exact (split_top x).2

theorem low_bound (x : UInt64) : (bottom x).toNat ≤ 4294967295 := by
  rw [bottom_value]
  exact Nat.le_of_lt_succ (modBound (by decide : 0 < radix) _)

theorem high_bound (x : UInt64) : (top x).toNat ≤ 4294967295 :=
  Nat.le_of_lt_succ (last x).1

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis
namespace ExactProduct

/-- Separate the four products of halves. The polynomial identity is checked
    with the circuit normalizer. No machine bound is needed for this part. -/
theorem expand (r u v x y : Nat) :
    (r*u+x)*(r*v+y) = (r*r)*(u*v) + (r*(x*v) + (r*(u*y) + x*y)) :=
  IntegerCore.circuit_identity
    (.mul (.add (.mul (.input 0) (.input 1)) (.input 3))
      (.add (.mul (.input 0) (.input 2)) (.input 4)))
    (.add (.mul (.mul (.input 0) (.input 0)) (.mul (.input 1) (.input 2)))
      (.add (.mul (.input 0) (.mul (.input 3) (.input 2)))
        (.add (.mul (.input 0) (.mul (.input 1) (.input 4))) (.mul (.input 3) (.input 4)))))
    (by decide) (IntegerCore.nth 0 [r,u,v,x,y])

theorem factor (r u v x y s l c m d n : Nat)
    (a : r*s+l=x*y) (b : r*c+m=u*y+s) (e : r*d+n=x*v+m) :
    (r*r)*(u*v+c+d)+(r*n+l)=(r*u+x)*(r*v+y) := by
  rw [expand,←a,←Nat.add_assoc (r*(u*y)),←Nat.mul_add,←b,Nat.mul_add r (r*c),
      ←natMulAssoc r r c]
  rw [Nat.add_comm (r*r*c) (r*m),Nat.add_assoc (r*m),
      ←Nat.add_assoc (r*(x*v)),←Nat.mul_add,←e,Nat.mul_add r (r*d),
      ←natMulAssoc r r d]
  simp only [-eq_self,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

theorem natural_halves (x : UInt64) : radix*(top x).toNat+(bottom x).toNat=x.toNat :=
  (congrArg (· + (bottom x).toNat) (Nat.mul_comm ..)).trans (halves x)

theorem at_most (a b c d : UInt64) (ha : a.toNat ≤ 4294967295) (hb : b.toNat ≤ 4294967295)
    (hc : c.toNat ≤ 4294967295) (hd : d.toNat ≤ 4294967295) :
    ((a*b+c)+d).toNat = a.toNat*b.toNat+c.toNat+d.toNat := by
  have ab : (a*b+c).toNat=a.toNat*b.toNat+c.toNat := IntegerCore.mulAddWord_exact a b c ha hb hc
  have total : (a*b+c).toNat+d.toNat < width := by
    rw [ab]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha hb) hc) hd) (by decide)
  rw [small_add _ _ total,ab]

theorem residual_bound (x y : UInt64) :
    radix*(bottom x).toNat+(bottom y).toNat < width :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left radix (low_bound x)) (low_bound y))
    (by decide)

theorem core (a b : UInt64) :
    width*(hi a b).toNat + (a.toNat*b.toNat)%width = a.toNat*b.toNat := by
  let u := top a
  let v := top b
  let x := bottom a
  let y := bottom b
  let c := u*y + top (x*y)
  let d := x*v + bottom c
  have xy : (x*y).toNat=x.toNat*y.toNat :=
    small_mul x y (Nat.lt_of_le_of_lt (Nat.mul_le_mul (low_bound a) (low_bound b)) (by decide))
  have uc : c.toNat=u.toNat*y.toNat+(top (x*y)).toNat :=
    IntegerCore.mulAddWord_exact _ _ _ (high_bound a) (low_bound b) (high_bound _)
  have vd : d.toNat=x.toNat*v.toNat+(bottom c).toNat :=
    IntegerCore.mulAddWord_exact _ _ _ (low_bound a) (high_bound b) (low_bound c)
  have uv : (hi a b).toNat=u.toNat*v.toNat+(top c).toNat+(top d).toNat :=
    at_most u v (top c) (top d) (high_bound a) (high_bound b) (high_bound c) (high_bound d)
  let r := radix*(bottom d).toNat+(bottom (x*y)).toNat
  have all : width*(hi a b).toNat + r = a.toNat*b.toNat := by
    rw [uv]
    exact (factor radix u.toNat v.toNat x.toNat y.toNat (top (x*y)).toNat (bottom (x*y)).toNat
      (top c).toNat (bottom c).toNat (top d).toNat (bottom d).toNat
      ((natural_halves (x*y)).trans xy) ((natural_halves c).trans uc) ((natural_halves d).trans vd)).trans
      (congr (congrArg Nat.mul (natural_halves a)) (natural_halves b))
  have pair := recover _ _ _ r (by decide : 0 < width) (residual_bound d (x*y)) all
  rw [pair.2]
  exact all

theorem fits (x y : UInt64) : hi x y = 0 ↔ x.toNat * y.toNat < 18446744073709551616 := by
  have h := core x y
  constructor
  · intro z
    rw [z,show (0:UInt64).toNat = 0 from rfl,Nat.mul_zero,Nat.zero_add] at h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (modBound (by decide : 0 < width) _)
  · intro small
    have q := (recover _ _ _ _ (by decide : 0 < width) (modBound (by decide : 0 < width) _) h).1
    have z := (recover _ _ 0 _ (by decide : 0 < width) small
      (by rw [Nat.mul_zero,Nat.zero_add] : width*0+x.toNat*y.toNat=x.toNat*y.toNat)).1
    exact UInt64.toNat_inj.mp (q.symm.trans z)

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis
namespace ExactProduct

theorem cap (x : UInt64) : x.toNat ≤ 18446744073709551615 := Nat.le_of_lt_succ (word_bound x)

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis
namespace ExactProduct

/-- Least significant word first. Zeros at the end remain part of the length. -/
def value : List UInt64 → Nat
  | [] => 0
  | x::xs => width*value xs + x.toNat

def front : List UInt64 → UInt64
  | [] => 0
  | x::_ => x

def remaining : List UInt64 → List UInt64
  | [] => []
  | _::xs => xs

def zeros : List UInt64 → List UInt64
  | [] => []
  | _::xs => 0::zeros xs

/-- y and z are equally long. At each position the two addends are the
    old destination digit and the full-word carry from the previous position. -/
def row (x : UInt64) : List UInt64 → List UInt64 → UInt64 → List UInt64
  | [] => fun _ c => [c]
  | y::ys => fun zs c =>
    let z := front zs
    (x*y+z+c)::row x ys (remaining zs) (highAcc x y z c)

/-- After one row the least significant digit is final. Pass the remaining
    digits, including the new carry, as the destination of the next row. -/
def rows : List UInt64 → List UInt64 → List UInt64 → List UInt64
  | [] => fun _ zs => zs
  | x::xs => fun ys zs =>
    let next := row x ys zs 0
    front next :: rows xs ys (remaining next)

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PellReserve

/-- Only the additive cancellation, zero, unit and the two operations are used.
    Conservation is written without subtraction so that it applies to naturals. -/
class Base (R : Type) extends Zero R, One R, Add R, Mul R where
  ac : ∀ a b : R, a+b=b+a
  aa : ∀ a b c : R, (a+b)+c=a+(b+c)
  az : ∀ a : R, a+0=a
  mc : ∀ a b : R, a*b=b*a
  ma : ∀ a b c : R, a*b*c=a*(b*c)
  mu : ∀ a : R, a*1=a
  mz : ∀ a : R, a*0=0
  dist : ∀ a b c : R, a*(b+c)=a*b+a*c
  cancellation : ∀ a b c : R, a+c=b+c → a=b

instance numbers : Base Nat where
  ac := Nat.add_comm
  aa := Nat.add_assoc
  az := Nat.add_zero
  mc := Nat.mul_comm
  ma := CoinArithmetic.nmul_assoc
  mu := Nat.mul_one
  mz := Nat.mul_zero
  dist := Nat.mul_add
  cancellation := fun _ _ c => CoinArithmetic.nadd_cancel c

open Base
variable {R : Type} [Base R]
abbrev Point (S : Type) := S × S
abbrev Tape (S : Type) := Nat → Point S

/-- The diagonal coefficient is t+1. The time-dependent input is (t,b).
    The actual implementation only needs the additive increments. -/
def cost (d : R) (u z : Point R) : Point R :=
  (u.1*z.1 + d*(u.2*z.2), u.1*z.2 + u.2*z.1)

def move (d : R) (u z : Point R) : Point R :=
  (z.1 + (cost d u z).1, z.2 + (cost d u z).2)

def UnitStep (d : R) (u : Point R) : Prop :=
  (u.1+1)*(u.1+1) = d*(u.2*u.2) + 1

def Conserves (d : R) (z w : Point R) : Prop :=
  w.1*w.1 + d*(z.2*z.2) = z.1*z.1 + d*(w.2*w.2)

private theorem alc (a b c : R) : a+(b+c) = b+(a+c) := by
  rw [← aa,ac a b,aa]
private theorem mlc (a b c : R) : a*(b*c) = b*(a*c) := by
  rw [← ma,mc a b,ma]
private theorem distR (a b c : R) : (a+b)*c = a*c+b*c := by
  rw [mc,dist,mc c a,mc c b]
private theorem um (a : R) : 1*a=a := by rw [mc,mu]

theorem same_shape (d t b x y : R) :
    move d (t,b) (x,y) = ((t+1)*x+d*b*y,(t+1)*y+b*x) := by
  dsimp only [move,cost]
  rw [distR,um,distR,um,ma d b y,aa,aa,alc x,alc y]

theorem composition (d a b x y : R) :
    (a*x + d*b*y)*(a*x + d*b*y) + ((a*a)*(d*(y*y)) + (d*(b*b))*(x*x)) =
    d*((a*y+b*x)*(a*y+b*x)) + ((a*a)*(x*x) + (d*(b*b))*(d*(y*y))) := by
  simp only [-eq_self,dist,mc,mlc,aa,ac,alc] <;> rfl

theorem unit_preserves (d : R) (u z : Point R) (h : UnitStep d u) :
    Conserves d z (move d u z) := by
  obtain ⟨t,b⟩ := u
  obtain ⟨x,y⟩ := z
  have eq := composition d (t+1) b x y
  change (t+1)*(t+1) = d*(b*b)+1 at h
  rw [h,distR (d*(b*b)) 1,um,distR (d*(b*b)) 1,um] at eq
  rw [same_shape]
  apply cancellation _ _ ((d*(b*b))*(x*x)+(d*(b*b))*(d*(y*y)))
  dsimp only [Conserves] at *
  simp only [-eq_self,aa,ac,alc] at eq ⊢
  exact eq

theorem unit_iff (d : R) (u : Point R) :
    (∀ z, Conserves d z (move d u z)) ↔ UnitStep d u := by
  constructor
  · intro h
    obtain ⟨t,b⟩ := u
    have e := h (1,0)
    rw [same_shape] at e
    dsimp only [Conserves] at e
    simp only [-eq_self,mz,mu,az] at e
    have z : 0+b=b := (ac _ _).trans (az _)
    rw [z,ac (1:R)] at e
    exact e
  · intro h z
    exact unit_preserves d u z h

theorem self (d : R) (z : Point R) : Conserves d z z := rfl

theorem chain {d : R} {z u w : Point R} (h : Conserves d z u) (k : Conserves d u w) :
    Conserves d z w := by
  unfold Conserves at *
  apply cancellation _ _ (d*(u.2*u.2))
  rw [aa,ac (d*(z.2*z.2)),← aa,k,aa,ac (d*(w.2*w.2)),← aa,h]
  simp only [-eq_self,aa,ac,alc] <;> rfl

def raw (d : R) (tape : Tape R) (z : Point R) : Nat → Point R
  | 0 => z
  | n+1 => move d (tape n) (raw d tape z n)

theorem flow (d : R) (tape : Tape R) (z : Point R)
    (units : ∀ i, UnitStep d (tape i)) (n : Nat) :
    Conserves d z (raw d tape z n) := by
  induction n with
  | zero => exact self _ _
  | succ n ih => exact chain ih (unit_preserves _ _ _ (units n))

end PellReserve

namespace PellReserve

abbrev State (S : Type) := Bool × Point S

/-- Each coordinate plus the unused capacity equals the initial capacity. -/
def Accounts (bound : Nat) (z : Point Nat) : Prop :=
  z.1 + (bound-z.1) = bound ∧ z.2 + (bound-z.2) = bound

def Affordable (bound d : Nat) (u z : Point Nat) : Prop :=
  (cost d u z).1 ≤ bound-z.1 ∧ (cost d u z).2 ≤ bound-z.2

instance detects (bound d : Nat) (u z : Point Nat) :
    Decidable (Affordable bound d u z) := by
  unfold Affordable
  infer_instance

private theorem ifYes {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : p) :
    (if p then x else y) = x := by cases e with | isTrue _ => rfl | isFalse k => exact absurd h k
private theorem ifNo {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : ¬ p) :
    (if p then x else y) = y := by cases e with | isTrue k => exact absurd k h | isFalse _ => rfl

theorem balanced_iff (m x : Nat) : x+(m-x)=m ↔ x ≤ m := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)
  · intro h
    exact (Nat.add_comm _ _).trans (CoinArithmetic.nsub_add h)

theorem accounts_iff (m : Nat) (z : Point Nat) :
    Accounts m z ↔ z.1 ≤ m ∧ z.2 ≤ m := by
  constructor
  · intro h
    exact ⟨(balanced_iff _ _).mp h.1,(balanced_iff _ _).mp h.2⟩
  · intro h
    exact ⟨(balanced_iff _ _).mpr h.1,(balanced_iff _ _).mpr h.2⟩

theorem allowance {m x : Nat} (h : x ≤ m) (a : Nat) :
    a ≤ m-x ↔ x+a ≤ m := by
  constructor
  · intro p
    have r := Nat.add_le_add_left p x
    rw [(balanced_iff m x).mpr h] at r
    exact r
  · intro p
    apply CoinArithmetic.nadd_le_cancel x
    rw [CoinArithmetic.nsub_add h,Nat.add_comm]
    exact p

theorem conservation_test {m : Nat} {z : Point Nat} (h : Accounts m z)
    (d : Nat) (u : Point Nat) :
    Affordable m d u z ↔ Accounts m (move d u z) := by
  obtain ⟨a,b⟩ := (accounts_iff _ _).mp h
  constructor
  · intro v
    exact (accounts_iff _ _).mpr ⟨(allowance a _).mp v.1,(allowance b _).mp v.2⟩
  · intro v
    obtain ⟨p,q⟩ := (accounts_iff _ _).mp v
    exact ⟨(allowance a _).mpr p,(allowance b _).mpr q⟩

theorem limited {m d : Nat} {z u : Point Nat}
    (hold : Accounts m (move d u z)) : Accounts m z := by
  obtain ⟨p,q⟩ := (accounts_iff _ _).mp hold
  exact (accounts_iff _ _).mpr
    ⟨Nat.le_trans (Nat.le_add_right _ _) p,Nat.le_trans (Nat.le_add_right _ _) q⟩

/-- A rejected command leaves the coordinates fixed and puts the process in
    the absorbing stopped state. The flag is part of every observation. -/
def advance (m d : Nat) (u : Point Nat) (s : State Nat) : State Nat :=
  if s.1 = true then
    if Affordable m d u s.2 then (true, move d u s.2) else (false,s.2)
  else (false,s.2)

def stopped (m d : Nat) (tape : Tape Nat) (z : Point Nat) : Nat → State Nat
  | 0 => (true,z)
  | n+1 => advance m d (tape n) (stopped m d tape z n)

theorem accepts {m d : Nat} {s : State Nat} {u : Point Nat}
    (live : s.1=true) (ok : Affordable m d u s.2) :
    advance m d u s = (true,move d u s.2) := by
  unfold advance
  rw [ifYes _ _ live,ifYes _ _ ok]

theorem refuses {m d : Nat} {s : State Nat} {u : Point Nat}
    (live : s.1=true) (over : ¬Affordable m d u s.2) :
    advance m d u s = (false,s.2) := by
  unfold advance
  rw [ifYes _ _ live,ifNo _ _ over]

theorem frozen {s : State Nat} (h : s.1=false) (m d : Nat) (u : Point Nat) :
    advance m d u s = s := by
  obtain ⟨b,z⟩ := s
  change b=false at h
  rw [h]
  exact ifNo _ _ (by intro e;cases e)

theorem record {m d : Nat} {s : State Nat} {u : Point Nat}
    (hold : Accounts m s.2) : Accounts m (advance m d u s).2 := by
  cases h : s.1 with
  | false => rw [frozen h]; exact hold
  | true =>
    cases detects m d u s.2 with
    | isTrue ok => rw [accepts h ok];exact (conservation_test hold _ _).mp ok
    | isFalse over => rw [refuses h over];exact hold

theorem invariant {m : Nat} {z : Point Nat} (start : Accounts m z)
    (d : Nat) (tape : Tape Nat) (n : Nat) :
    Accounts m (stopped m d tape z n).2 := by
  induction n with
  | zero => exact start
  | succ n ih => exact record ih

theorem limited_conservation (m d : Nat) (tape : Tape Nat) (z : Point Nat)
    (units : ∀ i, UnitStep d (tape i)) (n : Nat) :
    Conserves d z (stopped m d tape z n).2 := by
  induction n with
  | zero => exact self _ _
  | succ n ih =>
    rw [stopped]
    cases h : (stopped m d tape z n).1 with
    | false => rw [frozen h];exact ih
    | true =>
      cases detects m d (tape n) (stopped m d tape z n).2 with
      | isTrue ok => rw [accepts h ok]; exact chain ih (unit_preserves _ _ _ (units n))
      | isFalse over => rw [refuses h over]; exact ih

end PellReserve

namespace PellReserve

theorem earlier {m : Nat} {d : Nat} {u : Tape Nat} {z : Point Nat}
    {i n : Nat} (h : i ≤ n) (p : Accounts m (raw d u z n)) :
    Accounts m (raw d u z i) := by
  induction h with
  | refl => exact p
  | step _ ih => exact ih (limited p)

theorem at_limit {m : Nat} {z : Point Nat}
    (d : Nat) (u : Tape Nat) (n : Nat) (fits : Accounts m (raw d u z n)) :
    stopped m d u z n = (true,raw d u z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := limited (d:=d) (u:=u n) (z:=raw d u z n) fits
    rw [stopped,ih prev]
    exact accepts rfl ((conservation_test prev _ _).mpr fits)

theorem follows {m d : Nat} {z : Point Nat} {u : Tape Nat} {n : Nat}
    (live : (stopped m d u z n).1 = true) :
    (stopped m d u z n).2 = raw d u z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stopped] at live ⊢
    cases h : (stopped m d u z n).1 with
    | false =>
      rw [frozen h,h] at live
      cases live
    | true =>
      cases detects m d (u n) (stopped m d u z n).2 with
      | isTrue e =>
        rw [accepts h e,raw]
        change move _ _ _ = _
        rw [ih h]
      | isFalse e => rw [refuses h e] at live; cases live

theorem live_iff {m : Nat} {z : Point Nat} (start : Accounts m z)
    (d : Nat) (u : Tape Nat) (n : Nat) :
    (stopped m d u z n).1 = true ↔ Accounts m (raw d u z n) := by
  constructor
  · intro h
    rw [← follows h]
    exact invariant start d u n
  · intro h
    rw [at_limit d u n h]

theorem agrees_iff {m : Nat} {z : Point Nat} (start : Accounts m z)
    (d : Nat) (u : Tape Nat) (n : Nat) :
    (stopped m d u z n).2 = raw d u z n ↔ (stopped m d u z n).1 = true := by
  constructor
  · intro e
    apply (live_iff start d u n).mpr
    rw [← e]
    exact invariant start d u n
  · exact follows

theorem absorbing {m d : Nat} {z : Point Nat} {u : Tape Nat} {i n : Nat}
    (idle : (stopped m d u z i).1 = false) (h : i ≤ n) :
    stopped m d u z n = stopped m d u z i := by
  induction h with
  | refl => rfl
  | step h ih => rw [stopped,ih,frozen idle]

/-- At the last live index the exact, unrestricted orbit still agrees.
    The following proposed state violates at least one capacity balance. -/
def Boundary (m d : Nat) (u : Tape Nat) (z : Point Nat) (i : Nat) : Prop :=
  Accounts m (raw d u z i) ∧ ¬ Accounts m (raw d u z (i+1))

theorem boundary_data {m : Nat} {z : Point Nat}
    {d : Nat} {u : Tape Nat} {i : Nat} (h : Boundary m d u z i) :
    stopped m d u z i = (true,raw d u z i) ∧
    ∀ n, i < n → stopped m d u z n = (false,raw d u z i) := by
  have p := at_limit d u i h.1
  have reject : ¬ Affordable m d (u i) (raw d u z i) :=
    fun r => h.2 ((conservation_test h.1 _ _).mp r)
  have no : stopped m d u z (i+1) = (false,raw d u z i) := by
    rw [stopped,p]
    exact refuses rfl reject
  refine ⟨p,fun n v => ?_⟩
  have idle : (stopped m d u z (i+1)).1 = false := congrArg Prod.fst no
  exact (absorbing idle v).trans no

theorem boundary_unique {m d : Nat} {z : Point Nat} {u : Tape Nat} {i j : Nat}
    (a : Boundary m d u z i) (b : Boundary m d u z j) : i=j := by
  apply Nat.le_antisymm
  · cases Nat.lt_or_ge j i with
    | inl h => exact absurd (earlier h a.1) b.2
    | inr h => exact h
  · cases Nat.lt_or_ge i j with
    | inl h => exact absurd (earlier h b.1) a.2
    | inr h => exact h

theorem stopped_iff {m : Nat} {z : Point Nat} (start : Accounts m z)
    (d : Nat) (u : Tape Nat) (n : Nat) :
    (stopped m d u z n).1 = false ↔ ∃ i, i < n ∧ Boundary m d u z i := by
  constructor
  · intro h
    induction n with
    | zero => cases h
    | succ n ih =>
      cases q : (stopped m d u z n).1 with
      | false =>
        obtain ⟨i,p,b⟩ := ih q
        exact ⟨i,Nat.le_trans p (Nat.le_succ _),b⟩
      | true =>
        refine ⟨n,Nat.lt_succ_self _,(live_iff start _ _ _).mp q,fun p => ?_⟩
        have r := (live_iff start _ _ _).mpr p
        rw [h] at r
        cases r
  · intro h
    obtain ⟨i,v,w⟩ := h
    exact congrArg Prod.fst ((boundary_data w).2 n v)

end PellReserve

namespace PellReserve

@[noinline] def pellScaleWord (x c : UInt64) : UInt64 := x*c

def pellStepWord (x p t : UInt64) : UInt64 :=
  let q := p + t
  if pellScaleWord q 4294967296 ≤ x then q else p

/-- Most significant half, using only additions, multiplication and comparison. -/
def pellTopWord (x : UInt64) : UInt64 :=
  let p := (0 : UInt64)
  let p := pellStepWord x p 2147483648
  let p := pellStepWord x p 1073741824
  let p := pellStepWord x p 536870912
  let p := pellStepWord x p 268435456
  let p := pellStepWord x p 134217728
  let p := pellStepWord x p 67108864
  let p := pellStepWord x p 33554432
  let p := pellStepWord x p 16777216
  let p := pellStepWord x p 8388608
  let p := pellStepWord x p 4194304
  let p := pellStepWord x p 2097152
  let p := pellStepWord x p 1048576
  let p := pellStepWord x p 524288
  let p := pellStepWord x p 262144
  let p := pellStepWord x p 131072
  let p := pellStepWord x p 65536
  let p := pellStepWord x p 32768
  let p := pellStepWord x p 16384
  let p := pellStepWord x p 8192
  let p := pellStepWord x p 4096
  let p := pellStepWord x p 2048
  let p := pellStepWord x p 1024
  let p := pellStepWord x p 512
  let p := pellStepWord x p 256
  let p := pellStepWord x p 128
  let p := pellStepWord x p 64
  let p := pellStepWord x p 32
  let p := pellStepWord x p 16
  let p := pellStepWord x p 8
  let p := pellStepWord x p 4
  let p := pellStepWord x p 2
  let p := pellStepWord x p 1
  p

def pellBottomWord (x : UInt64) : UInt64 := x - pellScaleWord (pellTopWord x) 4294967296

def pellHiWord (a b : UInt64) : UInt64 :=
  let u := pellTopWord a
  let v := pellTopWord b
  let x := pellBottomWord a
  let y := pellBottomWord b
  let c := u*y + pellTopWord (x*y)
  let d := x*v + pellBottomWord c
  u*v + pellTopWord c + pellTopWord d

def pellPayWord (room a b : UInt64) : UInt64 :=
  if pellHiWord a b = 0 then if a*b ≤ room then 1 else 0 else 0

def pellTripleWord (room d b y : UInt64) : UInt64 :=
  if d = 0 then 1 else
  if pellHiWord b y = 0 then pellPayWord room d (b*y) else 0

def pellAdmitWord (d t b x y : UInt64) : UInt64 :=
  let rx := 18446744073709551615 - x
  let ry := 18446744073709551615 - y
  if pellPayWord rx t x = 1 then
    if pellTripleWord (rx - t*x) d b y = 1 then
      if pellPayWord ry t y = 1 then pellPayWord (ry - t*y) b x else 0
    else 0
  else 0

def pellXWord (ok d t b x y : UInt64) : UInt64 :=
  if ok = 1 then x + (t*x + if d = 0 then 0 else d*(b*y)) else x

def pellYWord (ok t b x y : UInt64) : UInt64 :=
  if ok = 1 then y + (t*y + b*x) else y

def pellActivateWord (live d t b x y : UInt64) : UInt64 :=
  if live = 1 then pellAdmitWord d t b x y else 0

end PellReserve

namespace PellReserve
open ExactProduct WordRecoveryBasis
abbrev capacity : Nat := 18446744073709551615
abbrev full : UInt64 := 18446744073709551615

theorem difference (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a-b).toNat = a.toNat-b.toNat := by
  have t := CoinArithmetic.nsub_add h
  have u := CoinArithmetic.nsub_add (Nat.le_trans h (Nat.le_of_lt (word_bound a)))
  have small : a.toNat-b.toNat < width :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq t)) (word_bound a)
  have e : width-b.toNat+a.toNat = a.toNat-b.toNat+width := by
    calc
      _ = width-b.toNat+(a.toNat-b.toNat+b.toNat) := congrArg (width-b.toNat+·) t.symm
      _ = _ := by rw [Nat.add_left_comm,u]
  rw [UInt64.toNat_sub]
  change (width-b.toNat+a.toNat)%width = _
  rw [e,period _ _ (by decide : 0 < width)]
  exact modSmall small

theorem top_matches (a : UInt64) : pellTopWord a = top a := rfl

theorem bottom_matches (a : UInt64) : pellBottomWord a = bottom a := by
  apply UInt64.toNat_inj.mp
  change (a-top a*4294967296).toNat = _
  have s := scale (top a) (Nat.succ_le_succ (high_bound a))
  have e : (bottom a).toNat+(top a*4294967296).toNat=a.toNat := by
    rw [s,Nat.add_comm]
    exact natural_halves a
  have le : (top a*4294967296).toNat ≤ a.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)
  rw [difference _ _ le]
  exact CoinArithmetic.nadd_cancel _ ((CoinArithmetic.nsub_add le).trans e.symm)

theorem high_matches (a b : UInt64) : pellHiWord a b = hi a b := by
  unfold pellHiWord hi
  simp only [-eq_self,top_matches,bottom_matches]
  rfl

theorem admissible_product (a b : UInt64) :
    pellHiWord a b = 0 ↔ a.toNat * b.toNat < width := by
  rw [high_matches]
  exact fits _ _

private theorem ifPass {p : Prop} [e : Decidable p] (v : UInt64) :
    (if p then v else 0) = (1:UInt64) ↔ p ∧ v = 1 := by
  cases e with
  | isTrue t => exact ⟨fun h => ⟨t,h⟩,fun h => h.2⟩
  | isFalse t => exact ⟨fun h => absurd h (by decide : (0:UInt64) ≠ 1),fun h => absurd h.1 t⟩

theorem pay_iff (r a b : UInt64) :
    pellPayWord r a b = 1 ↔ a.toNat*b.toNat ≤ r.toNat := by
  unfold pellPayWord
  constructor
  · intro h
    obtain ⟨clear,g⟩ := (ifPass _).mp h
    have e := (UInt64.le_iff_toNat_le).mp ((ifPass _).mp g).1
    rw [small_mul a b ((admissible_product _ _).mp clear)] at e
    exact e
  · intro h
    have e := Nat.lt_of_le_of_lt h (word_bound _)
    apply (ifPass _).mpr
    refine ⟨(admissible_product _ _).mpr e,(ifPass _).mpr ⟨?_,rfl⟩⟩
    apply (UInt64.le_iff_toNat_le).mpr
    rw [small_mul _ _ e]
    exact h

theorem triple_iff (r d b y : UInt64) :
    pellTripleWord r d b y = 1 ↔ d.toNat*(b.toNat*y.toNat) ≤ r.toNat := by
  unfold pellTripleWord
  cases (inferInstance : Decidable (d=0)) with
  | isTrue e =>
    rw [ifYes _ _ e]
    constructor
    · intro _
      rw [e,show (0:UInt64).toNat=0 from rfl,Nat.zero_mul]
      exact Nat.zero_le _
    · exact fun _ => rfl
  | isFalse e =>
    rw [ifNo _ _ e]
    constructor
    · intro h
      obtain ⟨clear,s⟩ := (ifPass _).mp h
      have u := (pay_iff _ _ _).mp s
      rw [small_mul b y ((admissible_product _ _).mp clear)] at u
      exact u
    · intro h
      have nonzero : ¬d.toNat=0 := fun p => e (UInt64.toNat_inj.mp p)
      have lo : 1 ≤ d.toNat := Nat.pos_of_ne_zero nonzero
      have q := Nat.mul_le_mul_right (b.toNat*y.toNat) lo
      rw [Nat.one_mul] at q
      have f := Nat.lt_of_le_of_lt (Nat.le_trans q h) (word_bound r)
      apply (ifPass _).mpr
      refine ⟨(admissible_product _ _).mpr f,(pay_iff _ _ _).mpr ?_⟩
      rw [small_mul _ _ f]
      exact h

end PellReserve

namespace PellReserve

def readPoint (z : Point UInt64) : Point Nat := (z.1.toNat,z.2.toNat)

def convert (u : Tape UInt64) : Tape Nat := fun n => readPoint (u n)

theorem initial (z : Point UInt64) : Accounts capacity (readPoint z) :=
  (accounts_iff _ _).mpr ⟨ExactProduct.cap _,ExactProduct.cap _⟩

private theorem debit (x a b : UInt64) (other : Nat) (test : UInt64 → UInt64)
    (evaluate : ∀ r, test r = 1 ↔ other ≤ r.toNat) :
    pellPayWord (full-x) a b = 1 ∧ test (full-x-a*b) = 1 ↔
      a.toNat*b.toNat + other ≤ capacity-x.toNat := by
  have bal : (full-x).toNat = capacity-x.toNat := difference full x (ExactProduct.cap _)
  have detail (h : a.toNat*b.toNat ≤ (full-x).toNat) :
      test (full-x-a*b) = 1 ↔ a.toNat*b.toNat+other ≤ (full-x).toNat := by
    have e := ExactProduct.small_mul a b (Nat.lt_of_le_of_lt h (ExactProduct.word_bound _))
    have v : (a*b).toNat ≤ (full-x).toNat := by rw [e];exact h
    have w := difference _ _ v
    rw [e] at w
    have k := evaluate (full-x-a*b)
    rw [w] at k
    exact k.trans (allowance h other)
  rw [← bal]
  constructor
  · intro h
    exact (detail ((pay_iff _ _ _).mp h.1)).mp h.2
  · intro h
    have v := Nat.le_trans (Nat.le_add_right _ _) h
    exact ⟨(pay_iff _ _ _).mpr v,(detail v).mpr h⟩

theorem admit_iff (d t b x y : UInt64) :
    pellAdmitWord d t b x y = 1 ↔
      Affordable capacity d.toNat (readPoint (t,b)) (readPoint (x,y)) := by
  have X := debit x t x (d.toNat*(b.toNat*y.toNat))
    (fun r => pellTripleWord r d b y) (fun r => triple_iff r d b y)
  have Y := debit y t y (b.toNat*x.toNat)
    (fun r => pellPayWord r b x) (fun r => pay_iff r b x)
  unfold pellAdmitWord
  constructor
  · intro h
    obtain ⟨p,q⟩ := (ifPass _).mp h
    obtain ⟨v,w⟩ := (ifPass _).mp q
    exact ⟨X.mp ⟨p,v⟩,Y.mp ((ifPass _).mp w)⟩
  · intro h
    obtain ⟨p,q⟩ := X.mpr h.1
    exact (ifPass _).mpr ⟨p,(ifPass _).mpr ⟨q,(ifPass _).mpr (Y.mpr h.2)⟩⟩

theorem next_fits (d t b x y : UInt64) :
    pellAdmitWord d t b x y = 1 ↔
      Accounts capacity (move d.toNat (readPoint (t,b)) (readPoint (x,y))) :=
  (admit_iff _ _ _ _ _).trans (conservation_test (initial _) _ _)

def Flag (v : UInt64) : Prop := v=0 ∨ v=1

private theorem flagStep {p : Prop} [e : Decidable p] {v : UInt64} (h : Flag v) :
    Flag (if p then v else 0) := by
  cases e with
  | isTrue _ => exact h
  | isFalse _ => exact Or.inl rfl

theorem flag (live d t b x y : UInt64) :
    Flag (pellActivateWord live d t b x y) := by
  unfold pellActivateWord
  apply flagStep
  unfold pellAdmitWord
  apply flagStep
  apply flagStep
  apply flagStep
  unfold pellPayWord
  apply flagStep
  apply flagStep
  exact Or.inr rfl

theorem active_iff (live d t b x y : UInt64) :
    pellActivateWord live d t b x y = 1 ↔ live = 1 ∧
      Accounts capacity (move d.toNat (readPoint (t,b)) (readPoint (x,y))) := by
  unfold pellActivateWord
  constructor
  · intro h
    obtain ⟨p,q⟩ := (ifPass _).mp h
    exact ⟨p,(next_fits _ _ _ _ _).mp q⟩
  · intro h
    exact (ifPass _).mpr ⟨h.1,(next_fits _ _ _ _ _).mpr h.2⟩

end PellReserve

namespace PellReserve
open WordRecoveryBasis ExactProduct

/-- The state and both external commands are words. The two output
    coordinates are computed from the same old pair. -/
abbrev Machine := UInt64 × Point UInt64

def tick (d : UInt64) (u : Point UInt64) (s : Machine) : Machine :=
  let v := pellActivateWord s.1 d u.1 u.2 s.2.1 s.2.2
  (v, pellXWord v d u.1 u.2 s.2.1 s.2.2, pellYWord v u.1 u.2 s.2.1 s.2.2)

def run (d : UInt64) (u : Tape UInt64) (z : Point UInt64) : Nat → Machine
  | 0 => (1,z)
  | n+1 => tick d (u n) (run d u z n)

def code (b : Bool) : UInt64 := if b=true then 1 else 0
def observe (w : Machine) : UInt64 × Point Nat := (w.1,readPoint w.2)
def view (s : State Nat) : UInt64 × Point Nat := (code s.1,s.2)
def masked (s : State Nat) : UInt64 × Point Nat :=
  (code s.1,s.2.1%width,s.2.2%width)

theorem masked_iff (s : State Nat) :
    masked s = view s ↔ Accounts capacity s.2 := by
  constructor
  · intro h
    have x : s.2.1%width=s.2.1 := congrArg (fun z => z.2.1) h
    have y : s.2.2%width=s.2.2 := congrArg (fun z => z.2.2) h
    have v := modBound (by decide : 0 < width) s.2.1
    have w := modBound (by decide : 0 < width) s.2.2
    rw [x] at v
    rw [y] at w
    exact (accounts_iff _ _).mpr ⟨Nat.le_of_lt_succ v,Nat.le_of_lt_succ w⟩
  · intro h
    obtain ⟨v,w⟩ := (accounts_iff _ _).mp h
    unfold masked
    rw [modSmall (Nat.succ_le_succ v : s.2.1<width),modSmall (Nat.succ_le_succ w : s.2.2<width)]
    rfl

private def Low (w : UInt64) (x : Nat) : Prop := w.toNat=x%width
private theorem leaf (x : UInt64) : Low x x.toNat := (modSmall (word_bound x)).symm

private theorem sum {a b : UInt64} {x y : Nat} (h : Low a x) (g : Low b y) :
    Low (a+b) (x+y) := by
  unfold Low at *
  rw [UInt64.toNat_add,h,g]
  change ((x%width)+(y%width))%width=_
  rw [addReduce _ _ _ (by decide),addReduceR _ _ _ (by decide)]

private theorem times {a b : UInt64} {x y : Nat} (h : Low a x) (g : Low b y) :
    Low (a*b) (x*y) := by
  unfold Low at *
  rw [UInt64.toNat_mul,h,g]
  change ((x%width)*(y%width))%width=_
  rw [mulReduce _ _ _ (by decide),mulReduceR _ _ _ (by decide)]

private theorem guarded (d b y : UInt64) :
    Low (if d=0 then 0 else d*(b*y)) (d.toNat*(b.toNat*y.toNat)) := by
  cases (inferInstance : Decidable (d=0)) with
  | isTrue h =>
    rw [ifYes _ _ h,h,show (0:UInt64).toNat=0 from rfl,Nat.zero_mul]
    exact leaf 0
  | isFalse h =>
    rw [ifNo _ _ h]
    exact times (leaf _) (times (leaf _) (leaf _))

private theorem pair {x y a b : Nat} (h : x=a) (g : y=b) : (x,y)=(a,b) := by
  rw [h,g]

theorem direct_mask (d t b x y : UInt64) :
    observe (1,pellXWord 1 d t b x y,pellYWord 1 t b x y) =
      masked (true, move d.toNat (readPoint (t,b)) (readPoint (x,y))) := by
  have p := sum (leaf x) (sum (times (leaf t) (leaf x)) (guarded d b y))
  have q := sum (leaf y) (sum (times (leaf t) (leaf y)) (times (leaf b) (leaf x)))
  exact congrArg (Prod.mk 1) (pair p q)

private theorem still (d t b x y : UInt64) :
    observe (0,pellXWord 0 d t b x y,pellYWord 0 t b x y) =
      masked (false,readPoint (x,y)) := ((masked_iff (false,readPoint (x,y))).mpr (initial (x,y))).symm

theorem tick_mask (d : UInt64) (u z : Point UInt64) (b : Bool) :
    observe (tick d u (code b,z)) =
      masked (advance capacity d.toNat (readPoint u) (b,readPoint z)) := by
  obtain ⟨t,c⟩ := u
  obtain ⟨x,y⟩ := z
  cases b with
  | false =>
    rw [frozen (s:=(false,readPoint (x,y))) rfl]
    exact still d t c x y
  | true =>
    have e : pellActivateWord (code true) d t c x y=pellAdmitWord d t c x y := by
      unfold pellActivateWord
      rw [ifYes _ _ (by rfl : code true = 1)]
    dsimp only [tick]
    rw [e]
    cases detects capacity d.toNat (readPoint (t,c)) (readPoint (x,y)) with
    | isTrue ok =>
      rw [accepts (s:=(true,readPoint (x,y))) rfl ok,(admit_iff _ _ _ _ _).mpr ok]
      exact direct_mask _ _ _ _ _
    | isFalse no =>
      have p : pellAdmitWord d t c x y=0 := by
        have flags := flag (code true) d t c x y
        rw [e] at flags
        cases flags with
        | inl v => exact v
        | inr v => exact absurd ((admit_iff _ _ _ _ _).mp v) no
      rw [refuses (s:=(true,readPoint (x,y))) rfl no,p]
      exact still _ _ _ _ _

theorem transfer {w : Machine} {s : State Nat} (exact_now : observe w=view s)
    (d : UInt64) (u : Point UInt64) :
    observe (tick d u w) = view (advance capacity d.toNat (readPoint u) s) ↔
      Accounts capacity (advance capacity d.toNat (readPoint u) s).2 := by
  obtain ⟨f,z⟩ := w
  obtain ⟨b,t⟩ := s
  have e : f=code b := congrArg Prod.fst exact_now
  have h : readPoint z=t := congrArg Prod.snd exact_now
  rw [e,← h,tick_mask]
  exact masked_iff _

end PellReserve

namespace PellReserve

def trajectory (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) : State Nat :=
  stopped capacity d.toNat (convert u) (readPoint z) n

def free (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) : Point Nat :=
  raw d.toNat (convert u) (readPoint z) n

/-- At every time through the given horizon, exact equality with the
    controlled mathematical orbit is equivalent to the two capacity laws.
    The backwards implication holds by range alone. -/
theorem through_iff (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    (∀ i, i ≤ n → observe (run d u z i) = view (trajectory d u z i)) ↔
    (∀ i, i ≤ n → Accounts capacity (trajectory d u z i).2) := by
  constructor
  · intro h i hi
    have e : readPoint (run d u z i).2 = (trajectory d u z i).2 :=
      congrArg Prod.snd (h i hi)
    rw [← e]
    exact initial _
  · intro budget i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (Nat.le_trans (Nat.le_succ _) hi)
      exact (transfer e d (u i)).mpr (budget _ hi)

theorem exact_at (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    observe (run d u z n) = view (trajectory d u z n) :=
  (through_iff d u z n).mpr
    (fun i _ => invariant (initial z) d.toNat (convert u) i) n (Nat.le_refl n)

theorem read_at (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    readPoint (run d u z n).2 = (trajectory d u z n).2 :=
  congrArg Prod.snd (exact_at d u z n)

theorem status (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    (run d u z n).1 = code (trajectory d u z n).1 :=
  congrArg Prod.fst (exact_at d u z n)

theorem live_word (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    (run d u z n).1 = 1 ↔ Accounts capacity (free d u z n) := by
  have p := live_iff (initial z) d.toNat (convert u) n
  rw [status]
  have v (a : Bool) : code a=1 ↔ a=true := by
    cases a with
    | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | false => exact ⟨fun h => absurd h (by decide : (0:UInt64)≠1),fun h => by cases h⟩
  exact (v _).trans p

theorem raw_exact_iff (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    readPoint (run d u z n).2 = free d u z n ↔ (run d u z n).1 = 1 := by
  rw [read_at]
  exact ((agrees_iff (initial z) d.toNat (convert u) n).trans
    (live_iff (initial z) d.toNat (convert u) n)).trans (live_word _ _ _ _).symm

theorem stop_word (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    (run d u z n).1 = 0 ↔
    ∃ i, i < n ∧ Boundary capacity d.toNat (convert u) (readPoint z) i := by
  rw [status]
  have v (a : Bool) : code a=0 ↔ a=false := by
    cases a with
    | false => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | true => exact ⟨fun h => absurd h (by decide : (1:UInt64)≠0),fun h => by cases h⟩
  exact (v _).trans (stopped_iff (initial z) d.toNat (convert u) n)

theorem held_at {d : UInt64} {u : Tape UInt64} {z : Point UInt64} {i : Nat}
    (cut : Boundary capacity d.toNat (convert u) (readPoint z) i) :
    observe (run d u z i)=(1,free d u z i) ∧
    ∀ n, i<n → observe (run d u z n)=(0,free d u z i) := by
  refine ⟨?_,fun n v => ?_⟩
  · rw [exact_at,trajectory,(boundary_data cut).1]; rfl
  · rw [exact_at,trajectory,(boundary_data cut).2 n v]; rfl

theorem machine_conserves (d : UInt64) (u : Tape UInt64) (z : Point UInt64)
    (units : ∀ i, UnitStep d.toNat (convert u i)) (n : Nat) :
    Conserves d.toNat (readPoint z) (readPoint (run d u z n).2) := by
  rw [read_at]
  exact limited_conservation _ _ _ _ units n

end PellReserve

namespace PellReserve
open CoinArithmetic

instance signed : Base Int where
  ac := add_comm
  aa := add_assoc
  az := add_zero
  mc := mul_comm
  ma := mul_assoc
  mu := mul_one
  mz := mul_zero
  dist := mul_add
  cancellation := by
    intro x y z h
    have e : x+z+ -z=y+z+ -z := congrArg (· + -z) h
    rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at e
    exact e

/-- This is the original signed quadratic form, including negative values. -/
def energy (d : Nat) (z : Point Nat) : Int :=
  Pell.norm (Int.ofNat d) (Int.ofNat z.1) (Int.ofNat z.2)

private theorem square (n : Nat) :
    (Int.ofNat n)^2 = Int.ofNat (n*n) :=
  congrArg Int.ofNat (congrArg (fun t => t*n) (Nat.one_mul n))

private theorem representation (d : Nat) (z : Point Nat) :
    Rep (energy d z) (z.1*z.1) (d*(z.2*z.2)) := by
  unfold energy Pell.norm
  rw [square,square,sub_def]
  have c := rep_add (rep_ofNat (z.1*z.1)) (rep_neg (rep_ofNat (d*(z.2*z.2))))
  rw [Nat.zero_add] at c
  exact c

private theorem represents_iff {a b c d : Nat} {s t : Int}
    (h : Rep s a b) (g : Rep t c d) : s=t ↔ a+d=c+b := by
  constructor
  · intro p
    cases p
    have u := (le_rep h g).mp (le_refl _)
    have v := (le_rep g h).mp (le_refl _)
    exact Nat.le_antisymm u v
  · exact rep_eq h g

theorem form_iff (d : Nat) (z w : Point Nat) :
    energy d w=energy d z ↔ Conserves d z w :=
  represents_iff (representation d w) (representation d z)

theorem generator_iff (d : Nat) (u : Point Nat) :
    energy d (u.1+1,u.2)=1 ↔ UnitStep d u := by
  have e := represents_iff (representation d (u.1+1,u.2)) (rep_ofNat 1)
  rw [Nat.add_comm 1] at e
  exact e

theorem integer_product (d t b x y : Int) :
    Pell.norm d (move d (t,b) (x,y)).1 (move d (t,b) (x,y)).2 =
    Pell.norm d (t+1) b * Pell.norm d x y := by
  rw [same_shape]
  exact Pell.brahmagupta _ _ _ _ _

theorem product_law (d : Nat) (u z : Point Nat) :
    energy d (move d u z)=energy d (u.1+1,u.2)*energy d z := by
  obtain ⟨t,b⟩ := u
  obtain ⟨x,y⟩ := z
  rw [same_shape]
  exact Pell.brahmagupta (Int.ofNat d) (Int.ofNat (t+1))
    (Int.ofNat b) (Int.ofNat x) (Int.ofNat y)

/-- No unit hypothesis. Rejected transitions have multiplier one.
    This recurrence is evaluated over mathematical signed integers. -/
theorem signed_step (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat) :
    energy d.toNat (readPoint (run d u z (n+1)).2) =
    (if (run d u z (n+1)).1=1 then
       energy d.toNat ((convert u n).1+1,(convert u n).2)
     else 1) * energy d.toNat (readPoint (run d u z n).2) := by
  rw [read_at,read_at,status]
  unfold trajectory
  rw [stopped]
  cases h : (stopped capacity d.toNat (convert u) (readPoint z) n).1 with
  | false =>
    rw [frozen h,h,ifNo _ _ (by decide : code false ≠ 1),one_mul]
  | true =>
    cases detects capacity d.toNat (convert u n)
        (stopped capacity d.toNat (convert u) (readPoint z) n).2 with
    | isTrue ok =>
      rw [accepts h ok]
      exact product_law _ _ _
    | isFalse no =>
      rw [refuses h no]
      exact (one_mul _).symm

theorem signed_invariant (d : UInt64) (u : Tape UInt64) (z : Point UInt64)
    (units : ∀ i, UnitStep d.toNat (convert u i)) (n : Nat) :
    Pell.norm (Int.ofNat d.toNat)
      (Int.ofNat (run d u z n).2.1.toNat) (Int.ofNat (run d u z n).2.2.toNat) =
    Pell.norm (Int.ofNat d.toNat) (Int.ofNat z.1.toNat) (Int.ofNat z.2.toNat) :=
  (form_iff _ _ _).mpr (machine_conserves d u z units n)

theorem nonsquare_family {d : Nat} (ns : ∀ k : Nat, d≠k^2) (height : Nat) :
    ∃ x y : Nat, height<x ∧ 0<y ∧ x^2=d*y^2+1 ∧ UnitStep d (x-1,y) ∧
    ∀ z n, energy d (raw d (fun _ => (x-1,y)) z n) = energy d z := by
  obtain ⟨x,y,p,q,v⟩ := Pell.infinitude ns height
  have one : 1 ≤ x := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) p
  have sq (n : Nat) : n^2=n*n := congrArg (·*n) (Nat.one_mul n)
  have h : UnitStep d (x-1,y) := by
    rw [sq,sq] at v
    change (x-1+1)*(x-1+1)=_
    rw [nsub_add one]
    exact v
  exact ⟨x,y,p,q,v,h,fun z n =>
    (form_iff _ _ _).mpr (flow d (fun _ => (x-1,y)) z (fun _ => h) n)⟩

end PellReserve

namespace PellReserve

theorem lower (d : Nat) (u : Tape Nat) (z : Point Nat) (pos : 0<z.1)
    (strict : ∀ i, 0<(u i).1) (n : Nat) : z.1+n ≤ (raw d u z n).1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_right _ _) ih)
    have one : 1 ≤ (u n).1*(raw d u z n).1 := Nat.mul_pos (strict n) h
    change z.1+n+1 ≤ _
    exact Nat.add_le_add ih (Nat.le_trans one (Nat.le_add_right _ _))

theorem finite_run (d : UInt64) (u : Tape UInt64) (z : Point UInt64)
    (pos : 0 < z.1.toNat) (strict : ∀ i, 0<(u i).1.toNat) :
    ∃ i, i<capacity ∧ Boundary capacity d.toNat (convert u) (readPoint z) i := by
  have v := lower d.toNat (convert u) (readPoint z) pos strict capacity
  have h : capacity < (free d u z capacity).1 :=
    Nat.lt_of_lt_of_le ((Nat.zero_add capacity) ▸ Nat.add_lt_add_right pos capacity) v
  have no : ¬ Accounts capacity (free d u z capacity) :=
    fun p => Nat.not_le_of_lt h ((accounts_iff _ _).mp p).1
  apply (stopped_iff (initial z) d.toNat (convert u) capacity).mp
  cases e : (stopped capacity d.toNat (convert u) (readPoint z) capacity).1 with
  | true => exact absurd ((live_iff (initial z) d.toNat (convert u) capacity).mp e) no
  | false => rfl

/-- Here the mathematical diagonal coefficient is 2^64. It is not a word.
    Computing the additive increment allows both extremes without wrapping. -/
theorem largest_diagonal (d b : UInt64) :
    full.toNat+1 = ExactProduct.width ∧
    pellAdmitWord d full b 0 0 = 1 ∧
    pellAdmitWord d full b 1 0 ≠ 1 := by
  refine ⟨rfl,(admit_iff _ _ _ _ _).mpr ?_,fun h => ?_⟩
  · dsimp only [Affordable,cost,readPoint]
    rw [show (0:UInt64).toNat=0 from rfl,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · have v := ((admit_iff _ _ _ _ _).mp h).1
    have e : full.toNat*1 ≤ capacity-1 := Nat.le_trans (Nat.le_add_right _ _) v
    exact absurd e (by decide)

theorem vanishing_factor :
    pellTripleWord 0 0 full full = 1 ∧ ¬ full.toNat * full.toNat ≤ capacity := by
  exact ⟨(triple_iff _ _ _ _).mpr (by decide),by decide⟩

abbrev two : Tape UInt64 := fun _ => (2,2)
abbrev start : Point UInt64 := (1,0)
def orbit (i : Nat) : Point Nat := free 2 two start i

theorem doubling (i : Nat) : (orbit i).1*(orbit i).1 = 2*((orbit i).2*(orbit i).2)+1 := by
  have h : Conserves 2 (1,0) (orbit i) :=
    flow (R:=Nat) 2 (fun _ => (2,2)) (1,0) (fun _ => by exact (rfl : (9:Nat)=9)) i
  change _+0=1+_ at h
  rw [Nat.add_comm 1] at h
  exact h

theorem next_pair {i a b : Nat} (h : orbit i=(a,b)) :
    orbit (i+1)=(a+(2*a+2*(2*b)),b+(2*b+2*a)) :=
  congrArg (move 2 (2,2)) h

theorem critical : orbit 25=(6882627592338442563,4866752642924153522) := by
  have h₀ : orbit 0=(1,0) := rfl
  have h_1 : orbit 1=(3,2) := next_pair h₀
  have h_2 : orbit 2=(17,12) := next_pair h_1
  have h_3 : orbit 3=(99,70) := next_pair h_2
  have h_4 : orbit 4=(577,408) := next_pair h_3
  have h_5 : orbit 5=(3363,2378) := next_pair h_4
  have h_6 : orbit 6=(19601,13860) := next_pair h_5
  have h_7 : orbit 7=(114243,80782) := next_pair h_6
  have h_8 : orbit 8=(665857,470832) := next_pair h_7
  have h_9 : orbit 9=(3880899,2744210) := next_pair h_8
  have h_10 : orbit 10=(22619537,15994428) := next_pair h_9
  have h_11 : orbit 11=(131836323,93222358) := next_pair h_10
  have h_12 : orbit 12=(768398401,543339720) := next_pair h_11
  have h_13 : orbit 13=(4478554083,3166815962) := next_pair h_12
  have h_14 : orbit 14=(26102926097,18457556052) := next_pair h_13
  have h_15 : orbit 15=(152139002499,107578520350) := next_pair h_14
  have h_16 : orbit 16=(886731088897,627013566048) := next_pair h_15
  have h_17 : orbit 17=(5168247530883,3654502875938) := next_pair h_16
  have h_18 : orbit 18=(30122754096401,21300003689580) := next_pair h_17
  have h_19 : orbit 19=(175568277047523,124145519261542) := next_pair h_18
  have h_20 : orbit 20=(1023286908188737,723573111879672) := next_pair h_19
  have h_21 : orbit 21=(5964153172084899,4217293152016490) := next_pair h_20
  have h_22 : orbit 22=(34761632124320657,24580185800219268) := next_pair h_21
  have h_23 : orbit 23=(202605639573839043,143263821649299118) := next_pair h_22
  have h_24 : orbit 24=(1180872205318713601,835002744095575440) := next_pair h_23
  have h_25 : orbit 25=(6882627592338442563,4866752642924153522) := next_pair h_24
  exact h_25

theorem beyond : orbit 26=(40114893348711941777,28365513113449345692) :=
  next_pair critical

theorem cutoff : Boundary capacity (2:UInt64).toNat (convert two) (readPoint start) 25 := by
  change Accounts capacity (orbit 25) ∧ ¬Accounts capacity (orbit 26)
  rw [critical,beyond]
  exact ⟨(accounts_iff _ _).mpr (by decide),fun h => absurd ((accounts_iff _ _).mp h).1 (by decide)⟩

theorem precise (n : Nat) : (run 2 two start n).1 = 1 ↔ n ≤ 25 := by
  apply (live_word _ _ _ _).trans
  constructor
  · intro h
    cases Nat.lt_or_ge 25 n with
    | inl v => exact absurd (earlier v h) cutoff.2
    | inr v => exact v
  · intro h
    exact earlier h cutoff.1

theorem final_pair (n : Nat) (h : 25 < n) :
    observe (run 2 two start n)=(0,6882627592338442563,4866752642924153522) := by
  exact ((held_at (d:=2) (u:=two) (z:=start) cutoff).2 n h).trans (congrArg (Prod.mk 0) critical)

theorem infinite_but_stopped (n : Nat) (h : 25<n) :
    (∃ x y : Int, n<x ∧ 0<y ∧ Pell.norm 2 x y=1) ∧
    (run 2 two start n).1=0 ∧ readPoint (run 2 two start n).2 ≠ orbit n ∧
    energy 2 (readPoint (run 2 two start n).2)=1 := by
  have off : (run 2 two start n).1=0 := congrArg Prod.fst (final_pair n h)
  refine ⟨Pell.sqrtTwo n,off,?_,?_⟩
  · intro e
    have v := (raw_exact_iff 2 two start n).mp e
    rw [off] at v
    exact absurd v (by decide)
  · exact signed_invariant 2 two start (fun _ => rfl) n

end PellReserve

namespace PellReserve

/-- Count positive off-diagonal commands only. In particular identity
    commands can be inserted without advancing this counter. -/
def pulses (u : Tape Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if 0<(u i).2 then pulses u i+1 else pulses u i

def Under (z w : Point Nat) : Prop := z.1≤w.1 ∧ z.2≤w.2

def Minimum (e : Nat) (v : Point Nat) (d : Nat) (p : Point Nat) : Prop :=
  v.1≤p.1 ∧ v.2≤p.2 ∧ e*v.2≤d*p.2

theorem order_step {d e : Nat} {v p z w : Point Nat}
    (h : Minimum e v d p) (a : Under z w) :
    Under (move e v z) (move d p w) := by
  obtain ⟨t,b⟩ := v
  obtain ⟨k,c⟩ := p
  obtain ⟨x,y⟩ := z
  obtain ⟨r,s⟩ := w
  rw [same_shape,same_shape]
  have u := Nat.succ_le_succ h.1
  exact ⟨Nat.add_le_add (Nat.mul_le_mul u a.1) (Nat.mul_le_mul h.2.2 a.2),
    Nat.add_le_add (Nat.mul_le_mul u a.2) (Nat.mul_le_mul h.2.1 a.1)⟩

private theorem from_right {d e : Nat} {v p w : Point Nat}
    (small : v.2≤v.1+1) (big : v.1+1≤e*v.2)
    (h : Minimum e v d p) (a : 0<w.2) :
    Under (move e v (1,0)) (move d p w) := by
  have aux : Under (0,1) w := ⟨Nat.zero_le _,a⟩
  have two := order_step h aux
  have first : Under (move e v (1,0)) (move e v (0,1)) := by
    obtain ⟨t,b⟩ := v
    rw [same_shape,same_shape]
    dsimp only [Under]
    simp only [-eq_self,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
    exact ⟨big,small⟩
  exact ⟨Nat.le_trans first.1 two.1,Nat.le_trans first.2 two.2⟩

/-- The extra alternative at zero pulses includes the start (0,1).
    After the first pulse its image dominates the reference column. -/
theorem envelope {e : Nat} {v : Point Nat} (small : v.2≤v.1+1) (big : v.1+1≤e*v.2)
    {d : Nat} {u : Tape Nat} (basis : ∀ i, 0<(u i).2 → Minimum e v d (u i))
    {z : Point Nat} (initially : 0<z.1 ∨ 0<z.2) (n : Nat) :
    Under (raw e (fun _ => v) (1,0) (pulses u n)) (raw d u z n) ∨
      pulses u n=0 ∧ 0<(raw d u z n).2 := by
  induction n with
  | zero =>
    cases initially with
    | inl a => exact Or.inl ⟨a,Nat.zero_le _⟩
    | inr b => exact Or.inr ⟨rfl,b⟩
  | succ n ih =>
    rw [pulses,show raw d u z (n+1)=move d (u n) (raw d u z n) from rfl]
    cases Nat.lt_or_ge 0 (u n).2 with
    | inl hi =>
      rw [ifYes _ _ hi,raw]
      left
      cases ih with
      | inl a => exact order_step (basis n hi) a
      | inr b =>
        rw [b.1]
        exact from_right small big (basis n hi) b.2
    | inr lo =>
      rw [ifNo _ _ (Nat.not_lt_of_ge lo)]
      cases ih with
      | inl a =>
        exact Or.inl ⟨Nat.le_trans a.1 (Nat.le_add_right _ _),Nat.le_trans a.2 (Nat.le_add_right _ _)⟩
      | inr b =>
        exact Or.inr ⟨b.1,Nat.le_trans b.2 (Nat.le_add_right _ _)⟩

theorem service_limit {e : Nat} {v : Point Nat} (small : v.2≤v.1+1)
    (big : v.1+1≤e*v.2) {k : Nat}
    (overflow : ¬ Accounts capacity (raw e (fun _ => v) (1,0) (k+1)))
    {d : UInt64} {u : Tape UInt64}
    (basis : ∀ i, 0<(convert u i).2 → Minimum e v d.toNat (convert u i))
    {z : Point UInt64} (pos : 0<z.1.toNat ∨ 0<z.2.toNat) {n : Nat}
    (live : (run d u z n).1=1) : pulses (convert u) n ≤ k := by
  have a := (accounts_iff _ _).mp ((live_word _ _ _ _).mp live)
  have init : 0<(readPoint z).1 ∨ 0<(readPoint z).2 := pos
  cases envelope small big basis init n with
  | inl h =>
    have fits := (accounts_iff capacity (raw e (fun _ => v) (1,0) (pulses (convert u) n))).mpr
      ⟨Nat.le_trans h.1 a.1, Nat.le_trans h.2 a.2⟩
    cases Nat.lt_or_ge k (pulses (convert u) n) with
    | inl p => exact absurd (earlier p fits) overflow
    | inr p => exact p
  | inr h => rw [h.1];exact Nat.zero_le _

theorem pulses_full {u : Tape Nat} (h : ∀ i, 0<(u i).2) (n : Nat) :
    pulses u n=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pulses,ifYes _ _ (h n),ih]

end PellReserve

namespace PellReserve

private theorem threshold {d : Nat} {u : Point Nat} (high : 2≤d)
    (h : UnitStep d u) (pulse : 0<u.2) : 1≤u.1 := by
  have two := Nat.mul_le_mul high (Nat.mul_le_mul pulse pulse)
  have low : 3≤(u.1+1)*(u.1+1) := by
    rw [show (u.1+1)*(u.1+1)=d*(u.2*u.2)+1 from h]
    exact Nat.succ_le_succ two
  cases Nat.lt_or_ge u.1 1 with
  | inl v =>
    have r := Nat.succ_le_succ (Nat.le_of_lt_succ v)
    exact absurd (Nat.le_trans low (Nat.mul_le_mul r r)) (by decide)
  | inr v => exact v

theorem floor_two {u : Point Nat} (h : UnitStep 2 u) (pulse : 0<u.2) :
    Minimum 2 (2,2) 2 u := by
  have one := Nat.succ_le_succ (threshold (Nat.le_refl _) h pulse)
  have low : 4≤2*(u.2*u.2)+1 := by
    rw [← show (u.1+1)*(u.1+1)=2*(u.2*u.2)+1 from h]
    exact Nat.mul_le_mul one one
  have big : 2 ≤ u.2 := by
    cases Nat.lt_or_ge u.2 2 with
    | inr v => exact v
    | inl v =>
      have s := Nat.le_of_lt_succ v
      have l := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul s s))
      exact absurd (Nat.le_trans low l) (by decide)
  refine ⟨?_,big,Nat.mul_le_mul_left 2 big⟩
  have more : 9 ≤ (u.1+1)*(u.1+1) := by
    rw [show (u.1+1)*(u.1+1)=2*(u.2*u.2)+1 from h]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul big big))
  cases Nat.lt_or_ge u.1 2 with
  | inl v => exact absurd (Nat.le_trans more (Nat.mul_le_mul v v)) (by decide)
  | inr v => exact v

theorem floor_all {d : Nat} {u : Point Nat} (high : 2≤d)
    (h : UnitStep d u) (pulse : 0<u.2) : Minimum 3 (1,1) d u := by
  refine ⟨threshold high h pulse,pulse,?_⟩
  cases Nat.lt_or_ge 2 d with
  | inl hi => exact Nat.mul_le_mul hi pulse
  | inr hi =>
    have e := Nat.le_antisymm hi high
    cases e
    exact Nat.le_trans (by decide : 3*1≤2*2) (floor_two h pulse).2.2

abbrev three : Tape UInt64 := fun _ => (1,1)
def slow (i : Nat) : Point Nat := free 3 three start i

theorem slow_step {i a b : Nat} (h : slow i=(a,b)) :
    slow (i+1)=(a+(1*a+3*(1*b)),b+(1*b+1*a)) :=
  congrArg (move 3 (1,1)) h

theorem long_column : slow 34=(13969685227624439047,8065401526663308356) := by
  have h_0 : slow 0=(1,0) := rfl
  have h_1 : slow 1=(2,1) := slow_step h_0
  have h_2 : slow 2=(7,4) := slow_step h_1
  have h_3 : slow 3=(26,15) := slow_step h_2
  have h_4 : slow 4=(97,56) := slow_step h_3
  have h_5 : slow 5=(362,209) := slow_step h_4
  have h_6 : slow 6=(1351,780) := slow_step h_5
  have h_7 : slow 7=(5042,2911) := slow_step h_6
  have h_8 : slow 8=(18817,10864) := slow_step h_7
  have h_9 : slow 9=(70226,40545) := slow_step h_8
  have h_10 : slow 10=(262087,151316) := slow_step h_9
  have h_11 : slow 11=(978122,564719) := slow_step h_10
  have h_12 : slow 12=(3650401,2107560) := slow_step h_11
  have h_13 : slow 13=(13623482,7865521) := slow_step h_12
  have h_14 : slow 14=(50843527,29354524) := slow_step h_13
  have h_15 : slow 15=(189750626,109552575) := slow_step h_14
  have h_16 : slow 16=(708158977,408855776) := slow_step h_15
  have h_17 : slow 17=(2642885282,1525870529) := slow_step h_16
  have h_18 : slow 18=(9863382151,5694626340) := slow_step h_17
  have h_19 : slow 19=(36810643322,21252634831) := slow_step h_18
  have h_20 : slow 20=(137379191137,79315912984) := slow_step h_19
  have h_21 : slow 21=(512706121226,296011017105) := slow_step h_20
  have h_22 : slow 22=(1913445293767,1104728155436) := slow_step h_21
  have h_23 : slow 23=(7141075053842,4122901604639) := slow_step h_22
  have h_24 : slow 24=(26650854921601,15386878263120) := slow_step h_23
  have h_25 : slow 25=(99462344632562,57424611447841) := slow_step h_24
  have h_26 : slow 26=(371198523608647,214311567528244) := slow_step h_25
  have h_27 : slow 27=(1385331749802026,799821658665135) := slow_step h_26
  have h_28 : slow 28=(5170128475599457,2984975067132296) := slow_step h_27
  have h_29 : slow 29=(19295182152595802,11140078609864049) := slow_step h_28
  have h_30 : slow 30=(72010600134783751,41575339372323900) := slow_step h_29
  have h_31 : slow 31=(268747218386539202,155161278879431551) := slow_step h_30
  have h_32 : slow 32=(1002978273411373057,579069776145402304) := slow_step h_31
  have h_33 : slow 33=(3743165875258953026,2161117825702177665) := slow_step h_32
  have h_34 : slow 34=(13969685227624439047,8065401526663308356) := slow_step h_33
  exact h_34

theorem longest : Boundary capacity (3:UInt64).toNat (convert three) (readPoint start) 34 := by
  have e : slow 35=(52135575035238803162,30100488280951055759) := slow_step long_column
  change Accounts capacity (slow 34) ∧ ¬Accounts capacity (slow 35)
  rw [long_column,e]
  exact ⟨(accounts_iff _ _).mpr (by decide),fun h => absurd ((accounts_iff _ _).mp h).1 (by decide)⟩

theorem universal {d : UInt64} {u : Tape UInt64} {z : Point UInt64} {n : Nat}
    (high : 2≤d.toNat) (units : ∀ i, UnitStep d.toNat (convert u i))
    (pos : 0<z.1.toNat ∨ 0<z.2.toNat) (live : (run d u z n).1=1) :
    pulses (convert u) n ≤ 34 :=
  service_limit (e:=3) (v:=(1,1)) (by decide) (by decide) longest.2
    (fun i a => floor_all high (units i) a) pos live

theorem special {u : Tape UInt64} {z : Point UInt64} {n : Nat}
    (units : ∀ i, UnitStep 2 (convert u i))
    (pos : 0<z.1.toNat ∨ 0<z.2.toNat) (live : (run 2 u z n).1=1) :
    pulses (convert u) n ≤ 25 :=
  service_limit (e:=2) (d:=2) (v:=(2,2)) (by decide) (by decide) cutoff.2
    (fun i a => floor_two (units i) a) pos live

theorem sharp_horizons :
    (∀ i, UnitStep 3 (convert three i)) ∧ (∀ i, UnitStep 2 (convert two i)) ∧
    pulses (convert three) 34=34 ∧ pulses (convert two) 25=25 ∧
    (run 3 three start 34).1=1 ∧ (run 3 three start 35).1=0 ∧
    (run 2 two start 25).1=1 ∧ (run 2 two start 26).1=0 :=
  ⟨fun _ => rfl,fun _ => rfl,
    pulses_full (u:=convert three) (fun _ => Nat.lt_succ_self 0) 34,
    pulses_full (u:=convert two) (fun _ => by exact (by decide : 0<2)) 25,
    (live_word _ _ _ _).mpr longest.1,
    (stop_word _ _ _ _).mpr ⟨34,Nat.lt_succ_self _,longest⟩,
    (precise _).mpr (Nat.le_refl _),
    (stop_word _ _ _ _).mpr ⟨25,Nat.lt_succ_self _,cutoff⟩⟩

end PellReserve

namespace PellReserve

/-- Count a pulse when it really entered the state transition. The first
    rejected command and every later command are excluded. -/
def accepted (d : UInt64) (u : Tape UInt64) (z : Point UInt64) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let k := accepted d u z i
    if (run d u z (i+1)).1=1 then if 0<(convert u i).2 then k+1 else k else k

theorem pulse_agreement {d : UInt64} {u : Tape UInt64} {z : Point UInt64} {n : Nat}
    (live : (run d u z n).1=1) : accepted d u z n=pulses (convert u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := (live_word d u z n).mpr
      (earlier (Nat.le_succ n) ((live_word d u z (n+1)).mp live))
    rw [accepted,ifYes _ _ live,ih prev,pulses]

theorem prefix_limit {d : UInt64} {u : Tape UInt64} {z : Point UInt64} {k : Nat}
    (front : ∀ i, (run d u z i).1=1 → pulses (convert u) i ≤ k)
    (n : Nat) : accepted d u z n ≤ k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases (inferInstance : Decidable ((run d u z (n+1)).1=1)) with
    | isTrue yes => rw [pulse_agreement yes];exact front _ yes
    | isFalse no => rw [accepted,ifNo _ _ no];exact ih

theorem at_most_thirty_four {d : UInt64} {u : Tape UInt64} {z : Point UInt64}
    (high : 2≤d.toNat) (units : ∀ i, UnitStep d.toNat (convert u i))
    (pos : 0<z.1.toNat ∨ 0<z.2.toNat) (n : Nat) : accepted d u z n ≤ 34 :=
  prefix_limit (fun _ live => universal high units pos live) n

theorem at_most_twenty_five {u : Tape UInt64} {z : Point UInt64}
    (units : ∀ i, UnitStep 2 (convert u i))
    (pos : 0<z.1.toNat ∨ 0<z.2.toNat) (n : Nat) : accepted 2 u z n ≤ 25 :=
  prefix_limit (fun _ live => special units pos live) n

theorem best_limits (all twoOnly : Nat) :
    ((∀ (d : UInt64) (u : Tape UInt64) (z : Point UInt64) (n : Nat), 2≤d.toNat → (∀ i, UnitStep d.toNat (convert u i)) →
      (0<z.1.toNat ∨ 0<z.2.toNat) → accepted d u z n ≤ all) ↔ 34≤all) ∧
    ((∀ (u : Tape UInt64) (z : Point UInt64) (n : Nat), (∀ i, UnitStep 2 (convert u i)) →
      (0<z.1.toNat ∨ 0<z.2.toNat) → accepted 2 u z n ≤ twoOnly) ↔ 25≤twoOnly) := by
  obtain ⟨p,q,a,b,k,_,t,_⟩ := sharp_horizons
  have pos : 0<start.1.toNat ∨ 0<start.2.toNat := Or.inl (Nat.lt_succ_self _)
  have f := (pulse_agreement k).trans a
  have g := (pulse_agreement t).trans b
  constructor
  · constructor
    · intro h
      rw [← f]
      exact h 3 three start 34 (by decide) p pos
    · exact fun h _ _ _ n high units nz => Nat.le_trans (at_most_thirty_four high units nz n) h
  · constructor
    · intro h
      rw [← g]
      exact h two start 25 q pos
    · exact fun h _ _ n units nz => Nat.le_trans (at_most_twenty_five units nz n) h

abbrev shear : Tape UInt64 := fun _ => (0,1)

theorem degenerate (n : Nat) : free 0 shear start n=(1,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change move 0 (0,1) (free 0 shear start n) = _
    rw [ih]
    dsimp only [move,cost]
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_add]
    rfl

theorem smaller_radicand :
    (∀ i, UnitStep 0 (convert shear i)) ∧ accepted 0 shear start capacity=capacity := by
  have fits : Accounts capacity (free 0 shear start capacity) := by
    rw [degenerate]
    exact (accounts_iff _ _).mpr ⟨by decide,Nat.le_refl _⟩
  have live := (live_word _ _ _ _).mpr fits
  exact ⟨fun _ => rfl,(pulse_agreement live).trans
    (pulses_full (u:=convert shear) (fun _ => Nat.lt_succ_self 0) _)⟩

theorem at_origin (n : Nat) : accepted 3 three (0,0) n=n := by
  have stays : free 3 three (0,0) n=(0,0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (move 3 (1,1)) ih
  have fits : Accounts capacity (free 3 three (0,0) n) := by
    rw [stays]
    exact (accounts_iff _ _).mpr ⟨Nat.zero_le _,Nat.zero_le _⟩
  exact (pulse_agreement ((live_word _ _ _ _).mpr fits)).trans
    (pulses_full (u:=convert three) (fun _ => Nat.lt_succ_self 0) _)

end PellReserve

namespace PellReserve

theorem stationary {d : Nat} {u : Point Nat} (unit : UnitStep d u)
    (quiet : u.2=0) (z : Point Nat) : move d u z=z := by
  have v : (u.1+1)*(u.1+1)=1 := by
    unfold UnitStep at unit
    rw [quiet,Nat.mul_zero,Nat.mul_zero] at unit
    exact unit
  have le : u.1+1 ≤ 1 := by
    have q := Nat.mul_le_mul_left (u.1+1) (Nat.succ_le_succ (Nat.zero_le u.1))
    rw [v,Nat.mul_one] at q
    exact q
  have e := Nat.le_zero.mp (Nat.le_of_succ_le_succ le)
  dsimp only [move,cost]
  rw [quiet,e,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero]
  rfl

theorem raw_nonzero {d : Nat} {u : Tape Nat} {z : Point Nat}
    (h : 0<z.1 ∨ 0<z.2) (n : Nat) :
    0<(raw d u z n).1 ∨ 0<(raw d u z n).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    cases ih with
    | inl v => exact Or.inl (Nat.le_trans v (Nat.le_add_right _ _))
    | inr v => exact Or.inr (Nat.le_trans v (Nat.le_add_right _ _))

theorem motion {d : Nat} {u z : Point Nat} (positive : 0<d)
    (pos : 0<z.1 ∨ 0<z.2) (pulse : 0<u.2) : move d u z ≠ z := by
  intro h
  cases pos with
  | inl hx =>
    have costY := Nat.add_pos_right (u.1*z.2) (Nat.mul_pos pulse hx)
    have v : z.2<(move d u z).2 := Nat.lt_add_of_pos_right costY
    rw [h] at v
    exact Nat.lt_irrefl _ v
  | inr hy =>
    have costX := Nat.add_pos_right (u.1*z.1) (Nat.mul_pos positive (Nat.mul_pos pulse hy))
    have v : z.1<(move d u z).1 := Nat.lt_add_of_pos_right costX
    rw [h] at v
    exact Nat.lt_irrefl _ v

private theorem after {d m : Nat} {p s : Point Nat} {v : Bool}
    (idle : (advance m d p (v,s)).1=false) :
    (advance m d p (v,s)).2=s := by
  cases v with
  | false => rfl
  | true =>
    cases detects m d p s with
    | isTrue h => rw [accepts (s:=(true,s)) rfl h] at idle;cases idle
    | isFalse h => rw [refuses (s:=(true,s)) rfl h]

theorem moves_iff {d : UInt64} {u : Tape UInt64} {z : Point UInt64}
    (positive : 0<d.toNat) (pos : 0<z.1.toNat ∨ 0<z.2.toNat)
    (n : Nat) (unit : UnitStep d.toNat (convert u n)) :
    readPoint (run d u z (n+1)).2 ≠ readPoint (run d u z n).2 ↔
      (run d u z (n+1)).1=1 ∧ 0<(convert u n).2 := by
  have delta (live : (run d u z (n+1)).1=1) :
      readPoint (run d u z (n+1)).2 ≠ readPoint (run d u z n).2 ↔ 0<(convert u n).2 := by
    have prev := (live_word d u z n).mpr
      (earlier (Nat.le_succ n) ((live_word d u z (n+1)).mp live))
    rw [(raw_exact_iff _ _ _ _).mpr live,(raw_exact_iff _ _ _ _).mpr prev]
    constructor
    · intro h
      cases Nat.lt_or_ge 0 (convert u n).2 with
      | inl v => exact v
      | inr v => exact absurd (stationary unit (Nat.le_zero.mp v) (free d u z n)) h
    · exact motion positive (raw_nonzero (z:=readPoint z) pos n)
  constructor
  · intro h
    cases t : (trajectory d u z (n+1)).1 with
    | true =>
      have live : (run d u z (n+1)).1=1 := (status _ _ _ _).trans (congrArg code t)
      exact ⟨live,(delta live).mp h⟩
    | false =>
      apply absurd _ h
      rw [read_at,read_at]
      exact after (v:=(trajectory d u z n).1) (s:=(trajectory d u z n).2)
        (m:=capacity) (d:=d.toNat) (p:=convert u n) t
  · exact fun h => (delta h.1).mpr h.2

end PellReserve
