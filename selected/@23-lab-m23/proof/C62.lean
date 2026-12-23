/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# A bounded orbit for two squares

The preserved integer area determines the hidden side when the two known
coordinates have positive length. The mirror and spin move among positive
lattice sites until giving two squares or a nontrivial divisor. Count actual
transitions separately from reads after stopping. The first stretch admits
a verified direct evaluation with an exact logarithmic search.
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
theorem sub_self (x : Int) : x - x = 0 := add_neg_cancel x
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
theorem sub_eq_zero_of_eq {x y : Int} (h : x = y) : x - y = 0 := by rw [h]; exact sub_self y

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
theorem pos_ofNat_succ (n : Nat) : (0 : Int) < Int.ofNat (n + 1) :=
  (lt_rep (rep_ofNat 0) (rep_ofNat (n + 1))).mpr (Nat.succ_le_succ (Nat.zero_le _))
theorem pos_cases {x : Int} (h : 0 < x) : ∃ n : Nat, x = Int.ofNat (n + 1) := by
  cases x with
  | ofNat n =>
    cases n with | zero => exact absurd h (lt_irrefl 0) | succ n => exact ⟨n, rfl⟩
  | negSucc n =>
    have := (lt_rep (rep_ofNat 0) (rep_self (Int.negSucc n))).mp h; exact absurd this (Nat.not_succ_le_zero _)
theorem mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨m, rfl⟩ := pos_cases hx; obtain ⟨n, rfl⟩ := pos_cases hy; show (0 : Int) < Int.ofNat ((m + 1) * (n + 1))
  rw [Nat.mul_succ]; exact pos_ofNat_succ _
theorem sub_pos_of_lt {x y : Int} (h : x < y) : 0 < y - x := by
  have := add_lt_add_of_lt_of_le h (le_refl (-x)); rwa [add_neg_cancel] at this
theorem lt_of_sub_pos {x y : Int} (h : 0 < y - x) : x < y := by
  have := add_lt_add_of_lt_of_le h (le_refl x); rwa [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at this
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
/-- `ring_eq l rfl` proves a commutative-ring identity whose atoms are listed in `l`. -/
theorem ring_eq (l : List Int) {a b : Int} {ea eb : Ex} [ra : Reify l a ea] [rb : Reify l b eb]
    (h : isNil (norm (.sub ea eb)) = true) : a = b := by
  rw [← ra.ok, ← rb.ok]; exact ring_ok _ ea eb h

end CoinArithmetic

namespace Zagier
open CoinArithmetic
private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_add_right_cancel {a b : Nat} (k : Nat) (h : a + k = b + k) : a = b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.succ.inj h)

private theorem nat_add_left_cancel {a b : Nat} (k : Nat) (h : k + a = k + b) : a = b :=
  nat_add_right_cancel k (by rw [Nat.add_comm a, Nat.add_comm b]; exact h)

private theorem lt_mul_aux {k a b r s : Nat} (hr : r < k) (hab : a < b) : k * a + r < k * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (k * a))
    (Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k (Nat.succ_le_of_lt hab)) (Nat.le_add_right _ s))

/-- uniqueness of the remainder -/
private theorem rem_unique {k a b r s : Nat} (hr : r < k) (hs : s < k) (h : k * a + r = k * b + s) : r = s := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    have h1 : k * a + r < k * b + s := lt_mul_aux hr hab
    rw [h] at h1; exact absurd h1 (Nat.lt_irrefl _)
  | inr hab =>
    cases Nat.eq_or_lt_of_le hab with
    | inl e => rw [e] at h; exact nat_add_left_cancel _ h
    | inr hba =>
      have h1 : k * b + s < k * a + r := lt_mul_aux hs hba
      rw [h] at h1; exact absurd h1 (Nat.lt_irrefl _)

private theorem iteY {P : Prop} {s : Decidable P} (h : P) {A : Sort _} {a b : A} :
    @ite A P s a b=a := by cases s with | isTrue _ => rfl | isFalse e => exact (e h).elim
private theorem iteN {P : Prop} {s : Decidable P} (h : ¬P) {A : Sort _} {a b : A} :
    @ite A P s a b=b := by cases s with | isFalse _ => rfl | isTrue e => exact (h e).elim
private theorem dYes {P : Prop} {s : Decidable P} (h : P) {A : Sort _} {f : P → A} {g : ¬P → A} :
    @dite A P s f g=f h := by cases s with | isTrue _ => rfl | isFalse e => exact (e h).elim
private theorem dNo {P : Prop} {s : Decidable P} (h : ¬P) {A : Sort _} {f : P → A} {g : ¬P → A} :
    @dite A P s f g=g h := by cases s with | isFalse _ => rfl | isTrue e => exact (h e).elim
private theorem tailSub (y k : Nat) : (y+k)-y=k := by
  induction y with
  | zero => rw [Nat.zero_add]; rfl
  | succ y ih => rw [Nat.succ_add,Nat.succ_sub_succ,ih]
private theorem subRecover {x y : Nat} (h : y≤x) : y+(x-y)=x := by
  obtain ⟨k,e⟩:=Nat.le.dest h; rw [← e,tailSub]
private noncomputable def count : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,x,y => if y≤x then count fuel (x-y) y+1 else 0
private theorem countSpec (y : Nat) (hy : 0<y) (f x : Nat) (hx : x<f) :
    y*count f x y+Nat.modCore.go y hy f x hx=x := by
  induction f generalizing x with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ f ih =>
    rw [Nat.modCore.go.eq_1]; unfold count
    cases Nat.decLe y x with
    | isTrue h =>
      simp only [iteY h,dYes (A:=Nat) h]; rw [Nat.mul_succ,Nat.add_comm (y*_ ) y,Nat.add_assoc,ih,subRecover h]
    | isFalse h => simp only [iteN h,dNo (A:=Nat) h]; exact Nat.zero_add _
private noncomputable def quotient (x y : Nat) := count (x+1) x y
private theorem qr (x y : Nat) (hy : 0<y) : y*quotient x y+x%y=x := by
  cases x with
  | zero => unfold quotient count; rw [iteN (Nat.not_le_of_lt hy)]; rfl
  | succ x =>
    change y*quotient (x+1) y+Nat.mod (x+1) y=x+1
    rw [Nat.mod.eq_2]
    cases Nat.decLe y (x+1) with
    | isTrue h =>
      simp only [iteY h]; unfold Nat.modCore; simp only [dYes hy]
      exact countSpec y hy _ _ _
    | isFalse h =>
      simp only [iteN h]; unfold quotient count; simp only [iteN h]; exact Nat.zero_add _

private theorem remCoreLt (y : Nat) (hy : 0<y) (f x : Nat) (hx : x<f) : Nat.modCore.go y hy f x hx<y := by
  induction f generalizing x with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ f ih =>
    rw [Nat.modCore.go.eq_1]
    cases Nat.decLe y x with
    | isTrue h => rw [dYes h]; apply ih
    | isFalse h => rw [dNo h]; exact Nat.lt_of_not_ge h
private theorem remLt (x y : Nat) (hy : 0<y) : x%y<y := by
  cases x with
  | zero => exact hy
  | succ x =>
    change Nat.mod (x+1) y<y; rw [Nat.mod.eq_2]
    cases Nat.decLe y (x+1) with
    | isTrue h => rw [iteY h]; unfold Nat.modCore; rw [dYes hy]; apply remCoreLt
    | isFalse h => rw [iteN h]; exact Nat.lt_of_not_ge h
private theorem modFromDvd {x y : Nat} (hy : 0<y) (hd : y ∣ x) : x%y=0 := by
  obtain ⟨k,e⟩ := hd
  exact rem_unique (remLt x y hy) hy ((qr x y hy).trans e)
private theorem members {β : Type} {a z : β} {l : List β} : z∈a::l ↔ z=a ∨ z∈l :=
  ⟨fun h => by cases h with | head => exact .inl rfl | tail _ h => exact .inr h,
   fun h => h.elim (fun e => e ▸ List.Mem.head _) (List.Mem.tail _)⟩
private theorem distinctCons {β : Type} {a : β} {l : List β} : (a::l).Nodup ↔ a∉l ∧ l.Nodup := by
  constructor
  · intro h; cases h with | cons v k => exact ⟨fun ka => v _ ka rfl,k⟩
  · intro ⟨v,k⟩; exact .cons (fun b hb e => v (e ▸ hb)) k
private theorem ite_pos {α : Type} {p : Prop} [inst : Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x :=
  match inst with | isTrue _ => rfl | isFalse hn => False.elim (hn h)
private theorem ite_neg {α : Type} {p : Prop} [inst : Decidable p] {x y : α} (h : ¬ p) :
    (if p then x else y) = y :=
  match inst with | isTrue hp => False.elim (h hp) | isFalse _ => rfl

private noncomputable def del {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | u :: us => if u = a then us else u :: del a us

private theorem eraseSpec {α : Type} [DecidableEq α] {a : α} {l : List α} (nd : l.Nodup)
    (mem : a ∈ l) : (del a l).Nodup ∧ (del a l).length + 1 = l.length ∧
    ∀ z, z ∈ del a l ↔ z ≠ a ∧ z ∈ l := by
  induction l with
  | nil => cases mem
  | cons u us ih =>
    obtain ⟨out, tail⟩ := distinctCons.mp nd
    if eqn : u = a then
      subst u
      dsimp only [del]
      rw [ite_pos (inst := _) rfl]
      exact ⟨tail, rfl, fun z => ⟨fun h => ⟨fun e => out (e ▸ h), .tail _ h⟩,
        fun ⟨ne, h⟩ => (members.mp h).resolve_left ne⟩⟩
    else
      obtain ⟨nd', len, iff⟩ := ih tail ((members.mp mem).resolve_left (Ne.symm eqn))
      dsimp only [del]
      rw [ite_neg (inst := _) eqn]
      refine ⟨distinctCons.mpr ⟨fun h => out ((iff _).mp h).2, nd'⟩, congrArg Nat.succ len, fun z => ?_⟩
      constructor
      · intro p; cases members.mp p with
        | inl e => exact ⟨e ▸ eqn,members.mpr (.inl e)⟩
        | inr v => exact ⟨((iff _).mp v).1,.tail _ ((iff _).mp v).2⟩
      · intro ⟨ne,h⟩; cases members.mp h with
        | inl e => exact members.mpr (.inl e)
        | inr v => exact .tail _ ((iff _).mpr ⟨ne,v⟩)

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
def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
abbrev Triple := Int × Int × Int
private def area : Triple → Int | (x,y,z) => x*x + 4*(y*z)
private def good (p : Nat) (t : Triple) :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ area t = p
private instance (p t) : Decidable (good p t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
private def spin : Triple → Triple
  | (x,y,z) => if x+z < y then (x+2*z, z, y-x-z)
    else if x < 2*y then (2*y-x, y, x+z-y) else (x-2*y, x+z-y, y)
private def flip : Triple → Triple | (x,y,z) => (x,z,y)

private theorem tripleEq {a b c d e f : Int} (h : a=d) (i : b=e) (j : c=f) : (a,b,c)=(d,e,f) := by cases h; cases i; cases j; rfl
private theorem up (x : Int) {v : Int} (h : 0<v) : x<x+v :=
  lt_of_sub_pos ((show x+v-x=v from ring_eq [x,v] rfl).symm ▸ h)
private theorem down (x : Int) {v : Int} (h : 0<v) : x-v<x :=
  lt_of_sub_pos ((show x-(x-v)=v from ring_eq [x,v] rfl).symm ▸ h)
private theorem addP {a b : Int} (h : 0<a) (k : 0<b) : 0<a+b := add_pos_of_pos_of_nonneg h (le_of_lt k)
private theorem enough {a : Int} (h : 0<a) : 1≤a := by obtain ⟨j,e⟩:=pos_cases h; rw [e]; exact (le_rep (rep_ofNat 1) (rep_ofNat _)).mpr (Nat.succ_le_succ (Nat.zero_le _))
private theorem unequal {a b : Int} (h : a<b) : a≠b := fun e => lt_irrefl _ (e ▸ h)
private theorem sideN {a b : Int} (h : ¬a<b) : b≤a := (lt_or_ge a b).elim (fun v => (h v).elim) id
private theorem factor {p : Nat} (hp : Prime p) {a b : Int} (ha : 0<a) (hb : 1<b)
    (h : (p:Int)=a*b) : a=1 := by
  obtain ⟨i,ea⟩:=pos_cases ha
  have one : (0:Int)<1 := by decide
  obtain ⟨j,eb⟩:=pos_cases (lt_of_lt_of_le one (le_of_lt hb))
  rw [ea,eb] at h; have pprod:=Int.ofNat.inj h
  cases hp.2 (i+1) ⟨j+1,pprod⟩ with
  | inl v => exact ea.trans (congrArg Int.ofNat v)
  | inr v =>
    have e : (i+1)*(j+1)=(i+1)*1 := pprod.symm.trans (v.symm.trans (Nat.mul_one _).symm)
    have bad:=Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) e
    exact False.elim ((unequal hb) (eb.trans (congrArg Int.ofNat bad)).symm)
private theorem preserves (t : Triple) : area (spin t)=area t := by
  obtain ⟨x,y,z⟩:=t; dsimp only [spin]
  split <;> (try split) <;> dsimp only [area] <;> exact ring_eq [x,y,z] rfl
private theorem outer {a b c : Int} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    spin (a,a+b+c,b)=(a+2*b,b,c) ∧ spin (a+2*b,b,c)=(a,a+b+c,b) := by
  have left:=up (a+b) hc
  have pos:=addP (addP ha hb) hc
  have right : b≤a+2*b+c := le_of_lt (lt_of_sub_pos ((show a+2*b+c-b=a+b+c from ring_eq [a,b,c] rfl).symm ▸ pos))
  have high : 2*b<a+2*b := lt_of_sub_pos ((show a+2*b-2*b=a from ring_eq [a,b] rfl).symm ▸ ha)
  constructor
  · dsimp only [spin]; rw [ite_pos (inst:=_) left]; exact tripleEq rfl rfl (ring_eq [a,b,c] rfl)
  · dsimp only [spin]
    rw [ite_neg (inst:=_) (not_le_of_lt (lt_of_sub_pos ((show a+2*b+c-b=a+b+c from ring_eq [a,b,c] rfl).symm ▸ pos)) ∘ le_of_lt),
        ite_neg (inst:=_) (not_le_of_lt high ∘ le_of_lt)]
    exact tripleEq (ring_eq [a,b] rfl) (ring_eq [a,b,c] rfl) rfl
private theorem middle {x y z : Int} (hx : 0<x) (hz : 0<z) (low : y<x+z) (high : x<2*y) :
    spin (x,y,z)=(2*y-x,y,x+z-y) ∧ spin (2*y-x,y,x+z-y)=(x,y,z) := by
  have wide : y<2*y-x+(x+z-y) := lt_of_sub_pos ((show 2*y-x+(x+z-y)-y=z from ring_eq [x,y,z] rfl).symm ▸ hz)
  constructor
  · dsimp only [spin]; rw [ite_neg (inst:=_) (not_le_of_lt low ∘ le_of_lt),ite_pos (inst:=_) high]
  · dsimp only [spin]; rw [ite_neg (inst:=_) (not_le_of_lt wide ∘ le_of_lt),ite_pos (inst:=_) (down (2*y) hx)]
    exact tripleEq (ring_eq [x,y] rfl) rfl (ring_eq [x,y,z] rfl)
private theorem action {p : Nat} (hp : Prime p) (mod4 : p % 4 = 1) {t : Triple}
    (ht : good p t) : good p (spin t) ∧ spin (spin t) = t := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨hx,hy,hz,h⟩ := ht
  change 0 < x at hx
  change 0 < y at hy
  change 0 < z at hz
  change x*x+4*(y*z) = (p : Int) at h
  have edge : x+z ≠ y := by
    intro e
    have eqn : (p : Int) = (x+2*z)*(x+2*z) := by rw [← h, ← e]; exact ring_eq [x,y,z] rfl
    have twice := mul_pos (by decide : (0:Int) < 2) hz
    have large := lt_of_le_of_lt (enough hx) (up x twice)
    exact (fun e => unequal large e.symm) (factor hp (addP hx twice) large eqn)
  have odd : x ≠ 2*y := by
    intro e
    have eqn : (p : Int) = 4*(y*y+y*z) := by rw [← h, e]; exact ring_eq [x,y,z] rfl
    obtain ⟨i,ei⟩:=pos_cases hy; obtain ⟨j,ej⟩:=pos_cases hz
    rw [ei,ej] at eqn
    have d : 4∣p := ⟨_, Int.ofNat.inj eqn⟩
    exact Nat.zero_ne_one ((modFromDvd (by decide : 0<4) d).symm.trans mod4)
  have same := (preserves (x,y,z)).trans h
  if left : x+z < y then
    let c := y-(x+z)
    have hc : 0 < c := sub_pos_of_lt left
    have sum : x+z+c = y := ring_eq [x,z,y] rfl
    have ⟨side, back⟩ := outer hx hz hc
    rw [sum] at side back
    rw [side] at same ⊢
    exact ⟨⟨addP hx (mul_pos (by decide) hz), hz, hc, same⟩, back⟩
  else if mid : x < 2*y then
    have low := lt_of_not_le (fun back => edge (le_antisymm back (sideN left)))
    have ⟨side, back⟩ := middle hx hz low mid
    rw [side] at same ⊢
    exact ⟨⟨sub_pos_of_lt mid, hy, sub_pos_of_lt low, same⟩, back⟩
  else
    let a := x-2*y
    have ha : 0 < a := sub_pos_of_lt (lt_of_not_le (fun back => odd (le_antisymm back (sideN mid))))
    have sum : a+2*y = x := ring_eq [x,y] rfl
    have ⟨back, side⟩ := outer ha hy hz
    rw [sum] at side back
    rw [side] at same ⊢
    exact ⟨⟨ha, addP (addP ha hy) hz, hy, same⟩, back⟩

private theorem fixedAxis {x y z : Int} (hy : 0<y) (hz : 0<z) (fix : spin (x,y,z)=(x,y,z)) : x=y := by
  have top:=congrArg Prod.fst fix
  cases (inferInstance : Decidable (x+z<y)) with
  | isTrue h =>
    dsimp only [spin] at top; rw [ite_pos (inst:=_) h] at top
    exact False.elim ((unequal (up x (mul_pos (by decide : (0:Int)<2) hz))) top.symm)
  | isFalse h =>
    dsimp only [spin] at top; rw [ite_neg (inst:=_) h] at top
    cases (inferInstance : Decidable (x<2*y)) with
    | isFalse v => rw [ite_neg (inst:=_) v] at top; exact False.elim (unequal (down x (mul_pos (by decide : (0:Int)<2) hy)) top)
    | isTrue v =>
      rw [ite_pos (inst:=_) v] at top; change 2*y-x=x at top
      obtain ⟨j,ej⟩:=pos_cases hy
      have e : 2*(y-x)=0 := (show 2*(y-x)=(2*y-x)-x from ring_eq [x,y] rfl).trans (sub_eq_zero_of_eq top)
      have z : y-x=0 := by
        cases k : y-x with
        | ofNat a => rw [k] at e; exact congrArg Int.ofNat (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (Int.ofNat.inj e : 2*a=2*0))
        | negSucc a => rw [k] at e; exact Int.noConfusion e
      exact (eq_of_sub_eq_zero z).symm
private theorem unique {p q : Nat} (hp : Prime p) (e : 4*q+1=p) {t : Triple} (ht : good p t) (fix : spin t=t) :
    t=(1,1,(q:Int)) := by
  obtain ⟨x,y,z⟩:=t; obtain ⟨hx,hy,hz,h⟩:=ht
  change x*x+4*(y*z)=(p:Int) at h; change 0<x at hx; change 0<z at hz
  have xy : x=y := fixedAxis hy hz fix
  have eqn : (p:Int)=x*(x+4*z) := by rw [←h,←xy]; exact ring_eq [x,z] rfl
  have one:=factor hp hx (lt_of_le_of_lt (enough hx) (up x (mul_pos (by decide : (0:Int)<4) hz))) eqn
  subst y; subst x; obtain ⟨j,ej⟩:=pos_cases hz; rw [ej] at h
  have eqv : 1+4*(j+1)=4*q+1 := by
    have z:=(Int.ofNat.inj h).trans e.symm; change 1*1+4*(1*(j+1))=4*q+1 at z; rw [Nat.one_mul,Nat.one_mul] at z; exact z
  have z:=Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (nat_add_right_cancel 1 ((Nat.add_comm _ _).trans eqv))
  exact tripleEq rfl rfl (ej.trans (congrArg Int.ofNat z))
private theorem evenPairs {α : Type} [DecidableEq α] (f : α → α) (l : List α) (nd : l.Nodup)
    (closed : ∀ x ∈ l, f x ∈ l) (inv : ∀ x ∈ l, f (f x) = x)
    (free : ∀ x ∈ l, f x ≠ x) : ∃ k, l.length = 2*k := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => subst n; exact ⟨0,rfl⟩
    | cons x xs =>
      obtain ⟨out, distinct⟩ := distinctCons.mp nd
      have top : x ∈ x::xs := .head _
      have partner := (members.mp (closed x top)).resolve_left (free x top)
      obtain ⟨nd', length, membership⟩ := eraseSpec distinct partner
      have tail {z} (h : z ∈ del (f x) xs) : z ∈ x::xs := .tail _ ((membership _).mp h).2
      obtain ⟨k,even⟩ := ih (del (f x) xs).length (by
        rw [← hn, List.length_cons, ← length]
        exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (del (f x) xs) nd' (by
        intro z hz
        have hz' := (membership _).mp hz
        have back := inv z (tail hz)
        apply (membership _).mpr
        exact ⟨fun e => out ((back.symm.trans ((congrArg f e).trans (inv x top))) ▸ hz'.2),
          (members.mp (closed z (tail hz))).resolve_left (fun e => hz'.1 (back.symm.trans (congrArg f e)))⟩)
        (fun z hz => inv z (tail hz)) (fun z hz => free z (tail hz)) rfl
      exact ⟨k+1, by rw [← hn, List.length_cons, ← length, even, Nat.mul_succ]⟩

private noncomputable def memDec {A : Type} [DecidableEq A] (a : A) (l : List A) : Decidable (a∈l) :=
  List.rec (motive:=fun q => Decidable (a∈q)) (isFalse (fun h => nomatch h))
    (fun b _ rec => if e : a=b then isTrue (members.mpr (.inl e)) else
      match rec with
      | isTrue yes => isTrue (.tail _ yes)
      | isFalse no => isFalse (fun h => (members.mp h).elim e no)) l

private theorem clean {α : Type} [DecidableEq α] (l : List α) :
    ∃ s : List α, s.Nodup ∧ ∀ x, x ∈ s ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨s, hs, mem⟩ := ih
    letI : Decidable (a∈s) := memDec a s
    if present : a ∈ s then
      exact ⟨s, hs, fun x => ⟨fun h => .tail _ ((mem x).mp h), fun h =>
        (members.mp h).elim (fun e => e ▸ present) (mem x).mpr⟩⟩
    else exact ⟨a::s, distinctCons.mpr ⟨present, hs⟩, fun x => ⟨fun h => members.mpr ((members.mp h).elim Or.inl (fun u => .inr ((mem x).mp u))),fun h => members.mpr ((members.mp h).elim Or.inl (fun u => .inr ((mem x).mpr u)))⟩⟩

private theorem keep {A : Type} (f : A → Bool) (x : A) (l : List A) : x∈l.filter f ↔ x∈l ∧ f x=true := by
  induction l with
  | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩
  | cons a l ih =>
    rw [List.filter.eq_2]
    cases hf : f a with
    | false =>
      exact ⟨fun h => ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩,fun h => ih.mpr ⟨(members.mp h.1).resolve_left (fun e => Bool.noConfusion (hf.symm.trans (e ▸ h.2))),h.2⟩⟩
    | true =>
      constructor
      · intro h; exact (members.mp h).elim (fun e => ⟨members.mpr (.inl e),e ▸ hf⟩) (fun v => ⟨.tail _ (ih.mp v).1,(ih.mp v).2⟩)
      · intro h; exact (members.mp h.1).elim (fun e => members.mpr (.inl e)) (fun v => .tail _ (ih.mpr ⟨v,h.2⟩))
private theorem enterMap {A B : Type} (f : A → B) {x : A} {l : List A} (h : x∈l) : f x∈l.map f := by
  induction h with | head => exact .head _ | tail _ _ ih => exact .tail _ ih
private theorem appendLeft {A : Type} {x : A} {l : List A} (r : List A) (h : x∈l) : x∈l++r := by
  induction h with | head => exact .head _ | tail _ _ ih => exact .tail _ ih
private theorem appendRight {A : Type} {x : A} {r : List A} (l : List A) (h : x∈r) : x∈l++r := by
  induction l with | nil => exact h | cons _ l ih => exact .tail _ ih
private theorem enterFlat {A B : Type} (f : A → List B) {x : A} {y : B} {l : List A}
    (h : x∈l) (hy : y∈f x) : y∈l.flatMap f := by
  induction h with | head => exact appendLeft _ hy | tail a _ ih => exact appendRight (f a) ih
private theorem finite (p : Nat) : ∃ l : List Triple, l.Nodup ∧ ∀ t, t∈l ↔ good p t := by
  let r:=List.range (p+1)
  let cube:=r.flatMap (fun (x : Nat) => r.flatMap (fun (y : Nat) => r.map (fun (z : Nat) => ((x:Int),(y:Int),(z:Int)))))
  obtain ⟨l,nd,mem⟩:=clean (cube.filter (fun t => decide (good p t)))
  refine ⟨l,nd,fun t => ⟨fun h => of_decide_eq_true ((keep _ _ _).mp ((mem _).mp h)).2,fun h => ?_⟩⟩
  apply (mem _).mpr; apply (keep _ _ _).mpr; refine ⟨?_,decide_eq_true h⟩
  obtain ⟨x,y,z⟩:=t; obtain ⟨hx,hy,hz,eqn⟩:=h
  obtain ⟨i,ei⟩:=pos_cases hx; obtain ⟨j,ej⟩:=pos_cases hy; obtain ⟨k,ek⟩:=pos_cases hz
  change x=Int.ofNat (i+1) at ei; change y=Int.ofNat (j+1) at ej; change z=Int.ofNat (k+1) at ek
  change x*x+4*(y*z)=(p:Int) at eqn
  rw [ei,ej,ek] at eqn ⊢
  have e : (i+1)*(i+1)+4*((j+1)*(k+1))=p := Int.ofNat.inj eqn
  have right : (j+1)*(k+1)≤p := Nat.le_trans
    (show (j+1)*(k+1)≤4*((j+1)*(k+1)) from by
      have z:=Nat.mul_le_mul_right ((j+1)*(k+1)) (by decide : 1≤4); rw [Nat.one_mul] at z; exact z)
    (e ▸ Nat.le_add_left _ _)
  have a : i+1≤p := Nat.le_trans (Nat.le_add_left _ _) (e ▸ Nat.le_add_right _ _)
  have b : j+1≤p := Nat.le_trans (Nat.le_add_left _ _) right
  have c : k+1≤p := Nat.le_trans (Nat.le_add_left _ _) ((Nat.mul_comm (j+1) (k+1)) ▸ right)
  exact enterFlat _ (rangeMem.mpr (Nat.lt_succ_of_le a)) (enterFlat _ (rangeMem.mpr (Nat.lt_succ_of_le b)) (enterMap _ (rangeMem.mpr (Nat.lt_succ_of_le c))))
private theorem findMem {α : Type} (P : α → Prop) [DecidablePred P] :
    (l : List α) → (∃ t ∈ l, P t) ∨ (∀ t ∈ l, ¬ P t)
  | [] => .inr (fun _ h => nomatch h)
  | a :: l =>
    if pa : P a then .inl ⟨a, .head _, pa⟩
    else match findMem P l with
      | .inl ⟨t, ht, pt⟩ => .inl ⟨t, .tail _ ht, pt⟩
      | .inr hn => .inr fun t ht pt =>
        (members.mp ht).elim (fun e => pa (e ▸ pt)) (fun m => hn t m pt)

theorem fermatTwoSquares {p : Nat} (hp : Prime p) (mod4 : p % 4 = 1) : ∃ a b : Nat, p = a^2+b^2 := by
  obtain ⟨l, nd, mem⟩ := finite p
  let q:=quotient p 4
  have weight : 4*q+1=p := by have v:=qr p 4 (by decide); rw [mod4] at v; exact v
  let e : Triple := (1,1,(q:Int))
  have positive : 0<q := Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt hp.1) (by rw [←weight,h]))
  have pos : (0:Int)<(q:Int) := (lt_rep (rep_ofNat 0) (rep_ofNat _)).mpr positive
  have he : e∈l := (mem e).mpr ⟨(by decide : (0:Int)<1),(by decide : (0:Int)<1),pos,by
    change 1*1+4*(1*(q:Int))=(p:Int)
    calc _=(4:Int)*(q:Int)+1 := ring_eq [(q:Int)] rfl
         _=_ := congrArg Int.ofNat weight⟩
  have se : spin e=e := by
    have side:=(middle (x:=1) (y:=1) (by decide) pos (up 1 pos) (by decide)).1
    exact side.trans (tripleEq (by decide) rfl (ring_eq [(q:Int)] rfl))
  have act {t} (h : t ∈ l) := action hp mod4 ((mem _).mp h)
  obtain ⟨nd', length, membership⟩ := eraseSpec nd he
  obtain ⟨k,even⟩ := evenPairs spin (del e l) nd' (by
    intro t h
    obtain ⟨ne, ht⟩ := (membership _).mp h
    exact (membership _).mpr ⟨fun eqn => ne ((act ht).2.symm.trans ((congrArg spin eqn).trans se)),
      (mem _).mpr (act ht).1⟩)
    (fun _ h => (act ((membership _).mp h).2).2) (fun t h fix =>
      ((membership _).mp h).1 (unique hp weight ((mem _).mp ((membership _).mp h).2) fix))
  rcases findMem (fun t => flip t = t) l with ⟨⟨x,y,z⟩, ht, fix⟩ | notFound
  · obtain ⟨hx,hy,hz,h⟩ := (mem _).mp ht
    have yz : z = y := congrArg (fun t : Triple => t.2.1) fix
    change 0 < x at hx
    change 0 < y at hy
    change x*x+4*(y*z) = (p:Int) at h
    obtain ⟨i,ex⟩:=pos_cases hx; obtain ⟨j,ey⟩:=pos_cases hy
    rw [yz,ey,ex] at h
    refine ⟨i+1,2*(j+1),(Int.ofNat.inj h).symm.trans ?_⟩
    change (i+1)*(i+1)+4*((j+1)*(j+1))=_
    rw [show ∀ x : Nat,x^2=x*x from fun x => congrArg (·*x) (Nat.one_mul x),
        show ∀ x : Nat,x^2=x*x from fun x => congrArg (·*x) (Nat.one_mul x)]
    simp only [-eq_self,nat_mul_assoc,Nat.mul_comm,nat_mul_left_comm,show 4=2*2 from rfl] <;> rfl
  · obtain ⟨j,impossible⟩ := evenPairs flip l nd (by
      rintro ⟨x,y,z⟩ ht
      obtain ⟨hx,hy,hz,h⟩ := (mem _).mp ht
      exact (mem _).mpr ⟨hx,hz,hy, by simpa only [-eq_self,flip, area, mul_comm z y] using h⟩)
      (fun ⟨_,_,_⟩ _ => rfl) (fun t ht fix => notFound t ht fix)
    have both : 2*j = 2*k+1 := impossible.symm.trans (length.symm.trans (congrArg Nat.succ even))
    exact False.elim (Nat.zero_ne_one (rem_unique (by decide : 0<2) (by decide : 1<2) both))

end Zagier

namespace CompositeFoundation.GeneralArithmetic
private theorem yesIf {c : Prop} [d : Decidable c] (h : c) {α : Type} {a b : α} :
    (if c then a else b)=a := by cases d with | isTrue _ => rfl | isFalse v => exact False.elim (v h)
private theorem noIf {c : Prop} [d : Decidable c] (h : ¬c) {α : Type} {a b : α} :
    (if c then a else b)=b := by cases d with | isFalse _ => rfl | isTrue v => exact False.elim (h v)
theorem pigeonhole_no_injection (n : Nat) (f : Nat → Nat) (bound : ∀ i, i≤n → f i<n)
    (inj : ∀ i j, i≤n → j≤n → f i=f j → i=j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (bound 0 (Nat.le_refl _))
  | succ n ih =>
    let terminalRow := f (n+1)
    let g := fun i => if f i=n then terminalRow else f i
    have small (i : Nat) (hi : i≤n) : f i≠terminalRow := by
      intro e
      have bad := inj i _ (Nat.le_succ_of_le hi) (Nat.le_refl _) e
      rw [bad] at hi;exact Nat.not_succ_le_self _ hi
    apply ih g
    · intro i hi
      unfold g
      if e : f i=n then
        rw [yesIf e]
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound (n+1) (Nat.le_refl _))) with
        | inl he => exact False.elim (small i hi (e.trans he.symm))
        | inr hl => exact hl
      else
        rw [noIf e]
        exact match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound i (Nat.le_succ_of_le hi))) with
          | .inl he => False.elim (e he) | .inr hl => hl
    · intro i j hi hj e
      apply inj i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
      unfold g at e
      if ai : f i=n then
        rw [yesIf ai] at e
        if aj : f j=n then exact ai.trans aj.symm else
          rw [noIf aj] at e;exact False.elim (small j hj e.symm)
      else
        rw [noIf ai] at e
        if aj : f j=n then
          rw [yesIf aj] at e;exact False.elim (small i hi e)
        else rw [noIf aj] at e;exact e
end CompositeFoundation.GeneralArithmetic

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

end WordRecoveryBasis

namespace TwoSquareEngine
open Zagier CoinArithmetic

def IntSpin (t : Triple) := Zagier.spin t
def IntFlip (t : Triple) := Zagier.flip t
def IntEnergy (t : Triple) := Zagier.area t

theorem integer_formula (x y z : Int) :
    IntSpin (x,y,z) =
      if x+z<y then (x+2*z,z,y-x-z)
      else if x<2*y then (2*y-x,y,x+z-y) else (x-2*y,x+z-y,y) := rfl

theorem integer_flip (x y z : Int) : IntFlip (x,y,z)=(x,z,y) := rfl

theorem integer_mass (x y z : Int) : IntEnergy (x,y,z)=x*x+4*(y*z) := rfl

theorem integer_polynomial (t : Triple) : IntEnergy (IntSpin t)=IntEnergy t :=
  Zagier.preserves t

theorem integer_axis {x y z : Int} (hy : 0<y) (hz : 0<z)
    (fix : IntSpin (x,y,z)=(x,y,z)) : x=y := Zagier.fixedAxis hy hz fix

theorem integer_reverse {x y z : Int} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (edge : x+z≠y) (odd : x≠2*y) :
    let t := IntSpin (x,y,z)
    0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ IntSpin t=(x,y,z) := by
  change 0<(Zagier.spin (x,y,z)).1 ∧ 0<(Zagier.spin (x,y,z)).2.1 ∧
    0<(Zagier.spin (x,y,z)).2.2 ∧ Zagier.spin (Zagier.spin (x,y,z))=(x,y,z)
  if left : x+z < y then
    let c := y-(x+z)
    have hc : 0<c := sub_pos_of_lt left
    have sum : x+z+c=y := ring_eq [x,z,y] rfl
    obtain ⟨side, back⟩ := Zagier.outer hx hz hc
    rw [sum] at side back
    rw [side]
    exact ⟨Zagier.addP hx (mul_pos (by decide) hz), hz, hc, back⟩
  else if mid : x<2*y then
    have low := lt_of_not_le (fun e => edge (le_antisymm e (Zagier.sideN left)))
    obtain ⟨side, back⟩ := Zagier.middle hx hz low mid
    rw [side]
    exact ⟨sub_pos_of_lt mid,hy,sub_pos_of_lt low,back⟩
  else
    let a := x-2*y
    have ha : 0<a := sub_pos_of_lt (lt_of_not_le (fun e => odd (le_antisymm e (Zagier.sideN mid))))
    have sum : a+2*y=x := ring_eq [x,y] rfl
    obtain ⟨back,side⟩ := Zagier.outer ha hy hz
    rw [sum] at side back
    rw [side]
    exact ⟨ha,Zagier.addP (Zagier.addP ha hy) hz,hy,back⟩

end TwoSquareEngine

set_option genInjectivity false
set_option genCtorIdx false
set_option backward.match.sparseCases false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

set_option linter.unusedSimpArgs false

namespace VietaJumping
universe u

private theorem subtractTail (x n : Nat) : x+n-n=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

private theorem branchYes {p : Prop} [i : Decidable p] {α : Sort u} {f : p → α} {g : ¬ p → α}
    (h : p) : dite p f g = f h := by cases i with | isTrue _ => rfl | isFalse no => exact False.elim (no h)

private theorem branchNo {p : Prop} [i : Decidable p] {α : Sort u} {f : p → α} {g : ¬ p → α}
    (h : ¬p) : dite p f g = g h := by cases i with | isTrue yes => exact False.elim (h yes) | isFalse _ => rfl

private theorem quotientStep (d : Nat) (hd : 0<d) (fuel x : Nat) (hf : x<fuel)
    (k : Nat) (hx : x=d*k) : Nat.div.go d hd fuel x hf=k := by
  induction fuel generalizing x k with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    rw [Nat.div.go.eq_1]
    cases k with
    | zero =>
      have zero : x=0 := hx
      have hn : ¬d≤x := fun h => Nat.not_le_of_gt hd (zero ▸ h)
      exact branchNo hn
    | succ k =>
      have he : x=d*k+d := hx
      have bound : d≤x := he.symm ▸ Nat.le_add_left d (d*k)
      rw [branchYes bound]
      apply congrArg Nat.succ
      apply ih
      exact (congrArg (fun t => t-d) he).trans (subtractTail _ _)

theorem exactQuotient (d k : Nat) (hd : 0<d) : (d*k)/d=k := by
  change Nat.div _ _=_
  rw [Nat.div.eq_def,branchYes hd]
  exact quotientStep d hd _ _ _ k rfl

end VietaJumping

namespace TwoSquareEngine

def areaCaseWord (x y z : UInt64) : UInt64 :=
  if x < y then
    if z < y-x then 1 else 2
  else if x-y < y then 2 else 3

def areaFitsWord (x y z : UInt64) : UInt64 :=
  if areaCaseWord x y z=1 then
    if z ≤ 18446744073709551615 - (x+z) then 1 else 0
  else if x < y then
    if y-x ≤ 18446744073709551615 - y then 1 else 0
  else if z ≤ 18446744073709551615 - (x-y) then 1 else 0

def areaXWord (c x y z : UInt64) : UInt64 :=
  if c=1 then x+z+z else if c=2 then y+y-x else if c=3 then x-y-y else x

def areaYWord (c x y z : UInt64) : UInt64 :=
  if c=1 then z else if c=2 then y else if c=3 then x+z-y else z

def areaZWord (c x y z : UInt64) : UInt64 :=
  if c=1 then y-x-z else if c=2 then x+z-y else y

def areaTagWord (x y z : UInt64) : UInt64 :=
  if y=z then 1 else
  if x=y then
    if x=1 then
      if x ≤ z then if y=z-x then 3 else 0 else 0
    else 2
  else if x ≤ z then if y=z-x then 3 else 0 else 0

def areaRouteWord (x y z : UInt64) : UInt64 :=
  if areaTagWord x y z=0 then
    if areaFitsWord x z y=1 then areaCaseWord x z y else 0
  else 0

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

abbrev Point := Nat × Nat × Nat
abbrev Cell := UInt64 × UInt64 × UInt64

def energy (s : Point) := s.1*s.1+4*(s.2.1*s.2.2)
def positive (s : Point) : Prop := 0<s.1 ∧ 0<s.2.1 ∧ 0<s.2.2
def Valid (q : Nat) (s : Point) : Prop := positive s ∧ energy s=4*q+1
def mirror (s : Point) : Point := (s.1,s.2.2,s.2.1)

def cut (x y z : Nat) : Nat :=
  if x+z<y then 1 else if x<y+y then 2 else 3

def turn (s : Point) : Point :=
  let x := s.1
  let y := s.2.1
  let z := s.2.2
  if x+z<y then (x+z+z,z,y-(x+z))
  else if x<y+y then (y+y-x,y,x+z-y) else (x-(y+y),x+z-y,y)

def signed (s : Point) : Zagier.Triple :=
  (Int.ofNat s.1,Int.ofNat s.2.1,Int.ofNat s.2.2)

private theorem eq_if {p : Prop} [dec : Decidable p] {α : Type} {a b : α} (e : p) :
    (if p then a else b)=a := by
  cases dec with | isTrue _ => rfl | isFalse k => exact False.elim (k e)

private theorem ne_if {p : Prop} [dec : Decidable p] {α : Type} {a b : α} (e : ¬p) :
    (if p then a else b)=b := by
  cases dec with | isTrue k => exact False.elim (e k) | isFalse _ => rfl

theorem add_cancel (n : Nat) {a b : Nat} (e : n+a=n+b) : a=b :=
  nadd_cancel n ((Nat.add_comm _ _).trans (e.trans (Nat.add_comm _ _)))

theorem take_cancel {a b : Nat} (h : b≤a) : b+(a-b)=a :=
  (Nat.add_comm _ _).trans (nsub_add h)

theorem take_identity (a b : Nat) : (a+b)-b=a := nadd_cancel b (nsub_add (Nat.le_add_left _ _))

theorem double (y : Nat) : 2*y=y+y := by
  rw [Nat.succ_mul,Nat.one_mul]

theorem signed_injective {s t : Point} (e : signed s=signed t) : s=t := by
  obtain ⟨x,y,z⟩:=s
  obtain ⟨a,b,c⟩:=t
  have hx : x=a := Int.ofNat.inj (congrArg Prod.fst e)
  have hy : y=b := Int.ofNat.inj (congrArg (fun v => v.2.1) e)
  have hz : z=c := Int.ofNat.inj (congrArg (fun v => v.2.2) e)
  rw [hx,hy,hz]

theorem less_integer {a b : Nat} : Int.ofNat a<Int.ofNat b ↔ a<b :=
  lt_rep (rep_ofNat a) (rep_ofNat b)

theorem sub_integer {a b : Nat} (h : b≤a) :
    Int.ofNat (a-b)=Int.ofNat a-Int.ofNat b :=
  rep_eq (rep_ofNat _) (rep_add (rep_ofNat a) (rep_neg (rep_ofNat b))) (by rw [Nat.zero_add];exact nsub_add h)

theorem integer_double (y : Nat) : 2*Int.ofNat y=Int.ofNat (y+y) :=
  congrArg Int.ofNat (double y)

theorem integer_turn (s : Point) : signed (turn s)=IntSpin (signed s) := by
  obtain ⟨x,y,z⟩:=s
  change _=IntSpin (Int.ofNat x,Int.ofNat y,Int.ofNat z)
  rw [integer_formula,integer_double,integer_double]
  dsimp only [turn]
  have low : Int.ofNat x+Int.ofNat z<Int.ofNat y ↔ x+z<y := less_integer
  by_cases a : x+z<y
  · rw [eq_if a,eq_if (low.mpr a)]
    dsimp only [signed]
    have eq : Int.ofNat y-(Int.ofNat x+Int.ofNat z)=Int.ofNat y-Int.ofNat x-Int.ofNat z :=
      ring_eq [Int.ofNat y,Int.ofNat x,Int.ofNat z] rfl
    rw [sub_integer (Nat.le_of_lt a),←eq,Nat.add_assoc]
    rfl
  · rw [ne_if a,ne_if (mt low.mp a)]
    have b : y≤x+z := Nat.le_of_not_gt a
    by_cases c : x<y+y
    · rw [eq_if c,eq_if (less_integer.mpr c)]
      dsimp only [signed]
      rw [sub_integer (Nat.le_of_lt c),sub_integer b]
      rfl
    · rw [ne_if c,ne_if (mt less_integer.mp c)]
      dsimp only [signed]
      rw [sub_integer (Nat.le_of_not_gt c),sub_integer b]
      rfl

theorem matches_flip (s : Point) : signed (mirror s)=IntFlip (signed s) := by
  obtain ⟨x,y,z⟩:=s
  rfl

theorem matches_energy (s : Point) : IntEnergy (signed s)=Int.ofNat (energy s) := by
  obtain ⟨x,y,z⟩:=s
  rfl

theorem turn_energy (s : Point) : energy (turn s)=energy s := by
  apply Int.ofNat.inj
  rw [←matches_energy,integer_turn,integer_polynomial,matches_energy]

theorem mirror_energy (s : Point) : energy (mirror s)=energy s := by
  dsimp only [energy,mirror]
  rw [Nat.mul_comm s.2.2]

theorem mirror_twice (s : Point) : mirror (mirror s)=s := rfl

theorem turn_twice {x y z : Nat} (p : positive (x,y,z)) (lo : x+z≠y) (hi : x≠y+y) :
    positive (turn (x,y,z)) ∧ turn (turn (x,y,z))=(x,y,z) := by
  have left : Int.ofNat x+Int.ofNat z≠Int.ofNat y := fun e => lo (Int.ofNat.inj e)
  have right : Int.ofNat x≠2*Int.ofNat y := fun e => hi (Int.ofNat.inj (e.trans (integer_double y)))
  have a := integer_reverse (less_integer.mpr p.1) (less_integer.mpr p.2.1) (less_integer.mpr p.2.2) left right
  change 0<(IntSpin (signed (x,y,z))).1 ∧ 0<(IntSpin (signed (x,y,z))).2.1 ∧
    0<(IntSpin (signed (x,y,z))).2.2 ∧ IntSpin (IntSpin (signed (x,y,z)))=signed (x,y,z) at a
  rw [←integer_turn,←integer_turn] at a
  exact ⟨⟨less_integer.mp a.1,less_integer.mp a.2.1,less_integer.mp a.2.2.1⟩,
         signed_injective a.2.2.2⟩

theorem turn_axis {x y z : Nat} (p : positive (x,y,z))
    (h : turn (x,y,z)=(x,y,z)) : x=y := by
  have e := (integer_turn (x,y,z)).symm.trans (congrArg signed h)
  exact Int.ofNat.inj (integer_axis (less_integer.mpr p.2.1) (less_integer.mpr p.2.2) e)

end TwoSquareEngine

namespace TwoSquareEngine

/- Only the visited edges matter. A fixed endpoint may be the mirror of
   its predecessor. The unordered separation below stops before that edge. -/
def Transit {A : Type} (f g : A → A) (s : Nat → A) (n : Nat) : Prop :=
  g (s 0)=s 0 ∧ ∀ i, i<n →
    g (s (i+1))=f (s i) ∧ g (f (s i))=s (i+1) ∧ f (f (s i))=s i ∧
    f (s i)≠s i ∧ (g (s i)=s i → s i=s 0)

def DistinctThrough {A : Type} (g : A → A) (s : Nat → A) (n : Nat) : Prop :=
  (∀ i j, i<j → j≤n → s i≠s j) ∧ (∀ i j, i<j → j≤n → g (s j)≠s i)

theorem shrink {A : Type} {f g : A → A} {s : Nat → A} {m n : Nat}
    (h : Transit f g s n) (le : m≤n) : Transit f g s m :=
  ⟨h.1,fun i lt => h.2 i (Nat.lt_of_lt_of_le lt le)⟩

theorem reflected_fresh {A : Type} {f g : A → A} {s : Nat → A} {n : Nat}
    (h : Transit f g s (n+1)) (past : DistinctThrough g s n)
    (i : Nat) (le : i≤n) : f (s n)≠s i := by
  intro eq
  have hn := h.2 n (Nat.lt_succ_self _)
  cases Nat.lt_or_eq_of_le le with
  | inr e => rw [e] at eq; exact hn.2.2.2.1 eq
  | inl lt =>
    have hi := h.2 i (Nat.lt_succ_of_lt lt)
    have flip : f (s i)=s n := (congrArg f eq.symm).trans hn.2.2.1
    have next : g (s n)=s (i+1) := (congrArg g flip.symm).trans hi.2.1
    cases Nat.lt_or_eq_of_le (show i+1≤n from lt) with
    | inl before => exact past.2 _ _ before (Nat.le_refl _) next
    | inr same =>
      rw [same] at next
      have zero := hn.2.2.2.2 next
      exact past.1 0 n (Nat.lt_of_le_of_lt (Nat.zero_le i) lt) (Nat.le_refl _) zero.symm

theorem path_separation {A : Type} {f g : A → A} {s : Nat → A} {n : Nat}
    (h : Transit f g s n) : DistinctThrough g s n := by
  induction n with
  | zero =>
    exact ⟨fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le)),
           fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))⟩
  | succ n ih =>
    have past := ih (shrink h (Nat.le_succ n))
    have now := h.2 n (Nat.lt_succ_self _)
    have fresh (i : Nat) (le : i≤n) : g (s (n+1))≠s i := by
      rw [now.1]
      exact reflected_fresh h past i le
    constructor
    · intro i j ij endj
      cases Nat.lt_or_eq_of_le endj with
      | inl lt => exact past.1 i j ij (Nat.le_of_lt_succ lt)
      | inr eq =>
        subst j
        intro same
        cases i with
        | zero => exact fresh 0 (Nat.zero_le n) ((congrArg g same.symm).trans h.1)
        | succ k =>
          have lt := Nat.lt_of_succ_lt_succ ij
          have early := h.2 k (Nat.lt_succ_of_lt lt)
          have val : f (s k)=f (s n) := early.1.symm.trans ((congrArg g same).trans now.1)
          exact past.1 k n lt (Nat.le_refl _) (early.2.2.1.symm.trans
            ((congrArg f val).trans now.2.2.1))
    · intro i j ij endj
      cases Nat.lt_or_eq_of_le endj with
      | inl lt => exact past.2 i j ij (Nat.le_of_lt_succ lt)
      | inr eq => subst j;exact fresh i (Nat.le_of_lt_succ ij)

theorem no_mirror_repeat {A : Type} {f g : A → A} {s : Nat → A} {n i j : Nat}
    (h : Transit f g s n) (lt : i<j) (inset : j<n) : f (s i)≠s j := by
  intro eq
  have past := path_separation h
  have hi := h.2 i (Nat.lt_trans lt inset)
  have next : g (s j)=s (i+1) := (congrArg g eq.symm).trans hi.2.1
  cases Nat.lt_or_eq_of_le (show i+1≤j from lt) with
  | inl before => exact past.2 _ _ before (Nat.le_of_lt inset) next
  | inr same =>
    rw [same] at next
    have zero := (h.2 j inset).2.2.2.2 next
    exact past.1 0 j (Nat.lt_of_le_of_lt (Nat.zero_le i) lt) (Nat.le_of_lt inset) zero.symm

theorem revert_edge {A : Type} {f g : A → A} {s : Nat → A} {n i : Nat}
    (h : Transit f g s n) (hi : i<n) : f (g (s (i+1)))=s i := by
  rw [(h.2 i hi).1,(h.2 i hi).2.2.1]

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

def seed (q : Nat) : Point := (1,1,q)

def label (x y z : Nat) : Nat :=
  if y=z then 1 else if x=y ∧ x≠1 then 2 else if x+y=z then 3 else 0

def tag (s : Point) := label s.1 s.2.1 s.2.2
def next (s : Point) := if tag s=0 then turn (mirror s) else s

def iterate {A : Type} (f : A → A) (s : A) : Nat → A
  | 0 => s
  | n+1 => f (iterate f s n)

def path (q : Nat) := iterate next (seed q)

theorem no_four (q t : Nat) : 4*t≠4*q+1 := by
  intro eq
  cases Nat.lt_or_ge q t with
  | inl h =>
    have ge := Nat.mul_le_mul_left 4 (show q+1≤t from h)
    rw [Nat.mul_succ,eq] at ge
    rw [Nat.add_comm (4*q) 4,Nat.add_comm (4*q) 1] at ge
    exact Nat.not_le_of_lt (by decide : 1<4) (nadd_le_cancel _ ge)
  | inr h =>
    have small := Nat.mul_le_mul_left 4 h
    rw [eq] at small
    exact Nat.not_succ_le_self _ small

theorem impossible_axis {q x y z k : Nat} (valid : Valid q (x,y,z)) (equal : x=k+k) :
    False := by
  have e : x*x+4*(y*z)=4*q+1 := valid.2
  rw [equal,←double] at e
  have twice : 2*k*(2*k)=4*(k*k) := by
    rw [nmul_assoc,nmul_left_comm k 2,←nmul_assoc]
  rw [twice,←Nat.mul_add] at e
  exact no_four q _ e

theorem start_valid {q : Nat} (pos : 0<q) : Valid q (seed q) := by
  refine ⟨⟨Nat.succ_pos 0,Nat.succ_pos 0,pos⟩,?_⟩
  change 1*1+4*(1*q)=4*q+1
  rw [Nat.one_mul,Nat.one_mul,Nat.add_comm]

theorem start_turn (q : Nat) : turn (seed q)=seed q := by
  dsimp only [turn,seed]
  rw [ne_if (Nat.not_lt_of_ge (Nat.le_add_right 1 q)),eq_if (by decide : 1<1+1)]
  rw [Nat.add_comm 1 q,take_identity]
  rfl

theorem active (x y z : Nat) :
    label x y z=0 ↔ y≠z ∧ ¬(x=y ∧ x≠1) ∧ x+y≠z := by
  unfold label
  constructor
  · intro h
    split at h
    next => contradiction
    next a =>
      split at h
      next => contradiction
      next b =>
        split at h
        next => contradiction
        next c => exact ⟨a,b,c⟩
  · intro h
    rw [ne_if h.1,ne_if h.2.1,ne_if h.2.2]

theorem moving {q : Nat} {s : Point} (v : Valid q s) (h : tag s=0) :
    positive (turn (mirror s)) ∧ turn (turn (mirror s))=mirror s := by
  obtain ⟨x,y,z⟩ := s
  have t := (active x y z).mp h
  exact turn_twice ⟨v.1.1,v.1.2.2,v.1.2.1⟩ t.2.2 (fun e => impossible_axis v e)

theorem next_mass (s : Point) : energy (next s)=energy s := by
  unfold next
  split
  next => rw [turn_energy,mirror_energy]
  next => rfl

theorem valid_next {s : Point} {q : Nat} (v : Valid q s) : Valid q (next s) := by
  refine ⟨?_,(next_mass s).trans v.2⟩
  unfold next
  split
  next t => exact (moving v t).1
  next => exact v.1

theorem path_valid {q : Nat} (h : 0<q) (i : Nat) : Valid q (path q i) := by
  induction i with
  | zero => exact start_valid h
  | succ i ih => exact valid_next ih

theorem axis_source {q : Nat} {s : Point} (v : Valid q s) (go : tag s=0)
    (fix : turn s=s) : s=seed q := by
  obtain ⟨x,y,z⟩:=s
  have eq := turn_axis v.1 fix
  have only : x=1 := (Decidable.em (x=1)).elim id (fun h => False.elim (((active x y z).mp go).2.1 ⟨eq,h⟩))
  subst y
  subst x
  have energy : 1*1+4*(1*z)=4*q+1 := v.2
  rw [Nat.one_mul,Nat.one_mul,Nat.add_comm] at energy
  have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (nadd_cancel 1 energy)
  rw [e];rfl

theorem active_path {q n : Nat} (pos : 0<q) (live : ∀ i, i<n → tag (path q i)=0) :
    Transit mirror turn (path q) n := by
  refine ⟨start_turn q,?_⟩
  intro i hi
  have v := path_valid pos i
  have t := live i hi
  have j : path q (i+1)=turn (mirror (path q i)) := eq_if t
  refine ⟨?_,j.symm,mirror_twice _,?_,axis_source v t⟩
  · rw [j];exact (moving v t).2
  · intro same
    have e : (path q i).2.2=(path q i).2.1 := congrArg (fun u => u.2.1) same
    exact ((active _ _ _).mp t).1 e.symm

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
def width : Nat := 18446744073709551616
def limit : UInt64 := 18446744073709551615

def fits (s : Point) : Prop := s.1<width ∧ s.2.1<width ∧ s.2.2<width
def lift (s : Cell) : Point := (s.1.toNat,s.2.1.toNat,s.2.2.toNat)
def wrap (s : Point) : Point := (s.1%width,s.2.1%width,s.2.2%width)
def pack (s : Point) : Cell :=
  (UInt64.ofNat s.1,UInt64.ofNat s.2.1,UInt64.ofNat s.2.2)

theorem width_pos : 0<width := by decide
theorem below (x : UInt64) : x.toNat<width := UInt64.toNat_lt_size x
theorem room (x : UInt64) : x.toNat≤limit.toNat := Nat.le_of_lt_succ (below x)

theorem less_sub {x y z : Nat} (h : x≤y) : z<y-x ↔ x+z<y := by
  constructor
  · intro l
    have e := Nat.add_lt_add_left l x
    rw [take_cancel h] at e
    exact e
  · intro l
    exact Nat.lt_of_add_lt_add_left ((take_cancel h).symm ▸ l : x+z<x+(y-x))

theorem second_test {x y : Nat} (h : y≤x) : x-y<y ↔ x<y+y := by
  constructor
  · intro l
    have e := Nat.add_lt_add_left l y
    rw [take_cancel h] at e
    exact e
  · intro l
    apply @Nat.lt_of_add_lt_add_left _ _ y
    rw [take_cancel h];exact l

theorem times_two (n : Nat) : n+n=2*n := (double n).symm

theorem spare {x y z : Nat} (h : x≤y) : z≤y-x ↔ x+z≤y := by
  constructor
  · intro l
    have e := Nat.add_le_add_left l x
    rw [take_cancel h] at e
    exact e
  · intro l
    apply nadd_le_cancel x
    rw [nsub_add h,Nat.add_comm z]
    exact l

theorem add_word (x y : UInt64) :
    (x+y).toNat=(x.toNat+y.toNat)%width := UInt64.toNat_add x y

theorem plus_exact {x y : UInt64} (e : x.toNat+y.toNat<width) :
    (x+y).toNat=x.toNat+y.toNat := (add_word _ _).trans (modSmall e)

theorem sub_word {x y : UInt64} (e : y.toNat≤x.toNat) :
    (x-y).toNat=x.toNat-y.toNat := by
  have sum : width-y.toNat+x.toNat=(x.toNat-y.toNat)+width := by
    apply nadd_cancel y.toNat
    rw [Nat.add_comm (width-_),Nat.add_assoc,nsub_add (Nat.le_of_lt (below y)),
        Nat.add_comm (_-_) width,Nat.add_assoc,nsub_add e,Nat.add_comm]
  rw [UInt64.toNat_sub]
  change (width-y.toNat+x.toNat)%width=_
  rw [sum,period _ _ width_pos,modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (below x))]

theorem spare_word (x y : UInt64) :
    y≤limit-x ↔ x.toNat+y.toNat<width := by
  apply UInt64.le_iff_toNat_le.trans
  rw [sub_word (room x)]
  apply (spare (room x)).trans
  exact ⟨Nat.lt_succ_of_le,Nat.le_of_lt_succ⟩

theorem take_twice {x y z : Nat} (h : y+z≤x) : x-y-z=x-(y+z) := by
  have h1 := Nat.le_trans (Nat.le_add_right y z) h
  have h2 := (spare h1).mpr h
  apply nadd_cancel (y+z)
  rw [nsub_add h,Nat.add_comm y z,←Nat.add_assoc,nsub_add h2,nsub_add h1]

theorem double_sub {x y z : UInt64} (h : y.toNat+z.toNat≤x.toNat) :
    (x-y-z).toNat=x.toNat-(y.toNat+z.toNat) := by
  have h1 := Nat.le_trans (Nat.le_add_right _ _) h
  have h2 := (spare h1).mpr h
  rw [sub_word (x:=x-y) (y:=z) ((sub_word h1).symm ▸ h2 : z.toNat≤(x-y).toNat),sub_word h1,take_twice h]

theorem plus_sub {x y z : UInt64} (h : z.toNat≤x.toNat+y.toNat) :
    (x+y-z).toNat=(x.toNat+y.toNat-z.toNat)%width := by
  let t:=x.toNat+y.toNat
  change z.toNat≤t at h
  have sum : width-z.toNat+t=(t-z.toNat)+width := by
    apply nadd_cancel z.toNat
    rw [Nat.add_comm (width-_),Nat.add_assoc,nsub_add (Nat.le_of_lt (below z)),
        Nat.add_comm (_-_) width,Nat.add_assoc width,nsub_add h,Nat.add_comm]
  rw [UInt64.toNat_sub,add_word]
  change (width-z.toNat+t%width)%width=(t-z.toNat)%width
  rw [Nat.add_comm,addReduce _ _ _ width_pos,Nat.add_comm,sum,period _ _ width_pos]

theorem triple_add (x y z : UInt64) :
    (x+y+z).toNat=(x.toNat+y.toNat+z.toNat)%width := by
  rw [add_word,add_word,addReduce _ _ _ width_pos]

theorem wrap_iff (s : Point) : wrap s=s ↔ fits s := by
  constructor
  · intro e
    rw [←e]
    exact ⟨modBound width_pos _,modBound width_pos _,modBound width_pos _⟩
  · intro h
    unfold wrap
    rw [modSmall h.1,modSmall h.2.1,modSmall h.2.2]

theorem unpack (s : Point) (h : fits s) : lift (pack s)=s := (wrap_iff s).mpr h

theorem inside (s : Cell) : fits (lift s) := ⟨below _,below _,below _⟩

theorem witness (s : Cell) : pack (lift s)=s := by
  obtain ⟨x,y,z⟩:=s
  have back (w : UInt64) : UInt64.ofNat w.toNat=w :=
    UInt64.toNat_inj.mp (modSmall (below w))
  dsimp only [pack,lift]
  rw [back,back,back]

theorem lift_inj {s t : Cell} (e : lift s=lift t) : s=t :=
  (witness s).symm.trans ((congrArg pack e).trans (witness t))

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis

def caseOf (x y z : Nat) : UInt64 :=
  if x+z<y then 1 else if x<y+y then 2 else 3

def emit (c x y z : UInt64) : Cell :=
  (areaXWord c x y z,areaYWord c x y z,areaZWord c x y z)

theorem no_left {x y : Nat} (h : y≤x) (z : Nat) : ¬x+z<y :=
  Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_add_right _ _))

theorem below_double {x y : Nat} (h : x<y) : x<y+y :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem case_word (x y z : UInt64) :
    areaCaseWord x y z=caseOf x.toNat y.toNat z.toNat := by
  unfold areaCaseWord caseOf
  by_cases a : x<y
  · have h := UInt64.lt_iff_toNat_lt.mp a
    have e : z<y-x ↔ x.toNat+z.toNat<y.toNat := by
      apply UInt64.lt_iff_toNat_lt.trans
      rw [sub_word (Nat.le_of_lt h)]
      exact less_sub (Nat.le_of_lt h)
    rw [eq_if a,eq_if (below_double h)]
    by_cases b : z<y-x
    · rw [eq_if b,eq_if (e.mp b)]
    · rw [ne_if b,ne_if (mt e.mpr b)]
  · have h := Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr a)
    have e : x-y<y ↔ x.toNat<y.toNat+y.toNat := by
      apply UInt64.lt_iff_toNat_lt.trans
      rw [sub_word h]
      exact second_test h
    rw [ne_if a,ne_if (no_left h z.toNat)]
    by_cases b : x-y<y
    · rw [eq_if b,eq_if (e.mp b)]
    · rw [ne_if b,ne_if (mt e.mpr b)]

theorem identifies (x y z : UInt64) :
    (areaCaseWord x y z).toNat=cut x.toNat y.toNat z.toNat := by
  rw [case_word]
  unfold caseOf cut
  split
  next => rfl
  next => split <;> rfl

theorem emit_zero (x y z : UInt64) : emit 0 x z y=(x,y,z) := rfl

theorem emit_one (x y z : UInt64) : emit 1 x y z=(x+z+z,z,y-x-z) := rfl

theorem emit_two (x y z : UInt64) : emit 2 x y z=(y+y-x,y,x+z-y) := rfl

theorem emit_three (x y z : UInt64) : emit 3 x y z=(x-y-y,x+z-y,y) := rfl

theorem sub_bound {x y : Nat} (small : x<width) : x-y<width :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) small

theorem emit_formula (x y z : UInt64) :
    lift (emit (areaCaseWord x y z) x y z)=wrap (turn (x.toNat,y.toNat,z.toNat)) := by
  rw [case_word]
  dsimp only [caseOf,turn]
  by_cases a : x.toNat+z.toNat<y.toNat
  · rw [eq_if a,eq_if a,emit_one]
    dsimp only [lift,wrap]
    rw [triple_add,double_sub (Nat.le_of_lt a),modSmall (below z),
        modSmall (sub_bound (y:=x.toNat+z.toNat) (below y))]
  · have low := Nat.le_of_not_gt a
    rw [ne_if a,ne_if a]
    by_cases b : x.toNat<y.toNat+y.toNat
    · rw [eq_if b,eq_if b,emit_two]
      dsimp only [lift,wrap]
      rw [plus_sub (Nat.le_of_lt b),plus_sub low,modSmall (below y)]
    · rw [ne_if b,ne_if b,emit_three]
      dsimp only [lift,wrap]
      rw [double_sub (Nat.le_of_not_gt b),plus_sub low,
          modSmall (sub_bound (y:=y.toNat+y.toNat) (below x)),modSmall (below y)]

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

theorem bit_iff {p : Prop} [Decidable p] : (if p then (1:UInt64) else 0)=1 ↔ p := by
  by_cases e : p
  · rw [eq_if e];exact ⟨fun _ => e,fun _ => rfl⟩
  · rw [ne_if e]
    exact ⟨fun h => False.elim ((by decide : (0:UInt64)≠1) h),fun h => False.elim (e h)⟩

theorem small_tail {a b c : Nat} (e : a≤b) (l : c<width) (h : b≤a+c) :
    a+c-b<width := by
  have cmp : a+c-b≤c := by
    apply nadd_le_cancel b
    rw [nsub_add h,Nat.add_comm c]
    exact Nat.add_le_add_right e _
  exact Nat.lt_of_le_of_lt cmp l

theorem part_difference {a b : Nat} (e : b≤a) (c : Nat) :
    a+c-b=a-b+c := by
  apply nadd_cancel b
  rw [nsub_add (Nat.le_trans e (Nat.le_add_right a c)),
      Nat.add_assoc (a-b),Nat.add_comm c,←Nat.add_assoc,nsub_add e]

theorem fits_one (x y z : UInt64) (lt : x.toNat+z.toNat<y.toNat) :
    areaFitsWord x y z=1 ↔ fits (turn (x.toNat,y.toNat,z.toNat)) := by
  have c : areaCaseWord x y z=1 := (case_word _ _ _).trans (eq_if lt)
  unfold areaFitsWord
  rw [eq_if c]
  apply bit_iff.trans
  change z≤limit-(x+z) ↔ _
  apply (spare_word _ _).trans
  rw [plus_exact (Nat.lt_trans lt (below y))]
  dsimp only [turn]
  rw [eq_if lt]
  exact ⟨fun k => ⟨k,below z,sub_bound (below y)⟩,fun h => h.1⟩

theorem fits_two (x y z : UInt64) (lo : ¬x.toNat+z.toNat<y.toNat) (lt : x<y) :
    areaFitsWord x y z=1 ↔ fits (turn (x.toNat,y.toNat,z.toNat)) := by
  have a := UInt64.lt_iff_toNat_lt.mp lt
  have c : areaCaseWord x y z≠1 := by rw [case_word,caseOf,ne_if lo,eq_if (below_double a)];decide
  unfold areaFitsWord
  rw [ne_if c,eq_if lt]
  apply bit_iff.trans
  change y-x≤limit-y ↔ _
  apply (spare_word _ _).trans
  rw [sub_word (Nat.le_of_lt a)]
  dsimp only [turn]
  rw [ne_if lo,eq_if (below_double a),part_difference (Nat.le_of_lt a),Nat.add_comm (y.toNat-x.toNat)]
  exact ⟨fun k => ⟨k,below y,small_tail (Nat.le_of_lt a) (below z) (Nat.le_of_not_gt lo)⟩,fun h => h.1⟩

theorem fits_wide (x y z : UInt64) (ge : ¬x<y) :
    areaFitsWord x y z=1 ↔ fits (turn (x.toNat,y.toNat,z.toNat)) := by
  have a := Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr ge)
  have no := no_left a z.toNat
  have c : areaCaseWord x y z≠1 := by rw [case_word,caseOf,ne_if no];split <;> decide
  unfold areaFitsWord
  rw [ne_if c,ne_if ge]
  apply bit_iff.trans
  change z≤limit-(x-y) ↔ _
  apply (spare_word _ _).trans
  rw [sub_word a]
  dsimp only [turn]
  rw [ne_if no]
  by_cases mid : x.toNat<y.toNat+y.toNat
  · rw [eq_if mid,part_difference a]
    exact ⟨fun k => ⟨small_tail a (below y) (Nat.le_of_lt mid),below y,k⟩,fun h => h.2.2⟩
  · rw [ne_if mid,part_difference a]
    exact ⟨fun k => ⟨sub_bound (below x),k,below y⟩,fun h => h.2.1⟩

theorem fits_iff (x y z : UInt64) :
    areaFitsWord x y z=1 ↔ fits (turn (x.toNat,y.toNat,z.toNat)) := by
  by_cases a : x.toNat+z.toNat<y.toNat
  · exact fits_one x y z a
  · by_cases b : x<y
    · exact fits_two x y z a b
    · exact fits_wide x y z b

theorem sharp_guard (x y z : UInt64) :
    lift (emit (areaCaseWord x y z) x y z)=turn (x.toNat,y.toNat,z.toNat) ↔
    areaFitsWord x y z=1 := by
  rw [emit_formula]
  exact (wrap_iff _).trans (fits_iff x y z).symm

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

instance fitTest (s : Point) : Decidable (fits s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def edgeWord (x y z : UInt64) : UInt64 :=
  if x≤z then if y=z-x then 3 else 0 else 0

def safe (s : Point) :=
  if tag s=0 then
    if fits (turn (mirror s)) then turn (mirror s) else s
  else s

def cycle (s : Cell) :=
  let x:=s.1
  let y:=s.2.1
  let z:=s.2.2
  emit (areaRouteWord x y z) x z y

def device (s : Cell) := iterate cycle s
def guarded (s : Point) := iterate safe s

theorem word_eq {x y : UInt64} : x=y ↔ x.toNat=y.toNat := UInt64.toNat_inj.symm

theorem edge_check (x y z : UInt64) :
    (edgeWord x y z).toNat=(if x.toNat+y.toNat=z.toNat then 3 else 0) := by
  unfold edgeWord
  by_cases a : x≤z
  · have le := UInt64.le_iff_toNat_le.mp a
    have e : y=z-x ↔ x.toNat+y.toNat=z.toNat := by
      apply word_eq.trans
      rw [sub_word le]
      exact ⟨fun h => (congrArg (fun t => x.toNat+t) h).trans (take_cancel le),
             fun h => add_cancel _ (h.trans (take_cancel le).symm)⟩
    rw [eq_if a]
    by_cases b : y=z-x
    · rw [eq_if b,eq_if (e.mp b)];rfl
    · rw [ne_if b,ne_if (mt e.mpr b)];rfl
  · have neq : x.toNat+y.toNat≠z.toNat := fun e => a (UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)))
    rw [ne_if a,ne_if neq];rfl

theorem label_word (x y z : UInt64) :
    (areaTagWord x y z).toNat=label x.toNat y.toNat z.toNat := by
  unfold areaTagWord label
  by_cases yz : y=z
  · rw [eq_if yz,eq_if (word_eq.mp yz)];rfl
  · rw [ne_if yz,ne_if (mt word_eq.mpr yz)]
    by_cases xy : x=y
    · rw [eq_if xy]
      by_cases a : x=1
      · have unit : x.toNat=1 := word_eq.mp a
        rw [eq_if a,ne_if (show ¬(x.toNat=y.toNat ∧ x.toNat≠1) from fun e => e.2 unit)]
        exact edge_check x y z
      · have other : x.toNat≠1 := fun e => a (UInt64.toNat_inj.mp e)
        rw [ne_if a,eq_if (And.intro (word_eq.mp xy) other)]
        rfl
    · rw [ne_if xy,ne_if (show ¬(x.toNat=y.toNat ∧ x.toNat≠1) from fun e => xy (word_eq.mpr e.1))]
      exact edge_check x y z

theorem tag_zero (x y z : UInt64) :
    areaTagWord x y z=0 ↔ tag (lift (x,y,z))=0 := by
  apply word_eq.trans
  rw [label_word]
  exact Iff.rfl

theorem route_exact (s : Cell) : lift (cycle s)=safe (lift s) := by
  obtain ⟨x,y,z⟩:=s
  dsimp only [cycle,safe,areaRouteWord]
  by_cases h : areaTagWord x y z=0
  · rw [eq_if h,eq_if ((tag_zero x y z).mp h)]
    by_cases f : areaFitsWord x z y=1
    · have good : fits (turn (mirror (lift (x,y,z)))) := (fits_iff x z y).mp f
      rw [eq_if f,eq_if good]
      exact (sharp_guard x z y).mpr f
    · have bad : ¬fits (turn (mirror (lift (x,y,z)))) := mt (fits_iff x z y).mpr f
      rw [ne_if f,ne_if bad,emit_zero]
  · rw [ne_if h,ne_if (mt (tag_zero x y z).mpr h),emit_zero]

theorem device_all (s : Cell) (n : Nat) :
    lift (device s n)=guarded (lift s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lift (cycle (device s n))=safe (guarded (lift s) n)
    rw [route_exact,ih]

theorem safe_mass (s : Point) : energy (safe s)=energy s := by
  unfold safe
  split
  next =>
    split
    next => rw [turn_energy,mirror_energy]
    next => rfl
  next => rfl

theorem device_mass (s : Cell) (n : Nat) :
    energy (lift (device s n))=energy (lift s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change energy (lift (cycle (device s n)))=energy (lift s)
    rw [route_exact,safe_mass,ih]

theorem safe_exact (s : Point) (ok : fits s) : safe s=next s ↔ fits (next s) := by
  unfold safe next
  by_cases a : tag s=0
  · rw [eq_if a,eq_if a]
    by_cases b : fits (turn (mirror s))
    · rw [eq_if b];exact ⟨fun _ => b,fun _ => rfl⟩
    · rw [ne_if b];exact ⟨fun e => e ▸ ok,fun c => False.elim (b c)⟩
  · rw [ne_if a,ne_if a]
    exact ⟨fun _ => ok,fun _ => rfl⟩

theorem one_iff (s : Cell) : lift (cycle s)=next (lift s) ↔ fits (next (lift s)) := by
  rw [route_exact];exact safe_exact _ (inside s)

theorem exact_prefix (s : Cell) (n : Nat) :
    (∀ i, i≤n → lift (device s i)=iterate next (lift s) i) ↔
    (∀ i, i≤n → fits (iterate next (lift s) i)) := by
  constructor
  · intro h i le
    rw [←h i le];exact inside _
  · intro h i le
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (Nat.le_of_succ_le le)
      have bound := h (i+1) le
      change fits (next (iterate next (lift s) i)) at bound
      rw [←e] at bound
      change lift (cycle (device s i))=next (iterate next (lift s) i)
      rw [(one_iff _).mpr bound,e]

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

/- In each branch two coordinates are read directly. Energy determines
   the missing one unless its multiplier is zero. -/
def Ports (s t : Point) : Prop :=
  let x:=s.1
  let y:=s.2.1
  let z:=s.2.2
  if x+z<y then t.1=x+z+z ∧ t.2.1=z ∧ (z=0 → t.2.2=y-(x+z))
  else if x<y+y then t.1=y+y-x ∧ t.2.1=y
  else t.1=x-(y+y) ∧ t.2.2=y ∧ (y=0 → t.2.1=x+z-y)

def Balance (s t : Point) : Prop :=
  energy t=energy s ∧
  if tag s=0 then
    if fits (turn (mirror s)) then Ports (mirror s) t else t=s
  else t=s

theorem equal_products {s t : Point} (e : energy s=energy t) (eq : s.1=t.1) :
    s.2.1*s.2.2=t.2.1*t.2.2 := by
  unfold energy at e
  rw [eq] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (add_cancel _ e)

theorem read_left {x y z b : Nat}
    (e : energy (x,y,z)=energy (x,y,b)) (zero : y=0 → z=b) : z=b := by
  cases Nat.eq_zero_or_pos y with
  | inl h => exact zero h
  | inr h => exact Nat.eq_of_mul_eq_mul_left h (equal_products e rfl)

theorem read_right {x y z a : Nat}
    (e : energy (x,y,z)=energy (x,a,z)) (zero : z=0 → y=a) : y=a := by
  cases Nat.eq_zero_or_pos z with
  | inl h => exact zero h
  | inr h =>
    have prod : y*z=a*z := equal_products e rfl
    rw [Nat.mul_comm y z,Nat.mul_comm a z] at prod
    exact Nat.eq_of_mul_eq_mul_left h prod

theorem measured (s : Point) : Ports s (turn s) := by
  obtain ⟨x,y,z⟩:=s
  dsimp only [Ports,turn]
  split
  next => exact ⟨rfl,rfl,fun _ => rfl⟩
  next =>
    split
    next => exact ⟨rfl,rfl⟩
    next => exact ⟨rfl,rfl,fun _ => rfl⟩

theorem reconstruct {s t : Point} (h : Ports s t) (e : energy t=energy s) : t=turn s := by
  have v := e.trans (turn_energy s).symm
  obtain ⟨x,y,z⟩:=s
  obtain ⟨a,b,c⟩:=t
  dsimp only [Ports] at h
  dsimp only [turn] at v ⊢
  by_cases left : x+z<y
  · rw [eq_if left] at h v ⊢
    obtain ⟨rfl,rfl,out⟩:=h
    rw [read_left v out]
  · rw [ne_if left] at h v ⊢
    by_cases mid : x<y+y
    · rw [eq_if mid] at h v ⊢
      have nz : y≠0 := by intro k;rw [k] at mid;exact Nat.not_lt_zero _ mid
      obtain ⟨rfl,rfl⟩:=h
      rw [read_left v (fun k => False.elim (nz k))]
    · rw [ne_if mid] at h v ⊢
      obtain ⟨rfl,rfl,out⟩:=h
      rw [read_right v out]

theorem balance_iff (s t : Point) : Balance s t ↔ t=safe s := by
  constructor
  · intro h
    obtain ⟨e,h⟩:=h
    unfold safe
    by_cases go : tag s=0
    · rw [eq_if go] at h ⊢
      by_cases good : fits (turn (mirror s))
      · rw [eq_if good] at h ⊢
        exact reconstruct h (e.trans (mirror_energy s).symm)
      · rw [ne_if good] at h ⊢;exact h
    · rw [ne_if go] at h ⊢;exact h
  · intro eq
    subst t
    refine ⟨safe_mass s,?_⟩
    unfold safe
    split
    next =>
      split
      next => exact measured _
      next => rfl
    next => rfl

theorem through_balance (s : Cell) (t : Point) :
    Balance (lift s) t ↔ lift (cycle s)=t := by
  rw [route_exact]
  exact (balance_iff _ _).trans ⟨Eq.symm,Eq.symm⟩

theorem orbit_iff (s : Cell) (readout : Nat → Point) :
    (readout 0=lift s ∧ ∀ n, Balance (readout n) (readout (n+1))) ↔
    (∀ n, readout n=lift (device s n)) := by
  constructor
  · intro h n
    induction n with
    | zero => exact h.1
    | succ n ih =>
      have law := h.2 n
      rw [ih] at law
      exact ((through_balance _ _).mp law).symm
  · intro h
    refine ⟨h 0,?_⟩
    intro n
    rw [h n,h (n+1)]
    exact (through_balance _ _).mpr rfl

theorem silent_port :
    energy (2,1,0)=energy (2,8,0) ∧
    safe (2,1,0)=(2,3,0) ∧ ¬Balance (2,1,0) (2,8,0) := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have e : (8:Nat)=3 := congrArg (fun t => t.2.1) ((balance_iff _ _).mp h)
  exact (by decide : (8:Nat)≠3) e

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis

def Report (p : Nat) (s : Point) : Prop :=
  let x:=s.1
  let y:=s.2.1
  let z:=s.2.2
  (tag s=1 ∧ y=z ∧ p=x^2+(y+y)^2) ∨
  (tag s=2 ∧ x=y ∧ 1<x ∧ x<p ∧ p=x*(x+4*z)) ∨
  (tag s=3 ∧ x+y=z ∧ 1<x+2*y ∧ x+2*y<p ∧ p=(x+2*y)^2)

theorem power (n : Nat) : n^2=n*n := by
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

theorem number_square (x y : Nat) :
    x*x+4*(y*(x+y))=(x+2*y)^2 := by
  rw [power,double]
  have four : (4:Nat)=1+1+1+1 := rfl
  rw [four]
  nring

theorem number_pair (x y : Nat) :
    x*x+4*(y*y)=x^2+(y+y)^2 := by
  rw [power,power,←double,nmul_assoc 2,nmul_left_comm y 2,←nmul_assoc 2 2]

theorem number_multiple (x z : Nat) :
    x*x+4*(x*z)=x*(x+4*z) := by
  rw [Nat.mul_add,nmul_left_comm 4]

theorem higher {x k : Nat} (h : 0<x) (b : 1<k) : x<x*k := by
  have e := Nat.mul_lt_mul_of_pos_left b h
  rw [Nat.mul_one] at e;exact e

theorem square_valid {x y : Nat} (a : 0<x) (b : 0<y) : 1<x+2*y :=
  Nat.lt_of_le_of_lt (show 1≤x from a)
    (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide : 0<2) b))

theorem verified {q : Nat} {s : Point} (v : Valid q s) (done : tag s≠0) :
    Report (4*q+1) s := by
  obtain ⟨x,y,z⟩:=s
  obtain ⟨⟨hx,hy,hz⟩,energy⟩:=v
  change 0<x at hx
  change 0<y at hy
  change 0<z at hz
  change x*x+4*(y*z)=4*q+1 at energy
  dsimp only [Report,tag,label]
  by_cases a : y=z
  · rw [eq_if a]
    rw [←a] at energy
    exact .inl ⟨rfl,a,energy.symm.trans (number_pair x y)⟩
  rw [ne_if a]
  by_cases b : x=y ∧ x≠1
  · rw [eq_if b]
    have big := Nat.lt_of_le_of_ne (show 1≤x from hx) (Ne.symm b.2)
    rw [←b.1] at energy
    have result := energy.symm.trans (number_multiple x z)
    have upper : x<4*q+1 := by
      rw [result]
      exact higher hx (Nat.lt_of_lt_of_le big (Nat.le_add_right _ _))
    exact .inr (.inl ⟨rfl,b.1,big,upper,result⟩)
  rw [ne_if b]
  have eq : x+y=z := by
    by_cases h : x+y=z
    · exact h
    · exact False.elim (done ((active x y z).mpr ⟨a,b,h⟩))
  rw [eq_if eq]
  have high := square_valid hx hy
  rw [←eq] at energy
  have result := energy.symm.trans (number_square x y)
  have upper : x+2*y<4*q+1 := by
    rw [result,power]
    exact higher (Nat.lt_trans (Nat.succ_pos 0) high) high
  exact .inr (.inr ⟨rfl,eq,high,upper,result⟩)

theorem prime_excludes {p a b : Nat} (hp : Zagier.Prime p) (e : p=a*b)
    (lo : 1<a) (hi : a<p) : False := by
  cases hp.2 a ⟨b,e⟩ with
  | inl v => exact Nat.ne_of_lt lo v.symm
  | inr v => exact Nat.ne_of_lt hi v

theorem recovered_sum {p : Nat} {s : Point} (hp : Zagier.Prime p)
    (hit : Report p s) : tag s=1 ∧ s.2.1=s.2.2 ∧ p=s.1^2+(s.2.1+s.2.1)^2 := by
  cases hit with
  | inl ok => exact ok
  | inr other =>
    cases other with
    | inl factor =>
      obtain ⟨_,_,lo,hi,e⟩:=factor
      exact False.elim (prime_excludes hp e lo hi)
    | inr square =>
      obtain ⟨_,_,lo,hi,e⟩:=square
      rw [power] at e
      exact False.elim (prime_excludes hp e lo hi)

theorem parameters {p : Nat} (hp : 1<p) (remainder : p%4=1) :
    ∃ q, 0<q ∧ p=4*q+1 := by
  obtain ⟨q,e⟩:=rebuild (by decide : 0<4) p
  rw [remainder,Nat.add_comm,Nat.mul_comm] at e
  cases Nat.eq_zero_or_pos q with
  | inl z =>
    rw [z,Nat.mul_zero] at e
    exact False.elim (Nat.ne_of_lt hp e)
  | inr pos => exact ⟨q,pos,e.symm⟩

theorem residue (q : Nat) : (4*q+1)%4=1 := by
  rw [Nat.add_comm,Nat.mul_comm,periods _ _ _ (by decide : 0<4)]

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

/- Zero-based index of a lattice site. For side d, the first d values
   have r=d and 0≤v<d. The last d+1 have v=d and 0≤r≤d. -/
def side (r v : Nat) := if v<r then r else v
def number (r v : Nat) := if v<r then r*r+v else (v+1)*v+r

theorem side_interval (r v : Nat) :
    side r v*side r v≤number r v ∧ number r v<(side r v+1)*(side r v+1) := by
  by_cases a : v<r
  · rw [number,side,eq_if a,eq_if a]
    refine ⟨Nat.le_add_right _ _,?_⟩
    have eq : r*r+r=(r+1)*r := (Nat.succ_mul r r).symm
    rw [Nat.mul_succ (r+1),←eq]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left a _) (Nat.le_add_right _ _)
  · rw [number,side,ne_if a,ne_if a]
    refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ v)) (Nat.le_add_right _ _),?_⟩
    rw [Nat.mul_succ (v+1)]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_of_not_gt a)) _

theorem side_unique {n i j : Nat} (a : i*i≤n ∧ n<(i+1)*(i+1))
    (b : j*j≤n ∧ n<(j+1)*(j+1)) : i=j := by
  have cmp (i j : Nat) (l : n<(i+1)*(i+1)) (h : j*j≤n) : j≤i :=
    Nat.le_of_not_gt (fun e => Nat.not_le_of_lt l
      (Nat.le_trans (Nat.mul_le_mul (show i+1≤j from e) e) h))
  exact Nat.le_antisymm (cmp _ _ b.2 a.1) (cmp _ _ a.2 b.1)

theorem low_high {r v : Nat} (lt : v<r) (k : Nat) : r*r+v<(r+1)*r+k := by
  rw [Nat.succ_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (Nat.le_add_right _ _)

theorem number_injective {r v s w : Nat} (e : number r v=number s w) :
    r=s ∧ v=w := by
  have i := side_interval r v
  rw [e] at i
  have d := side_unique i (side_interval s w)
  unfold number at e
  unfold side at d
  by_cases a : v<r
  · rw [eq_if a] at d e
    by_cases b : w<s
    · rw [eq_if b] at d e
      subst s
      exact ⟨rfl,add_cancel _ e⟩
    · rw [ne_if b] at d e
      subst w
      exact False.elim (Nat.ne_of_lt (low_high a s) e)
  · rw [ne_if a] at d e
    by_cases b : w<s
    · rw [eq_if b] at d e
      subst v
      exact False.elim (Nat.ne_of_lt (low_high b r) e.symm)
    · rw [ne_if b] at d e
      subst w
      exact ⟨add_cancel _ e,rfl⟩

def row (r m : Nat) := number r (m-1)

theorem row_formula {r m : Nat} (pos : 0<m) :
    row r m=if m≤r then r*r+(m-1) else m*(m-1)+r := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ k =>
    unfold row number
    rw [take_identity]
    by_cases lt : k<r
    · rw [eq_if lt,eq_if (show k+1≤r from lt)]
    · rw [ne_if lt,ne_if (show ¬k+1≤r from lt)]

theorem row_injective {r m s n : Nat} (a : 0<m) (b : 0<n)
    (e : row r m=row s n) : r=s ∧ m=n := by
  have h := number_injective e
  have eq := congrArg (fun u => u+1) h.2
  change m-1+1=n-1+1 at eq
  rw [nsub_add a,nsub_add b] at eq
  exact ⟨h.1,eq⟩

theorem number_small (r v : Nat) : number r v<r*(r+1)+(v+1)*(v+1) := by
  by_cases a : v<r
  · rw [number,eq_if a,Nat.mul_succ]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left a _) (Nat.le_add_right _ _)
  · rw [number,ne_if a,Nat.add_comm (r*(r+1)),Nat.mul_succ (v+1)]
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_of_not_gt a)) _) (Nat.le_add_right _ _)

theorem row_small {r m : Nat} (pos : 0<m) : row r m<r*(r+1)+m*m := by
  have a := number_small r (m-1)
  rw [nsub_add pos] at a
  exact a

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

def half : Nat → Nat
  | 0 => 0
  | k+1 => match k with
    | 0 => 0
    | t+1 => half t+1

def lower (y z : Nat) := if y≤z then y else z
def upper (y z : Nat) := if y≤z then z else y
def slot (s : Point) := row (half s.1) (lower s.2.1 s.2.2)
def sign (s : Point) : Nat := if s.2.2<s.2.1 then 1 else 0
def serial (s : Point) := slot s+slot s+sign s

theorem parity (x : Nat) : x=half x+half x ∨ x=half x+half x+1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ t =>
        have e : half (t+2)=half t+1 := rfl
        have two (a : Nat) : a+1+(a+1)=a+a+2 := by rw [Nat.add_succ,Nat.succ_add]
        rw [e,two]
        cases ih t (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) with
        | inl a => exact Or.inl (congrArg (fun u => u+2) a)
        | inr b => exact Or.inr (congrArg (fun u => u+2) b)

theorem half_unique {x r : Nat} (e : x=r+r+1) : half x=r := by
  induction r generalizing x with
  | zero => rw [e];rfl
  | succ k ih =>
    have eq : k+1+(k+1)+1=(k+k+1)+2 := by rw [Nat.add_succ (k+1) k,Nat.succ_add k k]
    rw [e,eq]
    exact congrArg Nat.succ (ih (x:=k+k+1) rfl)

theorem odd {q x y z : Nat} (v : Valid q (x,y,z)) : x=half x+half x+1 :=
  (parity x).elim (fun h => False.elim (impossible_axis v h)) id

theorem reduced_identity (r y z : Nat) :
    (r+r+1)*(r+r+1)+4*(y*z)=4*(r*(r+1)+y*z)+1 := by
  have four : (4:Nat)=1+1+1+1 := rfl
  rw [four]
  nring

theorem reduced {q x y z r : Nat} (v : Valid q (x,y,z)) (e : x=r+r+1) :
    r*(r+1)+y*z=q := by
  have a : x*x+4*(y*z)=4*q+1 := v.2
  rw [e,reduced_identity] at a
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (nadd_cancel 1 a)

theorem ranked {q x y z : Nat} (v : Valid q (x,y,z)) :
    half x*(half x+1)+y*z=q := reduced v (odd v)

theorem sorted (y z : Nat) :
    (lower y z=y ∧ upper y z=z ∧ y≤z) ∨ (lower y z=z ∧ upper y z=y ∧ z<y) := by
  by_cases a : y≤z
  · rw [lower,upper,eq_if a,eq_if a]
    exact Or.inl ⟨rfl,rfl,a⟩
  · rw [lower,upper,ne_if a,ne_if a]
    exact Or.inr ⟨rfl,rfl,Nat.lt_of_not_ge a⟩

theorem same_area (y z : Nat) : lower y z*upper y z=y*z := by
  cases sorted y z with
  | inl a => rw [a.1,a.2.1]
  | inr b => rw [b.1,b.2.1,Nat.mul_comm z y]

theorem lower_positive {y z : Nat} (hy : 0<y) (hz : 0<z) : 0<lower y z := by
  unfold lower
  split
  next => exact hy
  next => exact hz

theorem lower_square (y z : Nat) : lower y z*lower y z≤y*z := by
  cases sorted y z with
  | inl a => rw [a.1];exact Nat.mul_le_mul_left _ a.2.2
  | inr b => rw [b.1];exact Nat.mul_le_mul_right _ (Nat.le_of_lt b.2.2)

theorem lower_strict {y z : Nat} (hy : 0<y) (hz : 0<z) (e : y≠z) : lower y z*lower y z<y*z := by
  cases sorted y z with
  | inl a => rw [a.1];exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne a.2.2 e) hy
  | inr b => rw [b.1];exact Nat.mul_lt_mul_of_pos_right b.2.2 hz

theorem fits_slot {q : Nat} {s : Point} (v : Valid q s) : slot s<q := by
  obtain ⟨x,y,z⟩:=s
  have pos := lower_positive v.1.2.1 v.1.2.2
  have le := Nat.add_le_add_left (lower_square y z) (half x*(half x+1))
  rw [ranked v] at le
  exact Nat.lt_of_lt_of_le (row_small pos) le

theorem live_slot {q : Nat} {s : Point} (v : Valid q s) (h : tag s=0) : slot s+1<q := by
  obtain ⟨x,y,z⟩:=s
  have pos := lower_positive v.1.2.1 v.1.2.2
  have strict := lower_strict v.1.2.1 v.1.2.2 ((active x y z).mp h).1
  have le := Nat.add_lt_add_left strict (half x*(half x+1))
  dsimp only at le
  rw [ranked v] at le
  exact Nat.lt_of_le_of_lt (row_small pos) le

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

theorem same_site {q : Nat} {s t : Point} (v : Valid q s) (w : Valid q t)
    (e : slot s=slot t) : s=t ∨ mirror s=t := by
  obtain ⟨x,y,z⟩:=s
  obtain ⟨a,b,c⟩:=t
  have y0 : 0<lower y z := lower_positive v.1.2.1 v.1.2.2
  have b0 : 0<lower b c := lower_positive w.1.2.1 w.1.2.2
  obtain ⟨r,m⟩:=row_injective (r:=half x) (s:=half a) y0 b0 e
  have xa : x=a := (odd v).trans (by rw [r];exact (odd w).symm)
  subst a
  have prod := add_cancel _ ((ranked v).trans (ranked w).symm)
  rw [←same_area y z,←same_area b c,m] at prod
  have d := Nat.eq_of_mul_eq_mul_left b0 prod
  cases sorted y z with
  | inl l =>
    rw [l.1] at m
    rw [l.2.1] at d
    cases sorted b c with
    | inl h => left;rw [m,d,h.1,h.2.1]
    | inr h => right;rw [m,d,h.1,h.2.1];rfl
  | inr l =>
    rw [l.1] at m
    rw [l.2.1] at d
    cases sorted b c with
    | inl h => right;rw [m,d,h.1,h.2.1];rfl
    | inr h => left;rw [m,d,h.1,h.2.1]

theorem sign_limit (s : Point) : sign s≤1 := by
  unfold sign;split <;> decide

theorem bounded_serial {q : Nat} {s : Point} (v : Valid q s) : serial s<q+q := by
  have twice : slot s+1+(slot s+1)≤q+q := Nat.add_le_add (fits_slot v) (fits_slot v)
  have e : slot s+1+(slot s+1)=slot s+slot s+2 := by rw [Nat.add_succ,Nat.succ_add]
  rw [e] at twice
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le (sign_limit _)) _) twice

theorem serial_lt {s t : Point} (h : slot s<slot t) : serial s<serial t :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le (sign_limit _)) _)
      (show slot s+slot s+2≤slot t+slot t from
        (show slot s+1+(slot s+1)=slot s+slot s+2 from by rw [Nat.add_succ,Nat.succ_add]) ▸
          Nat.add_le_add h h))
    (Nat.le_add_right _ _)

theorem serial_recovers {q : Nat} {s t : Point} (v : Valid q s) (w : Valid q t)
    (e : serial s=serial t) : s=t := by
  have eq := Nat.le_antisymm
    (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (serial_lt h) e.symm))
    (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (serial_lt h) e))
  cases same_site v w eq with
  | inl same => exact same
  | inr rev =>
    unfold serial at e
    rw [eq] at e
    have d := add_cancel _ e
    subst t
    obtain ⟨x,y,z⟩:=s
    dsimp only [sign,mirror] at d ⊢
    by_cases h : y<z
    · rw [ne_if (Nat.not_lt_of_ge (Nat.le_of_lt h)),eq_if h] at d
      exact False.elim (Nat.zero_ne_one d)
    · rw [ne_if h] at d
      have g : ¬z<y := by
        intro f
        rw [eq_if f] at d
        exact Nat.zero_ne_one d.symm
      rw [Nat.le_antisymm (Nat.le_of_not_gt g) (Nat.le_of_not_gt h)]

theorem no_bit_fails : Valid 5 (3,1,3) ∧ Valid 5 (3,3,1) ∧
    slot (3,1,3)=slot (3,3,1) ∧ serial (3,1,3)≠serial (3,3,1) := by
  have h : positive (3,1,3) := ⟨by decide,by decide,by decide⟩
  have g : positive (3,3,1) := ⟨by decide,by decide,by decide⟩
  exact ⟨⟨h,rfl⟩,⟨g,rfl⟩,rfl,by decide⟩

end TwoSquareEngine

namespace TwoSquareEngine

def Live (q n : Nat) : Prop := ∀ i, i<n → tag (path q i)=0
def Ends (q n : Nat) : Prop := Live q n ∧ tag (path q n)≠0

theorem slot_order {q n i j : Nat} (h : 0<q) (live : Live q n)
    (lt : i<j) (inside : j<n) : slot (path q i)≠slot (path q j) := by
  intro eq
  have move := active_path h live
  cases same_site (path_valid h i) (path_valid h j) eq with
  | inl same => exact (path_separation move).1 i j lt (Nat.le_of_lt inside) same
  | inr rev => exact no_mirror_repeat move lt inside rev

theorem no_duplicate {q n i j : Nat} (h : 0<q) (live : Live q n)
    (l : i<n) (r : j<n) (e : slot (path q i)=slot (path q j)) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun b => slot_order h live b l e.symm))
    (Nat.le_of_not_gt (fun b => slot_order h live b r e))

theorem time_bound {q n : Nat} (h : 0<q) (live : Live q n) : n<q := by
  apply Nat.lt_of_not_ge
  intro ge
  cases q with
  | zero => exact Nat.not_lt_zero _ h
  | succ k =>
    have early (i : Nat) (le : i≤k) : i<n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le le) ge
    apply CompositeFoundation.GeneralArithmetic.pigeonhole_no_injection k (fun i => slot (path (k+1) i))
    · intro i le
      exact Nat.lt_of_succ_lt_succ (live_slot (path_valid h i) (live i (early i le)))
    · intro i j a b e
      exact no_duplicate h live (early _ a) (early _ b) e

theorem inspect (q n : Nat) : Live q n ∨ ∃ i, i<n ∧ Ends q i := by
  induction n with
  | zero => exact Or.inl (fun _ a => False.elim (Nat.not_lt_zero _ a))
  | succ n ih =>
    cases ih with
    | inr witness =>
      obtain ⟨i,lt,hit⟩:=witness
      exact Or.inr ⟨i,Nat.lt_succ_of_lt lt,hit⟩
    | inl running =>
      by_cases last : tag (path q n)=0
      · left
        intro i l
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
        | inl lt => exact running _ lt
        | inr eq => rw [eq];exact last
      · exact Or.inr ⟨n,Nat.lt_succ_self _,running,last⟩

theorem finishes {q : Nat} (h : 0<q) : ∃ n, n<q ∧ Ends q n :=
  (inspect q q).elim (fun l => False.elim (Nat.lt_irrefl _ (time_bound h l))) id

theorem only_finish {q m n : Nat} (a : Ends q m) (b : Ends q n) : m=n :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun e => b.2 (a.1 n e)))
    (Nat.le_of_not_gt (fun e => a.2 (b.1 m e)))

theorem stay {q n : Nat} (h : Ends q n) (i : Nat) (le : n≤i) :
    path q i=path q n := by
  induction le with
  | refl => rfl
  | @step a _ ih =>
    change next (path q a)=path q n
    rw [ih,next,ne_if h.2]

theorem bounded_hit {q : Nat} (h : 0<q) (i : Nat) (late : q≤i+1) :
    Report (4*q+1) (path q i) := by
  obtain ⟨n,lt,e⟩:=finishes h
  rw [stay e i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt late))]
  exact verified (path_valid h n) e.2

theorem constructive {p : Nat} (hp : Zagier.Prime p) (e : p%4=1) :
    ∃ q n, p=4*q+1 ∧ n<q ∧ Ends q n ∧
      let s := path q n
      tag s=1 ∧ s.2.1=s.2.2 ∧ p=s.1^2+(s.2.1+s.2.1)^2 := by
  obtain ⟨q,pos,eq⟩:=parameters hp.1 e
  subst p
  obtain ⟨n,lt,done⟩:=finishes pos
  exact ⟨q,n,rfl,lt,done,recovered_sum hp (verified (path_valid pos n) done.2)⟩

theorem reachable_time {q n i j : Nat} (pos : 0<q) (e : Ends q n)
    (a : i≤n) (b : j≤n) : serial (path q i)=serial (path q j) ↔ i=j := by
  constructor
  · intro eq
    have same := serial_recovers (path_valid pos i) (path_valid pos j) eq
    have distinct := (path_separation (active_path pos e.1)).1
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun f => distinct j i f a same.symm))
      (Nat.le_of_not_gt (fun f => distinct i j f b same))
  · intro h;rw [h]

theorem loss_after_stop {q n : Nat} (e : Ends q n) :
    serial (path q (n+1))=serial (path q n) :=
  congrArg serial (stay e (n+1) (Nat.le_succ _))

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
def edge : Nat := 2147483648
def units : Nat := 4611686018427387904
def window (q : Nat) : Prop := 0<q ∧ 4*q+1<width
def start (q : Nat) : Cell := (1,1,UInt64.ofNat q)

theorem index_bound (q : Nat) : 4*q+1<width ↔ q<units := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro ge
    have e : width≤4*q := Nat.mul_le_mul_left 4 ge
    exact Nat.not_lt_of_ge (Nat.le_trans e (Nat.le_succ _)) h
  · intro h
    have e := Nat.mul_le_mul_left 4 (show q+1≤units from h)
    rw [Nat.mul_succ] at e
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1<4) _) e

theorem q_small {q : Nat} (w : window q) : q<units := (index_bound _).mp w.2

theorem axis_small {q k : Nat} (w : window q) (h : k*k≤q) : k<edge := by
  apply Nat.lt_of_not_ge
  intro b
  exact Nat.not_le_of_lt (q_small w) (Nat.le_trans (Nat.mul_le_mul b b) h)

theorem squares_small {q x y z : Nat} (h : Valid q (x,y,z)) :
    half x*half x≤q ∧ y*z≤q := by
  have e := ranked h
  constructor
  · rw [←e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_add_right _ _)
  · rw [←e]
    exact Nat.le_add_left _ _

theorem margins {q x y z : Nat} (w : window q) (h : Valid q (x,y,z)) :
    half x<edge ∧ lower y z<edge :=
  ⟨axis_small w (squares_small h).1,
   axis_small w (Nat.le_trans (lower_square _ _) (squares_small h).2)⟩

theorem within {q : Nat} {s : Point} (w : window q) (h : Valid q s) :
    s.1<4294967296 ∧ s.2.1≤q ∧ s.2.2≤q := by
  obtain ⟨x,y,z⟩:=s
  have r := (margins w h).1
  have yb : y≤y*z := Nat.le_trans (Nat.le_of_eq (Nat.mul_one y).symm) (Nat.mul_le_mul_left y (show 1≤z from h.1.2.2))
  have zb : z≤y*z := Nat.le_trans (Nat.le_of_eq (Nat.one_mul z).symm) (Nat.mul_le_mul_right z (show 1≤y from h.1.2.1))
  have yz := (squares_small h).2
  refine ⟨?_,Nat.le_trans yb yz,Nat.le_trans zb yz⟩
  have twice : half x+1+(half x+1)≤edge+edge := Nat.add_le_add r r
  have e : half x+1+(half x+1)=half x+half x+2 := by rw [Nat.add_succ,Nat.succ_add]
  rw [e] at twice
  change x<edge+edge
  rw [odd h]
  exact twice

theorem within_word {q : Nat} {s : Point} (w : window q) (h : Valid q s) : fits s := by
  obtain ⟨a,b,c⟩:=within w h
  have l := Nat.lt_trans (q_small w) (by decide : units<width)
  exact ⟨Nat.lt_trans a (by decide : 4294967296<width),
         Nat.lt_of_le_of_lt b l,Nat.lt_of_le_of_lt c l⟩

theorem start_value {q : Nat} (w : window q) : lift (start q)=seed q := by
  change ((1:Nat),1,q%width)=(1,1,q)
  rw [modSmall (Nat.lt_trans (q_small w) (by decide : units<width))]

theorem correct_forever {q : Nat} (w : window q) (n : Nat) :
    lift (device (start q) n)=path q n := by
  induction n with
  | zero => exact start_value w
  | succ n ih =>
    have h := within_word w (path_valid w.1 (n+1))
    change fits (next (path q n)) at h
    rw [←ih] at h
    change lift (cycle (device (start q) n))=next (path q n)
    rw [(one_iff _).mpr h,ih]

theorem same_trace {q : Nat} (w : window q) (readout : Nat → Point) :
    (readout 0=seed q ∧ ∀ n, Balance (readout n) (readout (n+1))) ↔
    (∀ n, readout n=path q n) := by
  rw [←start_value w]
  apply (orbit_iff _ _).trans
  exact ⟨fun h i => (h i).trans (correct_forever w i),
         fun h i => (h i).trans (correct_forever w i).symm⟩

theorem verified_words {q : Nat} (w : window q) (i : Nat) (late : q≤i+1) :
    Report (4*q+1) (lift (device (start q) i)) := by
  rw [correct_forever w]
  exact bounded_hit w.1 i late

theorem prime_delivery {p : UInt64} (hp : Zagier.Prime p.toNat) (e : p.toNat%4=1) :
    ∃ q n, p.toNat=4*q+1 ∧ n<q ∧ Ends q n ∧
      ∀ i, n≤i →
        let s:=device (start q) i
        areaTagWord s.1 s.2.1 s.2.2=1 ∧ p.toNat=s.1.toNat^2+(s.2.1+s.2.1).toNat^2 := by
  obtain ⟨q,pos,eq⟩:=parameters hp.1 e
  have w : window q := ⟨pos,eq ▸ below p⟩
  obtain ⟨n,lt,hit⟩:=finishes pos
  refine ⟨q,n,eq,lt,hit,?_⟩
  intro i le
  let s:=device (start q) i
  have report : Report p.toNat (lift s) := by
    unfold s
    rw [eq,correct_forever w,stay hit i le]
    exact verified (path_valid pos n) hit.2
  have r := recovered_sum hp report
  have v : Valid q (lift s) := by unfold s;rw [correct_forever w];exact path_valid pos i
  have b : s.2.1.toNat<units := Nat.lt_of_le_of_lt (within w v).2.1 (q_small w)
  have safe : s.2.1.toNat+s.2.1.toNat<width :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt b) (Nat.le_of_lt b))
      (by decide : units+units<width)
  constructor
  · apply UInt64.toNat_inj.mp
    rw [label_word]
    exact r.1
  · change p.toNat=s.1.toNat^2+(s.2.1+s.2.1).toNat^2
    rw [plus_exact safe];exact r.2.2

end TwoSquareEngine

namespace TwoSquareEngine

def areaHalfStepWord (c r y z : UInt64) : UInt64 :=
  if c=1 then r+z else if c=2 then y-r-1 else if c=3 then r-y else r

def areaRowWord (r m : UInt64) : UInt64 :=
  if m≤r then r*r+(m-1) else m*(m-1)+r

def areaPackedWord (x y z r : UInt64) : UInt64 :=
  if r<2147483648 then
    if r+r+1=x then
      let m := if y≤z then y else z
      if 0<m then
        if m≤2147483648 then
          let i := areaRowWord r m
          if z<y then i+i+1 else i+i
        else 18446744073709551615
      else 18446744073709551615
    else 18446744073709551615
  else 18446744073709551615

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

theorem middle_small {x y r : Nat} (e : x=r+r+1) (lt : x<y+y) : r<y := by
  apply Nat.lt_of_not_ge
  intro ge
  rw [e] at lt
  exact Nat.not_le_of_lt lt (Nat.le_succ_of_le (Nat.add_le_add ge ge))

theorem far_small {x y r : Nat} (e : x=r+r+1) (ge : ¬x<y+y) : y≤r := by
  apply Nat.le_of_not_gt
  intro lt
  have cmp : r+1+(r+1)≤y+y := Nat.add_le_add lt lt
  have sum : r+1+(r+1)=r+r+2 := by rw [Nat.add_succ,Nat.succ_add]
  rw [sum] at cmp
  apply ge
  rw [e];exact cmp

theorem split_middle {x y r : Nat} (e : x=r+r+1) (lt : x<y+y) :
    y+y-x=(y-r-1)+(y-r-1)+1 := by
  have hi := middle_small e lt
  have cut : y-r-1+(r+1)=y := by
    rw [take_twice (show r+1≤y from hi),nsub_add hi]
  apply nadd_cancel x
  rw [nsub_add (Nat.le_of_lt lt),e]
  calc
    _ = (y-r-1+(r+1))+(y-r-1+(r+1)) := congrArg (fun t => t+t) cut.symm
    _ = _ := by nring

theorem split_far {x y r : Nat} (e : x=r+r+1) (ge : ¬x<y+y) :
    x-(y+y)=(r-y)+(r-y)+1 := by
  have cut := nsub_add (far_small e ge)
  apply nadd_cancel (y+y)
  rw [nsub_add (Nat.le_of_not_gt ge),e]
  calc
    _ = (r-y+y)+(r-y+y)+1 := congrArg (fun t => t+t+1) cut.symm
    _ = _ := by nring

theorem middle_word {y r : UInt64} (h : r.toNat<y.toNat) :
    (y-r-1).toNat=y.toNat-r.toNat-1 := by
  have one : (1:UInt64).toNat≤(y-r).toNat := by
    rw [sub_word (Nat.le_of_lt h)]
    exact (spare (Nat.le_of_lt h)).mpr h
  rw [sub_word one,sub_word (Nat.le_of_lt h)]
  rfl

theorem half_move {x y z r : UInt64} (e : x.toNat=r.toNat+r.toNat+1)
    (bound : r.toNat+z.toNat<width) :
    (areaHalfStepWord (areaCaseWord x y z) r y z).toNat=
      half (turn (x.toNat,y.toNat,z.toNat)).1 := by
  rw [case_word]
  dsimp only [caseOf,turn]
  by_cases a : x.toNat+z.toNat<y.toNat
  · rw [eq_if a,eq_if a]
    change (r+z).toNat=half (x.toNat+z.toNat+z.toNat)
    rw [plus_exact bound]
    exact (half_unique (by rw [e];nring)).symm
  · rw [ne_if a,ne_if a]
    by_cases b : x.toNat<y.toNat+y.toNat
    · rw [eq_if b,eq_if b]
      change (y-r-1).toNat=half (y.toNat+y.toNat-x.toNat)
      rw [middle_word (middle_small e b),half_unique (split_middle e b)]
    · rw [ne_if b,ne_if b]
      change (r-y).toNat=half (x.toNat-(y.toNat+y.toNat))
      rw [sub_word (far_small e b),half_unique (split_far e b)]

def carry (s : Cell) (r : UInt64) :=
  areaHalfStepWord (areaRouteWord s.1 s.2.1 s.2.2) r s.2.2 s.2.1

def counter (q : Nat) : Nat → UInt64
  | 0 => 0
  | n+1 => carry (device (start q) n) (counter q n)

theorem half_one {q : Nat} {s : Cell} {r : UInt64} (w : window q)
    (v : Valid q (lift s)) (hr : r.toNat=half (lift s).1) :
    (carry s r).toNat=half (next (lift s)).1 := by
  obtain ⟨x,y,z⟩:=s
  dsimp only [carry,next,areaRouteWord]
  by_cases a : areaTagWord x y z=0
  · have act := (tag_zero _ _ _).mp a
    have cap := within_word w (valid_next v)
    rw [next,eq_if act] at cap
    have test := (fits_iff x z y).mpr cap
    rw [eq_if a,eq_if test,eq_if act]
    have eq : x.toNat=r.toNat+r.toNat+1 := by
      rw [hr]
      exact odd v
    have upper : r.toNat<edge := by
      rw [hr]
      exact (margins w v).1
    have le : y.toNat<units := Nat.lt_of_le_of_lt (within w v).2.1 (q_small w)
    exact half_move eq (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.le_of_lt upper) (Nat.le_of_lt le))
      (by decide : edge+units<width))
  · rw [ne_if a,ne_if (mt (tag_zero x y z).mpr a)]
    exact hr

theorem half_forever {q : Nat} (w : window q) (i : Nat) :
    (counter q i).toNat=half (path q i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have v := path_valid w.1 i
    rw [←correct_forever w i] at v ih
    rw [counter,half_one w v ih,correct_forever w]
    rfl

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
def base : UInt64 := 2147483648
def maxKey : Nat := 9223372036854775808
def Shape (s : Point) (r : Nat) : Prop :=
  r<edge ∧ s.1=r+r+1 ∧ 0<lower s.2.1 s.2.2 ∧ lower s.2.1 s.2.2≤edge

theorem row_fits {r m : Nat} (a : r<edge) (b : 0<m) (c : m≤edge) : row r m<units := by
  have small : m-1<edge := by
    have le := c
    have back := nsub_add b
    change m-1+1=m at back
    rw [←back] at le
    exact le
  have inside : side r (m-1)+1≤edge := by
    unfold side
    split
    next => exact a
    next => exact small
  exact Nat.lt_of_lt_of_le (side_interval _ _).2 (Nat.mul_le_mul inside inside)

theorem product_word (r m : UInt64) : (r*m).toNat=(r.toNat*m.toNat)%width :=
  UInt64.toNat_mul r m

theorem joined (x y z : UInt64) :
    (x*y+z).toNat=(x.toNat*y.toNat+z.toNat)%width := by
  rw [add_word,product_word,addReduce _ _ _ width_pos]

theorem row_word {r m : UInt64} (a : r.toNat<edge) (b : 0<m.toNat) (c : m.toNat≤edge) :
    (areaRowWord r m).toNat=row r.toNat m.toNat := by
  have room := Nat.lt_trans (row_fits a b c) (by decide : units<width)
  have cut : (m-1).toNat=m.toNat-1 := sub_word b
  rw [←modSmall room,row_formula b,areaRowWord]
  by_cases e : m≤r
  · rw [eq_if e,eq_if (UInt64.le_iff_toNat_le.mp e),joined,cut]
  · rw [ne_if e,ne_if (mt UInt64.le_iff_toNat_le.mpr e),joined,cut]

theorem record_range {s : Point} {r : Nat} (h : Shape s r) :
    serial s<maxKey := by
  have inside : slot s<units := by
    unfold slot
    rw [half_unique h.2.1];exact row_fits h.1 h.2.2.1 h.2.2.2
  have twice : slot s+1+(slot s+1)≤units+units := Nat.add_le_add inside inside
  have e : slot s+1+(slot s+1)=slot s+slot s+2 := by rw [Nat.add_succ,Nat.succ_add]
  rw [e] at twice
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le (sign_limit _)) _) twice

theorem double_one {r : UInt64} (a : r.toNat<edge) :
    (r+r+1).toNat=r.toNat+r.toNat+1 := by
  rw [triple_add]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.add_le_add (Nat.le_of_lt a) (Nat.le_of_lt a)) 1) (by decide : edge+edge+1<width))

theorem min_word (y z : UInt64) :
    (if y≤z then y else z).toNat=lower y.toNat z.toNat := by
  unfold lower
  by_cases a : y≤z
  · rw [eq_if a,eq_if (UInt64.le_iff_toNat_le.mp a)]
  · rw [ne_if a,ne_if (mt UInt64.le_iff_toNat_le.mpr a)]

theorem shaped_cases {x y z r : UInt64} :
    Shape (lift (x,y,z)) r.toNat ↔
      r<base ∧ r+r+1=x ∧ 0<(if y≤z then y else z) ∧ (if y≤z then y else z)≤base := by
  constructor
  · intro h
    refine ⟨UInt64.lt_iff_toNat_lt.mpr h.1,UInt64.toNat_inj.mp ((double_one h.1).trans h.2.1.symm),
      UInt64.lt_iff_toNat_lt.mpr ?_,UInt64.le_iff_toNat_le.mpr ?_⟩
    · rw [min_word];exact h.2.2.1
    · rw [min_word];exact h.2.2.2
  · intro h
    have a : r.toNat<edge := UInt64.lt_iff_toNat_lt.mp h.1
    have pos := UInt64.lt_iff_toNat_lt.mp h.2.2.1
    have cap := UInt64.le_iff_toNat_le.mp h.2.2.2
    rw [min_word] at pos cap
    exact ⟨a,(word_eq.mp h.2.1).symm.trans (double_one a),pos,cap⟩

theorem malformed {x y z r : UInt64} (h : ¬Shape (lift (x,y,z)) r.toNat) :
    areaPackedWord x y z r=limit := by
  have bad := mt shaped_cases.mpr h
  dsimp only [areaPackedWord]
  split
  next a =>
    split
    next b =>
      by_cases c : 0<(if y≤z then y else z)
      · rw [eq_if c]
        have d : ¬(if y≤z then y else z)≤(2147483648:UInt64) := fun ok => bad ⟨a,b,c,ok⟩
        rw [ne_if d]
        rfl
      · rw [ne_if c]
        rfl
    next => rfl
  next => rfl

theorem packed {x y z r : UInt64} (h : Shape (lift (x,y,z)) r.toNat) :
    (areaPackedWord x y z r).toNat=serial (lift (x,y,z)) := by
  have hw := shaped_cases.mp h
  let m:=if y≤z then y else z
  have a : 0<m.toNat := UInt64.lt_iff_toNat_lt.mp hw.2.2.1
  have b : m.toNat≤edge := UInt64.le_iff_toNat_le.mp hw.2.2.2
  have e : (areaRowWord r m).toNat=slot (lift (x,y,z)) := by
    rw [row_word h.1 a b,slot,half_unique h.2.1]
    unfold m
    rw [min_word]
    rfl
  have good := Nat.lt_trans (record_range h) (by decide : maxKey<width)
  dsimp only [areaPackedWord]
  unfold base at hw
  unfold m at e
  rw [eq_if hw.1,eq_if hw.2.1,eq_if hw.2.2.1,eq_if hw.2.2.2]
  have ec : z<y ↔ (lift (x,y,z)).2.2<(lift (x,y,z)).2.1 := UInt64.lt_iff_toNat_lt
  rw [←modSmall good,serial,sign]
  by_cases s : z<y
  · rw [eq_if s,eq_if (ec.mp s),triple_add,e]
    rfl
  · rw [ne_if s,ne_if (mt ec.mpr s),add_word,e,Nat.add_zero]

end TwoSquareEngine

namespace TwoSquareEngine

def frame (u : Cell) (r : UInt64) := areaPackedWord u.1 u.2.1 u.2.2 r
def logEntry (q i : Nat) := frame (device (start q) i) (counter q i)

instance shapeTest (s : Point) (r : Nat) : Decidable (Shape s r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem shape_iff (s : Cell) (r : UInt64) :
    (frame s r).toNat<maxKey ↔ Shape (lift s) r.toNat := by
  obtain ⟨x,y,z⟩:=s
  unfold frame
  by_cases a : Shape (lift (x,y,z)) r.toNat
  · change (areaPackedWord x y z r).toNat<maxKey ↔ _
    rw [packed a]
    exact ⟨fun _ => a,fun _ => record_range a⟩
  · change (areaPackedWord x y z r).toNat<maxKey ↔ _
    rw [malformed a]
    exact ⟨fun bad => False.elim ((by decide : ¬limit.toNat<maxKey) bad),
           fun h => False.elim (a h)⟩

theorem sentinel_iff (s : Cell) (r : UInt64) :
    frame s r=limit ↔ ¬Shape (lift s) r.toNat := by
  constructor
  · intro e h
    have wrong := (shape_iff s r).mpr h
    rw [e] at wrong
    exact (by decide : ¬limit.toNat<maxKey) wrong
  · intro bad
    exact malformed bad

theorem shaped_valid {q : Nat} {s : Point} (w : window q) (h : Valid q s) :
    Shape s (half s.1) := by
  obtain ⟨x,y,z⟩:=s
  have limits := margins w h
  exact ⟨limits.1,odd h,lower_positive h.1.2.1 h.1.2.2,Nat.le_of_lt limits.2⟩

theorem logged {q : Nat} (w : window q) (i : Nat) :
    (logEntry q i).toNat=serial (path q i) := by
  have h : Shape (lift (device (start q) i)) (counter q i).toNat := by
    rw [half_forever w,correct_forever w]
    exact shaped_valid w (path_valid w.1 i)
  unfold logEntry frame
  have e : (frame (device (start q) i) (counter q i)).toNat=
      serial (lift (device (start q) i)) := packed h
  rw [correct_forever w] at e
  exact e

theorem log_capacity {q : Nat} (w : window q) (i : Nat) : (logEntry q i).toNat<maxKey := by
  rw [logged w]
  exact record_range (shaped_valid w (path_valid w.1 i))

theorem log_unique {q : Nat} (w : window q) (i : Nat) (u : Point) :
    (Valid q u ∧ serial u=(logEntry q i).toNat) ↔ u=path q i := by
  rw [logged w]
  exact ⟨fun h => serial_recovers h.1 (path_valid w.1 i) h.2,fun e => e.symm ▸
    (show Valid q (path q i) ∧ serial (path q i)=serial (path q i) from ⟨path_valid w.1 i,rfl⟩)⟩

theorem time_iff {q n i j : Nat} (w : window q) (hit : Ends q n)
    (a : i≤n) (b : j≤n) : logEntry q i=logEntry q j ↔ i=j := by
  apply word_eq.trans
  rw [logged w,logged w]
  exact reachable_time w.1 hit a b

theorem retained {q n i : Nat} (w : window q) (hit : Ends q n) (le : n≤i) :
    logEntry q i=logEntry q n := by
  apply UInt64.toNat_inj.mp
  rw [logged w,logged w,stay hit _ le]

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic

def Chart (i d : Nat) : Prop := d*d≤i ∧ i<(d+1)*(d+1)

def locate (i d : Nat) : Nat × Nat :=
  if i<d*d+d then (d,i-d*d+1) else (i-(d*d+d),d+1)

def reconstructAt (q r m b : Nat) : Point :=
  let top := (q-r*(r+1))/m
  let x:=r+r+1
  if b=0 then (x,m,top) else (x,top,m)

def restore (q i d b : Nat) :=
  let rc := locate i d
  reconstructAt q rc.1 rc.2 b

theorem peel {x y : Nat} : (x+y)-x=y := by
  rw [Nat.add_comm];exact take_identity _ _

theorem locate_site {r v d : Nat} (h : Chart (number r v) d) :
    locate (number r v) d=(r,v+1) := by
  have eq := side_unique h (side_interval _ _)
  subst d
  by_cases a : v<r
  · rw [number,side,eq_if a,eq_if a,locate,eq_if (Nat.add_lt_add_left a (r*r)),peel]
  · have wide : ¬(v+1)*v+r<v*v+v := by
      rw [Nat.succ_mul];exact Nat.not_lt_of_ge (Nat.le_add_right _ _)
    rw [number,side,ne_if a,ne_if a,locate,ne_if wide,Nat.succ_mul,peel]

theorem locate_row {r m d : Nat} (pos : 0<m) (h : Chart (row r m) d) :
    locate (row r m) d=(r,m) := by
  rw [row,locate_site h,nsub_add pos]

theorem restore_long {q x y z : Nat} (v : Valid q (x,y,z)) :
    (q-half x*(half x+1))/lower y z=upper y z := by
  have e := ranked v
  rw [←same_area y z] at e
  rw [←e,peel,VietaJumping.exactQuotient _ _ (lower_positive v.1.2.1 v.1.2.2)]

theorem restore_slot {q d : Nat} {s : Point} (v : Valid q s) (h : Chart (slot s) d) :
    restore q (slot s) d (sign s)=s := by
  obtain ⟨x,y,z⟩:=s
  have loc : locate (slot (x,y,z)) d=(half x,lower y z) :=
    locate_row (lower_positive v.1.2.1 v.1.2.2) h
  unfold restore
  rw [loc]
  dsimp only [reconstructAt,sign]
  rw [restore_long v,←odd v]
  cases sorted y z with
  | inl a =>
    rw [ne_if (Nat.not_lt_of_ge a.2.2),a.1,a.2.1]
    rfl
  | inr b =>
    rw [eq_if b.2.2,b.1,b.2.1]
    rfl

theorem digit_unique {i j b c : Nat} (h : i+i+b=j+j+c) (a : b≤1) (k : c≤1) :
    i=j ∧ b=c := by
  have cmp (i j b c : Nat) (eq : i+i+b=j+j+c) (le : b≤1) : j≤i := by
    apply Nat.le_of_not_gt
    intro lt
    have d : i+1+(i+1)≤j+j := Nat.add_le_add lt lt
    have e : i+1+(i+1)=i+i+2 := by rw [Nat.add_succ,Nat.succ_add]
    rw [e] at d
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le le) _)
      (Nat.le_trans d (Nat.le_add_right _ _))) eq
  have same := Nat.le_antisymm (cmp j i c b h.symm k) (cmp i j b c h a)
  subst j
  exact ⟨rfl,add_cancel _ h⟩

theorem restore_exact {q i d b : Nat} {s : Point} (v : Valid q s)
    (key : i+i+b=serial s) (bit : b≤1) (square : Chart i d) :
    restore q i d b=s := by
  obtain ⟨rfl,rfl⟩ := digit_unique (j:=slot s) (c:=sign s) key bit (sign_limit _)
  exact restore_slot v square

theorem observed {q n i d b : Nat} (w : window q)
    (key : i+i+b=(logEntry q n).toNat) (bit : b≤1) (square : Chart i d) :
    restore q i d b=lift (device (start q) n) := by
  rw [logged w] at key
  rw [correct_forever w]
  exact restore_exact (path_valid w.1 n) key bit square

end TwoSquareEngine

namespace TwoSquareEngine
def areaSliceWord (q n : UInt64) : UInt64 :=
  if q<4611686018427387904 then
    if n<2147483648 then
      let g:=n*(n+1)
      if g<q then q-g else 0
    else 0
  else 0

def areaTipWord (n : UInt64) : UInt64 := n+n+1

def areaLastWord (q n : UInt64) : UInt64 :=
  let z:=areaSliceWord q n
  if z=0 then 0 else
    if z≤areaTipWord n+1 then 1 else 0

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
def product (n : Nat) := n*(n+1)
def head (q n : Nat) : Point := (n+n+1,1,q-product n)
def first (s : Point) : Prop := tag s=0 ∧ cut s.1 s.2.2 s.2.1=1
def Leading (q n : Nat) : Prop := ∀ i, i<n → first (path q i)
def Last (q n : Nat) : Prop := product n<q ∧ q≤product (n+1)

theorem product_step (n : Nat) : product (n+1)=product n+(n+n+2) := by
  unfold product
  nring

theorem product_grows {m n : Nat} (e : m≤n) : product m≤product n :=
  Nat.mul_le_mul e (Nat.succ_le_succ e)

theorem first_iff (s : Point) : first s ↔ tag s=0 ∧ s.1+s.2.1<s.2.2 := by
  unfold first cut
  by_cases a : s.1+s.2.1<s.2.2
  · rw [eq_if a]
    exact ⟨fun h => ⟨h.1,a⟩,fun h => ⟨h.1,rfl⟩⟩
  · rw [ne_if a]
    constructor
    · intro h
      have c:=h.2
      split at c <;> contradiction
    · intro h
      exact False.elim (a h.2)

theorem head_progress {q n : Nat} (h : product n<q) :
    first (head q n) ↔ product (n+1)<q := by
  apply (first_iff _).trans
  rw [product_step]
  apply Iff.trans _ (less_sub (Nat.le_of_lt h))
  constructor
  · exact fun a => a.2
  · intro l
    exact ⟨(active _ _ _).mpr ⟨Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) l),
      fun e => e.2 e.1,Nat.ne_of_lt l⟩,l⟩

theorem head_next {q n : Nat} (h : product (n+1)<q) :
    next (head q n)=head q (n+1) := by
  have a := (first_iff _).mp ((head_progress (Nat.lt_of_le_of_lt (product_grows (Nat.le_succ n)) h)).mpr h)
  rw [next,eq_if a.1]
  dsimp only [turn,mirror]
  rw [eq_if a.2]
  dsimp only [head]
  have e : n+n+1+1+1=n+1+(n+1)+1 := by rw [Nat.add_succ n.succ,Nat.succ_add n n]
  rw [e,product_step,take_twice (Nat.le_of_lt (show product n+(n+n+2)<q from (product_step n) ▸ h))]

theorem initial_row {q n : Nat} (h : product n<q) :
    Leading q n ∧ path q n=head q n := by
  induction n with
  | zero => exact ⟨fun _ a => False.elim (Nat.not_lt_zero _ a),rfl⟩
  | succ n ih =>
    have prev := Nat.lt_of_le_of_lt (product_grows (Nat.le_succ n)) h
    obtain ⟨run,e⟩ := ih prev
    constructor
    · intro i lt
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
      | inl l => exact run i l
      | inr eq => rw [eq,e];exact (head_progress prev).mpr h
    · change next (path q n)=_
      rw [e,head_next h]

theorem initial_iff {q : Nat} (pos : 0<q) (n : Nat) :
    Leading q n ↔ product n<q := by
  refine ⟨?_,fun h => (initial_row h).1⟩
  induction n with
  | zero => exact fun _ => pos
  | succ n ih =>
    intro h
    have low := ih (fun i a => h i (Nat.lt_succ_of_lt a))
    have go := h n (Nat.lt_succ_self _)
    rw [(initial_row low).2] at go
    exact (head_progress low).mp go

theorem maximal_iff {q : Nat} (pos : 0<q) (n : Nat) :
    Last q n ↔ Leading q n ∧ ¬first (path q n) := by
  have e:=initial_iff pos n
  constructor
  · intro a
    refine ⟨e.mpr a.1,?_⟩
    rw [(initial_row a.1).2]
    exact mt (head_progress a.1).mp (Nat.not_lt_of_ge a.2)
  · intro a
    have b:=a.2
    have v:=e.mp a.1
    rw [(initial_row v).2] at b
    exact ⟨v,Nat.le_of_not_gt (mt (head_progress v).mpr b)⟩

theorem precise_cut {q n : Nat} (h : product n<q) :
    Ends q n ↔ q=product n+1 ∨ q=product (n+1) := by
  have l : Live q n := fun i b => ((initial_row h).1 i b).1
  have eq (b : Nat) : b=q-product n ↔ q=product n+b := by
    constructor
    · intro e;rw [e,take_cancel (Nat.le_of_lt h)]
    · intro e;exact add_cancel (product n) (e.symm.trans (take_cancel (Nat.le_of_lt h)).symm)
  rw [Ends,(initial_row h).2,product_step]
  apply Iff.trans (b := 1=q-product n ∨ n+n+2=q-product n) _
    ⟨fun a => a.elim (fun f => Or.inl ((eq _).mp f)) (fun f => Or.inr ((eq _).mp f)),
     fun a => a.elim (fun f => Or.inl ((eq _).mpr f)) (fun f => Or.inr ((eq _).mpr f))⟩
  constructor
  · intro a
    by_cases b : 1=q-product n
    · exact Or.inl b
    · exact Or.inr (Nat.le_antisymm
        (Nat.le_of_not_gt (fun k => a.2 ((active _ _ _).mpr ⟨b,fun e => e.2 e.1,Nat.ne_of_gt k⟩)))
        (Nat.le_of_not_gt (fun k => a.2 ((active _ _ _).mpr ⟨b,fun e => e.2 e.1,Nat.ne_of_lt k⟩))))
  · intro a
    refine ⟨l,?_⟩
    intro e
    have f := (active _ _ _).mp e
    exact a.elim f.1 f.2.2

theorem after_jump {q n : Nat} (h : product n<q) (ticks : Nat) :
    path q (n+ticks)=iterate next (head q n) ticks := by
  induction ticks with
  | zero => exact (initial_row h).2
  | succ i ih => exact congrArg next ih

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
def Allowed (q n : Nat) : Prop := q<units ∧ product n<q
def jump (q n : UInt64) : Cell := (areaTipWord n,1,areaSliceWord q n)

theorem skip_bound {q n : Nat} (h : Allowed q n) : n<edge :=
  axis_small ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h.2,(index_bound _).mpr h.1⟩
    (Nat.le_trans (Nat.mul_le_mul_left n (Nat.le_succ n)) (Nat.le_of_lt h.2))

theorem fast_product {n : UInt64} (h : n.toNat<edge) :
    (n*(n+1)).toNat=product n.toNat := by
  have lw : n.toNat+1<width := Nat.lt_of_le_of_lt h (by decide : edge<width)
  rw [product_word,plus_exact lw]
  exact modSmall (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_lt h) h) (by decide : edge*edge<width))

theorem slice_value {q n : UInt64} (h : Allowed q.toNat n.toNat) :
    (areaSliceWord q n).toNat=q.toNat-product n.toNat := by
  have t := skip_bound h
  have v := fast_product t
  have b : (n*(n+1)).toNat<q.toNat := v.symm ▸ h.2
  rw [areaSliceWord,eq_if (UInt64.lt_iff_toNat_lt.mpr h.1),
    eq_if (UInt64.lt_iff_toNat_lt.mpr t)]
  dsimp only
  rw [eq_if (UInt64.lt_iff_toNat_lt.mpr b),sub_word (Nat.le_of_lt b),v]

theorem slice_active {q n : UInt64} (h : Allowed q.toNat n.toNat) :
    areaSliceWord q n≠0 := by
  intro e
  have l:=slice_value h
  rw [e] at l
  exact Nat.ne_of_gt ((less_sub (Nat.le_of_lt h.2)).mpr h.2) l.symm

theorem slice_iff (q n : UInt64) :
    areaSliceWord q n≠0 ↔ Allowed q.toNat n.toNat := by
  refine ⟨?_,fun h => slice_active h⟩
  intro nz
  unfold areaSliceWord at nz
  split at nz
  next a =>
    split at nz
    next b =>
      dsimp only at nz
      split at nz
      next c =>
        have t := UInt64.lt_iff_toNat_lt.mp c
        rw [fast_product (UInt64.lt_iff_toNat_lt.mp b)] at t
        exact ⟨UInt64.lt_iff_toNat_lt.mp a,t⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem jump_value {q n : UInt64} (h : areaSliceWord q n≠0) :
    lift (jump q n)=head q.toNat n.toNat := by
  have a:=(slice_iff q n).mp h
  dsimp only [lift,jump,areaTipWord,head]
  rw [double_one (skip_bound a),slice_value a]
  rfl

theorem step_bound {n : UInt64} (h : n.toNat<edge) :
    (areaTipWord n+1).toNat=n.toNat+n.toNat+2 := by
  have t : (areaTipWord n).toNat=n.toNat+n.toNat+1 := double_one h
  rw [plus_exact,t]
  · rfl
  · rw [t]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add (Nat.le_of_lt h) (Nat.le_of_lt h)) 2)
      (by decide : edge+edge+2<width)

theorem maximal_test {q n : UInt64} (h : areaSliceWord q n≠0) :
    areaLastWord q n=1 ↔ q.toNat≤product (n.toNat+1) := by
  have a:=(slice_iff _ _).mp h
  have t : areaSliceWord q n≤areaTipWord n+1 ↔ q.toNat≤product (n.toNat+1) := by
    apply UInt64.le_iff_toNat_le.trans
    rw [slice_value a,step_bound (skip_bound a),product_step]
    have b := take_cancel (Nat.le_of_lt a.2)
    constructor
    · intro l
      exact Nat.le_trans (Nat.le_of_eq b.symm) (Nat.add_le_add_left l _)
    · intro l
      exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge l
        (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left e _) b))
  dsimp only [areaLastWord]
  rw [ne_if h]
  by_cases b : areaSliceWord q n≤areaTipWord n+1
  · rw [eq_if b];exact ⟨fun _ => t.mp b,fun _ => rfl⟩
  · rw [ne_if b];exact ⟨fun d => False.elim ((by decide : ¬(0:UInt64)=1) d),
                         fun d => False.elim (b (t.mpr d))⟩

theorem last_iff (q n : UInt64) :
    areaLastWord q n=1 ↔ q.toNat<units ∧ Last q.toNat n.toNat := by
  constructor
  · intro l
    have e : areaSliceWord q n≠0 := by
      intro c
      dsimp only [areaLastWord] at l
      rw [eq_if c] at l
      contradiction
    have a := (slice_iff _ _).mp e
    exact ⟨a.1,a.2,(maximal_test e).mp l⟩
  · intro l
    exact (maximal_test (slice_active ⟨l.1,l.2.1⟩)).mpr l.2.2

theorem direct_jump {q n : UInt64} (h : areaSliceWord q n≠0) :
    jump q n=device (start q.toNat) n.toNat := by
  have a:=(slice_iff q n).mp h
  have w : window q.toNat := ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) a.2,(index_bound _).mpr a.1⟩
  apply lift_inj
  rw [jump_value h,correct_forever w,(initial_row a.2).2]

theorem future {q n : UInt64} (h : areaSliceWord q n≠0) (ticks : Nat) :
    iterate cycle (jump q n) ticks=device (start q.toNat) (n.toNat+ticks) := by
  induction ticks with
  | zero => exact direct_jump h
  | succ ticks ih => exact congrArg cycle ih

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
/- The host supplies the strides in decreasing order, each probe calling
   exactly one copy of the word predicate. The ledger l stays in range. -/
def search (q : UInt64) : Nat → Nat → Nat
  | 0,l => l
  | k+1,l =>
    let m:=l+2^k
    search q k (if areaSliceWord q (UInt64.ofNat m)=0 then l else m)

def offset (q : UInt64) := UInt64.ofNat (search q 31 0)

theorem nat_guard {q : UInt64} (small : q.toNat<units) {m : Nat} (h : m≤edge) :
    areaSliceWord q (UInt64.ofNat m)≠0 ↔ product m<q.toNat := by
  apply (slice_iff _ _).trans
  have e : (UInt64.ofNat m).toNat=m :=
    modSmall (Nat.lt_of_le_of_lt h (by decide : edge<width))
  rw [e]
  exact ⟨fun a => a.2,fun b => ⟨small,b⟩⟩

theorem bisection {q : UInt64} (small : q.toNat<units) (k l : Nat)
    (bound : l+2^k≤edge) (lo : product l<q.toNat) (hi : q.toNat≤product (l+2^k)) :
    Last q.toNat (search q k l) := by
  induction k generalizing l with
  | zero => exact ⟨lo,hi⟩
  | succ k ih =>
    have e : l+2^(k+1)=l+2^k+2^k := by
      rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one,Nat.add_assoc]
    rw [e] at bound hi
    have mid:=Nat.le_trans (Nat.le_add_right _ _) bound
    rw [search]
    by_cases b : areaSliceWord q (UInt64.ofNat (l+2^k))=0
    · rw [eq_if b]
      exact ih l mid lo (Nat.le_of_not_gt (fun t => (nat_guard small mid).mpr t b))
    · rw [ne_if b]
      exact ih _ bound ((nat_guard small mid).mp b) hi

theorem maximal_unique {q m n : Nat} (a : Last q m) (b : Last q n) : m=n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun l =>
      Nat.not_lt_of_ge (Nat.le_trans b.2 (product_grows l)) a.1)
  · exact Nat.le_of_not_gt (fun l =>
      Nat.not_lt_of_ge (Nat.le_trans a.2 (product_grows l)) b.1)

theorem picked {q : UInt64} (w : window q.toNat) :
    Last q.toNat (offset q).toNat := by
  have h := bisection (q_small w) 31 0 (by decide) w.1
    (Nat.le_trans (Nat.le_of_lt (q_small w)) (by decide))
  have b := skip_bound ⟨q_small w,h.1⟩
  have e : (offset q).toNat=search q 31 0 :=
    modSmall (Nat.lt_trans b (by decide : edge<width))
  rw [e]
  exact h

theorem unique_choice {q : UInt64} (w : window q.toNat) (n : UInt64) :
    areaLastWord q n=1 ↔ n=offset q := by
  constructor
  · intro l
    exact UInt64.toNat_inj.mp (maximal_unique ((last_iff q n).mp l).2 (picked w))
  · intro e;rw [e];exact (last_iff _ _).mpr ⟨q_small w,picked w⟩

theorem chosen_trace {q : UInt64} (w : window q.toNat) (ticks : Nat) :
    iterate cycle (jump q (offset q)) ticks=device (start q.toNat) ((offset q).toNat+ticks) :=
  future (slice_active ⟨q_small w,(picked w).1⟩) ticks

theorem chosen_counter {q : UInt64} (w : window q.toNat) :
    counter q.toNat (offset q).toNat=offset q := by
  apply UInt64.toNat_inj.mp
  rw [half_forever w,(initial_row (picked w).1).2]
  exact half_unique rfl

end TwoSquareEngine

namespace TwoSquareEngine
open CoinArithmetic WordRecoveryBasis
theorem terminal_row (n : Nat) :
    Ends (product n+1) n ∧ path (product n+1) n=(n+n+1,1,1) := by
  have b : product n<product n+1:=Nat.lt_succ_self _
  refine ⟨(precise_cut b).mpr (Or.inl rfl),?_⟩
  have eq : product n+1-product n=1 :=
    add_cancel (product n) (take_cancel (Nat.le_succ _))
  rw [(initial_row b).2,head,eq]

theorem square_row (n : Nat) :
    Ends (product (n+1)) n ∧ path (product (n+1)) n=(n+n+1,1,n+n+2) := by
  have b : product n<product (n+1) := by
    rw [product_step];exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  refine ⟨(precise_cut b).mpr (Or.inr rfl),?_⟩
  have eq : product (n+1)-product n=n+n+2 :=
    add_cancel (product n) ((take_cancel (Nat.le_of_lt b)).trans (product_step _))
  rw [(initial_row b).2,head,eq]

theorem terminal_log {n : Nat} (w : window (product n+1)) (h : 0<n) :
    (logEntry (product n+1) n).toNat=n*n+n*n := by
  rw [logged w,(terminal_row n).2]
  dsimp only [serial,slot,sign]
  rw [half_unique (x:=n+n+1) (r:=n) rfl]
  change row n 1+row n 1+0=n*n+n*n
  rw [row_formula (by decide : 0<1),eq_if (show 1≤n from h)]
  rfl

theorem extreme_jump :
    Last 4611686016279904257 2147483647 ∧
    Ends 4611686016279904257 2147483647 ∧
    path 4611686016279904257 2147483647=(4294967295,1,1) ∧
    18446744065119617029=4294967295^2+2^2 ∧
    (logEntry 4611686016279904257 2147483647).toNat=9223372028264841218 ∧
    4611686018427387904≤(logEntry 4611686016279904257 2147483647).toNat := by
  have e : (logEntry 4611686016279904257 2147483647).toNat=9223372028264841218 :=
    terminal_log (n:=2147483647) ⟨by decide,by decide⟩ (by decide)
  exact ⟨⟨by decide,by decide⟩,(terminal_row 2147483647).1,(terminal_row 2147483647).2,
         by decide,e,by rw [e];decide⟩

theorem mirror_loss :
    path 5 1=(3,1,3) ∧ path 5 2=(3,3,1) ∧
    slot (path 5 1)=slot (path 5 2) ∧ serial (path 5 1)≠serial (path 5 2) ∧
    tag (path 5 1)=0 ∧ tag (path 5 2)=2 := by decide

theorem ambiguous_composites :
    tag (path 11 3)=2 ∧ 4*11+1=5*9 ∧ 4*11+1=3^2+6^2 ∧
    tag (path 16 4)=1 ∧ 4*16+1=5*13 ∧ 4*16+1=1^2+8^2 := by decide

theorem guarded_borders :
    areaCaseWord limit limit limit=2 ∧ limit+limit<limit ∧
    areaFitsWord 1 limit limit=0 ∧ areaSliceWord 0 0=0 ∧
    areaSliceWord 4611686018427387904 0=0 ∧ areaSliceWord 1 limit=0 ∧
    limit*(limit+1)=0 ∧ areaSliceWord 1 0=1 ∧
    areaLastWord 5 1=1 ∧ areaTagWord 3 1 3=0 := by decide

end TwoSquareEngine
