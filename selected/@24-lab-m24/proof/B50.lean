/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Symmetric payment gaps and exact counts under finite inventory
-/
set_option genInjectivity false
/-!
# Two fixed doses, one conserved quantity, and exact machine reachability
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

namespace Frobenius
open CoinArithmetic
def Pay (a b n : Nat) := ∃ x y : Nat, n = a*x + b*y

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_add_right_cancel {a b : Nat} (k : Nat) (h : a + k = b + k) : a = b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.succ.inj h)

private theorem nat_add_left_cancel {a b : Nat} (k : Nat) (h : k + a = k + b) : a = b :=
  nat_add_right_cancel k (by rw [Nat.add_comm a, Nat.add_comm b]; exact h)

private theorem dvd_of_dvd_add {a b c : Nat} (hbc : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  obtain ⟨d, hd⟩ := hbc
  obtain ⟨e, he⟩ := hb
  cases a with
  | zero =>
    rw [Nat.zero_mul] at hd he
    rw [he, Nat.zero_add] at hd
    exact ⟨0, hd⟩
  | succ a =>
    have le : e ≤ d := Nat.le_of_mul_le_mul_left (by rw [← he, ← hd]; exact Nat.le_add_right b c) (Nat.succ_pos a)
    obtain ⟨f, hf⟩ := Nat.le.dest le
    refine ⟨f, nat_add_left_cancel b ?_⟩
    rw [hd, ← hf, Nat.mul_add, he]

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
private abbrev Args := (_ : Nat) ×' Nat
private def degree (t : Args) : Nat := PSigma.casesOn t (fun a _ => a)
private def nextG (t : Args) (rec : ∀ s : Args, InvImage (fun x y : Nat => x<y) degree s t → Nat) : Nat :=
  PSigma.casesOn (motive:=fun t => (∀ s : Args, InvImage (fun x y : Nat => x<y) degree s t → Nat) → Nat) t
    (fun a b next => if h : a=0 then b else next ⟨b%a,a⟩ (remLt b a (Nat.pos_of_ne_zero h))) rec
private abbrev stage (fuel a b : Nat) (h : a<fuel) :=
  WellFounded.Nat.fix.go (motive:=fun _ : Args => Nat) degree nextG fuel ⟨a,b⟩ h
private theorem stageBez (fuel a b : Nat) (h : a<fuel) :
    ∃ u v : Int, Int.ofNat (stage fuel a b h) = (a:Int)*u+(b:Int)*v := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases a with
    | zero =>
      change ∃ u v : Int, (b:Int)=0*u+(b:Int)*v
      exact ⟨0,1,(CoinArithmetic.ring_eq [(b:Int)] rfl)⟩
    | succ a =>
      let m:=a+1; let q:=quotient b m; let r:=b%m
      have hr : r<m := remLt b m (Nat.succ_pos a)
      have bound : r<f := Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h)
      obtain ⟨u,v,e⟩:=ih r m bound
      refine ⟨v-(q:Int)*u,u,?_⟩
      change Int.ofNat (stage f r m bound)=_
      rw [e]
      have bq : (b:Int)=((m:Int)*(q:Int)+(r:Int)) := congrArg Int.ofNat (qr b m (Nat.succ_pos a)).symm
      change (r:Int)*u+(m:Int)*v=(m:Int)*(v-(q:Int)*u)+(b:Int)*u
      rw [bq]; exact CoinArithmetic.ring_eq [(m:Int),(q:Int),(r:Int),u,v] rfl
private theorem bezout (a b : Nat) : ∃ u v : Int, (a.gcd b : Int) = a*u+b*v := by
  delta Nat.gcd Nat.gcd._unary
  change ∃ u v : Int, Int.ofNat (WellFounded.Nat.fix degree nextG ⟨a,b⟩)=(a:Int)*u+(b:Int)*v
  unfold WellFounded.Nat.fix; exact stageBez _ a b _

private theorem natWitness {a b : Nat} {t : Int} (ha : 0<a) (h : (b:Int)=(a:Int)*t) : a∣b := by
  cases t with
  | ofNat t => exact ⟨t,Int.ofNat.inj h⟩
  | negSucc t => cases a with | zero => exact (Nat.not_lt_zero _ ha).elim | succ a => exact Int.noConfusion h
private theorem cancelCoin {a b k : Nat} (ha : 0<a) (cop : a.Coprime b) (dv : a∣b*k) : a∣k := by
  obtain ⟨u,v,e⟩:=bezout a b
  change Nat.gcd a b=1 at cop; rw [cop] at e
  obtain ⟨l,hl⟩:=dv
  have eqn : (b:Int)*(k:Int)=(a:Int)*(l:Int) := congrArg Int.ofNat hl
  apply natWitness ha (t:=u*(k:Int)+v*(l:Int))
  calc (k:Int)=((a:Int)*u+(b:Int)*v)*(k:Int) := by rw [←e]; exact (CoinArithmetic.one_mul _).symm
       _ = (a:Int)*(u*(k:Int))+((b:Int)*(k:Int))*v := CoinArithmetic.ring_eq [(a:Int),(b:Int),(k:Int),u,v] rfl
       _ = _ := by rw [eqn]; exact CoinArithmetic.ring_eq [(a:Int),(k:Int),(l:Int),u,v] rfl
private theorem residue (t : Int) (a : Nat) (ha : 0<a) :
    ∃ (y : Nat) (q : Int), y<a ∧ t=(a:Int)*q+(y:Int) := by
  cases t with
  | ofNat k => exact ⟨k%a,(quotient k a:Int),remLt k a ha,congrArg Int.ofNat (qr k a ha).symm⟩
  | negSucc k =>
    let r:=(k+1)%a; let q:=quotient (k+1) a
    have e : (Int.ofNat (k+1))=(a:Int)*(q:Int)+(r:Int) := congrArg Int.ofNat (qr (k+1) a ha).symm
    have hr : r<a := remLt (k+1) a ha
    cases Nat.decEq r 0 with
    | isTrue z =>
      refine ⟨0,-(q:Int),ha,?_⟩
      change -(Int.ofNat (k+1))=(a:Int)*(-(q:Int))+0
      rw [e,z]; exact CoinArithmetic.ring_eq [(a:Int),(q:Int)] rfl
    | isFalse nz =>
      obtain ⟨d,hd⟩:=Nat.le.dest hr
      have ea : r+(d+1)=a := (Nat.succ_add r d).symm.trans hd
      have sum : (r:Int)+Int.ofNat (d+1)=(a:Int) := congrArg Int.ofNat ea
      refine ⟨d+1,-((q:Int)+1),ea ▸ Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero nz),?_⟩
      change -(Int.ofNat (k+1))=(a:Int)*(-((q:Int)+1))+Int.ofNat (d+1)
      rw [e,←sum]; exact CoinArithmetic.ring_eq [(r:Int),(q:Int),Int.ofNat (d+1)] rfl
private theorem normalForm {a b : Nat} (ha : 0<a) (cop : a.Coprime b) (n : Nat) :
    ∃ (x : Int) (y : Nat), y<a ∧ (n:Int)=(a:Int)*x+(b:Int)*(y:Int) := by
  obtain ⟨u,v,e⟩:=bezout a b; change a.gcd b=1 at cop; rw [cop] at e
  obtain ⟨y,k,lt,split⟩:=residue (v*(n:Int)) a ha
  refine ⟨u*(n:Int)+(b:Int)*k,y,lt,?_⟩
  calc (n:Int)=((a:Int)*u+(b:Int)*v)*(n:Int) := by rw [←e]; exact (CoinArithmetic.one_mul _).symm
       _=(a:Int)*(u*(n:Int))+(b:Int)*(v*(n:Int)) := CoinArithmetic.ring_eq [(a:Int),(b:Int),u,v,(n:Int)] rfl
       _=_ := by rw [split]; exact CoinArithmetic.ring_eq [(a:Int),(b:Int),u,(n:Int),k,(y:Int)] rfl
private theorem dropNat (k n : Nat) : k+n-n=k := by
  exact CoinArithmetic.nadd_cancel n (CoinArithmetic.nsub_add (Nat.le_add_left _ _))
private theorem predecessorGap {a b : Nat} (ha : 1<a) (hb : 1<b) :
    ∃ k, a*b=(k+b)+a ∧ a*b-a-b=k := by
  obtain ⟨i,hi⟩:=Nat.le.dest ha; obtain ⟨j,hj⟩:=Nat.le.dest hb
  let k:=i+j+i*j
  have e : a*b=(k+b)+a := by
    rw [←hi,←hj]; unfold k
    simp only [-eq_self,nat_add_mul,Nat.mul_add,Nat.succ_mul,Nat.mul_succ,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl
  exact ⟨k,e,by rw [e,dropNat,dropNat]⟩
/-- The gap and all larger payments for two coprime denominations. -/
theorem sylvester {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) :
    ¬ Pay a b (a*b-a-b) ∧ ∀ n, a*b-a-b<n → Pay a b n := by
  have pa:=Nat.lt_trans Nat.zero_lt_one ha
  obtain ⟨k,eqn,gap⟩:=predecessorGap ha hb
  rw [gap]
  constructor
  · intro ⟨x,y,payment⟩
    have form : a*(x+1)+b*(y+1)=a*b := by
      rw [eqn,payment,Nat.mul_succ,Nat.mul_succ]
      simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl
    have d := dvd_of_dvd_add (a:=a) (b:=a*(x+1)) (c:=b*(y+1)) (form ▸ (show a∣a*b from ⟨b,rfl⟩)) ⟨x+1,rfl⟩
    obtain ⟨l,hl⟩:=cancelCoin pa cop d
    have large : a≤y+1 := by
      cases l with | zero => exact Nat.noConfusion hl | succ l => rw [hl,Nat.mul_succ]; exact Nat.le_add_left _ _
    have bound := Nat.mul_le_mul_left b large
    rw [Nat.mul_comm b a,←form] at bound
    exact (Nat.not_le_of_gt (Nat.lt_add_of_pos_left (Nat.mul_pos pa (Nat.succ_pos x)))) bound
  · intro n hn
    obtain ⟨x,y,hy,e⟩:=normalForm pa cop n
    cases x with
    | ofNat x => exact ⟨x,y,Int.ofNat.inj e⟩
    | negSucc x =>
      have debt : n+a*(x+1)=b*y := by
        apply Int.ofNat.inj
        change (n:Int)+(a:Int)*Int.ofNat (x+1)=(b:Int)*(y:Int)
        rw [e]
        change (a:Int)*(-Int.ofNat (x+1))+(b:Int)*(y:Int)+(a:Int)*Int.ofNat (x+1)=(b:Int)*(y:Int)
        exact CoinArithmetic.ring_eq [(a:Int),(b:Int),(y:Int),Int.ofNat (x+1)] rfl
      have debtLe : n+a≤b*y := by
        rw [←debt]; exact Nat.add_le_add_left (Nat.le_add_left a (a*x)) n
      have rest:=Nat.le_trans (Nat.add_le_add_right debtLe b) (show b*y+b≤a*b from
        (Nat.mul_comm b a) ▸ Nat.mul_le_mul_left b hy)
      rw [eqn] at rest
      have le : n≤k := CoinArithmetic.nadd_le_cancel (a+b) (by
        rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm b a] at rest; exact rest)
      exact False.elim ((Nat.not_le_of_gt hn) le)

end Frobenius

set_option autoImplicit false
set_option maxRecDepth 100000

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

end WordRecoveryBasis

namespace HeatRing
open WordRecoveryBasis

/-! ## Small tools -/

theorem iteTrue {α : Type} {p : Prop} [d : Decidable p] (h : p) (a b : α) : (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem iteFalse {α : Type} {p : Prop} [d : Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := by
  cases d with
  | isTrue t => exact absurd t h
  | isFalse _ => rfl

theorem addRightCancel {a b : Nat} : (c : Nat) → a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => addRightCancel c (Nat.succ.inj h)

theorem leSub {m o c : Nat} (h : m + o ≤ c) : m ≤ c - o := by
  have k := Nat.sub_le_sub_right h o
  rw [subTail] at k
  exact k

/-! ## Remainders of sums -/

theorem addModFuel {m : Nat} (hm : 0 < m) (z : Nat) :
    (n x : Nat) → x ≤ n → (x % m + z) % m = (x + z) % m
  | 0, x, h => by
    have x0 : x = 0 := Nat.le_antisymm h (Nat.zero_le x)
    rw [x0, modSmall hm]
  | n + 1, x, h => by
    cases Nat.lt_or_ge x m with
    | inl lt => rw [modSmall lt]
    | inr ge =>
      have small : x - m ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hm ge) hm) h)
      have ih := addModFuel hm z n (x - m) small
      have e : (x - m) + z + m = x + z := by
        rw [Nat.add_assoc, Nat.add_comm z m, ← Nat.add_assoc, putBack ge]
      rw [dropChunk hm ge, ih, ← e, period _ _ hm]

theorem addModL {m : Nat} (hm : 0 < m) (x z : Nat) : (x % m + z) % m = (x + z) % m :=
  addModFuel hm z x x (Nat.le_refl x)

theorem addModR {m : Nat} (hm : 0 < m) (x z : Nat) : (x + z % m) % m = (x + z) % m := by
  rw [Nat.add_comm x (z % m), addModL hm, Nat.add_comm]

theorem wrapAssoc {m : Nat} (hm : 0 < m) (x y z : Nat) :
    ((x + y) % m + z) % m = (x + (y + z) % m) % m := by
  rw [addModL hm, addModR hm, Nat.add_assoc]

theorem wrapCancel {m x y z : Nat} (hm : 0 < m) (hx : x < m) (hy : y < m) (hz : z ≤ m)
    (h : (x + z) % m = (y + z) % m) : x = y := by
  have k : ∀ w, w < m → ((w + z) % m + (m - z)) % m = w := by
    intro w hw
    rw [addModL hm, Nat.add_assoc, Nat.add_comm z (m - z), putBack hz, period _ _ hm, modSmall hw]
  have a := k x hx
  rw [h, k y hy] at a
  exact a.symm

theorem wrapSubExact {M a b : Nat} (hM : 0 < M) (hab : b ≤ a) (ha : a < M) : (M - b + a) % M = a - b := by
  have hb : b ≤ M := Nat.le_trans hab (Nat.le_of_lt ha)
  have x : (a - b) + (M - b + b) = M - b + ((a - b) + b) := by
    rw [Nat.add_comm (a - b) (M - b + b), Nat.add_assoc, Nat.add_comm b (a - b)]
  rw [putBack hb, putBack hab] at x
  rw [← x, period _ _ hM]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

/-! ## Carriers: anything that can be added up -/

class Tally (α : Type) where
  zero : α
  add : α → α → α
  assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  cancel : ∀ a b c : α, add a c = add b c → a = b

instance natTally : Tally Nat where
  zero := 0
  add := Nat.add
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  zero_add := Nat.zero_add
  cancel := fun _ _ c h => addRightCancel c h

/-- A machine word type: `size` values, read as the whole numbers `0 … size - 1`; sums and
differences wrap around. -/
class Machine (W : Type) where
  size : Nat
  toNat : W → Nat
  toNat_lt : ∀ a : W, toNat a < size
  toNat_inj : ∀ a b : W, toNat a = toNat b → a = b
  add : W → W → W
  sub : W → W → W
  toNat_add : ∀ a b : W, toNat (add a b) = (toNat a + toNat b) % size
  toNat_sub : ∀ a b : W, toNat (sub a b) = (size - toNat b + toNat a) % size
  zero : W
  one : W
  toNat_zero : toNat zero = 0
  toNat_one : toNat one = 1
  lt : W → W → Prop
  decLt : ∀ a b : W, Decidable (lt a b)
  lt_iff : ∀ a b : W, lt a b ↔ toNat a < toNat b

instance {W : Type} [Machine W] (a b : W) : Decidable (Machine.lt a b) := Machine.decLt a b

theorem Machine.size_pos (W : Type) [Machine W] : 0 < Machine.size W :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Machine.toNat_lt (Machine.zero : W))

/-- Words with wrapping addition can be added up like whole numbers. -/
instance machineTally {W : Type} [Machine W] : Tally W where
  zero := Machine.zero
  add := Machine.add
  assoc := fun a b c => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_add, Machine.toNat_add, Machine.toNat_add]
    exact wrapAssoc (Machine.size_pos W) _ _ _)
  comm := fun a b => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_add, Nat.add_comm])
  zero_add := fun a => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_zero, Nat.zero_add]
    exact modSmall (Machine.toNat_lt a))
  cancel := fun a b c h => Machine.toNat_inj _ _ (by
    have k := congrArg Machine.toNat h
    rw [Machine.toNat_add, Machine.toNat_add] at k
    exact wrapCancel (Machine.size_pos W) (Machine.toNat_lt a) (Machine.toNat_lt b)
      (Nat.le_of_lt (Machine.toNat_lt c)) k)

theorem subAddW {W : Type} [Machine W] (x y : W) : Machine.add (Machine.sub x y) y = x := by
  apply Machine.toNat_inj
  have hy : Machine.toNat y ≤ Machine.size W := Nat.le_of_lt (Machine.toNat_lt y)
  rw [Machine.toNat_add, Machine.toNat_sub, addModL (Machine.size_pos W), Nat.add_assoc,
    Nat.add_comm (Machine.toNat x) (Machine.toNat y), ← Nat.add_assoc, putBack hy, Nat.add_comm,
    period _ _ (Machine.size_pos W), modSmall (Machine.toNat_lt x)]

instance : Machine UInt64 where
  size := 18446744073709551616
  toNat := UInt64.toNat
  toNat_lt := UInt64.toNat_lt
  toNat_inj := fun _ _ h => UInt64.toNat_inj.mp h
  add := fun a b => a + b
  sub := fun a b => a - b
  toNat_add := fun _ _ => rfl
  toNat_sub := fun _ _ => rfl
  zero := 0
  one := 1
  toNat_zero := rfl
  toNat_one := rfl
  lt := fun a b => a < b
  decLt := fun a b => inferInstanceAs (Decidable (a < b))
  lt_iff := fun _ _ => Iff.rfl

end HeatRing

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- A nonnegative scale with a unit, decidable strict comparison and subtraction
    that puts the amount back whenever the stock covers it. -/
class Scale (R : Type) [Tally R] where
  unit : R
  minus : R → R → R
  lt : R → R → Prop
  test : ∀ a b : R, Decidable (lt a b)
  floor : ∀ a : R, ¬ lt a Tally.zero
  restore : ∀ a p : R, (¬ lt a p) → Tally.add (minus a p) p = a

instance scaleNat : Scale Nat where
  unit := 1
  minus := Nat.sub
  lt := fun a b => a < b
  test := fun a b => inferInstanceAs (Decidable (a < b))
  floor := fun a => Nat.not_lt_of_ge (Nat.zero_le a)
  restore := fun _ _ h => putBack (Nat.le_of_not_lt h)

instance scaleW {W : Type} [Machine W] : Scale W where
  unit := Machine.one
  minus := Machine.sub
  lt := Machine.lt
  test := Machine.decLt
  floor := fun a h => by
    have d := (Machine.lt_iff a Machine.zero).mp h
    rw [Machine.toNat_zero] at d
    exact Nat.not_lt_of_ge (Nat.zero_le _) d
  restore := fun a p _ => subAddW a p

variable {R : Type} [Tally R] [Scale R]

instance (a b : R) : Decidable (Scale.lt a b) := Scale.test a b

/-- Commands 0 and 1 choose the dispensers. Other integral codes wait. -/
def pick (a b u : R) : R :=
  if Scale.lt u Scale.unit then a else if Scale.lt Scale.unit u then Tally.zero else b

/-- Reject an overfilled destination before subtracting its level from the cap. -/
def pulse (s d c q : R) : R :=
  if Scale.lt s q then Tally.zero else
  if Scale.lt c d then Tally.zero else
  if Scale.lt (Scale.minus c d) q then Tally.zero else q

def move (s d p : R) : R × R := (Scale.minus s p, Tally.add d p)

def step (a b c u : R) (z : R × R) : R × R :=
  move z.1 z.2 (pulse z.1 z.2 c (pick a b u))

def run (a b c : R) (z : R × R) (u : Nat → R) : Nat → R × R
  | 0 => z
  | k+1 => step a b c (u k) (run a b c z u k)

def schedule (x y t : R) : R :=
  if Scale.lt t x then Tally.zero else
  if Scale.lt (Scale.minus t x) y then Scale.unit else Tally.add Scale.unit Scale.unit

theorem backed (s d c q : R) : ¬ Scale.lt s (pulse s d c q) := by
  unfold pulse
  by_cases h : Scale.lt s q
  · rw [iteTrue h]
    exact Scale.floor s
  rw [iteFalse h]
  by_cases v : Scale.lt c d
  · rw [iteTrue v]
    exact Scale.floor s
  rw [iteFalse v]
  by_cases m : Scale.lt (Scale.minus c d) q
  · rw [iteTrue m]
    exact Scale.floor s
  rw [iteFalse m]
  exact h

theorem balance_of_backing (s d p : R) (h : ¬ Scale.lt s p) :
    Tally.add (move s d p).1 (move s d p).2 = Tally.add s d := by
  change Tally.add (Scale.minus s p) (Tally.add d p) = _
  rw [Tally.comm d p, ← Tally.assoc, Scale.restore s p h]

theorem balance_step (a b c u : R) (z : R × R) :
    Tally.add (step a b c u z).1 (step a b c u z).2 = Tally.add z.1 z.2 :=
  balance_of_backing _ _ _ (backed z.1 z.2 c (pick a b u))

/-- The same rule conserves the total for every initial pair and input stream. -/
theorem conservation (a b c : R) (z : R × R) (u : Nat → R) (k : Nat) :
    Tally.add (run a b c z u k).1 (run a b c z u k).2 = Tally.add z.1 z.2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (balance_step a b c (u k) (run a b c z u k)).trans ih

theorem consume (a b c : R) (z : R × R) (u v : Nat → R) (h : ∀ i, u (i+1) = v i) (k : Nat) :
    run a b c z u (k+1) = run a b c (step a b c (u 0) z) v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step a b c (u (k+1)) (run a b c z u (k+1)) =
      step a b c (v k) (run a b c (step a b c (u 0) z) v k)
    rw [h k, ih]

theorem initial_segment (a b c : R) (z : R × R) (u v : Nat → R) (k : Nat)
    (h : ∀ i, i < k → u i = v i) :
    run a b c z u k = run a b c z v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    change step a b c (u k) (run a b c z u k) = step a b c (v k) (run a b c z v k)
    rw [h k (Nat.lt_succ_self k), prev]

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- Overfilled initial vessels may keep what they held, but may receive no more. -/
def high (d c : Nat) : Nat := if c < d then d else c

def Fits (s d c m : Nat) : Prop := m ≤ s ∧ m ≤ c - d

def Law (s d c m : Nat) : Prop :=
  (s - m) + (d + m) = s + d ∧ d + m ≤ high d c

theorem sub_empty {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  have e : b - b = 0 := by
    have k := subTail 0 b
    rw [Nat.zero_add] at k
    exact k
  exact Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right h b) (Nat.le_of_eq e)) (Nat.zero_le _)

theorem high_both (d c : Nat) : d ≤ high d c ∧ c ≤ high d c := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h]
    exact ⟨Nat.le_refl _,Nat.le_of_lt h⟩
  rw [iteFalse h]
  exact ⟨Nat.le_of_not_lt h,Nat.le_refl _⟩

theorem high_below {d c T : Nat} (l : d ≤ T) (r : c ≤ T) : high d c ≤ T := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h]
    exact l
  rw [iteFalse h]
  exact r

theorem room_iff {d c m : Nat} : m ≤ c-d ↔ d+m ≤ high d c := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h, sub_empty (Nat.le_of_lt h)]
    constructor
    · intro fit
      rw [Nat.le_antisymm fit (Nat.zero_le m)]
      exact Nat.le_refl _
    · intro fit
      have t := leSub (show m+d ≤ d by rw [Nat.add_comm]; exact fit)
      rw [sub_empty (Nat.le_refl d)] at t
      exact t
  rw [iteFalse h]
  constructor
  · intro fit
    rw [Nat.add_comm d]
    exact Nat.le_trans (Nat.add_le_add_right fit d)
      (Nat.le_of_eq (putBack (Nat.le_of_not_lt h)))
  · intro fit
    rw [Nat.add_comm d] at fit
    exact leSub fit

/-- The two guards are precisely conservation and the receiving bound. -/
theorem law_iff (s d c m : Nat) : Law s d c m ↔ Fits s d c m := by
  constructor
  · intro h
    have e := h.1
    rw [Nat.add_comm d m, ← Nat.add_assoc] at e
    have t := addRightCancel d e
    exact ⟨Nat.le_trans (Nat.le_add_left m (s-m)) (Nat.le_of_eq t), room_iff.mpr h.2⟩
  · intro h
    exact ⟨balance_of_backing (R:=Nat) s d m (Nat.not_lt_of_ge h.1), room_iff.mp h.2⟩

theorem supply (s d c q : Nat) : Fits s d c (pulse s d c q) := by
  refine ⟨Nat.le_of_not_lt (backed s d c q),?_⟩
  change (if s < q then 0 else if c < d then 0 else if c-d < q then 0 else q) ≤ c-d
  by_cases a : s < q
  · rw [iteTrue a]
    exact Nat.zero_le _
  rw [iteFalse a]
  by_cases b : c < d
  · rw [iteTrue b]
    exact Nat.zero_le _
  rw [iteFalse b]
  by_cases e : c-d < q
  · rw [iteTrue e]
    exact Nat.zero_le _
  rw [iteFalse e]
  exact Nat.le_of_not_lt e

theorem actual_law (s d c q : Nat) : Law s d c (pulse s d c q) :=
  (law_iff s d c _).mpr (supply s d c q)

theorem on_request {s d c q : Nat} (h : Fits s d c q) : pulse s d c q=q := by
  change (if s < q then 0 else if c < d then 0 else if c-d < q then 0 else q) = q
  rw [iteFalse (Nat.not_lt_of_ge h.1)]
  by_cases e : c < d
  · rw [iteTrue e]
    have t := h.2
    rw [sub_empty (Nat.le_of_lt e)] at t
    exact Nat.le_antisymm (Nat.zero_le q) t
  rw [iteFalse e, iteFalse (Nat.not_lt_of_ge h.2)]

theorem add_dose {s d c m p : Nat} (l : Fits s d c m) (r : Fits (s-m) (d+m) c p) :
    Fits s d c (m+p) := by
  constructor
  · rw [Nat.add_comm m]
    exact Nat.le_trans (Nat.add_le_add_right r.1 m) (Nat.le_of_eq (putBack l.1))
  · apply room_iff.mpr
    rw [← Nat.add_assoc]
    exact Nat.le_trans (room_iff.mp r.2) (high_below (room_iff.mp l.2) (high_both d c).2)

theorem split_dose {s d c m p : Nat} (h : Fits s d c (m+p)) :
    Fits s d c m ∧ Fits (s-m) (d+m) c p := by
  have f : Fits s d c m :=
    ⟨Nat.le_trans (Nat.le_add_right m p) h.1,Nat.le_trans (Nat.le_add_right m p) h.2⟩
  refine ⟨f, leSub (show p+m ≤ s by rw [Nat.add_comm]; exact h.1), room_iff.mpr ?_⟩
  have z := room_iff.mp h.2
  rw [← Nat.add_assoc] at z
  exact Nat.le_trans z (high_below (Nat.le_trans (Nat.le_add_right d m)
    (high_both (d+m) c).1) (high_both (d+m) c).2)

theorem two_draws {s d c m p : Nat} (f : Fits s d c (m+p)) :
    s-m-p=s-(m+p) := by
  have r := split_dose f
  have e : (s-m-p)+(m+p)=s := by
    rw [Nat.add_comm m, ← Nat.add_assoc, putBack r.2.1, putBack r.1.1]
  exact (subTail (s-m-p) (m+p)).symm.trans (congrArg (fun x => x-(m+p)) e)

theorem zero_dose (s d c : Nat) : Fits s d c 0 := ⟨Nat.zero_le _,Nat.zero_le _⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

def readPair (z : W × W) : Nat × Nat :=
  (Machine.toNat z.1, Machine.toNat z.2)

def Exact (s d p : W) : Prop :=
  readPair (move s d p) = move (Machine.toNat s) (Machine.toNat d) (Machine.toNat p)

def limit (W : Type) [Machine W] : Nat := Machine.size W - 1

theorem upper (w : W) : Machine.toNat w ≤ limit W := leSub (Machine.toNat_lt w)

theorem limit_below (W : Type) [Machine W] : limit W < Machine.size W :=
  Nat.le_of_eq (putBack (show 1 ≤ Machine.size W from Machine.size_pos W))

theorem exact_remainder (s p : W) :
    Machine.toNat (Machine.sub s p) = Machine.toNat s - Machine.toNat p ↔
      Machine.toNat p ≤ Machine.toNat s := by
  rw [Machine.toNat_sub]
  constructor
  · intro h
    by_cases small : Machine.toNat s < Machine.toNat p
    · have hp := Machine.toNat_lt p
      have restore := putBack (Nat.le_of_lt hp)
      have lo : Machine.size W - Machine.toNat p + Machine.toNat s < Machine.size W :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) (Nat.le_of_eq restore)
      rw [modSmall lo, sub_empty (Nat.le_of_lt small)] at h
      have vanish : Machine.size W - Machine.toNat p = 0 :=
        Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ (Machine.toNat s)) (Nat.le_of_eq h))
          (Nat.zero_le _)
      rw [vanish,Nat.zero_add] at restore
      exact False.elim ((Nat.not_le_of_lt hp) (Nat.le_of_eq restore.symm))
    exact Nat.le_of_not_lt small
  · intro h
    exact wrapSubExact (Machine.size_pos W) h (Machine.toNat_lt s)

theorem exact_inflow (d p : W) :
    Machine.toNat (Machine.add d p) = Machine.toNat d + Machine.toNat p ↔
      Machine.toNat d + Machine.toNat p < Machine.size W := by
  constructor
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (Machine.toNat_lt _)
  · intro h
    exact (Machine.toNat_add d p).trans (modSmall h)

theorem exact_iff_bounds (s d p : W) :
    Exact s d p ↔ Machine.toNat p ≤ Machine.toNat s ∧
      Machine.toNat d + Machine.toNat p < Machine.size W := by
  constructor
  · intro h
    exact ⟨(exact_remainder s p).mp (congrArg Prod.fst h),
      (exact_inflow d p).mp (congrArg Prod.snd h)⟩
  · intro h
    change (Machine.toNat (Machine.sub s p), Machine.toNat (Machine.add d p)) =
      (Machine.toNat s - Machine.toNat p, Machine.toNat d + Machine.toNat p)
    rw [(exact_remainder s p).mpr h.1, (exact_inflow d p).mpr h.2]

/-- At every representable capacity the physical law is equivalent to exact
    execution together with respect for that capacity on the machine. -/
theorem law_execution (s d p : W) (c : Nat) (hc : c < Machine.size W) :
    Law (Machine.toNat s) (Machine.toNat d) c (Machine.toNat p) ↔
      (Exact s d p ∧ Machine.toNat (move s d p).2 ≤ high (Machine.toNat d) c) := by
  constructor
  · intro h
    have cap : high (Machine.toNat d) c ≤ limit W :=
      high_below (upper d) (leSub hc)
    have z := (exact_iff_bounds s d p).mpr
      ⟨((law_iff _ _ _ _).mp h).1, Nat.lt_of_le_of_lt (Nat.le_trans h.2 cap) (limit_below W)⟩
    exact ⟨z,Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd z)) h.2⟩
  · intro h
    apply (law_iff _ _ _ _).mpr
    exact ⟨((exact_iff_bounds s d p).mp h.1).1,
      room_iff.mpr (Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd h.1).symm) h.2)⟩

/-- At maximal capacity the entire physical law equals exact execution,
    even for an arbitrary proposed transfer with no guards. -/
theorem law_at_limit (s d p : W) :
    Law (Machine.toNat s) (Machine.toNat d) (limit W) (Machine.toNat p) ↔ Exact s d p := by
  have t := law_execution s d p (limit W) (limit_below W)
  exact ⟨fun h => (t.mp h).1, fun h => t.mpr
    ⟨h,Nat.le_trans (upper _) (high_both _ _).2⟩⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

theorem selected (x y v w : W) {X Y V K : Nat}
    (hx : Machine.toNat x=X) (hy : Machine.toNat y=Y)
    (hv : X < Y → Machine.toNat v=V) (hw : ¬ X < Y → Machine.toNat w=K) :
    Machine.toNat (if Machine.lt x y then v else w) = if X<Y then V else K := by
  have link := Machine.lt_iff x y
  rw [hx,hy] at link
  by_cases h : X < Y
  · rw [iteTrue h,iteTrue (link.mpr h)]
    exact hv h
  rw [iteFalse h, iteFalse (fun t => h (link.mp t))]
  exact hw h

theorem pick_read (a b u : W) :
    Machine.toNat (pick a b u)=pick (Machine.toNat a) (Machine.toNat b) (Machine.toNat u) := by
  change Machine.toNat (if Machine.lt u Machine.one then a else
    if Machine.lt Machine.one u then Machine.zero else b) =
    if Machine.toNat u < 1 then Machine.toNat a else
    if 1 < Machine.toNat u then 0 else Machine.toNat b
  apply selected _ _ _ _ rfl Machine.toNat_one (fun _ => rfl)
  intro _
  exact selected _ _ _ _ Machine.toNat_one rfl (fun _ => Machine.toNat_zero) (fun _ => rfl)

/-- The receiver test happens before reading its remaining room.
    This is essential when the initial level already exceeds the cap. -/
theorem pulse_read (s d c q : W) :
    Machine.toNat (pulse s d c q)=
      pulse (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) (Machine.toNat q) := by
  change Machine.toNat (if Machine.lt s q then Machine.zero else
    if Machine.lt c d then Machine.zero else
    if Machine.lt (Machine.sub c d) q then Machine.zero else q) =
    if Machine.toNat s < Machine.toNat q then 0 else
    if Machine.toNat c < Machine.toNat d then 0 else
    if Machine.toNat c - Machine.toNat d < Machine.toNat q then 0 else Machine.toNat q
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro _
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro h
  exact selected _ _ _ _ ((exact_remainder c d).mpr (Nat.le_of_not_lt h)) rfl
    (fun _ => Machine.toNat_zero) (fun _ => rfl)

theorem schedule_read (x y t : W) (large : 2 < Machine.size W) :
    Machine.toNat (schedule x y t)=schedule (Machine.toNat x) (Machine.toNat y) (Machine.toNat t) := by
  change Machine.toNat (if Machine.lt t x then Machine.zero else
    if Machine.lt (Machine.sub t x) y then Machine.one else Machine.add Machine.one Machine.one) =
    if Machine.toNat t < Machine.toNat x then 0 else
    if Machine.toNat t - Machine.toNat x < Machine.toNat y then 1 else 2
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro h
  apply selected _ _ _ _ ((exact_remainder t x).mpr (Nat.le_of_not_lt h)) rfl
    (fun _ => Machine.toNat_one)
  intro _
  rw [Machine.toNat_add, Machine.toNat_one]
  exact modSmall large

theorem step_truth (a b c u : W) (z : W × W) :
    readPair (step a b c u z) =
      step (Machine.toNat a) (Machine.toNat b) (Machine.toNat c) (Machine.toNat u) (readPair z) := by
  let p := pulse z.1 z.2 c (pick a b u)
  have read : Machine.toNat p =
      pulse (Machine.toNat z.1) (Machine.toNat z.2) (Machine.toNat c)
        (pick (Machine.toNat a) (Machine.toNat b) (Machine.toNat u)) := by
    unfold p
    rw [pulse_read,pick_read]
  have physical : Law (Machine.toNat z.1) (Machine.toNat z.2) (Machine.toNat c)
      (Machine.toNat p) := by
    rw [read]
    exact actual_law _ _ _ _
  have ok := ((law_execution z.1 z.2 p _ (Machine.toNat_lt c)).mp physical).1
  exact Eq.trans ok (congrArg (move (Machine.toNat z.1) (Machine.toNat z.2)) read)

def readCommands (u : Nat → W) (i : Nat) : Nat := Machine.toNat (u i)

/-- The physical bound at each actual step proves exact simulation for
    every representable state and input stream, at every natural time. -/
theorem run_truth (a b c : W) (z : W × W) (u : Nat → W) (k : Nat) :
    readPair (run a b c z u k) =
      run (Machine.toNat a) (Machine.toNat b) (Machine.toNat c) (readPair z) (readCommands u) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (step_truth a b c (u k) (run a b c z u k)).trans
      (congrArg (step (Machine.toNat a) (Machine.toNat b) (Machine.toNat c) (Machine.toNat (u k))) ih)

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

def ByTime (a b m k : Nat) : Prop :=
  ∃ x y : Nat, m=a*x+b*y ∧ x+y ≤ k

def Paid (a b s d c m k : Nat) : Prop :=
  ∃ u : Nat → Nat, (run a b c (s,d) u k).2 = d+m

def PaidWord {W : Type} [Machine W] (a b s d c : W) (m k : Nat) : Prop :=
  ∃ u : Nat → W, Machine.toNat (run a b c (s,d) u k).2 = Machine.toNat d+m

theorem dose_or_zero (s d c q : Nat) :
    pulse s d c q = 0 ∨ pulse s d c q = q := by
  let value := pulse s d c q
  have eqn : value = if s < q then 0 else if c < d then 0 else if c-d < q then 0 else q := rfl
  by_cases a : s < q
  · exact Or.inl (eqn.trans (iteTrue a _ _))
  rw [iteFalse a] at eqn
  by_cases b : c < d
  · exact Or.inl (eqn.trans (iteTrue b _ _))
  rw [iteFalse b] at eqn
  by_cases e : c-d < q
  · exact Or.inl (eqn.trans (iteTrue e _ _))
  exact Or.inr (eqn.trans (iteFalse e _ _))

theorem choices (a b c s d u : Nat) :
    let p := pulse s d c (pick a b u)
    p=0 ∨ p=a ∨ p=b := by
  cases dose_or_zero s d c (pick a b u) with
  | inl halt => exact Or.inl halt
  | inr e =>
    have pick_eq : pick a b u = if u<1 then a else if 1<u then 0 else b := rfl
    by_cases h : u < 1
    · exact Or.inr (Or.inl (e.trans (pick_eq.trans (iteTrue h _ _))))
    rw [iteFalse h] at pick_eq
    by_cases z : 1 < u
    · exact Or.inl (e.trans (pick_eq.trans (iteTrue z _ _)))
    exact Or.inr (Or.inr (e.trans (pick_eq.trans (iteFalse z _ _))))

theorem advance_count {a b k m p : Nat} (h : ByTime a b m k) (v : p=0 ∨ p=a ∨ p=b) :
    ByTime a b (m+p) (k+1) := by
  obtain ⟨x,y,rep,time⟩ := h
  cases v with
  | inl h0 =>
    rw [h0]
    exact ⟨x,y,rep,Nat.le_trans time (Nat.le_succ k)⟩
  | inr hq =>
    cases hq with
    | inl ha =>
      refine ⟨x+1,y,?_,?_⟩
      · rw [rep,ha,Nat.mul_succ,Nat.add_assoc,Nat.add_comm (b*y),← Nat.add_assoc]
      · rw [Nat.add_comm (x+1), ← Nat.add_assoc,Nat.add_comm y x]
        exact Nat.succ_le_succ time
    | inr hb =>
      refine ⟨x,y+1,?_,Nat.succ_le_succ time⟩
      rw [rep,hb,Nat.mul_succ,Nat.add_assoc]

/-- Every actual trace comes with a payment by the same two doses. -/
theorem accounting (a b s d c : Nat) (u : Nat → Nat) (k : Nat) :
    ∃ m : Nat, Fits s d c m ∧ ByTime a b m k ∧ run a b c (s,d) u k = move s d m := by
  induction k with
  | zero => exact ⟨0,zero_dose s d c,⟨0,0,rfl,Nat.le_refl _⟩,rfl⟩
  | succ k ih =>
    obtain ⟨m,fit,r,e⟩ := ih
    let p := pulse (s-m) (d+m) c (pick a b (u k))
    have cap : Fits s d c (m+p) := add_dose fit (supply _ _ _ _)
    refine ⟨m+p,cap,advance_count r (choices a b c (s-m) (d+m) (u k)),?_⟩
    change step a b c (u k) (run a b c (s,d) u k) = _
    rw [e]
    change (s-m-p,d+m+p) = (s-(m+p),d+(m+p))
    rw [two_draws cap,Nat.add_assoc]

def Bounds (s d c : Nat) (z : Nat × Nat) : Prop :=
  z.1+z.2=s+d ∧ z.1≤s ∧ d≤z.2 ∧ z.2≤high d c

theorem bounded (a b s d c : Nat) (u : Nat → Nat) (k : Nat) :
    Bounds s d c (run a b c (s,d) u k) := by
  obtain ⟨m,h,_,v⟩ := accounting a b s d c u k
  rw [v]
  have ok := (law_iff s d c m).mpr h
  exact ⟨ok.1,Nat.sub_le s m,Nat.le_add_right d m,ok.2⟩

theorem machine_bounds {W : Type} [Machine W] (a b s d c : W) (u : Nat → W) (k : Nat) :
    Bounds (Machine.toNat s) (Machine.toNat d) (Machine.toNat c)
      (readPair (run a b c (s,d) u k)) := by
  rw [run_truth]
  exact bounded _ _ _ _ _ _ _

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

theorem next_a (x y i : Nat) :
    schedule (x+1) y (i+1) = schedule x y i := by
  change (if i+1 < x+1 then 0 else if i+1-(x+1) < y then 1 else 2) =
    (if i < x then 0 else if i-x < y then 1 else 2 : Nat)
  by_cases h : i < x
  · rw [iteTrue (Nat.succ_lt_succ h), iteTrue h]
  rw [iteFalse (fun e => h (Nat.lt_of_succ_lt_succ e)),iteFalse h,Nat.succ_sub_succ_eq_sub]

theorem next_b (y i : Nat) : schedule 0 (y+1) (i+1) = schedule 0 y i := by
  change (if i+1 < 0 then 0 else if i+1 < y+1 then 1 else 2) =
    (if i < 0 then 0 else if i < y then 1 else 2 : Nat)
  rw [iteFalse (Nat.not_lt_of_ge (Nat.zero_le (i+1))),
      iteFalse (Nat.not_lt_of_ge (Nat.zero_le i))]
  by_cases h : i < y
  · rw [iteTrue (Nat.succ_lt_succ h),iteTrue h]
  rw [iteFalse (fun e => h (Nat.lt_of_succ_lt_succ e)),iteFalse h]

theorem no_orders (i : Nat) : schedule 0 0 i = 2 := by
  change (if i < 0 then 0 else if i < 0 then 1 else 2 : Nat) = 2
  rw [iteFalse (Nat.not_lt_of_ge (Nat.zero_le i)),
      iteFalse (Nat.not_lt_of_ge (Nat.zero_le i))]

theorem first_a (x y : Nat) : schedule (x+1) y 0 = 0 := by
  change (if 0 < x+1 then 0 else if 0-(x+1) < y then 1 else 2 : Nat) = 0
  rw [iteTrue (Nat.succ_pos x)]

theorem first_b (y : Nat) : schedule 0 (y+1) 0 = 1 := by
  change (if 0 < 0 then 0 else if 0 < y+1 then 1 else 2 : Nat) = 1
  rw [iteFalse (Nat.not_lt_of_ge (Nat.le_refl 0)), iteTrue (Nat.succ_pos y)]

theorem prefix_action {a b s d c m p k : Nat} {u v : Nat → Nat}
    (tail : ∀ i, u (i+1)=v i) (headq : pick a b (u 0)=m) (f : Fits s d c (m+p))
    (rest : run a b c (s-m,d+m) v k = move (s-m) (d+m) p) :
    run a b c (s,d) u (k+1) = move s d (m+p) := by
  have one : step a b c (u 0) (s,d)=move s d m := by
    change move s d (pulse s d c (pick a b (u 0)))=move s d m
    rw [headq,on_request (split_dose f).1]
  rw [consume a b c (s,d) u v tail k,one]
  refine Eq.trans rest ?_
  change (s-m-p,d+m+p)=(s-(m+p),d+(m+p))
  rw [two_draws f,Nat.add_assoc]

/-- First x commands of the first type, then y of the second, then wait. -/
theorem fill (a b s d c x y k : Nat) (time : x+y≤k) (fit : Fits s d c (a*x+b*y)) :
    run a b c (s,d) (schedule x y) k = move s d (a*x+b*y) := by
  induction k generalizing s d x y with
  | zero =>
    have ex := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right x y) time) (Nat.zero_le _)
    have ey := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left y x) time) (Nat.zero_le _)
    rw [ex,ey]
    rfl
  | succ k ih =>
    cases x with
    | succ x =>
      have e : a*(x+1)+b*y = a+(a*x+b*y) := by
        rw [Nat.mul_succ,Nat.add_comm (a*x) a,Nat.add_assoc]
      rw [e] at fit ⊢
      rw [Nat.add_comm (x+1), ← Nat.add_assoc, Nat.add_comm y x] at time
      refine prefix_action (next_a x y) ?_ fit
        (ih _ _ x y (Nat.le_of_succ_le_succ time) (split_dose fit).2)
      rw [first_a]
      rfl
    | zero =>
      cases y with
      | succ y =>
        have e : a*0+b*(y+1)=b+(a*0+b*y) := by
          rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm (a*0+b*y) b]
        rw [e] at fit ⊢
        refine prefix_action (next_b y) ?_ fit
          (ih _ _ 0 y (Nat.le_of_succ_le_succ time) (split_dose fit).2)
        rw [first_b]
        rfl
      | zero =>
        refine prefix_action (u:=schedule 0 0) (v:=schedule 0 0) (m:=0) (p:=0)
          (fun i => (no_orders (i+1)).trans (no_orders i).symm) ?_ fit
          (ih _ _ 0 0 (Nat.zero_le _) fit)
        rw [no_orders]
        rfl

theorem reached_iff (a b s d c m k : Nat) :
    Paid a b s d c m k ↔ Fits s d c m ∧ ByTime a b m k := by
  constructor
  · intro h
    obtain ⟨u,h⟩ := h
    obtain ⟨p,hp,rep,e⟩ := accounting a b s d c u k
    rw [e] at h
    change d+p=d+m at h
    rw [Nat.add_comm d p, Nat.add_comm d m] at h
    rw [← addRightCancel d h]
    exact ⟨hp,rep⟩
  · intro h
    obtain ⟨fit,x,y,r,t⟩ := h
    rw [r] at fit ⊢
    exact ⟨schedule x y,congrArg Prod.snd (fill a b s d c x y k t fit)⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- A zero dose never needs a command. This deals even with games whose
    displayed number of nominal doses exceeds the whole register range. -/
theorem trim_one (a x : Nat) : ∃ t, t≤x ∧ t≤a*x ∧ a*t=a*x := by
  cases a with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨0,Nat.zero_le _,Nat.zero_le _,rfl⟩
  | succ a => exact ⟨x,Nat.le_refl x,Nat.le_mul_of_pos_left x (Nat.succ_pos a),rfl⟩

theorem trim_counts {a b m k : Nat} (h : ByTime a b m k) :
    ∃ x y, m=a*x+b*y ∧ x+y≤k ∧ x+y≤m := by
  obtain ⟨x,y,r,t⟩ := h
  obtain ⟨u,hx,ax,eu⟩ := trim_one a x
  obtain ⟨v,hy,by',ev⟩ := trim_one b y
  refine ⟨u,v,?_,Nat.le_trans (Nat.add_le_add hx hy) t,?_⟩
  · rw [eu,ev,r]
  · rw [r]
    exact Nat.add_le_add ax by'

theorem idle_after {x y i : Nat} (h : x+y≤i) : schedule x y i=2 := by
  have hx := Nat.le_trans (Nat.le_add_right x y) h
  have hy : y≤i-x := leSub (show y+x≤i by rw [Nat.add_comm]; exact h)
  change (if i<x then 0 else if i-x<y then 1 else 2 : Nat)=2
  rw [iteFalse (Nat.not_lt_of_ge hx), iteFalse (Nat.not_lt_of_ge hy)]

variable {W : Type} [Machine W]

def Encodes (pack : Nat → W) : Prop :=
  ∀ n : Nat, n < Machine.size W → Machine.toNat (pack n) = n

/-- This is the external clock fed to the scheduling kernel, not a wrapping counter. -/
def stamp (W : Type) [Machine W] (i : Nat) : Nat :=
  if i < Machine.size W then i else limit W

def orders (pack : Nat → W) (x y i : Nat) : W :=
  schedule (pack x) (pack y) (pack (stamp W i))

theorem stamp_lt (W : Type) [Machine W] (i : Nat) : stamp W i < Machine.size W := by
  unfold stamp
  by_cases h : i < Machine.size W
  · rw [iteTrue h]
    exact h
  rw [iteFalse h]
  exact limit_below W

theorem stamp_schedule {x y : Nat} (W : Type) [Machine W] (h : x+y≤limit W) (i : Nat) :
    schedule x y (stamp W i) = schedule x y i := by
  unfold stamp
  by_cases low : i < Machine.size W
  · rw [iteTrue low]
  rw [iteFalse low,idle_after h, idle_after (Nat.le_trans h
    (Nat.le_trans (Nat.le_of_lt (limit_below W)) (Nat.le_of_not_lt low)))]

theorem orders_read {pack : Nat → W} (enc : Encodes pack) (large : 2 < Machine.size W)
    {x y : Nat} (h : x+y ≤ limit W) (i : Nat) :
    readCommands (orders pack x y) i = schedule x y i := by
  have bound := Nat.lt_of_le_of_lt h (limit_below W)
  unfold readCommands orders
  rw [schedule_read _ _ _ large, enc x (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound),
    enc y (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound),
    enc _ (stamp_lt W i), stamp_schedule W h]

/-- The true trajectory of an explicit machine schedule. -/
theorem full_order {pack : Nat → W} (enc : Encodes pack) (large : 2 < Machine.size W)
    (a b s d c : W) {x y k : Nat} (bound : x+y≤limit W) (time : x+y≤k)
    (fit : Fits (Machine.toNat s) (Machine.toNat d) (Machine.toNat c)
      (Machine.toNat a*x + Machine.toNat b*y)) :
    readPair (run a b c (s,d) (orders pack x y) k) =
      move (Machine.toNat s) (Machine.toNat d) (Machine.toNat a*x + Machine.toNat b*y) := by
  rw [run_truth]
  refine Eq.trans (initial_segment _ _ _ _ _ (schedule x y) _ ?_) (fill _ _ _ _ _ x y k time fit)
  exact fun i _ => orders_read enc large bound i

theorem word_to_true (a b s d c : W) (m k : Nat) (h : PaidWord a b s d c m k) :
    Paid (Machine.toNat a) (Machine.toNat b) (Machine.toNat s) (Machine.toNat d)
      (Machine.toNat c) m k := by
  obtain ⟨u,hu⟩ := h
  exact ⟨readCommands u, (congrArg Prod.snd (run_truth a b c (s,d) u k)).symm.trans hu⟩

theorem true_to_word {pack : Nat → W} (enc : Encodes pack) (large : 2 < Machine.size W)
    (a b s d c : W) (m k : Nat)
    (h : Paid (Machine.toNat a) (Machine.toNat b) (Machine.toNat s) (Machine.toNat d)
      (Machine.toNat c) m k) :
    PaidWord a b s d c m k := by
  obtain ⟨fit,rep⟩ := (reached_iff _ _ _ _ _ m k).mp h
  obtain ⟨x,y,r,t,q⟩ := trim_counts rep
  have lim := Nat.le_trans q (Nat.le_trans fit.1 (upper s))
  rw [r] at fit ⊢
  exact ⟨orders pack x y,congrArg Prod.snd (full_order enc large a b s d c lim t fit)⟩

theorem word_characterization {pack : Nat → W} (enc : Encodes pack) (large : 2 < Machine.size W)
    (a b s d c : W) (m k : Nat) :
    PaidWord a b s d c m k ↔
      Fits (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) m ∧
      ByTime (Machine.toNat a) (Machine.toNat b) m k :=
  Iff.trans ⟨word_to_true a b s d c m k,true_to_word enc large a b s d c m k⟩
    (reached_iff _ _ _ _ _ m k)

theorem encodes64 : Encodes UInt64.ofNat := by
  intro n h
  change n%18446744073709551616=n
  exact modSmall h

/-- No capacity, coprimality, positivity or time hypotheses. -/
theorem word64_iff (a b s d c : UInt64) (m k : Nat) :
    PaidWord a b s d c m k ↔
    m≤s.toNat ∧ m≤c.toNat-d.toNat ∧
      ∃ x y, m=a.toNat*x+b.toNat*y ∧ x+y ≤ k := by
  have law := word_characterization encodes64 (by decide) a b s d c m k
  exact ⟨fun h => ⟨(law.mp h).1.1,(law.mp h).1.2,(law.mp h).2⟩,
    fun h => law.mpr ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

theorem by_time_forgets {a b m k : Nat} (h : ByTime a b m k) : Pay a b m := by
  obtain ⟨x,y,r,_⟩ := h
  exact ⟨x,y,r⟩

/-- No reachable amount ever needs more commands than its own mass. -/
theorem by_time_complete {a b m k : Nat} (h : Pay a b m) (t : m≤k) : ByTime a b m k := by
  obtain ⟨x,y,r⟩ := h
  obtain ⟨x',y',e,_,v⟩ := trim_counts (show ByTime a b m (x+y) from ⟨x,y,r,Nat.le_refl _⟩)
  exact ⟨x',y',e,Nat.le_trans v t⟩

theorem paid_later (a b s d c m k : Nat) (t : m≤k) :
    Paid a b s d c m k ↔ Fits s d c m ∧ Pay a b m := by
  have v := reached_iff a b s d c m k
  exact ⟨fun h => ⟨(v.mp h).1,by_time_forgets (v.mp h).2⟩,
    fun h => v.mpr ⟨h.1,by_time_complete h.2 t⟩⟩

theorem word64_later (a b s d c : UInt64) (m k : Nat) (t : m≤k) :
    PaidWord a b s d c m k ↔ Fits s.toNat d.toNat c.toNat m ∧ Pay a.toNat b.toNat m := by
  have h := word_characterization encodes64 (by decide) a b s d c m k
  exact ⟨fun f => ⟨(h.mp f).1,by_time_forgets (h.mp f).2⟩,
    fun v => h.mpr ⟨v.1,by_time_complete v.2 t⟩⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- Five scalar entry points specialize the mathematical transition by reduction. -/
def requested64 (a b u : UInt64) : UInt64 :=
  if u < 1 then a else if 1 < u then 0 else b

def allowed64 (s d c q : UInt64) : UInt64 :=
  if s < q then 0 else if c < d then 0 else if c - d < q then 0 else q

def reserve64 (s d c a b u : UInt64) : UInt64 :=
  s - allowed64 s d c (requested64 a b u)

def level64 (s d c a b u : UInt64) : UInt64 :=
  d + allowed64 s d c (requested64 a b u)

def board (a b c : UInt64) (z : UInt64 × UInt64) (u : Nat → UInt64) :
    Nat → UInt64 × UInt64
  | 0 => z
  | k+1 =>
    let w := board a b c z u k
    (reserve64 w.1 w.2 c a b (u k),level64 w.1 w.2 c a b (u k))

theorem board_run (a b c : UInt64) (z : UInt64 × UInt64) (u : Nat → UInt64) (k : Nat) :
    board a b c z u k = run a b c z u k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step a b c (u k)) ih

/-- At every time the two registers contain the exact values, and their sum
    in the unbounded natural numbers equals the initial sum. -/
theorem board_law (a b s d c : UInt64) (u : Nat → UInt64) (k : Nat) :
    readPair (board a b c (s,d) u k) =
        run a.toNat b.toNat c.toNat (s.toNat,d.toNat) (fun i => (u i).toNat) k ∧
    Bounds s.toNat d.toNat c.toNat (readPair (board a b c (s,d) u k)) := by
  rw [board_run]
  exact ⟨run_truth _ _ _ _ _ _,machine_bounds _ _ _ _ _ _ _⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius

theorem signedRepresentative {a b : Nat} (ha : 0<a) (cop : a.Coprime b) (n : Nat) :
    ∃ (x : Int) (y : Nat), y<a ∧ (n:Int)=(a:Int)*x+(b:Int)*(y:Int) :=
  normalForm ha cop n

theorem upperIdentity {a b : Nat} (ha : 1<a) (hb : 1<b) :
    a*b = (a*b-a-b+b)+a := by
  obtain ⟨k,e,v⟩ := predecessorGap ha hb
  rw [v]
  exact e

theorem residueBound (x m : Nat) (h : 0 < m) : x % m < m := remLt x m h

end Frobenius

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

/-- The arithmetic obstruction, computed in the unbounded natural numbers. -/
def top (a b : Nat) := a*b-a-b

theorem top_add {a b : Nat} (ha : 1<a) (hb : 1<b) :
    top a b + b + a = a*b := (upperIdentity ha hb).symm

theorem top_succ {a b : Nat} (ha : 1<a) (hb : 1<b) :
    top a b + 1 = (a-1)*(b-1) := by
  have ha' := putBack (show 1≤a from Nat.le_of_lt ha)
  have hb' := putBack (show 1≤b from Nat.le_of_lt hb)
  apply addRightCancel a
  apply addRightCancel b
  calc top a b + 1 + a + b = top a b + b + a + 1 := by
          rw [Nat.add_right_comm _ 1 a, Nat.add_right_comm _ 1 b, Nat.add_right_comm _ a b]
       _ = a*b+1 := by rw [top_add ha hb]
       _ = (a-1)*(b-1)+a+b := by
          calc
            a*b+1 = (a-1+1)*(b-1+1)+1 := by rw [ha',hb']
            _ = (a-1)*(b-1)+a+b := by
              rw [Nat.succ_mul, Nat.mul_succ, hb', Nat.add_right_comm _ b 1,
                Nat.add_assoc _ (a-1) 1,ha']

theorem append_payment {a b n m : Nat} (u : Pay a b n) (v : Pay a b m) :
    Pay a b (n+m) := by
  obtain ⟨x,y,h⟩ := u
  obtain ⟨p,q,e⟩ := v
  refine ⟨x+p,y+q,?_⟩
  rw [h,e,Nat.mul_add,Nat.mul_add,Nat.add_assoc,Nat.add_assoc,Nat.add_left_comm (b*y) (a*p)]

/-- A negative first coordinate leaves a debt in a genuinely smaller residue class. -/
theorem signed_or_payment {a b : Nat} (ha : 0<a) (cop : a.Coprime b) (n : Nat) :
    Pay a b n ∨ ∃ u v : Nat, n+a*(u+1)=b*v ∧ v<a := by
  obtain ⟨u,v,hv,e⟩ := signedRepresentative ha cop n
  cases u with
  | ofNat x => exact Or.inl ⟨x,v,Int.ofNat.inj e⟩
  | negSucc x =>
    refine Or.inr ⟨x,v,?_,hv⟩
    apply Int.ofNat.inj
    change (n:Int)+(a:Int)*Int.ofNat (x+1)=(b:Int)*(v:Int)
    rw [e]
    change (a:Int)*(-Int.ofNat (x+1))+(b:Int)*(v:Int)+(a:Int)*Int.ofNat (x+1)=(b:Int)*(v:Int)
    exact CoinArithmetic.ring_eq [(a:Int),(b:Int),(v:Int),Int.ofNat (x+1)] rfl

theorem settle_debt {a b u v n : Nat} (ha : 1<a) (hb : 1<b)
    (debt : n+a*(u+1)=b*v) (hv : v<a) :
    ∃ p, n+p=top a b ∧ Pay a b p := by
  obtain ⟨j,hj⟩ := Nat.le.dest hv
  refine ⟨a*u+b*j,?_,u,j,rfl⟩
  apply addRightCancel b
  apply addRightCancel a
  calc
    n+(a*u+b*j)+b+a = n+a*(u+1)+b+b*j := by
      rw [Nat.mul_succ,←Nat.add_assoc n (a*u) (b*j),Nat.add_right_comm _ (b*j) b,
          Nat.add_right_comm _ (b*j) a,Nat.add_right_comm _ b a,Nat.add_assoc n (a*u) a]
    _ = b*(v+1+j) := by rw [debt,Nat.mul_add,Nat.mul_succ]
    _ = a*b := by rw [hj,Nat.mul_comm]
    _ = top a b+b+a := (top_add ha hb).symm

theorem reflection {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    {n m : Nat} (sum : n+m=top a b) :
    (Pay a b n ∧ ¬Pay a b m) ∨ (¬Pay a b n ∧ Pay a b m) := by
  have exclusive : Pay a b n → Pay a b m → False := by
    intro hn hm
    have both := append_payment hn hm
    rw [sum] at both
    exact (sylvester ha hb cop).1 both
  cases signed_or_payment (Nat.lt_trans Nat.zero_lt_one ha) cop n with
  | inl h => exact Or.inl ⟨h,exclusive h⟩
  | inr h =>
    obtain ⟨u,v,eq,lt⟩ := h
    obtain ⟨p,hp,pay⟩ := settle_debt ha hb eq lt
    have e : p=m := addRightCancel n (by rw [Nat.add_comm p n,Nat.add_comm m n,hp,sum])
    have hm : Pay a b m := e ▸ pay
    exact Or.inr ⟨fun hn => exclusive hn hm,hm⟩

theorem mirror_payment {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    {n : Nat} (hn : n≤top a b) :
    Pay a b n ↔ ¬Pay a b (top a b-n) := by
  have h := reflection ha hb cop (putBack hn)
  cases h with
  | inl h => exact ⟨fun k => False.elim (h.2 k),fun k => False.elim (k h.1)⟩
  | inr h => exact ⟨fun _ => h.1,fun _ => h.2⟩

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

def anyThrough (test : Nat → Bool) : Nat → Bool
  | 0 => test 0
  | k+1 => if test (k+1) = true then true else anyThrough test k

theorem any_spec (test : Nat → Bool) (k : Nat) :
    anyThrough test k = true ↔ ∃ i, i≤k ∧ test i = true := by
  induction k with
  | zero =>
    constructor
    · intro h
      exact ⟨0,Nat.le_refl _,h⟩
    · intro h
      obtain ⟨i,u,v⟩ := h
      rw [Nat.eq_zero_of_le_zero u] at v
      exact v
  | succ k ih =>
    rw [anyThrough]
    by_cases h : test (k+1) = true
    · rw [iteTrue h]
      exact ⟨fun _ => ⟨k+1,Nat.le_refl _,h⟩,fun _ => rfl⟩
    rw [iteFalse h]
    constructor
    · intro good
      obtain ⟨i,u,v⟩ := ih.mp good
      exact ⟨i,Nat.le_succ_of_le u,v⟩
    · intro good
      obtain ⟨i,u,v⟩ := good
      by_cases last : i=k+1
      · rw [last] at v
        exact False.elim (h v)
      exact ih.mpr ⟨i,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne u last),v⟩

/-- Finite search for a witness. Zero denominations are allowed. -/
def canPay (a b n : Nat) : Bool :=
  anyThrough (fun x => anyThrough (fun y => if n=a*x+b*y then true else false) n) n

theorem canPay_iff (a b n : Nat) :
    canPay a b n = true ↔ Pay a b n := by
  unfold canPay
  constructor
  · intro h
    obtain ⟨x,_,hit⟩ := (any_spec _ _).mp h
    obtain ⟨y,_,e⟩ := (any_spec _ _).mp hit
    by_cases eqn : n=a*x+b*y
    · exact ⟨x,y,eqn⟩
    rw [iteFalse eqn] at e
    contradiction
  · intro h
    obtain ⟨x,y,e,t⟩ := by_time_complete h (Nat.le_refl _)
    refine (any_spec _ _).mpr ⟨x,Nat.le_trans (Nat.le_add_right _ _) t,?_⟩
    refine (any_spec _ _).mpr ⟨y,Nat.le_trans (Nat.le_add_left _ _) t,?_⟩
    exact iteTrue e _ _

/-- Each amount counts once, regardless of how many representations it has. -/
def miss (a b n : Nat) := if canPay a b n = true then 0 else 1

theorem miss_zero {a b n : Nat} (h : Pay a b n) : miss a b n=0 :=
  iteTrue ((canPay_iff _ _ _).mpr h) _ _

theorem miss_one {a b n : Nat} (h : ¬Pay a b n) : miss a b n=1 :=
  iteFalse (fun e => h ((canPay_iff _ _ _).mp e)) _ _

theorem miss_spec (a b n : Nat) :
    (miss a b n=0 ↔ Pay a b n) ∧ (miss a b n=1 ↔ ¬Pay a b n) := by
  refine ⟨⟨?_,miss_zero⟩,⟨?_,miss_one⟩⟩
  · intro e
    cases t : canPay a b n with
    | true => exact (canPay_iff _ _ _).mp t
    | false =>
      unfold miss at e
      rw [t] at e
      exact False.elim (Nat.noConfusion (show 1=0 from e))
  · intro e h
    rw [miss_zero h] at e
    exact Nat.noConfusion e

theorem unit_pair {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    {n m : Nat} (sum : n+m=top a b) :
    miss a b n+miss a b m=1 := by
  cases reflection ha hb cop sum with
  | inl h => rw [miss_zero h.1,miss_one h.2]
  | inr h => rw [miss_one h.1,miss_zero h.2]

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

/-- Sum over the half-open interval [0,k). -/
def tally (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally h k + h k

theorem tally_next (h : Nat → Nat) (k : Nat) : tally h (k+1)=tally h k + h k := rfl

theorem tally_monotone (h : Nat → Nat) {i j : Nat} (le : i≤j) : tally h i ≤ tally h j := by
  obtain ⟨k,e⟩ := Nat.le.dest le
  rw [←e]
  clear e
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [←Nat.add_assoc,tally]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem tally_agrees {h r : Nat → Nat} (k : Nat) (all : ∀ i, i<k → h i = r i) :
    tally h k=tally r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tally,tally,ih (fun i l => all i (Nat.lt_succ_of_lt l)),all k (Nat.lt_succ_self _)]

/-- A prefix can be exchanged against the equally long reflected suffix. -/
theorem prefix_complement {h : Nat → Nat} {f : Nat} (symm : ∀ i j, i+j=f → h i+h j=1)
    (i j : Nat) (e : i+j=f+1) :
    tally h (f+1) + tally h i = i + tally h j := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at e
    rw [e,Nat.zero_add]
    rfl
  | succ i ih =>
    have step : i+j=f := Nat.succ.inj ((Nat.succ_add _ _).symm.trans e)
    have old := ih (j+1) (by rw [←Nat.add_assoc,step])
    have pair := symm j i ((Nat.add_comm j i).trans step)
    calc
      tally h (f+1) + tally h (i+1) =
          tally h (f+1) + tally h i + h i := by rw [tally_next h i,Nat.add_assoc]
      _ = i + (tally h j + (h j+h i)) := by rw [old,tally_next h j,Nat.add_assoc,Nat.add_assoc]
      _ = i+1 + tally h j := by rw [pair,Nat.add_comm (tally h j),Nat.add_assoc]

theorem half_of_pairs {h : Nat → Nat} {f : Nat} (symm : ∀ i j, i+j=f → h i+h j=1) :
    tally h (f+1)+tally h (f+1)=f+1 :=
  prefix_complement symm (f+1) 0 rfl

/-- Count the absent amounts in [0,L], including the endpoint if it is absent. -/
def clipped (a b L : Nat) := tally (miss a b) (L+1)

def holes (a b : Nat) := clipped a b (top a b)

theorem holes_twice {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) :
    holes a b+holes a b=top a b+1 :=
  half_of_pairs (h:=miss a b) (fun _ _ h => unit_pair ha hb cop h)

theorem sylvester_count {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) :
    2*holes a b=(a-1)*(b-1) := by
  rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one,holes_twice ha hb cop,top_succ ha hb]

theorem count_stable {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) {L : Nat}
    (h : top a b ≤ L) : clipped a b L = holes a b := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  rw [←e]
  clear e
  unfold clipped
  induction k with
  | zero => rfl
  | succ k ih =>
    have big : top a b < top a b+(k+1) := Nat.lt_add_of_pos_right (Nat.succ_pos k)
    rw [tally,miss_zero ((sylvester ha hb cop).2 _ big),←Nat.add_assoc]
    exact ih

theorem count_short {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) {L : Nat}
    (h : L < top a b) : clipped a b L < holes a b := by
  have k := tally_monotone (miss a b) h
  unfold holes clipped
  rw [tally_next (miss a b) (top a b),miss_one (show ¬Pay a b (top a b) from (sylvester ha hb cop).1)]
  exact Nat.succ_le_succ k

theorem all_iff {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) (L : Nat) :
    clipped a b L=holes a b ↔ top a b≤L := by
  refine ⟨fun h => ?_,count_stable ha hb cop⟩
  apply Nat.le_of_not_lt
  intro small
  exact Nat.not_le_of_lt (count_short ha hb cop small) (Nat.le_of_eq h.symm)

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

def room (s d c : Nat) := if c<d then 0 else if c-d<s then c-d else s

theorem in_room (s d c m : Nat) : m≤room s d c ↔ Fits s d c m := by
  unfold room Fits
  by_cases over : c<d
  · rw [iteTrue over,sub_empty (Nat.le_of_lt over)]
    exact ⟨fun h => ⟨Nat.le_trans h (Nat.zero_le _),h⟩,fun h => h.2⟩
  rw [iteFalse over]
  by_cases short : c-d<s
  · rw [iteTrue short]
    exact ⟨fun h => ⟨Nat.le_trans h (Nat.le_of_lt short),h⟩,fun h => h.2⟩
  rw [iteFalse short]
  exact ⟨fun h => ⟨h,Nat.le_trans h (Nat.le_of_not_lt short)⟩,fun h => h.1⟩

/-- A count of the false positions of an arbitrary predicate on 0 through L.
    The witness decides the predicate only at the tested inputs. -/
def MissingCount (P : Nat → Prop) (L total : Nat) : Prop :=
  ∃ h : Nat → Bool, (∀ i, i≤L → (h i=true ↔ P i)) ∧
    tally (fun i => if h i=true then 0 else 1) (L+1)=total

theorem unique_count {P : Nat → Prop} {L x y : Nat}
    (l : MissingCount P L x) (r : MissingCount P L y) : x=y := by
  obtain ⟨f,hf,ef⟩ := l
  obtain ⟨g,hg,eg⟩ := r
  rw [←ef,←eg]
  apply tally_agrees
  intro i hi
  have k := Nat.le_of_lt_succ hi
  by_cases h : f i=true
  · rw [iteTrue h,iteTrue ((hg i k).mpr ((hf i k).mp h))]
  have z : ¬g i=true := fun t => h ((hf i k).mpr ((hg i k).mp t))
  rw [iteFalse h, iteFalse z]

theorem count_transfer {P : Nat → Prop} (a b L g : Nat)
    (link : ∀ i, i≤L → (Pay a b i ↔ P i)) :
    MissingCount P L g ↔ clipped a b L=g := by
  have own : MissingCount P L (clipped a b L) :=
    ⟨canPay a b,fun i h => (canPay_iff _ _ _).trans (link i h),rfl⟩
  exact ⟨unique_count own,fun h => h ▸ own⟩

theorem mathematical_count (a b L g : Nat) :
    MissingCount (Pay a b) L g ↔ clipped a b L=g :=
  count_transfer a b L g (fun _ _ => Iff.rfl)

theorem complete_count {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    {L : Nat} (le : top a b ≤ L) :
    MissingCount (Pay a b) L (holes a b) ∧ ∀ n, L<n → Pay a b n :=
  ⟨(mathematical_count _ _ _ _).mpr (count_stable ha hb cop le),
   fun n h => (sylvester ha hb cop).2 n (Nat.lt_of_le_of_lt le h)⟩

theorem within_stock (a b s d c k : Nat) (long : room s d c ≤ k)
    (m : Nat) (h : m≤room s d c) : Paid a b s d c m k ↔ Pay a b m := by
  have e := paid_later a b s d c m k (Nat.le_trans h long)
  exact ⟨fun p => (e.mp p).2,fun p => e.mpr ⟨(in_room _ _ _ _).mp h,p⟩⟩

theorem stock_total (a b s d c k g : Nat) (long : room s d c≤k) :
    MissingCount (fun m => Paid a b s d c m k) (room s d c) g ↔
      clipped a b (room s d c)=g :=
  count_transfer a b _ _ (fun i h => (within_stock a b s d c k long i h).symm)

theorem stock_complete {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (s d c k : Nat) (long : room s d c≤k) :
    MissingCount (fun m => Paid a b s d c m k) (room s d c) (holes a b) ↔
      Fits s d c (top a b) :=
  (stock_total _ _ _ _ _ _ _ long).trans ((all_iff ha hb cop _).trans (in_room _ _ _ _))

/-- The arithmetic statement is also recovered for any denominations with exactly
    enough stock, headroom and clock for the tested finite range. -/
theorem canonical_total (a b L g : Nat) :
    MissingCount (fun m => Paid a b L 0 L m L) L g ↔ MissingCount (Pay a b) L g := by
  have r : room L 0 L=L := by
    unfold room
    rw [iteFalse (Nat.not_lt_zero L),Nat.sub_zero,iteFalse (Nat.lt_irrefl L)]
  have t := stock_total a b L 0 L L g (Nat.le_of_eq r)
  rw [r] at t
  exact t.trans (mathematical_count _ _ _ _).symm

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

/-- Check the equality f+1=g+g using nonnegative differences only. -/
def guard (f g : Nat) : Nat :=
  if g<1 then 0 else if f<g then 0 else
  if f-g<g-1 then 0 else if g-1<f-g then 0 else 1

theorem different_form {f g : Nat} :
    f+1=g+g ↔ 1≤g ∧ g≤f ∧ f-g=g-1 := by
  constructor
  · intro eqn
    have pos : 1≤g := by
      cases g with
      | zero => exact False.elim (Nat.noConfusion eqn)
      | succ k => exact Nat.succ_pos k
    have enough : g≤f := by
      apply Nat.le_of_not_lt
      intro lt
      have more := Nat.lt_add_of_pos_right (n:=g) (show 0<g from pos)
      exact Nat.not_le_of_lt more (Nat.le_trans (Nat.le_of_eq eqn.symm) lt)
    refine ⟨pos,enough,addRightCancel 1 (addRightCancel g ?_)⟩
    rw [putBack pos,Nat.add_right_comm _ 1 g,putBack enough,eqn]
  · intro h
    obtain ⟨pos,enough,sub⟩ := h
    calc
      f+1 = (f-g)+g+1 := by rw [putBack enough]
      _ = (g-1)+1+g := by rw [sub,Nat.add_right_comm]
      _ = g+g := by rw [putBack pos]

theorem guard_spec (f g : Nat) : guard f g=1 ↔ f+1=g+g := by
  refine Iff.trans ?_ different_form.symm
  unfold guard
  constructor
  · intro good
    have pos : 1≤g := by
      apply Nat.le_of_not_lt
      intro lt
      rw [iteTrue lt] at good
      contradiction
    rw [iteFalse (Nat.not_lt_of_ge pos)] at good
    have enough : g≤f := by
      apply Nat.le_of_not_lt
      intro lt
      rw [iteTrue lt] at good
      contradiction
    rw [iteFalse (Nat.not_lt_of_ge enough)] at good
    have lo : g-1≤f-g := by
      apply Nat.le_of_not_lt
      intro lt
      rw [iteTrue lt] at good
      contradiction
    rw [iteFalse (Nat.not_lt_of_ge lo)] at good
    refine ⟨pos,enough,Nat.le_antisymm ?_ lo⟩
    apply Nat.le_of_not_lt
    intro lt
    rw [iteTrue lt] at good
    contradiction
  · intro h
    obtain ⟨pos,enough,sub⟩ := h
    rw [iteFalse (Nat.not_lt_of_ge pos),iteFalse (Nat.not_lt_of_ge enough),
      sub,iteFalse (Nat.lt_irrefl _),iteFalse (Nat.lt_irrefl _)]

theorem cancel_twice {x y : Nat} (h : x+x=y+y) : x=y := by
  have inv : ∀ a b : Nat, a+a=b+b → a≤b := by
    intro a b e
    apply Nat.le_of_not_lt
    intro small
    exact (Nat.not_le_of_lt (Nat.add_lt_add small small)) (Nat.le_of_eq e)
  exact Nat.le_antisymm (inv _ _ h) (inv _ _ h.symm)

theorem true_guard {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) (g : Nat) :
    guard (top a b) g=1 ↔ holes a b=g := by
  refine Iff.trans (guard_spec _ _) ?_
  rw [←holes_twice ha hb cop]
  exact ⟨cancel_twice,fun e => e ▸ rfl⟩

def ready (f g s d c : Nat) : Nat := if room s d c<f then 0 else guard f g

theorem ready_iff (f g s d c : Nat) :
    ready f g s d c=1 ↔ Fits s d c f ∧ f+1=g+g := by
  unfold ready
  by_cases lt : room s d c<f
  · rw [iteTrue lt]
    exact ⟨fun h => False.elim (Nat.noConfusion h),fun h => False.elim (Nat.not_le_of_lt lt ((in_room _ _ _ _).mpr h.1))⟩
  rw [iteFalse lt]
  exact ⟨fun h => ⟨(in_room _ _ _ _).mp (Nat.le_of_not_lt lt),(guard_spec _ _).mp h⟩,
    fun h => (guard_spec _ _).mpr h.2⟩

theorem ready_stock {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (s d c k g : Nat) (long : room s d c≤k) :
    ready (top a b) g s d c=1 ↔
      holes a b=g ∧ MissingCount (fun m => Paid a b s d c m k) (room s d c) g := by
  refine Iff.trans (ready_iff _ _ _ _ _) ?_
  have eqn := (guard_spec (top a b) g).symm.trans (true_guard ha hb cop g)
  constructor
  · intro h
    have e := eqn.mp h.2
    exact ⟨e,e ▸ (stock_complete ha hb cop s d c k long).mpr h.1⟩
  · intro h
    exact ⟨(stock_complete ha hb cop s d c k long).mp (h.1.symm ▸ h.2),eqn.mpr h.1⟩

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

def physicalRoom (s d c : W) : W :=
  if Machine.lt c d then Machine.zero else
  if Machine.lt (Machine.sub c d) s then Machine.sub c d else s

def reflected (f n : W) : W :=
  if Machine.lt f n then Machine.zero else Machine.sub f n

def validates (f g : W) : W :=
  if Machine.lt g Machine.one then Machine.zero else
  if Machine.lt f g then Machine.zero else
  if Machine.lt (Machine.sub f g) (Machine.sub g Machine.one) then Machine.zero else
  if Machine.lt (Machine.sub g Machine.one) (Machine.sub f g) then Machine.zero else Machine.one

def accepts (f g s d c : W) : W :=
  if Machine.lt (physicalRoom s d c) f then Machine.zero else validates f g

theorem room_truth (s d c : W) :
    Machine.toNat (physicalRoom s d c)=room (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) := by
  unfold physicalRoom room
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro k
  have h := (exact_remainder c d).mpr (Nat.le_of_not_lt k)
  exact selected _ _ _ _ h rfl (fun _ => h) (fun _ => rfl)

theorem reflection_truth (f n : W) :
    Machine.toNat (reflected f n)=Machine.toNat f-Machine.toNat n := by
  unfold reflected
  by_cases lt : Machine.toNat f < Machine.toNat n
  · rw [iteTrue ((Machine.lt_iff _ _).mpr lt),Machine.toNat_zero,sub_empty (Nat.le_of_lt lt)]
  rw [iteFalse (fun h => lt ((Machine.lt_iff _ _).mp h))]
  exact (exact_remainder _ _).mpr (Nat.le_of_not_lt lt)

theorem guard_truth (f g : W) :
    Machine.toNat (validates f g)=guard (Machine.toNat f) (Machine.toNat g) := by
  unfold validates guard
  apply selected _ _ _ _ rfl Machine.toNat_one (fun _ => Machine.toNat_zero)
  intro hg
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro hf
  have u := (exact_remainder f g).mpr (Nat.le_of_not_lt hf)
  have v := (exact_remainder g Machine.one).mpr (by rw [Machine.toNat_one];exact Nat.le_of_not_lt hg)
  rw [Machine.toNat_one] at v
  apply selected _ _ _ _ u v (fun _ => Machine.toNat_zero)
  intro _
  exact selected _ _ _ _ v u (fun _ => Machine.toNat_zero) (fun _ => Machine.toNat_one)

theorem accept_truth (f g s d c : W) :
    Machine.toNat (accepts f g s d c)=
      ready (Machine.toNat f) (Machine.toNat g) (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) := by
  unfold accepts ready
  exact selected _ _ _ _ (room_truth s d c) rfl (fun _ => Machine.toNat_zero) (fun _ => guard_truth f g)

theorem exact_count_test (f g : W) :
    Machine.toNat (validates f g)=1 ↔ Machine.toNat f+1=Machine.toNat g+Machine.toNat g := by
  rw [guard_truth]
  exact guard_spec _ _

theorem exact_coverage_test (f g s d c : W) :
    Machine.toNat (accepts f g s d c)=1 ↔
      Fits (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) (Machine.toNat f) ∧
        Machine.toNat f+1=Machine.toNat g+Machine.toNat g := by
  rw [accept_truth]
  exact ready_iff _ _ _ _ _

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

def frontier64 (a b : UInt64) : UInt64 :=
  (a - 1) * (b - 1) - 1

def room64 (s d c : UInt64) : UInt64 :=
  if c < d then 0 else if c - d < s then c - d else s

def mirror64 (f n : UInt64) : UInt64 :=
  if f < n then 0 else f - n

def count64 (f g : UInt64) : UInt64 :=
  if g < 1 then 0 else if f < g then 0 else
  if f - g < g - 1 then 0 else if g - 1 < f - g then 0 else 1

def full64 (f g s d c : UInt64) : UInt64 :=
  if room64 s d c < f then 0 else count64 f g

theorem counter_ports (f g s d c : UInt64) :
    room64 s d c = physicalRoom s d c ∧ mirror64 f g = reflected f g ∧
    count64 f g = validates f g ∧ full64 f g s d c = accepts f g s d c :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem room64_truth (s d c : UInt64) :
    (room64 s d c).toNat = room s.toNat d.toNat c.toNat := room_truth s d c

theorem mirror64_truth (f n : UInt64) :
    (mirror64 f n).toNat = f.toNat-n.toNat := reflection_truth f n

theorem count64_iff (f g : UInt64) :
    (count64 f g).toNat=1 ↔ f.toNat+1=g.toNat+g.toNat := exact_count_test f g

theorem full64_iff (f g s d c : UInt64) :
    (full64 f g s d c).toNat=1 ↔ Fits s.toNat d.toNat c.toNat f.toNat ∧ f.toNat+1=g.toNat+g.toNat :=
  exact_coverage_test f g s d c

/-- All input words, including 0 or 1. This is a residue formula. -/
theorem frontier64_raw (a b : UInt64) :
    (frontier64 a b).toNat =
      (2^64-1+(((2^64-1+a.toNat)%(2^64))*((2^64-1+b.toNat)%(2^64)))%(2^64))%(2^64) := rfl

theorem sub_unit64 (a : UInt64) (ha : 1≤a.toNat) : (a-1).toNat=a.toNat-1 :=
  (exact_remainder a (1:UInt64)).mpr ha

theorem frontier64_product {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat) :
    ((a-1)*(b-1)).toNat=(top a.toNat b.toNat+1)%(2^64) := by
  change ((a-1).toNat*(b-1).toNat)%(2^64)=_
  rw [sub_unit64 a (Nat.le_of_lt ha),sub_unit64 b (Nat.le_of_lt hb),top_succ ha hb]

theorem frontier64_mod {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat) :
    (frontier64 a b).toNat=top a.toNat b.toNat%(2^64) := by
  have pos : 0 < 2^64 := by decide
  apply wrapCancel (z:=1) pos (UInt64.toNat_lt _) (residueBound _ _ pos) pos
  rw [addModL pos]
  have lift := congrArg UInt64.toNat (subAddW ((a-1)*(b-1)) 1)
  exact lift.trans (frontier64_product ha hb)

theorem frontier64_exact {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat) :
    (frontier64 a b).toNat=top a.toNat b.toNat ↔ top a.toNat b.toNat < 2^64 :=
  ⟨fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (UInt64.toNat_lt _),
   fun h => (frontier64_mod ha hb).trans (modSmall h)⟩

/-- The product may be exactly 2^64. Its reduction to zero is harmless here. -/
theorem wrapped_product {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (edge : (a.toNat-1)*(b.toNat-1)=2^64) :
    ((a-1)*(b-1)).toNat=0 ∧ (frontier64 a b).toNat=top a.toNat b.toNat := by
  have t := (top_succ ha hb).trans edge
  constructor
  · rw [frontier64_product ha hb,t]
  · exact (frontier64_exact ha hb).mpr (Nat.le_of_eq t)

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

/-- Attainability is an actual trajectory property at one common deadline k. -/
def Observed (a b s d c : UInt64) (k m : Nat) : Prop :=
  ∃ u : Nat → UInt64, (board a b c (s,d) u k).2.toNat=d.toNat+m

theorem observed_iff (a b s d c : UInt64) (k m : Nat) :
    Observed a b s d c k m ↔ PaidWord a b s d c m k := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := h
    rw [board_run] at e
    exact ⟨u,e⟩
  · intro h
    obtain ⟨u,e⟩ := h
    exact ⟨u,by rw [board_run]; exact e⟩

theorem observed_window (a b s d c : UInt64) {k : Nat}
    (long : (room64 s d c).toNat≤k) {m : Nat} (locality : m≤(room64 s d c).toNat) :
    Observed a b s d c k m ↔ Pay a.toNat b.toNat m := by
  have enough := Nat.le_trans locality long
  rw [room64_truth] at locality
  have e := word64_later a b s d c m k enough
  exact (observed_iff _ _ _ _ _ _ _).trans
    ⟨fun h => (e.mp h).2,fun h => e.mpr ⟨(in_room _ _ _ _).mp locality,h⟩⟩

theorem observed_count (a b s d c : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k)
    (g : Nat) : MissingCount (Observed a b s d c k) (room64 s d c).toNat g ↔
      clipped a.toNat b.toNat (room64 s d c).toNat=g :=
  count_transfer _ _ _ _ (fun _ h => (observed_window a b s d c long h).symm)

theorem observed_complete {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (s d c : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k) :
    MissingCount (Observed a b s d c k) (room64 s d c).toNat (holes a.toNat b.toNat) ↔
      top a.toNat b.toNat≤(room64 s d c).toNat :=
  (observed_count _ _ _ _ _ long _).trans (all_iff ha hb cop _)

/-- If the device can cover the mathematical frontier, no prior size condition is needed. -/
theorem observed_fits {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (s d c : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k)
    (all : MissingCount (Observed a b s d c k) (room64 s d c).toNat (holes a.toNat b.toNat)) :
    (frontier64 a b).toNat=top a.toNat b.toNat :=
  (frontier64_exact ha hb).mpr (Nat.lt_of_le_of_lt
    ((observed_complete ha hb cop s d c long).mp all) (UInt64.toNat_lt _))

theorem sample_mirror {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (s d c n : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k)
    (covers : top a.toNat b.toNat≤(room64 s d c).toNat)
    (hn : n.toNat≤top a.toNat b.toNat) :
    Observed a b s d c k n.toNat ↔
      ¬Observed a b s d c k (mirror64 (frontier64 a b) n).toNat := by
  have f := (frontier64_exact ha hb).mpr (Nat.lt_of_le_of_lt covers (UInt64.toNat_lt _))
  rw [mirror64_truth,f]
  have p := observed_window a b s d c long (Nat.le_trans hn covers)
  have q := observed_window a b s d c long (Nat.le_trans (Nat.sub_le _ n.toNat) covers)
  have eqn := mirror_payment ha hb cop hn
  exact ⟨fun x y => eqn.mp (p.mp x) (q.mp y),fun h => p.mpr (eqn.mpr (fun z => h (q.mpr z)))⟩

theorem certify_count {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (size : top a.toNat b.toNat < 2^64) (g : UInt64) :
    (count64 (frontier64 a b) g).toNat=1 ↔ holes a.toNat b.toNat=g.toNat := by
  refine Iff.trans (count64_iff _ _) ?_
  rw [(frontier64_exact ha hb).mpr size]
  exact (guard_spec _ _).symm.trans (true_guard ha hb cop _)

/-- The single machine flag checks both the claimed total and coverage at one
    finite deadline. The reverse implication needs no separate size hypothesis. -/
theorem certify_forward {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (size : top a.toNat b.toNat < 2^64)
    (s d c g : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k)
    (ok : (full64 (frontier64 a b) g s d c).toNat=1) :
    holes a.toNat b.toNat=g.toNat ∧
    MissingCount (Observed a b s d c k) (room64 s d c).toNat g.toNat := by
  have test := (full64_iff _ _ _ _ _).mp ok
  have claim := (certify_count ha hb cop size g).mp ((count64_iff _ _).mpr test.2)
  have cover := (in_room _ _ _ _).mpr test.1
  rw [(frontier64_exact ha hb).mpr size,←room64_truth] at cover
  exact ⟨claim,claim ▸ (observed_complete ha hb cop s d c long).mpr cover⟩

theorem certify_reverse {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (s d c g : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k)
    (claim : holes a.toNat b.toNat=g.toNat)
    (seen : MissingCount (Observed a b s d c k) (room64 s d c).toNat g.toNat) :
    top a.toNat b.toNat<2^64 ∧ (full64 (frontier64 a b) g s d c).toNat=1 := by
  rw [←claim] at seen
  have cover := (observed_complete ha hb cop s d c long).mp seen
  have size := Nat.lt_of_le_of_lt cover (UInt64.toNat_lt _)
  have f := observed_fits ha hb cop s d c long seen
  refine ⟨size,(full64_iff _ _ _ _ _).mpr ⟨?_,?_⟩⟩
  · rw [f]
    rw [room64_truth] at cover
    exact (in_room _ _ _ _).mp cover
  · rw [f,←claim]
    exact (holes_twice ha hb cop).symm

theorem certificate_iff {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (s d c g : UInt64) {k : Nat} (long : (room64 s d c).toNat≤k) :
    (top a.toNat b.toNat<2^64 ∧ (full64 (frontier64 a b) g s d c).toNat=1) ↔
    (holes a.toNat b.toNat=g.toNat ∧
      MissingCount (Observed a b s d c k) (room64 s d c).toNat g.toNat) :=
  ⟨fun h => certify_forward ha hb cop h.1 s d c g long h.2,
   fun h => certify_reverse ha hb cop s d c g long h.1 h.2⟩

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

/-- A lower bound on both doses shortens the horizon. No division in the condition. -/
theorem fast_counts {a b r k m : Nat} (ra : r≤a) (rb : r≤b)
    (quick : m<r*(k+1)) (h : Pay a b m) : ByTime a b m k := by
  obtain ⟨x,y,e⟩ := h
  refine ⟨x,y,e,Nat.le_of_not_lt ?_⟩
  intro long
  have v := Nat.mul_le_mul_left r long
  rw [Nat.mul_add] at v
  have le : r*(k+1)≤m := by
    rw [e]
    exact Nat.le_trans v (Nat.add_le_add (Nat.mul_le_mul_right x ra) (Nat.mul_le_mul_right y rb))
  exact Nat.not_le_of_lt quick le

theorem fast_window (a b s d c : UInt64) {r k : Nat} (ra : r≤a.toNat) (rb : r≤b.toNat)
    (quick : (room64 s d c).toNat < r*(k+1)) {m : Nat} (locality : m≤(room64 s d c).toNat) :
    Observed a b s d c k m ↔ Pay a.toNat b.toNat m := by
  have e := (observed_iff a b s d c k m).trans (word64_iff a b s d c m k)
  have f := fast_counts ra rb (Nat.lt_of_le_of_lt locality quick)
  rw [room64_truth] at locality
  have v := (in_room _ _ _ _).mp locality
  exact ⟨fun h => by_time_forgets (e.mp h).2.2,fun h => e.mpr ⟨v.1,v.2,f h⟩⟩

theorem fast_census (a b s d c : UInt64) {r k : Nat} (ra : r≤a.toNat) (rb : r≤b.toNat)
    (quick : (room64 s d c).toNat < r*(k+1)) (g : Nat) :
    MissingCount (Observed a b s d c k) (room64 s d c).toNat g ↔
      clipped a.toNat b.toNat (room64 s d c).toNat=g :=
  count_transfer _ _ _ _ (fun _ h => (fast_window a b s d c ra rb quick h).symm)

theorem fast_certificate {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) (s d c g : UInt64) {r k : Nat}
    (ra : r≤a.toNat) (rb : r≤b.toNat) (quick : (room64 s d c).toNat<r*(k+1)) :
    (top a.toNat b.toNat<2^64 ∧ (full64 (frontier64 a b) g s d c).toNat=1) ↔
    (holes a.toNat b.toNat=g.toNat ∧
      MissingCount (Observed a b s d c k) (room64 s d c).toNat g.toNat) := by
  have slow := certificate_iff ha hb cop s d c g (Nat.le_refl _)
  have link := (observed_count a b s d c (Nat.le_refl _) g.toNat).trans
    (fast_census a b s d c ra rb quick g.toNat).symm
  exact slow.trans ⟨fun h => ⟨h.1,link.mp h.2⟩,fun h => ⟨h.1,link.mpr h.2⟩⟩

/-- Immediately before the threshold the count is exactly one smaller. -/
theorem last_hole {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) :
    clipped a b (top a b-1)+1=holes a b := by
  have absent : ¬Pay a b (top a b) := (sylvester ha hb cop).1
  have pos : 1≤top a b := by
    apply Nat.le_of_not_lt
    intro small
    have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    exact absent ⟨0,0,e⟩
  unfold holes clipped
  rw [putBack pos,tally_next (miss a b) (top a b),miss_one absent]

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

theorem tally_le {f g : Nat → Nat} (k : Nat) (le : ∀ i, i<k → f i≤g i) :
    tally f k≤tally g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih (fun i h => le i (Nat.lt_succ_of_lt h))) (le k (Nat.lt_succ_self _))

theorem tally_lt {f g : Nat → Nat} {n : Nat} (k : Nat) (le : ∀ i, i<k → f i≤g i)
    (hn : n<k) (gap : f n<g n) : tally f k<tally g k := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    have left := fun (i : Nat) (hi : i<k) => le i (Nat.lt_succ_of_lt hi)
    by_cases atEnd : n=k
    · rw [atEnd] at gap
      exact Nat.add_lt_add_of_le_of_lt (tally_le k left) gap
    have earlier := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hn) atEnd
    exact Nat.add_lt_add_of_lt_of_le (ih left earlier) (le k (Nat.lt_succ_self _))

theorem only_payments (a b s d c : UInt64) {k m : Nat} (p : Observed a b s d c k m) :
    Pay a.toNat b.toNat m :=
  by_time_forgets ((word64_iff a b s d c m k).mp ((observed_iff _ _ _ _ _ _ _).mp p)).2.2

theorem delayed_adds_hole (a b s d c : UInt64) {k n g : Nat}
    (hn : n≤(room64 s d c).toNat) (pay : Pay a.toNat b.toNat n)
    (late : ¬Observed a b s d c k n)
    (census : MissingCount (Observed a b s d c k) (room64 s d c).toNat g) :
    clipped a.toNat b.toNat (room64 s d c).toNat<g := by
  obtain ⟨sensor,ok,eqn⟩ := census
  rw [←eqn]
  refine tally_lt (f:=miss a.toNat b.toNat) _ ?_ (Nat.lt_succ_of_le hn) ?_
  · intro i hi
    by_cases good : sensor i=true
    · rw [iteTrue good,miss_zero (only_payments a b s d c ((ok _ (Nat.le_of_lt_succ hi)).mp good))]
      exact Nat.le_refl _
    rw [iteFalse good]
    unfold miss
    by_cases positive : canPay a.toNat b.toNat i=true
    · rw [iteTrue positive]
      exact Nat.zero_le _
    rw [iteFalse positive]
    exact Nat.le_refl _
  · rw [miss_zero pay,iteFalse (fun h => late ((ok n hn).mp h))]
    exact Nat.zero_lt_one

/-- Finite witness search at an arbitrary deadline. -/
def canBy (a b k n : Nat) : Bool :=
  anyThrough (fun x => anyThrough (fun y =>
    if x+y≤k then (if n=a*x+b*y then true else false) else false) k) k

theorem deadline_search (a b k n : Nat) :
    canBy a b k n=true ↔ ByTime a b n k := by
  unfold canBy
  constructor
  · intro h
    obtain ⟨x,_,e⟩ := (any_spec _ _).mp h
    obtain ⟨y,_,u⟩ := (any_spec _ _).mp e
    by_cases time : x+y≤k
    · rw [iteTrue time] at u
      by_cases good : n=a*x+b*y
      · exact ⟨x,y,good,time⟩
      rw [iteFalse good] at u
      contradiction
    rw [iteFalse time] at u
    contradiction
  · intro h
    obtain ⟨x,y,r,t⟩ := h
    refine (any_spec _ _).mpr ⟨x,Nat.le_trans (Nat.le_add_right _ _) t,?_⟩
    refine (any_spec _ _).mpr ⟨y,Nat.le_trans (Nat.le_add_left _ _) t,?_⟩
    rw [iteTrue t,iteTrue r]

theorem census_exists (a b s d c : UInt64) (k : Nat) :
    ∃ g, MissingCount (Observed a b s d c k) (room64 s d c).toNat g := by
  refine ⟨_,canBy a.toNat b.toNat k,?_,rfl⟩
  intro n hn
  rw [room64_truth] at hn
  have fit := (in_room _ _ _ _).mp hn
  have v := (observed_iff a b s d c k n).trans (word64_iff a b s d c n k)
  exact (deadline_search _ _ _ _).trans
    ⟨fun h => v.mpr ⟨fit.1,fit.2,h⟩,fun h => (v.mp h).2.2⟩

/-- Exact condition on a deadline, with no numerical lower bound on k. -/
theorem deadline_iff (a b s d c : UInt64) (k : Nat) :
    MissingCount (Observed a b s d c k) (room64 s d c).toNat
      (clipped a.toNat b.toNat (room64 s d c).toNat) ↔
    ∀ n, n≤(room64 s d c).toNat → Pay a.toNat b.toNat n → Observed a b s d c k n := by
  constructor
  · intro census n hn pay
    have h := (observed_iff a b s d c k n).trans (word64_iff a b s d c n k)
    by_cases good : canBy a.toNat b.toNat k n=true
    · have h' := hn
      rw [room64_truth] at h'
      have f := (in_room _ _ _ _).mp h'
      exact h.mpr ⟨f.1,f.2,(deadline_search _ _ _ _).mp good⟩
    exact False.elim ((Nat.lt_irrefl _) (delayed_adds_hole a b s d c hn pay
      (fun r => good ((deadline_search _ _ _ _).mpr (h.mp r).2.2)) census))
  · intro h
    exact (count_transfer a.toNat b.toNat _ _
      (fun n hn => ⟨h n hn,only_payments a b s d c⟩)).mpr rfl

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

theorem example_count : holes 4 7=9 := by
  apply cancel_twice
  exact holes_twice (by decide) (by decide) (by decide)

theorem one_less_stock : MissingCount (Observed 4 7 16 0 17 4) 16 8 ∧
    (full64 (frontier64 4 7) 9 16 0 17).toNat=0 := by
  have v := last_hole (a:=4) (b:=7) (by decide) (by decide) (by decide)
  rw [example_count] at v
  have q : clipped 4 7 16=8 := addRightCancel 1 v
  exact ⟨(fast_census 4 7 16 0 17 (r:=4) (k:=4) (by decide) (by decide) (by decide) 8).mpr q,rfl⟩

theorem deadline_four : MissingCount (Observed 4 7 17 0 17 4) 17 9 ∧
    (full64 (frontier64 4 7) 9 17 0 17).toNat=1 :=
  ⟨(fast_census 4 7 17 0 17 (r:=4) (k:=4) (by decide) (by decide) (by decide) 9).mpr example_count,rfl⟩

theorem delayed_sixteen : Pay 4 7 16 ∧ ¬Observed 4 7 17 0 17 3 16 := by
  refine ⟨⟨4,0,rfl⟩,?_⟩
  intro h
  have e := (word64_iff _ _ _ _ _ _ _).mp ((observed_iff _ _ _ _ _ _ _).mp h)
  exact (by decide : ¬canBy 4 7 3 16=true) ((deadline_search _ _ _ _).mpr e.2.2)

theorem deadline_three :
    (full64 (frontier64 4 7) 9 17 0 17).toNat=1 ∧
    (∃ g, MissingCount (Observed 4 7 17 0 17 3) 17 g ∧ 9<g) := by
  obtain ⟨g,observations⟩ := census_exists 4 7 17 0 17 3
  have larger := delayed_adds_hole 4 7 17 0 17 (n:=16) (by decide)
    delayed_sixteen.1 delayed_sixteen.2 observations
  change holes 4 7<g at larger
  rw [example_count] at larger
  exact ⟨rfl,g,observations,larger⟩

/-- Beyond the final-size boundary a wrapped frontier with value 1 passes the
    comparison with g=1. The true count for these coprime inputs is much larger. -/
theorem unchecked_product :
    Nat.Coprime 9223372036854775810 3 ∧
    top 9223372036854775810 3=18446744073709551617 ∧
    (frontier64 9223372036854775810 3).toNat=1 ∧
    (full64 (frontier64 9223372036854775810 3) 1 1 0 1).toNat=1 ∧
    holes 9223372036854775810 3=9223372036854775809 := by
  refine ⟨by decide,rfl,rfl,rfl,cancel_twice ?_⟩
  exact holes_twice (by decide) (by decide) (by decide)

theorem product_edge :
    (((3:UInt64)-1)*(9223372036854775809-1)).toNat=0 ∧
    (frontier64 3 9223372036854775809).toNat=18446744073709551615 ∧
    top 3 9223372036854775809=18446744073709551615 ∧
    ¬Nat.Coprime 3 9223372036854775809 := by decide

theorem unguarded_double :
    (1:UInt64)+1=9223372036854775809+9223372036854775809 ∧
    (1:Nat)+1≠9223372036854775809+9223372036854775809 ∧
    (count64 1 9223372036854775809).toNat=0 ∧
    (count64 18446744073709551615 9223372036854775808).toNat=1 := by decide

theorem common_divisor :
    ¬Nat.Coprime 3 6 ∧ Pay 3 6 0 ∧ Pay 3 6 (top 3 6) ∧
      (full64 (frontier64 3 6) 5 9 0 9).toNat=1 :=
  ⟨by decide,⟨0,0,rfl⟩,⟨1,1,rfl⟩,rfl⟩

theorem too_full_at_start (s : UInt64) (k : Nat) :
    (room64 s 9 8).toNat=0 ∧ MissingCount (Observed 4 7 s 9 8 k) 0 0 := by
  have r : (room64 s 9 8).toNat=0 := rfl
  have v := observed_count 4 7 s 9 8 (k:=k) (Nat.le_trans (Nat.le_of_eq r) (Nat.zero_le _)) 0
  rw [r] at v
  exact ⟨r,v.mpr rfl⟩

end
end Frobenius.Transfer.Gaps

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer.Gaps
open HeatRing WordRecoveryBasis
section

/-- Complete interval of predictions and measurements for one pair of doses.
    The unrestricted word execution and the arithmetic assertions have separate
    domains. No bound on a sum of the two registers is assumed. -/
theorem counted_trajectory :
    (∀ (R : Type) [Tally R] [Scale R] (a b c : R) (z : R × R) (u : Nat → R) (k : Nat),
      Tally.add (run a b c z u k).1 (run a b c z u k).2 = Tally.add z.1 z.2) ∧
    (∀ s d c p : UInt64, Law s.toNat d.toNat c.toNat p.toNat ↔
      Exact s d p ∧ (move s d p).2.toNat≤high d.toNat c.toNat) ∧
    (∀ s d p : UInt64, Law s.toNat d.toNat (limit UInt64) p.toNat ↔ Exact s d p) ∧
    (∀ (a b s d c : UInt64) (u : Nat → UInt64) (k : Nat),
      readPair (board a b c (s,d) u k) =
        run a.toNat b.toNat c.toNat (s.toNat,d.toNat) (fun i => (u i).toNat) k ∧
      Bounds s.toNat d.toNat c.toNat (readPair (board a b c (s,d) u k))) ∧
    (∀ f g s d c : UInt64, (full64 f g s d c).toNat=1 ↔
      Fits s.toNat d.toNat c.toNat f.toNat ∧ f.toNat+1=g.toNat+g.toNat) ∧
    (∀ a b : Nat, 1<a → 1<b → a.Coprime b →
      (¬Pay a b (a*b-a-b) ∧ ∀ n : Nat, a*b-a-b<n → Pay a b n) ∧
      (∀ L, top a b≤L → MissingCount (Pay a b) L (holes a b) ∧ ∀ n, L<n → Pay a b n) ∧
      2*holes a b=(a-1)*(b-1)) ∧
    (∀ a b : UInt64, 1<a.toNat → 1<b.toNat → a.toNat.Coprime b.toNat →
      ∀ (s d c g : UInt64) (r k : Nat), r≤a.toNat → r≤b.toNat → (room64 s d c).toNat<r*(k+1) →
      ((top a.toNat b.toNat<2^64 ∧ (full64 (frontier64 a b) g s d c).toNat=1) ↔
        (holes a.toNat b.toNat=g.toNat ∧
         MissingCount (Observed a b s d c k) (room64 s d c).toNat g.toNat))) := by
  refine ⟨@conservation,fun s d c p => law_execution s d p c.toNat (Machine.toNat_lt c),
    fun s d p => law_at_limit s d p,board_law,full64_iff,?_,?_⟩
  · intro a b ha hb cop
    exact ⟨sylvester ha hb cop,fun _ h => complete_count ha hb cop h,sylvester_count ha hb cop⟩
  · intro a b ha hb cop s d c g r k ra rb
    exact fast_certificate ha hb cop s d c g ra rb

end
end Frobenius.Transfer.Gaps
