/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Modular products and stopping rules

Control is synchronized with a product. For every candidate and time the
machine recovers the term index and the exact residue. A prime report is
issued precisely at completion, and a zero residue certifies nonprimality
before completion. The residue operation requires no separate division.

A reduction law on an arbitrary carrier characterizes agreement on every
command sequence. A sharp criterion identifies the moduli for which taking
a low word before reduction is sound.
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

namespace Wilson
open CoinArithmetic
private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_add_right_cancel {a b : Nat} (k : Nat) (h : a + k = b + k) : a = b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.succ.inj h)

private theorem nat_add_left_cancel {a b : Nat} (k : Nat) (h : k + a = k + b) : a = b :=
  nat_add_right_cancel k (by rw [Nat.add_comm a, Nat.add_comm b]; exact h)

private theorem dvd_refl' (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

private theorem dvd_trans' {a b c : Nat} : a ∣ b → b ∣ c → a ∣ c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d * e, by rw [he, hd, nat_mul_assoc]⟩

private theorem dvd_mul_of_left {a b : Nat} (c : Nat) (h : a ∣ b) : a ∣ b * c := dvd_trans' h (Nat.dvd_mul_right b c)

private theorem dvd_add' {a b c : Nat} : a ∣ b → a ∣ c → a ∣ b + c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d + e, by rw [hd, he, Nat.mul_add]⟩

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
private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a*b)*c+a*b = a*(b*c+b)
    rw [Nat.mul_add, ih]

private theorem cancel {a b : Nat} (c : Nat) (h : a+c=b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

/-- Positive primes in the divisor characterization. -/
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem divisor_le {d n : Nat} (hn : 0<n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact False.elim ((Nat.ne_of_gt hn) hk)
  | succ k =>
    rw [hk]
    exact Nat.le_add_left d (d*k)

private theorem divides_sum {p a b : Nat} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a+b := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u+v, by rw [hu,hv,Nat.mul_add]⟩

private theorem divides_diff {p a b : Nat} (hp : 0 < p) (hs : p ∣ a+b) (ha : p ∣ a) : p ∣ b := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨u,hu⟩ := ha
  have le : p*u ≤ p*k := hu ▸ hk ▸ Nat.le_add_right a b
  obtain ⟨t,ht⟩ := Nat.le.dest (Nat.le_of_mul_le_mul_left le hp)
  refine ⟨t,cancel (p*u) ?_⟩
  rw [← ht, Nat.mul_add, hu] at hk
  exact (Nat.add_comm _ _).trans (hk.trans (Nat.add_comm _ _))

-- Subtractive Euclid transports every predicate closed under positive differences.
private theorem descent (n a b : Nat) (h : a+b=n) (P : Nat → Prop) (ha : P a) (hb : P b)
    (diff : ∀ x y, P (x+y) → P x → P y) : ∃ g, g ∣ a ∧ g ∣ b ∧ P g := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    have self (k : Nat) : k ∣ k := ⟨1,(Nat.mul_one k).symm⟩
    cases a with
    | zero => exact ⟨b,⟨0,rfl⟩,self b,hb⟩
    | succ a =>
      cases b with
      | zero => exact ⟨a+1,self _,⟨0,rfl⟩,ha⟩
      | succ b =>
        cases Nat.le_total (a+1) (b+1) with
        | inl le =>
          obtain ⟨t,ht⟩ := Nat.le.dest le
          have less : a+1+t < n := by rw [ht,← h]; exact Nat.lt_add_of_pos_left (Nat.succ_pos _)
          obtain ⟨g,ga,gt,pg⟩ := ih _ less _ _ rfl ha (diff _ _ (ht ▸ hb) ha)
          exact ⟨g,ga,ht ▸ divides_sum ga gt,pg⟩
        | inr le =>
          obtain ⟨t,ht⟩ := Nat.le.dest le
          have less : b+1+t < n := by rw [ht,← h]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
          obtain ⟨g,gb,gt,pg⟩ := ih _ less _ _ rfl hb (diff _ _ (ht ▸ ha) hb)
          exact ⟨g,ht ▸ divides_sum gb gt,gb,pg⟩

theorem prime_divides_product {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  let P := fun t => p ∣ t*b
  obtain ⟨g,gp,ga,pg⟩ := descent (p+a) p a rfl P ⟨b,rfl⟩ h (by
    intro x y hs hx
    apply divides_diff (Nat.lt_of_lt_of_le (by decide : 0<2) hp.1) _ hx
    exact (dist x y b) ▸ hs)
  cases hp.2 g gp with
  | inl e => rw [e] at pg; exact Or.inr ((Nat.one_mul b) ▸ pg)
  | inr e => exact Or.inl (e ▸ ga)

private theorem members {β : Type} {a z : β} {l : List β} : z∈a::l ↔ z=a ∨ z∈l :=
  ⟨fun h => by cases h with | head => exact .inl rfl | tail _ h => exact .inr h,
   fun h => h.elim (fun e => e ▸ List.Mem.head _) (List.Mem.tail _)⟩
private theorem distinctCons {β : Type} {a : β} {l : List β} : (a::l).Nodup ↔ a∉l ∧ l.Nodup := by
  constructor
  · intro h; cases h with | cons v k => exact ⟨fun ka => v _ ka rfl,k⟩
  · intro ⟨v,k⟩; exact .cons (fun b hb e => v (e ▸ hb)) k
noncomputable def factorial : Nat → Nat | 0 => 1 | n+1 => (n+1)*factorial n
private noncomputable def product : List Nat → Nat | [] => 1 | x::xs => x*product xs

private theorem stageDiv (fuel a b : Nat) (h : a<fuel) :
    stage fuel a b h ∣ a ∧ stage fuel a b h ∣ b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases a with
    | zero => exact ⟨⟨0,rfl⟩,dvd_refl' _⟩
    | succ a =>
      let m:=a+1; let q:=quotient b m; let r:=b%m
      have bound : r<f := Nat.lt_of_lt_of_le (remLt b m (Nat.succ_pos a)) (Nat.le_of_lt_succ h)
      obtain ⟨v,u⟩:=ih r m bound
      change stage f r m bound ∣ m ∧ stage f r m bound ∣ b
      exact ⟨u,(show m*q+r=b from qr b m (Nat.succ_pos a)) ▸ (show stage f r m bound ∣ m*q+r from dvd_add' (dvd_mul_of_left q u) v)⟩
private theorem nativeDiv (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  delta Nat.gcd Nat.gcd._unary
  change WellFounded.Nat.fix degree nextG ⟨a,b⟩ ∣ a ∧ WellFounded.Nat.fix degree nextG ⟨a,b⟩ ∣ b
  unfold WellFounded.Nat.fix; exact stageDiv _ a b _
private theorem smallMod {a p : Nat} (h : a<p) : a%p=a :=
  rem_unique (b:=0) (remLt a p (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) h (by rw [qr _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]; exact (Nat.zero_add a).symm)
private theorem modFromInt {n p r : Nat} (small : r<p) {t : Int} (e : (n:Int)=(p:Int)*t+(r:Int)) : n%p=r := by
  have hp:=Nat.lt_of_le_of_lt (Nat.zero_le _) small
  cases t with
  | ofNat t => exact rem_unique (remLt n p hp) small ((qr n p hp).trans (Int.ofNat.inj e))
  | negSucc t =>
    have eqn : n+p*(t+1)=r := by
      apply Int.ofNat.inj
      change (n:Int)+(p:Int)*Int.ofNat (t+1)=(r:Int)
      rw [e]; change (p:Int)*(-Int.ofNat (t+1))+(r:Int)+(p:Int)*Int.ofNat (t+1)=(r:Int)
      exact CoinArithmetic.ring_eq [(p:Int),Int.ofNat (t+1),(r:Int)] rfl
    exact False.elim ((Nat.not_le_of_gt small) (eqn ▸ Nat.le_trans (Nat.le_add_left p (p*t)) (Nat.le_add_left _ n)))
private theorem inverse {p x : Nat} (hp : Prime p) (lo : 1<x) (hi : x+1<p) :
    ∃ y, 1<y ∧ y+1<p ∧ x*y%p=1 := by
  have pp:=Nat.lt_trans Nat.zero_lt_one hp.1; have xp:=Nat.lt_trans (Nat.lt_succ_self x) hi
  obtain ⟨gp,gx⟩:=nativeDiv p x
  have one : Nat.gcd p x=1 := (hp.2 _ gp).elim id (fun e => False.elim ((Nat.not_le_of_gt xp) (divisor_le (Nat.lt_trans Nat.zero_lt_one lo) (e ▸ gx))))
  obtain ⟨u,v,e⟩:=bezout p x; rw [one] at e
  obtain ⟨y,q,hy,ev⟩:=residue v p pp
  have pair : x*y%p=1 := by
    refine modFromInt hp.1 (t:=-(u+(x:Int)*q)) ?_
    change (x:Int)*(y:Int)=_
    have e1 : (1:Int)=(p:Int)*u+(x:Int)*((p:Int)*q+(y:Int)) := ev ▸ e
    calc (x:Int)*(y:Int)=(p:Int)*(-(u+(x:Int)*q))+((p:Int)*u+(x:Int)*((p:Int)*q+(y:Int))) :=
           CoinArithmetic.ring_eq [(p:Int),(x:Int),(y:Int),q,u] rfl
         _=_ := congrArg (fun z => (p:Int)*(-(u+(x:Int)*q))+z) e1.symm
  have yl : 1<y := by
    cases y with
    | zero => exact Nat.noConfusion (show 0=1 from pair)
    | succ y => cases y with
      | zero => rw [Nat.mul_one,smallMod xp] at pair; exact False.elim ((Nat.ne_of_gt lo) pair)
      | succ y => exact Nat.succ_lt_succ (Nat.succ_pos y)
  have last : y+1≠p := by
    intro ey
    let a:=quotient (x*y) p
    have qx : p*a+1=x*y := by have v:=qr (x*y) p pp; rw [pair] at v; exact v
    have cross : p*a+(1+x)=p*x+0 := by
      rw [←Nat.add_assoc,qx,←Nat.mul_succ]; change x*(y+1)=p*x; rw [ey,Nat.mul_comm]
    have sx : 1+x<p := (Nat.add_comm x 1) ▸ hi
    have impossible := rem_unique sx pp cross
    exact Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one x) impossible
  exact ⟨y,yl,Nat.lt_of_le_of_ne hy last,pair⟩
private theorem noSquare {p x : Nat} (hp : Prime p) (lo : 1<x) (hi : x+1<p) :
    x*x%p ≠ 1 := by
  intro one
  obtain ⟨m,hm⟩:=Nat.le.dest lo
  let a:=m+1
  have eax : a+1=x := (Nat.add_comm 2 m).symm.trans hm
  let q:=quotient (x*x) p
  have e : p*q+1=x*x := by have z:=qr (x*x) p (Nat.lt_trans Nat.zero_lt_one hp.1); rw [one] at z; exact z
  have factor : a*(x+1)+1=x*x := by rw [←eax]; simp only [-eq_self,dist,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl
  have dv : p∣a*(x+1) := ⟨q,nat_add_right_cancel 1 (factor.trans e.symm)⟩
  have lt : a<p := Nat.lt_trans (eax ▸ Nat.lt_succ_self a) (Nat.lt_trans (Nat.lt_succ_self x) hi)
  exact (prime_divides_product hp dv).elim (fun h => (Nat.not_le_of_gt lt) (divisor_le (Nat.succ_pos m) h))
    (fun h => (Nat.not_le_of_gt hi) (divisor_le (Nat.succ_pos x) h))
private theorem timesOne {p b : Nat} (hp : 0<p) (a : Nat) (h : b%p=1) : a*b%p=a%p := by
  let q:=quotient b p; let k:=quotient a p; let r:=a%p
  have eb : p*q+1=b := by have z:=qr b p hp; rw [h] at z; exact z
  have z : a*b=p*(a*q+k)+r := by
    rw [←eb,Nat.mul_add,Nat.mul_one,Nat.mul_add,nat_mul_left_comm a p q,Nat.add_assoc]; exact congrArg (p*(a*q)+·) (qr a p hp).symm
  exact rem_unique (remLt _ _ hp) (remLt _ _ hp) ((qr (a*b) p hp).trans z)
private theorem same {p x y z : Nat} (hy : y<p) (hz : z<p) (a : x*y%p=1) (b : x*z%p=1) : y=z := by
  have hp:=Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  calc y = y*(x*z)%p := (smallMod hy).symm.trans (timesOne hp y b).symm
       _ = z*(x*y)%p := congrArg (·%p) (by simp only [-eq_self,assoc,Nat.mul_comm,nat_mul_left_comm] <;> rfl)
       _ = z := (timesOne hp z a).trans (smallMod hz)
private theorem ite_pos {α : Type} {p : Prop} [inst : Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x :=
  match inst with | isTrue _ => rfl | isFalse hn => False.elim (hn h)
private theorem ite_neg {α : Type} {p : Prop} [inst : Decidable p] {x y : α} (h : ¬ p) :
    (if p then x else y) = y :=
  match inst with | isTrue hp => False.elim (h hp) | isFalse _ => rfl

private noncomputable def del {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | u :: us => if u = a then us else u :: del a us

private theorem extract {a : Nat} {l : List Nat} (h : a ∈ l) : product l = a*product (del a l) := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    dsimp only [del]
    if e : x = a then
      subst x; rw [ite_pos (inst := _) rfl, product]
    else
      rw [ite_neg (inst := _) e, product, product,
        ih ((members.mp h).resolve_left (Ne.symm e)), nat_mul_left_comm]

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

/-- Peel off a residue and its unique multiplicative inverse. -/
private theorem paired {p : Nat} (hp : Prime p) (l : List Nat) (nd : l.Nodup)
    (bounds : ∀ x ∈ l, 1 < x ∧ x+1 < p) (mates : ∀ x ∈ l, ∃ y ∈ l, x*y%p = 1) :
    product l % p = 1 := by
  generalize size : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => exact smallMod hp.1
    | cons x xs =>
      obtain ⟨out, tail⟩ := distinctCons.mp nd
      have here : x ∈ x::xs := .head _
      obtain ⟨y, hy, xy⟩ := mates x here
      have yw := (members.mp hy).resolve_left (fun e =>
        noSquare hp (bounds x here).1 (bounds x here).2 (e ▸ xy))
      obtain ⟨nd', len, membership⟩ := eraseSpec tail yw
      have old {z} (hz : z ∈ del y xs) : z ∈ x::xs := .tail _ ((membership _).mp hz).2
      have lt {z} (hz : z ∈ x::xs) : z < p := Nat.lt_trans (Nat.lt_succ_self _) (bounds z hz).2
      have rest := ih (del y xs).length (by
        rw [← size, List.length_cons, ← len]
        exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
        (del y xs) nd' (fun z h => bounds z (old h)) (by
          intro z hz
          obtain ⟨w, hw, zw⟩ := mates z (old hz)
          have hz' := (membership _).mp hz
          have wz : w*z%p = 1 := by rwa [Nat.mul_comm]
          refine ⟨w, (membership _).mpr ⟨?_, (members.mp hw).resolve_left ?_⟩, zw⟩
          · rintro rfl
            have yx : w*x%p = 1 := by rwa [Nat.mul_comm]
            exact out ((same (lt (old hz)) (lt here) wz yx) ▸ hz'.2)
          · rintro rfl
            exact hz'.1 (same (lt (old hz)) (lt hy) wz xy)) rfl
      rw [product, extract yw, ←assoc, Nat.mul_comm (x*y), timesOne (Nat.lt_trans Nat.zero_lt_one hp.1) _ xy,rest]

private noncomputable def middle : Nat → List Nat | 0 => [] | n+1 => (n+2)::middle n

private theorem interval (n x : Nat) : x ∈ middle n ↔ 1 < x ∧ x < n+2 := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨lo, hi⟩; exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    constructor
    · intro v; rcases members.mp v with rfl | z
      · exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ n), Nat.lt_succ_self _⟩
      · obtain ⟨lo,hi⟩:=ih.mp z; exact ⟨lo,Nat.lt_succ_of_lt hi⟩
    · rintro ⟨lo,hi⟩
      if h : x = n+2 then exact members.mpr (.inl h) else exact .tail _ (ih.mpr ⟨lo,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h⟩)

theorem wilson {p : Nat} (hp : Prime p) : factorial (p-1) % p = p-1 := by
  match p with
  | 0 | 1 => have := hp.1; contradiction
  | 2 => decide
  | n+3 =>
    have nd (k : Nat) : (middle k).Nodup := by
      induction k with
      | zero => exact .nil
      | succ k ih => exact distinctCons.mpr ⟨fun h => Nat.lt_irrefl _ ((interval ..).mp h).2, ih⟩
    have values : product (middle n) % (n+3) = 1 := paired hp _ (nd _) (fun x h => by
      obtain ⟨lo,hi⟩ := (interval n x).mp h
      exact ⟨lo, Nat.succ_lt_succ hi⟩) (fun x h => by
      obtain ⟨lo,hi⟩ := (interval n x).mp h
      obtain ⟨y,yl,yh,inv⟩ := inverse hp lo (Nat.succ_lt_succ hi)
      exact ⟨y, (interval ..).mpr ⟨yl, Nat.lt_of_succ_lt_succ yh⟩, inv⟩)
    have prod (k : Nat) : factorial (k+1) = product (middle k) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [factorial, middle, product, ih]
    change ((n+2)*factorial (n+1)) % (n+3) = n+2
    rw [prod,timesOne (Nat.succ_pos _) _ values,smallMod (Nat.lt_succ_self _)]

end Wilson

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

end WordRecoveryBasis

namespace WilsonWords

open WordRecoveryBasis
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

/- A carrier need not be commutative or associative. Reduction is
   tested just in the argument where the old state is fed back. -/
variable {R : Type} {S : Type}

def trajectory (op : R → S → R) (z : R) (u : Nat → S) : Nat → R
  | 0 => z
  | n+1 => op (trajectory op z u n) (u n)

def reduced (f : R → R) (op : R → S → R) (z : R) (u : Nat → S) :=
  trajectory (fun x y => f (op x y)) (f z) u

def Feedback (f : R → R) (op : R → S → R) : Prop :=
  ∀ x y, f (op (f x) y) = f (op x y)

theorem feedback_iff (f : R → R) (op : R → S → R) :
    Feedback f op ↔ ∀ z u n, reduced f op z u n = f (trajectory op z u n) := by
  constructor
  · intro step z u n
    induction n with
    | zero => rfl
    | succ n ih =>
      change f (op (reduced f op z u n) (u n)) = f (op (trajectory op z u n) (u n))
      rw [ih,step _ _]
  · intro all x y
    exact all x (fun _ => y) 1

abbrev width : Nat := 18446744073709551616
abbrev half : UInt64 := 9223372036854775808
abbrev side : Nat := 4294967296

theorem word_bound (x : UInt64) : x.toNat < width := UInt64.toNat_lt x
theorem width_pos : 0 < width := by decide
theorem width_square : side*side=width := by decide

private theorem ifYes {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : p) :
    (if p then x else y) = x := by cases e with | isTrue _ => rfl | isFalse k => exact absurd h k
private theorem ifNo {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : ¬ p) :
    (if p then x else y) = y := by cases e with | isTrue k => exact absurd k h | isFalse _ => rfl

theorem positive_left {a b : Nat} (h : 0 < a*b) : 0<a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact h
  | succ a => exact Nat.succ_pos a

theorem cancel_strict {a b c : Nat} (h : a+c<b+c) : a<b := by
  apply CoinArithmetic.nadd_le_cancel c
  rw [Nat.succ_add]
  exact h

theorem word_plus (x y : UInt64) : (x+y).toNat=(x.toNat+y.toNat)%width := UInt64.toNat_add x y

theorem fits_iff (x : UInt64) (n : Nat) (shadow : x.toNat=n%width) :
    x.toNat=n ↔ n<width := by
  constructor
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (word_bound x)
  · intro h
    exact shadow.trans (modSmall h)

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

end WilsonWords

namespace WilsonWords

def wilsonAddWord (p x y : UInt64) : UInt64 :=
  let room := p-x
  if room ≤ y then y-room else x+y

def wilsonPushWord (p a b c : UInt64) : UInt64 :=
  let twice := wilsonAddWord p c c
  if b < 9223372036854775808 then twice else wilsonAddWord p twice a

def wilsonOctetWord (p a b c : UInt64) : UInt64 :=
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  wilsonPushWord p a b c

def wilsonAdvanceWord (b : UInt64) : UInt64 :=
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  b+b

def wilsonFoldWord (p a b : UInt64) : UInt64 :=
  let c := wilsonOctetWord p a b 0
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  wilsonOctetWord p a b c

def wilsonReduceWord (p a : UInt64) : UInt64 :=
  if p < 2 then 0 else if a < p then a else wilsonFoldWord p 1 a

def wilsonMulWord (p a b : UInt64) : UInt64 :=
  if p < 2 then 0 else wilsonFoldWord p (wilsonReduceWord p a) b

def wilsonCursorWord (p k : UInt64) : UInt64 :=
  if p < 2 then k else if k < p-1 then k+1 else k

def wilsonFactorWord (p k : UInt64) : UInt64 :=
  if p < 2 then 1 else if k < p-1 then k+1 else 1

def wilsonStatusWord (p k r : UInt64) : UInt64 :=
  if p < 2 then 1 else
  if k=p-1 then if r=k then 2 else 1 else 0

def wilsonCheckWord (p x y r : UInt64) : UInt64 :=
  if p=0 then 0 else if wilsonMulWord p x y = r then 1 else 0

def wilsonLaneWord (p : UInt64) : UInt64 :=
  if p=0 then 0 else
  if p ≤ 4294967296 then 1 else wilsonCheckWord p 4294967296 4294967296 0

def wilsonAnyLaneWord (p : UInt64) : UInt64 :=
  wilsonCheckWord p 4294967296 4294967296 0

def wilsonEarlyWord (p k r : UInt64) : UInt64 :=
  if r=0 then 1 else wilsonStatusWord p k r

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis
/- Given canonical arguments, subtracting the remaining room prevents
   overflow. The low projection is separate from the capacity argument. -/
def next (p x y : Nat) : Nat := if p-x ≤ y then y-(p-x) else x+y

theorem next_shadow (p x y : UInt64) (hx : x.toNat ≤ p.toNat) :
    (wilsonAddWord p x y).toNat = next p.toNat x.toNat y.toNat % width := by
  have room := difference p x hx
  unfold wilsonAddWord next
  dsimp only
  cases Nat.lt_or_ge y.toNat (p.toNat-x.toNat) with
  | inr larger =>
    have h : (p-x).toNat ≤ y.toNat := Nat.le_trans (Nat.le_of_eq room) larger
    rw [ifYes _ _ (UInt64.le_iff_toNat_le.mpr h), ifYes _ _ larger,difference _ _ h,room]
    exact (modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (word_bound y))).symm
  | inl lt =>
      have h : ¬ p-x ≤ y := fun v => Nat.not_le_of_lt lt
        (Nat.le_trans (Nat.le_of_eq room.symm) (UInt64.le_iff_toNat_le.mp v))
      rw [ifNo _ _ h, ifNo _ _ (Nat.not_le_of_lt lt),word_plus]

theorem next_correct {p x y : Nat} (hx : x≤p) (hy : y<p) :
    next p x y = (x+y)%p := by
  have room := CoinArithmetic.nsub_add hx
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  unfold next
  split
  next h =>
    have eq : x+y=y-(p-x)+p := by
      calc
        _ = y+x := Nat.add_comm _ _
        _ = (y-(p-x)+(p-x))+x := congrArg (·+x) (CoinArithmetic.nsub_add h).symm
        _ = _ := by rw [Nat.add_assoc,room]
    rw [eq,period _ _ hp]
    exact (modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hy)).symm
  next h =>
    have back : x+y<p := by
      rw [Nat.add_comm]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_not_ge h) x) (Nat.le_of_eq room)
    exact (modSmall back).symm

theorem next_energy {p x y : Nat} (hx : x≤p) (hy : y<p) :
    next p x y < p := by
  rw [next_correct hx hy]
  exact modBound (Nat.lt_of_le_of_lt (Nat.zero_le y) hy) _

theorem next_exact_iff (p x y : UInt64) (hx : x.toNat≤p.toNat) :
    (wilsonAddWord p x y).toNat = next p.toNat x.toNat y.toNat ↔
      next p.toNat x.toNat y.toNat < width := fits_iff _ _ (next_shadow p x y hx)

theorem add_rule {p x y : UInt64} (hx : x.toNat < p.toNat) (hy : y.toNat < p.toNat) :
    (wilsonAddWord p x y).toNat = (x.toNat + y.toNat)%p.toNat := by
  have le := Nat.le_of_lt hx
  exact ((next_exact_iff _ _ _ le).mpr
    (Nat.lt_trans (next_energy le hy) (word_bound p))).trans (next_correct le hy)

theorem add_energy {p x y : UInt64} (hx : x.toNat < p.toNat) (hy : y.toNat < p.toNat) :
    (wilsonAddWord p x y).toNat < p.toNat := by
  rw [add_rule hx hy]
  exact modBound (Nat.lt_of_le_of_lt (Nat.zero_le _) hx) _

theorem push_energy {p a b c : UInt64} (ha : a.toNat<p.toNat) (hc : c.toNat<p.toNat) :
    (wilsonPushWord p a b c).toNat < p.toNat := by
  unfold wilsonPushWord
  dsimp only
  split
  next => exact add_energy hc hc
  next => exact add_energy (add_energy hc hc) ha

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis
/- Input b contains i·d with d·2^n equal to the word capacity. -/
def accumulate (p a : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0,_,c => c
  | n+1,b,c => accumulate p a n (b+b) (wilsonPushWord p a b c)

theorem low_case {p a b c : UInt64} (hc : c.toNat<p.toNat)
    (lt : b<half) (t z : Nat) :
    ((wilsonPushWord p a b c).toNat*t+a.toNat*z)%p.toNat =
      (c.toNat*(t+t)+a.toNat*z)%p.toNat := by
  have ht := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  unfold wilsonPushWord
  dsimp only
  rw [ifYes _ _ lt,add_rule hc hc,←addReduce _ _ _ ht,mulReduce _ _ _ ht,
      addReduce _ _ _ ht,CoinArithmetic.nadd_mul,Nat.mul_add]

theorem upper_case {p a b c : UInt64} (ha : a.toNat<p.toNat) (hc : c.toNat<p.toNat)
    (le : ¬b<half) (t z : Nat) :
    ((wilsonPushWord p a b c).toNat*t+a.toNat*z)%p.toNat =
      (c.toNat*(t+t)+a.toNat*(t+z))%p.toNat := by
  have ht := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  unfold wilsonPushWord
  dsimp only
  rw [ifNo _ _ le,add_rule (add_energy hc hc) ha,add_rule hc hc,addReduce _ _ _ ht,
      ←addReduce _ _ _ ht,mulReduce _ _ _ ht,addReduce _ _ _ ht,
      CoinArithmetic.nadd_mul,CoinArithmetic.nadd_mul,Nat.mul_add,Nat.mul_add,
      Nat.add_assoc (c.toNat*t+c.toNat*t)]

theorem half_unique {h : Nat} (p : h+h=width) : h=half.toNat := by
  have eq : h*2=half.toNat*2 := by rw [Nat.mul_two,p];rfl
  rw [Nat.mul_comm h,Nat.mul_comm half.toNat] at eq
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq) (by decide))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq.symm) (by decide))

theorem accumulate_rule (p a b c : UInt64) (n i d : Nat)
    (ha : a.toNat<p.toNat) (hc : c.toNat<p.toNat)
    (limit : i<2^n) (span : d*2^n=width) (bits : b.toNat=d*i) :
    (accumulate p a n b c).toNat = (c.toNat*2^n+a.toNat*i)%p.toNat := by
  induction n generalizing b c i d with
  | zero =>
    have zero := Nat.eq_zero_of_le_zero (show i≤0 from Nat.le_of_lt_succ limit)
    rw [zero,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one]
    exact (modSmall hc).symm
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two] at span limit ⊢
    rw [Nat.mul_add] at span
    have mid := half_unique span
    have ds : (d+d)*2^n=width := (CoinArithmetic.nadd_mul _ _ _).trans span
    have boost (k : Nat) (lt : k < 2^n) : (d+d)*k<width := by
      have pos := positive_left (show 0<(d+d)*2^n by rw [ds];exact width_pos)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt pos) (Nat.le_of_eq ds)
    change (accumulate p a n (b+b) (wilsonPushWord p a b c)).toNat = _
    have live := push_energy (b:=b) ha hc
    cases Nat.lt_or_ge i (2^n) with
    | inl below =>
      have dia : b<half := by
        change b.toNat<half.toNat
        rw [bits,←mid]
        exact Nat.mul_lt_mul_of_pos_left below (positive_left
          (show 0<d*2^n by rw [mid];exact (by decide : 0<half.toNat)))
      have carry : (b+b).toNat=(d+d)*i := by
        rw [word_plus,bits,←CoinArithmetic.nadd_mul]
        exact modSmall (boost _ below)
      exact (ih _ _ _ _ live below ds carry).trans (low_case hc dia _ _)
    | inr above =>
      let k := i-2^n
      have back : k+2^n=i := CoinArithmetic.nsub_add above
      have below : k<2^n := cancel_strict (Nat.lt_of_le_of_lt (Nat.le_of_eq back) limit)
      have dia : ¬b<half := by
        change ¬b.toNat<half.toNat
        rw [bits,←mid]
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left d above)
      have carry : (b+b).toNat=(d+d)*k := by
        rw [word_plus,bits,←CoinArithmetic.nadd_mul,←back,Nat.mul_add,ds,period _ _ width_pos]
        exact modSmall (boost _ below)
      have ok := (ih _ _ _ _ live below ds carry).trans (upper_case ha hc dia _ _)
      rw [Nat.add_comm (2^n) k,back] at ok
      exact ok

theorem octet_step (p a b c : UInt64) (n : Nat) :
    accumulate p a (n+8) b c =
      accumulate p a n (wilsonAdvanceWord b) (wilsonOctetWord p a b c) := by
  iterate 8 rw [accumulate]
  rfl

theorem fold_unroll (p a b : UInt64) :
    accumulate p a 64 b 0 = wilsonFoldWord p a b := by
  iterate 8 rw [octet_step]
  rfl

theorem fold_rule (p a b : UInt64) (ha : a.toNat < p.toNat) :
    (wilsonFoldWord p a b).toNat = (a.toNat*b.toNat)%p.toNat := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have rule := accumulate_rule p a b 0 64 b.toNat 1 ha hp (word_bound b)
    (by decide) (Nat.one_mul _).symm
  rw [fold_unroll] at rule
  change _ = (0*2^64+a.toNat*b.toNat)%p.toNat at rule
  rw [Nat.zero_mul,Nat.zero_add] at rule
  exact rule

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis
/- p=0 denotes an invalid modulus. Its transducer returns zero.
   The total arithmetic specification uses modulus 1 at that input. -/
def modulus (p : UInt64) : Nat := if p<2 then 1 else p.toNat

theorem not_small {p : UInt64} (h : ¬p<2) : 1<p.toNat :=
  Nat.le_of_not_gt (fun k => h (UInt64.lt_iff_toNat_lt.mpr k))

theorem mod_live (p : UInt64) : 0<modulus p := by
  unfold modulus
  split
  next => exact Nat.succ_pos _
  next h => exact Nat.lt_trans (Nat.succ_pos _) (not_small h)

theorem mod_real {p : UInt64} (h : 0<p.toNat) : modulus p=p.toNat := by
  unfold modulus
  split
  next small =>
    have t : p.toNat<2 := UInt64.lt_iff_toNat_lt.mp small
    exact Nat.le_antisymm h (Nat.le_of_lt_succ t)
  next => rfl

theorem mod_word (p : UInt64) : modulus p<width := by
  unfold modulus
  split
  next => exact (by decide : 1<width)
  next => exact word_bound p

theorem reset (x : Nat) : x%1=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (modBound (Nat.succ_pos 0) x))

theorem reduce_rule (p x : UInt64) :
    (wilsonReduceWord p x).toNat = x.toNat%modulus p := by
  unfold wilsonReduceWord
  split
  next small =>
    unfold modulus
    rw [ifYes _ _ small,reset]
    rfl
  next hp =>
    unfold modulus
    rw [ifNo _ _ hp]
    split
    next hx => exact (modSmall (UInt64.lt_iff_toNat_lt.mp hx)).symm
    next =>
      have t := fold_rule p 1 x (not_small hp)
      change _=(1*x.toNat)%p.toNat at t
      rw [Nat.one_mul] at t
      exact t

theorem product_rule (p x y : UInt64) :
    (wilsonMulWord p x y).toNat=(x.toNat*y.toNat)%modulus p := by
  unfold wilsonMulWord
  split
  next small =>
    unfold modulus
    rw [ifYes _ _ small,reset]
    rfl
  next hp =>
    have e : modulus p = p.toNat := ifNo _ _ hp
    have ha : (wilsonReduceWord p x).toNat < p.toNat :=
      Nat.lt_of_lt_of_le (show (wilsonReduceWord p x).toNat<modulus p by
        rw [reduce_rule];exact modBound (mod_live p) _) (Nat.le_of_eq e)
    have pos := Nat.lt_of_lt_of_le (mod_live p) (Nat.le_of_eq e)
    rw [fold_rule _ _ _ ha,reduce_rule,e,mulReduce _ _ _ pos]

theorem check_iff (p x y r : UInt64) :
    wilsonCheckWord p x y r=1 ↔ 0<p.toNat ∧ (x.toNat*y.toNat)%p.toNat=r.toNat := by
  unfold wilsonCheckWord
  split
  next h =>
    rw [h]
    exact ⟨fun no => False.elim ((by decide : (0:UInt64)≠1) no),
           fun k => False.elim (Nat.lt_irrefl 0 k.1)⟩
  next nz =>
    have pos : 0<p.toNat := Nat.pos_of_ne_zero (fun e => nz (UInt64.toNat_inj.mp e))
    have value := product_rule p x y
    rw [mod_real pos] at value
    split
    next yes => exact ⟨fun _ => ⟨pos,value.symm.trans (UInt64.toNat_inj.mpr yes)⟩,fun _ => rfl⟩
    next no =>
      exact ⟨fun h => False.elim ((by decide : (0:UInt64)≠1) h),
             fun k => False.elim (no (UInt64.toNat_inj.mp (value.trans k.2)))⟩

def Energy (p z r : Nat) : Prop := r<p ∧ ∃ q, r+q*p=z

theorem energy_iff {p : Nat} (hp : 0<p) (z r : Nat) :
    Energy p z r ↔ r=z%p := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h.2
    rw [←hq,periods _ _ _ hp,modSmall h.1]
  · intro e
    rw [e]
    exact ⟨modBound hp _,rebuild hp _⟩

def command (u : Nat → UInt64) (n : Nat) : Nat := (u n).toNat

def observe (p z : UInt64) (u : Nat → UInt64) :=
  trajectory (wilsonMulWord p) (wilsonReduceWord p z) u

def genuine (z : UInt64) (u : Nat → UInt64) : Nat → Nat :=
  trajectory (·*·) z.toNat (command u)

theorem trajectory_rule (p z : UInt64) (u : Nat → UInt64) (n : Nat) :
    (observe p z u n).toNat=genuine z u n % modulus p := by
  have bridge : (observe p z u n).toNat=
      reduced (·%modulus p) (·*·) z.toNat (command u) n := by
    induction n with
    | zero => exact reduce_rule p z
    | succ n ih =>
      change (wilsonMulWord p (observe p z u n) (u n)).toNat =
        (reduced (·%modulus p) (·*·) z.toNat (command u) n * (u n).toNat)%modulus p
      rw [product_rule,ih]
  exact bridge.trans ((feedback_iff (·%modulus p) (·*·)).mp
    (fun x y => mulReduce x y _ (mod_live p)) _ _ _)

theorem trajectory_energy (p z : UInt64) (u : Nat → UInt64) (n : Nat) :
    Energy (modulus p) (genuine z u n) (observe p z u n).toNat :=
  (energy_iff (mod_live p) _ _).mpr (trajectory_rule p z u n)

theorem all_times_iff (p : UInt64) (readout : UInt64 → (Nat → UInt64) → Nat → UInt64) :
    (∀ z u n, Energy (modulus p) (genuine z u n) (readout z u n).toNat) ↔
    (∀ z u n, readout z u n=observe p z u n) := by
  constructor
  · intro e z u n
    exact UInt64.toNat_inj.mp (((energy_iff (mod_live p) _ _).mp (e z u n)).trans
      (trajectory_rule p z u n).symm)
  · intro correct z u n
    rw [correct]
    exact trajectory_energy p z u n

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis Wilson

theorem divisor_le {d a : Nat} (q : d ∣ a) (h : 0<a) : d≤a := by
  obtain ⟨b,e⟩ := q
  rw [e] at h ⊢
  cases b with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ b => rw [Nat.mul_succ];exact Nat.le_add_left _ _

theorem divisor_pos {d a : Nat} (q : d ∣ a) (h : 0<a) : 0<d := by
  obtain ⟨b,e⟩ := q
  exact positive_left (Nat.lt_of_lt_of_le h (Nat.le_of_eq e))

theorem divisor_one {d : Nat} (q : d ∣ 1) : d=1 :=
  Nat.le_antisymm (divisor_le q (by decide)) (divisor_pos q (by decide))

theorem divide_mul {d b : Nat} (n : Nat) (h : d ∣ b) : d ∣ n*b := by
  obtain ⟨t,e⟩ := h
  exact ⟨n*t,by rw [e,CoinArithmetic.nmul_left_comm]⟩

theorem divide_rest {d b c : Nat} (hd : 0<d) (h : d ∣ b+c) (hb : d ∣ b) : d ∣ c := by
  obtain ⟨s,e⟩ := h
  obtain ⟨t,u⟩ := hb
  have ts : t≤s := Nat.le_of_mul_le_mul_left (by rw [←u,←e];exact Nat.le_add_right b c) hd
  refine ⟨s-t,CoinArithmetic.nadd_cancel b ?_⟩
  rw [Nat.add_comm c,e,u,←Nat.mul_add,CoinArithmetic.nsub_add ts]

theorem divide_drop {d p n : Nat} (hp : 0<p) (dp : d ∣ p) (dn : d ∣ n) :
    d ∣ n%p := by
  obtain ⟨q,hq⟩ := rebuild hp n
  exact divide_rest (divisor_pos dp hp) (show d ∣ q*p+n%p by rw [Nat.add_comm,hq];exact dn)
    (divide_mul _ dp)

theorem divide_iff {p n : Nat} (hp : 0<p) : p ∣ n ↔ n%p=0 := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := h
    rw [e,Nat.mul_comm,←Nat.zero_add (q*p),periods _ _ _ hp]
    rfl
  · intro eq
    obtain ⟨q,hq⟩ := rebuild hp n
    exact ⟨q,by rw [eq,Nat.zero_add,Nat.mul_comm] at hq; exact hq.symm⟩

theorem divides_factorial {d : Nat} (hd : 0<d) (n : Nat) (le : d≤n) :
    d ∣ factorial n := by
  induction n with
  | zero => exact False.elim (Nat.not_le_of_lt hd le)
  | succ n ih =>
    rw [factorial]
    cases Nat.lt_or_eq_of_le le with
    | inl t => exact divide_mul _ (ih (Nat.le_of_lt_succ t))
    | inr e => rw [e];exact Nat.dvd_mul_right _ _

theorem factorial_nonzero {p : Nat} (hp : Prime p) (k : Nat) (hk : k<p) :
    factorial k % p ≠ 0 := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0<2) hp.1
  induction k with
  | zero =>
    rw [factorial,modSmall (show 1<p from hp.1)]
    exact (by decide : (1:Nat)≠0)
  | succ k ih =>
    intro h
    rw [factorial] at h
    cases prime_divides_product hp ((divide_iff pos).mpr h) with
    | inl div => exact Nat.not_le_of_lt hk (divisor_le div (Nat.succ_pos k))
    | inr div => exact ih (Nat.lt_trans (Nat.lt_succ_self k) hk) ((divide_iff pos).mp div)

theorem wilson_iff (p : Nat) :
    Prime p ↔ 2≤p ∧ factorial (p-1)%p=p-1 := by
  constructor
  · intro h
    exact ⟨h.1,wilson h⟩
  · intro h
    have pos := Nat.lt_of_lt_of_le (by decide : 0<2) h.1
    refine ⟨h.1,?_⟩
    intro d div
    cases Nat.lt_or_eq_of_le (divisor_le div pos) with
    | inr eq => exact Or.inr eq
    | inl lt =>
      have hd := divisor_pos div pos
      have right := divide_drop pos div (divides_factorial hd (p-1) (Nat.le_pred_of_lt lt))
      rw [h.2] at right
      exact Or.inl (divisor_one (divide_rest hd
        (show d ∣ (p-1)+1 by rw [CoinArithmetic.nsub_add pos];exact div) right))

theorem wilson_reject {p : Nat} (h : 2≤p) :
    ¬Prime p ↔ factorial (p-1)%p ≠ p-1 := by
  exact ⟨fun no eq => no ((wilson_iff _).mpr ⟨h,eq⟩), fun neq hp => neq (wilson hp)⟩

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis Wilson

def Low (p z : Nat) : Prop := (z%width)%p=z%p

theorem residual_iff {p : Nat} (hp : 0<p) (a b : Nat) :
    a%p=(a+b)%p ↔ p ∣ b := by
  constructor
  · intro eq
    obtain ⟨i,u⟩ := rebuild hp a
    obtain ⟨j,v⟩ := rebuild hp (a+b)
    rw [←eq] at v
    have est : j*p = i*p+b := by
      apply CoinArithmetic.nadd_cancel (a%p)
      rw [Nat.add_comm (j*p),v,Nat.add_comm (i*p+b),←Nat.add_assoc,u]
    exact divide_rest hp (show p∣i*p+b by rw [←est];exact Nat.dvd_mul_left _ _)
      (Nat.dvd_mul_left _ _)
  · intro h
    obtain ⟨i,e⟩ := h
    rw [e,Nat.mul_comm p i,periods _ _ _ hp]

theorem low_iff {p lo hi z : Nat} (hp : 0<p) (hlo : lo<width) (h : lo+hi*width=z) :
    Low p z ↔ p ∣ hi*width := by
  have eq := residual_iff hp lo (hi*width)
  unfold Low
  rw [←h,periods _ _ _ width_pos,modSmall hlo]
  exact eq

theorem low_exact {p : Nat} (hp : 0<p) (q : p ∣ width) (z : Nat) : Low p z := by
  obtain ⟨i,h⟩ := rebuild width_pos z
  exact (low_iff hp (modBound width_pos _) h).mpr (divide_mul _ q)

theorem low_small {p z : Nat} (h : z<width) : Low p z := by
  unfold Low
  rw [modSmall h]

def Canonical (p : Nat) : Prop := ∀ x y, x<p → y<p → Low p (x*y)
def LeftCanonical (p : Nat) : Prop := ∀ x y, x<p → y<width → Low p (x*y)
def Arbitrary (p : Nat) : Prop := ∀ x y, x<width → y<width → Low p (x*y)

theorem low_width_iff {p : Nat} (hp : 0<p) : Low p width ↔ p∣width := by
  have t := low_iff hp width_pos (show 0+1*width=width by rw [Nat.one_mul,Nat.zero_add])
  rw [Nat.one_mul] at t
  exact t

theorem canonical_iff {p : Nat} (hp : 0<p) :
    Canonical p ↔ p≤side ∨ p∣width := by
  constructor
  · intro all
    cases Nat.lt_or_ge side p with
    | inr h => exact Or.inl h
    | inl h =>
      have q := all side side h h
      rw [width_square] at q
      exact Or.inr ((low_width_iff hp).mp q)
  · intro h x y hx hy
    cases h with
    | inr div => exact low_exact hp div _
    | inl small =>
      apply low_small
      have up := Nat.mul_le_mul_right y (Nat.le_of_lt (Nat.lt_of_lt_of_le hx small))
      have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hy small) (by decide : 0<side)
      exact Nat.lt_of_le_of_lt up (Nat.lt_of_lt_of_le lt (Nat.le_of_eq width_square))

theorem left_iff {p : Nat} (hp : 0<p) : LeftCanonical p ↔ p∣width := by
  constructor
  · intro all
    cases Nat.lt_or_ge 2 p with
    | inl lt =>
      have q := all 2 half.toNat lt (word_bound half)
      exact (low_width_iff hp).mp q
    | inr le =>
      cases Nat.lt_or_eq_of_le le with
      | inr two => rw [two];exact ⟨half.toNat,rfl⟩
      | inl one =>
        have eq := Nat.le_antisymm (Nat.le_of_lt_succ one) hp
        rw [eq]
        exact ⟨width,(Nat.one_mul _).symm⟩
  · intro div x y _ _
    exact low_exact hp div _

theorem arbitrary_iff {p : Nat} (hp : 0<p) : Arbitrary p ↔ p∣width := by
  constructor
  · intro all
    have q := all side side (by decide) (by decide)
    rw [width_square] at q
    exact (low_width_iff hp).mp q
  · intro div x y _ _
    exact low_exact hp div _

theorem detector (p : UInt64) :
    wilsonAnyLaneWord p=1 ↔ 0<p.toNat ∧ p.toNat ∣ width := by
  unfold wilsonAnyLaneWord
  have h := check_iff p 4294967296 4294967296 0
  change _ ↔ 0<p.toNat ∧ width%p.toNat=0 at h
  exact ⟨fun eq => ⟨(h.mp eq).1, (divide_iff (h.mp eq).1).mpr (h.mp eq).2⟩,
         fun v => h.mpr ⟨v.1,(divide_iff v.1).mp v.2⟩⟩

theorem certified_any (p : UInt64) :
    wilsonAnyLaneWord p=1 ↔ 0<p.toNat ∧ Arbitrary p.toNat :=
  ⟨fun h => ⟨((detector _).mp h).1,(arbitrary_iff ((detector _).mp h).1).mpr
    ((detector _).mp h).2⟩,
    fun v => (detector _).mpr ⟨v.1,(arbitrary_iff v.1).mp v.2⟩⟩

theorem certified_left (p : UInt64) :
    wilsonAnyLaneWord p=1 ↔ 0<p.toNat ∧ LeftCanonical p.toNat :=
  ⟨fun h => ⟨((detector _).mp h).1,(left_iff ((detector _).mp h).1).mpr
    ((detector _).mp h).2⟩,
    fun v => (detector _).mpr ⟨v.1,(left_iff v.1).mp v.2⟩⟩

theorem certified_lane (p : UInt64) :
    wilsonLaneWord p=1 ↔ 0<p.toNat ∧ Canonical p.toNat := by
  unfold wilsonLaneWord
  split
  next h =>
    rw [h]
    exact ⟨fun e => False.elim ((by decide : (0:UInt64)≠1) e),
           fun k => False.elim (Nat.lt_irrefl 0 k.1)⟩
  next nz =>
    have hp : 0<p.toNat := Nat.pos_of_ne_zero (fun e => nz (UInt64.toNat_inj.mp e))
    split
    next small =>
      exact ⟨fun _ => ⟨hp,(canonical_iff hp).mpr
        (Or.inl (UInt64.le_iff_toNat_le.mp small))⟩,fun _ => rfl⟩
    next large =>
      constructor
      · intro h
        exact ⟨hp,(canonical_iff hp).mpr (Or.inr ((detector _).mp h).2)⟩
      · intro h
        cases (canonical_iff hp).mp h.2 with
        | inl small => exact False.elim (large (UInt64.le_iff_toNat_le.mpr small))
        | inr div => exact (detector p).mpr ⟨hp,div⟩

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis Wilson

theorem word_low {p x y : UInt64} (h : 0<p.toNat) :
    wilsonReduceWord p (x*y) = wilsonMulWord p x y ↔
      Low p.toNat (x.toNat*y.toNat) := by
  have law := (UInt64.toNat_inj (a:=wilsonReduceWord p (x*y)) (b:=wilsonMulWord p x y)).symm
  rw [reduce_rule,product_rule,mod_real h,UInt64.toNat_mul] at law
  exact law

theorem reduced_shortcut {p x y : UInt64} (gate : wilsonLaneWord p=1)
    (hx : x.toNat<p.toNat) (hy : y.toNat<p.toNat) :
    wilsonReduceWord p (x*y) = wilsonMulWord p x y :=
  (word_low ((certified_lane _).mp gate).1).mpr (((certified_lane _).mp gate).2 _ _ hx hy)

theorem any_shortcut {p x y : UInt64} (gate : wilsonAnyLaneWord p=1) :
    wilsonReduceWord p (x*y) = wilsonMulWord p x y :=
  (word_low ((certified_any _).mp gate).1).mpr
    (((certified_any _).mp gate).2 _ _ (word_bound x) (word_bound y))

theorem lifted_divisor {p : Nat} (h : Prime p) (gt : 2<p) (n : Nat) :
    ¬p ∣ 2^n := by
  induction n with
  | zero =>
    intro d
    have le := divisor_le d (Nat.two_pow_pos _)
    exact Nat.not_le_of_lt (Nat.lt_trans (by decide : 1<2) gt) le
  | succ n ih =>
    rw [Nat.pow_succ]
    intro d
    cases prime_divides_product h d with
    | inl t => exact ih t
    | inr t => exact Nat.not_le_of_lt gt (divisor_le t (by decide))

theorem odd_criterion {p x y : Nat} (h : Prime p) (gt : 2<p) (a : x<p) (b : y<width) :
    Low p (x*y) ↔ x*y<width := by
  constructor
  · intro l
    have hp := Nat.lt_trans (by decide : 0<2) gt
    obtain ⟨q,hq⟩ := rebuild width_pos (x*y)
    have div := (low_iff hp (modBound width_pos _) hq).mp l
    cases prime_divides_product h div with
    | inr d => exact False.elim (lifted_divisor h gt 64 d)
    | inl d =>
      cases q with
      | zero =>
        rw [Nat.zero_mul,Nat.add_zero] at hq
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq hq.symm) (modBound width_pos _)
      | succ q =>
        have le := Nat.mul_le_mul_right width (divisor_le d (Nat.succ_pos q))
        have v := Nat.le_trans le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hq))
        have lo := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt a))
          (Nat.mul_lt_mul_of_pos_left b hp)
        exact False.elim (Nat.not_le_of_lt lo v)
  · exact low_small

theorem composite_control :
    ∃ p x y : Nat, 2<p ∧ p<width ∧ x<p ∧ y<p ∧ width≤x*y ∧ Low p (x*y) := by
  refine ⟨13835058055282163712,4294967296,12884901888,by decide,by decide,by decide,
    by decide,by decide,?_⟩
  exact (low_iff (by decide : 0<13835058055282163712) width_pos
    (by decide : 0+3*width=4294967296*12884901888)).mpr ⟨4,by decide⟩

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis Wilson

def position (p n : Nat) : Nat := if n<p-1 then n else p-1

theorem at_start (p : Nat) : position p 0=0 := by
  unfold position
  split
  next => rfl
  next no => exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt no)

theorem at_end {p n : Nat} (h : p-1≤n) : position p n=p-1 :=
  ifNo _ _ (Nat.not_lt_of_ge h)

theorem before_end {p n : Nat} (h : n<p-1) : position p n=n :=
  ifYes _ _ h

theorem works {p n : Nat} (h : n<p-1) : position p (n+1)=n+1 := by
  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with
  | inl t => exact before_end t
  | inr e => exact (at_end (Nat.le_of_eq e.symm)).trans e.symm

theorem stops {p n : Nat} (h : p-1≤n) : position p (n+1)=p-1 :=
  at_end (Nat.le_trans h (Nat.le_succ n))

theorem below_modulus {p : Nat} (hp : 0<p) (n : Nat) : position p n < p := by
  have t := Nat.sub_lt hp (Nat.succ_pos 0)
  unfold position
  split
  next lt => exact Nat.lt_trans lt t
  next => exact t

theorem first_iff (p n : Nat) : position p n=p-1 ↔ p-1≤n := by
  constructor
  · intro h
    cases Nat.lt_or_ge n (p-1) with
    | inr le => exact le
    | inl lt => exact Nat.le_of_eq (h.symm.trans (before_end lt))
  · exact at_end

theorem short_modulus {p : UInt64} (small : p<2) : p.toNat-1=0 := by
  have le : p.toNat≤1 := Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp small)
  cases Nat.lt_or_eq_of_le le with
  | inl lt => rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)]
  | inr eq => rw [eq]

theorem endpoint {p : UInt64} (live : ¬p<2) : (p-1).toNat=p.toNat-1 :=
  difference _ _ (Nat.le_trans (by decide : 1≤2) (not_small live))

theorem increasing {p k : UInt64} (live : ¬p<2) (lt : k.toNat<p.toNat-1) :
    k<p-1 :=
  UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (endpoint live).symm))

theorem fixed {p k : UInt64} (live : ¬p<2) (eq : k.toNat=p.toNat-1) :
    k=p-1 := UInt64.toNat_inj.mp (eq.trans (endpoint live).symm)

theorem cursor_step {p k : UInt64} {n : Nat} (atn : k.toNat=position p.toNat n) :
    (wilsonCursorWord p k).toNat = position p.toNat (n+1) ∧
    factorial (position p.toNat n)*(wilsonFactorWord p k).toNat =
      factorial (position p.toNat (n+1)) := by
  cases Nat.lt_or_ge n (p.toNat-1) with
  | inl before =>
    unfold wilsonCursorWord wilsonFactorWord
    have live : ¬ p<2 := fun small => Nat.not_lt_zero _
      (Nat.lt_of_lt_of_le before (Nat.le_of_eq (short_modulus small)))
    have eq := atn.trans (before_end before)
    have lt := increasing live (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) before)
    have add : (k+1).toNat=n+1 := by
      rw [word_plus,eq]
      exact modSmall (Nat.lt_of_le_of_lt
        (Nat.le_trans before (Nat.sub_le _ _)) (word_bound p))
    rw [ifNo _ _ live,ifNo _ _ live,ifYes _ _ lt,ifYes _ _ lt,add,
        before_end before,works before]
    exact ⟨rfl,Nat.mul_comm _ _⟩
  | inr done =>
    have eq := atn.trans (at_end done)
    have noFact : wilsonFactorWord p k=1 := by
      unfold wilsonFactorWord
      split
      next => rfl
      next live =>
        rw [fixed live eq]
        exact ifNo _ _ (fun less => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp less))
    have noNext : wilsonCursorWord p k=k := by
      unfold wilsonCursorWord
      split
      next => rfl
      next live =>
        rw [fixed live eq]
        exact ifNo _ _ (fun less => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp less))
    rw [noNext,noFact,at_end done,stops done]
    exact ⟨eq,Nat.mul_one _⟩

end WilsonWords

namespace WilsonWords
open Wilson WordRecoveryBasis
abbrev State := UInt64 × UInt64

def tick (p : UInt64) (s : State) : State :=
  (wilsonCursorWord p s.1, wilsonMulWord p s.2 (wilsonFactorWord p s.1))

def machine (p : UInt64) : Nat → State
  | 0 => (0,wilsonReduceWord p 1)
  | n+1 => tick p (machine p n)

def Tracks (p : UInt64) (n : Nat) (s : State) : Prop :=
  s.1.toNat=position p.toNat n ∧
  s.2.toNat=factorial (position p.toNat n)%modulus p

def Conserves (p : UInt64) (n : Nat) (s : State) : Prop :=
  s.1.toNat=position p.toNat n ∧ Energy (modulus p) (factorial s.1.toNat) s.2.toNat

theorem conservation_iff (p : UInt64) (n : Nat) (s : State) :
    Conserves p n s ↔ Tracks p n s := by
  constructor
  · intro h
    have e := (energy_iff (mod_live p) _ _).mp h.2
    rw [h.1] at e
    exact ⟨h.1,e⟩
  · intro h
    exact ⟨h.1,(energy_iff (mod_live p) _ _).mpr (by rw [h.1];exact h.2)⟩

theorem preserves {p : UInt64} {n : Nat} {s : State} (h : Conserves p n s) :
    Conserves p (n+1) (tick p s) := by
  have c := cursor_step h.1
  apply (conservation_iff _ _ _).mpr
  refine ⟨c.1,?_⟩
  change (wilsonMulWord p s.2 (wilsonFactorWord p s.1)).toNat = _
  rw [product_rule,((conservation_iff _ _ _).mp h).2,mulReduce _ _ _ (mod_live p),c.2]

theorem invariant (p : UInt64) (n : Nat) : Conserves p n (machine p n) := by
  induction n with
  | zero =>
    apply (conservation_iff _ _ _).mpr
    unfold Tracks
    rw [at_start]
    exact ⟨rfl,reduce_rule p 1⟩
  | succ n ih => exact preserves ih

theorem tracked (p : UInt64) (n : Nat) : Tracks p n (machine p n) :=
  (conservation_iff _ _ _).mp (invariant p n)

theorem true_state {p : UInt64} (h : 0<p.toNat) (n : Nat) :
    (machine p n).1.toNat=position p.toNat n ∧
    (machine p n).2.toNat=factorial (position p.toNat n)%p.toNat := by
  have eq := (tracked p n).2
  rw [mod_real h] at eq
  exact ⟨(tracked p n).1,eq⟩

theorem held (p : UInt64) {i j : Nat} (hi : p.toNat-1≤i) (hj : p.toNat-1≤j) :
    machine p i = machine p j := by
  have eq := (at_end hi).trans (at_end hj).symm
  have f := (tracked p i).1
  have g := (tracked p i).2
  rw [eq] at f g
  exact Prod.ext (UInt64.toNat_inj.mp (f.trans (tracked p j).1.symm))
    (UInt64.toNat_inj.mp (g.trans (tracked p j).2.symm))

theorem factor_small {p : UInt64} (hp : 1<p.toNat) (n : Nat) :
    (wilsonFactorWord p (machine p n).1).toNat < p.toNat := by
  have pos := Nat.lt_trans (Nat.succ_pos 0) hp
  have live : ¬p<2 := fun hk => Nat.not_lt_of_ge hp (UInt64.lt_iff_toNat_lt.mp hk)
  unfold wilsonFactorWord
  rw [ifNo _ _ live]
  split
  next v =>
    have bound := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp v)
      (Nat.le_of_eq (endpoint live))
    have cap : (machine p n).1.toNat+1<p.toNat :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt bound) (Nat.sub_lt pos (Nat.succ_pos _))
    rw [word_plus]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (modSmall (Nat.lt_trans cap (word_bound p)))) cap
  next => exact hp

theorem every_shortcut {p : UInt64} (hp : 1<p.toNat) (gate : wilsonLaneWord p=1) (n : Nat) :
    wilsonReduceWord p ((machine p n).2 * wilsonFactorWord p (machine p n).1) =
      (machine p (n+1)).2 := by
  have t := (invariant p n).2.1
  rw [mod_real (Nat.lt_trans (Nat.succ_pos 0) hp)] at t
  exact reduced_shortcut gate t (factor_small hp n)

end WilsonWords

namespace WilsonWords
open Wilson

def status (p : UInt64) (n : Nat) :=
  wilsonStatusWord p (machine p n).1 (machine p n).2

def early (p : UInt64) (n : Nat) :=
  wilsonEarlyWord p (machine p n).1 (machine p n).2

theorem pending {p : UInt64} {n : Nat} (h : n<p.toNat-1) : status p n=0 := by
  have live : ¬ p<2 := fun small => Nat.not_lt_zero _
    (Nat.lt_of_lt_of_le h (Nat.le_of_eq (short_modulus small)))
  have diff : (machine p n).1≠p-1 := by
    intro e
    have eq := (UInt64.toNat_inj.mpr e).trans (endpoint live)
    exact Nat.not_le_of_lt h ((first_iff _ _).mp (((tracked _ n).1.symm).trans eq))
  unfold status wilsonStatusWord
  rw [ifNo _ _ live,ifNo _ _ diff]

theorem residue_test {p : UInt64} {n : Nat} (live : ¬p<2) (done : p.toNat-1≤n) :
    (machine p n).2=(machine p n).1 ↔ Prime p.toNat := by
  have hp := not_small live
  have pos := Nat.lt_trans (Nat.succ_pos 0) hp
  have eq := (UInt64.toNat_inj (a:=(machine p n).2) (b:=(machine p n).1)).symm
  rw [(true_state pos n).2,(tracked p n).1,at_end done] at eq
  exact ⟨fun h => (wilson_iff _).mpr ⟨hp,eq.mp h⟩,fun h => eq.mpr (wilson h)⟩

theorem report_prime {p : UInt64} {n : Nat} (done : p.toNat-1≤n)
    (yes : Prime p.toNat) : status p n=2 := by
  have live : ¬p<2 := fun h => Nat.not_lt_of_ge yes.1 (UInt64.lt_iff_toNat_lt.mp h)
  have last := fixed live ((tracked p n).1.trans (at_end done))
  unfold status wilsonStatusWord
  rw [ifNo _ _ live,ifYes _ _ last,ifYes _ _ ((residue_test live done).mpr yes)]

theorem report_other {p : UInt64} {n : Nat} (done : p.toNat-1≤n)
    (no : ¬Prime p.toNat) : status p n=1 := by
  unfold status wilsonStatusWord
  split
  next => rfl
  next live =>
    have last := fixed live ((tracked p n).1.trans (at_end done))
    rw [ifYes _ _ last,ifNo _ _ (fun h => no ((residue_test live done).mp h))]

theorem completion {p : UInt64} {n : Nat} (done : p.toNat-1≤n) :
    (status p n=2 ∧ Prime p.toNat) ∨ (status p n=1 ∧ ¬Prime p.toNat) := by
  by_cases small : p<2
  · have no : ¬Prime p.toNat := fun yes => Nat.not_lt_of_ge yes.1 (UInt64.lt_iff_toNat_lt.mp small)
    exact Or.inr ⟨report_other done no,no⟩
  · by_cases eq : (machine p n).2=(machine p n).1
    · have yes := (residue_test small done).mp eq
      exact Or.inl ⟨report_prime done yes,yes⟩
    · have no : ¬Prime p.toNat := fun yes => eq ((residue_test small done).mpr yes)
      exact Or.inr ⟨report_other done no,no⟩

theorem prime_iff (p : UInt64) (n : Nat) :
    status p n=2 ↔ p.toNat-1≤n ∧ Prime p.toNat := by
  constructor
  · intro yes
    cases Nat.lt_or_ge n (p.toNat-1) with
    | inl t => exact False.elim ((by decide : (0:UInt64)≠2) ((pending t).symm.trans yes))
    | inr d =>
      cases completion d with
      | inl h => exact ⟨d,h.2⟩
      | inr h => exact False.elim ((by decide : (1:UInt64)≠2) (h.1.symm.trans yes))
  · intro h
    exact report_prime h.1 h.2

theorem other_iff (p : UInt64) (n : Nat) :
    status p n=1 ↔ p.toNat-1≤n ∧ ¬Prime p.toNat := by
  constructor
  · intro no
    cases Nat.lt_or_ge n (p.toNat-1) with
    | inl t => exact False.elim ((by decide : (0:UInt64)≠1) ((pending t).symm.trans no))
    | inr d => exact ⟨d,fun h => (by decide : (1:UInt64)≠2) (no.symm.trans (report_prime d h))⟩
  · intro h
    exact report_other h.1 h.2

theorem pending_iff (p : UInt64) (n : Nat) :
    status p n=0 ↔ n<p.toNat-1 := by
  constructor
  · intro h
    cases Nat.lt_or_ge n (p.toNat-1) with
    | inl lt => exact lt
    | inr d =>
      cases completion d with
      | inl yes => exact False.elim ((by decide : (0:UInt64)≠2) (h.symm.trans yes.1))
      | inr no => exact False.elim ((by decide : (0:UInt64)≠1) (h.symm.trans no.1))
  · exact pending

theorem zero_reject {p : UInt64} {n : Nat} (z : (machine p n).2=0) :
    ¬Prime p.toNat := by
  intro yes
  have hp := Nat.lt_of_lt_of_le (by decide : 0<2) yes.1
  exact factorial_nonzero yes _ (below_modulus hp n)
    (((true_state hp n).2.symm).trans (UInt64.toNat_inj.mpr z))

theorem early_reject (p : UInt64) (n : Nat) :
    early p n=1 ↔ (machine p n).2=0 ∨ (p.toNat-1≤n ∧ ¬Prime p.toNat) := by
  unfold early wilsonEarlyWord
  split
  next z => exact ⟨fun _ => Or.inl z,fun _ => rfl⟩
  next nz =>
    constructor
    · intro h
      exact Or.inr ((other_iff p n).mp h)
    · intro v
      cases v with
      | inl z => exact False.elim (nz z)
      | inr rest => exact (other_iff p n).mpr rest

theorem early_sound {p : UInt64} {n : Nat} (e : early p n=1) : ¬Prime p.toNat := by
  cases (early_reject _ _).mp e with
  | inl z => exact zero_reject z
  | inr h => exact h.2

theorem early_prime (p : UInt64) (n : Nat) :
    early p n=2 ↔ p.toNat-1≤n ∧ Prime p.toNat := by
  unfold early wilsonEarlyWord
  split
  next z => exact ⟨fun h => False.elim ((by decide : (1:UInt64)≠2) h),
                   fun v => False.elim (zero_reject z v.2)⟩
  next => exact prime_iff p n

end WilsonWords

namespace WilsonWords
open Wilson WordRecoveryBasis
/- An arbitrary imported state need not be a valid factorial prefix.
   Its subsequent transitions still implement their natural recurrence. -/
def restart (p : UInt64) (s : State) : Nat → State
  | 0 => s
  | n+1 => tick p (restart p s n)

def digit (p k : Nat) : Nat := if k<p-1 then k+1 else 1

def counter (p k : Nat) : Nat := if k<p-1 then k+1 else k

def advance (p m : Nat) (s : Nat × Nat) : Nat × Nat :=
  (counter p s.1, (s.2 * digit p s.1)%m)

def restartSpec (p m : Nat) (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | n+1 => advance p m (restartSpec p m s n)

def unpack (s : State) : Nat × Nat := (s.1.toNat,s.2.toNat)

theorem counter_rule (p k : UInt64) :
    (wilsonCursorWord p k).toNat = counter p.toNat k.toNat ∧
    (wilsonFactorWord p k).toNat = digit p.toNat k.toNat := by
  unfold wilsonCursorWord wilsonFactorWord counter digit
  by_cases small : p<2
  · have no : ¬k.toNat<p.toNat-1 := by rw [short_modulus small]; exact Nat.not_lt_zero _
    rw [ifYes _ _ small,ifYes _ _ small,ifNo _ _ no,ifNo _ _ no]
    exact ⟨rfl,rfl⟩
  rw [ifNo _ _ small,ifNo _ _ small]
  split
  next v =>
    have lt := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp v)
      (Nat.le_of_eq (endpoint small))
    have cap : k.toNat+1<width := Nat.lt_of_le_of_lt (Nat.le_trans lt (Nat.sub_le _ _))
      (word_bound p)
    rw [ifYes _ _ lt,ifYes _ _ lt,word_plus]
    exact ⟨modSmall cap,modSmall cap⟩
  next v =>
    have no : ¬k.toNat<p.toNat-1 := fun h => v (increasing small h)
    rw [ifNo _ _ no,ifNo _ _ no]
    exact ⟨rfl,rfl⟩

theorem exact_tick (p : UInt64) (s : State) :
    unpack (tick p s) = advance p.toNat (modulus p) (unpack s) := by
  unfold unpack tick advance
  dsimp only
  rw [(counter_rule p s.1).1,product_rule,(counter_rule p s.1).2]

theorem exact_restart (p : UInt64) (s : State) (n : Nat) :
    unpack (restart p s n)=restartSpec p.toNat (modulus p) (unpack s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [restart,restartSpec,exact_tick,ih]

theorem continuation {p : UInt64} {s : State} {n : Nat} (e : Conserves p n s) (i : Nat) :
    Conserves p (n+i) (restart p s i) := by
  induction i with
  | zero => exact e
  | succ i ih => exact preserves ih

theorem unique_prefix {p : UInt64} {s : State} {n : Nat} :
    Conserves p n s ↔ s=machine p n := by
  constructor
  · intro h
    have e := (conservation_iff _ _ _).mp h
    have m := tracked p n
    exact Prod.ext (UInt64.toNat_inj.mp (e.1.trans m.1.symm))
      (UInt64.toNat_inj.mp (e.2.trans m.2.symm))
  · intro h
    rw [h];exact invariant p n

theorem resumed {p : UInt64} {s : State} {n : Nat} (e : Conserves p n s) (i : Nat) :
    restart p s i = machine p (n+i) := unique_prefix.mp (continuation e i)

theorem forged_state :
    wilsonStatusWord 25 24 24=2 ∧ ¬Prime 25 ∧ ¬Conserves 25 24 (24,24) := by
  have announced : wilsonStatusWord 25 24 24=2 := by decide
  have no : ¬Prime (25:UInt64).toNat := by
    intro h
    cases h.2 5 ⟨5,rfl⟩ with
    | inl t => exact (by decide : (5:Nat)≠1) t
    | inr t => exact (by decide : (5:Nat)≠25) t
  refine ⟨announced,no,?_⟩
  intro valid
  have eq := unique_prefix.mp valid
  have claim : status 25 24=2 := by unfold status; rw [←eq];exact announced
  exact no (((prime_iff _ _).mp claim).2)

end WilsonWords
