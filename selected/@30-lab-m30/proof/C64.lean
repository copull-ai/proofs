/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Two simultaneous factors and a clock with sharp endpoints

For the ordered input, two independent common divisors multiply to the
greatest common divisor of the two cross sums. The two quotients are at
least seven and three, with joint attainment. Checked paired words track a
deterministic shift or subtraction process. The local balance determines
its whole trace. The time bound counts only transitions before the stop.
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

namespace OlympiadArithmetic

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

private def Ex.recExecutable : type_of% @OlympiadArithmetic.Ex.rec := by
  intro C case0 case1 case2 case3 case4 case5 case6 x
  exact (measure (fun t : OlympiadArithmetic.Ex => sizeOf t)).wf.fix (C := C) (fun q => match q with
    | .var v0 => fun _ => case0 v0
    | .cst v0 => fun _ => case1 v0
    | .add v0 v1 => fun recur => case2 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.add v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.add.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _)))) (recur v1 (by change sizeOf v1 < sizeOf (.add v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.add.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v1) _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)))))
    | .sub v0 v1 => fun recur => case3 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.sub v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.sub.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _)))) (recur v1 (by change sizeOf v1 < sizeOf (.sub v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.sub.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v1) _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)))))
    | .mul v0 v1 => fun recur => case4 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.mul v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.mul.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _)))) (recur v1 (by change sizeOf v1 < sizeOf (.mul v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.mul.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v1) _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)))))
    | .neg v0 => fun recur => case5 v0 (recur v0 (by change sizeOf v0 < sizeOf (.neg v0 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.neg.sizeOf_spec]; exact (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0))))
    | .pow v0 v1 => fun recur => case6 v0 v1 (recur v0 (by change sizeOf v0 < sizeOf (.pow v0 v1 : OlympiadArithmetic.Ex); rw [OlympiadArithmetic.Ex.pow.sizeOf_spec]; exact (Nat.lt_of_lt_of_le (StructuralKernelSupport.belowSum (sizeOf v0) _ (Nat.zero_lt_succ 0)) (Nat.le_add_right _ _))))) x

@[implemented_by Ex.recExecutable] private noncomputable def Ex.recKernel : type_of% @OlympiadArithmetic.Ex.rec := @OlympiadArithmetic.Ex.rec
private theorem Ex.recForm : @OlympiadArithmetic.Ex.rec = @Ex.recKernel := rfl
/-- `x ^ n` by structural recursion -/
noncomputable def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow x n * x

private def ipowKernelExecutable : type_of% @OlympiadArithmetic.ipow :=
  (show { g : type_of% @OlympiadArithmetic.ipow // @Eq (type_of% @OlympiadArithmetic.ipow) (@g) (@OlympiadArithmetic.ipow) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.ipow Nat.brecOn Nat.brecOn.go OlympiadArithmetic.ipow._f
      rfl).val
attribute [implemented_by ipowKernelExecutable] OlympiadArithmetic.ipow
noncomputable def Ex.eval (ρ : Nat → Int) : Ex → Int
  | .var i => ρ i
  | .cst k => k
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .neg a => -(a.eval ρ)
  | .pow a n => ipow (a.eval ρ) n

private def evalKernelExecutable : type_of% @OlympiadArithmetic.Ex.eval :=
  (show { g : type_of% @OlympiadArithmetic.Ex.eval // @Eq (type_of% @OlympiadArithmetic.Ex.eval) (@g) (@OlympiadArithmetic.Ex.eval) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.Ex.eval OlympiadArithmetic.Ex.brecOn OlympiadArithmetic.Ex.brecOn.go OlympiadArithmetic.Ex.eval._f
      rw [OlympiadArithmetic.Ex.recForm] <;> rfl).val
attribute [implemented_by evalKernelExecutable] OlympiadArithmetic.Ex.eval
noncomputable def meval (ρ : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: m => ρ i * meval ρ m

private def mevalKernelExecutable : type_of% @OlympiadArithmetic.meval :=
  (show { g : type_of% @OlympiadArithmetic.meval // @Eq (type_of% @OlympiadArithmetic.meval) (@g) (@OlympiadArithmetic.meval) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.meval List.brecOn List.brecOn.go OlympiadArithmetic.meval._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by mevalKernelExecutable] OlympiadArithmetic.meval
noncomputable def minsert (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => bif Nat.ble i j then i :: j :: m else j :: minsert i m

private def minsertKernelExecutable : type_of% @OlympiadArithmetic.minsert :=
  (show { g : type_of% @OlympiadArithmetic.minsert // @Eq (type_of% @OlympiadArithmetic.minsert) (@g) (@OlympiadArithmetic.minsert) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.minsert List.brecOn List.brecOn.go OlympiadArithmetic.minsert._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by minsertKernelExecutable] OlympiadArithmetic.minsert
noncomputable def mmul : List Nat → List Nat → List Nat
  | [], n => n
  | i :: m, n => minsert i (mmul m n)

private def mmulKernelExecutable : type_of% @OlympiadArithmetic.mmul :=
  (show { g : type_of% @OlympiadArithmetic.mmul // @Eq (type_of% @OlympiadArithmetic.mmul) (@g) (@OlympiadArithmetic.mmul) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.mmul List.brecOn List.brecOn.go OlympiadArithmetic.mmul._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by mmulKernelExecutable] OlympiadArithmetic.mmul
noncomputable def meq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: m, j :: n => Nat.beq i j && meq m n

private def meqKernelExecutable : type_of% @OlympiadArithmetic.meq :=
  (show { g : type_of% @OlympiadArithmetic.meq // @Eq (type_of% @OlympiadArithmetic.meq) (@g) (@OlympiadArithmetic.meq) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.meq List.brecOn List.brecOn.go OlympiadArithmetic.meq._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by meqKernelExecutable] OlympiadArithmetic.meq
noncomputable def mlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => Nat.blt i j || (Nat.beq i j && mlt m n)

private def mltKernelExecutable : type_of% @OlympiadArithmetic.mlt :=
  (show { g : type_of% @OlympiadArithmetic.mlt // @Eq (type_of% @OlympiadArithmetic.mlt) (@g) (@OlympiadArithmetic.mlt) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.mlt List.brecOn List.brecOn.go OlympiadArithmetic.mlt._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by mltKernelExecutable] OlympiadArithmetic.mlt
def isZ : Int → Bool
  | .ofNat .zero => true
  | .ofNat (.succ _) => false
  | .negSucc _ => false
abbrev Poly := List (Int × List Nat)
noncomputable def peval (ρ : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: p => c * meval ρ m + peval ρ p

private def pevalKernelExecutable : type_of% @OlympiadArithmetic.peval :=
  (show { g : type_of% @OlympiadArithmetic.peval // @Eq (type_of% @OlympiadArithmetic.peval) (@g) (@OlympiadArithmetic.peval) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.peval List.brecOn List.brecOn.go OlympiadArithmetic.peval._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pevalKernelExecutable] OlympiadArithmetic.peval
noncomputable def pins (c : Int) (m : List Nat) : Poly → Poly
  | [] => bif isZ c then [] else [(c, m)]
  | (d, n) :: p =>
    bif mlt m n then (bif isZ c then (d, n) :: p else (c, m) :: (d, n) :: p)
    else bif meq m n then (bif isZ (c + d) then p else (c + d, n) :: p)
    else (d, n) :: pins c m p

private def pinsKernelExecutable : type_of% @OlympiadArithmetic.pins :=
  (show { g : type_of% @OlympiadArithmetic.pins // @Eq (type_of% @OlympiadArithmetic.pins) (@g) (@OlympiadArithmetic.pins) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.pins List.brecOn List.brecOn.go OlympiadArithmetic.pins._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pinsKernelExecutable] OlympiadArithmetic.pins
noncomputable def padd : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: p, q => pins c m (padd p q)

private def paddKernelExecutable : type_of% @OlympiadArithmetic.padd :=
  (show { g : type_of% @OlympiadArithmetic.padd // @Eq (type_of% @OlympiadArithmetic.padd) (@g) (@OlympiadArithmetic.padd) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.padd List.brecOn List.brecOn.go OlympiadArithmetic.padd._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by paddKernelExecutable] OlympiadArithmetic.padd
noncomputable def pneg : Poly → Poly
  | [] => []
  | (c, m) :: p => (-c, m) :: pneg p

private def pnegKernelExecutable : type_of% @OlympiadArithmetic.pneg :=
  (show { g : type_of% @OlympiadArithmetic.pneg // @Eq (type_of% @OlympiadArithmetic.pneg) (@g) (@OlympiadArithmetic.pneg) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.pneg List.brecOn List.brecOn.go OlympiadArithmetic.pneg._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pnegKernelExecutable] OlympiadArithmetic.pneg
noncomputable def pmulT (c : Int) (m : List Nat) : Poly → Poly → Poly
  | [], acc => acc
  | (d, n) :: q, acc => pins (c * d) (mmul m n) (pmulT c m q acc)

private def pmulTKernelExecutable : type_of% @OlympiadArithmetic.pmulT :=
  (show { g : type_of% @OlympiadArithmetic.pmulT // @Eq (type_of% @OlympiadArithmetic.pmulT) (@g) (@OlympiadArithmetic.pmulT) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.pmulT List.brecOn List.brecOn.go OlympiadArithmetic.pmulT._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pmulTKernelExecutable] OlympiadArithmetic.pmulT
noncomputable def pmul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => pmulT c m q (pmul p q)

private def pmulKernelExecutable : type_of% @OlympiadArithmetic.pmul :=
  (show { g : type_of% @OlympiadArithmetic.pmul // @Eq (type_of% @OlympiadArithmetic.pmul) (@g) (@OlympiadArithmetic.pmul) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.pmul List.brecOn List.brecOn.go OlympiadArithmetic.pmul._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by pmulKernelExecutable] OlympiadArithmetic.pmul
noncomputable def ppow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => pmul (ppow p n) p

private def ppowKernelExecutable : type_of% @OlympiadArithmetic.ppow :=
  (show { g : type_of% @OlympiadArithmetic.ppow // @Eq (type_of% @OlympiadArithmetic.ppow) (@g) (@OlympiadArithmetic.ppow) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.ppow Nat.brecOn Nat.brecOn.go OlympiadArithmetic.ppow._f
      rfl).val
attribute [implemented_by ppowKernelExecutable] OlympiadArithmetic.ppow
noncomputable def norm : Ex → Poly
  | .var i => [(1, [i])]
  | .cst k => pins k [] []
  | .add a b => padd (norm a) (norm b)
  | .sub a b => padd (norm a) (pneg (norm b))
  | .mul a b => pmul (norm a) (norm b)
  | .neg a => pneg (norm a)
  | .pow a n => ppow (norm a) n

private def normKernelExecutable : type_of% @OlympiadArithmetic.norm :=
  (show { g : type_of% @OlympiadArithmetic.norm // @Eq (type_of% @OlympiadArithmetic.norm) (@g) (@OlympiadArithmetic.norm) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.norm OlympiadArithmetic.Ex.brecOn OlympiadArithmetic.Ex.brecOn.go OlympiadArithmetic.norm._f
      rw [OlympiadArithmetic.Ex.recForm] <;> rfl).val
attribute [implemented_by normKernelExecutable] OlympiadArithmetic.norm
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

private def nthKernelExecutable : type_of% @OlympiadArithmetic.nth :=
  (show { g : type_of% @OlympiadArithmetic.nth // @Eq (type_of% @OlympiadArithmetic.nth) (@g) (@OlympiadArithmetic.nth) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta OlympiadArithmetic.nth List.brecOn List.brecOn.go OlympiadArithmetic.nth._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by nthKernelExecutable] OlympiadArithmetic.nth
class Find (l : List Int) (x : Int) (i : outParam Nat) : Prop where
  ok : nth l i = x
instance findHead (x : Int) (l : List Int) : Find (x :: l) x 0 := ⟨rfl⟩
instance findTail (x y : Int) (l : List Int) (i : Nat) [f : Find l x i] : Find (y :: l) x (i + 1) := ⟨f.ok⟩
class Reify (l : List Int) (x : Int) (e : outParam Ex) : Prop where
  ok : e.eval (nth l) = x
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

end OlympiadArithmetic

namespace Olympiad2001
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

private theorem mulLC (a b c : Nat) : a*(b*c)=b*(a*c) :=
  (assoc a b c).symm.trans ((congrArg (·*c) (Nat.mul_comm a b)).trans (assoc b a c))
private theorem cross {a b c d : Nat} (hd : d<a) (hc : c<b) :
    a*c+b*d<a*b+c*d := by
  obtain ⟨i,hi⟩:=Nat.le.dest hd
  obtain ⟨j,hj⟩:=Nat.le.dest hc
  change d+1+i=a at hi; change c+1+j=b at hj
  rw [←hi,←hj]
  have e : (d+1+i)*c+(c+1+j)*d+(1+i)*(1+j)=(d+1+i)*(c+1+j)+c*d := by
    simp only [-eq_self,dist,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl
  rw [←e]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right _ _)))
private theorem balance {a b c d : Int} (h : a*c+b*d=(b+d+a-c)*(b+d-a+c)) :
    a*a+c*c=a*c+(b*b+d*d+b*d) := by
  have e : a*a+c*c=(a*c+(b*b+d*d+b*d))+(a*c+b*d-(b+d+a-c)*(b+d-a+c)) :=
    OlympiadArithmetic.ring_eq [a,b,c,d] rfl
  rw [h,OlympiadArithmetic.sub_self,OlympiadArithmetic.add_zero] at e
  exact e
private theorem collect (x y z : Nat) : (x+(z+y))*y+z*x=(x+y)*(z+y) := by
  simp only [-eq_self,dist,Nat.mul_add,Nat.mul_comm,assoc,mulLC,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl
/-- The two intermediate products have a common divisor strictly between one and ab + cd. -/
theorem imo2001p6 {a b c d : Nat} (hab : b < a) (hbc : c < b) (hcd : d < c) (hd : 0 < d)
    (eqn : (a : Int)*c + (b : Int)*d =
      (b+d+(a : Int)-c)*(b+d-(a : Int)+c)) :
    ∃ g, 1 < g ∧ g < a*b+c*d ∧ g ∣ a*b+c*d := by
  let X := a*c+b*d
  let P := a*b+c*d
  let Z := a*d+b*c
  have small : Z < X := by
    simpa only [-eq_self,Z, X, Nat.mul_comm] using (cross (a := a) (b := c) (c := d) (d := b) hab hcd)
  have large : X < P := cross (Nat.lt_trans hcd (Nat.lt_trans hbc hab)) hbc
  have pos : 0 < a*d := Nat.mul_pos (Nat.lt_trans hd (Nat.lt_trans hcd (Nat.lt_trans hbc hab))) hd
  have hz : 0 < Z := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  have squares : a*a+c*c = a*c + (b*b+d*d+b*d) :=
     Int.ofNat.inj (balance eqn)
  have divides : X ∣ P*Z := by
    refine ⟨b*b+d*d+b*d, ?_⟩
    calc P*Z = (a*a+c*c)*(b*d) + (b*b+d*d)*(a*c) := by
           simp only [-eq_self,P,Z,dist,Nat.mul_add,assoc,Nat.mul_comm,mulLC,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl
         _ = X*(b*b+d*d+b*d) := by rw [squares]; exact collect ..

  have hx := Nat.lt_trans hz small
  have self : X ∣ X*Z := ⟨Z,rfl⟩
  obtain ⟨g,gx,gp,div⟩:=descent (X+P) X P rfl (fun t => X∣t*Z) self divides
    (by intro u v both first; apply divides_diff hx _ first; exact dist u v Z ▸ both)
  have nonunit : g≠1 := by
    intro e
    rw [e,Nat.one_mul] at div
    exact (Nat.not_le_of_gt small) (divisor_le hz div)
  have positive : 0<g := by
    cases g with
    | zero => obtain ⟨q,h⟩:=gx; exact False.elim ((Nat.ne_of_gt hx) (h.trans (Nat.zero_mul q)))
    | succ g => exact Nat.succ_pos g
  exact ⟨g,Nat.lt_of_le_of_ne positive (Ne.symm nonunit),Nat.lt_of_le_of_lt (divisor_le hx gx) large,gp⟩
end Olympiad2001

namespace CoinArithmetic
theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nadd_le_cancel {a b : Nat} (k : Nat) (h : a + k ≤ b + k) : a ≤ b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
theorem nsub_add {a b : Nat} (h : a ≤ b) : b - a + a = b := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b => rw [Nat.succ_sub_succ, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

end CoinArithmetic
namespace Wilson
open CoinArithmetic

private noncomputable def count : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,x,y => if y≤x then count fuel (x-y) y+1 else 0

-- Subtractive Euclid transports every predicate closed under positive differences.

noncomputable def factorial : Nat → Nat | 0 => 1 | n+1 => (n+1)*factorial n
private noncomputable def product : List Nat → Nat | [] => 1 | x::xs => x*product xs

private noncomputable def del {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | u :: us => if u = a then us else u :: del a us

private noncomputable def middle : Nat → List Nat | 0 => [] | n+1 => (n+2)::middle n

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

abbrev width : Nat := 18446744073709551616
abbrev half : UInt64 := 9223372036854775808

theorem word_bound (x : UInt64) : x.toNat < width := UInt64.toNat_lt x
theorem width_pos : 0 < width := by decide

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

namespace VietaEngine
open WilsonWords

def vietaTrimWord (x : UInt64) : UInt64 :=
  if x=18446744073709551615 then 0 else x

def vietaCrossWord (x y : UInt64) : UInt64 :=
  wilsonFoldWord 18446744073709551615 (vietaTrimWord x) y

def vietaJointWord (x y : UInt64) : UInt64 :=
  wilsonAddWord 18446744073709551615 (vietaTrimWord x) (vietaTrimWord y)

end VietaEngine
namespace VietaEngine
open WilsonWords WordRecoveryBasis

/- Low word modulo q+1, companion residue modulo q. The missing digit
   is the difference of those residues interpreted modulo q. -/
def top (q x y : Nat) : Nat := (y+(q-x))%q

def decode (q x y : Nat) : Nat := x+top q x y*(q+1)

theorem top_rule {q x z : Nat} (hq : 0<q) (hx : x≤q) :
    top q x ((x+z*(q+1))%q)=z%q := by
  unfold top
  rw [addReduce _ _ _ hq,Nat.mul_succ,Nat.add_comm (z*q),←Nat.add_assoc,
      Nat.add_assoc (x+z),Nat.add_comm (z*q),←Nat.add_assoc,periods _ _ _ hq,
      Nat.add_comm x z,Nat.add_assoc]
  have back := (Nat.add_comm x (q-x)).trans (CoinArithmetic.nsub_add hx)
  rw [back,period _ _ hq]

theorem below_capacity {q x h : Nat} (lt : x<q+1) (small : h<q) :
    x+h*(q+1)<q*(q+1) := by
  have est := Nat.mul_le_mul_right (q+1) (show h+1≤q from small)
  rw [Nat.succ_mul,Nat.add_comm (h*(q+1))] at est
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _) est

theorem top_small {q n h : Nat} (eq : n%(q+1)+h*(q+1)=n) (lt : n<q*(q+1)) :
    h<q := by
  apply Nat.lt_of_not_ge
  intro big
  exact Nat.not_le_of_lt lt (Nat.le_trans (Nat.mul_le_mul_right _ big)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq)))

theorem decode_iff {q : Nat} (hq : 0<q) (n : Nat) :
    decode q (n%(q+1)) (n%q)=n ↔ n<q*(q+1) := by
  have lt := modBound (Nat.succ_pos q) n
  constructor
  · intro eq
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) (below_capacity lt (modBound hq _))
  · intro cap
    obtain ⟨h,hh⟩ := rebuild (Nat.succ_pos q) n
    have low := Nat.le_of_lt_succ lt
    have e := top_rule (z:=h) hq low
    rw [hh,modSmall (top_small hh cap)] at e
    unfold decode
    rw [e,hh]

abbrev mask : Nat := 18446744073709551615
abbrev maximum : UInt64 := 18446744073709551615
abbrev capacity : Nat := mask*width

theorem mask_pos : 0<mask := by decide

theorem word_max (x : UInt64) : x.toNat≤mask :=
  Nat.le_of_lt_succ (word_bound x)

theorem fits_product (a b : UInt64) : a.toNat*b.toNat<capacity :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (word_max a))
    (Nat.mul_lt_mul_of_pos_left (word_bound b) mask_pos)

theorem fits_sum (a b : UInt64) : a.toNat+b.toNat<capacity :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (word_max a) (word_max b))
    (by decide : mask+mask<capacity)

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

theorem trim (x : UInt64) : (vietaTrimWord x).toNat=x.toNat%mask := by
  unfold vietaTrimWord
  split
  next h => rw [h];rfl
  next h =>
    exact (modSmall (Nat.lt_of_le_of_ne (word_max x)
      (fun e => h (UInt64.toNat_inj.mp e)))).symm

theorem trimmed (x : UInt64) : (vietaTrimWord x).toNat<mask := by
  rw [trim]
  exact modBound mask_pos _

theorem cross (x y : UInt64) :
    (vietaCrossWord x y).toNat=(x.toNat*y.toNat)%mask := by
  unfold vietaCrossWord
  rw [fold_rule _ _ _ (trimmed x),trim]
  exact mulReduce _ _ _ mask_pos

theorem reduce_other {q : Nat} (h : 0<q) (a b : Nat) :
    (a+b%q)%q=(a+b)%q := by
  rw [Nat.add_comm,addReduce _ _ _ h,Nat.add_comm]

theorem joint (x y : UInt64) :
    (vietaJointWord x y).toNat=(x.toNat+y.toNat)%mask := by
  unfold vietaJointWord
  have sm := add_rule (p:=maximum) (trimmed x) (trimmed y)
  rw [sm,trim,trim]
  change ((x.toNat%mask)+(y.toNat%mask))%mask=_
  rw [addReduce _ _ _ mask_pos,reduce_other mask_pos]

theorem low_product (a b : UInt64) : (a*b).toNat=(a.toNat*b.toNat)%width :=
  UInt64.toNat_mul a b

end VietaEngine
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CoupledFactor
open OlympiadArithmetic

def Equation (a b c d : Nat) : Prop :=
  (a : Int)*c+(b : Int)*d=(b+d+(a : Int)-c)*(b+d-(a : Int)+c)
def Valid (a b c d : Nat) : Prop :=
  b<a ∧ c<b ∧ d<c ∧ 0<d ∧ Equation a b c d

theorem standard_iff (a b c d : Nat) :
    Equation a b c d ↔ a*a+c*c=a*c+(b*b+d*d+b*d) := by
  constructor
  · intro h
    exact Int.ofNat.inj (Olympiad2001.balance h)
  · intro h
    have e : (a:Int)*a+(c:Int)*c=(a:Int)*c+((b:Int)*b+(d:Int)*d+(b:Int)*d) :=
      congrArg Int.ofNat h
    apply OlympiadArithmetic.eq_of_sub_eq_zero
    have z :
        (a : Int)*c+(b : Int)*d-(b+d+(a : Int)-c)*(b+d-(a : Int)+c)=
        (a:Int)*a+(c:Int)*c-((a:Int)*c+((b:Int)*b+(d:Int)*d+(b:Int)*d)) :=
      OlympiadArithmetic.ring_eq [a,b,c,d] rfl
    exact z.trans (OlympiadArithmetic.sub_eq_zero_of_eq e)

theorem supplied :
    Valid 11 9 5 1 ∧ ∃ g, 1<g ∧ g<11*9+5*1 ∧ g∣11*9+5*1 := by
  have t : Valid 11 9 5 1 := ⟨by decide,by decide,by decide,by decide,(standard_iff _ _ _ _).mpr rfl⟩
  exact ⟨t,Olympiad2001.imo2001p6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2⟩

theorem added {p x y : Nat} (a : p∣x) (b : p∣y) : p∣x+y :=
  Olympiad2001.divides_sum a b

theorem dropped {p x y : Nat} (a : p∣x) (e : p∣x+y) : p∣y := by
  cases Nat.eq_zero_or_pos p with
  | inr h => exact Olympiad2001.divides_diff h e a
  | inl h =>
    obtain ⟨k,w⟩:=e
    rw [h,Nat.zero_mul] at w
    have z : y=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq w))
    exact ⟨0,z⟩

theorem keepSmall {p x : Nat} (v : 0<x) (d : p∣x) : p≤x :=
  Olympiad2001.divisor_le v d

def Greatest (x y g : Nat) : Prop :=
  g∣x ∧ g∣y ∧ ∀ t q, q∣x*t → q∣y*t → q∣g*t

theorem divisor_exists (a b : Nat) : ∃ g, Greatest a b g := by
  let Q : Nat → Prop := fun u => ∀ t q, q∣a*t → q∣b*t → q∣u*t
  have rule (x y : Nat) (both : Q (x+y)) (first : Q x) : Q y := by
    intro t q l r
    have e:=both t q l r
    rw [nadd_mul] at e
    exact dropped (first t q l r) e
  exact Olympiad2001.descent (a+b) a b rfl Q (fun _ _ l _ => l) (fun _ _ _ r => r) rule

end CoupledFactor

namespace CoupledFactor
open VietaEngine

def duoPermitWord (a b c d : UInt64) : UInt64 :=
  if 0<d then if d<c then if c<b then if b<a then
    if b<a-d then 1 else 0
  else 0 else 0 else 0 else 0

def duoLowWord (a b c d : UInt64) : UInt64 := a*b+c*d

def duoResidueWord (a b c d : UInt64) : UInt64 :=
  vietaJointWord (vietaCrossWord a b) (vietaCrossWord c d)

def duoUpperWord (low other : UInt64) : UInt64 :=
  vietaJointWord other (18446744073709551615-low)

def duoSameWord (x y u v : UInt64) : UInt64 :=
  if x=u then if y=v then 1 else 0 else 0

def duoOrderedWord (x y u v : UInt64) : UInt64 :=
  if x<u then 1 else if x=u then if y≤v then 1 else 0 else 0

def duoBorrowWord (x y u v : UInt64) : UInt64 :=
  if y<v then x-u-1 else x-u

def duoMinusWord (y v : UInt64) : UInt64 := y-v

def duoCarryWord (x y u v : UInt64) : UInt64 :=
  if y+v<y then x+u+1 else x+u

def duoPlusWord (y v : UInt64) : UInt64 := y+v

def duoPresentWord (x y : UInt64) : UInt64 :=
  if 0<x then 1 else if 0<y then 1 else 0

def duoModeWord (x y u v s t : UInt64) : UInt64 :=
  if duoPresentWord u v=1 then
    if duoOrderedWord u v s t=1 then
      if duoOrderedWord s t x y=1 then
        let r := duoBorrowWord x y s t
        let l := duoMinusWord y t
        if duoOrderedWord s t r l=1 then 1 else
        if duoOrderedWord u v r l=1 then 2 else 3
      else 0
    else 0
  else 0

def duoFirstWord (c x u r : UInt64) : UInt64 :=
  if c=2 then r else if c=3 then u else x

def duoSecondWord (c u r : UInt64) : UInt64 :=
  if c=3 then r else u

def duoOffsetWord (c t j b : UInt64) : UInt64 :=
  if c=0 then t else if c=1 then j else b

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem own (a : Nat) : a∣a := ⟨1,(Nat.mul_one _).symm⟩
theorem product_left {p a : Nat} (d : p∣a) (k : Nat) : p∣a*k := by
  obtain ⟨u,h⟩:=d
  exact ⟨u*k,by rw [h,nmul_assoc]⟩

theorem product_right {p a : Nat} (d : p∣a) (k : Nat) : p∣k*a := by
  rw [Nat.mul_comm];exact product_left d k

theorem product_both {p q a b : Nat} (u : p∣a) (v : q∣b) : p*q∣a*b := by
  obtain ⟨s,e⟩:=u
  obtain ⟨t,f⟩:=v
  exact ⟨s*t,by rw [e,f];nring⟩

theorem scale_cancel {a b k : Nat} (p : 0<k) (e : k*a=k*b) : a=b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) p)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) p)

theorem reduce_dvd {p q g : Nat} (h : 0<g) (l : p*g∣g*q) : p∣q := by
  obtain ⟨n,e⟩:=l
  rw [Nat.mul_comm p g,nmul_assoc] at e
  exact ⟨n,scale_cancel h e⟩

theorem divisor_pos {a p : Nat} (s : 0<a) (d : p∣a) : 0<p := by
  apply Nat.pos_of_ne_zero
  intro o
  obtain ⟨n,e⟩:=d
  rw [o,Nat.zero_mul] at e
  exact Nat.ne_of_gt s e

theorem symmetric {x y g : Nat} (p : Greatest x y g) : Greatest y x g :=
  ⟨p.2.1,p.1,fun t m l r => p.2.2 t m r l⟩

theorem greatest {x y g p : Nat} (e : Greatest x y g) (f : p∣x) (h : p∣y) : p∣g := by
  have t:=e.2.2 1 p
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one] at t
  exact t f h

theorem greatest_eq {x y g h : Nat} (p : Greatest x y g) (q : Greatest x y h) : g=h := by
  have z (m n : Nat) (a : m∣n) (b : n∣m) : m≤n := by
    cases Nat.eq_zero_or_pos n with
    | inr v => exact keepSmall v a
    | inl v =>
      obtain ⟨t,e⟩:=b
      rw [v,Nat.zero_mul] at e
      exact Nat.le_trans (Nat.le_of_eq e) (Nat.zero_le _)
  have f:=greatest p q.1 q.2.1
  have r:=greatest q p.1 p.2.1
  exact Nat.le_antisymm (z _ _ r f) (z _ _ f r)

theorem obstruct {A B g z : Nat} (a : Greatest A B g)
    (p : 0<z) (w : z<B) (h : B∣A*z) : 1<g := by
  have v:=a.2.2 z B h (product_left (own B) _)
  have pos:=divisor_pos (Nat.lt_trans p w) a.2.1
  apply Nat.lt_of_le_of_ne pos
  intro one
  rw [←one,Nat.one_mul] at v
  exact Nat.not_le_of_lt w (keepSmall p v)

def Rectangle (A B C D P X : Nat) : Prop :=
  P+X=A*D ∧ X+B*C=P ∧ X+B*D=A*C

theorem common_rectangle {A B C D P X g j : Nat}
    (law : Rectangle A B C D P X) (u : Greatest A B g) (v : Greatest C D j) :
    g*j∣P ∧ g*j∣X := by
  have diagonal : g*j∣X := by
    have e:=product_both u.1 v.1
    rw [←law.2.2,Nat.add_comm] at e
    exact dropped (product_both u.2.1 v.2.1) e
  exact ⟨law.2.1 ▸ added diagonal (product_both u.2.1 v.1),diagonal⟩

theorem recover_cross {A B C D X g q t : Nat}
    (law : X+B*D=A*C) (u : Greatest A B g) (hg : 0<g)
    (hx : q∣X*t) (hd : q∣A*D*t) (hc : q∣B*C*t) :
    q∣A*C*t := by
  apply reduce_dvd hg
  apply u.2.2
  · have combined:=added (product_both hx u.1) (product_both hd u.2.1)
    have e : X*t*A+A*D*t*B=A*(A*C*t) := by
      rw [←law];nring
    rw [←e]
    exact combined
  · have e : B*(A*C*t)=B*C*t*A := by nring
    rw [e]
    exact product_both hc u.1

theorem rectangle_gcd {A B C D P X g j : Nat}
    (law : Rectangle A B C D P X) (u : Greatest A B g) (v : Greatest C D j)
    (hg : 0<g) : Greatest P X (g*j) := by
  have common:=common_rectangle law u v
  refine ⟨common.1,common.2,?_⟩
  intro t q hp hx
  have ad : q∣A*D*t := by rw [←law.1,nadd_mul];exact added hp hx
  have bc : q∣B*C*t := by
    rw [←law.2.1,nadd_mul] at hp
    exact dropped hx hp
  have ac:=recover_cross law.2.2 u hg hx ad bc
  have bd : q∣B*D*t := by
    rw [←law.2.2,nadd_mul] at ac
    exact dropped hx ac
  have c:=u.2.2 (C*t) q (by rw [←nmul_assoc];exact ac) (by rw [←nmul_assoc];exact bc)
  have d:=u.2.2 (D*t) q (by rw [←nmul_assoc];exact ad) (by rw [←nmul_assoc];exact bd)
  rw [nmul_left_comm g C] at c
  rw [nmul_left_comm g D] at d
  rw [nmul_assoc,nmul_left_comm g j]
  exact v.2.2 _ _ c d

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem smaller {x y : Nat} (p : 0<y) (h : y≤x) : x-y<x :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) (Nat.le_of_eq (nsub_add h))

theorem lift_lt {x y z : Nat} (e : x+z<y+z) : x<y := by
  apply nadd_le_cancel z
  rw [Nat.succ_add]
  exact e

theorem difference_pos {x y : Nat} (e : x<y) : 0<y-x :=
  lift_lt (z:=x) (by rw [Nat.zero_add,nsub_add (Nat.le_of_lt e)];exact e)

theorem valid_rectangle {a b c d : Nat} (h : Valid a b c d) :
    Rectangle (a+d) (b-c) (a-d) (b+c) (a*b+c*d) (a*c+b*d) := by
  have v:=(standard_iff _ _ _ _).mp h.2.2.2.2
  have ea:=nsub_add (Nat.le_of_lt (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1)))
  have eb:=nsub_add (Nat.le_of_lt h.2.1)
  generalize eh : a-d=u at ea ⊢
  generalize ek : b-c=w at eb ⊢
  rw [←ea,←eb] at v ⊢
  refine ⟨by nring,by nring,?_⟩
  apply nadd_cancel (d*d+c*c)
  calc
    _ = (u+d)*c+((w+c)*(w+c)+d*d+(w+c)*d) := by nring
    _ = (u+d)*(u+d)+c*c := v.symm
    _ = _ := by nring

theorem rotated {a b c d : Nat} (h : Valid a b c d) :
    c*(a+d)+(b-c)*(d+(b+c))=(a+d)*(a-d) ∧
    c*(a-d)+(b-c+d)*(b+c)=(a+d)*(a-d) := by
  have t:=(valid_rectangle h).2.2
  have ea:=nsub_add (Nat.le_of_lt (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1)))
  have eb:=nsub_add (Nat.le_of_lt h.2.1)
  rw [←t]
  generalize a-d=u at ea ⊢
  generalize b-c=w at eb ⊢
  rw [←ea,←eb]
  exact ⟨by nring,by nring⟩

theorem the_gap {a b c d : Nat} (h : Valid a b c d) : b+d<a := by
  have cle:=Nat.le_of_lt h.2.1
  have dle:=Nat.le_of_lt (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1))
  apply Nat.lt_of_not_ge
  intro small
  have gt : a+d<d+(b+c) := by
    rw [Nat.add_comm a d]
    exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt small (Nat.add_lt_add_left h.2.2.1 b)) d
  have le : a-d≤b := nadd_le_cancel d (by rw [nsub_add dle];exact small)
  have no : (a+d)*b < (a+d)*(a-d) := by
    calc
      _ = c*(a+d)+(b-c)*(a+d) := by
        rw [←nadd_mul,Nat.add_comm c, nsub_add cle,Nat.mul_comm]
      _ < c*(a+d)+(b-c)*(d+(b+c)) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left gt (difference_pos h.2.1)) _
      _ = _ := (rotated h).1
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left _ le) no

theorem larger {a b c d : Nat} (h : Valid a b c d) : b<a-d := by
  have dle:=Nat.le_of_lt (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1))
  apply lift_lt (z:=d)
  rw [nsub_add dle]
  exact the_gap h

theorem below_sum {a b c d : Nat} (h : Valid a b c d) : a<b+c := by
  apply Nat.lt_of_not_ge
  intro wrong
  have ne : (a+d)*b < (a+d)*(a-d) :=
    Nat.mul_lt_mul_of_pos_left (larger h)
      (Nat.lt_of_lt_of_le (Nat.lt_trans h.2.2.2.1 (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1))) (Nat.le_add_right _ _))
  apply Nat.not_le_of_lt ne
  calc
    _ = c*(a+d)+(b-c)*(d+(b+c)) := (rotated h).1.symm
    _ ≤ c*(a+d)+(b-c)*(a+d) := by
      have q : d+(b+c)≤a+d := by rw [Nat.add_comm a d];exact Nat.add_le_add_left wrong d
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ q) _
    _ = _ := by rw [←nadd_mul,Nat.add_comm c,nsub_add (Nat.le_of_lt h.2.1),Nat.mul_comm]

theorem left_obstruction {a b c d : Nat} (h : Valid a b c d) :
    ∃ k, 0<k ∧ k<b-c ∧ (b-c)∣(a+d)*k := by
  have up:=larger h
  have ca:=Nat.lt_trans h.2.1 h.1
  have e:=nsub_add (Nat.le_of_lt up)
  have f:=nsub_add (Nat.le_of_lt h.2.1)
  have eq : (a+d)*(a-d-b)+(b-c)*(a+d)=(b-c)*(d+(b+c)) := by
    apply nadd_cancel (c*(a+d))
    calc
      _ = (a+d)*((a-d-b)+(b-c+c)) := by nring
      _ = (a+d)*(a-d) := by rw [f,e]
      _ = _ := (rotated h).1.symm.trans (Nat.add_comm _ _)
  have klt : a-d-b<b-c := by
    apply Nat.lt_of_not_ge
    intro bad
    have t : d+(b+c)<(a+d)+(a+d) := by
      have q : b+c<a+a := Nat.add_lt_add h.1 ca
      rw [Nat.add_comm d,Nat.add_add_add_comm]
      exact Nat.add_lt_add_of_lt_of_le q (Nat.le_add_right _ _)
    have low : (b-c)*((a+d)+(a+d))≤(a+d)*(a-d-b)+(b-c)*(a+d) := by
      rw [Nat.mul_add,Nat.mul_comm (a+d) (a-d-b)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ bad) _
    rw [eq] at low
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left t (difference_pos h.2.1)) low
  refine ⟨a-d-b,difference_pos up,klt,?_⟩
  have t : (b-c)∣(a+d)*(a-d-b)+(b-c)*(a+d) := ⟨_,eq⟩
  rw [Nat.add_comm] at t
  exact dropped (product_left (own _) _) t

theorem right_obstruction {a b c d : Nat} (h : Valid a b c d) :
    ∃ k, 0<k ∧ k<a-d ∧ (a-d)∣(b+c)*k := by
  have gap : b-c+d<b := by
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h.2.2.1 _) (Nat.le_of_eq (nsub_add (Nat.le_of_lt h.2.1)))
  have both : (a-d)∣c*(a-d)+(b-c+d)*(b+c) := ⟨a+d,(rotated h).2.trans (Nat.mul_comm _ _)⟩
  refine ⟨b-c+d,Nat.lt_of_lt_of_le h.2.2.2.1 (Nat.le_add_left _ _),Nat.lt_trans gap (larger h),?_⟩
  rw [Nat.mul_comm (b+c)]
  exact dropped (product_right (own _) _) both

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem reduced_less {g x y : Nat} (e : g*x<g*y) : x<y :=
  Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt e (Nat.mul_le_mul_left _ h))

theorem dimensions {A B C D g j : Nat}
    (gh : Greatest A B g) (jh : Greatest C D j)
    (pb : 0<B) (ab : B<A) (cd : C<D) (dc : D<C+C) :
    ∃ n u h e, 0<n ∧ 0<u ∧ 0<h ∧ 0<e ∧
      A=g*(u+n) ∧ B=g*n ∧ C=j*(h+e) ∧ D=j*(h+e+e) := by
  obtain ⟨m,ma⟩:=gh.1
  obtain ⟨n,nb⟩:=gh.2.1
  obtain ⟨r,rc⟩:=jh.1
  obtain ⟨s,sd⟩:=jh.2.1
  rw [ma,nb] at ab
  rw [rc,sd] at cd dc
  rw [←Nat.mul_add] at dc
  have n0 : 0<n := by
    apply Nat.pos_of_ne_zero
    intro z;rw [nb,z] at pb;exact Nat.lt_irrefl _ pb
  have left:=reduced_less ab
  have edge:=reduced_less cd
  have short : s-r<r := lift_lt (z:=r) (by rw [nsub_add (Nat.le_of_lt edge)];exact reduced_less dc)
  refine ⟨n,m-n,r-(s-r),s-r,n0,difference_pos left,difference_pos short,difference_pos edge,?_,nb,?_,?_⟩
  · rw [nsub_add (Nat.le_of_lt left),ma]
  · rw [nsub_add (Nat.le_of_lt short),rc]
  · rw [nsub_add (Nat.le_of_lt short),Nat.add_comm r,nsub_add (Nat.le_of_lt edge),sd]

theorem rectangle_scale {g j m n r s p x : Nat} (pos : 0<g*j)
    (law : Rectangle (g*m) (g*n) (j*r) (j*s) (g*j*p) (g*j*x)) :
    Rectangle m n r s p x := by
  refine ⟨scale_cancel pos ?_,scale_cancel pos ?_,scale_cancel pos ?_⟩
  · calc
      _ = g*j*p+g*j*x := Nat.mul_add ..
      _ = g*m*(j*s) := law.1
      _ = _ := by nring
  · calc
      _ = g*j*x+g*n*(j*r) := by nring
      _ = _ := law.2.1
  · calc
      _ = g*j*x+g*n*(j*s) := by nring
      _ = g*m*(j*r) := law.2.2
      _ = _ := by nring

theorem three_relations {u n h e p x : Nat}
    (law : Rectangle (u+n) n (h+e) (h+e+e) p x) :
    u*h=n*e+n*e+n*e ∧ p=u*e+(n*e+n*e+n*e)+n*h ∧ x=u*e+(n*e+n*e) := by
  have a : p=u*e+(n*e+n*e+n*e)+n*h := by
    apply nadd_cancel x
    calc
      _ = (u+n)*(h+e+e) := law.1
      _ = u*e+(n*e+n*e+n*e)+n*h+(u+n)*(h+e)-n*(h+e+e) := by
        have eq : u*e+(n*e+n*e+n*e)+n*h+(u+n)*(h+e)=(u+n)*(h+e+e)+n*(h+e+e) := by nring
        rw [eq,WordRecoveryBasis.subTail]
      _ = _ := by rw [←law.2.2,←Nat.add_assoc,WordRecoveryBasis.subTail]
  have b : x=u*e+(n*e+n*e) := by
    apply nadd_cancel (n*(h+e))
    rw [law.2.1,a];nring
  have v:=law.2.2
  rw [b] at v
  refine ⟨?_,a,b⟩
  apply nadd_cancel (u*e+n*h+n*e)
  calc
    _ = (u+n)*(h+e) := by nring
    _ = _ := v.symm.trans (by nring)

theorem low_sum {u h : Nat} (pu : 0<u) (ph : 0<h) (e : 3≤u*h) : 4≤u+h := by
  cases Nat.eq_or_lt_of_le pu with
  | inl o => rw [←o,Nat.one_mul] at e;exact Nat.add_le_add pu e
  | inr z =>
    cases Nat.eq_or_lt_of_le ph with
    | inl o => rw [←o,Nat.mul_one] at e;exact Nat.add_le_add e ph
    | inr w => exact Nat.add_le_add z w

theorem minima {u n h e p x : Nat}
    (law : Rectangle (u+n) n (h+e) (h+e+e) p x)
    (pn : 0<n) (pu : 0<u) (ph : 0<h) (pe : 0<e) :
    7≤p ∧ 3≤x := by
  obtain ⟨a,b,c⟩:=three_relations law
  have ue : u≤u*e := Nat.le_trans (Nat.le_of_eq (Nat.mul_one u).symm) (Nat.mul_le_mul_left _ pe)
  have nh : h≤n*h := Nat.le_trans (Nat.le_of_eq (Nat.one_mul h).symm) (Nat.mul_le_mul_right _ pn)
  have ne : 1≤n*e := Nat.mul_pos pn pe
  have small : 3≤n*e+n*e+n*e := Nat.add_le_add (Nat.add_le_add ne ne) ne
  have t:=low_sum pu ph (Nat.le_trans small (Nat.le_of_eq a.symm))
  rw [b,c,Nat.add_right_comm (u*e)]
  exact ⟨Nat.add_le_add (Nat.le_trans t (Nat.add_le_add ue nh)) small,
         Nat.add_le_add (Nat.mul_pos pu pe) (Nat.add_le_add ne ne)⟩

theorem quotient_pair {A B C D P X g j : Nat}
    (law : Rectangle A B C D P X) (gh : Greatest A B g) (jh : Greatest C D j)
    (pb : 0<B) (ab : B<A) (cd : C<D) (dc : D<C+C) :
    ∃ p x, P=g*j*p ∧ X=g*j*x ∧ 7≤p ∧ 3≤x := by
  obtain ⟨n,u,h,e,pn,pu,ph,pe,ea,eb,ec,ed⟩:=dimensions gh jh pb ab cd dc
  obtain ⟨⟨p,hp⟩,⟨x,hx⟩⟩:=common_rectangle law gh jh
  have pos:=Nat.mul_pos (divisor_pos pb gh.2.1) (divisor_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) cd) jh.2.1)
  rw [ea,eb,ec,ed,hp,hx] at law
  exact ⟨p,x,hp,hx,minima (rectangle_scale pos law) pn pu ph pe⟩

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

def Split (a b c d g j : Nat) : Prop :=
  1<g ∧ g<b ∧ 1<j ∧ j<a ∧ Greatest (a*b+c*d) (a*c+b*d) (g*j) ∧
  ∃ p x, a*b+c*d=g*j*p ∧ a*c+b*d=g*j*x ∧ 7≤p ∧ 3≤x

theorem split_valid {a b c d g j : Nat} (h : Valid a b c d)
    (u : Greatest (a+d) (b-c) g) (v : Greatest (b+c) (a-d) j) : Split a b c d g j := by
  obtain ⟨r,p,q,w⟩:=left_obstruction h
  obtain ⟨s,t,i,l⟩:=right_obstruction h
  have ab:=smaller (Nat.lt_trans h.2.2.2.1 h.2.2.1) (Nat.le_of_lt h.2.1)
  have cd:=smaller h.2.2.2.1 (Nat.le_of_lt (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1)))
  have pb:=difference_pos h.2.1
  have ub:=Nat.lt_trans ab (Nat.lt_of_lt_of_le h.1 (Nat.le_add_right a d))
  have cp:=larger h
  have dc:=Nat.add_lt_add cp (Nat.lt_trans h.2.1 cp)
  have law:=valid_rectangle h
  exact ⟨obstruct u p q w,Nat.lt_of_le_of_lt (keepSmall pb u.2.1) ab,
    obstruct v t i l,Nat.lt_of_le_of_lt (keepSmall (Nat.lt_trans t i) v.2.1) cd,
    rectangle_gcd law u (symmetric v) (divisor_pos pb u.2.1),
    quotient_pair law u (symmetric v) pb ub (Nat.lt_trans cd (below_sum h)) dc⟩

theorem split_exists {a b c d : Nat} (h : Valid a b c d) :
    ∃ g j, Greatest (a+d) (b-c) g ∧ Greatest (b+c) (a-d) j ∧ Split a b c d g j := by
  obtain ⟨g,u⟩:=divisor_exists (a+d) (b-c)
  obtain ⟨j,v⟩:=divisor_exists (b+c) (a-d)
  exact ⟨g,j,u,v,split_valid h u v⟩

theorem consecutive {n x y : Nat} (e : x=y+n) (d : n∣y) : Greatest x y n := by
  rw [e]
  refine ⟨added d (own n),d,?_⟩
  intro t q a b
  rw [nadd_mul] at a
  exact dropped b a

theorem both_bounds_attained :
    Valid 13 11 4 1 ∧ Greatest (13+1) (11-4) 7 ∧ Greatest (11+4) (13-1) 3 ∧
    Split 13 11 4 1 7 3 ∧ 13*11+4*1=7*3*7 ∧ 13*4+11*1=7*3*3 := by
  have h : Valid 13 11 4 1 := ⟨by decide,by decide,by decide,by decide,(standard_iff _ _ _ _).mpr rfl⟩
  have a : Greatest (13+1) (11-4) 7 := consecutive rfl ⟨1,rfl⟩
  have b : Greatest (11+4) (13-1) 3 := consecutive rfl ⟨4,rfl⟩
  exact ⟨h,a,b,split_valid h a b,rfl,rfl⟩

theorem two_distinct_pairs :
    Valid 11 9 6 1 ∧ Split 11 9 6 1 3 5 ∧
    Valid 11 9 5 1 ∧ Split 11 9 5 1 4 2 ∧ Greatest 4 2 2 := by
  have h : Valid 11 9 6 1 := ⟨by decide,by decide,by decide,by decide,(standard_iff _ _ _ _).mpr rfl⟩
  have right : Greatest (9+6) (11-1) 5 := consecutive rfl ⟨2,rfl⟩
  have left (n x : Nat) (d : n∣x) : Greatest x n n := ⟨d,own n,fun _ _ _ e => e⟩
  have m : Greatest 4 2 2:=left 2 4 ⟨2,rfl⟩
  have f : Greatest 14 10 2 := by
    refine ⟨⟨7,rfl⟩,⟨5,rfl⟩,?_⟩
    intro t q a b
    have e : q∣4*t := dropped b (by rw [←nadd_mul];exact a)
    have j : q∣8*t := by exact (show q∣(4+4)*t by rw [nadd_mul];exact added e e)
    exact dropped j (by rw [←nadd_mul];exact b)
  exact ⟨h,split_valid h (left _ _ ⟨4,rfl⟩) right,supplied.1,
    split_valid supplied.1 (left _ _ ⟨3,rfl⟩) f,m⟩

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

structure Cell (R : Type) where
  x : R
  y : R
  d : R

abbrev State := Cell Nat

def seed (u v : Nat) : State := ⟨u,v,v⟩
def active (s : State) : Prop := 0<s.y ∧ s.y≤s.d ∧ s.d≤s.x

def phase (s : State) : UInt64 :=
  if 0<s.y then if s.y≤s.d then if s.d≤s.x then
    if s.d≤s.x-s.d then 1 else if s.y≤s.x-s.d then 2 else 3
  else 0 else 0 else 0

def shift (i : UInt64) (s : State) : State :=
  if i=1 then ⟨s.x,s.y,s.d+s.d⟩
  else if i=2 then seed (s.x-s.d) s.y
  else if i=3 then seed s.y (s.x-s.d)
  else s

def move (s : State) : State := shift (phase s) s
def emptied (s : State) : Nat := if phase s=2 then s.d else if phase s=3 then s.d else 0

def Cost {R : Type} (plus : R → R → R) (fee : R) (s t : Cell R) : Prop :=
  plus (plus t.x t.y) fee=plus s.x s.y

def Witness {R : Type} (plus : R → R → R) (fee second offset : R) (s t : Cell R) : Prop :=
  t.y=second ∧ t.d=offset ∧ Cost plus fee s t

theorem conservation_unique {R : Type} (plus : R → R → R)
    (cancel : ∀ x y z, plus x z=plus y z → x=y)
    {fee second offset : R} {s u v : Cell R}
    (hu : Witness plus fee second offset s u) (hv : Witness plus fee second offset s v) :
    u=v := by
  have y:=hu.1.trans hv.1.symm
  have d:=hu.2.1.trans hv.2.1.symm
  have xy:=cancel _ _ _ (hu.2.2.trans hv.2.2.symm)
  rw [y] at xy
  have x:=cancel _ _ _ xy
  cases u with | mk a b c =>
    cases v with | mk e f g =>
      change a=e at x;change b=f at y;change c=g at d
      rw [x,y,d]

def Law (s t : State) : Prop :=
  Witness Nat.add (emptied s) (move s).y (move s).d s t

theorem take_if {p : Prop} [e : Decidable p] {R : Type} {x y : R} (h : p) :
    (if p then x else y) = x := by cases e with | isTrue _ => rfl | isFalse k => exact absurd h k
theorem skip_if {p : Prop} [e : Decidable p] {R : Type} {x y : R} (h : ¬ p) :
    (if p then x else y) = y := by cases e with | isTrue k => exact absurd k h | isFalse _ => rfl

theorem phase_ready {s : State} (h : active s) :
    phase s=(if s.d≤s.x-s.d then 1 else if s.y≤s.x-s.d then 2 else 3) := by
  unfold phase;rw [take_if h.1,take_if h.2.1,take_if h.2.2]

theorem is_off {s : State} (h : ¬active s) : phase s=0 := by
  unfold phase
  cases Nat.eq_zero_or_pos s.y with
  | inl t => rw [t,skip_if (Nat.lt_irrefl _)]
  | inr t =>
    rw [take_if t]
    cases Nat.lt_or_ge s.d s.y with
    | inl v => rw [skip_if (Nat.not_le_of_lt v)]
    | inr v =>
      rw [take_if v,skip_if (fun w => h ⟨t,v,w⟩)]

def Cases (s : State) : Prop :=
  phase s=0 ∨
    active s ∧ ((phase s=1 ∧ s.d≤s.x-s.d) ∨ (phase s=2 ∧ s.y≤s.x-s.d ∧ s.x-s.d<s.d)
         ∨ (phase s=3 ∧ s.x-s.d<s.y))

theorem cases_of (s : State) : Cases s := by
  by_cases a : 0<s.y ∧ s.y≤s.d ∧ s.d≤s.x
  · have eq:=phase_ready a
    refine Or.inr ⟨a,?_⟩
    cases Nat.lt_or_ge (s.x-s.d) s.d with
    | inr t => rw [take_if t] at eq; exact Or.inl ⟨eq,t⟩
    | inl t =>
      rw [skip_if (Nat.not_le_of_lt t)] at eq
      cases Nat.lt_or_ge (s.x-s.d) s.y with
      | inr u => rw [take_if u] at eq; exact Or.inr (Or.inl ⟨eq,u,t⟩)
      | inl u => rw [skip_if (Nat.not_le_of_lt u)] at eq; exact Or.inr (Or.inr ⟨eq,u⟩)
  · exact Or.inl (is_off a)

theorem shift_zero (s : State) : shift 0 s=s := rfl
theorem shift_one (s : State) : shift 1 s=⟨s.x,s.y,s.d+s.d⟩ := rfl
theorem shift_two (s : State) : shift 2 s=seed (s.x-s.d) s.y := rfl
theorem shift_three (s : State) : shift 3 s=seed s.y (s.x-s.d) := rfl

theorem flow (s : State) : Law s (move s) := by
  refine ⟨rfl,rfl,?_⟩
  unfold Cost emptied move
  rcases cases_of s with t|⟨a,⟨t,_⟩|⟨t,_,_⟩|⟨t,_⟩⟩
  · rw [t];rfl
  · rw [t];rfl
  · rw [t]
    change s.x-s.d+s.y+s.d=s.x+s.y
    rw [Nat.add_right_comm,nsub_add a.2.2]
  · rw [t]
    change s.y+(s.x-s.d)+s.d=s.x+s.y
    rw [Nat.add_assoc,nsub_add a.2.2,Nat.add_comm]

theorem descent (s : State) : (move s).x+(move s).y≤s.x+s.y :=
  Nat.le_trans (Nat.le_add_right _ (emptied s)) (Nat.le_of_eq (flow s).2.2)

theorem law_iff (s t : State) : Law s t ↔ t=move s :=
  ⟨fun h => conservation_unique _ (fun _ _ => nadd_cancel) h (flow s),
   fun e => e.symm ▸ flow s⟩

def run (s : State) : Nat → State
  | 0 => s
  | n+1 => move (run s n)

theorem iterate (s : State) (m n : Nat) : run s (m+n)=run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => change move (run s (m+n))=move (run (run s m) n);rw [ih]

theorem front (s : State) (n : Nat) : run s (n+1)=run (move s) n := by
  rw [Nat.add_comm,iterate];rfl

theorem trajectory_iff (s : State) (trace : Nat → State) :
    trace 0=s ∧ (∀ n, Law (trace n) (trace (n+1))) ↔ ∀ n, trace n=run s n := by
  constructor
  · rintro ⟨z,h⟩ n
    induction n with
    | zero => exact z
    | succ n ih => rw [(law_iff _ _).mp (h n),ih];rfl
  · intro h
    refine ⟨h 0,fun n => ?_⟩
    rw [h n,h (n+1)]
    exact flow _

def spent (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => emptied (run s n)+spent s n

theorem accumulated (s : State) (n : Nat) :
    (run s n).x+(run s n).y+spent s n=s.x+s.y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (move (run s n)).x+(move (run s n)).y+(emptied (run s n)+spent s n)=_
    have h : (move (run s n)).x+(move (run s n)).y+emptied (run s n)=_ := (flow (run s n)).2.2
    rw [←Nat.add_assoc,h]
    exact ih

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem transport {q y d t : Nat} (h : y∣d) (v : q∣y*t) : q∣d*t := by
  obtain ⟨k,e⟩:=h
  rw [e,show y*k*t=y*t*k by nring]
  exact product_left v _

theorem multiple {q y d : Nat} (h : y∣d) (v : q∣y) : q∣d := by
  obtain ⟨k,e⟩:=h
  rw [e]
  exact product_left v _

theorem shave {x y d g : Nat} (h : Greatest x y g) (f : y∣d) (e : d≤x) :
    Greatest (x-d) y g := by
  have eq:=nsub_add e
  have z:=h.1
  conv at z => rhs;rw [←eq,Nat.add_comm]
  refine ⟨dropped (multiple f h.2.1) z,h.2.1,?_⟩
  intro t q a b
  apply h.2.2 t q _ b
  rw [←eq,nadd_mul]
  exact added a (transport f b)

def Safe (s : State) (g : Nat) : Prop :=
  s.y≤s.d ∧ s.d≤s.x ∧ s.y∣s.d ∧ Greatest s.x s.y g

theorem safety {s : State} {g : Nat} (h : Safe s g) : Safe (move s) g := by
  unfold move
  rcases cases_of s with t|⟨a,⟨t,z⟩|⟨t,z,_⟩|⟨t,z⟩⟩
  · rw [t];exact h
  · rw [t,shift_one]
    exact ⟨Nat.le_trans h.1 (Nat.le_add_right _ _),
      Nat.le_trans (Nat.add_le_add_right z _) (Nat.le_of_eq (nsub_add a.2.2)),
      added h.2.2.1 h.2.2.1,h.2.2.2⟩
  · rw [t,shift_two]
    exact ⟨Nat.le_refl _,z,own _,shave h.2.2.2 h.2.2.1 a.2.2⟩
  · rw [t,shift_three]
    exact ⟨Nat.le_refl _,Nat.le_of_lt z,own _,symmetric (shave h.2.2.2 h.2.2.1 a.2.2)⟩

theorem safe_prefix {x y g : Nat} (h : y≤x) (eq : Greatest x y g) (n : Nat) :
    Safe (run (seed x y) n) g := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,h,own _,eq⟩
  | succ n ih => exact safety ih

theorem idle_zero {s : State} (h : s.y=0) : phase s=0 :=
  is_off (fun v => Nat.ne_of_gt v.1 h)

theorem idle {s : State} (h : phase s=0) (n : Nat) : run s n=s := by
  induction n with
  | zero => rfl
  | succ n ih => change shift (phase (run s n)) (run s n)=s;rw [ih,h,shift_zero]

theorem stopped {x y : Nat} (h : y≤x) (n : Nat)
    (e : (run (seed x y) n).y=0) : Greatest x y (run (seed x y) n).x := by
  obtain ⟨g,f⟩:=divisor_exists x y
  have l:=(safe_prefix h f n).2.2.2
  rw [e] at l
  have t (u : Nat) : Greatest u 0 u := ⟨own u,⟨0,rfl⟩,fun _ _ a _ => a⟩
  rw [←greatest_eq l (t _)]
  exact f

def recover (i : UInt64) (d : Nat) (s : State) : State :=
  if i=2 then ⟨s.x+d,s.y,d⟩ else if i=3 then ⟨s.y+d,s.x,d⟩ else ⟨s.x,s.y,d⟩

theorem recover_word_step (s : State) : recover (phase s) s.d (move s)=s := by
  unfold move
  rcases cases_of s with t|⟨a,⟨t,_⟩|⟨t,_,_⟩|⟨t,_⟩⟩
  · rw [t];rfl
  · rw [t];rfl
  · rw [t]
    change (⟨s.x-s.d+s.d,s.y,s.d⟩ : State)=s
    rw [nsub_add a.2.2]
  · rw [t]
    change (⟨s.x-s.d+s.d,s.y,s.d⟩ : State)=s
    rw [nsub_add a.2.2]

theorem recovered_iff (s t : State) :
    s=t ↔ move s=move t ∧ phase s=phase t ∧ s.d=t.d := by
  constructor
  · intro e;rw [e];exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨a,b,c⟩
    exact (recover_word_step s).symm.trans (by rw [a,b,c,recover_word_step])

theorem dropped_observation :
    ∃ s t : State, s≠t ∧ phase s=phase t ∧ move s=move t ∧ Safe s 1 ∧ Safe t 1 := by
  refine ⟨⟨4,1,3⟩,⟨5,1,4⟩,fun e => ?_,rfl,rfl,?_,?_⟩
  · exact (show (4:Nat)≠5 by decide) (congrArg Cell.x e)
  · exact ⟨by decide,by decide,⟨3,rfl⟩,⟨4,rfl⟩,own _,fun _ _ _ a => a⟩
  · exact ⟨by decide,by decide,⟨4,rfl⟩,⟨5,rfl⟩,own _,fun _ _ _ a => a⟩

theorem malformed :
    let s : State:=⟨4,2,3⟩
    active s ∧ Greatest s.x s.y 2 ∧ Greatest (move s).x (move s).y 1 ∧ ¬ s.y∣s.d := by
  refine ⟨⟨by decide,by decide,by decide⟩,consecutive rfl (own 2),consecutive rfl (own 1),?_⟩
  intro bad
  have small : 2∣1 := dropped (own 2) bad
  exact Nat.not_le_of_lt (by decide : 1<2) (keepSmall (by decide : 0<1) small)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

def block (v k : Nat) : Nat := 2^k*v

theorem twice (w : Nat) : 2^(w+1)=2^w+2^w := by rw [Nat.pow_succ,Nat.mul_two]
theorem block_zero (v : Nat) : block v 0=v := Nat.one_mul _
theorem block_next (v k : Nat) : block v (k+1)=block v k+block v k := by
  unfold block;rw [twice,nadd_mul]

theorem power_pos (k : Nat) : 0<2^k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [twice];exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem power_grows {k w : Nat} (e : k≤w) : 2^k≤2^w := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h ih => rw [twice];exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem block_positive {v : Nat} (e : 0<v) (k : Nat) : 2^k≤block v k :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ e)

theorem block_ge (v k : Nat) : v≤block v k :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (power_pos k))

theorem last_index {v u : Nat} (start : v≤u) (n : Nat) (out : u<block v n) :
    ∃ k, k<n ∧ block v k≤u ∧ u<block v (k+1) := by
  induction n with
  | zero => rw [block_zero] at out;exact absurd out (Nat.not_lt_of_ge start)
  | succ n ih =>
    cases Nat.lt_or_ge u (block v n) with
    | inr h => exact ⟨n,Nat.lt_succ_self _,h,out⟩
    | inl h =>
      obtain ⟨k,s,t,z⟩:=ih h
      exact ⟨k,Nat.lt_succ_of_lt s,t,z⟩

theorem reach {v u : Nat} (a : 0<v) (k : Nat) (ok : block v k≤u) :
    run (seed u v) k=⟨u,v,block v k⟩ := by
  induction k with
  | zero => rw [block_zero];rfl
  | succ k ih =>
    rw [block_next] at ok
    have le:=Nat.le_trans (Nat.le_add_right _ _) ok
    have active_now : active ⟨u,v,block v k⟩:=⟨a,block_ge v k,le⟩
    have e:=phase_ready active_now
    have pass : block v k≤u-block v k :=
      nadd_le_cancel _ (by rw [nsub_add le];exact ok)
    change shift (phase (run _ k)) (run (seed u v) k)=_
    rw [ih le,e,take_if pass,shift_one,block_next]

def after (v r : Nat) : State :=
  if v≤r then seed r v else seed v r

theorem leap {v u : Nat} (a : 0<v) (k : Nat) (h : block v k≤u) (e : u<block v (k+1)) :
    run (seed u v) (k+1)=after v (u-block v k) := by
  rw [block_next] at e
  have t : u-block v k<block v k :=
    lift_lt (z:=block v k) (by rw [nsub_add h];exact e)
  have f : active ⟨u,v,block v k⟩:=⟨a,block_ge v k,h⟩
  change shift (phase (run (seed u v) k)) (run (seed u v) k)=_
  rw [reach a k h,phase_ready f,skip_if (Nat.not_le_of_lt t)]
  unfold after
  cases Nat.lt_or_ge (u-block v k) v with
  | inl z => rw [skip_if (Nat.not_le_of_lt z),skip_if (Nat.not_le_of_lt z)];rfl
  | inr z => rw [take_if z,take_if z];rfl

theorem remainder_small {w d u : Nat} (l : d≤u) (h : u<d+d) (c : u<2^(w+1)) :
    u-d<2^w := by
  apply Nat.lt_of_not_ge
  intro tall
  have t : u-d<d := lift_lt (z:=d) (by rw [nsub_add l];exact h)
  have over:=Nat.add_le_add tall (Nat.le_trans tall (Nat.le_of_lt t))
  rw [nsub_add l,←twice] at over
  exact Nat.not_le_of_lt c over

theorem full_cost {u v w : Nat} (p : 0<v) (h : block v w≤u) (c : u<2^(w+1)) : v=1 := by
  apply Nat.le_antisymm _ p
  apply Nat.le_of_not_gt
  intro e
  have ov : 2^w*2≤block v w := Nat.mul_le_mul_left _ e
  rw [←Nat.pow_succ] at ov
  exact Nat.not_le_of_lt c (Nat.le_trans ov h)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

def ticks : Nat → Nat
  | 0 => 0
  | w+1 => (w+1)+ticks w

theorem ticks_law (w : Nat) : ticks w+ticks w=w*(w+1) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    change w+1+ticks w+(w+1+ticks w)=(w+1)*(w+1+1)
    rw [Nat.add_add_add_comm,ih]
    nring

def Bound (w : Nat) : Prop :=
  ∀ u v, v≤u → u<2^w → ∃ t, (run (seed u v) t).y=0 ∧ t≤ticks w ∧
                           (t=ticks w → v=1 → u+1=2^w)

theorem terminal_start {u w : Nat} :
    ∃ t, (run (seed u 0) t).y=0 ∧ t≤ticks (w+1) ∧ (t=ticks (w+1) → False) := by
  have p : 0<ticks (w+1) := Nat.lt_of_lt_of_le (Nat.succ_pos w) (Nat.le_add_right _ _)
  exact ⟨0,rfl,Nat.zero_le _,Nat.ne_of_lt p⟩

theorem half_bound {w u v : Nat} (ih : Bound w) (pv : 0<v)
    (lv : v≤u) (c : u<2^(w+1)) (l : v<2^w) :
    ∃ t, (run (seed u v) t).y=0 ∧ t≤ticks (w+1) ∧
      (t=ticks (w+1) → v=1 ∧ u+1=2^(w+1)) := by
  obtain ⟨k,s,h,e⟩:=last_index lv (w+1) (Nat.lt_of_lt_of_le c (block_positive pv _))
  have link:=leap pv k h e
  rw [block_next] at e
  have small:=remainder_small h e c
  have recur : ∃ t, (run (after v (u-block v k)) t).y=0 ∧ t≤ticks w ∧
      (t=ticks w → v=1 → u-block v k+1=2^w ∨ 0<u-block v k ∧ u-block v k<v) := by
    unfold after
    cases Nat.lt_or_ge (u-block v k) v with
    | inr high =>
      obtain ⟨r,q,p,j⟩:=ih _ _ high small
      rw [take_if high];exact ⟨r,q,p,fun eq one => Or.inl (j eq one)⟩
    | inl low =>
      rw [skip_if (Nat.not_le_of_lt low)]
      cases Nat.eq_zero_or_pos (u-block v k) with
      | inr high =>
        obtain ⟨r,q,p,_⟩:=ih _ _ (Nat.le_of_lt low) l
        exact ⟨r,q,p,fun _ _ => Or.inr ⟨high,low⟩⟩
      | inl z =>
        have pos : 0<ticks w := by
          cases w with
          | zero => exact absurd l (Nat.not_lt_of_ge pv)
          | succ m => exact Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_right _ _)
        rw [z]
        exact ⟨0,rfl,Nat.zero_le _,fun t => absurd t (Nat.ne_of_lt pos)⟩
  obtain ⟨r,q,p,j⟩:=recur
  refine ⟨k+1+r,by rw [iterate,link];exact q,Nat.add_le_add s p,?_⟩
  intro tall
  change k+1+r=w+1+ticks w at tall
  have wk : k=w := by
    apply Nat.le_antisymm (Nat.le_of_lt_succ s)
    apply Nat.le_of_succ_le_succ
    apply nadd_le_cancel (ticks w)
    rw [←tall]
    exact Nat.add_le_add_left p _
  subst k
  rw [Nat.add_comm (w+1),Nat.add_comm (w+1)] at tall
  have eq:=nadd_cancel _ tall
  have one:=full_cost pv h c
  refine ⟨one,?_⟩
  cases j eq one with
  | inl ne =>
    have add:=nsub_add h
    have d : block v w=2^w := by rw [one];exact Nat.mul_one _
    rw [twice,←add,Nat.add_right_comm,ne,d]
  | inr bad =>
    exact absurd bad.2 (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq one) bad.1))

theorem small_input {w u v : Nat} (ih : Bound w)
    (lv : v≤u) (c : u<2^(w+1)) (l : v<2^w) :
    ∃ t, (run (seed u v) t).y=0 ∧ t≤ticks (w+1) ∧
      (t=ticks (w+1) → v=1 ∧ u+1=2^(w+1)) := by
  cases Nat.eq_zero_or_pos v with
  | inr pv => exact half_bound ih pv lv c l
  | inl z =>
    rw [z]
    obtain ⟨r,h,e,b⟩:=terminal_start (u:=u) (w:=w)
    exact ⟨r,h,e,fun t => (b t).elim⟩

theorem wide_first {w u v : Nat} (lv : v≤u) (c : u<2^(w+1)) (l : 2^w≤v) :
    move (seed u v)=seed v (u-v) ∧ u-v<2^w := by
  have p:=Nat.lt_of_lt_of_le (power_pos _) l
  have z : u<v+v := Nat.lt_of_lt_of_le (by rw [←twice];exact c) (Nat.add_le_add l l)
  have f:=remainder_small lv z c
  have i:=Nat.not_le_of_lt (Nat.lt_of_lt_of_le f l)
  have ok : active (seed u v):=⟨p,Nat.le_refl _,lv⟩
  refine ⟨?_,f⟩
  unfold move
  have mode : phase (seed u v)=(if v≤u-v then 1 else if v≤u-v then 2 else 3):=phase_ready ok
  rw [mode,skip_if i,skip_if i]
  rfl

theorem deadline (w : Nat) : Bound w := by
  induction w with
  | zero =>
    intro u v lv c
    have z : u=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ c)
    rw [z] at lv ⊢
    rw [Nat.eq_zero_of_le_zero lv]
    exact ⟨0,rfl,Nat.le_refl _,fun _ _ => rfl⟩
  | succ w ih =>
    intro u v lv c
    cases Nat.lt_or_ge v (2^w) with
    | inl sm =>
      obtain ⟨t,h,l,e⟩:=small_input ih lv c sm
      exact ⟨t,h,l,fun eq _ => (e eq).2⟩
    | inr l =>
      obtain ⟨me,sm⟩:=wide_first lv c l
      obtain ⟨t,q,r,j⟩:=small_input ih (Nat.le_trans (Nat.le_of_lt sm) l) (Nat.lt_of_le_of_lt lv c) sm
      have early : t+1≤ticks (w+1) := by
        apply Nat.lt_of_le_of_ne r
        intro bad
        obtain ⟨plus,b⟩:=j bad
        rw [←b,←nsub_add lv,plus,Nat.add_comm] at c
        exact Nat.lt_irrefl _ c
      refine ⟨t+1,by rw [front,me];exact q,early,?_⟩
      intro _ one
      apply Nat.le_antisymm c
      rw [twice]
      exact Nat.add_le_add (Nat.le_trans l lv) (Nat.le_trans l (Nat.le_of_eq one))

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem stability {s : State} {t n : Nat} (h : (run s t).y=0) (e : t≤n) :
    run s n=run s t := by
  obtain ⟨k,eq⟩:=Nat.le.dest e
  rw [←eq,iterate,idle (idle_zero h)]

theorem timed {w u v : Nat} (h : v≤u) (p : u<2^w) (n : Nat) (e : ticks w≤n) :
    (run (seed u v) n).y=0 ∧ Greatest u v (run (seed u v) n).x := by
  obtain ⟨i,z,l,_⟩:=deadline w _ _ h p
  have t:=stability z (Nat.le_trans l e)
  rw [t]
  exact ⟨z,stopped h _ z⟩

def Last (s : State) (t : Nat) : Prop :=
  (run s t).y=1 ∧ (run s (t+1)).y=0

theorem necessary {w u v t : Nat} (p : Last (seed u v) t)
    (ate : t+1=ticks w) (i : Nat) :
    (run (seed u v) i).y=0 ↔ ticks w≤i := by
  rw [←ate]
  constructor
  · intro l
    apply Nat.lt_of_not_ge
    intro low
    have e:=stability l low
    have b:=p.1
    rw [e,l] at b
    exact (by decide : (0:Nat)≠1) b
  · intro le
    rw [stability p.2 le]
    exact p.2

theorem last_shift {s r : State} {m t : Nat} (h : run s m=r) (p : Last r t) :
    Last s (m+t) := by
  unfold Last
  rw [Nat.add_assoc,iterate,iterate s m,h]
  exact p

theorem leading {w x : Nat} (l : 0<x) (b : x<2^w) :
    run (seed (2^w+x) 1) (w+1)=seed x 1 := by
  have e : block 1 w=2^w := Nat.mul_one _
  have f : block 1 (w+1)=2^w+2^w := by rw [block_next,e]
  have low : 1≤x:=l
  have diff : 2^w+x-2^w=x := by rw [Nat.add_comm];exact WordRecoveryBasis.subTail _ _
  rw [leap (by decide) w (by rw [e];exact Nat.le_add_right _ _) (by rw [f];exact Nat.add_lt_add_left b _),
      e,diff]
  unfold after;rw [take_if low]

theorem witnesses (w : Nat) :
    ∃ u v t, u+1=2^(w+2) ∧ v+1=u ∧ 0<v ∧ t+1+1=ticks (w+2) ∧
       Last (seed u 1) (t+1) ∧ Last (seed v 1) t := by
  induction w with
  | zero => exact ⟨3,2,1,rfl,rfl,by decide,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ w ih =>
    obtain ⟨u,v,t,c,d,p,e,a,b⟩:=ih
    have ps : 0<u:=Nat.lt_trans p (Nat.lt_of_succ_le (Nat.le_of_eq d))
    have r : u<2^(w+2):=Nat.le_of_eq c
    have q:=Nat.lt_trans (Nat.lt_of_succ_le (Nat.le_of_eq d)) r
    refine ⟨2^(w+2)+u,2^(w+2)+v,(w+2+1)+t,?_,?_,?_,?_,?_,last_shift (leading p q) b⟩
    · change 2^(w+2)+u+1=2^(w+2+1)
      rw [Nat.add_assoc,c,twice (w+2)]
    · rw [Nat.add_assoc,d]
    · exact Nat.lt_of_lt_of_le p (Nat.le_add_left _ _)
    · change w+2+1+t+1+1=w+2+1+ticks (w+2)
      rw [←e,Nat.add_assoc (w+2+1),Nat.add_assoc (w+2+1)]
    · rw [Nat.add_assoc (w+2+1)]
      exact last_shift (leading ps r) a

theorem two_extremes (w : Nat) :
    ∃ u v, u+1=2^(w+2) ∧ v+1=u ∧
      (∀ i, (run (seed u 1) i).y=0 ↔ ticks (w+2)≤i) ∧
      (∀ i, (run (seed u v) i).y=0 ↔ ticks (w+2)≤i) := by
  obtain ⟨u,v,t,c,d,p,e,a,b⟩:=witnesses w
  have m : move (seed u v)=seed v 1 := by
    have half : 2^(w+1)≤v := by
      have q : 1+1≤2^(w+1) := power_grows (k:=1) (Nat.succ_pos w)
      apply nadd_le_cancel (1+1)
      rw [←Nat.add_assoc v,d,c,twice (w+1)]
      exact Nat.add_le_add_left q _
    have c0 : u<2^(w+1+1):=Nat.le_of_eq c
    have r:=(wide_first (Nat.le_trans (Nat.le_succ v) (Nat.le_of_eq d)) c0 half).1
    have f : u-v=1 := by rw [←d,Nat.add_comm];exact WordRecoveryBasis.subTail _ _
    rw [f] at r
    exact r
  have old := last_shift (m:=1) (s:=seed u v) m b
  rw [Nat.add_comm 1 t] at old
  exact ⟨u,v,c,d,necessary a e,necessary old e⟩

theorem double_unique {x y : Nat} (h : x+x=y+y) : x=y :=
  scale_cancel (by decide : 0<2) (by rw [Nat.two_mul,Nat.two_mul];exact h)

theorem exact_deadlines : ticks 65=2145 ∧ ticks 128=8256 :=
  ⟨double_unique (ticks_law 65),double_unique (ticks_law 128)⟩

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

abbrev Pair := UInt64 × UInt64
def unpack (w : Nat) (p : Pair) : Nat := p.2.toNat+p.1.toNat*w
def value (p : Pair) : Nat := unpack width p
theorem unpack_pair (w : Nat) (x y : UInt64) : unpack w (x,y)=y.toNat+x.toNat*w := rfl
theorem value_pair (x y : UInt64) : value (x,y)=y.toNat+x.toNat*width := unpack_pair width _ _
def single (x : UInt64) : Pair := (0,x)

def sum (p q : Pair) : Pair :=
  (duoCarryWord p.1 p.2 q.1 q.2,duoPlusWord p.2 q.2)
def diff (p q : Pair) : Pair :=
  (duoBorrowWord p.1 p.2 q.1 q.2,duoMinusWord p.2 q.2)
def dot (a b c d : UInt64) : Pair :=
  let low:=duoLowWord a b c d
  (duoUpperWord low (duoResidueWord a b c d),low)

theorem one_word (x : UInt64) : value (single x)=x.toNat := by
  unfold single;rw [value_pair,show (0:UInt64).toNat=0 from rfl,Nat.zero_mul,Nat.add_zero]
theorem interval_width (p : Pair) : value p < (p.1.toNat+1)*width := by
  rw [Nat.succ_mul,Nat.add_comm]
  exact Nat.add_lt_add_right (word_bound p.2) _
theorem full_width (p : Pair) : value p<width*width :=
  Nat.lt_of_lt_of_le (interval_width p) (Nat.mul_le_mul_right _ (word_bound p.1))
theorem low_floor (p : Pair) : p.1.toNat*width≤value p := Nat.le_add_left _ _
theorem strict_word {p q : Pair} (h : p.1.toNat<q.1.toNat) : value p<value q :=
  Nat.lt_of_lt_of_le (interval_width p) (Nat.le_trans (Nat.mul_le_mul_right _ h) (low_floor q))
theorem high_mono {p q : Pair} (h : value p≤value q) : p.1.toNat≤q.1.toNat :=
  Nat.le_of_not_gt (fun z => Nat.not_lt_of_ge h (strict_word z))
theorem low_mono {p q : Pair} (h : value p≤value q) (e : p.1=q.1) : p.2.toNat≤q.2.toNat := by
  unfold value unpack at h; rw [e] at h;exact nadd_le_cancel _ h

theorem exact_value {p q : Pair} (e : value p=value q) : p=q := by
  have a:=Nat.le_of_eq e
  have b:=Nat.le_of_eq e.symm
  have f:=UInt64.toNat_inj.mp (Nat.le_antisymm (high_mono a) (high_mono b))
  have g:=UInt64.toNat_inj.mp (Nat.le_antisymm (low_mono a f) (low_mono b f.symm))
  exact Prod.ext f g

theorem same_iff (p q : Pair) : duoSameWord p.1 p.2 q.1 q.2=1 ↔ value p=value q := by
  constructor
  · intro h
    unfold duoSameWord at h
    by_cases e : p.1=q.1
    · rw [take_if e] at h
      by_cases k : p.2=q.2
      · exact congrArg value (Prod.ext e k)
      · rw [skip_if k] at h;exact absurd h (by decide)
    · rw [skip_if e] at h;exact absurd h (by decide)
  · intro e
    rw [exact_value e]
    unfold duoSameWord;rw [take_if rfl,take_if rfl]

theorem ordered_iff (p q : Pair) : duoOrderedWord p.1 p.2 q.1 q.2=1 ↔ value p≤value q := by
  unfold duoOrderedWord
  cases Nat.lt_or_ge p.1.toNat q.1.toNat with
  | inl h =>
    rw [take_if (show p.1<q.1 from h)]
    exact ⟨fun _ => Nat.le_of_lt (strict_word h),fun _ => rfl⟩
  | inr h =>
    rw [skip_if (show ¬p.1<q.1 from Nat.not_lt_of_ge h)]
    cases Nat.eq_or_lt_of_le h with
    | inr t =>
      have neq : p.1≠q.1:=fun e => Nat.ne_of_gt t (UInt64.toNat_inj.mpr e)
      rw [skip_if neq]
      exact ⟨fun e => absurd e (by decide),fun e => absurd e (Nat.not_le_of_lt (strict_word t))⟩
    | inl v =>
      have eq:=UInt64.toNat_inj.mp v.symm
      rw [take_if eq]
      by_cases e : p.2≤q.2
      · rw [take_if e]
        unfold value unpack;rw [eq]
        exact ⟨fun _ => Nat.add_le_add_right e _,fun _ => rfl⟩
      · rw [skip_if e]
        exact ⟨fun k => absurd k (by decide),fun k => absurd (low_mono k eq) e⟩

theorem present_iff (p : Pair) : duoPresentWord p.1 p.2=1 ↔ 0<value p := by
  unfold duoPresentWord
  cases Nat.eq_zero_or_pos p.1.toNat with
  | inr a =>
    rw [take_if (show 0<p.1 from a)]
    exact ⟨fun _ => Nat.lt_of_lt_of_le (Nat.mul_pos a width_pos) (low_floor p),fun _ => rfl⟩
  | inl a =>
    have zero : ¬(0:UInt64)<p.1:=Nat.not_lt_of_ge (Nat.le_of_eq a)
    unfold value unpack
    rw [skip_if zero,a,Nat.zero_mul]
    by_cases e : (0:UInt64)<p.2
    · rw [take_if e];exact ⟨fun _ => e,fun _ => rfl⟩
    · rw [skip_if e];exact ⟨fun k => absurd k (by decide),fun k => absurd k e⟩

theorem low_law (a b c d : UInt64) :
    (duoLowWord a b c d).toNat=(a.toNat*b.toNat+c.toNat*d.toNat)%width := by
  unfold duoLowWord
  rw [word_plus,low_product,low_product,addReduce _ _ _ width_pos,reduce_other width_pos]

theorem residue_law (a b c d : UInt64) :
    (duoResidueWord a b c d).toNat=(a.toNat*b.toNat+c.toNat*d.toNat)%mask := by
  unfold duoResidueWord
  rw [joint,cross,cross,addReduce _ _ _ mask_pos,reduce_other mask_pos]

theorem high_law (a b : UInt64) :
    (duoUpperWord a b).toNat=top mask a.toNat b.toNat := by
  unfold duoUpperWord
  rw [joint,difference maximum a (word_max a)]
  rfl

theorem dot_iff (a b c d : UInt64) :
    value (dot a b c d)=a.toNat*b.toNat+c.toNat*d.toNat ↔
      a.toNat*b.toNat+c.toNat*d.toNat<capacity := by
  unfold dot
  rw [value_pair,high_law,low_law,residue_law]
  have e:=decode_iff mask_pos (a.toNat*b.toNat+c.toNat*d.toNat)
  unfold decode at e
  rw [show mask+1=width from rfl] at e
  exact e

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

theorem carry_low (x y : UInt64) :
    (x+y< x ∧ (x+y).toNat+width=x.toNat+y.toNat) ∨
    (¬x+y< x) ∧ (x+y).toNat=x.toNat+y.toNat := by
  cases Nat.lt_or_ge (x.toNat+y.toNat) width with
  | inl t =>
    have e:=(word_plus x y).trans (modSmall t)
    exact Or.inr ⟨Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)),e⟩
  | inr t =>
    have l : x.toNat+y.toNat-width<x.toNat := lift_lt (z:=width) (by
      rw [nsub_add t]
      exact Nat.add_lt_add_left (word_bound y) _)
    have e:=(word_plus x y).trans ((dropChunk width_pos t).trans (modSmall (Nat.lt_trans l (word_bound x))))
    exact Or.inl ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq e) l,by rw [e,nsub_add t]⟩

theorem high_ok {s k h : Nat} (e : s=k+h*width) (p : s<width*width) : h<width := by
  apply Nat.lt_of_not_ge
  intro tall
  rw [e] at p
  exact Nat.not_le_of_lt p (Nat.le_trans (Nat.mul_le_mul_right _ tall) (Nat.le_add_left _ _))

theorem sum_sound (p q : Pair) (h : value p+value q<width*width) :
    value (sum p q)=value p+value q := by
  obtain ⟨x,y⟩:=p
  obtain ⟨u,v⟩:=q
  change (y+v).toNat+(duoCarryWord x y u v).toNat*width=
    y.toNat+x.toNat*width+(v.toNat+u.toNat*width)
  change y.toNat+x.toNat*width+(v.toNat+u.toNat*width)<_ at h
  rw [Nat.add_add_add_comm,←nadd_mul] at h ⊢
  unfold duoCarryWord
  rcases carry_low y v with ⟨a,b⟩|⟨a,b⟩
  · have link : y.toNat+v.toNat+(x.toNat+u.toNat)*width=
          (y+v).toNat+(x.toNat+u.toNat+1)*width := by
      rw [Nat.succ_mul,←b,Nat.add_assoc,Nat.add_comm width]
    have cap:=high_ok link h
    rw [take_if a,word_plus (x+u) 1,word_plus x u,show (1:UInt64).toNat=1 from rfl,modSmall (Nat.lt_trans (Nat.lt_succ_self _) cap),
      modSmall cap,link]
  · have cap:=high_ok rfl h
    rw [skip_if a,word_plus x u,modSmall cap,b]

theorem sum_iff (p q : Pair) :
    value (sum p q)=value p+value q ↔ value p+value q<width*width :=
  ⟨fun e => Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (full_width _),sum_sound p q⟩

theorem minus_low {x y : UInt64} (h : x.toNat<y.toNat) :
    (x-y).toNat+y.toNat=x.toNat+width := by
  have add:=nsub_add (Nat.le_of_lt (word_bound y))
  have small : width-y.toNat+x.toNat<width :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (Nat.le_of_eq add)
  rw [UInt64.toNat_sub]
  change (width-y.toNat+x.toNat)%width+y.toNat=_
  rw [modSmall small,Nat.add_right_comm,add,Nat.add_comm]

theorem diff_sound (p q : Pair) (h : value q≤value p) :
    value (diff p q)+value q=value p := by
  obtain ⟨x,y⟩:=p
  obtain ⟨u,v⟩:=q
  have l : u.toNat≤x.toNat:=high_mono h
  change (y-v).toNat+(duoBorrowWord x y u v).toNat*width+
    (v.toNat+u.toNat*width)=y.toNat+x.toNat*width
  rw [Nat.add_add_add_comm,←nadd_mul]
  unfold duoBorrowWord
  cases Nat.lt_or_ge y.toNat v.toNat with
  | inl t =>
    have ne : u.toNat≠x.toNat := fun e => Nat.not_le_of_lt t (low_mono h (UInt64.toNat_inj.mp e))
    have s : 1≤(x-u).toNat:=by rw [difference _ _ l];exact difference_pos (Nat.lt_of_le_of_ne l ne)
    have up : (x-u-1).toNat+u.toNat+1=x.toNat := by
      rw [Nat.add_right_comm,difference _ 1 s,show (1:UInt64).toNat=1 from rfl,nsub_add s,difference _ _ l,nsub_add l]
    rw [take_if (show y<v from t),minus_low t,Nat.add_assoc,Nat.add_comm width,←Nat.succ_mul,←Nat.add_one,up]
  | inr t =>
    rw [skip_if (show ¬y<v from Nat.not_lt_of_ge t),difference _ _ t,difference _ _ l,nsub_add t,nsub_add l]

theorem diff_read (p q : Pair) (h : value q≤value p) :
    value (diff p q)=value p-value q :=
  nadd_cancel _ ((diff_sound _ _ h).trans (nsub_add h).symm)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

def Box (a b c d : Nat) : Prop :=
  b<a ∧ c<b ∧ d<c ∧ 0<d ∧ b+d<a
def legal (a b c d : UInt64) : Prop :=
  duoPermitWord a b c d=1 ∧
   let x:=dot a (duoMinusWord a c) c c
   let y:=dot b (duoPlusWord b d) d d
   duoSameWord x.1 x.2 y.1 y.2=1

theorem gates {p : Prop} [Decidable p] (x : UInt64) :
    (if p then x else 0)=1 ↔ p ∧ x=1 := by
  by_cases a : p
  · rw [take_if a];exact ⟨fun h => ⟨a,h⟩,fun h => h.2⟩
  · rw [skip_if a];exact ⟨fun h => absurd h (by decide),fun h => absurd h.1 a⟩

theorem guard_zero (a b c d : UInt64) :
    duoPermitWord a b c d=1 ↔ Box a.toNat b.toNat c.toNat d.toNat := by
  unfold duoPermitWord
  constructor
  · intro yes
    obtain ⟨pd,s⟩:=(gates _).mp yes
    obtain ⟨dc,s⟩:=(gates _).mp s
    obtain ⟨cb,s⟩:=(gates _).mp s
    obtain ⟨ba,s⟩:=(gates _).mp s
    have e : d.toNat≤a.toNat:=Nat.le_of_lt (Nat.lt_trans dc (Nat.lt_trans cb ba))
    have l : b.toNat<(a-d).toNat:=((gates _).mp s).1
    rw [difference _ _ e] at l
    exact ⟨ba,cb,dc,pd,Nat.lt_of_lt_of_le (Nat.add_lt_add_right l _) (Nat.le_of_eq (nsub_add e))⟩
  · rintro ⟨ab,bc,cd,p,cut⟩
    have e : d.toNat≤a.toNat:=Nat.le_of_lt (Nat.lt_trans cd (Nat.lt_trans bc ab))
    have l : b.toNat<(a-d).toNat:=by
      rw [difference _ _ e]
      exact lift_lt (z:=d.toNat) (by rw [nsub_add e];exact cut)
    rw [take_if (show (0:UInt64)<d from p),take_if (show d<c from cd),
      take_if (show c<b from bc),take_if (show b<a from ab),take_if (show b<a-d from l)]

theorem norms {a b c d : Nat} (h : Box a b c d) :
    a*(a-c)+c*c ≤ a*a ∧ b*(b+d)+d*d ≤ a*a ∧ a*b+c*d ≤ a*a ∧ a*c+b*d ≤ a*a := by
  have ca:=Nat.le_of_lt (Nat.lt_trans h.2.1 h.1)
  have ba:=Nat.le_of_lt h.1
  have bd:=Nat.le_of_lt h.2.2.2.2
  have cd:=Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h.2.1) d) bd
  refine ⟨?_,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ca) _)
      (Nat.le_of_eq (by rw [←Nat.mul_add,nsub_add ca]))
  · calc
      _ ≤ b*(b+d)+d*(b+d) := Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.le_add_left _ _)) _
      _ = (b+d)*(b+d) := (nadd_mul ..).symm
      _ ≤ a*a := Nat.le_trans (Nat.mul_le_mul_right _ bd) (Nat.mul_le_mul_left _ bd)
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ca) _)
      (by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ bd)
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ba) _)
      (by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ cd)

theorem rectangle_safety {a b c d : UInt64}
    (h : Box a.toNat b.toNat c.toNat d.toNat) :
    value (dot a b c d)=a.toNat*b.toNat+c.toNat*d.toNat ∧
    value (dot a c b d)=a.toNat*c.toNat+b.toNat*d.toNat := by
  have e:=norms h
  exact ⟨(dot_iff _ _ _ _).mpr (Nat.lt_of_le_of_lt e.2.2.1 (fits_product a a)),
    (dot_iff _ _ _ _).mpr (Nat.lt_of_le_of_lt e.2.2.2 (fits_product a a))⟩

theorem comparison_safety {a b c d : UInt64}
    (h : Box a.toNat b.toNat c.toNat d.toNat) :
    value (dot a (duoMinusWord a c) c c)=a.toNat*(a.toNat-c.toNat)+c.toNat*c.toNat ∧
    value (dot b (duoPlusWord b d) d d)=b.toNat*(b.toNat+d.toNat)+d.toNat*d.toNat := by
  have e:=norms h
  have u : (duoMinusWord a c).toNat=a.toNat-c.toNat :=
    difference _ _ (Nat.le_of_lt (Nat.lt_trans h.2.1 h.1))
  have v : (duoPlusWord b d).toNat=b.toNat+d.toNat :=
    (word_plus b d).trans (modSmall (Nat.lt_trans h.2.2.2.2 (word_bound a)))
  have l:=Nat.lt_of_le_of_lt e.1 (fits_product a a)
  have r:=Nat.lt_of_le_of_lt e.2.1 (fits_product a a)
  rw [←u] at l ⊢
  rw [←v] at r ⊢
  exact ⟨(dot_iff _ _ _ _).mpr l,(dot_iff _ _ _ _).mpr r⟩

theorem reduced_equation {a b c d : Nat} (h : c≤a) :
    a*(a-c)+c*c=b*(b+d)+d*d ↔ Equation a b c d := by
  have e : a*c+(a*(a-c)+c*c)=a*a+c*c := by
    rw [←Nat.add_assoc,←Nat.mul_add,Nat.add_comm c,nsub_add h]
  have f : b*(b+d)+d*d=b*b+d*d+b*d := by nring
  constructor
  · intro t
    rw [f] at t
    exact (standard_iff _ _ _ _).mpr (by rw [←e,t])
  · intro t
    have v:=(standard_iff _ _ _ _).mp t
    rw [←e,←f,Nat.add_comm (a*c),Nat.add_comm (a*c)] at v
    exact nadd_cancel _ v

theorem legal_iff (a b c d : UInt64) : legal a b c d ↔ Valid a.toNat b.toNat c.toNat d.toNat := by
  constructor
  · rintro ⟨g,f⟩
    have h:=(guard_zero _ _ _ _).mp g
    obtain ⟨x,y⟩:=comparison_safety h
    have r:=(same_iff (dot a (duoMinusWord a c) c c) (dot b (duoPlusWord b d) d d)).mp f
    rw [x,y] at r
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(reduced_equation (Nat.le_of_lt (Nat.lt_trans h.2.1 h.1))).mp r⟩
  · intro s
    have h : Box a.toNat b.toNat c.toNat d.toNat :=
      ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,the_gap s⟩
    obtain ⟨x,y⟩:=comparison_safety h
    refine ⟨(guard_zero _ _ _ _).mpr h,(same_iff (dot a (duoMinusWord a c) c c)
      (dot b (duoPlusWord b d) d d)).mpr ?_⟩
    rw [x,y]
    exact (reduced_equation (Nat.le_of_lt (Nat.lt_trans h.2.1 h.1))).mpr s.2.2.2.2

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis
abbrev Device := Cell Pair
def unpackState (s : Device) : State := ⟨value s.x,value s.y,value s.d⟩
def entry (p q : Pair) : Device := ⟨p,q,q⟩
def cycle (s : Device) :=
  duoModeWord s.x.1 s.x.2 s.y.1 s.y.2 s.d.1 s.d.2
def ports (s : Device) (i : UInt64) : Device :=
  let r:=diff s.x s.d
  let k:=sum s.d s.d
  let a:=(duoFirstWord i s.x.1 s.y.1 r.1,duoFirstWord i s.x.2 s.y.2 r.2)
  let b:=(duoSecondWord i s.y.1 r.1,duoSecondWord i s.y.2 r.2)
  let d:=(duoOffsetWord i s.d.1 k.1 b.1,duoOffsetWord i s.d.2 k.2 b.2)
  ⟨a,b,d⟩
def press (s : Device) := ports s (cycle s)
def repeatSteps (s : Device) : Nat → Device
  | 0 => s
  | n+1 => press (repeatSteps s n)

theorem switches {p q : Prop} [Decidable p] [Decidable q] {x y z w : UInt64}
    (l : p ↔ q) (e : q → x=z) (n : y=w) : (if p then x else y)=(if q then z else w) := by
  by_cases a : q
  · rw [take_if a,take_if (l.mpr a)];exact e a
  · rw [skip_if a,skip_if (fun k => a (l.mp k))];exact n

theorem cycle_guard (s : Device) :
    cycle s=phase (unpackState s) := by
  unfold cycle duoModeWord phase
  refine switches (present_iff s.y) (fun _ => ?_) rfl
  refine switches (ordered_iff s.y s.d) (fun _ => ?_) rfl
  refine switches (ordered_iff s.d s.x) (fun h => ?_) rfl
  have l:=ordered_iff s.d (diff s.x s.d)
  have p:=ordered_iff s.y (diff s.x s.d)
  rw [diff_read _ _ h] at l p
  exact switches l (fun _ => rfl) (switches p (fun _ => rfl) rfl)

theorem ports0 (s : Device) : ports s 0=s := rfl
theorem ports1 (s : Device) : ports s 1=⟨s.x,s.y,sum s.d s.d⟩ := rfl
theorem ports2 (s : Device) : ports s 2=entry (diff s.x s.d) s.y := rfl
theorem ports3 (s : Device) : ports s 3=entry s.y (diff s.x s.d) := rfl

theorem entry_value (x y : Pair) : unpackState (entry x y)=seed (value x) (value y) := rfl

theorem all_cells (s : Device) : unpackState (press s)=move (unpackState s) := by
  unfold press move
  rw [cycle_guard]
  rcases cases_of (unpackState s) with t|⟨a,⟨t,z⟩|⟨t,_,_⟩|⟨t,_⟩⟩
  · rw [t,ports0,shift_zero]
  · have le : value s.d+value s.d≤value s.x :=
      Nat.le_trans (Nat.add_le_add_right z _) (Nat.le_of_eq (nsub_add a.2.2))
    have cap:=Nat.lt_of_le_of_lt le (full_width _)
    rw [t,ports1,shift_one]
    change (⟨_,_,value (sum s.d s.d)⟩ : State)=_
    rw [sum_sound _ _ cap];rfl
  · rw [t,ports2,entry_value,diff_read _ _ a.2.2,shift_two];rfl
  · rw [t,ports3,entry_value,diff_read _ _ a.2.2,shift_three];rfl

theorem conservation_test (s t : Device) :
    Law (unpackState s) (unpackState t) ↔ t=press s := by
  constructor
  · intro h
    have e:=((law_iff _ _).mp h).trans (all_cells s).symm
    have a:=exact_value (p:=t.x) (q:=(press s).x) (congrArg Cell.x e)
    have b:=exact_value (p:=t.y) (q:=(press s).y) (congrArg Cell.y e)
    have d:=exact_value (p:=t.d) (q:=(press s).d) (congrArg Cell.d e)
    rw [show t=⟨t.x,t.y,t.d⟩ from rfl,a,b,d]
  · intro e;rw [e];exact (law_iff _ _).mpr (all_cells s)

theorem all_clocks (s : Device) (n : Nat) :
    unpackState (repeatSteps s n)=run (unpackState s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unpackState (press (repeatSteps s n))=move (run (unpackState s) n)
    rw [all_cells,ih]

theorem coupled_motion (s : Device) (a : Nat → Device) :
    a 0=s ∧ (∀ n, Law (unpackState (a n)) (unpackState (a (n+1)))) ↔
    ∀ n, a n=repeatSteps s n ∧ unpackState (a n)=run (unpackState s) n := by
  constructor
  · rintro ⟨z,h⟩ n
    have e : a n=repeatSteps s n := by
      induction n with
      | zero => exact z
      | succ n ih => rw [(conservation_test _ _).mp (h n),ih];rfl
    exact ⟨e,by rw [e,all_clocks]⟩
  · intro g
    refine ⟨(g 0).1,fun n => (conservation_test _ _).mpr ?_⟩
    rw [(g n).1,(g (n+1)).1];rfl

theorem physical (s : Device) (n : Nat) :
    value (repeatSteps s n).x+value (repeatSteps s n).y+spent (unpackState s) n=
     value s.x+value s.y := by
  have h:=accumulated (unpackState s) n
  rw [←all_clocks] at h
  exact h

theorem reached {w : Nat} {p q : Pair} (low : value q≤value p)
    (bound : value p<2^w) (i : Nat) (late : ticks w≤i) :
    value (repeatSteps (entry p q) i).y=0 ∧
    Greatest (value p) (value q) (value (repeatSteps (entry p q) i).x) := by
  have a:=timed low bound i late
  rw [←entry_value,←all_clocks] at a
  exact a

theorem end128 {p q : Pair} (low : value q≤value p) (i : Nat) (late : 8256≤i) :
    value (repeatSteps (entry p q) i).y=0 ∧
    Greatest (value p) (value q) (value (repeatSteps (entry p q) i).x) :=
  reached (w:=128) low (full_width p) i (Nat.le_trans (Nat.le_of_eq exact_deadlines.2) late)

theorem end65 {p q : Pair} (low : value q≤value p) (small : value p<width+width)
    (i : Nat) (late : 2145≤i) :
    value (repeatSteps (entry p q) i).y=0 ∧
    Greatest (value p) (value q) (value (repeatSteps (entry p q) i).x) :=
  reached (w:=65) low small i (Nat.le_trans (Nat.le_of_eq exact_deadlines.1) late)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis
def readG (a b c d : UInt64) (n : Nat) : Pair :=
  (repeatSteps (entry (sum (single a) (single d)) (diff (single b) (single c))) n).x
def readJ (a b c d : UInt64) (n : Nat) : Pair :=
  (repeatSteps (entry (sum (single b) (single c)) (diff (single a) (single d))) n).x

theorem single_sum (a b : UInt64) :
    value (sum (single a) (single b))=a.toNat+b.toNat := by
  have t:=Nat.lt_trans (fits_sum a b) (by decide : capacity<width*width)
  rw [←one_word a,←one_word b] at t ⊢
  exact sum_sound _ _ t

theorem single_diff {a b : UInt64} (h : b.toNat≤a.toNat) :
    value (diff (single a) (single b))=a.toNat-b.toNat := by
  rw [←one_word a,←one_word b] at h ⊢
  exact diff_read _ _ h

theorem read_at {x y u v : UInt64} (h : v.toNat≤u.toNat)
    (e : u.toNat-v.toNat≤x.toNat+y.toNat) (n : Nat) (l : 2145≤n) :
    Greatest (x.toNat+y.toNat) (u.toNat-v.toNat)
      (value (repeatSteps (entry (sum (single x) (single y)) (diff (single u) (single v))) n).x) := by
  have lt:=Nat.add_lt_add (word_bound x) (word_bound y)
  rw [←single_sum x y] at e lt ⊢
  rw [←single_diff h] at e ⊢
  exact (end65 e lt n l).2

theorem split_read {a b c d : UInt64} (e : legal a b c d)
    (m n : Nat) (lm : 2145≤m) (ln : 2145≤n) :
    Split a.toNat b.toNat c.toNat d.toNat
      (value (readG a b c d m)) (value (readJ a b c d n)) := by
  have h:=(legal_iff _ _ _ _).mp e
  have dc:=Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.1 h.1)
  have f:=smaller (Nat.lt_trans h.2.2.2.1 h.2.2.1) (Nat.le_of_lt h.2.1)
  have r:=smaller h.2.2.2.1 (Nat.le_of_lt dc)
  apply split_valid h
  · exact read_at (Nat.le_of_lt h.2.1)
      (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans f h.1)) (Nat.le_add_right _ _)) m lm
  · exact read_at (Nat.le_of_lt dc) (Nat.le_of_lt (Nat.lt_trans r (below_sum h))) n ln

theorem one_iff (p : Pair) : p.1=0 ↔ value p<width := by
  constructor
  · intro l
    have e : p=single p.2:=Prod.ext l rfl
    rw [e,one_word];exact word_bound _
  · intro e
    have t : p.1.toNat<1 := by
      apply Nat.lt_of_not_ge
      intro one
      have l : width≤p.1.toNat*width :=
        Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ one)
      exact Nat.not_le_of_lt e (Nat.le_trans l (low_floor _))
    exact UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t))

theorem low_read {p : Pair} (h : value p<width) : p.2.toNat=value p := by
  have e : p=single p.2:=Prod.ext ((one_iff _).mpr h) rfl
  exact (one_word p.2).symm.trans (congrArg value e).symm

theorem mixer (x y : Pair) (a : value x<width) (b : value y<width) :
    value (dot x.2 y.2 0 0)=value x*value y := by
  have eq : (0:UInt64).toNat*(0:UInt64).toNat=0:=rfl
  have small : x.2.toNat*y.2.toNat+(0:UInt64).toNat*(0:UInt64).toNat<capacity := by
    rw [eq,Nat.add_zero]
    exact fits_product x.2 y.2
  rw [(dot_iff x.2 y.2 0 0).mpr small,eq,Nat.add_zero,low_read a,low_read b]

theorem simultaneous {a b c d : UInt64} (e : legal a b c d)
    (m n i : Nat) (lm : 2145≤m) (ln : 2145≤n) (li : 8256≤i) :
    let g:=readG a b c d m
    let j:=readJ a b c d n
    let p:=dot a b c d
    let x:=dot a c b d
    g.1=0 ∧ j.1=0 ∧ Split a.toNat b.toNat c.toNat d.toNat (value g) (value j) ∧
    value p=a.toNat*b.toNat+c.toNat*d.toNat ∧
    value x=a.toNat*c.toNat+b.toNat*d.toNat ∧
    (repeatSteps (entry p x) i).x=dot g.2 j.2 0 0 := by
  have h:=(legal_iff _ _ _ _).mp e
  have f:=split_read e _ _ lm ln
  have q:=(guard_zero _ _ _ _).mp e.1
  obtain ⟨p,x⟩:=rectangle_safety q
  have gl:=Nat.lt_trans f.2.1 (word_bound b)
  have jl:=Nat.lt_trans f.2.2.2.1 (word_bound a)
  refine ⟨(one_iff _).mpr gl,(one_iff _).mpr jl,f,p,x,exact_value ?_⟩
  have l : value (dot a c b d)≤value (dot a b c d) := by
    rw [x,p,←(valid_rectangle h).2.1]
    exact Nat.le_add_right _ _
  have direct:=(end128 l i li).2
  rw [p,x] at direct
  exact (greatest_eq direct f.2.2.2.2.1).trans (mixer _ _ gl jl).symm

end CoupledFactor
