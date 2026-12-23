/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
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

instance : Machine UInt32 where
  size := 4294967296
  toNat := UInt32.toNat
  toNat_lt := UInt32.toNat_lt
  toNat_inj := fun _ _ h => UInt32.toNat_inj.mp h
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

instance : Machine UInt16 where
  size := 65536
  toNat := UInt16.toNat
  toNat_lt := UInt16.toNat_lt
  toNat_inj := fun _ _ h => UInt16.toNat_inj.mp h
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

instance : Machine UInt8 where
  size := 256
  toNat := UInt8.toNat
  toNat_lt := UInt8.toNat_lt
  toNat_inj := fun _ _ h => UInt8.toNat_inj.mp h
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

theorem overfull_stops {s d c : Nat} (h : c < d) (q : Nat) : pulse s d c q=0 := by
  have t := (supply s d c q).2
  rw [sub_empty (Nat.le_of_lt h)] at t
  exact Nat.le_antisymm t (Nat.zero_le _)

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

theorem true_total (a b c : W) (z : W × W) (u : Nat → W) (k : Nat) :
    Machine.toNat (run a b c z u k).1 + Machine.toNat (run a b c z u k).2 =
      Machine.toNat z.1 + Machine.toNat z.2 := by
  have t := run_truth a b c z u k
  exact (congrArg (fun r : Nat × Nat => r.1+r.2) t).trans
    (conservation _ _ _ _ _ _)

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

theorem overfull_forever (a b s d c : Nat) (u : Nat → Nat) (k : Nat) (h : c ≤ d) :
    run a b c (s,d) u k = (s,d) := by
  obtain ⟨m,v,_,e⟩ := accounting a b s d c u k
  have r := v.2
  rw [sub_empty h] at r
  rw [e,Nat.le_antisymm r (Nat.zero_le _)]
  rfl

theorem machine_bounds {W : Type} [Machine W] (a b s d c : W) (u : Nat → W) (k : Nat) :
    Bounds (Machine.toNat s) (Machine.toNat d) (Machine.toNat c)
      (readPair (run a b c (s,d) u k)) := by
  rw [run_truth]
  exact bounded _ _ _ _ _ _ _

theorem machine_overfull {W : Type} [Machine W] (a b s d c : W) (u : Nat → W) (k : Nat)
    (h : Machine.toNat c ≤ Machine.toNat d) :
    run a b c (s,d) u k = (s,d) := by
  have e := (run_truth a b c (s,d) u k).trans (overfull_forever _ _ _ _ _ _ _ h)
  have first : (run a b c (s,d) u k).1=s := Machine.toNat_inj _ _ (congrArg Prod.fst e)
  have last : (run a b c (s,d) u k).2=d := Machine.toNat_inj _ _ (congrArg Prod.snd e)
  change ((run a b c (s,d) u k).1,(run a b c (s,d) u k).2)=(s,d)
  rw [first,last]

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

theorem any_time (a b s d c m : Nat) :
    (∃ k, Paid a b s d c m k) ↔ Fits s d c m ∧ Pay a b m := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    have e := (reached_iff a b s d c m k).mp hk
    exact ⟨e.1,by_time_forgets e.2⟩
  · intro h
    exact ⟨m,(paid_later _ _ _ _ _ _ _ (Nat.le_refl _)).mpr h⟩

/-- Canonical initial conditions remove both resource restrictions. -/
theorem original_payment (a b m : Nat) :
    Paid a b m 0 m m m ↔ Pay a b m := by
  have h := paid_later a b m 0 m m m (Nat.le_refl _)
  exact ⟨fun w => (h.mp w).2,fun v => h.mpr ⟨⟨Nat.le_refl m,Nat.le_refl m⟩,v⟩⟩

def Frontier (a b : Nat) : Prop :=
  (∀ s d c k : Nat, ¬ Paid a b s d c (a*b-a-b) k) ∧
  ∀ s d c m : Nat, a*b-a-b<m → Fits s d c m → Paid a b s d c m m

/-- There is no hidden stock or capacity hypothesis on the underlying number theory.
    The equivalence holds even for dose sizes for which the two statements fail. -/
theorem frontier_iff (a b : Nat) :
    Frontier a b ↔ ¬ Pay a b (a*b-a-b) ∧ ∀ m : Nat, a*b-a-b<m → Pay a b m := by
  constructor
  · intro h
    constructor
    · intro p
      exact h.1 _ _ _ _ ((original_payment a b _).mpr p)
    · intro m gt
      exact (original_payment a b m).mp (h.2 m 0 m m gt ⟨Nat.le_refl m,Nat.le_refl m⟩)
  · intro h
    constructor
    · intro s d c k p
      exact h.1 (by_time_forgets ((reached_iff _ _ _ _ _ _ k).mp p).2)
    · intro s d c m gt fit
      exact (paid_later a b s d c m m (Nat.le_refl _)).mpr ⟨fit,h.2 m gt⟩

theorem true_frontier {a b : Nat} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) :
    Frontier a b := (frontier_iff a b).mpr (sylvester ha hb cop)

theorem word64_later (a b s d c : UInt64) (m k : Nat) (t : m≤k) :
    PaidWord a b s d c m k ↔ Fits s.toNat d.toNat c.toNat m ∧ Pay a.toNat b.toNat m := by
  have h := word_characterization encodes64 (by decide) a b s d c m k
  exact ⟨fun f => ⟨(h.mp f).1,by_time_forgets (h.mp f).2⟩,
    fun v => h.mpr ⟨v.1,by_time_complete v.2 t⟩⟩

/-- Both halves of the number-theoretic result concern machine trajectories,
    including the impossibility at every time and a deadline for all feasible higher levels. -/
theorem word64_frontier {a b : UInt64} (ha : 1<a.toNat) (hb : 1<b.toNat)
    (cop : a.toNat.Coprime b.toNat) :
    (∀ (s d c : UInt64) (k : Nat), ¬ PaidWord a b s d c
      (a.toNat*b.toNat-a.toNat-b.toNat) k) ∧
    ∀ (s d c : UInt64) (m : Nat), a.toNat*b.toNat-a.toNat-b.toNat<m →
      Fits s.toNat d.toNat c.toNat m → PaidWord a b s d c m m := by
  have h := true_frontier ha hb cop
  exact ⟨fun s d c k p => h.1 s.toNat d.toNat c.toNat k (word_to_true _ _ _ _ _ _ _ p),
    fun s d c m gt fit => true_to_word encodes64 (by decide) a b s d c m m
      (h.2 _ _ _ m gt fit)⟩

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

def order64 (x y t : UInt64) : UInt64 :=
  if t < x then 0 else if t - x < y then 1 else 2

def board (a b c : UInt64) (z : UInt64 × UInt64) (u : Nat → UInt64) :
    Nat → UInt64 × UInt64
  | 0 => z
  | k+1 =>
    let w := board a b c z u k
    (reserve64 w.1 w.2 c a b (u k),level64 w.1 w.2 c a b (u k))

theorem ports (s d c a b u : UInt64) :
    (requested64 a b u = pick a b u) ∧ (allowed64 s d c u = pulse s d c u) ∧
    (reserve64 s d c a b u,level64 s d c a b u) = step a b c u (s,d) ∧
    order64 a b u = schedule a b u := ⟨rfl,rfl,rfl,rfl⟩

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

theorem schedule64_all (x y t : UInt64) :
    (order64 x y t).toNat = schedule x.toNat y.toNat t.toNat :=
  schedule_read x y t (by decide)

theorem board_iff (a b s d c : UInt64) (m k : Nat) :
    (∃ u : Nat → UInt64, (board a b c (s,d) u k).2.toNat=d.toNat+m) ↔
      m≤s.toNat ∧ m≤c.toNat-d.toNat ∧
      ∃ x y, m=a.toNat*x+b.toNat*y ∧ x+y≤k := by
  have v := word64_iff a b s d c m k
  constructor
  · intro h
    obtain ⟨u,e⟩ := h
    rw [board_run] at e
    exact v.mp ⟨u,e⟩
  · intro h
    obtain ⟨u,e⟩ := v.mpr h
    refine ⟨u,?_⟩
    rw [board_run]
    exact e

/-- A direct witness. Once the external clock reaches its largest representable
    value, holding it there keeps the schedule idle forever. -/
theorem command_witness (a b s d c : UInt64) (m k : Nat) (h : PaidWord a b s d c m k) :
    ∃ x y : UInt64, m=a.toNat*x.toNat+b.toNat*y.toNat ∧
      x.toNat+y.toNat≤k ∧ x.toNat+y.toNat≤m ∧
      readPair (board a b c (s,d)
        (fun i => order64 x y (UInt64.ofNat (stamp UInt64 i))) k) = (s.toNat-m,d.toNat+m) := by
  have aux := (word_characterization encodes64 (by decide) a b s d c m k).mp h
  obtain ⟨x,y,r,t,w⟩ := trim_counts aux.2
  have lim := Nat.le_trans w (Nat.le_trans aux.1.1 (upper s))
  have top := Nat.lt_of_le_of_lt lim (limit_below UInt64)
  have ex : (UInt64.ofNat x).toNat=x :=
    encodes64 x (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) top)
  have ey : (UInt64.ofNat y).toNat=y :=
    encodes64 y (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) top)
  refine ⟨UInt64.ofNat x,UInt64.ofNat y,?_⟩
  rw [ex,ey]
  refine ⟨r,t,w,?_⟩
  have fit := aux.1
  rw [board_run,r]
  rw [r] at fit
  exact full_order encodes64 (by decide) a b s d c lim t fit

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

theorem deadline_bound {a b k m : Nat} (h : ByTime a b m k) :
    m ≤ high a b * k := by
  obtain ⟨x,y,r,t⟩ := h
  have v := Nat.mul_le_mul_left (high a b) t
  rw [Nat.mul_add] at v
  rw [r]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right x (high_both a b).1)
    (Nat.mul_le_mul_right y (high_both a b).2)) v

theorem deadline_matters :
    (¬ PaidWord 2 3 4 0 (4 : UInt64) 4 1) ∧ PaidWord 2 3 4 0 (4 : UInt64) 4 2 := by
  constructor
  · intro h
    have e := (word64_iff _ _ _ _ _ _ _).mp h
    have r : 4 ≤ 3 := deadline_bound e.2.2
    exact (by decide : ¬ (4 : Nat) ≤ 3) r
  · exact (word64_iff _ _ _ _ _ _ _).mpr ⟨Nat.le_refl _,Nat.le_refl _,2,0,rfl,Nat.le_refl _⟩

theorem resources_matter :
    (¬ PaidWord 2 3 4 1 (4 : UInt64) 4 2) ∧
    (¬ PaidWord 2 3 3 0 (4 : UInt64) 4 2) := by
  have h : ¬ (4 : Nat) ≤ 3 := by decide
  exact ⟨fun p => h ((word64_iff _ _ _ _ _ _ _).mp p).2.1,
    fun p => h ((word64_iff _ _ _ _ _ _ _).mp p).1⟩

theorem gap_at_one (s d c : UInt64) (k : Nat) : ¬ PaidWord 2 3 s d c 1 k :=
  (word64_frontier (a:=2) (b:=3) (by decide) (by decide) (by decide)).1 s d c k

theorem shared_factor : ¬ Pay 2 4 7 := by
  intro z
  obtain ⟨x,y,e⟩ := z
  have eqn : 4*y=2*(y+y) := by
    rw [Nat.mul_comm 4, Nat.mul_add, Nat.mul_comm 2 y,
      show (4:Nat)=2+2 from rfl, Nat.mul_add]
  rw [eqn,← Nat.mul_add] at e
  by_cases h : x+(y+y)<4
  · have u := Nat.mul_le_mul_left 2 (show x+(y+y)≤3 from Nat.le_of_succ_le_succ h)
    exact (by decide : ¬ (7 : Nat)≤6) (Nat.le_trans (Nat.le_of_eq e) u)
  have v := Nat.mul_le_mul_left 2 (Nat.le_of_not_lt h)
  exact (by decide : ¬ (8 : Nat)≤7) (Nat.le_trans v (Nat.le_of_eq e.symm))

theorem shared_factor_blocks : ¬ Frontier 2 4 :=
  fun h => shared_factor (((frontier_iff 2 4).mp h).2 7 (by decide))

/-- Moving exactly to the upper endpoint is valid. Asking for one more
    would give zero instead of the true level if the guard were omitted. -/
theorem one_beyond :
    step 2 3 18446744073709551615 0 ((2:UInt64),18446744073709551613) =
      (0,18446744073709551615) ∧
    step 2 3 18446744073709551615 0 ((2:UInt64),18446744073709551614) =
      (2,18446744073709551614) ∧
    move (2:UInt64) 18446744073709551614 2 = (0,0) ∧
    move (2:Nat) 18446744073709551614 2 = (0,18446744073709551616) ∧
    ¬ Exact (2:UInt64) 18446744073709551614 2 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro e
  exact (by decide : ¬ (0 : Nat)=18446744073709551616) (congrArg Prod.snd e)

theorem one_short :
    step 2 3 2 0 ((1:UInt64),0)=(1,0) ∧
    move (1:UInt64) 0 2 = (18446744073709551615,2) ∧
    move (1:Nat) 0 2 = (0,2) ∧ ¬ Exact (1:UInt64) 0 2 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro e
  exact (by decide : ¬ (18446744073709551615 : Nat)=0) (congrArg Prod.fst e)

/-- Word exactness alone does not ensure a smaller capacity is honoured. -/
theorem overfull_control :
    (0:UInt64)-1=18446744073709551615 ∧
    step 2 3 0 0 ((2:UInt64),1)=(2,1) ∧
    move (2:UInt64) 1 2 = (0,3) ∧ Exact (2:UInt64) 1 2 ∧ ¬ Law 2 1 0 2 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro h
  exact (by decide : ¬ (3:Nat)≤1) h.2

theorem summed_clock_fails :
    order64 18446744073709551615 18446744073709551615 18446744073709551615=1 ∧
    (18446744073709551615:UInt64)+18446744073709551615=18446744073709551614 ∧
    ¬ (18446744073709551615:UInt64)<18446744073709551614 :=
  ⟨rfl,rfl,by decide⟩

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

/-- One transfer, read on a general scale, on exact quantities, and on words.
    No precondition on the starting levels or on the command stream. The
    coprimality hypotheses concern only the two sharp frontier statements. -/
theorem one_transition :
    (∀ (R : Type) [Tally R] [Scale R] (a b c : R) (z : R × R) (u : Nat → R) (k : Nat),
      Tally.add (run a b c z u k).1 (run a b c z u k).2 = Tally.add z.1 z.2) ∧
    (∀ s d c p : Nat, Law s d c p ↔ Fits s d c p) ∧
    (∀ (a b s d c : Nat) (u : Nat → Nat) (k : Nat),
      Bounds s d c (run a b c (s,d) u k)) ∧
    (∀ s d c a b u : UInt64, requested64 a b u = pick a b u ∧
      allowed64 s d c u = pulse s d c u ∧
      (reserve64 s d c a b u,level64 s d c a b u) = step a b c u (s,d) ∧
      order64 a b u = schedule a b u) ∧
    (∀ s d c p : UInt64, Law s.toNat d.toNat c.toNat p.toNat ↔
      Exact s d p ∧ (move s d p).2.toNat ≤ high d.toNat c.toNat) ∧
    (∀ s d p : UInt64, Law s.toNat d.toNat 18446744073709551615 p.toNat ↔ Exact s d p) ∧
    (∀ (a b s d c : UInt64) (u : Nat → UInt64) (k : Nat),
      readPair (board a b c (s,d) u k) =
        run a.toNat b.toNat c.toNat (s.toNat,d.toNat) (fun i => (u i).toNat) k ∧
      Bounds s.toNat d.toNat c.toNat (readPair (board a b c (s,d) u k))) ∧
    (∀ (a b s d c : UInt64) (m k : Nat),
      (∃ u : Nat → UInt64, (board a b c (s,d) u k).2.toNat=d.toNat+m) ↔
      m≤s.toNat ∧ m≤c.toNat-d.toNat ∧
        ∃ x y, m=a.toNat*x+b.toNat*y ∧ x+y≤k) ∧
    (∀ (a b : Nat), 1<a → 1<b → a.Coprime b →
      Frontier a b ∧ ¬ Pay a b (a*b-a-b) ∧ ∀ m : Nat, a*b-a-b<m → Pay a b m) ∧
    (∀ (a b : UInt64), 1<a.toNat → 1<b.toNat → a.toNat.Coprime b.toNat →
      (∀ (s d c : UInt64) (k : Nat), ¬ PaidWord a b s d c
        (a.toNat*b.toNat-a.toNat-b.toNat) k) ∧
      ∀ (s d c : UInt64) (m : Nat), a.toNat*b.toNat-a.toNat-b.toNat<m →
        Fits s.toNat d.toNat c.toNat m → PaidWord a b s d c m m) := by
  refine ⟨@conservation,law_iff,bounded,ports,?_,fun s d p => law_at_limit s d p,
    board_law,board_iff,?_,@word64_frontier⟩
  · intro s d c p
    exact law_execution s d p c.toNat (Machine.toNat_lt c)
  · intro a b ha hb cop
    have result := true_frontier ha hb cop
    exact ⟨result,(frontier_iff a b).mp result⟩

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

/-- Reachability does not depend on the word size for quantities that fit.
    The input stream is allowed to be different at each width. -/
def ImplementsPayments (W : Type) [Machine W] : Prop :=
  ∀ (a b s d c : W) (m k : Nat), PaidWord a b s d c m k ↔
    Fits (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) m ∧
    ByTime (Machine.toNat a) (Machine.toNat b) m k

theorem standard_widths :
    ImplementsPayments UInt8 ∧ ImplementsPayments UInt16 ∧
    ImplementsPayments UInt32 ∧ ImplementsPayments UInt64 := by
  have e8 : Encodes UInt8.ofNat := by
    intro n h
    change n%256=n
    exact modSmall h
  have e16 : Encodes UInt16.ofNat := by
    intro n h
    change n%65536=n
    exact modSmall h
  have e32 : Encodes UInt32.ofNat := by
    intro n h
    change n%4294967296=n
    exact modSmall h
  exact ⟨word_characterization e8 (by decide), word_characterization e16 (by decide),
    word_characterization e32 (by decide), word_characterization encodes64 (by decide)⟩

theorem enlarge {V W : Type} [Machine V] [Machine W]
    (small : ImplementsPayments V) (big : ImplementsPayments W)
    (a b s d c : V) (a' b' s' d' c' : W)
    (ha : Machine.toNat a=Machine.toNat a') (hb : Machine.toNat b=Machine.toNat b')
    (hs : Machine.toNat s=Machine.toNat s') (hd : Machine.toNat d=Machine.toNat d')
    (hc : Machine.toNat c=Machine.toNat c') (m k : Nat) :
    PaidWord a b s d c m k ↔ PaidWord a' b' s' d' c' m k := by
  have low := small a b s d c m k
  rw [ha,hb,hs,hd,hc] at low
  exact Iff.trans low (big a' b' s' d' c' m k).symm

end
end Frobenius.Transfer
