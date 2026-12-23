/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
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
/-- `ring_eq l rfl` proves a commutative-ring identity whose atoms are listed in `l`. -/
theorem ring_eq (l : List Int) {a b : Int} {ea eb : Ex} [ra : Reify l a ea] [rb : Reify l b eb]
    (h : isNil (norm (.sub ea eb)) = true) : a = b := by
  rw [← ra.ok, ← rb.ok]; exact ring_ok _ ea eb h

end CoinArithmetic

namespace Frobenius
open CoinArithmetic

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

def readCommands (u : Nat → W) (i : Nat) : Nat := Machine.toNat (u i)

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

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

def Encodes (pack : Nat → W) : Prop :=
  ∀ n : Nat, n < Machine.size W → Machine.toNat (pack n) = n

theorem encodes64 : Encodes UInt64.ofNat := by
  intro n h
  change n%18446744073709551616=n
  exact modSmall h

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

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section
/-! Erdős 878(iii), the all-endpoints question. Barreto's endpoint is 210.
The maximal prime-power sum through that endpoint is 383. The admissible
pairwise coprime integers 125, 128 and 189 have sum 442. -/
namespace PrimePowerMaxima

noncomputable def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p-2)).all (fun d => p % (d+2) != 0)

private noncomputable def powerLoop (p n : Nat) : Nat → Nat → Nat
  | 0, v => v
  | fuel+1, v => if v*p ≤ n then powerLoop p n fuel (v*p) else v

noncomputable def f (n : Nat) : Nat :=
  (((List.range (n+1)).filter (fun p => decide (p ≥ 2) && n%p == 0 && isPrime p)).map
    (fun p => powerLoop p n n 1)).sum

noncomputable def maximumTo (u : Nat → Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).map u).foldl max 0

abbrev candidate (n : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ s.Pairwise (fun a b => Nat.gcd a b = 1) ∧
    s.all (fun a => decide (2 ≤ a ∧ a ≤ n) &&
      (List.range (a+1)).all (fun p => !(isPrime p && a%p == 0) || n%p == 0)) = true

end PrimePowerMaxima
end
namespace Frobenius
open CoinArithmetic

theorem incompatible_claims {a b d : Nat} (coprime : Nat.gcd a b=1)
    (prime : 2≤d) (first : a%d=0) (second : b%d=0) : False := by
  have pos : 0<d := Nat.le_trans (show 1≤2 from Nat.le_succ 1) prime
  have da := qr a d pos
  have db := qr b d pos
  rw [first] at da
  rw [second] at db
  let i := quotient a d
  let j := quotient b d
  change d*i=a at da
  change d*j=b at db
  obtain ⟨u,v,bez⟩ := bezout a b
  rw [coprime,←da,←db] at bez
  have one : d∣1 := by
    refine natWitness pos (t:=(i:Int)*u+(j:Int)*v) ?_
    rw [bez]
    change ((d:Int)*(i:Int))*u+((d:Int)*(j:Int))*v=_
    exact CoinArithmetic.ring_eq [(d:Int),(i:Int),(j:Int),u,v] rfl
  obtain ⟨k,eq⟩ := one
  cases k with
  | zero => exact Nat.noConfusion eq
  | succ k =>
    have large : 2 ≤ d*(k+1) :=
      Nat.le_trans prime (by rw [Nat.mul_succ];exact Nat.le_add_left _ _)
    rw [←eq] at large
    exact (by decide : ¬2≤1) large

end Frobenius

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

abbrev Ticket := Nat × Nat

def credit (a : Nat) (t : Ticket) : Nat :=
  if t.1<2 then 0 else if a%t.1<1 then t.2 else 0

def quote (a : Nat) : List Ticket → Nat
  | [] => 0
  | p::ps => credit a p + quote a ps

def fund : List Ticket → Nat
  | [] => 0
  | p::ps => p.2+fund ps

def deposits (t : Ticket) : List Nat → Nat
  | [] => 0
  | a::xs => credit a t + deposits t xs

def ledger (prices : List Ticket) : List Nat → Nat
  | [] => 0
  | a::xs => quote a prices + ledger prices xs

theorem credit_cap (a : Nat) (t : Ticket) : credit a t≤t.2 := by
  unfold credit
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  exact Nat.zero_le _

theorem credit_support {a : Nat} {t : Ticket} (yes : credit a t≠0) :
    2≤t.1 ∧ a%t.1=0 := by
  unfold credit at yes
  by_cases small : t.1<2
  · rw [iteTrue small] at yes
    exact (yes rfl).elim
  rw [iteFalse small] at yes
  refine ⟨Nat.le_of_not_lt small,?_⟩
  by_cases rem : a%t.1<1
  · exact Nat.le_antisymm (Nat.le_of_lt_succ rem) (Nat.zero_le _)
  rw [iteFalse rem] at yes
  exact (yes rfl).elim

theorem independent_tickets {a b : Nat} {t : Ticket}
    (free : Nat.gcd a b=1) (yes : credit a t≠0) : credit b t=0 := by
  by_cases eq : credit b t=0
  · exact eq
  have p := credit_support yes
  exact (Frobenius.incompatible_claims free p.1 p.2 (credit_support eq).2).elim

theorem idle_list (t : Ticket) (xs : List Nat) (idle : ∀ a, a∈xs → credit a t=0) :
    deposits t xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [deposits,idle a (.head _),Nat.zero_add]
    exact ih (fun x mem => idle x (.tail _ mem))

theorem ticket_once (t : Ticket) (xs : List Nat)
    (free : xs.Pairwise (fun a b => Nat.gcd a b=1)) :
    deposits t xs≤t.2 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨across,rest⟩ := List.pairwise_cons.mp free
    rw [deposits]
    by_cases zero : credit a t=0
    · rw [zero,Nat.zero_add]
      exact ih rest
    have tail := idle_list t xs (fun x mem => independent_tickets (across x mem) zero)
    rw [tail,Nat.add_zero]
    exact credit_cap _ _

theorem ledger_cons (t : Ticket) (prices : List Ticket) (xs : List Nat) :
    ledger (t::prices) xs=deposits t xs+ledger prices xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [ledger,ih,quote,deposits,ledger,Nat.add_assoc,Nat.add_assoc]
    rw [←Nat.add_assoc (quote a prices),Nat.add_comm (quote a prices),Nat.add_assoc]

theorem ledger_cap (prices : List Ticket) (xs : List Nat)
    (free : xs.Pairwise (fun a b => Nat.gcd a b=1)) :
    ledger prices xs≤fund prices := by
  induction prices with
  | nil =>
    have zero : ∀ xs : List Nat, ledger [] xs=0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons a ys ih => rw [ledger,ih];rfl
    exact Nat.le_of_eq (zero xs)
  | cons p ps ih =>
    rw [ledger_cons,fund]
    exact Nat.add_le_add (ticket_once p xs free) ih

theorem covered_total (prices : List Ticket) (xs : List Nat)
    (covered : ∀ a, a∈xs → a≤quote a prices) : xs.sum≤ledger prices xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [List.sum_cons,ledger]
    exact Nat.add_le_add (covered _ (.head _)) (ih (fun x mem => covered x (.tail _ mem)))

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def accepted (n a : Nat) : Bool :=
  decide (2≤a ∧ a≤n) &&
    (List.range (a+1)).all (fun p => !(isPrime p && a%p==0) || n%p==0)

def ValidPrice (n : Nat) (prices : List Ticket) : Prop :=
  ∀ a : Nat, accepted n a=true → a≤quote a prices

theorem bit_both {p q : Bool} (ok : (p && q)=true) : p=true ∧ q=true := by
  cases p <;> cases q <;> first | exact ⟨rfl,rfl⟩ | exact (Bool.noConfusion ok)

theorem members_pass {l : List Nat} {test : Nat → Bool} {a : Nat}
    (pass : l.all test=true) (mem : a∈l) : test a=true := by
  induction l with
  | nil => nomatch mem
  | cons x xs ih =>
    change (test x && xs.all test)=true at pass
    cases mem with
    | head => exact (bit_both pass).1
    | tail _ mem => exact ih (bit_both pass).2 mem

theorem inside_range {a n : Nat} (small : a<n) : a∈List.range n := by
  have front : ∀ i, a<i → ∀ t, a∈List.range.loop i t := by
    intro i
    induction i with
    | zero => intro h; exact (Nat.not_lt_zero _ h).elim
    | succ i ih =>
      intro h t
      have append : ∀ j (xs : List Nat), a∈xs → a∈List.range.loop j xs := by
        intro j
        induction j with
        | zero => exact fun _ mem => mem
        | succ j inner => exact fun _ mem => inner _ (.tail j mem)
      change a∈List.range.loop i (i::t)
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl eq => subst i; exact append _ _ (.head _)
      | inr lt => exact ih lt _
  exact front n small []

theorem member_allowed {n a : Nat} {xs : List Nat} (pass : candidate n xs)
    (mem : a∈xs) : accepted n a=true :=
  members_pass pass.2.2 mem

theorem allowed_range {n a : Nat} (ok : accepted n a=true) : 2≤a ∧ a≤n :=
  of_decide_eq_true (bit_both ok).1

def rulesOut (n a p : Nat) : Bool :=
  decide (p≤a) && isPrime p && a%p==0 && !(n%p==0)

theorem failed_prime {n a p : Nat} (bad : rulesOut n a p=true) :
    accepted n a ≠ true := by
  intro allowed
  obtain ⟨ok,refutes⟩ := bit_both bad
  obtain ⟨first,factor⟩ := bit_both ok
  obtain ⟨bound,prime⟩ := bit_both first
  have seen := members_pass (bit_both allowed).2
    (inside_range (Nat.lt_succ_of_le (of_decide_eq_true bound)))
  change (!(isPrime p && a%p==0) || n%p==0)=true at seen
  have neg : ∀ b : Bool, (!b)=true → b=false := by
    intro b
    cases b
    · exact fun _ => rfl
    exact fun h => Bool.noConfusion h
  have no := neg _ refutes
  rw [prime,factor,no] at seen
  exact Bool.noConfusion seen

theorem menu_bound {n : Nat} {ps : List Ticket} (valid : ValidPrice n ps)
    (xs : List Nat) (ok : candidate n xs) : xs.sum≤fund ps :=
  Nat.le_trans (covered_total ps xs (fun a mem => valid a (member_allowed ok mem)))
    (ledger_cap ps xs ok.2.1)

theorem fold_more (v : Nat) (xs : List Nat) : v≤xs.foldl max v := by
  induction xs generalizing v with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    refine Nat.le_trans ?_ (ih (max v x))
    rw [Nat.max_def]
    split
    · assumption
    exact Nat.le_refl _

theorem fold_entry {i : Nat} (g : Nat → Nat) (v : Nat) {xs : List Nat}
    (exists_i : i∈xs) : g i≤(xs.map g).foldl max v := by
  induction xs generalizing v with
  | nil => nomatch exists_i
  | cons a xs ih =>
    cases exists_i with
    | head =>
      refine Nat.le_trans ?_ (fold_more (max v (g i)) (xs.map g))
      rw [Nat.max_def]
      split
      · exact Nat.le_refl _
      exact Nat.le_of_lt (Nat.lt_of_not_ge (by assumption))
    | tail _ m => exact ih (max v (g a)) m

theorem f_in_bound {i x : Nat} (inside : i≤x) : f i≤maximumTo f x :=
  fold_entry f 0 (inside_range (Nat.lt_succ_of_le inside))

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def obstruction (n a : Nat) : List Nat → Bool
  | [] => false
  | p::ps => rulesOut n a p || obstruction n a ps

theorem excluded {n a : Nat} {ps : List Nat} (seen : obstruction n a ps=true) :
    accepted n a≠true := by
  induction ps with
  | nil => exact Bool.noConfusion seen
  | cons p ps ih =>
    rw [obstruction] at seen
    by_cases h : rulesOut n a p=true
    · exact failed_prime h
    have low : ∀ b : Bool, b≠true → b=false := by
      intro b
      cases b
      · exact fun _ => rfl
      exact fun imp => (imp rfl).elim
    rw [low _ h] at seen
    exact ih seen

def testUnit (n : Nat) (prices : List Ticket) (a : Nat) (hint : List Nat) : Bool :=
  if a≤quote a prices then true else obstruction n a hint

theorem covered_by_ticket {n a : Nat} {prices : List Ticket} {hint : List Nat}
    (seen : testUnit n prices a hint=true)
    (allowed : accepted n a=true) : a≤quote a prices := by
  unfold testUnit at seen
  by_cases covered : a≤quote a prices
  · exact covered
  rw [iteFalse covered] at seen
  exact (excluded seen allowed).elim

def inspectMenu (n : Nat) (prices : List Ticket) : Nat → List (List Nat) → Bool
  | i,[] => decide (n<i)
  | i,h::hs => if n<i then true else testUnit n prices i h && inspectMenu n prices (i+1) hs

theorem inspected {n : Nat} {prices : List Ticket} {hints : List (List Nat)}
    {i a : Nat} (check : inspectMenu n prices i hints=true)
    (lower : i≤a) (allowed : accepted n a=true) : a≤quote a prices := by
  have within := (allowed_range allowed).2
  have bound : i≤n := Nat.le_trans lower within
  induction hints generalizing i with
  | nil => exact (Nat.not_lt_of_le bound (of_decide_eq_true check)).elim
  | cons h hs ih =>
    rw [inspectMenu,iteFalse (Nat.not_lt_of_le bound)] at check
    cases Nat.eq_or_lt_of_le lower with
    | inl eq =>
      subst i
      exact covered_by_ticket (bit_both check).1 allowed
    | inr lt => exact ih (bit_both check).2 lt (Nat.le_trans lt within)

theorem validated_menu {n : Nat} {prices : List Ticket} {hints : List (List Nat)}
    (check : inspectMenu n prices 2 hints=true) : ValidPrice n prices :=
  fun _ ok => inspected check (allowed_range ok).1 ok

abbrev Panel := Nat × List Ticket

def verifies (hints : List (List Nat)) (n : Nat) (r : Panel) : Bool :=
  decide (r.1≤n) && decide (fund r.2≤f r.1) && inspectMenu n r.2 2 hints

def page (stop : Nat) (hints : List (List Nat)) : Nat → List Panel → Bool
  | i,[] => decide (stop≤i)
  | i,h::hs => verifies hints i h && page stop hints (i+1) hs

theorem page_lookup {start n stop : Nat} {hints : List (List Nat)} {rows : List Panel}
    (full : page stop hints start rows=true) (below : n<stop) (above : start≤n) :
    ∃ r : Panel, verifies hints n r=true := by
  induction rows generalizing start with
  | nil =>
    have reached : stop≤start := of_decide_eq_true full
    exact (Nat.not_lt_of_le (Nat.le_trans reached above) below).elim
  | cons r rs ih =>
    rw [page] at full
    cases Nat.eq_or_lt_of_le above with
    | inl eq => subst n;exact ⟨r,(bit_both full).1⟩
    | inr lt => exact ih (bit_both full).2 lt

theorem verified_price {n : Nat} {hints : List (List Nat)} {r : Panel}
    (ok : verifies hints n r=true) :
    r.1≤n ∧ fund r.2≤f r.1 ∧ ValidPrice n r.2 :=
  ⟨of_decide_eq_true (bit_both (bit_both ok).1).1,
   of_decide_eq_true (bit_both (bit_both ok).1).2,
   validated_menu (bit_both ok).2⟩

theorem page_bound {start n stop : Nat} {hints : List (List Nat)} {rows : List Panel}
    (full : page stop hints start rows=true)
    (above : start≤n) (below : n<stop) (x : Nat) (le : n≤x)
    (xs : List Nat) (ok : candidate n xs) : xs.sum≤maximumTo f x := by
  obtain ⟨r,test⟩ := page_lookup full below above
  obtain ⟨inside,bill,valid⟩ := verified_price test
  exact Nat.le_trans (menu_bound valid xs ok)
    (Nat.le_trans bill (f_in_bound (Nat.le_trans inside le)))

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def witnesses : List (List Nat) := [
  [2],
  [3],
  [2],
  [5],
  [2,3],
  [7],
  [2],
  [3],
  [2,5],
  [11],
  [2,3],
  [13],
  [2,7],
  [3,5],
  [2],
  [17],
  [2,3],
  [19],
  [2,5],
  [3,7],
  [2,11],
  [23],
  [2,3],
  [5],
  [2,13],
  [3],
  [2,7],
  [29],
  [2,3,5],
  [31],
  [2],
  [3,11],
  [2,17],
  [5,7],
  [2,3],
  [37],
  [2,19],
  [3,13],
  [2,5],
  [41],
  [2,3,7],
  [43],
  [2,11],
  [3,5],
  [2,23],
  [47],
  [2,3],
  [7],
  [2,5],
  [3,17],
  [2,13],
  [53],
  [2,3],
  [5,11],
  [2,7],
  [3,19],
  [2,29],
  [59],
  [2,3,5],
  [61],
  [2,31],
  [3,7],
  [2],
  [5,13],
  [2,3,11],
  [67],
  [2,17],
  [3,23],
  [2,5,7],
  [71],
  [2,3],
  [73],
  [2,37],
  [3,5],
  [2,19],
  [7,11],
  [2,3,13],
  [79],
  [2,5],
  [3],
  [2,41],
  [83],
  [2,3,7],
  [5,17],
  [2,43],
  [3,29],
  [2,11],
  [89],
  [2,3,5],
  [7,13],
  [2,23],
  [3,31],
  [2,47],
  [5,19],
  [2,3],
  [97],
  [2,7],
  [3,11],
  [2,5],
  [101],
  [2,3,17],
  [103],
  [2,13],
  [3,5,7],
  [2,53],
  [107],
  [2,3],
  [109],
  [2,5,11],
  [3,37],
  [2,7],
  [113],
  [2,3,19],
  [5,23],
  [2,29],
  [3,13],
  [2,59],
  [7,17],
  [2,3,5],
  [11],
  [2,61],
  [3,41],
  [2,31],
  [5],
  [2,3,7],
  [127],
  [2],
  [3,43],
  [2,5,13],
  [131],
  [2,3,11],
  [7,19],
  [2,67],
  [3,5],
  [2,17],
  [137],
  [2,3,23],
  [139],
  [2,5,7],
  [3,47],
  [2,71],
  [11,13],
  [2,3],
  [5,29],
  [2,73],
  [3,7],
  [2,37],
  [149],
  [2,3,5],
  [151],
  [2,19],
  [3,17],
  [2,7,11],
  [5,31],
  [2,3,13],
  [157],
  [2,79],
  [3,53],
  [2,5],
  [7,23],
  [2,3],
  [163],
  [2,41],
  [3,5,11],
  [2,83],
  [167],
  [2,3,7],
  [13],
  [2,5,17],
  [3,19],
  [2,43],
  [173],
  [2,3,29],
  [5,7],
  [2,11],
  [3,59],
  [2,89],
  [179],
  [2,3,5],
  [181],
  [2,7,13],
  [3,61],
  [2,23],
  [5,37],
  [2,3,31],
  [11,17],
  [2,47],
  [3,7],
  [2,5,19],
  [191],
  [2,3],
  [193],
  [2,97],
  [3,5,13],
  [2,7],
  [197],
  [2,3,11],
  [199],
  [2,5],
  [3,67],
  [2,101],
  [7,29],
  [2,3,17],
  [5,41],
  [2,103],
  [3,23],
  [2,13],
  [11,19],
  [2,3,5,7]]

def before : List Panel := [
  (0,[]),
  (0,[]),
  (2,[(2,2)]),
  (3,[(3,3)]),
  (4,[(2,4)]),
  (5,[(5,5)]),
  (6,[(2,4),(3,3)]),
  (6,[(7,7)]),
  (8,[(2,8)]),
  (9,[(3,9)]),
  (10,[(2,8),(5,5)]),
  (10,[(11,11)]),
  (12,[(2,8),(3,9)]),
  (12,[(13,13)]),
  (12,[(2,8),(7,7)]),
  (12,[(3,9),(5,6)]),
  (12,[(2,16)]),
  (12,[(17,17)]),
  (18,[(2,16),(3,9)]),
  (18,[(19,19)]),
  (18,[(2,16),(5,5)]),
  (18,[(3,9),(7,12)]),
  (22,[(2,16),(11,11)]),
  (22,[(23,23)]),
  (22,[(2,16),(3,9)]),
  (22,[(5,25)]),
  (26,[(2,16),(13,13)]),
  (26,[(3,27)]),
  (26,[(2,16),(7,12)]),
  (26,[(29,29)]),
  (30,[(2,16),(3,27),(5,25)]),
  (30,[(31,31)]),
  (30,[(2,32)]),
  (30,[(3,27),(11,11)]),
  (30,[(2,32),(17,17)]),
  (30,[(5,25),(7,10)]),
  (30,[(2,32),(3,27)]),
  (30,[(37,37)]),
  (30,[(2,32),(19,19)]),
  (30,[(3,27),(13,13)]),
  (30,[(2,32),(5,25)]),
  (30,[(41,41)]),
  (30,[(2,32),(3,27),(7,7)]),
  (30,[(43,43)]),
  (30,[(2,32),(11,12)]),
  (30,[(3,27),(5,25)]),
  (30,[(2,32),(23,23)]),
  (30,[(47,47)]),
  (30,[(2,32),(3,27)]),
  (30,[(7,49)]),
  (30,[(2,32),(5,25)]),
  (30,[(3,27),(17,24)]),
  (30,[(2,32),(13,20)]),
  (30,[(53,53)]),
  (30,[(2,32),(3,27)]),
  (30,[(5,25),(11,30)]),
  (56,[(2,32),(7,49)]),
  (56,[(3,27),(19,30)]),
  (56,[(2,32),(29,29)]),
  (56,[(59,59)]),
  (60,[(2,32),(3,27),(5,25)]),
  (60,[(61,61)]),
  (60,[(2,32),(31,31)]),
  (60,[(3,27),(7,49)]),
  (60,[(2,64)]),
  (60,[(5,25),(13,40)]),
  (66,[(2,64),(3,27),(11,11)]),
  (66,[(67,67)]),
  (66,[(2,64),(17,17)]),
  (66,[(3,27),(23,42)]),
  (70,[(2,64),(5,25),(7,49)]),
  (70,[(71,71)]),
  (70,[(2,64),(3,27)]),
  (70,[(73,73)]),
  (70,[(2,64),(37,37)]),
  (70,[(3,27),(5,48)]),
  (70,[(2,64),(19,19)]),
  (70,[(7,49),(11,28)]),
  (70,[(2,64),(3,27),(13,13)]),
  (70,[(79,79)]),
  (70,[(2,64),(5,25)]),
  (70,[(3,81)]),
  (70,[(2,64),(41,41)]),
  (70,[(83,83)]),
  (84,[(2,64),(3,81),(7,49)]),
  (84,[(5,25),(17,60)]),
  (84,[(2,64),(43,43)]),
  (84,[(3,81),(29,29)]),
  (84,[(2,64),(11,24)]),
  (84,[(89,89)]),
  (84,[(2,64),(3,81),(5,25)]),
  (84,[(7,49),(13,42)]),
  (84,[(2,64),(23,28)]),
  (84,[(3,81),(31,31)]),
  (84,[(2,64),(47,47)]),
  (84,[(5,25),(19,70)]),
  (84,[(2,64),(3,81)]),
  (84,[(97,97)]),
  (84,[(2,64),(7,49)]),
  (84,[(3,81),(11,18)]),
  (84,[(2,64),(5,36)]),
  (84,[(101,101)]),
  (84,[(2,64),(3,81),(17,17)]),
  (84,[(103,103)]),
  (84,[(2,64),(13,40)]),
  (84,[(3,81),(5,25),(7,49)]),
  (84,[(2,64),(53,53)]),
  (84,[(107,107)]),
  (84,[(2,64),(3,81)]),
  (84,[(109,109)]),
  (84,[(2,64),(5,36),(11,24)]),
  (84,[(3,81),(37,37)]),
  (84,[(2,64),(7,49)]),
  (84,[(113,113)]),
  (84,[(2,64),(3,81),(19,19)]),
  (84,[(5,25),(23,90)]),
  (84,[(2,64),(29,52)]),
  (84,[(3,81),(13,36)]),
  (84,[(2,64),(59,59)]),
  (84,[(7,49),(17,70)]),
  (84,[(2,64),(3,81),(5,36)]),
  (84,[(11,121)]),
  (84,[(2,64),(61,61)]),
  (84,[(3,81),(41,42)]),
  (84,[(2,64),(31,60)]),
  (84,[(5,125)]),
  (84,[(2,64),(3,81),(7,49)]),
  (84,[(127,127)]),
  (84,[(2,128)]),
  (84,[(3,81),(43,48)]),
  (130,[(2,128),(5,125),(13,13)]),
  (130,[(131,131)]),
  (132,[(2,128),(3,81),(11,121)]),
  (132,[(7,49),(19,84)]),
  (132,[(2,128),(67,67)]),
  (132,[(3,81),(5,125)]),
  (132,[(2,128),(17,17)]),
  (132,[(137,137)]),
  (132,[(2,128),(3,81),(23,23)]),
  (132,[(139,139)]),
  (132,[(2,128),(5,125),(7,49)]),
  (132,[(3,81),(47,60)]),
  (132,[(2,128),(71,71)]),
  (132,[(11,121),(13,22)]),
  (132,[(2,128),(3,81)]),
  (132,[(5,125),(29,29)]),
  (132,[(2,128),(73,73)]),
  (132,[(3,81),(7,66)]),
  (132,[(2,128),(37,37)]),
  (132,[(149,149)]),
  (150,[(2,128),(3,81),(5,125)]),
  (150,[(151,151)]),
  (150,[(2,128),(19,24)]),
  (150,[(3,81),(17,72)]),
  (150,[(2,128),(7,49),(11,121)]),
  (150,[(5,125),(31,31)]),
  (150,[(2,128),(3,81),(13,36)]),
  (150,[(157,157)]),
  (150,[(2,128),(79,79)]),
  (150,[(3,81),(53,78)]),
  (150,[(2,128),(5,125)]),
  (150,[(7,49),(23,112)]),
  (150,[(2,128),(3,81)]),
  (150,[(163,163)]),
  (150,[(2,128),(41,41)]),
  (150,[(3,81),(5,125),(11,121)]),
  (150,[(2,128),(83,83)]),
  (150,[(167,167)]),
  (150,[(2,128),(3,81),(7,66)]),
  (150,[(13,169)]),
  (150,[(2,128),(5,125),(17,17)]),
  (150,[(3,81),(19,90)]),
  (150,[(2,128),(43,44)]),
  (150,[(173,173)]),
  (150,[(2,128),(3,81),(29,29)]),
  (150,[(5,125),(7,50)]),
  (150,[(2,128),(11,121)]),
  (150,[(3,81),(59,96)]),
  (150,[(2,128),(89,89)]),
  (150,[(179,179)]),
  (150,[(2,128),(3,81),(5,125)]),
  (150,[(181,181)]),
  (182,[(2,128),(7,49),(13,169)]),
  (182,[(3,81),(61,102)]),
  (182,[(2,128),(23,56)]),
  (182,[(5,125),(37,60)]),
  (182,[(2,128),(3,81),(31,31)]),
  (182,[(11,121),(17,66)]),
  (182,[(2,128),(47,60)]),
  (182,[(3,81),(7,108)]),
  (182,[(2,128),(5,125),(19,24)]),
  (182,[(191,191)]),
  (182,[(2,128),(3,81)]),
  (182,[(193,193)]),
  (182,[(2,128),(97,97)]),
  (195,[(3,81),(5,125),(13,169)]),
  (195,[(2,128),(7,68)]),
  (195,[(197,197)]),
  (195,[(2,128),(3,81),(11,121)]),
  (195,[(199,199)]),
  (195,[(2,128),(5,125)]),
  (195,[(3,81),(67,120)]),
  (195,[(2,128),(101,101)]),
  (195,[(7,49),(29,154)]),
  (195,[(2,128),(3,81),(17,72)]),
  (195,[(5,125),(41,80)]),
  (195,[(2,128),(103,103)]),
  (195,[(3,81),(23,126)]),
  (195,[(2,128),(13,169)]),
  (195,[(11,121),(19,88)])]

def exceptional : List Ticket := [(2,128),(3,81),(5,125),(7,108)]

theorem price_at_endpoint : inspectMenu 210 exceptional 2 witnesses=true := by decide +kernel

theorem validated : ValidPrice 210 exceptional := validated_menu price_at_endpoint

theorem multiplier : fund exceptional=442 := rfl

theorem earlier_prices : page 210 witnesses 0 before=true := by decide +kernel

theorem before_bound (n : Nat) (low : n<210) (x : Nat) (le : n≤x)
    (xs : List Nat) (ok : candidate n xs) : xs.sum≤maximumTo f x :=
  page_bound earlier_prices (Nat.zero_le _) low x le xs ok

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def UniversalAt (x : Nat) : Prop :=
  ∀ n ≤ x, ∀ xs : List Nat, candidate n xs → xs.sum ≤ maximumTo f x

def horizon : List Nat := [125,128,189]
def minimalDose : List Nat := [81,128,175]
def pair : List Nat := [189,200]
def pure : List Ticket := [(2,128),(3,81),(5,125),(7,49)]

theorem global_210 : maximumTo f 210=383 := by decide +kernel

theorem horizon_pass : candidate 210 horizon := by decide +kernel

theorem minimal_pass : candidate 210 minimalDose := by decide +kernel

theorem pair_pass : candidate 210 pair := by decide +kernel

theorem horizon_sum : horizon.sum=442 := rfl
theorem minimal_sum : minimalDose.sum=384 := rfl
theorem pair_sum : pair.sum=389 := rfl

theorem exact_threshold {n : Nat} (small : n≤210)
    (xs : List Nat) (ok : candidate n xs) : xs.sum≤442 := by
  cases Nat.eq_or_lt_of_le small with
  | inl eq =>
    subst n
    exact Nat.le_trans (menu_bound validated xs ok) (Nat.le_of_eq multiplier)
  | inr low =>
    have early := before_bound _ low 210 small xs ok
    rw [global_210] at early
    exact Nat.le_trans early (by decide)

theorem candidate_supremum (k : Nat) :
    (∃ n ≤ 210, ∃ xs : List Nat, candidate n xs ∧ k≤xs.sum) ↔ k≤442 := by
  constructor
  · rintro ⟨n,lim,xs,ok,hit⟩
    exact Nat.le_trans hit (exact_threshold lim xs ok)
  exact fun h => ⟨210,Nat.le_refl _,horizon,horizon_pass,h⟩

theorem budget_minimum (ps : List Ticket) (valid : ValidPrice 210 ps) :
    442≤fund ps := menu_bound valid horizon horizon_pass

theorem fixed_optimum : ValidPrice 210 exceptional ∧
    fund exceptional=horizon.sum ∧
    (∀ ps : List Ticket, ValidPrice 210 ps → fund exceptional≤fund ps) :=
  ⟨validated,rfl,budget_minimum⟩

theorem missing_budget : fund pure=383 ∧ quote 189 pure=130 ∧ ¬ ValidPrice 210 pure := by
  refine ⟨rfl,rfl,?_⟩
  intro valid
  exact (by decide +kernel : ¬442≤fund pure) (budget_minimum pure valid)

theorem first_obstruction : ¬UniversalAt 210 := by
  intro valid
  have contra := valid 210 (Nat.le_refl _) horizon horizon_pass
  rw [global_210,horizon_sum] at contra
  exact (by decide : ¬442≤383) contra

theorem earliest (x : Nat) (small : x≤210) : UniversalAt x ↔ x<210 := by
  constructor
  · intro test
    cases Nat.eq_or_lt_of_le small with
    | inl eq => subst x;exact (first_obstruction test).elim
    | inr lt => exact lt
  exact fun lt n le => before_bound n (Nat.lt_of_le_of_lt le lt) x le

theorem original_claim : ¬ ∀ x : Nat, ∀ n ≤ x, ∀ s : List Nat,
    candidate n s → s.sum ≤ maximumTo f x :=
  fun universal => first_obstruction (universal 210)

theorem source_required {n : Nat} {xs : List Nat} (le : n≤210)
    (ok : candidate n xs) (above : maximumTo f 210<xs.sum) : n=210 := by
  cases Nat.eq_or_lt_of_le le with
  | inl eq => exact eq
  | inr lt => exact (Nat.not_lt_of_le (before_bound n lt 210 le xs ok) above).elim

theorem at_least_two {n : Nat} {xs : List Nat} (le : n≤210)
    (ok : candidate n xs) (above : maximumTo f 210<xs.sum) : 2≤xs.length := by
  rw [global_210] at above
  cases xs with
  | nil => exact (Nat.not_lt_zero _ above).elim
  | cons a xs =>
    have bound : a≤210 := Nat.le_trans (allowed_range (member_allowed ok (.head _))).2 le
    cases xs with
    | nil =>
      change 383<a at above
      exact (Nat.not_lt_of_le (Nat.le_trans bound (by decide : 210≤383)) above).elim
    | cons b ys => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

variable {R : Type} [Tally R] [Scale R]

def debitStep (s d c u : R) : R×R := move s d (pulse s d c u)

def statement (c : R) : List R → R → R → R×R
  | [],s,d => (s,d)
  | u::us,s,d =>
    let z := debitStep s d c u
    statement c us z.1 z.2

def net (c : R) : List R → R → R → R
  | [],_,_ => Tally.zero
  | u::us,s,d =>
    let z := debitStep s d c u
    Tally.add (pulse s d c u) (net c us z.1 z.2)

def clock (s d : R) (units caps : Nat→R) : Nat → R×R
  | 0 => (s,d)
  | t+1 =>
    let z := clock s d units caps t
    debitStep z.1 z.2 (caps t) (units t)

def stamp (units : Nat→R) : Nat → List R
  | 0 => []
  | t+1 => stamp units t ++ [units t]

theorem next_preserves (s d c u : R) : Tally.add (debitStep s d c u).1 (debitStep s d c u).2=Tally.add s d :=
  balance_of_backing _ _ _ (backed s d c u)

theorem each_instant (s d : R) (units caps : Nat→R) (t : Nat) :
    Tally.add (clock s d units caps t).1 (clock s d units caps t).2=Tally.add s d := by
  induction t with
  | zero => rfl
  | succ t ih => exact (next_preserves _ _ (caps t) (units t)).trans ih

theorem close_book (c : R) (xs : List R) (s d : R) :
    Tally.add (statement c xs s d).1 (statement c xs s d).2=Tally.add s d := by
  induction xs generalizing s d with
  | nil => rfl
  | cons u us ih => exact (ih _ _).trans (next_preserves s d c u)

theorem reconcile (c : R) (xs : List R) (s d : R) :
    Tally.add (statement c xs s d).1 (net c xs s d)=s ∧
    Tally.add d (net c xs s d)=(statement c xs s d).2 := by
  induction xs generalizing s d with
  | nil =>
    have zero : ∀ a : R, Tally.add a Tally.zero=a :=
      fun x => (Tally.comm _ _).trans (Tally.zero_add x)
    exact ⟨zero s,zero d⟩
  | cons u us ih =>
    obtain ⟨left,right⟩ := ih (debitStep s d c u).1 (debitStep s d c u).2
    rw [statement,net]
    constructor
    · rw [Tally.comm (pulse _ _ _ _),←Tally.assoc,left]
      exact Scale.restore _ _ (backed s d c u)
    rw [←Tally.assoc]
    exact right

omit [Scale R] in
theorem recover_stock {z w : R×R} {s d i j p : R}
    (zs : Tally.add z.1 p=s) (zd : Tally.add d p=z.2)
    (wi : Tally.add w.1 p=i) (wj : Tally.add j p=w.2)
    (closing : z=w) : s=i ∧ d=j := by
  rw [←zs,←wi,closing]
  exact ⟨rfl,Tally.cancel _ _ p (zd.trans ((congrArg Prod.snd closing).trans wj.symm))⟩

theorem reverse_book {c b s d i j : R} {xs ys : List R}
    (closing : statement c xs s d=statement b ys i j)
    (paid : net c xs s d=net b ys i j) : s=i ∧ d=j := by
  obtain ⟨a,e⟩ := reconcile c xs s d
  rw [paid] at a e
  exact recover_stock a e (reconcile b ys i j).1 (reconcile b ys i j).2 closing

theorem split_book (c : R) (xs ys : List R) (s d : R) :
    statement c (xs++ys) s d =
      statement c ys (statement c xs s d).1 (statement c xs s d).2 := by
  induction xs generalizing s d with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem time_from_book (c s d : R) (units : Nat→R) (t : Nat) :
    statement c (stamp units t) s d=clock s d units (fun _=>c) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stamp,split_book,ih];rfl

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem attenuate {s d c m p : Nat} (ok : Fits s d c p) (le : m≤p) : Fits s d c m :=
  ⟨Nat.le_trans le ok.1,Nat.le_trans le ok.2⟩

theorem charges_fit (xs : List Nat) (s d c : Nat) :
    Fits s d c (net c xs s d) := by
  induction xs generalizing s d with
  | nil => exact zero_dose _ _ _
  | cons a xs ih =>
    exact add_dose (supply s d c a) (ih _ _)

theorem charges_law (xs : List Nat) (s d c : Nat) :
    Law s d c (net c xs s d) :=
  (law_iff _ _ _ _).mpr (charges_fit xs s d c)

theorem charges_cap (xs : List Nat) (s d c : Nat) : net c xs s d≤xs.sum := by
  induction xs generalizing s d with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [List.sum_cons]
    have small : pulse s d c a≤a :=
      (dose_or_zero s d c a).elim (fun h => Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)) Nat.le_of_eq
    exact Nat.add_le_add small (ih _ _)

theorem charges_paid {xs : List Nat} {s d c : Nat}
    (room : Fits s d c xs.sum) : net c xs s d=xs.sum := by
  induction xs generalizing s d with
  | nil => rfl
  | cons a xs ih =>
    rw [List.sum_cons] at room
    have split := split_dose room
    change pulse s d c a+net c xs (s-pulse s d c a) (d+pulse s d c a)=(a::xs).sum
    rw [on_request split.1,ih split.2,List.sum_cons]

theorem paid_in_full (xs : List Nat) (s d c : Nat) :
    net c xs s d=xs.sum ↔ Fits s d c xs.sum := by
  refine ⟨?_,fun room => charges_paid room⟩
  intro eq
  have within := charges_fit xs s d c
  rw [eq] at within
  exact within

theorem full_law (xs : List Nat) (s d c : Nat) :
    net c xs s d=xs.sum ↔ Law s d c xs.sum :=
  (paid_in_full xs s d c).trans (law_iff _ _ _ _).symm

theorem accounting (xs : List Nat) (s d c : Nat) :
    statement c xs s d=(s-net c xs s d,d+net c xs s d) := by
  obtain ⟨l,r⟩ := reconcile c xs s d
  change (statement c xs s d).1 + net c xs s d=s at l
  exact Prod.ext ((subTail _ _).symm.trans (congrArg (fun x => x-net c xs s d) l)) r.symm

theorem over_statement {d c : Nat} (over : c<d) (xs : List Nat) (s : Nat) :
    statement c xs s d=(s,d) ∧ net c xs s d=0 := by
  have b := (charges_fit xs s d c).2
  rw [sub_empty (Nat.le_of_lt over)] at b
  have z := Nat.le_antisymm b (Nat.zero_le _)
  exact ⟨by rw [accounting,z];rfl,z⟩

theorem tally_of_shift (xs : List Nat) (s d c : Nat) :
    (statement c xs s d).2-d=net c xs s d := by
  rw [accounting]
  exact (congrArg (fun x => x-d) (Nat.add_comm _ _)).trans (subTail _ _)

theorem value_bounded {n : Nat} {ps : List Ticket} (valid : ValidPrice n ps)
    (xs : List Nat) (ok : candidate n xs) (s d c : Nat) :
    net c xs s d≤fund ps :=
  Nat.le_trans (charges_cap xs s d c) (menu_bound valid xs ok)

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem charge_gap {n : Nat} {ps : List Ticket} (valid : ValidPrice n ps)
    {xs : List Nat} (ok : candidate n xs) {a : Nat} (present : a∈xs) :
    quote a ps + xs.sum ≤ ledger ps xs + a := by
  have work : ∀ ys : List Nat, (∀ y, y∈ys → y≤quote y ps) → a∈ys →
      quote a ps + ys.sum ≤ ledger ps ys + a := by
    intro ys
    induction ys with
    | nil => exact fun _ h => nomatch h
    | cons b ys ih =>
      intro cover mem
      have tail : ∀ y, y∈ys → y≤quote y ps := fun y h => cover y (.tail _ h)
      rw [List.sum_cons,ledger]
      cases mem with
      | head =>
        rw [Nat.add_comm a,←Nat.add_assoc]
        exact Nat.add_le_add_right (Nat.add_le_add_left (covered_total ps ys tail) _) _
      | tail _ rest =>
        rw [←Nat.add_assoc,Nat.add_comm (quote a ps),Nat.add_assoc,Nat.add_assoc (quote b ps)]
        exact Nat.add_le_add (cover _ (.head _)) (ih tail rest)
  exact work xs (fun x mem => valid x (member_allowed ok mem)) present

theorem near_cap {xs : List Nat} (ok : candidate 210 xs)
    (above : 383<xs.sum) {a : Nat} (mem : a∈xs) :
    quote a exceptional≤a+58 := by
  have estimate : quote a exceptional+384≤a+58+384 := by
    calc
      quote a exceptional+384 ≤ quote a exceptional+xs.sum := Nat.add_le_add_left above _
      _ ≤ ledger exceptional xs + a := charge_gap validated ok mem
      _ ≤ fund exceptional+a := Nat.add_le_add_right (ledger_cap exceptional xs ok.2.1) _
      _ = a+58+384 := by rw [multiplier,Nat.add_comm 442,Nat.add_assoc]
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_le estimate (Nat.add_lt_add_right lt 384))

def shortlist : List Nat := [27,81,125,128,147,162,175,189,192,196,200]

def inBook (a : Nat) : List Nat → Bool
  | [] => false
  | x::xs => if a=x then true else inBook a xs

theorem actual_entry {a : Nat} {xs : List Nat} (ok : inBook a xs=true) : a∈xs := by
  induction xs with
  | nil => exact Bool.noConfusion ok
  | cons x xs ih =>
    rw [inBook] at ok
    by_cases h : a=x
    · subst x;exact .head _
    rw [iteFalse h] at ok
    exact .tail _ (ih ok)

def tooLow (a : Nat) : Bool :=
  if quote a exceptional≤a+58 then
    if accepted 210 a=true then inBook a shortlist else true
  else true

theorem checked_slack : (List.range 211).all tooLow=true := by decide +kernel

theorem near_member {xs : List Nat} (ok : candidate 210 xs)
    (above : 383<xs.sum) {a : Nat} (mem : a∈xs) : a∈shortlist := by
  have allow := member_allowed ok mem
  have test := members_pass checked_slack
    (inside_range (Nat.lt_succ_of_le (allowed_range allow).2))
  rw [tooLow,iteTrue (near_cap ok above mem),iteTrue allow] at test
  exact actual_entry test

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def compatible (x : Nat) : List Nat → List Nat
  | [] => []
  | y::ys => if Nat.gcd x y=1 then y::compatible x ys else compatible x ys

theorem retain_free {x y : Nat} {xs : List Nat}
    (free : Nat.gcd x y=1) (mem : y∈xs) : y∈compatible x xs := by
  induction xs with
  | nil => nomatch mem
  | cons a xs ih =>
    rw [compatible]
    cases mem with
    | head => rw [iteTrue free]; exact .head _
    | tail _ rest =>
      split
      · exact .tail _ (ih rest)
      exact ih rest

def inspect (criterion : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0,cap,current => cap.isEmpty && criterion current
  | k+1,cap,current =>
    criterion current &&
    cap.all (fun a => inspect criterion k (compatible a cap) (current++[a]))

theorem record_extra (seen xs : List Nat) (a : Nat) :
    (seen++[a])++xs=seen++(a::xs) := by
  induction seen with
  | nil => rfl
  | cons y ys ih => exact congrArg (List.cons y) ih

theorem scan_valid {criterion : List Nat → Bool} {fuel : Nat} {cap seen xs : List Nat}
    (cert : inspect criterion fuel cap seen=true)
    (free : xs.Pairwise (fun a b => Nat.gcd a b=1))
    (inside : ∀ a, a∈xs → a∈cap) : criterion (seen++xs)=true := by
  have empty : ∀ current : List Nat, current++[] = current := by
    intro current
    induction current with
    | nil => rfl
    | cons a ys ih => exact congrArg (List.cons a) ih
  induction fuel generalizing cap seen xs with
  | zero =>
    cases xs with
    | nil =>
      rw [empty]
      exact (bit_both cert).2
    | cons a xs =>
      have mem := inside a (.head _)
      cases cap with
      | nil => nomatch mem
      | cons _ _ => exact Bool.noConfusion (show false=true from (bit_both cert).1)
  | succ k ih =>
    rw [inspect] at cert
    cases xs with
    | nil => rw [empty];exact (bit_both cert).1
    | cons a xs =>
      obtain ⟨step,tail⟩ := List.pairwise_cons.mp free
      have sub := members_pass (bit_both cert).2 (inside a (.head _))
      rw [←record_extra]
      exact ih sub tail (fun b mem => retain_free (step b mem) (inside b (.tail a mem)))

abbrev spectrum (size amount : Nat) : Prop :=
  (size=2 ∧ amount=389) ∨ (size=3 ∧ (amount=384 ∨ amount=400 ∨ amount=402 ∨ amount=442))

def nearRule (xs : List Nat) : Bool :=
  if 383<xs.sum then
    xs.all (fun a => decide (81≤a)) &&
    decide ((xs.length=2 ∧ xs.sum=389) ∨
      (xs.length=3 ∧ (xs.sum=384 ∨ xs.sum=400 ∨ xs.sum=402 ∨ xs.sum=442)))
  else true

theorem branches : inspect nearRule 3 shortlist []=true := by decide +kernel

theorem spectrum_exact {xs : List Nat} (ok : candidate 210 xs)
    (above : 383<xs.sum) :
    (∀ a, a∈xs → 81≤a) ∧ spectrum xs.length xs.sum := by
  have confirmed : nearRule xs=true :=
    scan_valid branches ok.2.1 (fun _ mem => near_member ok above mem)
  rw [nearRule,iteTrue above] at confirmed
  have both := bit_both confirmed
  exact ⟨fun _ h => of_decide_eq_true (members_pass both.1 h),of_decide_eq_true both.2⟩

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem unpaid_gap {lower : Nat} {xs : List Nat} (s d c : Nat)
    (floor : ∀ a, a∈xs → lower≤a) :
    net c xs s d=xs.sum ∨ net c xs s d + lower ≤ xs.sum := by
  induction xs generalizing s d with
  | nil => exact .inl rfl
  | cons a xs ih =>
    rw [List.sum_cons]
    change pulse s d c a+net c xs (s-pulse s d c a) (d+pulse s d c a)=a+xs.sum ∨
      pulse s d c a+net c xs (s-pulse s d c a) (d+pulse s d c a)+lower≤a+xs.sum
    cases dose_or_zero s d c a with
    | inl idle =>
      right
      rw [idle,Nat.zero_add,Nat.add_comm]
      exact Nat.add_le_add (floor a (.head _)) (charges_cap _ _ _ _)
    | inr sent =>
      rw [sent]
      cases ih (s-a) (d+a) (fun x mem => floor x (.tail _ mem)) with
      | inl yes => left; rw [yes]
      | inr loss => right; rw [Nat.add_assoc];exact Nat.add_le_add_left loss _

theorem bill_lost {xs : List Nat} {s d c : Nat} (valid : candidate 210 xs)
    (crossing : 383<xs.sum) (declined : ¬Fits s d c xs.sum) : net c xs s d≤361 := by
  have loss : net c xs s d+81≤442 :=
    Nat.le_trans ((unpaid_gap s d c (spectrum_exact valid crossing).1).resolve_left
      (fun full => declined ((paid_in_full xs s d c).mp full)))
      (exact_threshold (Nat.le_refl _) xs valid)
  exact leSub loss

theorem no_skips {n : Nat} {xs : List Nat} (limit : n≤210)
    (ok : candidate n xs) (s d c : Nat)
    (above : 383<net c xs s d) :
    n=210 ∧ net c xs s d=xs.sum ∧ spectrum xs.length xs.sum := by
  have needed := Nat.lt_of_lt_of_le above (charges_cap xs s d c)
  have last : n=210 := source_required limit ok (by rw [global_210];exact needed)
  subst n
  refine ⟨rfl,?_,(spectrum_exact ok needed).2⟩
  have room : Fits s d c xs.sum := by
    by_cases dual : xs.sum≤s ∧ xs.sum≤c-d
    · exact dual
    exact (Nat.not_lt_of_le
      (Nat.le_trans (bill_lost ok needed (s:=s) (d:=d) (c:=c) dual)
        (by decide : 361≤383)) above).elim
  exact charges_paid room

theorem actual_crosses {n : Nat} {xs : List Nat} (limit : n≤210)
    (ok : candidate n xs) (s d c : Nat) :
    maximumTo f 210<net c xs s d ↔ maximumTo f 210<xs.sum ∧ Fits s d c xs.sum := by
  rw [global_210]
  constructor
  · intro high
    exact ⟨Nat.lt_of_lt_of_le high (charges_cap xs _ _ _),
      (paid_in_full _ _ _ _).mp (no_skips limit ok s d c high).2.1⟩
  rintro ⟨high,fit⟩
  rw [charges_paid fit]
  exact high

theorem lower_sharp (s d c : Nat) (room : Fits s d c 384) :
    net c minimalDose s d=384 := charges_paid (xs:=minimalDose) room

theorem two_only (s d c : Nat) (room : Fits s d c 389) :
    net c pair s d=389 := charges_paid (xs:=pair) room

theorem maximal_full (s d c : Nat) (room : Fits s d c 442) :
    net c horizon s d=442 := charges_paid (xs:=horizon) room

theorem third_option : candidate 210 [125,128,147] := by decide +kernel
theorem fourth_option : candidate 210 [81,125,196] := by decide +kernel

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem in_range {k v : Nat} (real : spectrum k v) : 383<v := by
  rcases real with ⟨_,rfl⟩|⟨_,rfl|rfl|rfl|rfl⟩ <;> decide

theorem certificate_of_price {k v : Nat} (real : spectrum k v) :
    ∃ xs : List Nat, candidate 210 xs ∧ xs.length=k ∧ xs.sum=v := by
  rcases real with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩
  · exact ⟨pair,pair_pass,rfl,rfl⟩
  · exact ⟨minimalDose,minimal_pass,rfl,rfl⟩
  · exact ⟨_,third_option,rfl,rfl⟩
  · exact ⟨_,fourth_option,rfl,rfl⟩
  exact ⟨horizon,horizon_pass,rfl,rfl⟩

def Payable (s d c k v : Nat) : Prop :=
  ∃ n≤210, ∃ xs : List Nat, candidate n xs ∧ xs.length=k ∧
    maximumTo f 210<v ∧ net c xs s d=v

theorem actual_catalog (s d c k v : Nat) :
    Payable s d c k v ↔ spectrum k v ∧ Fits s d c v := by
  constructor
  · rintro ⟨n,lim,xs,ok,rfl,high,rfl⟩
    rw [global_210] at high
    obtain ⟨_,eq,hit⟩ := no_skips lim ok s d c high
    exact ⟨by rw [eq];exact hit,charges_fit xs s d c⟩
  rintro ⟨real,room⟩
  obtain ⟨xs,ok,rfl,rfl⟩ := certificate_of_price real
  exact ⟨210,Nat.le_refl _,xs,ok,rfl,by rw [global_210];exact in_range real,charges_paid room⟩

def Enough (s d c count : Nat) : Prop :=
  ∃ k≤count, ∃ v, Payable s d c k v

theorem enough_iff (s d c count : Nat) :
    Enough s d c count ↔ (2≤count ∧ Fits s d c 389) ∨ (3≤count ∧ Fits s d c 384) := by
  constructor
  · rintro ⟨k,small,v,real⟩
    obtain ⟨hit,room⟩ := (actual_catalog _ _ _ _ _).mp real
    have minimum : 384≤v := in_range hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · exact .inl ⟨small,room⟩
    exact .inr ⟨small,attenuate room minimum⟩
  rintro (⟨le,fit⟩|⟨le,fit⟩)
  · exact ⟨2,le,389,(actual_catalog _ _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,fit⟩⟩
  exact ⟨3,le,384,(actual_catalog _ _ _ _ _).mpr ⟨.inr ⟨rfl,.inl rfl⟩,fit⟩⟩

theorem two_threshold (s d c : Nat) : Enough s d c 2 ↔ Fits s d c 389 := by
  apply (enough_iff _ _ _ _).trans
  exact ⟨fun dis => dis.elim (fun h => h.2) (fun h => (Nat.not_succ_le_self _ h.1).elim),
    fun fit => .inl ⟨Nat.le_refl _,fit⟩⟩

theorem three_threshold (s d c : Nat) : Enough s d c 3 ↔ Fits s d c 384 := by
  apply (enough_iff _ _ _ _).trans
  exact ⟨fun dis => dis.elim (fun h => attenuate h.2 (by decide)) (fun h => h.2),
    fun fit => .inr ⟨Nat.le_refl _,fit⟩⟩

theorem maximal_threshold (s d c : Nat) :
    Payable s d c 3 442 ↔ Fits s d c 442 := by
  apply (actual_catalog _ _ _ _ _).trans
  exact ⟨And.right,fun fit => ⟨by decide,fit⟩⟩

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

variable {W : Type} [Machine W]

def units (xs : List W) := xs.map Machine.toNat

theorem increment_safe (s d c u : W) :
    Law (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) (Machine.toNat (pulse s d c u)) := by
  rw [pulse_read]
  exact actual_law _ _ _ _

theorem decrement_exact (s d c u : W) :
    Exact s d (pulse s d c u) ∧
      Machine.toNat (debitStep s d c u).2 ≤ high (Machine.toNat d) (Machine.toNat c) :=
  (law_execution _ _ _ _ (Machine.toNat_lt c)).mp (increment_safe s d c u)

theorem machine_bounds (s d c u : W) :
    Machine.toNat (pulse s d c u)≤Machine.toNat s ∧
      Machine.toNat d+Machine.toNat (pulse s d c u)<Machine.size W :=
  (exact_iff_bounds _ _ _).mp (decrement_exact s d c u).1

theorem debit_exact (s d c u : W) :
    readPair (debitStep s d c u)=
      debitStep (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) (Machine.toNat u) :=
  Eq.trans (decrement_exact s d c u).1
    (congrArg (move (Machine.toNat s) (Machine.toNat d)) (pulse_read s d c u))

theorem time_exact (s d : W) (u c : Nat → W) (t : Nat) :
    readPair (clock s d u c t)=
      clock (Machine.toNat s) (Machine.toNat d) (readCommands u) (readCommands c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [clock,clock,debit_exact]
    exact congrArg (fun z : Nat×Nat =>
      debitStep z.1 z.2 (Machine.toNat (c t)) (Machine.toNat (u t))) ih

theorem balance_time (s d : W) (u c : Nat → W) (t : Nat) :
    Machine.toNat (clock s d u c t).1 + Machine.toNat (clock s d u c t).2 =
    Machine.toNat s + Machine.toNat d := by
  change (readPair (clock s d u c t)).1+(readPair (clock s d u c t)).2=_
  rw [time_exact]
  exact each_instant _ _ _ _ _

theorem list_exact (xs : List W) (s d c : W) :
    readPair (statement c xs s d)=
      statement (Machine.toNat c) (units xs) (Machine.toNat s) (Machine.toNat d) := by
  induction xs generalizing s d with
  | nil => rfl
  | cons u us ih =>
    rw [statement]
    refine (ih _ _).trans ?_
    exact congrArg (fun z : Nat×Nat => statement (Machine.toNat c) (units us) z.1 z.2)
      (debit_exact s d c u)

theorem net_exact (xs : List W) (s d c : W) :
    Machine.toNat (net c xs s d) =
      net (Machine.toNat c) (units xs) (Machine.toNat s) (Machine.toNat d) := by
  let total := net (Machine.toNat c) (units xs) (Machine.toNat s) (Machine.toNat d)
  have f := charges_fit (units xs) (Machine.toNat s) (Machine.toNat d) (Machine.toNat c)
  have room : total<Machine.size W := Nat.lt_of_le_of_lt f.1 (Machine.toNat_lt s)
  have closing : Machine.toNat (statement c xs s d).2=Machine.toNat d+total := by
    change (readPair (statement c xs s d)).2=_
    rw [list_exact]
    exact (reconcile _ _ _ _).2.symm
  have within : Machine.toNat d+total<Machine.size W :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq closing.symm) (Machine.toNat_lt _)
  have mod : Machine.toNat (Machine.add d (net c xs s d)) =
      Machine.toNat d+total :=
    (congrArg Machine.toNat (reconcile c xs s d).2).trans closing
  rw [Machine.toNat_add] at mod
  apply wrapCancel (Machine.size_pos W) (Machine.toNat_lt _) room
    (Nat.le_of_lt (Machine.toNat_lt d))
  rw [Nat.add_comm _ (Machine.toNat d),Nat.add_comm _ (Machine.toNat d),mod,modSmall within]

theorem read_length (xs : List W) : (units xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg Nat.succ ih

theorem quote_at_clock {n : Nat} {ps : List Ticket} (valid : ValidPrice n ps)
    (s d c : W) (u : Nat → W) (t : Nat) (ok : candidate n (units (stamp u t))) :
    Machine.toNat (clock s d u (fun _=>c) t).2 ≤ Machine.toNat d+fund ps := by
  rw [←time_from_book]
  change (readPair _).2≤_
  rw [list_exact,accounting]
  exact Nat.add_le_add_left (value_bounded valid _ ok _ _ _) _

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem residue_bound (x p : UInt64) : x.toNat % p.toNat < UInt64.size := by
  let a := x.toNat
  have limit : a < UInt64.size := x.toNat_lt
  change a%p.toNat<UInt64.size
  cases h : p.toNat with
  | zero =>
    have zero_mod : ∀ i : Nat, i%0=i := by
      intro i
      cases i with
      | zero => rfl
      | succ k =>
        change (if 0≤k+1 then Nat.modCore (k+1) 0 else k+1)=_
        rw [iteTrue (Nat.zero_le _)]
        unfold Nat.modCore
        split
        next h0 => exact (Nat.not_lt_zero 0 h0).elim
        next => rfl
    rw [zero_mod]
    exact limit
  | succ k =>
    have below := p.toNat_lt
    rw [h] at below
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.zero_lt_succ _)) below

def residue64 (x p : UInt64) : UInt64 :=
  UInt64.ofNatLT (x.toNat%p.toNat) (residue_bound x p)

theorem residue_read (x p : UInt64) :
    (residue64 x p).toNat=x.toNat%p.toNat := rfl

def credit64 (unit prime price : UInt64) : UInt64 :=
  if prime < 2 then 0 else if residue64 unit prime < 1 then price else 0

def allow64 (unit source sink capacity : UInt64) : UInt64 :=
  if source < unit then 0 else
  if capacity < sink then 0 else
  if capacity - sink < unit then 0 else unit

def debit64 (unit source sink capacity : UInt64) : UInt64 :=
  source - allow64 unit source sink capacity

def accept64 (unit source sink capacity : UInt64) : UInt64 :=
  sink + allow64 unit source sink capacity

def received64 (initial final : UInt64) : UInt64 :=
  if final < initial then 0 else final - initial

def surpass64 (initial final limit : UInt64) : UInt64 :=
  if limit < received64 initial final then 1 else 0

theorem credit_read (u p v : UInt64) :
    (credit64 u p v).toNat = credit u.toNat (p.toNat,v.toNat) := by
  apply selected p 2 0 _ rfl rfl (fun _ => rfl)
  intro _
  exact selected (residue64 u p) 1 v 0 rfl rfl (fun _ => rfl) (fun _ => rfl)

theorem debit_ports (s d c u : UInt64) :
    allow64 u s d c = pulse s d c u ∧
    (debit64 u s d c,accept64 u s d c)=debitStep s d c u :=
  ⟨rfl,rfl⟩

theorem truthful (s d c u : UInt64) :
    (allow64 u s d c).toNat≤s.toNat ∧
    d.toNat+(allow64 u s d c).toNat<18446744073709551616 ∧
    (debit64 u s d c).toNat=s.toNat-(allow64 u s d c).toNat ∧
    (accept64 u s d c).toNat=d.toNat+(allow64 u s d c).toNat ∧
    (accept64 u s d c).toNat≤high d.toNat c.toNat := by
  obtain ⟨bounds,hi⟩ := decrement_exact s d c u
  obtain ⟨upper,below⟩ := machine_bounds s d c u
  exact ⟨upper,below,congrArg Prod.fst bounds,congrArg Prod.snd bounds,hi⟩

theorem two_way (s d c u : UInt64) :
    Law s.toNat d.toNat c.toNat (allow64 u s d c).toNat ↔
      (debit64 u s d c).toNat=s.toNat-(allow64 u s d c).toNat ∧
      (accept64 u s d c).toNat=d.toNat+(allow64 u s d c).toNat ∧
      (accept64 u s d c).toNat≤high d.toNat c.toNat := by
  apply (law_execution s d (allow64 u s d c) _ (Machine.toNat_lt c)).trans
  exact ⟨fun h => ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1,h.2⟩,
    fun h => ⟨Prod.ext h.1 h.2.1,h.2.2⟩⟩

theorem volume_read (d z : UInt64) :
    (received64 d z).toNat=z.toNat-d.toNat := by
  unfold received64
  by_cases less : z<d
  · rw [iteTrue less]
    exact (sub_empty (Nat.le_of_lt (show z.toNat<d.toNat from less))).symm
  rw [iteFalse less]
  exact (exact_remainder z d).mpr (Nat.le_of_not_lt less)

theorem positive_bit (d z b : UInt64) :
    surpass64 d z b=1 ↔ b.toNat<z.toNat-d.toNat := by
  unfold surpass64
  rw [←volume_read]
  change ((if b<received64 d z then (1:UInt64) else 0)=1) ↔ b<received64 d z
  by_cases h : b<received64 d z
  · rw [iteTrue h];exact ⟨fun _ => h,fun _ => rfl⟩
  rw [iteFalse h]
  exact ⟨fun eq => ((by decide : (0:UInt64)≠1) eq).elim,fun hit => (h hit).elim⟩

def book64 (c : UInt64) : List UInt64 → UInt64 → UInt64 → UInt64×UInt64
  | [],s,d => (s,d)
  | u::us,s,d => book64 c us (debit64 u s d c) (accept64 u s d c)

theorem book_link (xs : List UInt64) (s d c : UInt64) :
    book64 c xs s d=statement c xs s d := by
  induction xs generalizing s d with
  | nil => rfl
  | cons u us ih => exact ih _ _

def reading (xs : List UInt64) (s d c : UInt64) : UInt64 :=
  received64 d (book64 c xs s d).2

def alarm (xs : List UInt64) (s d c b : UInt64) : UInt64 :=
  surpass64 d (book64 c xs s d).2 b

theorem total_word (xs : List UInt64) (s d c : UInt64) :
    (reading xs s d c).toNat=net c.toNat (units xs) s.toNat d.toNat := by
  rw [reading,volume_read,book_link]
  change (readPair (statement c xs s d)).2-d.toNat=_
  rw [list_exact]
  exact tally_of_shift _ _ _ _

theorem alarm_exact (xs : List UInt64) (s d c b : UInt64) :
    alarm xs s d c b=1 ↔ b.toNat<net c.toNat (units xs) s.toNat d.toNat := by
  rw [←total_word,reading,volume_read,alarm]
  exact positive_bit _ _ _

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

abbrev Bond := UInt64 × UInt64

def claims (ps : List Bond) : List Ticket :=
  ps.map (fun p => (p.1.toNat,p.2.toNat))

def local64 (u : UInt64) : List Bond → UInt64
  | [] => 0
  | p::ps => credit64 u p.1 p.2 + local64 u ps

def quoted64 (ps : List Bond) : List UInt64 → UInt64
  | [] => 0
  | x::xs => local64 x ps + quoted64 ps xs

theorem quote_cap (a : Nat) (ps : List Ticket) : quote a ps≤fund ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [quote,fund]
    exact Nat.add_le_add (credit_cap _ _) ih

theorem funds_add {x y : UInt64} {a b : Nat} (hx : x.toNat=a) (hy : y.toNat=b)
    (room : a+b<18446744073709551616) : (x+y).toNat=a+b := by
  change (x.toNat+y.toNat)%18446744073709551616=a+b
  rw [hx,hy,modSmall room]

theorem local_exact (u : UInt64) (ps : List Bond) (room : fund (claims ps)<18446744073709551616) :
    (local64 u ps).toNat=quote u.toNat (claims ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have below : fund (claims ps)<18446744073709551616 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ p.2.toNat) room
    exact funds_add (credit_read _ _ _) (ih below)
      (Nat.lt_of_le_of_lt (quote_cap u.toNat (claims (p::ps))) room)

theorem ledger_exact (ps : List Bond) (xs : List UInt64)
    (room : fund (claims ps)<18446744073709551616)
    (free : (units xs).Pairwise (fun a b => Nat.gcd a b=1)) :
    (quoted64 ps xs).toNat=ledger (claims ps) (units xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail : (units xs).Pairwise (fun a b => Nat.gcd a b=1) := (List.pairwise_cons.mp free).2
    exact funds_add (local_exact a ps room) (ih tail)
      (Nat.lt_of_le_of_lt (ledger_cap (claims ps) _ free) room)

theorem credit_cap_word {n : Nat} (ps : List Bond) (xs : List UInt64)
    (room : fund (claims ps)<18446744073709551616)
    (valid : ValidPrice n (claims ps)) (ok : candidate n (units xs))
    (s d c : UInt64) :
    (reading xs s d c).toNat≤(units xs).sum ∧
    (units xs).sum≤(quoted64 ps xs).toNat ∧
    (quoted64 ps xs).toNat≤fund (claims ps) := by
  rw [total_word,ledger_exact ps xs room ok.2.1]
  exact ⟨charges_cap _ _ _ _,covered_total _ _ (fun _ m => valid _ (member_allowed ok m)),
    ledger_cap _ _ ok.2.1⟩

def endpointPrices : List Bond := [(2,128),(3,81),(5,125),(7,108)]

theorem prices_agree : claims endpointPrices=exceptional := rfl

theorem primal_dual (xs : List UInt64) (ok : candidate 210 (units xs)) (s d c : UInt64) :
    (reading xs s d c).toNat≤(units xs).sum ∧
    (units xs).sum≤(quoted64 endpointPrices xs).toNat ∧
    (quoted64 endpointPrices xs).toNat≤442 :=
  credit_cap_word endpointPrices xs (by decide +kernel) validated ok s d c

theorem wrong_certificate :
    candidate 210 horizon ∧ (quoted64 [(2,128),(3,81),(5,125),(7,49)] [125,128,189]).toNat=383 ∧
    (reading [125,128,189] 442 0 442).toNat=442 :=
  ⟨horizon_pass,rfl,rfl⟩

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def pack (xs : List Nat) : List UInt64 := xs.map UInt64.ofNat

theorem packed_limit {n : Nat} {xs : List Nat} (ok : candidate n xs) (low : n<18446744073709551616) :
    units (pack xs)=xs := by
  have work : ∀ l : List Nat, (∀ a, a∈l → a<18446744073709551616) → units (pack l)=l := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a xs ih =>
      intro small
      change Machine.toNat (UInt64.ofNat a) :: units (pack xs)=a::xs
      rw [encodes64 a (small a (.head _)),ih (fun x mem => small x (.tail _ mem))]
  exact work xs (fun a mem => Nat.lt_of_le_of_lt (allowed_range (member_allowed ok mem)).2 low)

theorem maximum_read (xs : List UInt64) (s d c : UInt64) :
    alarm xs s d c 383=1 ↔ maximumTo f 210<net c.toNat (units xs) s.toNat d.toNat := by
  rw [global_210]
  exact alarm_exact _ _ _ _ _

theorem crossing_table {n : Nat} (limit : n≤210) (xs : List UInt64)
    (ok : candidate n (units xs)) (s d c : UInt64) :
    alarm xs s d c 383=1 ↔
      maximumTo f 210<(units xs).sum ∧ Fits s.toNat d.toNat c.toNat (units xs).sum :=
  (maximum_read xs s d c).trans (actual_crosses limit ok s.toNat d.toNat c.toNat)

theorem total_required {n : Nat} (limit : n≤210) (xs : List UInt64)
    (ok : candidate n (units xs)) (s d c : UInt64) (trigger : alarm xs s d c 383=1) :
    n=210 ∧ (reading xs s d c).toNat=(units xs).sum ∧ spectrum xs.length (units xs).sum := by
  rw [total_word,←read_length xs]
  exact no_skips limit ok s.toNat d.toNat c.toNat ((alarm_exact xs s d c 383).mp trigger)

def Realised (s d c : UInt64) (length value : Nat) : Prop :=
  ∃ n≤210, ∃ xs : List UInt64, candidate n (units xs) ∧ xs.length=length ∧
    alarm xs s d c 383=1 ∧ (reading xs s d c).toNat=value

theorem realisation (s d c : UInt64) (k v : Nat) :
    Realised s d c k v ↔ Payable s.toNat d.toNat c.toNat k v := by
  constructor
  · rintro ⟨n,lim,xs,ok,rfl,yes,rfl⟩
    rw [total_word]
    exact ⟨n,lim,units xs,ok,read_length _,(maximum_read _ _ _ _).mp yes,rfl⟩
  rintro ⟨n,lim,xs,ok,rfl,yes,rfl⟩
  have rep := packed_limit ok (Nat.lt_of_le_of_lt lim (by decide))
  refine ⟨n,lim,pack xs,?_,?_,?_,?_⟩
  · rw [rep];exact ok
  · rw [←read_length (pack xs),rep]
  · apply (maximum_read _ _ _ _).mpr
    rw [rep];exact yes
  rw [total_word,rep]

theorem precise_readings (s d c : UInt64) (k v : Nat) :
    Realised s d c k v ↔ spectrum k v ∧ Fits s.toNat d.toNat c.toNat v :=
  (realisation s d c k v).trans (actual_catalog _ _ _ k v)

def ByTime (s d c : UInt64) (t : Nat) : Prop := ∃ k≤t, ∃ v, Realised s d c k v

theorem time_room (s d c : UInt64) (t : Nat) :
    ByTime s d c t ↔ (2≤t ∧ Fits s.toNat d.toNat c.toNat 389) ∨
      (3≤t ∧ Fits s.toNat d.toNat c.toNat 384) := by
  apply Iff.trans _ (enough_iff _ _ _ t)
  constructor
  · rintro ⟨k,le,v,hit⟩
    exact ⟨k,le,v,(realisation _ _ _ k v).mp hit⟩
  rintro ⟨k,le,v,hit⟩
  exact ⟨k,le,v,(realisation _ _ _ k v).mpr hit⟩

theorem solution (s d c : UInt64) :
    Realised s d c 3 442 ↔ Fits s.toNat d.toNat c.toNat 442 :=
  (realisation _ _ _ _ _).trans (maximal_threshold _ _ _)

theorem two_or_three :
    ¬ByTime 384 0 384 2 ∧ ByTime 384 0 384 3 ∧ ByTime 389 0 389 2 := by
  refine ⟨fun hit => ?_, (time_room 384 0 384 3).mpr (.inr ⟨by decide,⟨by decide,by decide⟩⟩),
    (time_room 389 0 389 2).mpr (.inl ⟨by decide,⟨by decide,by decide⟩⟩)⟩
  rcases (time_room 384 0 384 2).mp hit with ⟨_,bad⟩|⟨bad,_⟩
  · exact (by decide : ¬389≤384) bad.1
  exact (by decide : ¬3≤2) bad

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def display (s d c : UInt64) : List UInt64 → List UInt64
  | [] => []
  | a::xs =>
    let r := accept64 a s d c
    received64 d r :: display (debit64 a s d c) r c xs

theorem single_receipt (s d c u : UInt64) :
    received64 d (accept64 u s d c)=allow64 u s d c := by
  apply UInt64.toNat_inj.mp
  rw [volume_read,(truthful s d c u).2.2.2.1,Nat.add_comm,subTail]

theorem entry_book {s d c : UInt64} {xs : List UInt64}
    (room : Fits s.toNat d.toNat c.toNat (units xs).sum) :
    display s d c xs=xs := by
  induction xs generalizing s d with
  | nil => rfl
  | cons a xs ih =>
    change Fits s.toNat d.toNat c.toNat (a.toNat+(units xs).sum) at room
    have parts := split_dose room
    have correct : allow64 a s d c=a := by
      apply UInt64.toNat_inj.mp
      exact (pulse_read s d c a).trans (on_request parts.1)
    rw [display,single_receipt,correct]
    apply congrArg (List.cons a)
    apply ih
    rw [(truthful s d c a).2.2.1,(truthful s d c a).2.2.2.1,correct]
    exact parts.2

theorem triggered_recovery {n : Nat} (small : n≤210) (xs : List UInt64)
    (ok : candidate n (units xs)) (s d c : UInt64)
    (seen : alarm xs s d c 383=1) : display s d c xs=xs :=
  entry_book ((crossing_table small xs ok s d c).mp seen).2

theorem history_unique {m n : Nat} {xs ys : List UInt64}
    (first : m≤210) (last : n≤210)
    (one : candidate m (units xs)) (two : candidate n (units ys))
    (s d c a b e : UInt64)
    (hit : alarm xs s d c 383=1) (seen : alarm ys a b e 383=1)
    (same : display s d c xs=display a b e ys) : m=n ∧ xs=ys := by
  rw [triggered_recovery first xs one s d c hit,triggered_recovery last ys two a b e seen] at same
  exact ⟨(total_required first xs one s d c hit).1.trans
    (total_required last ys two a b e seen).1.symm,same⟩

theorem machine_reverse {c b s d i j : UInt64} {xs ys : List UInt64}
    (closing : book64 c xs s d=book64 b ys i j)
    (paid : reading xs s d c=reading ys i j b) : s=i ∧ d=j := by
  rw [book_link,book_link] at closing
  apply reverse_book closing
  apply UInt64.toNat_inj.mp
  have eq := congrArg UInt64.toNat paid
  rw [total_word,total_word] at eq
  exact (net_exact xs s d c).trans (eq.trans (net_exact ys i j b).symm)

theorem order_loss :
    candidate 210 (units (W:=UInt64) [189,200]) ∧ candidate 210 (units (W:=UInt64) [200,189]) ∧
    alarm [189,200] 389 0 389 383=1 ∧ alarm [200,189] 389 0 389 383=1 ∧
    book64 389 [189,200] 389 0=book64 389 [200,189] 389 0 ∧
    display 389 0 389 [189,200]≠display 389 0 389 [200,189] :=
  ⟨pair_pass,by decide +kernel,rfl,rfl,rfl,by decide +kernel⟩

theorem small_account :
    candidate 210 (units (W:=UInt64) [125]) ∧ candidate 210 (units (W:=UInt64) [128]) ∧
    display 100 0 100 [125]=display 100 0 100 [128] ∧
    book64 100 [125] 100 0=book64 100 [128] 100 0 ∧
    ([125] : List UInt64)≠[128] :=
  ⟨by decide +kernel,by decide +kernel,rfl,rfl,by decide +kernel⟩

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def positive : List UInt64 → List UInt64
  | [] => []
  | a::xs => if a<1 then positive xs else a::positive xs

def evidence (xs : List UInt64) (s d c : UInt64) : List Nat :=
  units (positive (display s d c xs))

theorem omit_zero (a : UInt64) (xs : List UInt64) :
    (units (positive (a::xs))).sum = a.toNat + (units (positive xs)).sum := by
  rw [positive]
  by_cases zero : a<1
  · have eq : a.toNat=0 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (show a.toNat<1 from zero)) (Nat.zero_le _)
    rw [iteTrue zero,eq,Nat.zero_add]
  rw [iteFalse zero]
  rfl

theorem realised_sum (xs : List UInt64) (s d c : UInt64) :
    (evidence xs s d c).sum=net c.toNat (units xs) s.toNat d.toNat := by
  induction xs generalizing s d with
  | nil => rfl
  | cons a xs ih =>
    rw [evidence,display,single_receipt,omit_zero]
    change (allow64 a s d c).toNat+
      (evidence xs (debit64 a s d c) (accept64 a s d c) c).sum=_
    rw [ih,(truthful _ _ _ _).2.2.1,(truthful _ _ _ _).2.2.2.1]
    have read : (allow64 a s d c).toNat=pulse s.toNat d.toNat c.toNat a.toNat :=
      pulse_read s d c a
    rw [read];rfl

theorem amount_of_evidence (xs : List UInt64) (s d c : UInt64) :
    (reading xs s d c).toNat=(evidence xs s d c).sum :=
  (total_word xs s d c).trans (realised_sum xs s d c).symm

def Witness (n : Nat) (ys : List Nat) : Prop :=
  candidate n ys ∧ maximumTo f n<ys.sum

def verified (xs : List UInt64) (s d c : UInt64) : Bool :=
  if candidate 210 (evidence xs s d c) then decide (alarm xs s d c 383=1) else false

theorem untrusted (xs : List UInt64) (s d c : UInt64) :
    verified xs s d c=true ↔ Witness 210 (evidence xs s d c) := by
  unfold verified Witness
  by_cases h : candidate 210 (evidence xs s d c)
  · rw [iteTrue h,realised_sum,global_210]
    exact ⟨fun ok => ⟨h,(alarm_exact xs s d c 383).mp (of_decide_eq_true ok)⟩,
      fun pair => decide_eq_true ((alarm_exact xs s d c 383).mpr pair.2)⟩
  rw [iteFalse h]
  exact ⟨fun bad => Bool.noConfusion bad,fun p => (h p.1).elim⟩

theorem refutation_from_trace {xs : List UInt64} {s d c : UInt64}
    (pass : verified xs s d c=true) :
    ¬∀ x : Nat, ∀ n≤x, ∀ ys : List Nat, candidate n ys → ys.sum≤maximumTo f x := by
  obtain ⟨valid,exceed⟩ := (untrusted xs s d c).mp pass
  exact fun universal => Nat.not_lt_of_le (universal 210 210 (Nat.le_refl _) _ valid) exceed

theorem rejected_start :
    ¬candidate 210 [500,81,128,175] ∧ evidence [500,81,128,175] 384 0 384=minimalDose ∧
    verified [500,81,128,175] 384 0 384=true := by
  refine ⟨?_,rfl,(untrusted _ _ _ _).mpr ⟨minimal_pass,?_⟩⟩
  · intro ok
    exact (by decide : ¬500≤210) (allowed_range (member_allowed ok (.head _))).2
  rw [global_210]
  exact Nat.lt_succ_self _

theorem false_alarm :
    alarm [400] 400 0 400 383=1 ∧ verified [400] 400 0 400=false :=
  ⟨rfl,by decide +kernel⟩

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem unfiltered {n : Nat} {xs : List UInt64} (ok : candidate n (units xs)) :
    positive xs=xs := by
  have work : ∀ l : List UInt64, (∀ a, a∈units l → 2≤a) → positive l=l := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a xs ih =>
      intro valid
      have above : 2≤a.toNat := valid _ (.head _)
      have good : ¬a<1 := Nat.not_lt_of_ge (Nat.le_trans (by decide : 1≤2) above)
      rw [positive,iteFalse good,ih (fun _ mem => valid _ (.tail _ mem))]
  exact work xs (fun _ mem => (allowed_range (member_allowed ok mem)).1)

theorem clean_input {n : Nat} {xs : List UInt64} {s d c : UInt64}
    (small : n≤210) (ok : candidate n (units xs)) (hit : alarm xs s d c 383=1) :
    evidence xs s d c=units xs := by
  rw [evidence,triggered_recovery small _ ok s d c hit,unfiltered ok]

theorem trusted_equals_rechecked {n : Nat} {xs : List UInt64} (s d c : UInt64)
    (small : n≤210) (ok : candidate n (units xs)) :
    verified xs s d c=true ↔ alarm xs s d c 383=1 := by
  constructor
  · intro test
    have crossed := ((untrusted _ _ _ _).mp test).2
    rw [realised_sum] at crossed
    exact (maximum_read _ _ _ _).mpr crossed
  intro hit
  apply (untrusted _ _ _ _).mpr
  rw [clean_input small ok hit]
  have atMost := ((crossing_table small xs ok s d c).mp hit).1
  have e := (total_required small xs ok s d c hit).1
  subst n
  exact ⟨ok,atMost⟩

def ActualReadout (s d c : UInt64) (k v : Nat) : Prop :=
  ∃ xs : List UInt64, verified xs s d c=true ∧
    (evidence xs s d c).length=k ∧ (reading xs s d c).toNat=v

theorem decoded_equivalence (s d c : UInt64) (k v : Nat) :
    ActualReadout s d c k v ↔ Realised s d c k v := by
  constructor
  · rintro ⟨xs,pass,rfl,rfl⟩
    obtain ⟨ok,high⟩ := (untrusted xs s d c).mp pass
    rw [global_210] at high
    apply (precise_readings _ _ _ _ _).mpr
    exact ⟨by rw [amount_of_evidence];exact (spectrum_exact ok high).2,
      by rw [total_word];exact charges_fit _ _ _ _⟩
  rintro ⟨n,lim,xs,ok,rfl,yes,rfl⟩
  exact ⟨xs,(trusted_equals_rechecked s d c lim ok).mpr yes,
    by rw [clean_input lim ok yes,read_length],rfl⟩

theorem verified_catalog (s d c : UInt64) (k v : Nat) :
    ActualReadout s d c k v ↔ spectrum k v ∧ Fits s.toNat d.toNat c.toNat v :=
  (decoded_equivalence s d c k v).trans (precise_readings s d c k v)

theorem reserve_for_gap (s d c : UInt64) (t : Nat) :
    (∃ k≤t, ∃ v, ActualReadout s d c k v) ↔
      (2≤t ∧ Fits s.toNat d.toNat c.toNat 389) ∨ (3≤t ∧ Fits s.toNat d.toNat c.toNat 384) := by
  apply Iff.trans _ (time_room s d c t)
  constructor
  · rintro ⟨k,le,v,hit⟩
    exact ⟨k,le,v,(decoded_equivalence _ _ _ k v).mp hit⟩
  rintro ⟨k,le,v,hit⟩
  exact ⟨k,le,v,(decoded_equivalence _ _ _ k v).mpr hit⟩

theorem observed_optimum (s d c : UInt64) :
    ActualReadout s d c 3 442 ↔ Fits s.toNat d.toNat c.toNat 442 :=
  (decoded_equivalence _ _ _ _ _).trans (solution s d c)

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

def feed64 (s d : UInt64) (u c : Nat→UInt64) : Nat → UInt64×UInt64
  | 0 => (s,d)
  | t+1 =>
    let z := feed64 s d u c t
    (debit64 (u t) z.1 z.2 (c t),accept64 (u t) z.1 z.2 (c t))

theorem tick_link (s d : UInt64) (u c : Nat→UInt64) (t : Nat) :
    feed64 s d u c t=clock s d u c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [feed64,ih];rfl

theorem finite_prefix (s d c : UInt64) (u : Nat→UInt64) (t : Nat) :
    feed64 s d u (fun _=>c) t=book64 c (stamp u t) s d := by
  rw [tick_link,book_link,time_from_book]

theorem exact_at_time (s d : UInt64) (u c : Nat→UInt64) (t : Nat) :
    readPair (feed64 s d u c t)=clock s.toNat d.toNat (readCommands u) (readCommands c) t ∧
    (feed64 s d u c t).1.toNat+(feed64 s d u c t).2.toNat=s.toNat+d.toNat ∧
    (feed64 s d u c (t+1)).2.toNat≤high (feed64 s d u c t).2.toNat (c t).toNat := by
  rw [feed64]
  refine ⟨?_,?_,(truthful _ _ _ _).2.2.2.2⟩
  · rw [tick_link]
    exact time_exact _ _ _ _ _
  rw [tick_link]
  exact balance_time s d u c t

theorem overfull_machine {d c : UInt64} (over : c<d) (xs : List UInt64) (s : UInt64) :
    book64 c xs s d=(s,d) ∧ reading xs s d c=0 := by
  have stop := over_statement (show c.toNat<d.toNat from over) (units xs) s.toNat
  have b := (list_exact xs s d c).trans stop.1
  constructor
  · rw [book_link]
    exact Prod.ext (UInt64.toNat_inj.mp (congrArg Prod.fst b))
      (UInt64.toNat_inj.mp (congrArg Prod.snd b))
  exact UInt64.toNat_inj.mp ((total_word _ _ _ _).trans stop.2)

theorem maximum_representable :
    Law 1 18446744073709551615 18446744073709551616 1 ∧
    ¬Exact (1:UInt64) 18446744073709551615 1 ∧
    allow64 1 1 18446744073709551615 18446744073709551615=0 := by
  refine ⟨⟨rfl,Nat.le_refl _⟩,?_,rfl⟩
  intro eq
  exact (by decide : ¬18446744073709551616<18446744073709551616)
    ((exact_iff_bounds _ _ _).mp eq).2

theorem exact_without_room :
    Exact (1:UInt64) 0 1 ∧ ¬Law 1 0 0 1 ∧ allow64 1 1 0 0=0 :=
  ⟨rfl,fun large => (by decide : ¬1≤0) large.2,rfl⟩

theorem reused_divisor :
    ¬candidate 210 [125,25] ∧ ledger [(5,125)] [125,25]=250 ∧
    fund [(5,125)]=125 := by
  refine ⟨?_,rfl,rfl⟩
  intro bad
  exact (by decide : Nat.gcd 125 25≠1) ((List.pairwise_cons.mp bad.2.1).1 _ (.head _))

theorem oversized_book :
    (quoted64 [(2,18446744073709551615),(3,1)] [2,3]).toNat=0 ∧
    ledger [(2,18446744073709551615),(3,1)] [2,3]=18446744073709551616 ∧
    candidate 210 [2,3] :=
  ⟨rfl,rfl,by decide +kernel⟩

theorem matters_in_shortage :
    candidate 210 (units (W:=UInt64) [189,200]) ∧
    reading [189,200] 200 0 200=189 ∧ reading [200,189] 200 0 200=200 ∧
    alarm [125,128,189] 441 0 441 383=0 ∧ (383:Nat)<horizon.sum :=
  ⟨pair_pass,rfl,rfl,rfl,by decide +kernel⟩

end
end PrimeLedger

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PrimeLedger
open HeatRing WordRecoveryBasis Frobenius.Transfer PrimePowerMaxima
noncomputable section

theorem finance_certificate (xs : List UInt64) (s d c : UInt64) :
    (reading xs s d c).toNat=(evidence xs s d c).sum ∧
    Fits s.toNat d.toNat c.toNat (evidence xs s d c).sum ∧
    (verified xs s d c=true ↔ Witness 210 (evidence xs s d c)) ∧
    (candidate 210 (units xs) →
      (verified xs s d c=true ↔ alarm xs s d c 383=1) ∧
      (alarm xs s d c 383=1 → display s d c xs=xs) ∧
      (reading xs s d c).toNat≤(units xs).sum ∧
      (units xs).sum≤(quoted64 endpointPrices xs).toNat ∧
      (quoted64 endpointPrices xs).toNat≤442) := by
  refine ⟨amount_of_evidence _ _ _ _,?_,untrusted _ _ _ _,?_⟩
  · rw [realised_sum]
    exact charges_fit _ _ _ _
  intro ok
  exact ⟨trusted_equals_rechecked _ _ _ (Nat.le_refl _) ok,
    triggered_recovery (Nat.le_refl _) _ ok s d c,primal_dual _ ok _ _ _⟩

theorem recovery_certificate (s d c : UInt64) :
    (∀ k v, ActualReadout s d c k v ↔ spectrum k v ∧ Fits s.toNat d.toNat c.toNat v) ∧
    (∀ t, ByTime s d c t ↔
      (2≤t ∧ Fits s.toNat d.toNat c.toNat 389) ∨ (3≤t ∧ Fits s.toNat d.toNat c.toNat 384)) ∧
    (ActualReadout s d c 3 442 ↔ Fits s.toNat d.toNat c.toNat 442) ∧
    (∀ u : Nat→UInt64, ∀ t,
      feed64 s d (fun i => u i) (fun _=>c) t=book64 c (stamp u t) s d) :=
  ⟨verified_catalog _ _ _,time_room _ _ _,observed_optimum _ _ _,finite_prefix _ _ _⟩

theorem allocation_frontier :
    (∀ x≤210, UniversalAt x ↔ x<210) ∧ maximumTo f 210=383 ∧
    (∀ k, (∃ n ≤ 210, ∃ xs : List Nat, candidate n xs ∧ k≤xs.sum) ↔ k≤442) ∧
    (∀ k v, ActualReadout 442 0 442 k v ↔ spectrum k v) ∧
    (¬ ∀ x : Nat, ∀ n ≤ x, ∀ s : List Nat, candidate n s → s.sum ≤ maximumTo f x) := by
  refine ⟨earliest,global_210,candidate_supremum,?_,refutation_from_trace rejected_start.2.2⟩
  intro k v
  apply (verified_catalog _ _ _ _ _).trans
  refine ⟨And.left,fun hit => ⟨hit,?_⟩⟩
  obtain ⟨xs,ok,_,rfl⟩ := certificate_of_price hit
  have cap := exact_threshold (Nat.le_refl _) xs ok
  exact ⟨cap,cap⟩

end
end PrimeLedger
