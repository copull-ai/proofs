/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# A capacity monitor for pairwise least common multiples

The proposed family is always legal, with an exact piecewise size.
The pair test reads two exact products using a terminating subtraction
clock. The available capacity determines every accepted debit. The same
law covers any unsigned initial reading and any finite time.
-/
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
theorem mul_comm (x y : Int) : x * y = y * x := rep_eq (rep_mul_self x y) (rep_mul_self y x) (by nring)
theorem mul_add (x y z : Int) : x * (y + z) = x * y + x * z :=
  rep_eq (rep_mul (rep_self x) (rep_add_self y z)) (rep_add (rep_mul_self x y) (rep_mul_self x z)) (by nring)
theorem mul_one (x : Int) : x * 1 = x := rep_eq (rep_mul (rep_self x) (rep_ofNat 1)) (rep_self x) (by nring)
theorem one_mul (x : Int) : 1 * x = x := (mul_comm 1 x).trans (mul_one x)
theorem mul_zero (x : Int) : x * 0 = 0 := Int.mul_zero x
theorem zero_mul (x : Int) : 0 * x = 0 := (mul_comm 0 x).trans (mul_zero x)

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

end OlympiadArithmetic

namespace Olympiad2001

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

theorem scale_cancel {a b k : Nat} (p : 0<k) (e : k*a=k*b) : a=b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) p)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) p)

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

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem lift_lt {x y z : Nat} (e : x+z<y+z) : x<y := by
  apply nadd_le_cancel z
  rw [Nat.succ_add]
  exact e

theorem difference_pos {x y : Nat} (e : x<y) : 0<y-x :=
  lift_lt (z:=x) (by rw [Nat.zero_add,nsub_add (Nat.le_of_lt e)];exact e)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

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

def run (s : State) : Nat → State
  | 0 => s
  | n+1 => move (run s n)

theorem iterate (s : State) (m n : Nat) : run s (m+n)=run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => change move (run s (m+n))=move (run (run s m) n);rw [ih]

theorem front (s : State) (n : Nat) : run s (n+1)=run (move s) n := by
  rw [Nat.add_comm,iterate];rfl

def spent (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => emptied (run s n)+spent s n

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

theorem gates {p : Prop} [Decidable p] (x : UInt64) :
    (if p then x else 0)=1 ↔ p ∧ x=1 := by
  by_cases a : p
  · rw [take_if a];exact ⟨fun h => ⟨a,h⟩,fun h => h.2⟩
  · rw [skip_if a];exact ⟨fun h => absurd h (by decide),fun h => absurd h.1 a⟩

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

theorem all_clocks (s : Device) (n : Nat) :
    unpackState (repeatSteps s n)=run (unpackState s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unpackState (press (repeatSteps s n))=move (run (unpackState s) n)
    rw [all_cells,ih]

theorem reached {w : Nat} {p q : Pair} (low : value q≤value p)
    (bound : value p<2^w) (i : Nat) (late : ticks w≤i) :
    value (repeatSteps (entry p q) i).y=0 ∧
    Greatest (value p) (value q) (value (repeatSteps (entry p q) i).x) := by
  have a:=timed low bound i late
  rw [←entry_value,←all_clocks] at a
  exact a

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

theorem single_sum (a b : UInt64) :
    value (sum (single a) (single b))=a.toNat+b.toNat := by
  have t:=Nat.lt_trans (fits_sum a b) (by decide : capacity<width*width)
  rw [←one_word a,←one_word b] at t ⊢
  exact sum_sound _ _ t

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

end CoupledFactor
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section

namespace NaturalProof

private theorem assoc (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (congrArg (·+a*b) ih).trans (Nat.mul_add _ _ _).symm

private theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

private theorem powTwo (x : Nat) : x^2=x*x := congrArg (·*x) (Nat.one_mul x)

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

end NaturalProof
namespace DivisorArithmetic
private abbrev measure (p : (_ : Nat) ×' Nat) : Nat := PSigma.casesOn p fun a _ => a
private noncomputable def gcdStep (p : (_ : Nat) ×' Nat)
    (f : (q : (_ : Nat) ×' Nat) → measure q < measure p → Nat) : Nat :=
  PSigma.casesOn (motive := fun v => ((q : (_ : Nat) ×' Nat) → measure q < measure v → Nat) → Nat) p
    (fun a b rec => if h : a=0 then b else rec ⟨b%a,a⟩ (Nat.mod_lt b (Nat.pos_of_ne_zero h))) f
private noncomputable def gcdAt (f a b : Nat) (h : a<f) : Nat :=
  WellFounded.Nat.fix.go (motive:=fun _ => Nat) measure gcdStep f ⟨a,b⟩ h
private theorem zeroAt (f b : Nat) (h : 0<f+1) : gcdAt (f+1) 0 b h=b := rfl
private theorem nextAt (f a b : Nat) (h : a+1<f+1) :
    gcdAt (f+1) (a+1) b h=gcdAt f (b%(a+1)) (a+1)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos a)) (Nat.le_of_lt_succ h)) := rfl
private theorem equalAt (f : Nat) : ∀ a b g (h : a<f) (j : a<g), gcdAt f a b h=gcdAt g a b j := by
  induction f with
  | zero => intro a _ _ h _; exact (Nat.not_lt_zero a h).elim
  | succ f ih =>
    intro a b g h j
    cases g with
    | zero => exact (Nat.not_lt_zero _ j).elim
    | succ g =>
      cases a with
      | zero => rfl
      | succ a => rw [nextAt,nextAt]; apply ih
private theorem standard (a b : Nat) : Nat.gcd a b=gcdAt (a+1) a b (Nat.lt_succ_self a) := by
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  apply equalAt
private theorem zeroGcd (b : Nat) : Nat.gcd 0 b=b := (standard 0 b).trans (zeroAt 0 b (by decide))
private theorem nextGcd (a b : Nat) : Nat.gcd (a+1) b=Nat.gcd (b%(a+1)) (a+1) := by
  rw [standard (a+1) b,nextAt,standard]
  apply equalAt
private theorem dividesBoth (f : Nat) : ∀ a b,a<f → Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  induction f with
  | zero => intro a _ h; exact (Nat.not_lt_zero a h).elim
  | succ f ih =>
    intro a b h; cases a with
    | zero => rw [zeroGcd]; exact ⟨⟨0,rfl⟩,⟨1,(Nat.mul_one _).symm⟩⟩
    | succ a =>
      let d := Nat.gcd (b%(a+1)) (a+1)
      rw [nextGcd]
      obtain ⟨⟨r,rr⟩,⟨s,ss⟩⟩ := ih (b%(a+1)) (a+1)
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos a)) (Nat.le_of_lt_succ h))
      refine ⟨⟨s,ss⟩,⟨s*(b/(a+1))+r,?_⟩⟩
      have e := (NaturalProof.division b (a+1) (Nat.succ_pos a)).symm
      calc b = (a+1)*(b/(a+1))+b%(a+1) := e
           _ = d*s*(b/(a+1))+d*r := (congrArg (fun z => z*(b/(a+1))+b%(a+1)) ss).trans (congrArg (fun z => d*s*(b/(a+1))+z) rr)
           _ = d*(s*(b/(a+1))+r) := by rw [Nat.mul_add,NaturalProof.assoc]
private theorem gcdDvdLeft (a b : Nat) : Nat.gcd a b ∣ a := (dividesBoth _ a b (Nat.lt_succ_self a)).1
private theorem gcdDvdRight (a b : Nat) : Nat.gcd a b ∣ b := (dividesBoth _ a b (Nat.lt_succ_self a)).2
private theorem gcdPos (a : Nat) {b : Nat} (h : 0<b) : 0<Nat.gcd a b := by
  obtain ⟨k,e⟩ := gcdDvdRight a b
  cases t : Nat.gcd a b with
  | zero => rw [t,Nat.zero_mul] at e; exact (Nat.lt_irrefl _ (e ▸ h)).elim
  | succ k => exact Nat.succ_pos _
end DivisorArithmetic
namespace DivisorArithmetic
private theorem divisorLe {a b : Nat} (hb : 0<b) (h : a∣b) : a≤b := by
  obtain ⟨k,e⟩ := h
  cases k with
  | zero => exact (Nat.not_lt_zero _ (e ▸ hb)).elim
  | succ k =>
    rw [e,Nat.mul_succ]
    exact Nat.le_add_left _ _
private theorem factor (a b : Nat) (hb : 0<b) (h : b∣a) : b*(a/b)=a := by
  obtain ⟨k,e⟩ := h
  have t := (NaturalProof.components a b k 0 hb hb ((Nat.add_zero _).trans e.symm)).1
  exact (congrArg (b*·) t).trans e.symm
private theorem scaleR (k x b : Nat) (hk : 0<k) (hb : 0<b) : (k*x)%(k*b)=k*(x%b) := by
  apply (NaturalProof.components _ _ (x/b) (k*(x%b)) (Nat.mul_pos hk hb)
    (Nat.mul_lt_mul_of_pos_left (NaturalProof.remainder_lt _ _ hb) hk) _).2
  rw [NaturalProof.assoc,←Nat.mul_add,NaturalProof.division _ _ hb]
private theorem remDvd {k a b : Nat} (ha : k∣a) (hb : k∣b) (p : 0<a) : k∣b%a := by
  obtain ⟨m,e⟩ := ha; obtain ⟨n,t⟩ := hb
  have pos := e ▸ p
  have pk : 0<k := by cases k with | zero => rw [Nat.zero_mul] at pos; exact pos | succ x => exact Nat.succ_pos _
  have pm : 0<m := by cases m with | zero => exact pos | succ x => exact Nat.succ_pos _
  exact ⟨n%m, by rw [e,t,scaleR _ _ _ pk pm]⟩
private theorem commonAux (f : Nat) : ∀ a b k, a<f → k∣a → k∣b → k∣Nat.gcd a b := by
  induction f with
  | zero => intro a _ _ h _ _; exact (Nat.not_lt_zero a h).elim
  | succ f ih =>
    intro a b k h ka kb; cases a with
    | zero => rw [zeroGcd]; exact kb
    | succ a =>
      rw [nextGcd]
      exact ih _ _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos a)) (Nat.le_of_lt_succ h))
        (remDvd ka kb (Nat.succ_pos a)) ka
private theorem common {a b k : Nat} (ha : k∣a) (hb : k∣b) : k∣Nat.gcd a b :=
  commonAux _ a b k (Nat.lt_succ_self a) ha hb
end DivisorArithmetic
namespace DivisorArithmetic
private theorem preserveRight {n m : Nat} (t : n∣m) (k : Nat) : n*k∣m*k := by
  obtain ⟨r,e⟩ := t; refine ⟨r,?_⟩
  rw [e,NaturalProof.assoc,Nat.mul_comm r k,←NaturalProof.assoc]
private theorem fromZero {n : Nat} (t : 0∣n) : n=0 := by
  obtain ⟨k,e⟩ := t; exact e.trans (Nat.zero_mul k)
private theorem dividesSelf (n : Nat) : n∣n := ⟨1,(Nat.mul_one _).symm⟩
private theorem residueZero {a b : Nat} (h : a∣b) : b%a=0 := by
  obtain ⟨k,e⟩ := h
  cases a with
  | zero => rw [Nat.zero_mul] at e; rw [e]
  | succ a => exact (NaturalProof.components _ _ k 0 (Nat.succ_pos a) (Nat.succ_pos a) ((Nat.add_zero _).trans e.symm)).2
private theorem fromResidue {a b : Nat} (h : b%a=0) : a∣b := by
  cases a with
  | zero =>
    cases b with
    | zero => exact ⟨0,rfl⟩
    | succ b => change (b+1).modCore 0=0 at h; unfold Nat.modCore at h; exact Nat.noConfusion h
  | succ a =>
    have e := (NaturalProof.division b (a+1) (Nat.succ_pos a)).symm
    rw [h,Nat.add_zero] at e; exact ⟨_,e⟩
private noncomputable def decDvd (a b : Nat) : Decidable (a∣b) :=
  if h : b%a=0 then .isTrue (fromResidue h) else .isFalse (fun e => h (residueZero e))
end DivisorArithmetic
local instance (priority := high) (a b : Nat) : Decidable (a∣b) := DivisorArithmetic.decDvd a b
/-! Erdős 441. At 60 the proposed extremal construction has eight elements.
The twelve divisors of 60 are an admissible competing family. -/
namespace LcmFamilies

abbrev admissible (N : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ s.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true ∧
    s.all (fun a => s.all (fun b => decide (Nat.lcm a b ≤ N))) = true

noncomputable def construction (N : Nat) : List Nat :=
  ((List.range N).map Nat.succ).filter fun a =>
    decide (2 * a ^ 2 ≤ N ∨ (2 ∣ a ∧ a ^ 2 ≤ 2 * N))

noncomputable def divisorsOfSixty : List Nat := [1,2,3,4,5,6,10,12,15,20,30,60]

theorem erdos_441 :
    ¬ ∀ N : Nat, 1 ≤ N → ∀ s : List Nat, admissible N s → s.length ≤ (construction N).length := by
  intro h
  have t := h 60 (by decide) divisorsOfSixty (by decide +kernel)
  exact (by decide +kernel : ¬ divisorsOfSixty.length ≤ (construction 60).length) t

end LcmFamilies
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace LcmMonitor
theorem assoc (a b c : Nat) : (a*b)*c=a*(b*c) := NaturalProof.assoc _ _ _
theorem squared (a : Nat) : a^2=a*a := NaturalProof.powTwo _
theorem leftD (a b : Nat) : Nat.gcd a b ∣ a := DivisorArithmetic.gcdDvdLeft _ _
theorem rightD (a b : Nat) : Nat.gcd a b ∣ b := DivisorArithmetic.gcdDvdRight _ _
theorem commonD {a b k : Nat} (ha : k∣a) (hb : k∣b) : k∣Nat.gcd a b := DivisorArithmetic.common ha hb
theorem divisor {a b : Nat} (hb : 0<b) (h : a∣b) : a≤b := DivisorArithmetic.divisorLe hb h
theorem positive (a : Nat) {b : Nat} (h : 0<b) : 0<Nat.gcd a b := DivisorArithmetic.gcdPos a h
theorem attach (a b : Nat) (hb : 0<b) (h : b∣a) : b*(a/b)=a := DivisorArithmetic.factor _ _ hb h
theorem zeroG (b : Nat) : Nat.gcd 0 b=b := DivisorArithmetic.zeroGcd _
theorem selfD (n : Nat) : n∣n := DivisorArithmetic.dividesSelf _
theorem collapse {n : Nat} (h : 0∣n) : n=0 := DivisorArithmetic.fromZero h
theorem scale {a b : Nat} (h : a∣b) (c : Nat) : a*c∣b*c := DivisorArithmetic.preserveRight h _
end LcmMonitor

namespace LcmMonitor
open CoupledFactor
def lcmUpperWord (a b : UInt64) : UInt64 :=
  if a<b then b else a

def lcmLowerWord (a b : UInt64) : UInt64 :=
  if a<b then a else b

def lcmRangeWord (n a : UInt64) : UInt64 :=
  if 0<a then if a≤n then 1 else 0 else 0

def lcmEvenWord (a : UInt64) : UInt64 :=
  if 9223372036854775808*a=0 then 1 else 0

def lcmProposedWord (n a h l : UInt64) : UInt64 :=
  if lcmRangeWord n a=1 then
    if lcmEvenWord a=1 then
      duoOrderedWord h l (duoCarryWord 0 n 0 n) (duoPlusWord n n)
    else if h=0 then if l≤n then if l≤n-l then 1 else 0 else 0 else 0
  else 0

def lcmApartWord (a b h l u v : UInt64) : UInt64 :=
  if a=b then 0 else duoOrderedWord h l u v

def lcmBothWord (old flag : UInt64) : UInt64 :=
  if old=1 then if flag=1 then 1 else 0 else 0

def lcmUseWord (seats live row : UInt64) : UInt64 :=
  if 0<seats then lcmBothWord live row else 0

def lcmAfterWord (seats live row : UInt64) : UInt64 :=
  seats-lcmUseWord seats live row
end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords VietaEngine WordRecoveryBasis

theorem sameD {x y : Nat} (h : x∣y) (k : y∣x) : x=y := by
  cases Nat.eq_zero_or_pos x with
  | inl z => rw [z] at h ⊢; exact (collapse h).symm
  | inr p =>
    cases Nat.eq_zero_or_pos y with
    | inl z => rw [z] at k ⊢; exact collapse k
    | inr q => exact Nat.le_antisymm (divisor q h) (divisor p k)

theorem agreed {x y d : Nat} (h : Greatest x y d) : d=Nat.gcd x y := by
  apply sameD (commonD h.1 h.2.1)
  have f:=h.2.2 1 (Nat.gcd x y)
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one] at f
  exact f (leftD x y) (rightD x y)

theorem swapG (x y : Nat) : Nat.gcd x y=Nat.gcd y x :=
  sameD (commonD (rightD _ _) (leftD _ _)) (commonD (rightD _ _) (leftD _ _))
theorem swapL (x y : Nat) : Nat.lcm x y=Nat.lcm y x := by
  unfold Nat.lcm
  rw [Nat.mul_comm,swapG]

theorem rankCriterion (n x y : Nat) : Nat.lcm x y≤n ↔ x*y≤n*(Nat.gcd x y) := by
  cases Nat.eq_zero_or_pos (Nat.gcd x y) with
  | inl z =>
    have h:=leftD x y
    have k:=rightD x y
    rw [z] at h k
    rw [collapse h,collapse k]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | inr q =>
    have e : Nat.gcd x y*(Nat.lcm x y)=x*y := by
      apply attach _ _ q
      obtain ⟨a,r⟩:=leftD x y
      exact ⟨a*y, (congrArg (·*y) r).trans (assoc _ _ _)⟩
    rw [Nat.mul_comm n]
    constructor
    · intro l
      exact Nat.le_trans (Nat.le_of_eq e.symm) (Nat.mul_le_mul_left _ l)
    · intro l
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq e) l) q

theorem sameL (x : Nat) : Nat.lcm x x=x := by
  cases Nat.eq_zero_or_pos x with
  | inl z => rw [z];rfl
  | inr p =>
    have d : Nat.gcd x x=x := sameD (leftD _ _) (commonD (selfD _) (selfD _))
    apply Nat.eq_of_mul_eq_mul_left p
    unfold Nat.lcm
    rw [d]
    exact attach _ _ p ⟨x,rfl⟩

theorem boundedG (x y : UInt64) : Nat.gcd x.toNat y.toNat<width := by
  cases Nat.eq_zero_or_pos x.toNat with
  | inl z => rw [z,zeroG];exact word_bound _
  | inr p => exact Nat.lt_of_le_of_lt (divisor p (leftD _ _)) (word_bound x)

def registers (x y : UInt64) (t : Nat) : Device :=
  repeatSteps (entry (single (lcmUpperWord x y)) (single (lcmLowerWord x y))) t

theorem held_order (x y : UInt64) :
    (lcmLowerWord x y).toNat≤(lcmUpperWord x y).toNat ∧
    Nat.gcd (lcmUpperWord x y).toNat (lcmLowerWord x y).toNat=Nat.gcd x.toNat y.toNat := by
  unfold lcmLowerWord lcmUpperWord
  by_cases h : x<y
  · rw [take_if h,take_if h]
    exact ⟨Nat.le_of_lt h,swapG _ _⟩
  · rw [skip_if h,skip_if h]
    exact ⟨Nat.le_of_not_gt h,rfl⟩

theorem reached64 (x y : UInt64) {t : Nat} (ht : 2080≤t) :
    value (registers x y t).y=0 ∧ value (registers x y t).x=Nat.gcd x.toNat y.toNat := by
  have order:=held_order x y
  have b : value (single (lcmUpperWord x y))<2^64 := by rw [one_word];exact word_bound _
  have l:=order.1
  rw [←one_word,←one_word] at l
  have r:=reached l b t ht
  have e:=agreed r.2
  rw [one_word,one_word] at e
  exact ⟨r.1,e.trans order.2⟩

def takeG (x y : UInt64) (t : Nat) := (registers x y t).x.2

theorem read64 (x y : UInt64) {t : Nat} (ht : 2080≤t) :
    (takeG x y t).toNat=Nat.gcd x.toNat y.toNat := by
  have e:=(reached64 x y ht).2
  exact (low_read (Nat.lt_of_le_of_lt (Nat.le_of_eq e) (boundedG x y))).trans e

theorem trueProduct (x y : UInt64) :
    value (dot x y 0 0)=x.toNat*y.toNat :=
  (dot_iff x y 0 0).mpr (fits_product x y)

def apart (n x y : UInt64) (t : Nat) : UInt64 :=
  let p:=dot x y 0 0
  let q:=dot n (takeG x y t) 0 0
  lcmApartWord x y p.1 p.2 q.1 q.2

theorem comparePair (n x y : UInt64) {t : Nat} (ht : 2080≤t) :
    apart n x y t=1 ↔ x.toNat≠y.toNat ∧ Nat.lcm x.toNat y.toNat≤n.toNat := by
  unfold apart lcmApartWord
  by_cases h : x=y
  · rw [take_if h]
    exact ⟨fun z=> absurd z (by decide),fun z=> absurd (congrArg UInt64.toNat h) z.1⟩
  · rw [skip_if h]
    have e:=ordered_iff (dot x y 0 0) (dot n (takeG x y t) 0 0)
    rw [trueProduct,trueProduct,read64 x y ht] at e
    have r:=rankCriterion n.toNat x.toNat y.toNat
    exact ⟨fun z=>⟨fun k=>h (UInt64.toNat_inj.mp k),r.mpr (e.mp z)⟩,fun z=>e.mpr (r.mp z.2)⟩

theorem tooEarly :
    apart 3 2 3 0=1 ∧ ¬Nat.lcm 2 3≤3 := by decide +kernel

theorem oneWordConfusion :
    let a : UInt64 := 18446744073709551615
    let b : UInt64 := 18446744073709551614
    (a*b).toNat≤a.toNat ∧ ¬ Nat.lcm a.toNat b.toNat≤a.toNat := by decide +kernel

end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords VietaEngine WordRecoveryBasis
def Proposed (n a : Nat) : Prop := 2*a^2≤n ∨ (2∣a ∧ a^2≤2*n)

theorem atRange (n a : UInt64) :
    lcmRangeWord n a=1 ↔ 1≤a.toNat ∧ a.toNat≤n.toNat := by
  unfold lcmRangeWord
  exact ⟨fun h=>⟨((gates _).mp h).1,((gates _).mp ((gates _).mp h).2).1⟩,
         fun h=>(gates _).mpr ⟨h.1,(gates _).mpr ⟨h.2,rfl⟩⟩⟩

theorem clearParity (x : UInt64) : half*x=0 ↔ 2∣x.toNat := by
  have two : half.toNat*2=width := rfl
  constructor
  · intro h
    have e : (half.toNat*x.toNat)%width=0 :=
      (low_product half x).symm.trans (UInt64.toNat_inj.mpr h)
    obtain ⟨q,f⟩:=rebuild width_pos (half.toNat*x.toNat)
    rw [e,Nat.zero_add,Nat.mul_comm q,←two,assoc] at f
    exact ⟨q,Nat.eq_of_mul_eq_mul_left (by decide : 0<half.toNat) f.symm⟩
  · rintro ⟨q,f⟩
    apply UInt64.toNat_inj.mp
    rw [low_product,f,←assoc,two,Nat.mul_comm width]
    have e:=periods 0 q width width_pos
    rw [Nat.zero_add] at e
    exact e.trans (modSmall width_pos)

theorem testParity (x : UInt64) : lcmEvenWord x=1 ↔ 2∣x.toNat :=
  ⟨fun h=>(clearParity _).mp ((gates _).mp h).1,fun h=>(gates _).mpr ⟨(clearParity _).mpr h,rfl⟩⟩

theorem plusGuard (p : Pair) (n : UInt64) :
    (if p.1=0 then if p.2≤n then if p.2≤n-p.2 then (1:UInt64) else 0 else 0 else 0)=1 ↔
       2*value p≤n.toNat := by
  constructor
  · intro yes
    obtain ⟨hi,yes⟩:=(gates _).mp yes
    obtain ⟨lo,yes⟩:=(gates _).mp yes
    have z:p.2.toNat≤(n-p.2).toNat := ((gates _).mp yes).1
    have low:p.2.toNat≤n.toNat:=lo
    rw [difference _ _ low] at z
    rw [Nat.two_mul,←low_read ((one_iff _).mp hi)]
    exact Nat.le_trans (Nat.add_le_add_right z _) (Nat.le_of_eq (putBack low))
  · intro yes
    rw [Nat.two_mul] at yes
    have h:=Nat.le_trans (Nat.le_add_right _ _) yes
    have b:=Nat.lt_of_le_of_lt h (word_bound n)
    have e:=low_read b
    rw [←e] at h yes
    apply (gates _).mpr
    refine ⟨(one_iff _).mpr b,(gates _).mpr ⟨h,(gates _).mpr ⟨?_,rfl⟩⟩⟩
    change p.2.toNat≤(n-p.2).toNat
    rw [difference _ _ h]
    exact CoinArithmetic.nadd_le_cancel _ (Nat.le_trans yes (Nat.le_of_eq (putBack h).symm))

theorem evenRule (n a : Nat) (k : 2∣a) : Proposed n a ↔ a^2≤2*n := by
  constructor
  · intro h
    cases h with
    | inr e => exact e.2
    | inl e =>
      rw [Nat.two_mul] at e
      rw [Nat.two_mul]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e (Nat.le_add_right _ _))
  · intro h; exact Or.inr ⟨k,h⟩

def selected (n a : UInt64) :=
  let p:=dot a a 0 0
  lcmProposedWord n a p.1 p.2

theorem proposedExact (n a : UInt64) :
    selected n a=1 ↔ (1≤a.toNat ∧ a.toNat≤n.toNat) ∧ Proposed n.toNat a.toNat := by
  have inner :
      (if lcmEvenWord a=1 then
        duoOrderedWord (dot a a 0 0).1 (dot a a 0 0).2 (duoCarryWord 0 n 0 n) (duoPlusWord n n)
      else if (dot a a 0 0).1=0 then if (dot a a 0 0).2≤n then
        if (dot a a 0 0).2≤n-(dot a a 0 0).2 then (1:UInt64) else 0 else 0 else 0)=1 ↔
      Proposed n.toNat a.toNat := by
    by_cases h : lcmEvenWord a=1
    · rw [take_if h]
      have r:=ordered_iff (dot a a 0 0) (sum (single n) (single n))
      rw [trueProduct,single_sum,←squared,←Nat.two_mul] at r
      exact r.trans (evenRule _ _ ((testParity _).mp h)).symm
    · rw [skip_if h]
      have r:=plusGuard (dot a a 0 0) n
      rw [trueProduct,←squared] at r
      constructor
      · intro w; exact Or.inl (r.mp w)
      · intro w
        cases w with
        | inl v => exact r.mpr v
        | inr v => exact absurd ((testParity _).mpr v.1) h
  exact ⟨fun h=>⟨(atRange _ _).mp ((gates _).mp h).1,inner.mp ((gates _).mp h).2⟩,
         fun h=>(gates _).mpr ⟨(atRange _ _).mpr h.1,inner.mpr h.2⟩⟩
end LcmMonitor

namespace LcmMonitor
variable {α β : Type}

theorem consMem {a b : α} {l : List α} : b∈(a::l) ↔ b=a ∨ b∈l := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ k => exact Or.inr k
  · intro h
    cases h with
    | inl t => rw [t];exact .head _
    | inr t => exact .tail _ t

theorem distinct {a : α} {l : List α} :
    (a::l).Nodup ↔ (∀x∈l,a≠x) ∧ l.Nodup := by
  constructor
  · intro h; cases h with | cons a b => exact ⟨a,b⟩
  · intro h; exact .cons h.1 h.2

theorem bothB (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
  cases a with
  | true => exact ⟨fun h=>⟨rfl,h⟩,fun h=>h.2⟩
  | false => exact ⟨fun h=> (nomatch h),fun h=>nomatch h.1⟩

theorem allB (l : List α) (p : α → Bool) : l.all p=true ↔ ∀a∈l,p a=true := by
  induction l with
  | nil => exact ⟨fun _ _ h=> (nomatch h),fun _=>rfl⟩
  | cons a l ih =>
    refine (bothB (p a) (l.all p)).trans ?_
    constructor
    · intro h x h'
      cases h' with
      | head => exact h.1
      | tail _ t => exact ih.mp h.2 _ t
    · intro h
      exact ⟨h a (.head _),ih.mpr (fun x hx=>h x (.tail _ hx))⟩

theorem counted {x : α} {xs : List α} (e : x∈xs) :
    ∃ ys : List α, ys.length+1=xs.length ∧ (∀y∈ys,y∈xs) ∧ ∀y∈xs,y≠x → y∈ys := by
  induction xs with
  | nil => nomatch e
  | cons a l ih =>
    cases e with
    | head =>
      refine ⟨l,rfl,fun _ h=>.tail _ h,?_⟩
      intro y h n
      exact (consMem.mp h).elim (fun k=>absurd k n) id
    | tail _ t =>
      obtain ⟨ys,h,f,g⟩:=ih t
      refine ⟨a::ys,congrArg Nat.succ h,?_,?_⟩
      · intro y k
        exact consMem.mpr ((consMem.mp k).imp id (f y))
      · intro y k n
        exact consMem.mpr ((consMem.mp k).imp id (fun e=>g y e n))

theorem enough {l b : List α} (h : l.Nodup) (f : ∀x∈l,x∈b) : l.length≤b.length := by
  induction l generalizing b with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ys,e,_,k⟩:=counted (f a (.head _))
    obtain ⟨d,r⟩:=distinct.mp h
    rw [←e]
    exact Nat.succ_le_succ (ih r (fun x hx=>k x (f x (.tail _ hx)) (Ne.symm (d x hx))))

theorem imageMem (f : α → β) (xs : List α) (y : β) :
    y∈xs.map f ↔ ∃ x∈xs, y=f x := by
  induction xs with
  | nil => exact ⟨fun h=> (nomatch h),fun ⟨_,h,_⟩=>nomatch h⟩
  | cons x l ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨_,.head _,rfl⟩
      | tail _ v =>
        obtain ⟨t,z,k⟩:=ih.mp v
        exact ⟨_,.tail _ z,k⟩
    · rintro ⟨t,z,k⟩
      cases z with
      | head => exact consMem.mpr (Or.inl k)
      | tail _ v => exact .tail _ (ih.mpr ⟨_,v,k⟩)

theorem shiftFresh (xs : List Nat) (d : xs.Nodup) : (xs.map Nat.succ).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨a,b⟩:=distinct.mp d
    refine .cons ?_ (ih b)
    intro k h eq
    obtain ⟨v,e,r⟩:=(imageMem _ _ _).mp h
    exact a v e (Nat.succ.inj (eq.trans r))

theorem runSize (n : Nat) (l : List Nat) : (List.range.loop n l).length=n+l.length := by
  induction n generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (n::l)

theorem runFresh (n : Nat) (l : List Nat) (h : ∀a∈l,n≤a) (d : l.Nodup) :
    (List.range.loop n l).Nodup := by
  induction n generalizing l with
  | zero => exact d
  | succ n ih =>
    apply ih (n::l)
    · intro x r;cases r with
      | head => exact Nat.le_refl _
      | tail _ e => exact Nat.le_trans (Nat.le_succ _) (h x e)
    · exact .cons (fun x hx=>Nat.ne_of_lt (h x hx)) d

theorem runMem (n x : Nat) (l : List Nat) :
    x∈List.range.loop n l ↔ x<n ∨ x∈l := by
  induction n generalizing l with
  | zero => exact ⟨Or.inr,fun h=>h.elim (fun t=>absurd t (Nat.not_lt_zero _)) id⟩
  | succ n ih =>
    refine (ih (n::l)).trans ?_
    constructor
    · intro h
      cases h with
      | inl p => exact Or.inl (Nat.lt_succ_of_lt p)
      | inr p =>
        cases p with
        | head => exact Or.inl (Nat.lt_succ_self _)
        | tail _ k => exact Or.inr k
    · intro h
      cases h with
      | inl p =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with
        | inl e => exact Or.inr (consMem.mpr (Or.inl e))
        | inr e => exact Or.inl e
      | inr p => exact Or.inr (.tail _ p)

theorem mapSize (f : α → β) (xs : List α) : (xs.map f).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def universeOf (n : Nat) := (List.range n).map Nat.succ

theorem universeSize (n : Nat) : (universeOf n).length=n :=
  (mapSize _ _).trans (runSize n [])

theorem universeFresh (n : Nat) : (universeOf n).Nodup :=
  shiftFresh _ (runFresh _ [] (fun _ e=>nomatch e) .nil)

theorem universeMem (n x : Nat) : x∈universeOf n ↔ 1≤x ∧ x≤n := by
  refine (imageMem Nat.succ (List.range n) x).trans ?_
  constructor
  · rintro ⟨a,m,e⟩
    rw [e]
    exact ⟨Nat.succ_pos _,((runMem _ _ []).mp m).elim id (fun k=>nomatch k)⟩
  · intro h
    cases x with
    | zero => exact absurd h.1 (Nat.not_lt_zero _)
    | succ x => exact ⟨x,(runMem n x []).mpr (Or.inl h.2),rfl⟩

end LcmMonitor

namespace LcmMonitor
open LcmFamilies

def Legal (n : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ (∀x∈xs,1≤x ∧ x≤n) ∧ ∀x∈xs,∀y∈xs,Nat.lcm x y≤n

theorem admissibleIff (n : Nat) (xs : List Nat) : admissible n xs ↔ Legal n xs := by
  constructor
  · intro h
    refine ⟨h.1,fun x hx=>of_decide_eq_true ((allB _ _).mp h.2.1 x hx),?_⟩
    intro x hx y hy; exact of_decide_eq_true ((allB _ _).mp ((allB _ _).mp h.2.2 x hx) y hy)
  · intro h
    exact ⟨h.1,(allB _ _).mpr (fun x hx=>decide_eq_true (h.2.1 x hx)),
      (allB _ _).mpr (fun x hx=>(allB _ _).mpr (fun y hy=>decide_eq_true (h.2.2 x hx y hy)))⟩

theorem legalHead (n a : Nat) (xs : List Nat) :
    Legal n (a::xs) ↔ Legal n xs ∧ (1≤a ∧ a≤n) ∧ ∀x∈xs,a≠x ∧ Nat.lcm a x≤n := by
  constructor
  · rintro ⟨d,r,f⟩
    obtain ⟨z,k⟩:=distinct.mp d
    exact ⟨⟨k,fun x h=>r x (.tail _ h),fun x h y e=>f x (.tail _ h) y (.tail _ e)⟩,
      r a (.head _),fun x h=>⟨z x h,f a (.head _) x (.tail _ h)⟩⟩
  · rintro ⟨⟨d,r,f⟩,v,w⟩
    refine ⟨.cons (fun x h=>(w x h).1) d,?_,?_⟩
    · intro x h
      cases h with
      | head => exact v
      | tail _ z => exact r x z
    · intro x h y e
      cases h with
      | head =>
        cases e with
        | head => rw [sameL];exact v.2
        | tail _ z => exact (w y z).2
      | tail _ k =>
        cases e with
        | head => rw [swapL];exact (w x k).2
        | tail _ z => exact f x k y z

theorem lengthAtMost {n : Nat} {xs : List Nat} (h : Legal n xs) : xs.length≤n :=
  Nat.le_trans (enough (b:=universeOf n) h.1 (fun x k=>(universeMem n x).mpr (h.2.1 x k)))
    (Nat.le_of_eq (universeSize n))

theorem squareCancel {a b : Nat} (h : a*a≤b*b) : a≤b := by
  apply Nat.le_of_not_gt
  intro t
  have p := Nat.lt_of_le_of_lt (Nat.zero_le _) t
  exact Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt t))
    (Nat.mul_lt_mul_of_pos_left t p))

theorem fourFactors (a b : Nat) : a*b*(a*b)=a^2*b^2 := by
  rw [squared,squared,assoc,←assoc b a b,Nat.mul_comm b a,assoc a b b,←assoc]

theorem mixed {n a b : Nat} (x : 2*a^2≤n) (y : b^2≤2*n) : a*b≤n := by
  apply squareCancel
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  rw [fourFactors,←assoc,←assoc,Nat.mul_comm 2 n,assoc n 2 n]
  exact Nat.mul_le_mul x y

theorem aBound {n a : Nat} (x : Proposed n a) : a^2≤2*n := by
  cases x with
  | inl t =>
    rw [Nat.two_mul] at t
    rw [Nat.two_mul]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans t (Nat.le_add_right _ _))
  | inr t => exact t.2

theorem oneLimit {n x y : Nat} (p : 0<y) (h : x*y≤n) : Nat.lcm x y≤n := by
  apply (rankCriterion _ _ _).mpr
  exact Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_le_mul_left _ (positive _ p)))

theorem proposedPairs {n a b : Nat} (p : 1≤b) (x : Proposed n a) (y : Proposed n b) :
    Nat.lcm a b≤n := by
  cases x with
  | inl t => exact oneLimit p (mixed t (aBound y))
  | inr t =>
    cases y with
    | inl u =>
      apply oneLimit p
      rw [Nat.mul_comm]
      exact mixed u t.2
    | inr u =>
      have d:=divisor (positive _ p) (commonD t.1 u.1)
      apply (rankCriterion _ _ _).mpr
      have l : a*b≤2*n := squareCancel (Nat.le_trans (Nat.le_of_eq (fourFactors a b)) (Nat.mul_le_mul t.2 u.2))
      rw [Nat.mul_comm 2 n] at l
      exact Nat.le_trans l (Nat.mul_le_mul_left _ d)

theorem filtered {α : Type} (p : α → Bool) (l : List α) (a : α) :
    a∈l.filter p ↔ a∈l ∧ p a=true := by
  induction l with
  | nil => exact ⟨fun h=> (nomatch h),fun h=>nomatch h.1⟩
  | cons x l ih =>
    by_cases h : p x=true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro t
        cases t with
        | head => exact ⟨.head _,h⟩
        | tail _ r => exact ⟨.tail _ (ih.mp r).1,(ih.mp r).2⟩
      · rintro ⟨e,k⟩
        cases e with
        | head => exact .head _
        | tail _ r => exact .tail _ (ih.mpr ⟨r,k⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro t; exact ⟨.tail _ (ih.mp t).1,(ih.mp t).2⟩
      · rintro ⟨e,k⟩
        cases e with
        | head => exact absurd k h
        | tail _ r => exact ih.mpr ⟨r,k⟩

theorem filteredFresh {α : Type} (p : α → Bool) {l : List α} (e : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨d,t⟩:=distinct.mp e
    by_cases h : p x=true
    · rw [List.filter_cons_of_pos h]
      exact .cons (fun a z=>d a ((filtered _ _ _).mp z).1) (ih t)
    · rw [List.filter_cons_of_neg h]; exact ih t

theorem decideCorrect (p : Prop) (e : Decidable p) : @decide p e=true ↔ p :=
  ⟨@of_decide_eq_true p e,@decide_eq_true p e⟩

theorem inPlan (n x : Nat) : x∈construction n ↔ (1≤x ∧ x≤n) ∧ Proposed n x := by
  unfold construction
  constructor
  · intro a
    obtain ⟨e,k⟩:=(filtered _ _ _).mp a
    exact ⟨(universeMem _ _).mp e,(decideCorrect _ _).mp k⟩
  · intro h
    exact (filtered _ _ _).mpr ⟨(universeMem _ _).mpr h.1,(decideCorrect _ _).mpr h.2⟩

theorem constructionIsAdmissible (n : Nat) : admissible n (construction n) := by
  apply (admissibleIff _ _).mpr
  refine ⟨filteredFresh _ (universeFresh _),fun x h=>((inPlan n x).mp h).1,?_⟩
  intro x h y t
  have k:=(inPlan n y).mp t
  exact proposedPairs k.1.1 ((inPlan n x).mp h).2 k.2

theorem machineMembership (n x : UInt64) :
    selected n x=1 ↔ x.toNat∈construction n.toNat := (proposedExact n x).trans (inPlan _ _).symm

theorem sizeAtSixty : (construction 60).length=8 ∧ divisorsOfSixty.length=12 ∧
    admissible 60 divisorsOfSixty := by decide +kernel

end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords

def Reads {R : Type} (plus : R → R → R) (balance paid : R) (record : R × R) :=
  record.2=paid ∧ plus record.1 record.2=balance

theorem singleReceipt {R : Type} {plus : R → R → R}
    (cancel : ∀u v w, plus u w=plus v w → u=v)
    {initial fee : R} {p q : R × R}
    (h : Reads plus initial fee p) (e : Reads plus initial fee q) : p=q := by
  have a:=h.1.trans e.1.symm
  have k:=h.2.trans e.2.symm
  rw [a] at k
  exact Prod.ext (cancel _ _ _ k) a

abbrev Meter := UInt64 × UInt64
def observe (s : Meter) : Nat × Nat := (s.1.toNat,s.2.toNat)
def gate (s : Nat × Nat) (r : Nat) := (0<s.1 ∧ s.2=1 ∧ r=1)
def debit (s : Nat × Nat) (r : Nat) :=
  if 0<s.1 then (if s.2=1 then (if r=1 then 1 else 0) else 0) else (0:Nat)

def charge (s : Nat × Nat) (r : Nat) := (s.1-debit s r,debit s r)
def law (s : Nat × Nat) (r : Nat) := Reads Nat.add s.1 (debit s r)
def feed (s : Meter) (r : UInt64) : Meter :=
  (lcmAfterWord s.1 s.2 r,lcmUseWord s.1 s.2 r)

theorem naturalGate (s : Nat × Nat) (r : Nat) : debit s r=1 ↔ gate s r := by
  unfold debit gate
  by_cases a : 0<s.1
  · rw [take_if a]
    by_cases b : s.2=1
    · rw [take_if b]
      by_cases c : r=1
      · rw [take_if c]; exact ⟨fun _=>⟨a,b,c⟩,fun _=>rfl⟩
      · rw [skip_if c]; exact ⟨fun k=>absurd k (by decide),fun k=>absurd k.2.2 c⟩
    · rw [skip_if b]; exact ⟨fun k=>absurd k (by decide),fun k=>absurd k.2.1 b⟩
  · rw [skip_if a]; exact ⟨fun k=>absurd k (by decide),fun k=>absurd k.1 a⟩

theorem naturalBit (s : Nat × Nat) (r : Nat) : debit s r=0 ∨ debit s r=1 := by
  unfold debit
  by_cases a : 0<s.1
  · rw [take_if a]
    by_cases b : s.2=1
    · rw [take_if b]
      by_cases c : r=1
      · rw [take_if c]; exact Or.inr rfl
      · rw [skip_if c]; exact Or.inl rfl
    · rw [skip_if b]; exact Or.inl rfl
  · rw [skip_if a]; exact Or.inl rfl

theorem feeFits (s : Nat × Nat) (r : Nat) : debit s r≤s.1 := by
  cases naturalBit s r with
  | inl z => rw [z];exact Nat.zero_le _
  | inr z => rw [z];exact ((naturalGate _ _).mp z).1

theorem conserve (s : Nat × Nat) (r : Nat) : law s r (charge s r) :=
  ⟨rfl,WordRecoveryBasis.putBack (feeFits _ _)⟩

theorem actualIff (s : Nat × Nat) (r : Nat) (v : Nat × Nat) : law s r v ↔ v=charge s r := by
  constructor
  · intro h
    exact singleReceipt (plus:=Nat.add) (fun _ _ _ e=>Nat.le_antisymm (CoinArithmetic.nadd_le_cancel _ (Nat.le_of_eq e)) (CoinArithmetic.nadd_le_cancel _ (Nat.le_of_eq e.symm))) h (conserve s r)
  · intro e;rw [e];exact conserve _ _

theorem used (s : Meter) (r : UInt64) :
    (lcmUseWord s.1 s.2 r).toNat=debit (observe s) r.toNat := by
  unfold lcmUseWord lcmBothWord debit
  by_cases a : 0<s.1
  · rw [take_if a,take_if (show 0<(observe s).1 from a)]
    by_cases b : s.2=1
    · rw [take_if b,take_if (show (observe s).2=1 from UInt64.toNat_inj.mpr b)]
      by_cases c : r=1
      · rw [take_if c,take_if (show r.toNat=1 from UInt64.toNat_inj.mpr c)];rfl
      · rw [skip_if c,skip_if (show r.toNat≠1 from fun e=>c (UInt64.toNat_inj.mp e))];rfl
    · rw [skip_if b,skip_if (show (observe s).2≠1 from fun e=>b (UInt64.toNat_inj.mp e))];rfl
  · rw [skip_if a,skip_if (show ¬0<(observe s).1 from a)];rfl

theorem physicalFee (s : Meter) (r : UInt64) :
    law (observe s) r.toNat (observe (feed s r)) := by
  have b : (lcmUseWord s.1 s.2 r).toNat≤s.1.toNat := Nat.le_trans (Nat.le_of_eq (used _ _)) (feeFits _ _)
  exact ⟨used s r,(congrArg (·+(lcmUseWord s.1 s.2 r).toNat) (difference _ _ b)).trans
    (WordRecoveryBasis.putBack b)⟩

theorem exactCharge (s : Meter) (r : UInt64) :
    observe (feed s r)=charge (observe s) r.toNat := (actualIff _ _ _).mp (physicalFee _ _)

theorem inspect (s : Meter) (r : UInt64) :
    (feed s r).2=1 ↔ 0<s.1.toNat ∧ s.2=1 ∧ r=1 := by
  constructor
  · intro h
    have e:=(used s r).symm.trans (UInt64.toNat_inj.mpr h)
    obtain ⟨a,b,c⟩:=(naturalGate _ _).mp e
    exact ⟨a,UInt64.toNat_inj.mp b,UInt64.toNat_inj.mp c⟩
  · rintro ⟨a,b,c⟩
    exact UInt64.toNat_inj.mp ((used s r).trans ((naturalGate _ _).mpr
      ⟨a,UInt64.toNat_inj.mpr b,UInt64.toNat_inj.mpr c⟩))

theorem reverseCount (s : Meter) (r : UInt64) :
    (feed s r).1+(feed s r).2=s.1 := by
  have h : (feed s r).1.toNat+(feed s r).2.toNat=s.1.toNat := (physicalFee s r).2
  apply UInt64.toNat_inj.mp
  rw [word_plus,h]
  exact WordRecoveryBasis.modSmall (word_bound _)

theorem resetLoss : feed (4,1) 0=feed (4,0) 0 ∧ feed (0,1) 1=feed (0,0) 1 ∧
    feed (1,1) 1≠feed (1,0) 1 := by decide +kernel

theorem movedBack (s : Meter) (r : UInt64) (v : (feed s r).2=1) :
    s=((feed s r).1+1,1) := by
  have f:=reverseCount s r
  rw [v] at f
  exact Prod.ext f.symm ((inspect _ _).mp v).2.1

def signal (s : Meter) (u : Nat → UInt64) := trajectory feed s u
def total (s : Meter) (u : Nat → UInt64) : Nat → Nat
  | 0 => 0
  | n+1 => total s u n+(signal s u (n+1)).2.toNat

theorem whole (s : Meter) (u : Nat → UInt64) (t : Nat) :
    observe (signal s u t)=trajectory charge (observe s) (fun n=>(u n).toNat) t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    change observe (feed (signal s u n) (u n))=charge _ _
    rw [exactCharge,ih]

theorem coupled (s : Meter) (u : Nat → UInt64) (z : Nat → Nat × Nat) :
    (z 0=observe s ∧ ∀n,law (z n) (u n).toNat (z (n+1))) ↔
    ∀n,z n=observe (signal s u n) := by
  constructor
  · rintro ⟨i,k⟩ n
    induction n with
    | zero => exact i
    | succ n ih =>
      rw [(actualIff _ _ _).mp (k n),ih]
      exact (exactCharge _ _).symm
  · intro h
    refine ⟨h 0,?_⟩
    intro n;rw [h n,h (n+1)]
    exact physicalFee _ _

theorem cumulative (s : Meter) (u : Nat → UInt64) (n : Nat) :
    (signal s u n).1.toNat+total s u n=s.1.toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (signal s u (n+1)).1.toNat+(signal s u (n+1)).2.toNat=(signal s u n).1.toNat :=
      (physicalFee (signal s u n) (u n)).2
    rw [total,Nat.add_comm (total s u n),←Nat.add_assoc,e,ih]

theorem unboundedClock (s : Meter) (u : Nat → UInt64) (n : Nat) :
    total s u n<width :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (cumulative s u n))) (word_bound _)

end LcmMonitor

namespace LcmMonitor
open CoupledFactor LcmFamilies

def row (n x : UInt64) (t : Nat) : List UInt64 → UInt64
  | [] => lcmRangeWord n x
  | y::ys => lcmBothWord (row n x t ys) (apart n x y t)

theorem both (u v : UInt64) : lcmBothWord u v=1 ↔ u=1 ∧ v=1 := by
  unfold lcmBothWord
  exact ⟨fun h=>⟨((gates _).mp h).1,((gates _).mp ((gates _).mp h).2).1⟩,
         fun h=>(gates _).mpr ⟨h.1,(gates _).mpr ⟨h.2,rfl⟩⟩⟩

def numbers (xs : List UInt64) : List Nat := xs.map UInt64.toNat

theorem rowRead (n x : UInt64) {t : Nat} (h : 2080≤t) (l : List UInt64) :
    row n x t l=1 ↔ (1≤x.toNat ∧ x.toNat≤n.toNat) ∧
       ∀y∈numbers l,x.toNat≠y ∧ Nat.lcm x.toNat y≤n.toNat := by
  induction l with
  | nil =>
    exact ⟨fun k=>⟨(atRange _ _).mp k,fun _ e=>nomatch e⟩,fun k=>(atRange _ _).mpr k.1⟩
  | cons a l ih =>
    rw [row]
    refine (both _ _).trans ?_
    constructor
    · rintro ⟨e,z⟩
      obtain ⟨f,g⟩:=ih.mp e
      refine ⟨f,?_⟩
      intro y k
      cases k with
      | head => exact (comparePair _ _ _ h).mp z
      | tail _ r => exact g y r
    · rintro ⟨f,g⟩
      exact ⟨ih.mpr ⟨f,fun y k=>g y (.tail _ k)⟩,(comparePair _ _ _ h).mpr (g _ (.head _))⟩

def meter (n : UInt64) (t : Nat) : List UInt64 → Meter
  | [] => (n,1)
  | x::xs => feed (meter n t xs) (row n x t xs)

theorem tally (n : UInt64) (t : Nat) (xs : List UInt64) (h : (meter n t xs).2=1) :
    (meter n t xs).1.toNat+xs.length=n.toNat := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    rw [meter] at h ⊢
    have e:=(inspect _ _).mp h
    have b : (feed (meter n t l) (row n x t l)).1.toNat+
      (feed (meter n t l) (row n x t l)).2.toNat=(meter n t l).1.toNat := (physicalFee _ _).2
    rw [h] at b
    change (feed (meter n t l) (row n x t l)).1.toNat+1=(meter n t l).1.toNat at b
    change (feed _ _).1.toNat + (l.length+1)=_
    rw [Nat.add_comm l.length,←Nat.add_assoc,b]
    exact ih e.2.1

theorem remaining (n : UInt64) (t : Nat) (xs : List UInt64)
    (h : (meter n t xs).2=1) (p : xs.length<n.toNat) :
    0<(meter n t xs).1.toNat := by
  have b:=tally n t xs h
  rw [←b] at p
  apply WilsonWords.cancel_strict (c:=xs.length)
  rw [Nat.zero_add]
  exact p

theorem monitorIff (n : UInt64) {t : Nat} (h : 2080≤t) (xs : List UInt64) :
    (meter n t xs).2=1 ↔ Legal n.toNat (numbers xs) := by
  induction xs with
  | nil => exact ⟨fun _=>⟨.nil,(fun _ e=>nomatch e),fun _ e=>nomatch e⟩,fun _=>rfl⟩
  | cons x l ih =>
    rw [meter]
    refine (inspect _ _).trans (Iff.trans ?_ (legalHead n.toNat x.toNat (numbers l)).symm)
    constructor
    · rintro ⟨_,v,k⟩
      exact ⟨ih.mp v,(rowRead n x h l).mp k⟩
    · intro v
      have c:=lengthAtMost ((legalHead _ _ _).mpr v)
      change (numbers l).length+1≤n.toNat at c
      unfold numbers at c
      rw [mapSize] at c
      have k:=ih.mpr v.1
      exact ⟨remaining n t l k c,k,(rowRead n x h l).mpr v.2⟩

theorem monitorExact (n : UInt64) {t : Nat} (h : 2080≤t) (xs : List UInt64) :
    (meter n t xs).2=1 ↔ admissible n.toNat (numbers xs) :=
  (monitorIff n h xs).trans (admissibleIff _ _).symm

def tape (xs : Nat → UInt64) : Nat → List UInt64
  | 0 => []
  | k+1 => xs k::tape xs k

theorem tapeSize (xs : Nat → UInt64) (k : Nat) : (tape xs k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

def commands (n : UInt64) (t : Nat) (xs : Nat → UInt64) (k : Nat) :=
  row n (xs k) t (tape xs k)

theorem stream (n : UInt64) (t : Nat) (xs : Nat → UInt64) (k : Nat) :
    signal (n,1) (commands n t xs) k=meter n t (tape xs k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun s=>feed s (commands n t xs k)) ih

theorem streamIff (n : UInt64) {t : Nat} (h : 2080≤t) (xs : Nat → UInt64) (k : Nat) :
    (signal (n,1) (commands n t xs) k).2=1 ↔ admissible n.toNat (numbers (tape xs k)) := by
  rw [stream];exact monitorExact _ h _

theorem allSpent (n : UInt64) (t : Nat) (xs : Nat → UInt64) {k : Nat} (p : n.toNat<k) :
    (signal (n,1) (commands n t xs) k).2≠1 := by
  rw [stream]
  intro e
  have b:=tally _ _ _ e
  rw [tapeSize] at b
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq b)) p

theorem frozen {s : Meter} (h : s.2≠1) (r : UInt64) : feed s r=(s.1,0) := by
  have e : lcmUseWord s.1 s.2 r=0 := by
    unfold lcmUseWord lcmBothWord
    rw [skip_if h]
    by_cases q : 0<s.1
    · rw [take_if q]
    · rw [skip_if q]
  have a:= (physicalFee s r).2
  change (feed s r).1.toNat+(lcmUseWord s.1 s.2 r).toNat=s.1.toNat at a
  rw [e] at a
  exact Prod.ext (UInt64.toNat_inj.mp a) e

theorem atSixty {t : Nat} (h : 2080≤t) :
    meter 60 t [1,2,3,4,5,6,10,12,15,20,30,60]=(48,1) := by
  let l : List UInt64 := [1,2,3,4,5,6,10,12,15,20,30,60]
  have v : (meter 60 t l).2=1 := (monitorExact _ h _).mpr sizeAtSixty.2.2
  have b : (meter 60 t l).1.toNat+l.length=(48:UInt64).toNat+l.length:=tally 60 t l v
  exact Prod.ext (UInt64.toNat_inj.mp (Nat.le_antisymm (CoinArithmetic.nadd_le_cancel _ (Nat.le_of_eq b))
    (CoinArithmetic.nadd_le_cancel _ (Nat.le_of_eq b.symm)))) v

theorem contrast {t : Nat} (h : 2080≤t) :
    (meter 60 t [7,10]).2≠1 ∧ (meter 60 t [1,1]).2≠1 ∧ (meter 0 t [1]).2≠1 :=
  ⟨fun p=>absurd ((monitorExact _ h _).mp p) (by decide +kernel),
   fun p=>absurd ((monitorExact _ h _).mp p) (by decide +kernel),
   fun p=>absurd ((monitorExact _ h _).mp p) (by decide +kernel)⟩

end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords VietaEngine

theorem registerLaw (x y : UInt64) (t : Nat) :
    unpackState (registers x y t) =
       run (seed (lcmUpperWord x y).toNat (lcmLowerWord x y).toNat) t := by
  unfold registers
  rw [all_clocks,entry_value,one_word,one_word]

theorem shortcut (x y : UInt64) {i t : Nat}
    (halt : value (registers x y i).y=0) (later : i≤t) :
    takeG x y i=takeG x y t := by
  have z:(unpackState (registers x y i)).y=0:=halt
  rw [registerLaw] at z
  have e:=stability z later
  rw [←registerLaw,←registerLaw] at e
  exact congrArg Prod.snd (exact_value (p:=(registers x y i).x) (q:=(registers x y t).x)
    (congrArg Cell.x e.symm))

theorem doneRead (x y : UInt64) {t : Nat} (halt : value (registers x y t).y=0) :
    (takeG x y t).toNat=Nat.gcd x.toNat y.toNat := by
  rw [shortcut _ _ halt (Nat.le_add_right t 2080)]
  exact read64 _ _ (Nat.le_add_left _ _)

theorem earlyCompare (n x y : UInt64) {t : Nat} (halt : value (registers x y t).y=0) :
    apart n x y t=1 ↔ x.toNat≠y.toNat ∧ Nat.lcm x.toNat y.toNat≤n.toNat := by
  have e : apart n x y t=apart n x y (t+2080) := by
    unfold apart;rw [shortcut _ _ halt (Nat.le_add_right t 2080)]
  rw [e];exact comparePair _ _ _ (Nat.le_add_left _ _)

theorem exactDeadline (t : Nat) :
    (∀x y,value (registers x y t).y=0) ↔ 2080≤t := by
  constructor
  · intro h
    obtain ⟨u,v,c,_,f,_⟩:=two_extremes 62
    have d : u=maximum.toNat := Nat.succ.inj c
    rw [d] at f
    apply (f t).mp
    have z:(unpackState (registers maximum 1 t)).y=0:=h _ _
    rw [registerLaw] at z
    exact z
  · intro h x y;exact (reached64 x y h).1

theorem terminalWitness (t : Nat) :
    value (registers VietaEngine.maximum 18446744073709551614 t).y=0 ↔ 2080≤t := by
  obtain ⟨u,v,c,d,_,f⟩:=two_extremes 62
  have e : u=VietaEngine.maximum.toNat := Nat.succ.inj c
  rw [e] at f d
  have k : v=(18446744073709551614:UInt64).toNat := Nat.succ.inj d
  rw [k] at f
  change (unpackState (registers VietaEngine.maximum 18446744073709551614 t)).y=0 ↔ _
  rw [registerLaw]
  exact f t

end LcmMonitor

namespace LcmMonitor
open LcmFamilies

def Boundary (n k : Nat) := 2*k^2≤n ∧ n<2*(k+1)^2
def HalfUp (k j : Nat) := k≤j+j ∧ j+j≤k+1

theorem growing (a : Nat) : a≤a^2 := by
  rw [squared]
  cases a with
  | zero => exact Nat.zero_le _
  | succ a => exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_pos a))

theorem seek (n t : Nat) (h : n<2*(t+1)^2) : ∃k, Boundary n k := by
  induction t with
  | zero => exact ⟨0,Nat.zero_le _,h⟩
  | succ t ih =>
    cases Nat.lt_or_ge n (2*(t+1)^2) with
    | inl c => exact ih c
    | inr c => exact ⟨t+1,c,h⟩

theorem boundaryExists (n : Nat) : ∃ k, Boundary n k := by
  apply seek n n
  rw [Nat.two_mul]
  exact Nat.le_trans (growing _) (Nat.le_add_right _ _)

theorem halfExists (k : Nat) : ∃ j, HalfUp k j := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,Nat.le_succ _⟩
  | succ k ih =>
    obtain ⟨j,l,r⟩:=ih
    cases Nat.eq_or_lt_of_le l with
    | inl q =>
      refine ⟨j+1,?_⟩
      unfold HalfUp
      rw [q,Nat.succ_add]
      exact ⟨Nat.le_succ _,Nat.le_refl _⟩
    | inr q => exact ⟨j,q,Nat.le_trans r (Nat.le_succ _)⟩

theorem through {n k : Nat} (e : Boundary n k) (v : Nat) : 2*v^2≤n ↔ v≤k := by
  constructor
  · intro l
    apply Nat.le_of_not_gt
    intro h
    have q:=Nat.mul_self_le_mul_self h
    rw [←squared,←squared] at q
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 2 q) l) e.2
  · intro l
    have r:=Nat.mul_self_le_mul_self l
    rw [←squared,←squared] at r
    exact Nat.le_trans (Nat.mul_le_mul_left 2 r) e.1

theorem oddNo (q : Nat) : ¬2∣(q+q+1) := by
  rintro ⟨s,e⟩
  rw [Nat.two_mul] at e
  cases Nat.lt_or_ge q s with
  | inl h =>
    have t:=Nat.add_le_add h h
    rw [Nat.succ_add,←e] at t
    exact Nat.not_succ_le_self _ t
  | inr h => exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq e) (Nat.add_le_add h h))

theorem oddBound {k j : Nat} (h : HalfUp k j) (q : Nat) :
    q+q+1≤k ↔ q<j := by
  constructor
  · intro t
    apply Nat.lt_of_not_ge
    intro g
    exact Nat.not_succ_le_self _ (Nat.le_trans t (Nat.le_trans h.1 (Nat.add_le_add g g)))
  · intro t
    have r:=Nat.le_trans (Nat.add_le_add t t) h.2
    rw [Nat.succ_add] at r
    exact Nat.le_of_succ_le_succ r

theorem odds {n k j : Nat} (e : Boundary n k) (h : HalfUp k j) (q : Nat) :
    q+q+1∈construction n ↔ q<j := by
  refine (inPlan n _).trans ?_
  constructor
  · intro v
    apply (oddBound h q).mp
    apply (through e _).mp
    exact v.2.elim id (fun r=>absurd r.1 (oddNo _))
  · intro v
    have w:=(through e _).mpr ((oddBound h _).mpr v)
    have b:=w
    rw [Nat.two_mul] at b
    exact ⟨⟨Nat.succ_pos _,Nat.le_trans (growing _) (Nat.le_trans (Nat.le_add_right _ _) b)⟩,Or.inl w⟩

theorem evens {n k : Nat} (e : Boundary n k) (q : Nat) :
    2*(q+1)∈construction n ↔ q<k := by
  refine (inPlan n _).trans ?_
  have good : 2∣(2*(q+1)):=⟨q+1,rfl⟩
  have sq : (2*(q+1))^2=2*(2*(q+1)^2) := by
    rw [squared (2*(q+1)),fourFactors,show 2^2=2*2 from rfl,assoc]
  constructor
  · intro v
    have b:=(evenRule _ _ good).mp v.2
    rw [sq] at b
    exact (through e _).mp (Nat.le_of_mul_le_mul_left b (by decide : 0<2))
  · intro v
    have b:=(through e _).mpr v
    refine ⟨⟨Nat.mul_pos (by decide) (Nat.succ_pos _),
       Nat.le_trans (Nat.mul_le_mul_left 2 (growing _)) b⟩,(evenRule _ _ good).mpr ?_⟩
    rw [sq]
    exact Nat.mul_le_mul_left _ b

def model : Nat → Nat → List Nat
  | 0,j => (List.range j).map (fun q=>q+q+1)
  | k+1,j => (2*(k+1))::model k j

theorem rangePoint (j q : Nat) : q∈List.range j ↔ q<j :=
  (runMem j q []).trans ⟨fun h=>h.elim id (fun e=>nomatch e),Or.inl⟩

theorem oddsFresh (l : List Nat) (h : l.Nodup) : (l.map (fun q=>q+q+1)).Nodup := by
  induction l with
  | nil => exact .nil
  | cons q l ih =>
    obtain ⟨d,r⟩:=distinct.mp h
    refine .cons ?_ (ih r)
    intro a k e
    obtain ⟨v,z,w⟩:=(imageMem _ _ _).mp k
    exact d v z (CoupledFactor.double_unique (Nat.succ.inj (e.trans w)))

theorem modelSize (k j : Nat) : (model k j).length=j+k := by
  induction k with
  | zero => exact (mapSize _ _).trans (runSize j [])
  | succ k ih => exact congrArg Nat.succ ih

theorem modelMem (k j a : Nat) : a∈model k j ↔
    (∃q, q<j ∧ a=q+q+1) ∨ ∃q, q<k ∧ a=2*(q+1) := by
  induction k with
  | zero =>
    rw [model]
    refine (imageMem _ _ _).trans ?_
    constructor
    · rintro ⟨q,z,d⟩
      exact Or.inl ⟨q,(rangePoint _ _).mp z,d⟩
    · intro h
      cases h with
      | inl z => obtain ⟨q,t,d⟩:=z;exact ⟨q,(rangePoint _ _).mpr t,d⟩
      | inr z => obtain ⟨_,t,_⟩:=z;exact absurd t (Nat.not_lt_zero _)
  | succ k ih =>
    rw [model]
    refine consMem.trans ?_
    constructor
    · intro h
      cases h with
      | inl z => exact Or.inr ⟨k,Nat.lt_succ_self k,z⟩
      | inr z =>
        cases ih.mp z with
        | inl v => exact Or.inl v
        | inr v => obtain ⟨q,t,d⟩:=v;exact Or.inr ⟨q,Nat.lt_succ_of_lt t,d⟩
    · intro h
      cases h with
      | inl z => exact Or.inr (ih.mpr (Or.inl z))
      | inr z =>
        obtain ⟨q,t,d⟩:=z
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with
        | inl v => rw [v] at d;exact Or.inl d
        | inr v => exact Or.inr (ih.mpr (Or.inr ⟨q,v,d⟩))

theorem modelFresh (k j : Nat) : (model k j).Nodup := by
  induction k with
  | zero => exact oddsFresh _ (runFresh _ [] (fun _ z=>nomatch z) .nil)
  | succ k ih =>
    refine .cons ?_ ih
    intro a u h
    cases (modelMem k j a).mp u with
    | inl r => obtain ⟨q,_,d⟩:=r; exact oddNo q ⟨k+1,(h.trans d).symm⟩
    | inr r =>
      obtain ⟨q,t,d⟩:=r
      have e:=Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (h.trans d)
      exact Nat.ne_of_lt t (Nat.succ.inj e.symm)

theorem twoShapes (x : Nat) : ∃q,x=2*q ∨ x=q+q+1 := by
  induction x with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ x ih =>
    obtain ⟨q,z⟩:=ih
    cases z with
    | inl r => exact ⟨q,Or.inr (congrArg Nat.succ (r.trans (Nat.two_mul _)))⟩
    | inr r => refine ⟨q+1,Or.inl ?_⟩;rw [r,Nat.two_mul]; exact (Nat.succ_add q (q+1)).symm

theorem samePlan {n k j : Nat} (e : Boundary n k) (h : HalfUp k j) (a : Nat) :
    a∈model k j ↔ a∈construction n := by
  refine (modelMem k j a).trans ?_
  constructor
  · intro m
    cases m with
    | inl z => obtain ⟨q,t,d⟩:=z;rw [d];exact (odds e h q).mpr t
    | inr z => obtain ⟨q,t,d⟩:=z;rw [d];exact (evens e q).mpr t
  · intro m
    obtain ⟨q,z⟩:=twoShapes a
    cases z with
    | inr d => rw [d] at m;exact Or.inl ⟨q,(odds e h q).mp m,d⟩
    | inl d =>
      rw [d] at m
      cases q with
      | zero => exact absurd ((inPlan _ _).mp m).1.1 (Nat.not_lt_zero _)
      | succ q => exact Or.inr ⟨q,(evens e q).mp m,d⟩

theorem planSize {n k j : Nat} (e : Boundary n k) (h : HalfUp k j) :
    (construction n).length=k+j := by
  rw [Nat.add_comm k j,←modelSize]
  exact Nat.le_antisymm (enough (constructionIsAdmissible _).1 (fun _ u=>(samePlan e h _).mpr u))
    (enough (modelFresh _ _) (fun _ u=>(samePlan e h _).mp u))

theorem everyPlan (n : Nat) :
    ∃ k j, Boundary n k ∧ HalfUp k j ∧ (construction n).length=k+j := by
  obtain ⟨k,e⟩:=boundaryExists n
  obtain ⟨j,h⟩:=halfExists k
  exact ⟨k,j,e,h,planSize e h⟩

theorem sampleSizes :
    (construction 336).length=18 ∧ (construction 18446744073709551615).length=4555500749 :=
  ⟨planSize (k:=12) (j:=6) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩,
    planSize (k:=3037000499) (j:=1518500250) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩⟩

end LcmMonitor

namespace LcmMonitor
open CoupledFactor

theorem hits {a b n : Nat} (h : 0<Nat.gcd a b) :
    a*b=n*Nat.gcd a b ↔ Nat.lcm a b=n := by
  have e : Nat.gcd a b*(Nat.lcm a b)=a*b := by
    apply attach _ _ h
    obtain ⟨k,w⟩:=leftD a b
    exact ⟨k*b,(congrArg (·*b) w).trans (assoc _ _ _)⟩
  rw [Nat.mul_comm n]
  exact ⟨fun z=>Nat.eq_of_mul_eq_mul_left h (e.trans z),
    fun z=>e.symm.trans (congrArg (Nat.gcd a b * ·) z)⟩

def exactHit (n x y : UInt64) (t : Nat) :=
  let p:=dot x y 0 0
  let q:=dot n (takeG x y t) 0 0
  duoSameWord p.1 p.2 q.1 q.2

theorem equalityIff (n x y : UInt64) {t : Nat} (halt : value (registers x y t).y=0) :
    exactHit n x y t=1 ↔ (x.toNat=0 ∧ y.toNat=0) ∨ Nat.lcm x.toNat y.toNat=n.toNat := by
  refine (same_iff (dot x y 0 0) (dot n (takeG x y t) 0 0)).trans ?_
  rw [trueProduct,trueProduct,doneRead _ _ halt]
  cases Nat.eq_zero_or_pos (Nat.gcd x.toNat y.toNat) with
  | inl z =>
    have a:=leftD x.toNat y.toNat
    have b:=rightD x.toNat y.toNat
    rw [z] at a b
    exact ⟨fun _=>Or.inl ⟨collapse a,collapse b⟩,fun _=>by rw [z,collapse a,Nat.zero_mul,Nat.mul_zero]⟩
  | inr p =>
    constructor
    · exact fun k=>Or.inr ((hits p).mp k)
    · intro k
      cases k with
      | inl v => rw [v.1,v.2,zeroG] at p;exact absurd p (Nat.not_lt_zero _)
      | inr v => exact (hits p).mpr v

end LcmMonitor
