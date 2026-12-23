/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Complete classification on the square branch

Only solutions with z*z = 4*x*y are classified. Natural powers include
the convention that 0^0 = 1. Indexing both orientations distinguishes all
strict solutions and the two boundary solutions with smallest entry one.
-/
set_option genInjectivity false
/-!
# Adjacent squares and a checked scale

The index determines a triple of positive integers through exponents in
two bases. The represented integers need not fit a word. The exact window
concerns the unsigned exponents and the base in this representation.
-/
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

theorem period (x m : Nat) (h : 0<m) : (x+m)%m=x%m := by
  rw [dropChunk h (Nat.le_add_left _ _), subTail]

theorem periods (x k m : Nat) (h : 0<m) : (x+k*m)%m=x%m := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, period _ _ h, ih]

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

theorem word_bound (x : UInt64) : x.toNat < width := UInt64.toNat_lt x
theorem width_pos : 0 < width := by decide

theorem positive_left {a b : Nat} (h : 0 < a*b) : 0<a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact h
  | succ a => exact Nat.succ_pos a

theorem word_plus (x y : UInt64) : (x+y).toNat=(x.toNat+y.toNat)%width := UInt64.toNat_add x y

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

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis
/- Input b contains i·d with d·2^n equal to the word capacity. -/
def accumulate (p a : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0,_,c => c
  | n+1,b,c => accumulate p a n (b+b) (wilsonPushWord p a b c)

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

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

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

theorem product_left {p a : Nat} (d : p∣a) (k : Nat) : p∣a*k := by
  obtain ⟨u,h⟩:=d
  exact ⟨u*k,by rw [h,nmul_assoc]⟩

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

def run (s : State) : Nat → State
  | 0 => s
  | n+1 => move (run s n)

def spent (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => emptied (run s n)+spent s n

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

theorem twice (w : Nat) : 2^(w+1)=2^w+2^w := by rw [Nat.pow_succ,Nat.mul_two]

theorem power_grows {k w : Nat} (e : k≤w) : 2^k≤2^w := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h ih => rw [twice];exact Nat.le_trans ih (Nat.le_add_right _ _)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

def ticks : Nat → Nat
  | 0 => 0
  | w+1 => (w+1)+ticks w

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

abbrev Pair := UInt64 × UInt64
def single (x : UInt64) : Pair := (0,x)

def sum (p q : Pair) : Pair :=
  (duoCarryWord p.1 p.2 q.1 q.2,duoPlusWord p.2 q.2)
def diff (p q : Pair) : Pair :=
  (duoBorrowWord p.1 p.2 q.1 q.2,duoMinusWord p.2 q.2)
def dot (a b c d : UInt64) : Pair :=
  let low:=duoLowWord a b c d
  (duoUpperWord low (duoResidueWord a b c d),low)

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis
abbrev Device := Cell Pair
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

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic WilsonWords VietaEngine WordRecoveryBasis

end CoupledFactor
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section

namespace NaturalProof

private theorem powTwo (x : Nat) : x^2=x*x := congrArg (·*x) (Nat.one_mul x)

end NaturalProof
namespace DivisorArithmetic
end DivisorArithmetic
namespace DivisorArithmetic
end DivisorArithmetic
namespace DivisorArithmetic
end DivisorArithmetic
/-! Erdős 441. At 60 the proposed extremal construction has eight elements.
The twelve divisors of 60 are an admissible competing family. -/
namespace LcmFamilies

end LcmFamilies
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace LcmMonitor
theorem squared (a : Nat) : a^2=a*a := NaturalProof.powTwo _
end LcmMonitor

namespace LcmMonitor
open CoupledFactor
def lcmUpperWord (a b : UInt64) : UInt64 :=
  if a<b then b else a

def lcmLowerWord (a b : UInt64) : UInt64 :=
  if a<b then a else b

def lcmRangeWord (n a : UInt64) : UInt64 :=
  if 0<a then if a≤n then 1 else 0 else 0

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

def registers (x y : UInt64) (t : Nat) : Device :=
  repeatSteps (entry (single (lcmUpperWord x y)) (single (lcmLowerWord x y))) t

def takeG (x y : UInt64) (t : Nat) := (registers x y t).x.2

def apart (n x y : UInt64) (t : Nat) : UInt64 :=
  let p:=dot x y 0 0
  let q:=dot n (takeG x y t) 0 0
  lcmApartWord x y p.1 p.2 q.1 q.2

end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords VietaEngine WordRecoveryBasis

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

def universeOf (n : Nat) := (List.range n).map Nat.succ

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

end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords

abbrev Meter := UInt64 × UInt64

def feed (s : Meter) (r : UInt64) : Meter :=
  (lcmAfterWord s.1 s.2 r,lcmUseWord s.1 s.2 r)

def signal (s : Meter) (u : Nat → UInt64) := trajectory feed s u
def total (s : Meter) (u : Nat → UInt64) : Nat → Nat
  | 0 => 0
  | n+1 => total s u n+(signal s u (n+1)).2.toNat

end LcmMonitor

namespace LcmMonitor
open CoupledFactor LcmFamilies

def row (n x : UInt64) (t : Nat) : List UInt64 → UInt64
  | [] => lcmRangeWord n x
  | y::ys => lcmBothWord (row n x t ys) (apart n x y t)

def meter (n : UInt64) (t : Nat) : List UInt64 → Meter
  | [] => (n,1)
  | x::xs => feed (meter n t xs) (row n x t xs)

def tape (xs : Nat → UInt64) : Nat → List UInt64
  | 0 => []
  | k+1 => xs k::tape xs k

end LcmMonitor

namespace LcmMonitor
open CoupledFactor WilsonWords VietaEngine

end LcmMonitor

namespace LcmMonitor
open LcmFamilies

theorem oddNo (q : Nat) : ¬2∣(q+q+1) := by
  rintro ⟨s,e⟩
  rw [Nat.two_mul] at e
  cases Nat.lt_or_ge q s with
  | inl h =>
    have t:=Nat.add_le_add h h
    rw [Nat.succ_add,←e] at t
    exact Nat.not_succ_le_self _ t
  | inr h => exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq e) (Nat.add_le_add h h))

def model : Nat → Nat → List Nat
  | 0,j => (List.range j).map (fun q=>q+q+1)
  | k+1,j => (2*(k+1))::model k j

end LcmMonitor

namespace LcmMonitor
open CoupledFactor

end LcmMonitor
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
noncomputable section

/- Erdős 674. An integer solution of x^x y^y = z^z. -/
namespace Erdos674

private theorem assocMul (a b : Nat) : ∀ c, (a*b)*c=a*(b*c)
  | 0 => rfl
  | c+1 => by rw [Nat.mul_succ,Nat.mul_succ,Nat.left_distrib,assocMul a b c]
private theorem interchange (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [assocMul,← assocMul b c d,Nat.mul_comm b c,assocMul c b d,← assocMul]
private theorem powSum (x a : Nat) : ∀ b, x^(a+b)=x^a*x^b
  | 0 => (Nat.mul_one _).symm
  | n+1 => by rw [Nat.pow_succ,Nat.add_succ,Nat.pow_succ,powSum x a n,assocMul]
private theorem powProduct (x y : Nat) : ∀ n, (x*y)^n=x^n*y^n
  | 0 => rfl
  | n+1 => by
    change (x*y)^n*(x*y)=(x^n*x)*(y^n*y)
    rw [powProduct]; exact interchange _ _ _ _
private theorem powIter (x a : Nat) : ∀ b, (x^a)^b=x^(a*b)
  | 0 => rfl
  | n+1 => by rw [Nat.pow_succ,Nat.mul_succ,powSum,powIter]
private theorem collect (a b c d : Nat) :
    (2^a*3^b)*(2^c*3^d)=2^(a+c)*3^(b+d) := by rw [powSum,powSum]; exact interchange _ _ _ _

theorem erdos_674 :
    ∃ x y z : Nat, 1 < x ∧ 1 < y ∧ 1 < z ∧ x^x * y^y = z^z := by
  let x : Nat := 2^12 * 3^6
  let y : Nat := 2^8 * 3^8
  let z : Nat := 2^11 * 3^7
  refine ⟨x, y, z, by decide, by decide, by decide, ?_⟩
  change (2^12 * 3^6)^x * (2^8 * 3^8)^y = (2^11 * 3^7)^z
  rw [powProduct, powProduct, powProduct]
  rw [powIter,powIter,powIter,powIter,powIter,powIter]
  rw [collect, show 12*x + 8*y = 11*z by decide, show 6*x + 8*y = 7*z by decide]

end Erdos674

end
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PowerArc
@[noinline]
def arcMultiplyWord (a b : UInt64) : UInt64 := a*b

def arcOnWord (k : UInt64) : UInt64 :=
  if 2 ≤ k then if k < 32 then 1 else 0 else 0

def arcPowerWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then
    let a : UInt64 := if k < 16 then 1 else 65536
    let h := if k < 16 then k else k-16
    let b := if h < 8 then a else arcMultiplyWord a 256
    let i := if h < 8 then h else h-8
    let c := if i < 4 then b else arcMultiplyWord b 16
    let j := if i < 4 then i else i-4
    let d := if j < 2 then c else arcMultiplyWord c 4
    let l := if j < 2 then j else j-2
    if l=0 then d else d+d
  else 0

def arcBaseWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then arcPowerWord k - 1 else 0

def arcTwosWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then
    let m := arcPowerWord k
    (m+m)*(m-1-k)
  else 0

def arcRestWord (k : UInt64) : UInt64 :=
  let n := arcBaseWord k
  n+n

def arcLeftWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then arcTwosWord k + k+k else 0

def arcRightWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then arcRestWord k + 2 else 0

def arcGoalWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then arcTwosWord k + k+1 else 0

def arcLastWord (k : UInt64) : UInt64 :=
  if arcOnWord k = 1 then arcRestWord k + 1 else 0

def arcCheckWord (k n a b : UInt64) : UInt64 :=
  if arcOnWord k = 1 then
    if arcBaseWord k = n then
      if arcTwosWord k = a then
        if arcRestWord k = b then 1 else 0
      else 0
    else 0
  else 0

def arcRoomWord (k : UInt64) : UInt64 :=
  if k < 31 then 31-k else 0

def arcMinWord (x y : UInt64) : UInt64 :=
  if x < y then x else y

def arcUseWord (k stock ask : UInt64) : UInt64 :=
  arcMinWord ask (arcMinWord stock (arcRoomWord k))

def arcAfterWord (k stock ask : UInt64) : UInt64 :=
  k + arcUseWord k stock ask

def arcFuelWord (k stock ask : UInt64) : UInt64 :=
  stock - arcUseWord k stock ask

def arcRecoverWord (after used : UInt64) : UInt64 :=
  after - used

def arcRestoreWord (fuel used : UInt64) : UInt64 :=
  fuel + used

end PowerArc

namespace PowerArc
open OlympiadArithmetic
theorem productPow (a b k : Nat) : (a*b)^k=a^k*b^k := Erdos674.powProduct a b k
theorem sumPow (a b k : Nat) : a^(b+k)=a^b*a^k := Erdos674.powSum a b k
theorem iterPow (a b k : Nat) : (a^b)^k=a^(b*k) := Erdos674.powIter a b k

theorem largerBase {a b k : Nat} (h : a<b) (e : 0<k) : a^k<b^k := by
  cases k with
  | zero => exact absurd e (Nat.not_lt_zero _)
  | succ k =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt h) k))
      (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) h)))

theorem largerPower {a h k : Nat} (v : 1<a) (e : h<k) : a^h<a^k := by
  have p : 0<a := Nat.lt_trans (Nat.succ_pos 0) v
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right p e)
  rw [Nat.pow_succ]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_lt_mul_of_pos_left v (Nat.pow_pos p))

theorem identifyBase {a b k : Nat} (h : 0<k) (e : a^k=b^k) : a=b :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun z=>Nat.not_lt_of_ge (Nat.le_of_eq e) (largerBase z h)))
    (Nat.le_of_not_gt (fun z=>Nat.not_lt_of_ge (Nat.le_of_eq e.symm) (largerBase z h)))

def Statement (x y z : Nat) := x^x*y^y=z^z
def Valid (x y z : Nat) := 1<x ∧ 1<y ∧ 1<z ∧ Statement x y z

theorem exchange {R : Type} (op : R→R→R)
    (assoc : ∀ a b c, op (op a b) c=op a (op b c))
    (comm : ∀ a b, op a b=op b a) (x y z u : R) :
    op (op x y) (op z u)=op (op x z) (op y u) := by
  rw [assoc,←assoc y,comm y z,assoc z,←assoc]

theorem sameScale {R : Type} (op : R→R→R) (p : R→Nat→R)
    (assoc : ∀ a b c, op (op a b) c=op a (op b c))
    (comm : ∀ a b, op a b=op b a)
    (mul : ∀ x y k, p (op x y) k=op (p x k) (p y k))
    (sum : ∀ x i j, p x (i+j)=op (p x i) (p x j))
    (iter : ∀ x i j, p (p x i) j=p x (i*j))
    (a b c w : R) (i j k t d : Nat) (h : i+j=k+d) :
    op (p (op a w) (i*t)) (p (op b w) (j*t)) =
       p (op (op (op (p a i) (p b j)) (p w d)) (p w k)) t ∧
    p (op c w) (k*t)=p (op (p c k) (p w k)) t := by
  constructor
  · rw [←iter,←iter (op b w),←mul,mul a w i,mul b w j,exchange op assoc comm,
       ←sum w,h,sum w,comm (p w k),←assoc]
  · rw [←iter,mul c w k]

theorem generalScale {R : Type} (op : R→R→R) (p : R→Nat→R)
    (assoc : ∀ a b c, op (op a b) c=op a (op b c))
    (comm : ∀ a b, op a b=op b a)
    (mul : ∀ x y k, p (op x y) k=op (p x k) (p y k))
    (sum : ∀ x i j, p x (i+j)=op (p x i) (p x j))
    (iter : ∀ x i j, p (p x i) j=p x (i*j))
    (a b c w : R) (i j k t d : Nat) (h : i+j=k+d)
    (cancel : ∀{x y},op x (p w k)=op y (p w k) → x=y)
    (inject : ∀{x y},p x t=p y t → x=y) :
    op (p (op a w) (i*t)) (p (op b w) (j*t))=p (op c w) (k*t) ↔
      op (op (p a i) (p b j)) (p w d)=p c k := by
  obtain ⟨e,f⟩:=sameScale op p assoc comm mul sum iter a b c w i j k t d h
  rw [e,f]
  exact ⟨fun z=>cancel (inject z),fun z=>by rw [z]⟩

theorem scaleReduction {a b c t d : Nat} (u : 0<t) (h : a+b=c+d) :
    Statement (a*t) (b*t) (c*t) ↔ a^a*b^b*t^d=c^c :=
  generalScale (·*·) (·^·) nmul_assoc Nat.mul_comm productPow sumPow iterPow
    a b c t a b c t d h (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos u)) (identifyBase u)

end PowerArc

namespace PowerArc
open OlympiadArithmetic

def Rim (m n t : Nat) := Statement ((m*m)*t) ((n*n)*t) ((2*m*n)*t)

theorem onePow (x : Nat) : x^1=x := Nat.one_mul _
theorem sumSquares {m n d : Nat} (e : m=n+d) : m*m+n*n=2*m*n+d*d := by
  rw [Nat.two_mul,e];nring
theorem shiftedProduct {m n d : Nat} (e : m=n+d) :
    2*(m*m)=2*m*n+2*m*d ∧ 2*m*n=2*(n*n)+2*n*d := by
  rw [e]
  exact ⟨by nring,by nring⟩

theorem scaledRestriction {m n d t : Nat} (h : 0<n) (e : m=n+d) (v : 0<t) :
    Rim m n t ↔ m^(2*m*d)*t^(d*d)=2^(2*m*n)*n^(2*n*d) := by
  have p : 0<m := Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm))
  let C:=m^(2*m*n)*n^(2*(n*n))
  have cp : 0<C:=Nat.mul_pos (Nat.pow_pos p) (Nat.pow_pos h)
  obtain ⟨a,b⟩:=shiftedProduct e
  have l : (m*m)^(m*m)*(n*n)^(n*n)*t^(d*d)=C*(m^(2*m*d)*t^(d*d)) := by
    calc
      _ = (m^2)^(m*m)*(n^2)^(n*n)*t^(d*d) := by rw [LcmMonitor.squared m,LcmMonitor.squared n]
      _ = _ := by rw [iterPow,iterPow,a,sumPow];unfold C;nring
  have r : (2*m*n)^(2*m*n)=C*(2^(2*m*n)*n^(2*n*d)) := by
    have j : n^(2*m*n)=n^(2*(n*n))*n^(2*n*d) :=
      (congrArg (n^·) b).trans (sumPow _ _ _)
    rw [productPow,productPow,j];unfold C;nring
  unfold Rim
  refine (scaleReduction v (sumSquares e)).trans ?_
  rw [l,r]
  exact ⟨Nat.eq_of_mul_eq_mul_left cp,fun k=>congrArg (C*·) k⟩

theorem adjacentRestriction {m n t : Nat} (h : 0<n) (e : m=n+1) (v : 0<t) :
    Rim m n t ↔ m^(2*m)*t=2^(2*m*n)*n^(2*n) := by
  refine (scaledRestriction h e v).trans ?_
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one,onePow]

theorem symmetric (x y z : Nat) : Statement x y z ↔ Statement y x z := by
  unfold Statement;rw [Nat.mul_comm (x^x)]

theorem squareConstraint (m n t : Nat) :
    ((2*m*n)*t)*((2*m*n)*t)=4*((m*m)*t)*((n*n)*t) := by
  calc
    _ = (2*2)*((m*m)*t)*((n*n)*t) := by nring
    _ = _ := rfl

end PowerArc

namespace PowerArc
open OlympiadArithmetic

def radius (k : Nat) := 2^k
def partner (k : Nat) := radius k-1
def twos (k : Nat) := 2*radius k*(partner k-k)
def rest (k : Nat) := 2*partner k
def scale (k : Nat) := 2^twos k * partner k ^ rest k
def first (k : Nat) := radius k*radius k*scale k
def second (k : Nat) := partner k*partner k*scale k
def goal (k : Nat) := 2*radius k*partner k*scale k

theorem radiusPos (k : Nat) : 0<radius k := Nat.two_pow_pos _
theorem nextRadius (k : Nat) : radius (k+1)=radius k+radius k := CoupledFactor.twice _
theorem radiusForm (k : Nat) : radius k=partner k+1 := (nsub_add (radiusPos k)).symm
theorem radiusAtLeast (k : Nat) : k<radius k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [nextRadius]
    exact Nat.add_le_add ih (radiusPos k)
theorem partnerBound (k : Nat) : k≤partner k := by
  have p:=radiusAtLeast k
  rw [radiusForm] at p
  exact Nat.le_of_lt_succ p

theorem partnerPos {k : Nat} (h : 0<k) : 0<partner k :=
  Nat.lt_of_lt_of_le h (partnerBound _)
theorem scalePos {k : Nat} (h : 0<k) : 0<scale k :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (partnerPos h))

theorem indexBalance (k : Nat) : k*(2*radius k)+twos k=2*radius k*partner k := by
  unfold twos
  rw [Nat.mul_comm k,←Nat.mul_add,Nat.add_comm k,nsub_add (partnerBound k)]

theorem recoverScale {k t : Nat} (h : 0<k) (v : 0<t) :
    Rim (radius k) (partner k) t ↔ t=scale k := by
  have p : 0<radius k^(2*radius k) := Nat.pow_pos (radiusPos _)
  have e : radius k^(2*radius k)*scale k=2^(2*radius k*partner k)*partner k^(2*partner k) := by
    unfold scale rest
    rw [←nmul_assoc]
    have a : radius k^(2*radius k)*2^twos k=2^(2*radius k*partner k) := by
      rw [←indexBalance k,sumPow]
      exact congrArg (·*2^twos k) (iterPow _ _ _)
    rw [a]
  refine (adjacentRestriction (partnerPos h) (radiusForm _) v).trans ?_
  rw [←e]
  exact ⟨Nat.eq_of_mul_eq_mul_left p,fun j=>congrArg (_*·) j⟩

theorem everyRim {k : Nat} (h : 0<k) :
    Statement (first k) (second k) (goal k) :=
  (recoverScale h (scalePos h)).mpr rfl

theorem everyIndex {k : Nat} (h : 2≤k) : Valid (first k) (second k) (goal k) := by
  have p : 0<k := Nat.lt_trans (Nat.succ_pos 0) h
  have q:=Nat.le_trans h (partnerBound _)
  have a:=Nat.le_trans h (Nat.le_of_lt (radiusAtLeast k))
  have b:=Nat.mul_le_mul (Nat.mul_le_mul a a) (scalePos p)
  have c:=Nat.mul_le_mul (Nat.mul_le_mul q q) (scalePos p)
  have d:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 a) q) (scalePos p)
  exact ⟨Nat.le_trans (by decide : 2≤2*2*1) b,Nat.le_trans (by decide : 2≤2*2*1) c,
    Nat.le_trans (by decide : 2≤2*2*2*1) d,everyRim p⟩

theorem validIff (k : Nat) : Valid (first k) (second k) (goal k) ↔ 2≤k := by
  refine ⟨?_,everyIndex⟩
  intro h
  cases k with
  | zero => exact absurd h.1 (by decide +kernel)
  | succ k =>
    cases k with
    | zero => exact absurd h.2.1 (by decide +kernel)
    | succ k => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem paper : first 2=2985984 ∧ second 2=1679616 ∧ goal 2=4478976 ∧
    first 2=2^12*3^6 ∧ second 2=2^8*3^8 ∧ goal 2=2^11*3^7 := by decide +kernel

end PowerArc

namespace PowerArc
open OlympiadArithmetic

theorem relation (k : Nat) : goal k*goal k=4*first k*second k := squareConstraint _ _ _

theorem partnerMono {k j : Nat} (h : k≤j) : partner k≤partner j :=
  Nat.sub_le_sub_right (CoupledFactor.power_grows h) 1

theorem stepGap (k : Nat) : partner k-k≤partner (k+1)-(k+1) := by
  apply nadd_le_cancel (k+1)
  have f : partner k+1≤partner (k+1) := by
    apply Nat.le_of_succ_le_succ
    change partner k+1+1≤partner (k+1)+1
    rw [←radiusForm,←radiusForm,nextRadius]
    exact Nat.add_le_add_left (radiusPos k) _
  rw [Nat.add_succ,nsub_add (partnerBound k),nsub_add (partnerBound _)]
  exact f

theorem gapMono {k j : Nat} (h : k≤j) : partner k-k≤partner j-j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (stepGap _)

theorem twosMono {k j : Nat} (h : k≤j) : twos k≤twos j :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (CoupledFactor.power_grows h)) (gapMono h)
theorem restMono {k j : Nat} (h : k≤j) : rest k≤rest j := Nat.mul_le_mul_left 2 (partnerMono h)

theorem scaleMono {k j : Nat} (h : 0<k) (e : k≤j) : scale k≤scale j :=
  Nat.mul_le_mul (CoupledFactor.power_grows (twosMono e))
    (Nat.le_trans (Nat.pow_le_pow_right (partnerPos h) (restMono e)) (Nat.pow_le_pow_left (partnerMono e) _))

theorem firstGrowth {k j : Nat} (p : 0<k) (h : k<j) : first k<first j := by
  have a : radius k<radius j:=largerPower (by decide : 1<(2:Nat)) h
  have l:=Nat.le_of_lt h
  have y:=Nat.mul_lt_mul_of_pos_right a (radiusPos k)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right y (scalePos p))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt a)) (scaleMono p l))

end PowerArc

namespace PowerArc
open OlympiadArithmetic

def OddBase (n : Nat) := ∃r,n=r+r+1
def term (n p q : Nat) := 2^p * n^q
def xExp (k : Nat) := twos k+k+k
def yExp (k : Nat) := rest k+2
def zExp (k : Nat) := twos k+k+1
def finalExp (k : Nat) := rest k+1

theorem oddProduct {a b : Nat} (u : OddBase a) (v : OddBase b) : OddBase (a*b) := by
  obtain ⟨r,h⟩:=u
  obtain ⟨s,e⟩:=v
  refine ⟨r*s+r*s+r+s,?_⟩
  rw [h,e];nring

theorem oddPower {n : Nat} (h : OddBase n) (k : Nat) : OddBase (n^k) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ]
    exact oddProduct ih h

theorem oddFree {a : Nat} (u : OddBase a) : ¬2∣a := by
  obtain ⟨r,h⟩:=u
  rw [h]
  exact LcmMonitor.oddNo _

theorem termZero (n q : Nat) : term n 0 q=n^q := Nat.one_mul _
theorem termSucc (n p q : Nat) : term n (p+1) q=2*term n p q := by
  unfold term
  rw [Nat.pow_succ,Nat.mul_comm (2^p),nmul_assoc]

theorem termIndex {m n p q a b : Nat} (u : OddBase m) (v : OddBase n)
    (e : term m p q=term n a b) : p=a := by
  induction p generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ a =>
      rw [termZero,termSucc] at e
      exact False.elim (oddFree (oddPower u q) ⟨_,e⟩)
  | succ p ih =>
    cases a with
    | zero =>
      rw [termSucc,termZero] at e
      exact False.elim (oddFree (oddPower v b) ⟨_,e.symm⟩)
    | succ a =>
      rw [termSucc,termSucc] at e
      exact congrArg Nat.succ (ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e))

theorem firstRead (k : Nat) : first k=term (partner k) (xExp k) (rest k) := by
  unfold first radius scale term xExp
  rw [sumPow,sumPow];nring
theorem secondRead (k : Nat) : second k=term (partner k) (twos k) (yExp k) := by
  unfold second scale term yExp
  rw [sumPow,LcmMonitor.squared];nring
theorem goalRead (k : Nat) : goal k=term (partner k) (zExp k) (finalExp k) := by
  unfold goal radius scale term zExp finalExp
  rw [Nat.pow_succ,Nat.pow_succ,sumPow];nring

end PowerArc

namespace PowerArc
open WilsonWords

def Range (k : Nat) := 2≤k ∧ k≤31
def HasSpace (w k : Nat) :=
  k<w ∧ radius k<w ∧ partner k<w ∧ twos k<w ∧ rest k<w ∧
  xExp k<w ∧ yExp k<w ∧ zExp k<w ∧ finalExp k<w
def Storable (k : Nat) := Valid (first k) (second k) (goal k) ∧ HasSpace width k

theorem spaceDown {u v w s : Nat} (h : HasSpace u s) (a : u≤v) (b : w≤s) :
    HasSpace v w := by
  obtain ⟨i,p,n,t,r,x,y,z,f⟩:=h
  have keep : ∀{x y : Nat},x≤y → y<u → x<v :=
    fun d q=>Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt d q) a
  have hA:=twosMono b
  have hB:=restMono b
  exact ⟨keep b i,keep (CoupledFactor.power_grows b) p,keep (partnerMono b) n,
    keep hA t,keep hB r,keep (Nat.add_le_add (Nat.add_le_add hA b) b) x,
    keep (Nat.add_le_add_right hB _) y,keep (Nat.add_le_add_right (Nat.add_le_add hA b) _) z,
    keep (Nat.add_le_add_right hB _) f⟩

theorem sharp : HasSpace (2^63) 31 ∧ ¬HasSpace (2^62) 31 ∧
    twos 31=9223371899415822336 ∧ twos 32=36893487863951261696 := by unfold HasSpace;decide +kernel

theorem exactWindow (k : Nat) : HasSpace width k ↔ k≤31 := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro f
    have d : width≤twos k:=Nat.le_trans (by decide +kernel : width≤twos 32) (twosMono f)
    exact Nat.not_lt_of_ge d h.2.2.2.1
  · exact spaceDown sharp.1 (by decide)

theorem admission (k : Nat) : Storable k ↔ Range k :=
  ⟨fun h=>⟨(validIff _).mp h.1,(exactWindow _).mp h.2⟩,
    fun h=>⟨everyIndex h.1,(exactWindow _).mpr h.2⟩⟩

end PowerArc

namespace PowerArc
open WilsonWords WordRecoveryBasis
open CoupledFactor (take_if skip_if)

theorem legalActive (k : UInt64) : arcOnWord k=1 ↔ Range k.toNat := by
  unfold arcOnWord
  by_cases a : (2:UInt64)≤k
  · rw [take_if a]
    by_cases b : k<(32:UInt64)
    · rw [take_if b]
      exact ⟨fun _=>⟨a,Nat.lt_succ_iff.mp b⟩,fun _=>rfl⟩
    · rw [skip_if b]
      exact ⟨fun h=>absurd h (by decide),fun h=>False.elim (b (Nat.lt_succ_iff.mpr h.2))⟩
  · rw [skip_if a]
    exact ⟨fun h=>absurd h (by decide),fun h=>False.elim (a h.1)⟩

abbrev Appearance (k : UInt64) (i : Nat) :=
  (arcPowerWord k).toNat=radius i ∧ (arcBaseWord k).toNat=partner i ∧
  (arcTwosWord k).toNat=twos i ∧ (arcRestWord k).toNat=rest i ∧
  (arcLeftWord k).toNat=xExp i ∧ (arcRightWord k).toNat=yExp i ∧
  (arcGoalWord k).toNat=zExp i ∧ (arcLastWord k).toNat=finalExp i

def observations (i : Nat) := decide (i=1 ∨ Appearance (UInt64.ofNat i) i)

theorem window : (LcmMonitor.universeOf 31).all observations=true := by decide +kernel

theorem wordItself (k : UInt64) : UInt64.ofNat k.toNat=k :=
  UInt64.toNat_inj.mp (modSmall (word_bound k))

theorem appears {k : UInt64} (h : arcOnWord k=1) : Appearance k k.toNat := by
  obtain ⟨a,b⟩:=(legalActive k).mp h
  have f:=(LcmMonitor.allB _ _).mp window k.toNat
    ((LcmMonitor.universeMem _ _).mpr ⟨Nat.le_trans (by decide : 1≤2) a,b⟩)
  have e : k.toNat=1 ∨ Appearance (UInt64.ofNat k.toNat) k.toNat := of_decide_eq_true f
  rw [wordItself k] at e
  exact e.elim (fun v=>absurd (Nat.le_trans a (Nat.le_of_eq v)) (by decide)) id

def readX (k : UInt64) :=
  term (arcBaseWord k).toNat (arcLeftWord k).toNat (arcRestWord k).toNat
def readY (k : UInt64) :=
  term (arcBaseWord k).toNat (arcTwosWord k).toNat (arcRightWord k).toNat
def readZ (k : UInt64) :=
  term (arcBaseWord k).toNat (arcGoalWord k).toNat (arcLastWord k).toNat

theorem sameValues {k : UInt64} (h : arcOnWord k=1) :
    readX k=first k.toNat ∧ readY k=second k.toNat ∧ readZ k=goal k.toNat := by
  obtain ⟨_,a,b,c,x,y,z,w⟩:=appears h
  unfold readX readY readZ
  rw [a,b,c,x,y,z,w,←firstRead,←secondRead,←goalRead]
  exact ⟨rfl,rfl,rfl⟩

end PowerArc

namespace PowerArc
open CoupledFactor (take_if skip_if)

theorem checkInputs (k n a b : UInt64) :
    arcCheckWord k n a b=1 ↔ arcOnWord k=1 ∧ arcBaseWord k=n ∧
      arcTwosWord k=a ∧ arcRestWord k=b := by
  unfold arcCheckWord
  by_cases h : arcOnWord k=1
  · rw [take_if h]
    by_cases v : arcBaseWord k=n
    · rw [take_if v]
      by_cases i : arcTwosWord k=a
      · rw [take_if i]
        by_cases f : arcRestWord k=b
        · rw [take_if f]
          exact ⟨fun _=>⟨h,v,i,f⟩,fun _=>rfl⟩
        · rw [skip_if f]
          exact ⟨fun u=>absurd u (by decide),fun u=>absurd u.2.2.2 f⟩
      · rw [skip_if i]
        exact ⟨fun u=>absurd u (by decide),fun u=>absurd u.2.2.1 i⟩
    · rw [skip_if v]
      exact ⟨fun u=>absurd u (by decide),fun u=>absurd u.2.1 v⟩
  · rw [skip_if h]
    exact ⟨fun u=>absurd u (by decide),fun u=>absurd u.1 h⟩

theorem packedIff (k n a b : UInt64) :
    arcCheckWord k n a b=1 ↔ Range k.toNat ∧ n.toNat=partner k.toNat ∧
      a.toNat=twos k.toNat ∧ b.toNat=rest k.toNat := by
  refine (checkInputs _ _ _ _).trans ?_
  constructor
  · rintro ⟨h,rfl,rfl,rfl⟩
    obtain ⟨_,u,v,t,_⟩:=appears h
    exact ⟨(legalActive _).mp h,u,v,t⟩
  · rintro ⟨q,y,p,j⟩
    have h:=(legalActive _).mpr q
    obtain ⟨_,u,v,t,_⟩:=appears h
    exact ⟨h,UInt64.toNat_inj.mp (u.trans y.symm),UInt64.toNat_inj.mp (v.trans p.symm),
      UInt64.toNat_inj.mp (t.trans j.symm)⟩

end PowerArc

namespace PowerArc
open WilsonWords WordRecoveryBasis OlympiadArithmetic

theorem strictSelf {a b : Nat} (h : 0<a) (v : a<b) : a^a<b^b :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right h (Nat.le_of_lt v))
    (largerBase v (Nat.lt_trans h v))

end PowerArc

namespace PowerArc
open CoupledFactor (take_if skip_if)
open OlympiadArithmetic

def cap (x y : Nat) := if x<y then x else y

theorem capIff {x y d : Nat} : d≤cap x y ↔ d≤x ∧ d≤y := by
  unfold cap
  by_cases e : x<y
  · rw [take_if e]
    exact ⟨fun h=>⟨h,Nat.le_trans h (Nat.le_of_lt e)⟩,fun h=>h.1⟩
  rw [skip_if e]
  exact ⟨fun h=>⟨Nat.le_trans h (Nat.le_of_not_gt e),h⟩,fun h=>h.2⟩

theorem capBounds (x y : Nat) : cap x y≤x ∧ cap x y≤y := capIff.mp (Nat.le_refl _)

theorem spentAll {x y : Nat} : cap x y=x ↔ x≤y :=
  ⟨fun e=>Nat.le_trans (Nat.le_of_eq e.symm) (capBounds x y).2,
    fun h=>Nat.le_antisymm (capBounds x y).1 (capIff.mpr ⟨Nat.le_refl _,h⟩)⟩

theorem exhausted {x y : Nat} (h : y≤x) : cap x y=y :=
  Nat.le_antisymm (capBounds x y).2 (capIff.mpr ⟨h,Nat.le_refl _⟩)

theorem noneLeft {x y : Nat} (h : x≤y) : x-y=0 := by
  induction y generalizing x with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ y ih =>
    cases x with
    | zero => exact Nat.zero_sub _
    | succ x => exact (Nat.succ_sub_succ_eq_sub ..).trans (ih (Nat.le_of_succ_le_succ h))

theorem subIndex {x a : Nat} (h : a≤x) (z : Nat) : z≤x-a ↔ z+a≤x :=
  ⟨fun e=>Nat.le_trans (Nat.add_le_add_right e a) (Nat.le_of_eq (nsub_add h)),
   fun e=>nadd_le_cancel a (Nat.le_trans e (Nat.le_of_eq (nsub_add h).symm))⟩

theorem cutBoth {x y a : Nat} (h : a≤cap x y) :
    cap (x-a) (y-a)=cap x y-a := by
  obtain ⟨e,j⟩:=capIff.mp h
  have g : ∀z,z≤cap (x-a) (y-a) ↔ z≤cap x y-a := by
    intro z
    constructor
    · intro v
      obtain ⟨p,q⟩:=capIff.mp v
      exact (subIndex h z).mpr (capIff.mpr ⟨(subIndex e z).mp p,(subIndex j z).mp q⟩)
    · intro v
      obtain ⟨p,q⟩:=capIff.mp ((subIndex h z).mp v)
      exact capIff.mpr ⟨(subIndex e z).mpr p,(subIndex j z).mpr q⟩
  exact Nat.le_antisymm ((g _).mp (Nat.le_refl _)) ((g _).mpr (Nat.le_refl _))

theorem takeTwo (x y b : Nat) :
    cap x b+cap y (b-cap x b)=cap (x+y) b := by
  cases Nat.le_total b x with
  | inl v =>
    rw [exhausted v,noneLeft (Nat.le_refl b),exhausted (Nat.zero_le y),
      exhausted (Nat.le_trans v (Nat.le_add_right x y)),Nat.add_zero]
  | inr v =>
    rw [spentAll.mpr v]
    cases Nat.le_total y (b-x) with
    | inl h =>
      have e : x+y≤b := by rw [Nat.add_comm];exact (subIndex v y).mp h
      rw [spentAll.mpr h,spentAll.mpr e]
    | inr h =>
      have e : b≤x+y := by
        rw [Nat.add_comm]
        exact Nat.le_trans (Nat.le_of_eq (nsub_add v).symm) (Nat.add_le_add_right h _)
      rw [exhausted h,exhausted e,Nat.add_comm,nsub_add v]

theorem subAgain {b x y : Nat} (h : x≤b) (j : y≤b-x) : b-x-y=b-(x+y) := by
  have e : x+y≤b := by rw [Nat.add_comm];exact (subIndex h y).mp j
  apply nadd_cancel (x+y)
  rw [nsub_add e,Nat.add_comm x y,←Nat.add_assoc,nsub_add j,nsub_add h]

def room (k : Nat) := 31-k

theorem onBorder {k d : Nat} (h : k≤31) : d≤room k ↔ k+d≤31 := by
  rw [Nat.add_comm k d]
  exact subIndex h d

theorem admissionAfter {k d : Nat} (h : Range k) :
    Storable (k+d) ↔ d≤room k :=
  (admission _).trans ⟨fun e=>(onBorder h.2).mpr e.2,
    fun e=>⟨Nat.le_trans h.1 (Nat.le_add_right _ _),(onBorder h.2).mp e⟩⟩

theorem remaining {k d : Nat} (h : d≤room k) : room (k+d)=room k-d := by
  cases Nat.le_total k 31 with
  | inl v => exact (subAgain v h).symm
  | inr v =>
    have e : d=0 := Nat.eq_zero_of_le_zero (Nat.le_trans h (Nat.le_of_eq (noneLeft v)))
    rw [e];rfl
end PowerArc

namespace PowerArc
open WilsonWords OlympiadArithmetic WordRecoveryBasis
open CoupledFactor (take_if skip_if)

def budget (s : Nat×Nat) := cap s.2 (room s.1)
def spent (s : Nat×Nat) (d : Nat) := cap d (budget s)
def transfer (s : Nat×Nat) (d : Nat) : Nat×Nat := (s.1+spent s d,s.2-spent s d)

theorem maximal (s : Nat×Nat) (d r : Nat) :
    r≤spent s d ↔ r≤d ∧ r≤s.2 ∧ r≤room s.1 :=
  ⟨fun h=>⟨(capIff.mp h).1,capIff.mp (capIff.mp h).2⟩,
    fun h=>capIff.mpr ⟨h.1,capIff.mpr h.2⟩⟩

theorem limits (s : Nat×Nat) (d : Nat) :
    spent s d≤d ∧ spent s d≤s.2 ∧ spent s d≤room s.1 :=
  (maximal s d _).mp (Nat.le_refl _)

theorem fullRequest (s : Nat×Nat) (d : Nat) (h : Range s.1) :
    (transfer s d).1=s.1+d ↔ d≤s.2 ∧ Storable (s.1+d) := by
  constructor
  · intro j
    have e : spent s d=d := nadd_cancel s.1
      ((Nat.add_comm _ _).trans (j.trans (Nat.add_comm _ _)))
    obtain ⟨p,q⟩:=capIff.mp (spentAll.mp (show cap d (budget s)=d from e))
    exact ⟨p,(admissionAfter h).mpr q⟩
  · intro j
    exact congrArg (s.1+·) (spentAll.mpr (capIff.mpr ⟨j.1,(admissionAfter h).mp j.2⟩))

theorem reducedBudget (s : Nat×Nat) (d : Nat) :
    budget (transfer s d)=budget s-spent s d := by
  change cap (s.2-spent s d) (room (s.1+spent s d))=_
  rw [remaining (limits s d).2.2]
  exact cutBoth (capBounds d (budget s)).2

theorem addSpent (s : Nat×Nat) (x y : Nat) :
    spent s x + spent (transfer s x) y=spent s (x+y) := by
  unfold spent
  rw [reducedBudget]
  exact takeTwo x y (budget s)

theorem addTransfer (s : Nat×Nat) (x y : Nat) :
    transfer (transfer s x) y=transfer s (x+y) := by
  have h : spent (transfer s x) y≤s.2-spent s x := (limits _ _).2.1
  change (s.1+spent s x+spent (transfer s x) y,s.2-spent s x-spent (transfer s x) y)=_
  rw [Nat.add_assoc,subAgain (limits s x).2.1 h,addSpent]
  rfl

theorem boundary (s : Nat×Nat) (d : Nat) :
    (transfer s d).1≤31 ∨ (31<s.1 ∧ transfer s d=s) := by
  cases Nat.lt_or_ge 31 s.1 with
  | inl v =>
    have e : spent s d=0 := Nat.eq_zero_of_le_zero
      (Nat.le_trans (limits s d).2.2 (Nat.le_of_eq (noneLeft (Nat.le_of_lt v))))
    right
    refine ⟨v,?_⟩
    unfold transfer
    rw [e];rfl
  | inr v => exact Or.inl ((onBorder v).mp (limits s d).2.2)

theorem persists {s : Nat×Nat} (h : Range s.1) (d : Nat) : Storable (transfer s d).1 :=
  (admissionAfter h).mpr (limits s d).2.2

theorem readRoom (k : UInt64) : (arcRoomWord k).toNat=room k.toNat := by
  unfold arcRoomWord
  by_cases e : k<(31:UInt64)
  · rw [take_if e]
    exact difference _ _ (Nat.le_of_lt e)
  rw [skip_if e]
  exact (noneLeft (Nat.le_of_not_gt (show ¬k.toNat<31 from e))).symm

theorem readMin (x y : UInt64) : (arcMinWord x y).toNat=cap x.toNat y.toNat := by
  unfold arcMinWord cap
  by_cases h : x<y
  · rw [take_if h,take_if (show x.toNat<y.toNat from h)]
  rw [skip_if h,skip_if (show ¬x.toNat<y.toNat from h)]

def view (s : UInt64×UInt64) := (s.1.toNat,s.2.toNat)
def move (s : UInt64×UInt64) (d : UInt64) :=
  (arcAfterWord s.1 s.2 d,arcFuelWord s.1 s.2 d)

theorem readUse (k b d : UInt64) :
    (arcUseWord k b d).toNat=spent (k.toNat,b.toNat) d.toNat := by
  unfold arcUseWord
  rw [readMin,readMin,readRoom];rfl

theorem bounded (s : Nat×Nat) (h : s.1<width) (d : Nat) : (transfer s d).1<width := by
  cases boundary s d with
  | inl v => exact Nat.lt_of_le_of_lt v (by decide)
  | inr v => rw [v.2];exact h

theorem afterExact (k b d : UInt64) :
    (arcAfterWord k b d).toNat=k.toNat+spent (k.toNat,b.toNat) d.toNat := by
  unfold arcAfterWord
  rw [word_plus,readUse]
  exact modSmall (bounded (k.toNat,b.toNat) (word_bound k) d.toNat)

theorem fuelExact (k b d : UInt64) :
    (arcFuelWord k b d).toNat=b.toNat-spent (k.toNat,b.toNat) d.toNat := by
  have h : (arcUseWord k b d).toNat≤b.toNat := by
    rw [readUse];exact (limits _ _).2.1
  unfold arcFuelWord
  rw [difference _ _ h,readUse]

theorem oneTick (s : UInt64×UInt64) (d : UInt64) :
    view (move s d)=transfer (view s) d.toNat := by
  change ((arcAfterWord s.1 s.2 d).toNat,(arcFuelWord s.1 s.2 d).toNat)=_
  rw [afterExact,fuelExact];rfl

theorem rewind (k b d : UInt64) :
    arcRecoverWord (arcAfterWord k b d) (arcUseWord k b d)=k ∧
    arcRestoreWord (arcFuelWord k b d) (arcUseWord k b d)=b := by
  constructor
  · have h : (arcUseWord k b d).toNat≤(arcAfterWord k b d).toNat := by
      rw [afterExact,readUse];exact Nat.le_add_left _ _
    apply UInt64.toNat_inj.mp
    unfold arcRecoverWord
    rw [difference _ _ h,afterExact,readUse,subTail]
  · apply UInt64.toNat_inj.mp
    unfold arcRestoreWord
    rw [word_plus,fuelExact,readUse,nsub_add (limits (k.toNat,b.toNat) d.toNat).2.1]
    exact modSmall (word_bound b)

end PowerArc

namespace PowerArc
open WilsonWords

def demand (u : Nat→Nat) : Nat→Nat
  | 0 => 0
  | t+1 => demand u t + u t
def life (s : Nat×Nat) (u : Nat→Nat) := trajectory transfer s u
def machine (s : UInt64×UInt64) (u : Nat→UInt64) := trajectory move s u
def reading (u : Nat→UInt64) := fun i=>(u i).toNat

theorem collected (s : Nat×Nat) (u : Nat→Nat) (t : Nat) :
    life s u t=transfer s (demand u t) := by
  induction t with
  | zero =>
    change s=transfer s 0
    have e : spent s 0=0 := spentAll.mpr (Nat.zero_le _)
    unfold transfer;rw [e];rfl
  | succ t ih =>
    change transfer (life s u t) (u t)=transfer s (demand u t+u t)
    rw [ih,addTransfer]

theorem allTicks (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    view (machine s u t)=life (view s) (reading u) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change view (move (machine s u t) (u t))=transfer (life (view s) (reading u) t) (u t).toNat
    rw [oneTick,ih]

theorem threshold (u : Nat→Nat) (v : ∀ i,0<u i) (t : Nat) : t≤demand u t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact Nat.add_le_add ih (v t)

theorem stopped (s : Nat×Nat) (u : Nat→Nat) (t : Nat) (v : ∀i,0<u i) (h : budget s≤t) :
    life s u t=(s.1+budget s,s.2-budget s) := by
  have e : spent s (demand u t)=budget s := exhausted (Nat.le_trans h (threshold u v t))
  rw [collected]
  unfold transfer;rw [e]

end PowerArc

namespace PowerArc
open WilsonWords

theorem singleIndex {i j : Nat} (a : 0<i) (b : 0<j) (h : first i=first j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun z=>absurd h.symm (Nat.ne_of_lt (firstGrowth b z))))
    (Nat.le_of_not_gt (fun z=>absurd h (Nat.ne_of_lt (firstGrowth a z))))

theorem neverLess {i j : Nat} (v : i≤j) (u : Nat→Nat) : demand u i≤demand u j := by
  induction v with
  | refl => exact Nat.le_refl _
  | step k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem activeBudget {s : UInt64×UInt64} (h : arcOnWord s.1=1) : budget (view s)≤29  := by
  obtain ⟨a,b⟩:=(legalActive _).mp h
  have v : budget (view s)≤room s.1.toNat := (capBounds _ _).2
  have e : 2+budget (view s)≤31:=Nat.le_trans (Nat.add_le_add_right a _) ((onBorder b).mp v)
  exact (onBorder (by decide : 2≤31)).mpr e

theorem activeStop {s : UInt64×UInt64} (h : arcOnWord s.1=1)
    (u : Nat→UInt64) (v : ∀i,0<(u i).toNat) (t j : Nat) (e : 29≤t) :
    machine s u (t+j)=machine s u t := by
  have b:=Nat.le_trans (activeBudget h) e
  have f : view (machine s u (t+j))=view (machine s u t) := by
    rw [allTicks,allTicks,stopped _ (reading u) _ v (Nat.le_trans b (Nat.le_add_right t j)),
      stopped _ (reading u) _ v b]
  exact Prod.ext (UInt64.toNat_inj.mp (congrArg Prod.fst f))
    (UInt64.toNat_inj.mp (congrArg Prod.snd f))

end PowerArc

namespace PowerClassification
open PowerArc
def pairKeyWord (k side : UInt64) : UInt64 :=
  if 0 < k then
    if k < 32 then
      if side = 0 then k else if side = 1 then k+31 else 0
    else 0
  else 0

def pairIndexWord (code : UInt64) : UInt64 :=
  if code < 32 then code else if code < 63 then code-31 else 0

def pairSwapWord (code : UInt64) : UInt64 :=
  if 32 ≤ code then if code < 63 then 1 else 0 else 0

def pairOnWord (code : UInt64) : UInt64 :=
  arcOnWord (pairIndexWord code)

def pairAfterWord (code stock ask : UInt64) : UInt64 :=
  if pairOnWord code = 1 then
    pairKeyWord (arcAfterWord (pairIndexWord code) stock ask) (pairSwapWord code)
  else code

def pairFuelWord (code stock ask : UInt64) : UInt64 :=
  if pairOnWord code = 1 then arcFuelWord (pairIndexWord code) stock ask else stock

def pairRouteWord (x y m n k : UInt64) : UInt64 :=
  if x=m then if y=n then k else 0 else
    if x=n then if y=m then k+31 else 0 else 0

def pairEdgeWord (x y : UInt64) : UInt64 :=
  if x=0 then if y=0 then 63 else if y=1 then 64 else 0 else
    if x=1 then if y=0 then 65 else 0 else 0

def pairDirectWord (x y z : UInt64) : UInt64 :=
  if z=0 then pairEdgeWord x y else
    if z=4 then pairRouteWord x y 4 1 1 else
      if z=4478976 then pairRouteWord x y 2985984 1679616 2 else 0

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic CoupledFactor

def Separated (a b : Nat) := ∀ t q,q∣a*t → q∣b*t → q∣t

theorem swap {a b : Nat} (h : Separated a b) : Separated b a :=
  fun t q i j=>h t q j i

theorem shift {a b d : Nat} (h : Separated a b) (e : a=b+d) :
    Separated a d ∧ Separated b d := by
  constructor
  · intro t q u v
    have z : a*t=d*t+b*t := by rw [e];nring
    have w:=u
    rw [z] at w
    exact h t q u (dropped v w)
  · intro t q u v
    exact h t q (by rw [e,nadd_mul]; exact added u v) u

theorem strip {a b t : Nat} (h : Separated a b) (e : a∣b*t) : a∣t :=
  h t a ⟨_,rfl⟩ e

theorem stripPower {a b t n : Nat} (h : Separated a b) (e : a∣b^n*t) : a∣t := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.one_mul] at e; exact e
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm (b^n),nmul_assoc] at e
    exact ih (strip h e)

theorem joined {q a b : Nat} (h : q∣a) (k : a∣b) : q∣b := by
  obtain ⟨y,e⟩:=k
  rw [e]
  exact product_left h _

theorem raiseDivisor {a n : Nat} (h : 0<n) : a∣a^n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl _)
  | succ n => rw [Nat.pow_succ,Nat.mul_comm]; exact ⟨_,rfl⟩

theorem removeFactor {a b g : Nat} (p : 0<g) (h : g*a∣g*b) : a∣b := by
  obtain ⟨q,e⟩:=h
  rw [nmul_assoc] at e
  exact ⟨q,Nat.eq_of_mul_eq_mul_left p e⟩

theorem includeFactor {a b g : Nat} (h : a∣b) : g*a∣g*b := by
  obtain ⟨q,e⟩:=h
  exact ⟨q,by rw [e,nmul_assoc]⟩

theorem normalized {a b g : Nat} (p : 0<g) (h : Greatest (g*a) (g*b) g) :
    Separated a b := by
  intro t q i j
  apply removeFactor p
  apply h.2.2
  · rw [nmul_assoc];exact includeFactor i
  · rw [nmul_assoc];exact includeFactor j

theorem primitiveRatio {x y : Nat} (u : 0<x) (v : 0<y) :
    ∃ a b g, 0<a ∧ 0<b ∧ 0<g ∧ x=g*a ∧ y=g*b ∧ Separated a b := by
  obtain ⟨g,h⟩:=divisor_exists x y
  obtain ⟨a,e⟩:=h.1
  obtain ⟨b,f⟩:=h.2.1
  rw [e,f] at h
  rw [e] at u
  rw [f] at v
  have p:=WilsonWords.positive_left u
  rw [Nat.mul_comm] at u v
  exact ⟨a,b,g,WilsonWords.positive_left u,WilsonWords.positive_left v,
    p,e,f,normalized p h⟩

theorem reducedEqual {a b c d : Nat} (u : 0<a) (r : 0<c)
    (h : Separated a b) (g : Separated c d) (e : a*d=b*c) : a=c ∧ b=d := by
  have ac : a∣c:=strip h ⟨d,e.symm⟩
  have ca : c∣a:=strip g ⟨b,by rw [Nat.mul_comm d, e,Nat.mul_comm b]⟩
  have p:=Nat.le_antisymm (keepSmall r ac) (keepSmall u ca)
  rw [p,Nat.mul_comm b] at e
  exact ⟨p,(Nat.eq_of_mul_eq_mul_left r e).symm⟩

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic CoupledFactor

theorem splitTwo (n : Nat) : 2∣n ∨ OddBase n := by
  induction n with
  | zero => exact Or.inl ⟨0,rfl⟩
  | succ n ih =>
    cases ih with
    | inl e =>
      obtain ⟨v,h⟩:=e
      exact Or.inr ⟨v,by rw [h,Nat.two_mul]⟩
    | inr e =>
      obtain ⟨v,h⟩:=e
      exact Or.inl ⟨v+1,by rw [h,Nat.two_mul];nring⟩

theorem asOdd {n : Nat} (h : ¬2∣n) : OddBase n :=
  (splitTwo _).elim (fun e=>absurd e h) id

theorem oddAndTwo {a : Nat} (h : OddBase a) : Separated a 2 := by
  intro t q u v
  obtain ⟨m,e⟩:=h
  have f : a*t=2*t*m+t := by rw [e,Nat.two_mul];nring
  rw [f] at u
  exact dropped (product_left v m) u

theorem oneIfOdd {a p : Nat} (h : OddBase a) (d : a∣2^p) : a=1 := by
  have u : a∣2^p*1:=by rw [Nat.mul_one];exact d
  have e : a∣1:=stripPower (oddAndTwo h) u
  have v:=(show 0<a from by obtain ⟨q,rfl⟩:=h;exact Nat.succ_pos _)
  exact Nat.le_antisymm (keepSmall (by decide) e) v

theorem exactTwos {n : Nat} (p : 0<n) : ∃ k q,OddBase q ∧ n=2^k*q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases splitTwo n with
    | inr h => exact ⟨0,n,h,(Nat.one_mul n).symm⟩
    | inl h =>
      obtain ⟨w,e⟩:=h
      have u : 0<w := by
        rw [e,Nat.mul_comm] at p
        exact WilsonWords.positive_left p
      have g : w<n := by rw [e,Nat.two_mul];exact Nat.lt_add_of_pos_right u
      obtain ⟨k,q,o,i⟩:=ih w g u
      exact ⟨k+1,q,o,by rw [e,i,Nat.pow_succ];nring⟩

theorem onlyTwos {a p : Nat} (h : 0<a) (v : a∣2^p) : ∃ k,a=2^k := by
  obtain ⟨k,q,o,e⟩:=exactTwos h
  have i : q∣a := ⟨_,e.trans (Nat.mul_comm _ _)⟩
  have j := oneIfOdd o (joined i v)
  exact ⟨k,by rw [e,j,Nat.mul_one]⟩

theorem evenSquare {z : Nat} (h : 2∣z*z) : 2∣z :=
  (splitTwo _).elim id (fun e=>absurd h (oddFree (oddProduct e e)))

theorem squareRoot {x y z : Nat} (e : z*z=4*x*y) :
    ∃ r, z=2*r ∧ r*r=x*y := by
  have d : 2∣z*z:=⟨2*x*y,by rw [e,show 4=2*2 from rfl,←nmul_assoc,←nmul_assoc]⟩
  obtain ⟨r,h⟩:=evenSquare d
  refine ⟨r,h,Nat.eq_of_mul_eq_mul_left (by decide : 0<4) ?_⟩
  rw [h] at e
  calc
    _=(2*r)*(2*r):=exchange (·*·) nmul_assoc Nat.mul_comm 2 2 r r
    _=4*x*y:=e
    _=_:=nmul_assoc _ _ _

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic CoupledFactor

def Coordinates (x y z a b t : Nat) :=
  0<a ∧ 0<b ∧ 0<t ∧ Separated a b ∧ x=a*a*t ∧ y=b*b*t ∧ z=2*a*b*t

theorem primitiveSquare {x y r : Nat} (v : 0<y) (u : 0<r) (e : r*r=x*y) :
    ∃ a b t,Coordinates x y (2*r) a b t := by
  obtain ⟨a,b,g,p,q,w,h,j,i⟩:=primitiveRatio u v
  have core : a*(a*g)=b*x := by
    apply Nat.eq_of_mul_eq_mul_left w
    calc
      _=g*a*(g*a):=by nring
      _=x*(g*b):=by rw [←h,←j,e]
      _=_:=by nring
  have d : b∣a*(a*g):=⟨x,core⟩
  obtain ⟨t,z⟩:=strip (swap i) (strip (swap i) d)
  have f : 0<t:=by rw [z,Nat.mul_comm] at w;exact WilsonWords.positive_left w
  refine ⟨a,b,t,p,q,f,i,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left q
    rw [←core,z];nring
  · rw [j,z];nring
  · rw [h,z];nring

theorem shapeIff {x y z : Nat} (v : 0<y) (w : 0<z) :
    z*z=4*x*y ↔ ∃ a b t, Coordinates x y z a b t := by
  constructor
  · intro j
    obtain ⟨r,h,e⟩:=squareRoot j
    rw [h] at w ⊢
    rw [Nat.mul_comm] at w
    exact primitiveSquare v (WilsonWords.positive_left w) e
  · rintro ⟨a,b,t,_,_,_,_,rfl,rfl,rfl⟩
    exact squareConstraint _ _ _

theorem shapeUnique {x y z a b t c d u : Nat}
    (i : Coordinates x y z a b t) (j : Coordinates x y z c d u) :
    a=c ∧ b=d ∧ t=u := by
  obtain ⟨ap,bp,tp,h,xa,ya,za⟩:=i
  obtain ⟨cp,dp,_,g,xc,yc,zc⟩:=j
  have p : 0<y:=Nat.lt_of_lt_of_eq (Nat.mul_pos (Nat.mul_pos bp bp) tp) ya.symm
  have eq : a*d=b*c := by
    have e : 2*a*y=b*z := by rw [ya,za];nring
    have f : 2*c*y=d*z := by rw [yc,zc];nring
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<2) p)
    calc
      _=d*(2*a*y):=by nring
      _=b*(2*c*y):=by rw [e,f];nring
      _=_:=by nring
  obtain ⟨rfl,rfl⟩:=reducedEqual ap cp h g eq
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ap ap) (xa.symm.trans xc)⟩

theorem orderShape {x y z a b t : Nat} (h : Coordinates x y z a b t) : y<x ↔ b<a := by
  obtain ⟨p,q,v,_,rfl,rfl,_⟩:=h
  constructor
  · intro e;exact Nat.lt_of_not_ge (fun u=>
      Nat.not_lt_of_ge (Nat.mul_le_mul_right _ (Nat.mul_le_mul u u)) e)
  intro e
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right e q)
    (Nat.mul_lt_mul_of_pos_left e p)) v

theorem coordinatesTest {x y z a b t : Nat} (v : Coordinates x y z a b t) :
    Statement x y z ↔ Rim a b t := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl⟩:=v
  exact Iff.rfl

theorem diagonal {x z : Nat} (u : 0<x) (e : z*z=4*x*x) : ¬Statement x x z := by
  obtain ⟨r,j,k⟩:=squareRoot e
  rw [←LcmMonitor.squared,←LcmMonitor.squared] at k
  have v:=identifyBase (by decide : 0<2) k
  rw [j,v]
  have g : x<2*x := by rw [Nat.two_mul];exact Nat.lt_add_of_pos_right u
  intro b
  apply Nat.ne_of_lt (largerBase g (Nat.lt_trans u g))
  rw [Nat.two_mul x, sumPow x]
  rw [Nat.two_mul x] at b
  exact b

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic CoupledFactor

theorem single {a b d : Nat} (h : Separated a b) (e : d∣a) (f : d∣b) : d∣1 := by
  have v:=h 1 d
  rw [Nat.mul_one,Nat.mul_one] at v
  exact v e f

theorem oddAgainst {a b : Nat} (h : Separated a b) (e : 2∣a) : OddBase b :=
  asOdd (fun v=>oddFree (show OddBase 1 from ⟨0,rfl⟩) (single h e v))

theorem mainPower {a b d t : Nat} (q : 0<b) (r : 0<d) (u : 0<t)
    (h : Separated a b) (e : a=b+d) (f : Rim a b t) :
    ∃ k,0<k ∧ a=2^k := by
  have v : b<a:=by rw [e];exact Nat.lt_add_of_pos_right r
  have p:=Nat.lt_trans q v
  have j : a∣b^(2*b*d)*2^(2*a*b) := by
    rw [Nat.mul_comm,←(scaledRestriction q e u).mp f]
    exact product_left (raiseDivisor (Nat.mul_pos (Nat.mul_pos (by decide) p) r)) _
  obtain ⟨k,g⟩:=onlyTwos p (stripPower h j)
  cases Nat.eq_zero_or_pos k with
  | inr w => exact ⟨k,w,g⟩
  | inl w =>
    rw [w,Nat.pow_zero] at g
    exact absurd (Nat.lt_of_le_of_lt (show 1≤b from q) v) (Nat.not_lt_of_ge (Nat.le_of_eq g))

theorem exponentEquality {a b k d l p : Nat}
    (j : OddBase b) (v : OddBase p) (e : a=2^k)
    (f : a^(2*a*d)*(2^l*p)^(d*d)=2^(2*a*b)*b^(2*b*d)) :
    k*(2*a*d)+l*(d*d)=2*a*b := by
  apply termIndex (q:=d*d) (b:=2*b*d) v j
  unfold term
  rw [←f,productPow,iterPow 2 l]
  have g : a^(2*a*d)=2^(k*(2*a*d)) := by
    have r:=congrArg (·^(2*a*d)) e
    exact r.trans (iterPow _ _ _)
  rw [g,sumPow,nmul_assoc]

theorem dividesGap {a b k d l : Nat} (h : Separated a b) (e : a=b+d)
    (i : k*(2*a*d)+l*(d*d)=2*a*b) : d∣2 := by
  obtain ⟨f,g⟩:=shift h e
  apply strip (swap f)
  apply strip (swap g)
  refine ⟨k*(2*a)+l*d,?_⟩
  calc
    _=2*a*b:=by nring
    _=_:=i.symm
    _=_:=by nring

theorem forcedGap {a b d t : Nat} (q : 0<b) (r : 0<d) (u : 0<t)
    (h : Separated a b) (e : a=b+d) (f : Rim a b t) : d=1 := by
  obtain ⟨k,hk,y⟩:=mainPower q r u h e f
  have even : 2∣a := by rw [y];exact raiseDivisor hk
  obtain ⟨l,p,v,w⟩:=exactTwos u
  have z:=(scaledRestriction q e u).mp f
  rw [w] at z
  have i:=exponentEquality (oddAgainst h even) v y z
  have g:=dividesGap h e i
  exact oneIfOdd (p:=1) (oddAgainst (shift h e).1 even) g

theorem reducedForm {a b t : Nat} (v : b<a) (q : 0<b) (u : 0<t)
    (h : Separated a b) (f : Rim a b t) :
    ∃ k,0<k ∧ a=radius k ∧ b=partner k ∧ t=scale k := by
  let d:=a-b
  have e : a=b+d:=(nsub_add (Nat.le_of_lt v)).symm.trans (Nat.add_comm _ _)
  have p : 0<d:=difference_pos v
  obtain ⟨k,hk,y⟩:=mainPower q p u h e f
  have w:=forcedGap q p u h e f
  have i : a=radius k:=y
  have j : b=partner k:=by
    apply nadd_cancel 1
    rw [←radiusForm,←i,e,w]
  rw [i,j] at f
  exact ⟨k,hk,i,j,(recoverScale hk u).mp f⟩

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic

def Data (k x y z : Nat) := x=first k ∧ y=second k ∧ z=goal k
def Either (k x y z : Nat) := Data k x y z ∨ Data k y x z
def Echo (x y z : Nat) := z*z=4*x*y ∧ Statement x y z
def Strict (x y z : Nat) := z*z=4*x*y ∧ Valid x y z

theorem flip {x y z : Nat} (h : Echo x y z) : Echo y x z :=
  ⟨h.1.trans (by nring),(symmetric _ _ _).mp h.2⟩

theorem orderedWords {k x y z : Nat} (h : 0<k) (e : Data k x y z) :
    y<x ∧ 0<z ∧ 0<y ∧ Echo x y z := by
  obtain ⟨rfl,rfl,rfl⟩:=e
  have b : partner k<radius k:=Nat.le_of_eq (radiusForm k).symm
  have a:=radiusPos k
  have p:=partnerPos h
  have t:=scalePos h
  exact ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right b p)
        (Nat.mul_lt_mul_of_pos_left b a)) t,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) a) p) t,
      Nat.mul_pos (Nat.mul_pos p p) t,relation k,everyRim h⟩

theorem positiveRead {k x y z : Nat} (h : 0<k) (e : Either k x y z) :
    0<z ∧ Echo x y z := by
  cases e with
  | inl v =>
    obtain ⟨_,p,_,d⟩:=orderedWords h v
    exact ⟨p,d⟩
  | inr v =>
    obtain ⟨_,p,_,d⟩:=orderedWords h v
    exact ⟨p,flip d⟩

theorem termsPositive {x y z : Nat} (h : 0<z) (e : z*z=4*x*y) :
    0<x ∧ 0<y := by
  have p : 0<4*x*y:=Nat.lt_of_lt_of_eq (Nat.mul_pos h h) e
  have u:=WilsonWords.positive_left p
  rw [Nat.mul_comm] at u p
  exact ⟨WilsonWords.positive_left u,WilsonWords.positive_left p⟩

theorem orientation {x y z : Nat} (p : 0<z) (h : Echo x y z) (v : y<x) :
    ∃ k,0<k ∧ Data k x y z := by
  obtain ⟨a,b,t,i⟩:=(shapeIff (termsPositive p h.1).2 p).mp h.1
  obtain ⟨k,g,u,w,e⟩:=reducedForm ((orderShape i).mp v) i.2.1 i.2.2.1 i.2.2.2.1
    ((coordinatesTest i).mp h.2)
  obtain ⟨_,_,_,_,xa,ya,za⟩:=i
  rw [u,e] at xa
  rw [w,e] at ya
  rw [u,w,e] at za
  exact ⟨k,g,xa,ya,za⟩

theorem positiveIff (x y z : Nat) : 0<z ∧ Echo x y z ↔ ∃ k,0<k ∧ Either k x y z := by
  constructor
  · rintro ⟨v,h⟩
    cases Nat.lt_or_ge y x with
    | inl p =>
      obtain ⟨k,g,e⟩:=orientation v h p
      exact ⟨k,g,Or.inl e⟩
    | inr p =>
      cases Nat.eq_or_lt_of_le p with
      | inl e =>
        rw [e] at h
        exact False.elim (diagonal (termsPositive v h.1).1 h.1 h.2)
      | inr e =>
        obtain ⟨k,g,b⟩:=orientation v (flip h) e
        exact ⟨k,g,Or.inr b⟩
  · rintro ⟨k,u,e⟩
    exact positiveRead u e

theorem strictSwap {x y z : Nat} (v : Strict x y z) : Strict y x z :=
  ⟨v.1.trans (by nring),v.2.2.1,v.2.1,v.2.2.2.1,(symmetric _ _ _).mp v.2.2.2.2⟩

theorem strictRead {k x y z : Nat} (e : Data k x y z) : Strict x y z ↔ 2≤k := by
  obtain ⟨rfl,rfl,rfl⟩:=e
  exact ⟨fun h=>(validIff _).mp h.2,fun h=>⟨relation k,everyIndex h⟩⟩

theorem bothRead {k x y z : Nat} (e : Either k x y z) : Strict x y z ↔ 2≤k := by
  cases e with
  | inl v => exact strictRead v
  | inr v => exact ⟨fun h=>(strictRead v).mp (strictSwap h),fun h=>strictSwap ((strictRead v).mpr h)⟩

theorem strictIff (x y z : Nat) : Strict x y z ↔ ∃ k,2≤k ∧ Either k x y z := by
  constructor
  · intro h
    obtain ⟨k,_,v⟩:=(positiveIff x y z).mp
      ⟨Nat.lt_trans (Nat.succ_pos 0) h.2.2.2.1,h.1,h.2.2.2.2⟩
    exact ⟨k,(bothRead v).mp h,v⟩
  · rintro ⟨k,p,e⟩
    exact (bothRead e).mpr p

theorem distinguish {k x y z : Nat} (h : 0<k) (e : Data k x y z) :
    ¬Data k y x z := fun f=>Nat.not_lt_of_ge (Nat.le_of_lt (orderedWords h e).1)
      (orderedWords h f).1

theorem uniqueIndex {k j x y z : Nat} (u : 0<k) (w : 0<j)
    (v : Either k x y z) (e : Either j x y z) : k=j := by
  cases v with
  | inl p =>
    cases e with
    | inl q => exact singleIndex u w (p.1.symm.trans q.1)
    | inr q => exact absurd (orderedWords w q).1 (Nat.not_lt_of_ge (Nat.le_of_lt (orderedWords u p).1))
  | inr p =>
    cases e with
    | inr q => exact singleIndex u w (p.1.symm.trans q.1)
    | inl q => exact absurd (orderedWords w q).1 (Nat.not_lt_of_ge (Nat.le_of_lt (orderedWords u p).1))

end PowerClassification

namespace PowerClassification
open PowerArc

def Edge (x y z : Nat) := z=0 ∧ ((x=0 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=1 ∧ y=0))

theorem equalsOne (x : Nat) : x^x=1 ↔ x=0 ∨ x=1 := by
  constructor
  · intro j
    cases x with
    | zero => exact Or.inl rfl
    | succ x =>
      cases x with
      | zero => exact Or.inr rfl
      | succ x =>
        have e:=strictSelf (by decide : 0<1) (show 1<x+2 from Nat.succ_le_succ (Nat.succ_pos _))
        exact absurd j (Nat.ne_of_gt e)
  · intro j
    cases j with
    | inl e => rw [e]
    | inr e => rw [e]

theorem zeroValue (y : Nat) : Echo 0 y 0 ↔ y=0 ∨ y=1 := by
  have p : 0*0=4*0*y := by rw [Nat.mul_zero 4,Nat.zero_mul]
  have e : 0^0*y^y=y^y := Nat.one_mul _
  exact ⟨fun h=>(equalsOne _).mp (e.symm.trans h.2),fun h=>⟨p,e.trans ((equalsOne _).mpr h)⟩⟩

theorem zeroIff (x y : Nat) : Echo x y 0 ↔ Edge x y 0 := by
  constructor
  · intro e
    refine ⟨rfl,?_⟩
    cases Nat.eq_zero_or_pos x with
    | inl p =>
      rw [p] at e
      exact ((zeroValue y).mp e).elim (fun h=>Or.inl ⟨p,h⟩) (fun h=>Or.inr (Or.inl ⟨p,h⟩))
    | inr p =>
      have q : y=0 := by
        cases Nat.eq_zero_or_pos y with
        | inl j => exact j
        | inr j => exact absurd e.1 (Nat.ne_of_lt
            (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) p) j))
      rw [q] at e
      exact ((zeroValue x).mp (flip e)).elim (fun h=>Or.inl ⟨h,q⟩)
        (fun h=>Or.inr (Or.inr ⟨h,q⟩))
  · rintro ⟨_,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem edgeGives {x y z : Nat} (h : Edge x y z) : Echo x y z := by
  have v:=h.1
  rw [v] at h ⊢
  exact (zeroIff _ _).mpr h

theorem allNatural (x y z : Nat) :
    Echo x y z ↔ Edge x y z ∨ ∃ k,0<k ∧ Either k x y z := by
  constructor
  · intro h
    cases Nat.eq_zero_or_pos z with
    | inl v => rw [v] at h ⊢;exact Or.inl ((zeroIff _ _).mp h)
    | inr v => exact Or.inr ((positiveIff x y z).mp ⟨v,h⟩)
  · intro h;exact h.elim edgeGives (fun v=>((positiveIff _ _ _).mpr v).2)

theorem degenerate {x y z : Nat} : Data 1 x y z ↔ x=4 ∧ y=1 ∧ z=4 := by
  have i : first 1=4 ∧ second 1=1 ∧ goal 1=4 := by decide
  unfold Data
  rw [i.1,i.2.1,i.2.2]

theorem exampleIff {x y z : Nat} :
    Data 2 x y z ↔ x=2985984 ∧ y=1679616 ∧ z=4478976 := by
  unfold Data
  rw [paper.1,paper.2.1,paper.2.2.1]

theorem boundaryCases (x y z : Nat) :
    Echo x y z ↔ Edge x y z ∨ Either 1 x y z ∨ Strict x y z := by
  refine (allNatural _ _ _).trans ?_
  constructor
  · rintro (v|⟨k,p,b⟩)
    · exact Or.inl v
    right
    cases Nat.eq_or_lt_of_le (show 1≤k from p) with
    | inl j => rw [j];exact Or.inl b
    | inr j => exact Or.inr ((bothRead b).mpr j)
  · rintro (v|e|h)
    · exact Or.inl v
    · exact Or.inr ⟨1,by decide,e⟩
    · obtain ⟨k,p,q⟩:=(strictIff _ _ _).mp h
      exact Or.inr ⟨k,Nat.lt_trans (Nat.succ_pos 0) p,q⟩

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic WilsonWords CoupledFactor WordRecoveryBasis

theorem widthScale {k : Nat} (h : 3≤k) : width∣scale k := by
  have v : 64≤twos k:=Nat.le_trans (by decide : 64≤twos 3) (twosMono h)
  obtain ⟨d,j⟩:=Nat.le.dest v
  unfold scale
  rw [←j,sumPow,nmul_assoc]
  exact ⟨_,rfl⟩

theorem commonFactor {k : Nat} (h : 3≤k) (a : Nat) : width∣a*scale k := by
  rw [Nat.mul_comm]
  exact product_left (widthScale h) _

theorem vanishLow {n : Nat} (h : width∣n) : n%width=0 := by
  obtain ⟨q,e⟩:=h
  have v:=periods 0 q width width_pos
  rw [e,Nat.mul_comm]
  rw [Nat.zero_add] at v
  exact v.trans (modSmall width_pos)

theorem lowVector {k x y z : Nat} (h : 3≤k) (v : Either k x y z) :
    x%width=0 ∧ y%width=0 ∧ z%width=0 := by
  have a : first k%width=0:=vanishLow (commonFactor h _)
  have b : second k%width=0:=vanishLow (commonFactor h _)
  have c : goal k%width=0:=vanishLow (commonFactor h _)
  rcases v with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨a,b,c⟩
  · exact ⟨b,a,c⟩

def FitsOne (x y z : Nat) := x<width ∨ y<width ∨ z<width

theorem allLarge {k x y z : Nat} (h : 3≤k) (v : Either k x y z) : ¬FitsOne x y z := by
  obtain ⟨a,b,c⟩:=lowVector h v
  obtain ⟨_,p,q,r,_⟩:=(bothRead v).mpr (Nat.le_trans (by decide : 2≤3) h)
  have f : ∀{u : Nat},1<u → u%width=0 → u<width → False := by
    intro u i j e
    rw [modSmall e] at j
    rw [j] at i
    exact Nat.not_lt_zero _ i
  rintro (e|e|e)
  · exact f p a e
  · exact f q b e
  · exact f r c e

theorem strictAtWord {x y z : Nat} (r : FitsOne x y z) :
    Strict x y z ↔ Either 2 x y z := by
  constructor
  · intro j
    obtain ⟨k,p,h⟩:=(strictIff _ _ _).mp j
    cases Nat.eq_or_lt_of_le p with
    | inl v => rw [v];exact h
    | inr v => exact absurd r (allLarge v h)
  · intro h;exact (bothRead h).mpr (Nat.le_refl 2)

theorem wholeAtWord {x y z : Nat} (r : FitsOne x y z) :
    Echo x y z ↔ Edge x y z ∨ Either 1 x y z ∨ Either 2 x y z := by
  refine (boundaryCases _ _ _).trans ?_
  constructor
  · intro h;exact h.elim Or.inl (fun j=>Or.inr (j.elim Or.inl (fun q=>Or.inr ((strictAtWord r).mp q))))
  · intro h;exact h.elim Or.inl (fun j=>Or.inr (j.elim Or.inl (fun q=>Or.inr ((strictAtWord r).mpr q))))

theorem contrast {k : Nat} (h : 3≤k) :
    Strict (first k) (second k) (goal k) ∧
    first k%width=0 ∧ second k%width=0 ∧ goal k%width=0 ∧ Echo 0 0 0 ∧ ¬Strict 0 0 0 := by
  have v : Either k (first k) (second k) (goal k) := Or.inl ⟨rfl,rfl,rfl⟩
  obtain ⟨a,b,c⟩:=lowVector h v
  exact ⟨(bothRead v).mpr (Nat.le_trans (by decide : 2≤3) h),a,b,c,⟨rfl,rfl⟩,
    fun j=>absurd j.2.1 (Nat.not_lt_zero _)⟩

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic WilsonWords WordRecoveryBasis
open CoupledFactor (take_if skip_if)

def index (c : Nat) := if c<32 then c else if c<63 then c-31 else 0
def mirror (c : Nat) := if 32≤c then if c<63 then 1 else 0 else 0
def key (k s : Nat) := if 0<k then if k<32 then
    (if s=0 then k else if s=1 then k+31 else 0) else 0 else 0
def Code (c : Nat) := 0<c ∧ c<63
def Tagged (k s : Nat) := 0<k ∧ k≤31 ∧ (s=0 ∨ s=1)

theorem indexRead (c : UInt64) : (pairIndexWord c).toNat=index c.toNat := by
  unfold pairIndexWord index
  by_cases h : c<(32:UInt64)
  · rw [take_if h,take_if (show c.toNat<32 from h)]
  rw [skip_if h,skip_if (show ¬c.toNat<32 from h)]
  by_cases v : c<(63:UInt64)
  · rw [take_if v,take_if (show c.toNat<63 from v)]
    exact difference _ _ (Nat.le_trans (by decide : 31≤32)
      (Nat.le_of_not_gt (show ¬c.toNat<32 from h)))
  rw [skip_if v,skip_if (show ¬c.toNat<63 from v)];rfl

theorem mirrorRead (c : UInt64) : (pairSwapWord c).toNat=mirror c.toNat := by
  unfold pairSwapWord mirror
  by_cases h : (32:UInt64)≤c
  · rw [take_if h,take_if (show 32≤c.toNat from h)]
    by_cases v : c<(63:UInt64)
    · rw [take_if v,take_if (show c.toNat<63 from v)];rfl
    rw [skip_if v,skip_if (show ¬c.toNat<63 from v)];rfl
  rw [skip_if h,skip_if (show ¬32≤c.toNat from h)];rfl

theorem keyRead (k s : UInt64) : (pairKeyWord k s).toNat=key k.toNat s.toNat := by
  unfold pairKeyWord key
  by_cases h : (0:UInt64)<k
  · rw [take_if h,take_if (show 0<k.toNat from h)]
    by_cases v : k<(32:UInt64)
    · rw [take_if v,take_if (show k.toNat<32 from v)]
      by_cases a : s=0
      · rw [take_if a,take_if (show s.toNat=0 from UInt64.toNat_inj.mpr a)]
      rw [skip_if a,skip_if (show ¬s.toNat=0 from fun e=>a (UInt64.toNat_inj.mp e))]
      by_cases b : s=1
      · rw [take_if b,take_if (show s.toNat=1 from UInt64.toNat_inj.mpr b),word_plus]
        exact modSmall (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (show k.toNat<32 from v) 31)
          (by decide : 32+31≤width))
      rw [skip_if b,skip_if (show ¬s.toNat=1 from fun e=>b (UInt64.toNat_inj.mp e))];rfl
    rw [skip_if v,skip_if (show ¬k.toNat<32 from v)];rfl
  rw [skip_if h,skip_if (show ¬0<k.toNat from h)];rfl

theorem smallTag {k : Nat} (h : k≤31) : index k=k ∧ mirror k=0 := by
  have v:=Nat.lt_succ_iff.mpr h
  unfold index mirror
  rw [take_if v,skip_if (Nat.not_le_of_lt v)]
  exact ⟨rfl,rfl⟩

theorem largeTag {k : Nat} (p : 0<k) (v : k≤31) :
    index (k+31)=k ∧ mirror (k+31)=1 := by
  have a : 32≤k+31:=Nat.add_le_add_right (show 1≤k from p) 31
  have b : k+31<63:=Nat.add_lt_add_right (Nat.lt_succ_iff.mpr v) 31
  unfold index mirror
  rw [skip_if (Nat.not_lt_of_ge a),take_if b,take_if a,take_if b,subTail]
  exact ⟨rfl,rfl⟩

theorem keyForm {k s : Nat} (h : Tagged k s) : key k s=k+31*s := by
  unfold key
  rw [take_if h.1,take_if (Nat.lt_succ_iff.mpr h.2.1)]
  cases h.2.2 with
  | inl v => rw [v,take_if rfl,Nat.mul_zero,Nat.add_zero]
  | inr v => rw [v,skip_if (by decide : ¬(1:Nat)=0),take_if rfl,Nat.mul_one]

theorem parseKey {k s : Nat} (h : Tagged k s) :
    Code (key k s) ∧ index (key k s)=k ∧ mirror (key k s)=s := by
  rw [keyForm h]
  cases h.2.2 with
  | inl v =>
    rw [v,Nat.mul_zero,Nat.add_zero]
    exact ⟨⟨h.1,Nat.lt_of_le_of_lt h.2.1 (by decide)⟩,smallTag h.2.1⟩
  | inr v =>
    rw [v,Nat.mul_one]
    exact ⟨⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right k 31),
      Nat.add_lt_add_right (Nat.lt_succ_iff.mpr h.2.1) 31⟩,largeTag h.1 h.2.1⟩

theorem codeForm {c : Nat} (h : Code c) : Tagged (index c) (mirror c) ∧ key (index c) (mirror c)=c := by
  cases Nat.lt_or_ge c 32 with
  | inl e =>
    obtain ⟨u,v⟩:=smallTag (Nat.lt_succ_iff.mp e)
    rw [u,v]
    have t : Tagged c 0:=⟨h.1,Nat.lt_succ_iff.mp e,Or.inl rfl⟩
    exact ⟨t,by rw [keyForm t,Nat.mul_zero,Nat.add_zero]⟩
  | inr e =>
    have u:=CoupledFactor.difference_pos (show 31<c from e)
    have i:=nsub_add (Nat.le_of_lt (show 31<c from e))
    have v : c-31≤31 := nadd_le_cancel 31 (Nat.le_trans (Nat.le_of_eq i) (Nat.lt_succ_iff.mp h.2))
    obtain ⟨a,b⟩:=largeTag u v
    rw [i] at a b
    rw [a,b]
    have t : Tagged (c-31) 1:=⟨u,v,Or.inr rfl⟩
    exact ⟨t,by rw [keyForm t,Nat.mul_one,i]⟩

theorem validCode (c : Nat) : 0<index c ↔ Code c := by
  constructor
  · intro j
    unfold index at j
    cases Nat.lt_or_ge c 32 with
    | inl q =>
      rw [take_if q] at j
      exact ⟨j,Nat.lt_trans q (by decide)⟩
    | inr q =>
      rw [skip_if (Nat.not_lt_of_ge q)] at j
      cases Nat.lt_or_ge c 63 with
      | inl i => exact ⟨Nat.lt_of_lt_of_le (by decide) q,i⟩
      | inr i => rw [skip_if (Nat.not_lt_of_ge i)] at j;exact absurd j (Nat.lt_irrefl _)
  · intro j;exact (codeForm j).1.1

theorem indexMax (c : Nat) : index c≤31 := by
  cases Nat.eq_zero_or_pos (index c) with
  | inl v => rw [v];decide
  | inr v => exact (codeForm ((validCode c).mp v)).1.2.1

theorem onRead (c : UInt64) : pairOnWord c=1 ↔ 2≤index c.toNat := by
  refine (legalActive _).trans ?_
  rw [indexRead]
  exact ⟨fun h=>h.1,fun v=>⟨v,indexMax _⟩⟩

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic WilsonWords
open CoupledFactor (take_if skip_if)

theorem edgeCases (x y : UInt64) :
    pairEdgeWord x y = 0 ∨ (x=0 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) := by
  unfold pairEdgeWord
  by_cases a : x=0
  · rw [take_if a]
    by_cases b : y=0
    · exact Or.inr (Or.inl ⟨a,b⟩)
    rw [skip_if b]
    by_cases d : y=1
    · exact Or.inr (Or.inr (Or.inl ⟨a,d⟩))
    exact Or.inl (skip_if d)
  rw [skip_if a]
  by_cases v : x=1
  · rw [take_if v]
    by_cases b : y=0
    · exact Or.inr (Or.inr (Or.inr ⟨v,b⟩))
    exact Or.inl (skip_if b)
  exact Or.inl (skip_if v)

theorem routeCases (x y m n k : UInt64) :
    pairRouteWord x y m n k=0 ∨ (x=m ∧ y=n) ∨ (x=n ∧ y=m) := by
  unfold pairRouteWord
  by_cases a : x=m
  · rw [take_if a]
    by_cases b : y=n
    · exact Or.inr (Or.inl ⟨a,b⟩)
    exact Or.inl (skip_if b)
  rw [skip_if a]
  by_cases v : x=n
  · rw [take_if v]
    by_cases b : y=m
    · exact Or.inr (Or.inr ⟨v,b⟩)
    exact Or.inl (skip_if b)
  exact Or.inl (skip_if v)

def triples (x y z : UInt64) :=
  (x=2985984 ∧ y=1679616 ∧ z=4478976) ∨ (y=2985984 ∧ x=1679616 ∧ z=4478976)
def fringe (x y z : UInt64) :=
  (z=0 ∧ ((x=0 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=1 ∧ y=0))) ∨
    (x=4 ∧ y=1 ∧ z=4) ∨ (y=4 ∧ x=1 ∧ z=4)

theorem directCases (x y z : UInt64) :
    pairDirectWord x y z=0 ∨ fringe x y z ∨ triples x y z := by
  unfold pairDirectWord
  by_cases h : z=0
  · rw [take_if h]
    exact (edgeCases x y).elim Or.inl (fun j=>Or.inr (Or.inl (Or.inl ⟨h,j⟩)))
  rw [skip_if h]
  by_cases p : z=4
  · rw [take_if p]
    rcases routeCases x y 4 1 1 with q|⟨a,b⟩|⟨b,a⟩
    · exact Or.inl q
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨a,b,p⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨a,b,p⟩)))
  rw [skip_if p]
  by_cases e : z=4478976
  · rw [take_if e]
    rcases routeCases x y 2985984 1679616 2 with q|⟨a,b⟩|⟨b,a⟩
    · exact Or.inl q
    · exact Or.inr (Or.inr (Or.inl ⟨a,b,e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,b,e⟩))
  exact Or.inl (skip_if e)

theorem fringeRead {x y z : UInt64} :
    fringe x y z ↔ Edge x.toNat y.toNat z.toNat ∨ Either 1 x.toNat y.toNat z.toNat := by
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inl ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · exact Or.inl ⟨rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · exact Or.inr (Or.inl (degenerate.mpr ⟨rfl,rfl,rfl⟩))
    · exact Or.inr (Or.inr (degenerate.mpr ⟨rfl,rfl,rfl⟩))
  · rintro (⟨h,e⟩|v|w)
    · refine Or.inl ⟨UInt64.toNat_inj.mp h,?_⟩
      rcases e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
      · exact Or.inl ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b⟩
      · exact Or.inr (Or.inl ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b⟩)
      · exact Or.inr (Or.inr ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b⟩)
    · obtain ⟨a,b,c⟩:=degenerate.mp v
      exact Or.inr (Or.inl ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b,UInt64.toNat_inj.mp c⟩)
    · obtain ⟨a,b,c⟩:=degenerate.mp w
      exact Or.inr (Or.inr ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b,UInt64.toNat_inj.mp c⟩)

theorem triplesRead {x y z : UInt64} :
    triples x y z ↔ Strict x.toNat y.toNat z.toNat := by
  refine Iff.trans ?_ (strictAtWord (Or.inl (word_bound x))).symm
  constructor
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact Or.inl (exampleIff.mpr ⟨rfl,rfl,rfl⟩)
    · exact Or.inr (exampleIff.mpr ⟨rfl,rfl,rfl⟩)
  · rintro (h|h)
    · obtain ⟨a,b,c⟩:=exampleIff.mp h
      exact Or.inl ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b,UInt64.toNat_inj.mp c⟩
    · obtain ⟨a,b,c⟩:=exampleIff.mp h
      exact Or.inr ⟨UInt64.toNat_inj.mp a,UInt64.toNat_inj.mp b,UInt64.toNat_inj.mp c⟩

theorem fringeCodes {x y z : UInt64} (h : fringe x y z) :
    pairDirectWord x y z ≠ 0 ∧ pairOnWord (pairDirectWord x y z)=0 := by
  rcases h with ⟨rfl,h⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem strictCodes {x y z : UInt64} (h : triples x y z) :
    pairDirectWord x y z ≠ 0 ∧ pairOnWord (pairDirectWord x y z)=1 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem detectAll (x y z : UInt64) :
    pairDirectWord x y z ≠ 0 ↔ Echo x.toNat y.toNat z.toNat := by
  refine Iff.trans ?_ (boundaryCases _ _ _).symm
  constructor
  · intro j
    rcases directCases x y z with h|h|h
    · exact False.elim (j h)
    · exact (fringeRead.mp h).elim Or.inl (fun i=>Or.inr (Or.inl i))
    · exact Or.inr (Or.inr (triplesRead.mp h))
  · rintro (h|h|h)
    · exact (fringeCodes (fringeRead.mpr (Or.inl h))).1
    · exact (fringeCodes (fringeRead.mpr (Or.inr h))).1
    · exact (strictCodes (triplesRead.mpr h)).1

theorem detectStrict (x y z : UInt64) :
    pairOnWord (pairDirectWord x y z)=1 ↔ Strict x.toNat y.toNat z.toNat := by
  constructor
  · intro j
    rcases directCases x y z with h|h|h
    · rw [h] at j;exact absurd j (by decide)
    · rw [(fringeCodes h).2] at j;exact absurd j (by decide)
    · exact triplesRead.mp h
  · intro h;exact (strictCodes (triplesRead.mpr h)).2

end PowerClassification

namespace PowerClassification
open PowerArc OlympiadArithmetic WilsonWords WordRecoveryBasis
open CoupledFactor (take_if skip_if)

def locate (s : Nat×Nat) := (index s.1,s.2)
def advance (s : Nat×Nat) (d : Nat) :=
  if 2 ≤ index s.1 then
    let r:=transfer (locate s) d
    (key r.1 (mirror s.1),r.2)
  else s
def motion (s : UInt64×UInt64) (d : UInt64) :=
  (pairAfterWord s.1 s.2 d,pairFuelWord s.1 s.2 d)
def actual (c b d : UInt64) :=
  if pairOnWord c=1 then arcUseWord (pairIndexWord c) b d else 0
def travel (s : UInt64×UInt64) (u : Nat→UInt64) := trajectory motion s u

theorem located {s : Nat×Nat} (h : 2≤index s.1) : Range (locate s).1 :=
  ⟨h,indexMax _⟩

theorem movedTag {s : Nat×Nat} (h : 2≤index s.1) (d : Nat) :
    Tagged (transfer (locate s) d).1 (mirror s.1) := by
  obtain ⟨p,q⟩:=(admission _).mp (persists (located h) d)
  have z:=(validCode _).mp (Nat.lt_of_lt_of_le (by decide : 0<2) h)
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0<2) p,q,(codeForm z).1.2.2⟩

theorem advanceRead {s : Nat×Nat} (h : 2≤index s.1) (d : Nat) :
    locate (advance s d)=transfer (locate s) d ∧ mirror (advance s d).1=mirror s.1 := by
  unfold advance
  rw [take_if h]
  have v:=(parseKey (movedTag h d)).2
  exact ⟨Prod.ext v.1 rfl,v.2⟩

theorem advanceForm {s : Nat×Nat} (h : 2≤index s.1) (d : Nat) :
    advance s d=(s.1+spent (locate s) d,s.2-spent (locate s) d) := by
  obtain ⟨j,e⟩:=codeForm ((validCode _).mp (Nat.lt_of_lt_of_le (by decide : 0<2) h))
  have p := keyForm (movedTag h d)
  change key _ _ = index s.1+spent (locate s) d+31*mirror s.1 at p
  rw [Nat.add_right_comm,←keyForm j,e] at p
  unfold advance
  rw [take_if h]
  exact Prod.ext p rfl

theorem stillOn {s : Nat×Nat} (h : 2≤index s.1) (d : Nat) : 2≤index (advance s d).1 := by
  change 2≤(locate (advance s d)).1
  rw [(advanceRead h d).1]
  exact ((admission _).mp (persists (located h) d)).1

theorem advanceTwice (s : Nat×Nat) (x y : Nat) : advance (advance s x) y=advance s (x+y) := by
  by_cases h : 2≤index s.1
  · have v:=stillOn h x
    have e:=advanceRead h x
    have applyKey (r : Nat×Nat) (d : Nat) (i : 2≤index r.1) :
        advance r d=(key (transfer (locate r) d).1 (mirror r.1),(transfer (locate r) d).2) := by
      unfold advance;rw [take_if i]
    rw [applyKey _ y v,applyKey _ (x+y) h]
    rw [e.1,e.2,addTransfer]
  unfold advance
  rw [skip_if h,skip_if h,skip_if h]

theorem budgetInvariant (s : Nat×Nat) (d : Nat) : (advance s d).1 + (advance s d).2=s.1+s.2 := by
  by_cases h : 2≤index s.1
  · rw [advanceForm h]
    change s.1+spent (locate s) d+(s.2-spent (locate s) d)=_
    rw [Nat.add_assoc,Nat.add_comm (spent (locate s) d),nsub_add (show spent (locate s) d≤s.2 from (limits (locate s) d).2.1)]
  unfold advance
  rw [skip_if h]

theorem motionRead (s : UInt64×UInt64) (d : UInt64) :
    view (motion s d)=advance (view s) d.toNat := by
  change ((pairAfterWord s.1 s.2 d).toNat,(pairFuelWord s.1 s.2 d).toNat)=_
  unfold pairAfterWord pairFuelWord advance
  by_cases h : pairOnWord s.1=1
  · have v : 2≤index (view s).1:=(onRead _).mp h
    rw [take_if h,take_if h,take_if v,keyRead,mirrorRead,afterExact,fuelExact,indexRead]
    rfl
  have v : ¬2≤index (view s).1:=fun e=>h ((onRead _).mpr e)
  rw [skip_if h,skip_if h,skip_if v];rfl

theorem undo (c b d : UInt64) :
    arcRecoverWord (pairAfterWord c b d) (actual c b d)=c ∧
    arcRestoreWord (pairFuelWord c b d) (actual c b d)=b := by
  have i:=motionRead (c,b) d
  by_cases h : pairOnWord c=1
  · have v : 2≤index (view (c,b)).1:=(onRead c).mp h
    rw [advanceForm v] at i
    have a : (pairAfterWord c b d).toNat=c.toNat+spent (index c.toNat,b.toNat) d.toNat :=
      congrArg Prod.fst i
    unfold actual pairFuelWord
    rw [take_if h,take_if h]
    refine ⟨?_,(rewind _ _ _).2⟩
    apply UInt64.toNat_inj.mp
    have r : (arcUseWord (pairIndexWord c) b d).toNat≤(pairAfterWord c b d).toNat := by
      rw [a,readUse,indexRead]
      exact Nat.le_add_left _ _
    unfold arcRecoverWord
    rw [difference _ _ r,a,readUse,indexRead,subTail]
  unfold actual pairAfterWord pairFuelWord
  rw [skip_if h,skip_if h,skip_if h]
  constructor
  · apply UInt64.toNat_inj.mp
    exact difference _ _ (Nat.zero_le _)
  · apply UInt64.toNat_inj.mp
    unfold arcRestoreWord
    rw [word_plus]
    exact modSmall (word_bound b)

theorem travelRead (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    view (travel s u t)=advance (view s) (demand (reading u) t) := by
  induction t with
  | zero =>
    change view s=advance (view s) 0
    by_cases h : 2≤index (view s).1
    · have e : spent (locate (view s)) 0=0 := spentAll.mpr (Nat.zero_le _)
      rw [advanceForm h,e];rfl
    unfold advance;rw [skip_if h]
  | succ t ih =>
    change view (motion (travel s u t) (u t))=advance (view s) (demand (reading u) t+(u t).toNat)
    rw [motionRead,ih,advanceTwice]

theorem travelSum (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    (travel s u t).1.toNat + (travel s u t).2.toNat=s.1.toNat+s.2.toNat := by
  change (view (travel s u t)).1+(view (travel s u t)).2=_
  rw [travelRead]
  exact budgetInvariant (view s) _

theorem travelStable {s : UInt64×UInt64} (h : pairOnWord s.1=1) (u : Nat→UInt64) (t : Nat) :
    pairOnWord (travel s u t).1=1 ∧ pairSwapWord (travel s u t).1=pairSwapWord s.1 := by
  have a : 2≤index (view s).1:=(onRead _).mp h
  constructor
  · apply (onRead _).mpr
    change 2≤index (view (travel s u t)).1
    rw [travelRead]
    exact stillOn a _
  · apply UInt64.toNat_inj.mp
    rw [mirrorRead,mirrorRead]
    change mirror (view (travel s u t)).1=_
    rw [travelRead]
    exact (advanceRead a _).2

theorem lockout {s : UInt64×UInt64} (h : pairOnWord s.1≠1) (u : Nat→UInt64) (t : Nat) :
    travel s u t=s := by
  have v : ¬2≤index (view s).1:=fun e=>h ((onRead _).mpr e)
  have e:=travelRead s u t
  unfold advance at e;rw [skip_if v] at e
  exact Prod.ext (UInt64.toNat_inj.mp (congrArg Prod.fst e))
    (UInt64.toNat_inj.mp (congrArg Prod.snd e))

end PowerClassification

namespace PowerClassification
open PowerArc WilsonWords OlympiadArithmetic
open CoupledFactor (take_if skip_if)

def Contains (c x y z : Nat) :=
  Code c ∧ ((mirror c=0 ∧ Data (index c) x y z) ∨ (mirror c=1 ∧ Data (index c) y x z))

theorem content {c x y z : Nat} (h : Contains c x y z) :
    0<index c ∧ Either (index c) x y z :=
  ⟨(validCode _).mpr h.1,h.2.elim (fun v=>Or.inl v.2) (fun v=>Or.inr v.2)⟩

theorem reveal {c x y z : Nat} (h : Contains c x y z) : 0<z ∧ Echo x y z :=
  positiveRead (content h).1 (content h).2

theorem share {k x y z : Nat} (p : 0<k) (v : k≤31) (e : Either k x y z) :
    ∃ c, Contains c x y z ∧ index c=k := by
  cases e with
  | inl a =>
    obtain ⟨h,i,s⟩:=parseKey (k:=k) (s:=0) ⟨p,v,Or.inl rfl⟩
    exact ⟨_,⟨h,Or.inl ⟨s,by rw [i];exact a⟩⟩,i⟩
  | inr a =>
    obtain ⟨h,i,s⟩:=parseKey (k:=k) (s:=1) ⟨p,v,Or.inr rfl⟩
    exact ⟨_,⟨h,Or.inr ⟨s,by rw [i];exact a⟩⟩,i⟩

theorem tagRange {k x y z : Nat} (p : 0<k) (h : Either k x y z) :
    (∃ c,Contains c x y z) ↔ k≤31 := by
  constructor
  · rintro ⟨c,e⟩
    rw [uniqueIndex p (content e).1 h (content e).2]
    exact indexMax _
  · intro j
    obtain ⟨c,e,_⟩:=share p j h
    exact ⟨c,e⟩

theorem equalCode {c d x y z : Nat} (h : Contains c x y z) (v : Contains d x y z) : c=d := by
  have p:=(content h).1
  have i:=uniqueIndex p (content v).1 (content h).2 (content v).2
  have q:=(codeForm h.1).2
  have r:=(codeForm v.1).2
  have e:=v.2
  rw [←i] at e
  have m : mirror c=mirror d := by
    rcases h.2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases e with ⟨j,l⟩|⟨j,l⟩
    · exact a.trans j.symm
    · exact False.elim (distinguish p b l)
    · exact False.elim (distinguish p b l)
    · exact a.trans j.symm
  rw [i,m] at q
  exact q.symm.trans r

def decodedX (c : UInt64) :=
  if pairSwapWord c=0 then readX (pairIndexWord c) else readY (pairIndexWord c)
def decodedY (c : UInt64) :=
  if pairSwapWord c=0 then readY (pairIndexWord c) else readX (pairIndexWord c)
def decodedZ (c : UInt64) := readZ (pairIndexWord c)

theorem readContent {c : UInt64} (h : pairOnWord c=1) :
    Contains c.toNat (decodedX c) (decodedY c) (decodedZ c) := by
  have a:=(validCode _).mp (Nat.lt_of_lt_of_le (by decide : 0<2) ((onRead _).mp h))
  have v : Data (index c.toNat) (readX (pairIndexWord c)) (readY (pairIndexWord c))
      (decodedZ c) := by
    rw [←indexRead]
    exact sameValues (k:=pairIndexWord c) h
  refine ⟨a,?_⟩
  unfold decodedX decodedY
  cases (codeForm a).1.2.2 with
  | inl i =>
    have q : pairSwapWord c=0:=UInt64.toNat_inj.mp ((mirrorRead c).trans i)
    rw [take_if q,take_if q]
    exact Or.inl ⟨i,v⟩
  | inr i =>
    have q : pairSwapWord c=1:=UInt64.toNat_inj.mp ((mirrorRead c).trans i)
    have r : pairSwapWord c≠0:=fun j=>absurd (q.symm.trans j) (by decide)
    rw [skip_if r,skip_if r]
    exact Or.inr ⟨i,v⟩

theorem readStrict {c : UInt64} (h : pairOnWord c=1) :
    Strict (decodedX c) (decodedY c) (decodedZ c) :=
  (bothRead (content (readContent h)).2).mpr ((onRead _).mp h)

theorem readOneCode {c d : UInt64} (h : pairOnWord c=1) (v : pairOnWord d=1)
    (x : decodedX c=decodedX d) (y : decodedY c=decodedY d) (z : decodedZ c=decodedZ d) :
    c=d := by
  have p:=readContent h
  rw [x,y,z] at p
  exact UInt64.toNat_inj.mp (equalCode p (readContent v))

theorem directContent {x y z : UInt64} (h : Strict x.toNat y.toNat z.toNat) :
    Contains (pairDirectWord x y z).toNat x.toNat y.toNat z.toNat := by
  rcases triplesRead.mpr h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨⟨by decide,by decide⟩,Or.inl ⟨rfl,exampleIff.mpr ⟨rfl,rfl,rfl⟩⟩⟩
  · exact ⟨⟨by decide,by decide⟩,Or.inr ⟨rfl,exampleIff.mpr ⟨rfl,rfl,rfl⟩⟩⟩

theorem sameTriple {c x y z u v w : Nat} (a : Contains c x y z) (b : Contains c u v w) :
    x=u ∧ y=v ∧ z=w := by
  rcases a.2 with ⟨i,j⟩|⟨i,j⟩ <;> rcases b.2 with ⟨k,l⟩|⟨k,l⟩
  · exact ⟨j.1.trans l.1.symm,j.2.1.trans l.2.1.symm,j.2.2.trans l.2.2.symm⟩
  · exact False.elim (absurd (i.symm.trans k) (by decide))
  · exact False.elim (absurd (i.symm.trans k) (by decide))
  · exact ⟨j.2.1.trans l.2.1.symm,j.1.trans l.1.symm,j.2.2.trans l.2.2.symm⟩

theorem directRestore {x y z : UInt64} (h : Strict x.toNat y.toNat z.toNat) :
    let c:=pairDirectWord x y z
    decodedX c=x.toNat ∧ decodedY c=y.toNat ∧ decodedZ c=z.toNat :=
  sameTriple (readContent ((detectStrict _ _ _).mpr h)) (directContent h)

theorem exactlyEncoded {x y z k : Nat} (p : 2≤k) (h : Either k x y z) :
    (∃ c : UInt64,pairOnWord c=1 ∧ decodedX c=x ∧ decodedY c=y ∧ decodedZ c=z) ↔
      Storable k := by
  have i:=Nat.lt_of_lt_of_le (by decide : 0<2) p
  constructor
  · rintro ⟨c,w,rfl,rfl,rfl⟩
    exact (admission k).mpr ⟨p,(tagRange i h).mp ⟨_,readContent w⟩⟩
  · intro j
    obtain ⟨m,e,f⟩:=share i ((admission _).mp j).2 h
    let c:=UInt64.ofNat m
    have q : c.toNat=m:=WordRecoveryBasis.modSmall
      (Nat.lt_trans e.1.2 (by decide : 63<width))
    have v : pairOnWord c=1:= (onRead c).mpr (by rw [q,f];exact p)
    have g:=readContent v
    rw [q] at g
    exact ⟨c,v,sameTriple g e⟩

theorem travelSolution {s : UInt64×UInt64} (h : pairOnWord s.1=1) (u : Nat→UInt64) (t : Nat) :
    let c:=(travel s u t).1
    Strict (decodedX c) (decodedY c) (decodedZ c) ∧
      Contains c.toNat (decodedX c) (decodedY c) (decodedZ c) :=
  ⟨readStrict (travelStable h u t).1,readContent (travelStable h u t).1⟩

theorem travelCost {s : UInt64×UInt64} (h : pairOnWord s.1=1) (u : Nat→UInt64) (t : Nat) :
    let c:=(travel s u t).1
    let d:=demand (reading u) t
    index c.toNat=index s.1.toNat+d ↔ d≤s.2.toNat ∧ Storable (index s.1.toNat+d) := by
  dsimp only
  have a : 2≤index (view s).1:=(onRead _).mp h
  change (locate (view (travel s u t))).1=_ ↔ _
  rw [travelRead,(advanceRead a _).1]
  exact fullRequest (locate (view s)) _ (located a)

end PowerClassification

namespace PowerClassification
open PowerArc WilsonWords
open CoupledFactor (take_if skip_if)

theorem codeUsed {k s : Nat} :
    0<key k s ↔ Tagged k s := by
  constructor
  · intro j
    unfold key at j
    by_cases p : 0<k
    · rw [take_if p] at j
      by_cases v : k<32
      · rw [take_if v] at j
        refine ⟨p,Nat.lt_succ_iff.mp v,?_⟩
        by_cases e : s=0
        · exact Or.inl e
        by_cases f : s=1
        · exact Or.inr f
        rw [skip_if e,skip_if f] at j;exact absurd j (Nat.lt_irrefl _)
      rw [skip_if v] at j;exact absurd j (Nat.lt_irrefl _)
    rw [skip_if p] at j;exact absurd j (Nat.lt_irrefl _)
  · intro j;exact (parseKey j).1.1

theorem keyActive (k s : UInt64) :
    pairOnWord (pairKeyWord k s)=1 ↔ Storable k.toNat ∧ (s=0 ∨ s=1) := by
  refine (onRead _).trans ?_
  rw [keyRead]
  constructor
  · intro h
    have q:=codeUsed.mp ((validCode _).mp (Nat.lt_of_lt_of_le (by decide : 0<2) h)).1
    rw [(parseKey q).2.1] at h
    exact ⟨(admission _).mpr ⟨h,q.2.1⟩,
      q.2.2.elim (fun p=>Or.inl (UInt64.toNat_inj.mp p)) (fun p=>Or.inr (UInt64.toNat_inj.mp p))⟩
  · rintro ⟨v,j⟩
    obtain ⟨u,w⟩:=(admission _).mp v
    have i : Tagged k.toNat s.toNat := ⟨Nat.lt_of_lt_of_le (by decide : 0<2) u,w,
      j.elim (fun p=>Or.inl (UInt64.toNat_inj.mpr p)) (fun p=>Or.inr (UInt64.toNat_inj.mpr p))⟩
    rw [(parseKey i).2.1]
    exact u

theorem timeLimit (s : UInt64×UInt64) (u : Nat→UInt64)
    (p : ∀j,0<(u j).toNat) (t a : Nat) (v : 29≤t) :
    travel s u (t+a)=travel s u t := by
  by_cases h : pairOnWord s.1=1
  · have q : 2≤index (view s).1:=(onRead _).mp h
    have j:=activeBudget (s:=(pairIndexWord s.1,s.2)) h
    change budget ((pairIndexWord s.1).toNat,s.2.toNat)≤29 at j
    rw [indexRead] at j
    have e : budget (locate (view s))≤demand (reading u) t :=
      Nat.le_trans j (Nat.le_trans v (threshold _ p t))
    have f : view (travel s u (t+a))=view (travel s u t) := by
      rw [travelRead,travelRead,advanceForm q,advanceForm q]
      unfold spent
      rw [exhausted (Nat.le_trans e (neverLess (Nat.le_add_right t a) (reading u))),exhausted e]
    exact Prod.ext (UInt64.toNat_inj.mp (congrArg Prod.fst f))
      (UInt64.toNat_inj.mp (congrArg Prod.snd f))
  rw [lockout h,lockout h]

theorem timeReached :
    travel (33,29) (fun _=>1) 28=(61,1) ∧ travel (33,29) (fun _=>1) 29=(62,0) ∧
    travel (32,29) (fun _=>1) 29=(32,29) := by decide +kernel

theorem measuredCodes :
    pairDirectWord 0 0 0=63 ∧ pairDirectWord 0 1 0=64 ∧ pairDirectWord 1 0 0=65 ∧
    pairDirectWord 4 1 4=1 ∧ pairDirectWord 1 4 4=32 ∧
    pairDirectWord 2985984 1679616 4478976=2 ∧ pairDirectWord 1679616 2985984 4478976=33 :=
  by decide +kernel

theorem progressNeeded :
    motion (33,2) 1=motion (34,1) 0 ∧ ((33,2) : UInt64×UInt64)≠(34,1) :=
  by decide +kernel

end PowerClassification
