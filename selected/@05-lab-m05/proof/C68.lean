/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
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

private theorem divides_sum {p a b : Nat} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a+b := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u+v, by rw [hu,hv,Nat.mul_add]⟩

-- Subtractive Euclid transports every predicate closed under positive differences.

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

end CoupledFactor

namespace CoupledFactor
open OlympiadArithmetic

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

theorem identifyPower {a h k : Nat} (v : 1<a) (e : a^h=a^k) : h=k :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun z=>Nat.not_lt_of_ge (Nat.le_of_eq e) (largerPower v z)))
    (Nat.le_of_not_gt (fun z=>Nat.not_lt_of_ge (Nat.le_of_eq e.symm) (largerPower v z)))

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

theorem scaleUnique {a b c d t s : Nat} (u : 0<t) (v : 0<s) (i : 0<a) (j : 0<b)
    (e : a+b=c+d) (p : 0<d) (h : Statement (a*t) (b*t) (c*t))
    (g : Statement (a*s) (b*s) (c*s)) : t=s :=
  identifyBase p (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos i) (Nat.pow_pos j))
    (((scaleReduction u e).mp h).trans ((scaleReduction v e).mp g).symm))

end PowerArc

namespace PowerArc
open OlympiadArithmetic

def Rim (m n t : Nat) := Statement ((m*m)*t) ((n*n)*t) ((2*m*n)*t)
def rimValid (m n t : Nat) := Valid ((m*m)*t) ((n*n)*t) ((2*m*n)*t)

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

theorem firstExample : Valid 2985984 1679616 4478976 := by
  obtain ⟨a,b,c,_⟩:=paper
  rw [←a,←b,←c]
  exact everyIndex (Nat.le_refl _)

end PowerArc

namespace PowerArc
open OlympiadArithmetic

theorem excess (k : Nat) : first k+second k=goal k+scale k := by
  unfold first second goal
  rw [←nadd_mul,sumSquares (radiusForm k),Nat.mul_one,nadd_mul,Nat.one_mul]

theorem relation (k : Nat) : goal k*goal k=4*first k*second k := squareConstraint _ _ _

theorem relativeOrder {k : Nat} (h : 2≤k) :
    second k<first k ∧ first k<goal k := by
  have p:=Nat.lt_trans (Nat.succ_pos 0) h
  have l : partner k<radius k:=Nat.le_of_eq (radiusForm k).symm
  have d : radius k<2*partner k := by
    rw [radiusForm,Nat.two_mul]
    exact Nat.add_lt_add_left (Nat.le_trans h (partnerBound _)) _
  constructor
  · apply Nat.mul_lt_mul_of_pos_right _ (scalePos p)
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right l (partnerPos p))
      (Nat.mul_lt_mul_of_pos_left l (radiusPos k))
  · apply Nat.mul_lt_mul_of_pos_right _ (scalePos p)
    rw [Nat.mul_comm 2 (radius k),nmul_assoc]
    exact Nat.mul_lt_mul_of_pos_left d (radiusPos k)

theorem indexLower {k : Nat} (h : 0<k) : k≤second k :=
  Nat.le_trans (Nat.le_of_eq (show k=k*1*1 by rw [Nat.mul_one,Nat.mul_one]))
    (Nat.mul_le_mul (Nat.mul_le_mul (partnerBound k) (partnerPos h)) (scalePos h))

theorem beyond (u : Nat) :
    ∃ k,Valid (first k) (second k) (goal k) ∧ u<second k ∧ second k<first k ∧ first k<goal k := by
  have h : 2≤u+2:=Nat.le_add_left _ _
  have s : 0<u+2:=Nat.succ_pos _
  exact ⟨_,everyIndex h,Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ _)) (indexLower s),
    relativeOrder h⟩

theorem sameIndex {k j : Nat} (h : 0<k)
    (x : first k=first j) (y : second k=second j) (z : goal k=goal j) : k=j := by
  have e:=excess k
  rw [x,y,z,excess j,Nat.add_comm (goal j),Nat.add_comm (goal j)] at e
  have s:=nadd_cancel (goal j) e
  unfold first at x
  rw [s] at x
  have f:=Nat.eq_of_mul_eq_mul_right (scalePos h) x
  rw [←LcmMonitor.squared,←LcmMonitor.squared] at f
  exact identifyPower (by decide : 1<(2:Nat)) (identifyBase (by decide : 0<(2:Nat)) f)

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

theorem oddPartner {k : Nat} (h : 0<k) : OddBase (partner k) := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k =>
    refine ⟨partner k,?_⟩
    apply nadd_cancel 1
    rw [←radiusForm,nextRadius,radiusForm k]
    nring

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

theorem termIff {n p q a b : Nat} (u : OddBase n) (h : 1<n) :
    term n p q=term n a b ↔ p=a ∧ q=b := by
  constructor
  · intro j
    have e:=termIndex u u j
    rw [e] at j
    exact ⟨e,identifyPower h (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) j)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem termAgrees {k : Nat} (h : 2≤k) (p q : Nat) :
    Rim (radius k) (partner k) (term (partner k) p q) ↔ p=twos k ∧ q=rest k := by
  have v:=(Nat.lt_trans (Nat.succ_pos 0) h)
  have f : 0<term (partner k) p q:=Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (partnerPos v))
  exact (recoverScale v f).trans (termIff (oddPartner v) (Nat.le_trans h (partnerBound _)))

theorem firstRead (k : Nat) : first k=term (partner k) (xExp k) (rest k) := by
  unfold first radius scale term xExp
  rw [sumPow,sumPow];nring
theorem secondRead (k : Nat) : second k=term (partner k) (twos k) (yExp k) := by
  unfold second scale term yExp
  rw [sumPow,LcmMonitor.squared];nring
theorem goalRead (k : Nat) : goal k=term (partner k) (zExp k) (finalExp k) := by
  unfold goal radius scale term zExp finalExp
  rw [Nat.pow_succ,Nat.pow_succ,sumPow];nring

theorem decodedSolution {k : Nat} (h : 2≤k) :
    Valid (term (partner k) (xExp k) (rest k)) (term (partner k) (twos k) (yExp k))
      (term (partner k) (zExp k) (finalExp k)) := by
  rw [←firstRead,←secondRead,←goalRead]
  exact everyIndex h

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

theorem onlyDirect (k : Nat) :
    Valid (first k) (second k) (goal k) ∧ first k<width ∧ second k<width ∧ goal k<width ↔ k=2 := by
  constructor
  · intro h
    cases Nat.eq_or_lt_of_le ((validIff _).mp h.1) with
    | inl e => exact e.symm
    | inr e =>
      have g : first 3≤first k := by
        cases Nat.eq_or_lt_of_le (show 3≤k from e) with
        | inl j => exact Nat.le_of_eq (congrArg _ j)
        | inr q => exact Nat.le_of_lt (firstGrowth (by decide) q)
      exact absurd h.2.1 (Nat.not_lt_of_ge (Nat.le_trans (by decide +kernel : width≤first 3) g))
  · intro h;rw [h]
    exact ⟨everyIndex (by decide),by decide +kernel⟩

theorem hugePower {k : Nat} (h : 2≤k) : width≤goal k^goal k := by
  have e : first 2≤first k := by
    cases Nat.eq_or_lt_of_le h with
    | inl j => exact Nat.le_of_eq (congrArg first j)
    | inr q => exact Nat.le_of_lt (firstGrowth (by decide) q)
  have f : 64≤goal k:=Nat.le_trans (by decide +kernel : 64≤first 2)
    (Nat.le_trans e (Nat.le_of_lt (relativeOrder h).2))
  have p : 2≤goal k:=(everyIndex h).2.2.1
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) f) (Nat.pow_le_pow_left p _)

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

theorem onIff (k : UInt64) : arcOnWord k=1 ↔ Storable k.toNat :=
  (legalActive k).trans (admission _).symm

theorem dormant {k : UInt64} (h : arcOnWord k≠1) :
    arcPowerWord k=0 ∧ arcBaseWord k=0 ∧ arcTwosWord k=0 ∧ arcRestWord k=0 ∧
    arcLeftWord k=0 ∧ arcRightWord k=0 ∧ arcGoalWord k=0 ∧ arcLastWord k=0 := by
  have b : arcBaseWord k=0 := by unfold arcBaseWord;rw [skip_if h]
  refine ⟨?_,b,?_,?_,?_,?_,?_,?_⟩
  · unfold arcPowerWord;rw [skip_if h]
  · unfold arcTwosWord;rw [skip_if h]
  · unfold arcRestWord;rw [b];rfl
  · unfold arcLeftWord;rw [skip_if h]
  · unfold arcRightWord;rw [skip_if h]
  · unfold arcGoalWord;rw [skip_if h]
  · unfold arcLastWord;rw [skip_if h]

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

theorem trueEquation (k : UInt64) :
    Valid (readX k) (readY k) (readZ k) ↔ arcOnWord k=1 := by
  constructor
  · intro j
    by_cases e : arcOnWord k=1
    · exact e
    obtain ⟨_,a,_,b,x,_⟩:=dormant e
    have d:=j.1
    unfold readX at d
    rw [a,b,x] at d
    exact absurd d (Nat.lt_irrefl 1)
  · intro h
    obtain ⟨a,b,c⟩:=sameValues h
    rw [a,b,c]
    exact ((onIff _).mp h).1

theorem outputInjection {k j : UInt64} (a : arcOnWord k=1) (b : arcOnWord j=1)
    (x : readX k=readX j) (y : readY k=readY j) (z : readZ k=readZ j) : k=j := by
  obtain ⟨i,u,v⟩:=sameValues a
  obtain ⟨o,w,d⟩:=sameValues b
  rw [i,o] at x
  rw [u,w] at y
  rw [v,d] at z
  exact UInt64.toNat_inj.mp (sameIndex (Nat.lt_trans (Nat.succ_pos 0) ((legalActive _).mp a).1) x y z)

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

theorem checkIff (k n a b : UInt64) :
    arcCheckWord k n a b=1 ↔ Range k.toNat ∧ n.toNat+1=2^k.toNat ∧
      Rim (n.toNat+1) n.toNat (term n.toNat a.toNat b.toNat) := by
  refine (packedIff _ _ _ _).trans ?_
  constructor
  · rintro ⟨q,e,v⟩
    rw [e,←radiusForm]
    exact ⟨q,rfl,(termAgrees q.1 _ _).mpr v⟩
  · rintro ⟨q,h,e⟩
    have n0 : n.toNat=partner k.toNat := OlympiadArithmetic.nadd_cancel 1
      (h.trans (radiusForm _))
    rw [n0,←radiusForm] at e
    exact ⟨q,n0,(termAgrees q.1 _ _).mp e⟩

theorem matchValid {k n a b : UInt64} (h : arcCheckWord k n a b=1) :
    rimValid (n.toNat+1) n.toNat (term n.toNat a.toNat b.toNat) := by
  obtain ⟨v,e,p,q⟩:=(packedIff _ _ _ _).mp h
  rw [e,p,q,←radiusForm]
  exact everyIndex v.1

theorem encoderSelf {k : UInt64} (h : arcOnWord k=1) :
    arcCheckWord k (arcBaseWord k) (arcTwosWord k) (arcRestWord k)=1 :=
  (checkInputs _ _ _ _).mpr ⟨h,rfl,rfl,rfl⟩

end PowerArc

namespace PowerArc
open WilsonWords WordRecoveryBasis OlympiadArithmetic

theorem strictSelf {a b : Nat} (h : 0<a) (v : a<b) : a^a<b^b :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right h (Nat.le_of_lt v))
    (largerBase v (Nat.lt_trans h v))

theorem vanish {a n : Nat} (u : 2∣a) (h : 64≤n) : (a^n)%width=0 := by
  obtain ⟨m,rfl⟩:=u
  have t : 2^n=2^(n-64)*width :=
    (congrArg (fun j=>2^j) (nsub_add h).symm).trans (sumPow _ _ _)
  rw [productPow,t]
  rw [nmul_assoc,Nat.mul_comm width,←nmul_assoc]
  have f:=periods 0 (2^(n-64)*m^n) width width_pos
  rw [Nat.zero_add] at f
  exact f.trans (modSmall width_pos)

theorem lostEvidence {x y z : Nat} (e : Statement x y z) (v : 64≤z) (u : 2∣z)
    {d : Nat} (p : 0<d) :
    ¬Statement x y (z+2*d) ∧ (x^x*y^y)%width=0 ∧ ((z+2*d)^(z+2*d))%width=0 := by
  have g : z<z+2*d := Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) p)
  refine ⟨?_,?_,?_⟩
  · intro j
    have f:=(show x^x*y^y=z^z from e).symm.trans j
    exact absurd f (Nat.ne_of_lt (strictSelf (Nat.lt_of_lt_of_le (by decide) v) g))
  · rw [show x^x*y^y=z^z from e]
    exact vanish u v
  · exact vanish (CoupledFactor.added u ⟨_,rfl⟩) (Nat.le_trans v (Nat.le_of_lt g))

theorem aliasExample {d : Nat} (p : 0<d) :
    ¬Statement 2985984 1679616 (4478976+2*d) ∧
    (2985984^2985984*1679616^1679616)%width=0 ∧
    ((4478976+2*d)^(4478976+2*d))%width=0 :=
  lostEvidence firstExample.2.2.2 (by decide) ⟨2239488,rfl⟩ p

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

theorem conserved (s : Nat×Nat) (d : Nat) :
    (transfer s d).1 + (transfer s d).2 = s.1+s.2 := by
  change s.1+spent s d+(s.2-spent s d)=_
  rw [Nat.add_assoc,Nat.add_comm (spent s d),nsub_add (limits s d).2.1]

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

theorem ambiguous : move (2,3) 1=move (3,2) 0 ∧ ((2,3) : UInt64×UInt64)≠(3,2) :=
  by decide +kernel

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

theorem observed (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    view (machine s u t)=transfer (view s) (demand (reading u) t) :=
  (allTicks s u t).trans (collected _ _ _)

theorem readAt (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    (machine s u t).1.toNat=s.1.toNat+spent (view s) (demand (reading u) t) :=
  congrArg Prod.fst (observed s u t)

theorem conservation (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    (machine s u t).1.toNat+(machine s u t).2.toNat=s.1.toNat+s.2.toNat := by
  change (view (machine s u t)).1+(view (machine s u t)).2=_
  rw [observed]
  exact conserved _ _

theorem allowed (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) (h : arcOnWord s.1=1) :
    (machine s u t).1.toNat=s.1.toNat+demand (reading u) t ↔
      demand (reading u) t≤s.2.toNat ∧ Storable (s.1.toNat+demand (reading u) t) := by
  rw [readAt]
  exact fullRequest (view s) _ ((legalActive _).mp h)

theorem machineLaw (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat) :
    let k:=(machine s u t).1
    Valid (readX k) (readY k) (readZ k) ↔
      Range (s.1.toNat+spent (view s) (demand (reading u) t)) := by
  dsimp only
  exact ((trueEquation _).trans (legalActive _)).trans (by rw [readAt])

theorem stableTrajectory (s : UInt64×UInt64) (u : Nat→UInt64) (t : Nat)
    (h : arcOnWord s.1=1) :
    let k:=(machine s u t).1
    arcOnWord k=1 ∧ Valid (readX k) (readY k) (readZ k) ∧ readX k=first k.toNat ∧
       readY k=second k.toNat ∧ readZ k=goal k.toNat := by
  have e : arcOnWord (machine s u t).1=1 := by
    apply (onIff _).mpr
    rw [readAt]
    exact persists (s:=view s) ((legalActive _).mp h) _
  exact ⟨e,(trueEquation _).mpr e,sameValues e⟩

theorem threshold (u : Nat→Nat) (v : ∀ i,0<u i) (t : Nat) : t≤demand u t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact Nat.add_le_add ih (v t)

theorem waitBound (s : Nat×Nat) : budget s≤31 :=
  Nat.le_trans (capBounds _ _).2 (Nat.sub_le 31 _)

theorem stopped (s : Nat×Nat) (u : Nat→Nat) (t : Nat) (v : ∀i,0<u i) (h : budget s≤t) :
    life s u t=(s.1+budget s,s.2-budget s) := by
  have e : spent s (demand u t)=budget s := exhausted (Nat.le_trans h (threshold u v t))
  rw [collected]
  unfold transfer;rw [e]

theorem constantAfter (s : UInt64×UInt64) (u : Nat→UInt64) (t j : Nat)
    (v : ∀i,0<(u i).toNat) (h : 31≤t) :
    machine s u (t+j)=machine s u t := by
  have e : budget (view s)≤t := Nat.le_trans (waitBound _) h
  have f : view (machine s u (t+j))=view (machine s u t) := by
    rw [allTicks,allTicks,stopped _ (reading u) _ v (Nat.le_trans e (Nat.le_add_right t j)),stopped _ (reading u) _ v e]
  exact Prod.ext (UInt64.toNat_inj.mp (congrArg Prod.fst f))
    (UInt64.toNat_inj.mp (congrArg Prod.snd f))

theorem sharpTime :
    machine (0,31) (fun _=>1) 30=(30,1) ∧ machine (0,31) (fun _=>1) 31=(31,0) ∧
    machine (2,29) (fun _=>1) 28=(30,1) ∧ machine (2,29) (fun _=>1) 29=(31,0) :=
  by decide +kernel

end PowerArc

namespace PowerArc
open WilsonWords

theorem singleIndex {i j : Nat} (a : 0<i) (b : 0<j) (h : first i=first j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun z=>absurd h.symm (Nat.ne_of_lt (firstGrowth b z))))
    (Nat.le_of_not_gt (fun z=>absurd h (Nat.ne_of_lt (firstGrowth a z))))

theorem indexFromOne {k j : UInt64} (a : arcOnWord k=1) (b : arcOnWord j=1)
    (e : readX k=readX j) : k=j := by
  rw [(sameValues a).1,(sameValues b).1] at e
  exact UInt64.toNat_inj.mp (singleIndex (Nat.lt_trans (Nat.succ_pos 0) ((legalActive _).mp a).1)
    (Nat.lt_trans (Nat.succ_pos 0) ((legalActive _).mp b).1) e)

theorem agreement {s : UInt64×UInt64} (h : arcOnWord s.1=1) (u : Nat→UInt64) (t : Nat) :
    let d:=demand (reading u) t
    readX (machine s u t).1=first (s.1.toNat+d) ↔ d≤s.2.toNat ∧ Storable (s.1.toNat+d) := by
  dsimp only
  have v:=(stableTrajectory s u t h).1
  rw [(sameValues v).1]
  refine Iff.trans ?_ (allowed s u t h)
  exact ⟨singleIndex (Nat.lt_trans (Nat.succ_pos 0) ((legalActive _).mp v).1)
    (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.succ_pos 0) ((legalActive _).mp h).1)
      (Nat.le_add_right _ _)),congrArg first⟩

theorem neverLess {i j : Nat} (v : i≤j) (u : Nat→Nat) : demand u i≤demand u j := by
  induction v with
  | refl => exact Nat.le_refl _
  | step k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem agreementThrough {s : UInt64×UInt64} (h : arcOnWord s.1=1) (u : Nat→UInt64) (t : Nat) :
    (∀ i,i≤t → readX (machine s u i).1=first (s.1.toNat+demand (reading u) i)) ↔
      demand (reading u) t≤s.2.toNat ∧ Storable (s.1.toNat+demand (reading u) t) := by
  have a:=(legalActive _).mp h
  constructor
  · intro j;exact (agreement h u t).mp (j _ (Nat.le_refl _))
  · intro j i v
    have d:=neverLess v (reading u)
    exact (agreement h u i).mpr ⟨Nat.le_trans d j.1,
      (admissionAfter a).mpr (Nat.le_trans d ((admissionAfter a).mp j.2))⟩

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

theorem noDrive (t : Nat) (s : UInt64×UInt64) : machine s (fun _=>0) t=s := by
  have h : demand (reading (fun _=>0)) t=0 := by
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  have f:=observed s (fun _=>0) t
  rw [h] at f
  have e : spent (view s) 0=0 := spentAll.mpr (Nat.zero_le _)
  unfold transfer at f
  rw [e] at f
  exact Prod.ext (UInt64.toNat_inj.mp (congrArg Prod.fst f))
    (UInt64.toNat_inj.mp (congrArg Prod.snd f))

end PowerArc
