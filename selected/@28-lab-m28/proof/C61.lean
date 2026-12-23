/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Exact descent and the least size of the clock record

The equation selects a path of conjugate pairs. Two residues and a strict
drop test protect its word implementation. Count transitions separately
from the final inspection. Inversion uses the verified endpoint together
with the elapsed number of transitions.
-/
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

def wilsonReduceWord (p a : UInt64) : UInt64 :=
  if p < 2 then 0 else if a < p then a else wilsonFoldWord p 1 a

def wilsonMulWord (p a b : UInt64) : UInt64 :=
  if p < 2 then 0 else wilsonFoldWord p (wilsonReduceWord p a) b

def wilsonCursorWord (p k : UInt64) : UInt64 :=
  if p < 2 then k else if k < p-1 then k+1 else k

def wilsonFactorWord (p k : UInt64) : UInt64 :=
  if p < 2 then 1 else if k < p-1 then k+1 else 1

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
open WordRecoveryBasis Wilson

theorem divide_iff {p n : Nat} (hp : 0<p) : p ∣ n ↔ n%p=0 := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := h
    rw [e,Nat.mul_comm,←Nat.zero_add (q*p),periods _ _ _ hp]
    rfl
  · intro eq
    obtain ⟨q,hq⟩ := rebuild hp n
    exact ⟨q,by rw [eq,Nat.zero_add,Nat.mul_comm] at hq; exact hq.symm⟩

end WilsonWords

namespace WilsonWords
open Wilson WordRecoveryBasis
abbrev State := UInt64 × UInt64

def tick (p : UInt64) (s : State) : State :=
  (wilsonCursorWord p s.1, wilsonMulWord p s.2 (wilsonFactorWord p s.1))

def machine (p : UInt64) : Nat → State
  | 0 => (0,wilsonReduceWord p 1)
  | n+1 => tick p (machine p n)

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

end WilsonWords

set_option genInjectivity false
set_option genCtorIdx false
set_option backward.match.sparseCases false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace QuadraticRoutes
namespace IntegerBalance
theorem cg {a b c d : Nat} (h : a=b) (g : c=d) : a+c=b+d := congr (congrArg Nat.add h) g

theorem cancelRight {a b : Nat} (t : Nat) (h : a+t=b+t) : a=b := by
  induction t with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem distN (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add _ _ _).trans (cg (Nat.mul_comm _ _) (Nat.mul_comm _ _)))

theorem mulAssocN (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a*b)*c+a*b=a*(b*c+b)
    rw [Nat.mul_add,ih]

end IntegerBalance
end QuadraticRoutes
set_option linter.unusedSimpArgs false

namespace VietaJumping
universe u

private theorem distribute (a b c : Nat) : (a+b)*c=a*c+b*c :=
  QuadraticRoutes.IntegerBalance.distN a b c

private theorem associate (a b c : Nat) : a*b*c=a*(b*c) :=
  QuadraticRoutes.IntegerBalance.mulAssocN a b c

private theorem squareTwo (n : Nat) : n^2=n*n := by
  change 1*n*n=n*n
  exact congrArg (fun t => t*n) (Nat.one_mul n)

private theorem cancelTail (x y n : Nat) (h : x+n=y+n) : x=y :=
  QuadraticRoutes.IntegerBalance.cancelRight n h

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

theorem vieta_conjugate_descent (k a : Nat) : ∀ b, a≤b →
    a*a+b*b=b*(k*a)+k → ∃ t, k=t^2 := by
  induction a using Nat.strongRecOn with
  | ind a smaller =>
    intro b order eqn
    cases a with
    | zero =>
      refine ⟨b, ?_⟩
      rw [squareTwo]
      exact (Nat.zero_add k).symm.trans (eqn.symm.trans (Nat.zero_add _))
    | succ a =>
      cases k with
      | zero => exact ⟨0,rfl⟩
      | succ k =>
        let A := a+1
        let K := k+1
        change A*A+b*b=b*(K*A)+K at eqn
        have bound : b≤K*A := by
          apply Nat.le_of_not_lt
          intro tooLarge
          have kb := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right K (Nat.zero_lt_succ a)) tooLarge
          have pr := Nat.mul_le_mul_left b (Nat.succ_le_of_lt tooLarge)
          have wrong := Nat.lt_of_lt_of_le (Nat.add_lt_add_left kb (b*(K*A))) pr
          exact Nat.not_lt_of_ge (eqn ▸ Nat.le_add_left (b*b) (A*A)) wrong
        obtain ⟨c,add⟩ := Nat.le.dest bound
        have product : b*c+K=A*A := by
          apply cancelTail _ _ (b*b)
          calc
            _ = (b*b+b*c)+K := (Nat.add_comm _ _).trans (Nat.add_assoc _ _ _).symm
            _ = b*(K*A)+K := congrArg (fun v => v+K) ((Nat.mul_add _ _ _).symm.trans (congrArg (fun v => b*v) add))
            _ = _ := eqn.symm
        have drop : c<A := by
          apply Nat.lt_of_not_ge
          intro h
          have less : b*c<A*A := product ▸ Nat.lt_add_of_pos_right (n:=b*c) (Nat.zero_lt_succ k)
          exact Nat.not_le_of_gt less (Nat.mul_le_mul order h)
        apply smaller c drop A (Nat.le_of_lt drop)
        calc
          c*c+A*A = (c*b+c*c)+K := by rw [← product,Nat.mul_comm b c,Nat.add_assoc,Nat.add_left_comm]
          _ = c*(K*A)+K := congrArg (fun v => v+K) ((Nat.mul_add _ _ _).symm.trans (congrArg (fun v => c*v) add))
          _ = A*(K*c)+K := by
            apply congrArg (fun v => v+K)
            exact (Nat.mul_comm _ _).trans ((associate K A c).trans
              ((congrArg (fun v => K*v) (Nat.mul_comm A c)).trans ((associate K c A).symm.trans (Nat.mul_comm _ _))))

theorem imo1988p6 (a b : Nat) (_ha : 0<a) (_hb : 0<b)
    (divides : a*b+1 ∣ a^2+b^2) : ∃ t, (a^2+b^2)/(a*b+1)=t^2 := by
  obtain ⟨k,eqn⟩ := divides
  rw [eqn,exactQuotient _ k (Nat.zero_lt_succ _)]
  rw [squareTwo,squareTwo,distribute,Nat.one_mul] at eqn
  cases Nat.le_total a b with
  | inl h =>
    apply vieta_conjugate_descent k a b h
    exact eqn.trans (congrArg (fun v => v+k) ((Nat.mul_comm _ _).trans ((associate k a b).symm.trans (Nat.mul_comm _ _))))
  | inr h =>
    apply vieta_conjugate_descent k b a h
    exact (Nat.add_comm _ _).trans (eqn.trans (congrArg (fun v => v+k) ((associate a b k).trans (congrArg (fun v => a*v) (Nat.mul_comm b k)))))

end VietaJumping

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

namespace VietaEngine
open WilsonWords

def vietaTrimWord (x : UInt64) : UInt64 :=
  if x=18446744073709551615 then 0 else x

def vietaCrossWord (x y : UInt64) : UInt64 :=
  wilsonFoldWord 18446744073709551615 (vietaTrimWord x) y

def vietaJointWord (x y : UInt64) : UInt64 :=
  wilsonAddWord 18446744073709551615 (vietaTrimWord x) (vietaTrimWord y)

def vietaTerminalWord (k b : UInt64) : UInt64 :=
  if b*b=k then
    if vietaCrossWord b b=vietaTrimWord k then 1 else 0
  else 0

def vietaLegalWord (k a b : UInt64) : UInt64 :=
  if a≤b then
    if a=0 then vietaTerminalWord k b else
    let c := k*a-b
    if c<a then
      if b*c+k=a*a then
        if vietaCrossWord k a=vietaJointWord b c then
          if vietaJointWord (vietaCrossWord b c) k=vietaCrossWord a a then 1 else 0
        else 0
      else 0
    else 0
  else 0

def vietaPhaseWord (k a b : UInt64) : UInt64 :=
  if vietaLegalWord k a b=1 then
    if a=0 then 1 else 2
  else 0

def vietaFirstWord (phase k a b : UInt64) : UInt64 :=
  if phase=2 then k*a-b else a

def vietaSecondWord (phase a b : UInt64) : UInt64 :=
  if phase=2 then a else b

def vietaReverseWord (k a b : UInt64) : UInt64 := k*b-a

def vietaCanLiftWord (k a b : UInt64) : UInt64 :=
  let c := vietaReverseWord k a b
  if vietaPhaseWord k b c=2 then
    if k*b-c=a then 1 else 0
  else 0

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

/- No subtraction is required. This form applies to two commuting roots,
   even when the carrier has no additive inverse and no unit. -/
theorem symmetric_balance {R : Type} [Add R] [Mul R]
    (comm : ∀ a b : R, a+b=b+a)
    (assoc : ∀ a b c : R, a+b+c=a+(b+c))
    (dist : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (b c s : R) (swap : b*c=c*b) (sum : b+c=s) :
    b*b+c*s=c*c+b*s := by
  rw [←sum,dist,dist,swap,←assoc,comm (b*b+c*b)]

theorem square_increment {b c d : Nat} (h : c+d=b) :
    b*b=c*c+d*(b+c) := by
  calc
    _ = (c+d)*b := congrArg (·*b) h.symm
    _ = c*b+d*b := CoinArithmetic.nadd_mul _ _ _
    _ = c*(c+d)+d*b := congrArg (fun t => c*t+d*b) h.symm
    _ = _ := by
      rw [Nat.mul_add,Nat.mul_add d,Nat.mul_comm c d,Nat.add_assoc,Nat.add_comm (d*c)]

theorem recover_sum {b c s : Nat} (lt : c<b) (eq : b*b+c*s=c*c+b*s) : b+c=s := by
  obtain ⟨d,h⟩ := Nat.le.dest (Nat.le_of_lt lt)
  have pos : 0<d := by
    cases d with
    | zero => exact False.elim (Nat.ne_of_lt lt h)
    | succ d => exact Nat.succ_pos _
  have split : b*s=c*s+d*s := (congrArg (·*s) h.symm).trans (CoinArithmetic.nadd_mul _ _ _)
  rw [square_increment h,split,Nat.add_comm (c*s) (d*s),←Nat.add_assoc] at eq
  have v := CoinArithmetic.nadd_cancel (c*s) eq
  rw [Nat.add_comm (c*c) (d*(b+c)),Nat.add_comm (c*c) (d*s)] at v
  exact Nat.eq_of_mul_eq_mul_left pos (CoinArithmetic.nadd_cancel (c*c) v)

theorem balance_iff (b c s : Nat) (lt : c<b) :
    b*b+c*s=c*c+b*s ↔ b+c=s :=
  ⟨recover_sum lt, symmetric_balance Nat.add_comm Nat.add_assoc Nat.mul_add b c s (Nat.mul_comm _ _)⟩

theorem equal_roots : (2:Nat)*2+2*5=2*2+2*5 ∧ (2:Nat)+2≠5 :=
  ⟨rfl,by decide⟩

def Equation (k a b : Nat) : Prop := a*a+b*b=b*(k*a)+k

def Legal (k a b : Nat) : Prop := a≤b ∧ Equation k a b

theorem rotate (k a b : Nat) : b*(k*a)=a*(k*b) := by
  rw [CoinArithmetic.nmul_left_comm,Nat.mul_comm b a,CoinArithmetic.nmul_left_comm]

theorem equation_symm {k a b : Nat} (e : Equation k a b) : Equation k b a := by
  unfold Equation at e ⊢
  rw [Nat.add_comm,rotate]
  exact e

theorem root_criterion {k a b c : Nat} (sum : b+c=k*a) :
    Equation k a b ↔ b*c+k=a*a := by
  have t : b*(k*a)+k=(b*c+k)+b*b := by
    rw [←sum,Nat.mul_add,Nat.add_assoc,Nat.add_comm (b*b)]
  constructor
  · intro e
    unfold Equation at e
    exact CoinArithmetic.nadd_cancel (b*b) (e.trans t).symm
  · intro e
    unfold Equation
    rw [t,e]

theorem new_root {k a b c : Nat} (sum : b+c=k*a) (e : Equation k a b) :
    Equation k c a := by
  apply equation_symm
  apply (root_criterion (b:=c) (c:=b) ((Nat.add_comm c b).trans sum)).mpr
  rw [Nat.mul_comm]
  exact (root_criterion sum).mp e

theorem zero_iff (k b : Nat) : Legal k 0 b ↔ b*b=k := by
  constructor
  · intro h
    have e := h.2
    unfold Equation at e
    rw [Nat.zero_mul,Nat.zero_add,Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at e
    exact e
  · intro h
    refine ⟨Nat.zero_le _,?_⟩
    unfold Equation
    rw [Nat.zero_mul,Nat.zero_add,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,h]

theorem positive_coefficient {k a b : Nat} (e : Equation k a b) (ha : 0<a) : 0<k := by
  cases k with
  | zero =>
    unfold Equation at e
    rw [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at e
    have h := Nat.lt_of_lt_of_le (Nat.mul_pos ha ha) (Nat.le_add_right (a*a) (b*b))
    exact False.elim (Nat.not_le_of_lt h (Nat.le_of_eq e))
  | succ k => exact Nat.succ_pos _

theorem next_bound {k a b : Nat} (e : Equation k a b) (ha : 0<a) : b≤k*a := by
  apply Nat.le_of_not_lt
  intro wrong
  have lt := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right k ha) wrong
  have pr := Nat.mul_le_mul_left b (Nat.succ_le_of_lt wrong)
  have out := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt (b*(k*a))) pr
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)) out

theorem drop {k a b c : Nat} (h : Legal k a b) (ha : 0<a) (sum : b+c=k*a) :
    c<a := by
  have product := (root_criterion sum).mp h.2
  have pos := positive_coefficient h.2 ha
  have lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (n:=b*c) pos) (Nat.le_of_eq product)
  exact Nat.lt_of_not_ge (fun ge => Nat.not_le_of_lt lt (Nat.mul_le_mul h.1 ge))

theorem descend {k a b : Nat} (h : Legal k a b) (ha : 0<a) :
    ∃ c, b+c=k*a ∧ c<a ∧ b*c+k=a*a ∧ Legal k c a := by
  obtain ⟨c,s⟩ := Nat.le.dest (next_bound h.2 ha)
  have lt := drop h ha s
  exact ⟨c,s,lt,(root_criterion s).mp h.2,Nat.le_of_lt lt,new_root s h.2⟩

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

theorem compare_iff {q x y : Nat} (h : 0<q) (hx : x<q*(q+1)) (hy : y<q*(q+1)) :
    (x%(q+1)=y%(q+1) ∧ x%q=y%q) ↔ x=y := by
  constructor
  · intro c
    have e := (decode_iff h x).mpr hx
    rw [c.1,c.2,(decode_iff h y).mpr hy] at e
    exact e.symm
  · intro eq
    rw [eq]
    exact ⟨rfl,rfl⟩

theorem top_collision {q : Nat} (h : 0<q) :
    (q*(q+1))%(q+1)=0 ∧ q*(q+1)%q=0 ∧ q*(q+1)≠0 := by
  have low := (divide_iff (n:=q*(q+1)) (Nat.succ_pos q)).mp (Nat.dvd_mul_left _ _)
  have companion := (divide_iff (n:=q*(q+1)) h).mp (Nat.dvd_mul_right _ _)
  exact ⟨low,companion,Nat.ne_of_gt (Nat.mul_pos h (Nat.succ_pos q))⟩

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

theorem fits_after_drop (a b c k : UInt64) (lt : c.toNat<a.toNat) :
    b.toNat*c.toNat+k.toNat<capacity := by
  have e : mask*c.toNat+mask=mask*(c.toNat+1) := (Nat.mul_succ _ _).symm
  have sm : c.toNat+1<width := Nat.lt_of_le_of_lt lt (word_bound a)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (word_max b)) (word_max k))
    (Nat.lt_of_le_of_lt (Nat.le_of_eq e) (Nat.mul_lt_mul_of_pos_left sm mask_pos))

theorem saturation :
    maximum.toNat*maximum.toNat+maximum.toNat=capacity ∧
    capacity%width=0 ∧ capacity%mask=0 ∧ capacity≠0 :=
  ⟨by decide,top_collision mask_pos⟩

theorem recover_word {x y : Nat} (hx : x<capacity) (hy : y<capacity)
    (low : x%width=y%width) (other : x%mask=y%mask) : x=y :=
  (compare_iff mask_pos hx hy).mp ⟨low,other⟩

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

theorem triple (b c k : UInt64) :
    (vietaJointWord (vietaCrossWord b c) k).toNat=(b.toNat*c.toNat+k.toNat)%mask := by
  rw [joint,cross,addReduce _ _ _ mask_pos]

theorem low_product (a b : UInt64) : (a*b).toNat=(a.toNat*b.toNat)%width :=
  UInt64.toNat_mul a b

theorem low_triple (b c k : UInt64) :
    (b*c+k).toNat=(b.toNat*c.toNat+k.toNat)%width := by
  rw [word_plus,low_product,addReduce _ _ _ width_pos]

theorem shadow (k a b : UInt64) : (k*a-b).toNat=(width-b.toNat+k.toNat*a.toNat)%width := by
  rw [UInt64.toNat_sub,low_product]
  exact reduce_other width_pos _ _

theorem sum_shadow (k a b : UInt64) : (b.toNat+(k*a-b).toNat)%width=(k.toNat*a.toNat)%width := by
  rw [shadow,reduce_other width_pos,←Nat.add_assoc,Nat.add_comm b.toNat,
      CoinArithmetic.nsub_add (Nat.le_of_lt (word_bound b)),Nat.add_comm width,period _ _ width_pos]

theorem sub_exact {k a b : UInt64} {c : Nat} (e : b.toNat+c=k.toNat*a.toNat) (lt : c<width) :
    (k*a-b).toNat=c := by
  rw [shadow,←e,←Nat.add_assoc,CoinArithmetic.nsub_add (Nat.le_of_lt (word_bound b)),
      Nat.add_comm width,period _ _ width_pos,modSmall lt]

theorem recover_sum_word {k a b : UInt64}
    (other : vietaCrossWord k a=vietaJointWord b (k*a-b)) :
    b.toNat+(k*a-b).toNat=k.toNat*a.toNat := by
  apply recover_word (fits_sum _ _) (fits_product _ _) (sum_shadow k a b)
  rw [←joint,←cross,other]

theorem recover_product_word {k a b c : UInt64} (lt : c<a)
    (low : b*c+k=a*a) (other : vietaJointWord (vietaCrossWord b c) k=vietaCrossWord a a) :
    b.toNat*c.toNat+k.toNat=a.toNat*a.toNat := by
  apply recover_word (fits_after_drop a b c k (UInt64.lt_iff_toNat_lt.mp lt)) (fits_product _ _)
  · rw [←low_triple,←low_product,low]
  · rw [←triple,←cross,other]

theorem sum_check {k a b c : UInt64} (sum : b.toNat+c.toNat=k.toNat*a.toNat) :
    vietaCrossWord k a=vietaJointWord b c := by
  apply UInt64.toNat_inj.mp
  rw [cross,joint,sum]

theorem product_check {k a b c : UInt64} (eq : b.toNat*c.toNat+k.toNat=a.toNat*a.toNat) :
    b*c+k=a*a ∧ vietaJointWord (vietaCrossWord b c) k=vietaCrossWord a a := by
  constructor
  · apply UInt64.toNat_inj.mp
    rw [low_triple,low_product,eq]
  · apply UInt64.toNat_inj.mp
    rw [triple,cross,eq]

theorem terminal_iff (k b : UInt64) : vietaTerminalWord k b=1 ↔ b.toNat*b.toNat=k.toNat := by
  have zero : (0:UInt64)≠1 := by decide
  unfold vietaTerminalWord
  split
  next low =>
    split
    next other =>
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      have sm := Nat.lt_trans (word_bound k) (by decide : width<capacity)
      apply recover_word (fits_product _ _) sm
      · rw [←low_product,low,modSmall (word_bound k)]
      · rw [←cross,←trim,other]
    next other =>
      exact ⟨fun h => False.elim (zero h),fun eq =>
        False.elim (other (UInt64.toNat_inj.mp (by rw [cross,trim,eq])))⟩
  next low =>
    exact ⟨fun h => False.elim (zero h), fun eq =>
      False.elim (low (UInt64.toNat_inj.mp (by rw [low_product,eq,modSmall (word_bound k)])))⟩

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

private theorem yes {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : p) :
    (if p then x else y) = x := by cases e with | isTrue _ => rfl | isFalse k => exact absurd h k
private theorem no {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : ¬p) :
    (if p then x else y) = y := by cases e with | isTrue k => exact absurd k h | isFalse _ => rfl

theorem legal_sound {k a b : UInt64} (h : vietaLegalWord k a b=1) :
    Legal k.toNat a.toNat b.toNat := by
  have wrong : (0:UInt64)≠1 := by decide
  unfold vietaLegalWord at h
  split at h
  next order =>
    split at h
    next z =>
      rw [z]
      exact (zero_iff _ _).mpr ((terminal_iff k b).mp h)
    next nz =>
      dsimp only at h
      split at h
      next lt =>
        split at h
        next low =>
          split at h
          next sum =>
            split at h
            next other =>
              exact ⟨UInt64.le_iff_toNat_le.mp order,(root_criterion (recover_sum_word sum)).mpr
                (recover_product_word lt low other)⟩
            next => exact False.elim (wrong h)
          next => exact False.elim (wrong h)
        next => exact False.elim (wrong h)
      next => exact False.elim (wrong h)
  next => exact False.elim (wrong h)

theorem legal_complete {k a b : UInt64} (h : Legal k.toNat a.toNat b.toNat) :
    vietaLegalWord k a b=1 := by
  unfold vietaLegalWord
  rw [yes _ _ (UInt64.le_iff_toNat_le.mpr h.1)]
  split
  next z =>
    rw [z] at h
    exact (terminal_iff k b).mpr ((zero_iff _ _).mp h)
  next nz =>
    have pos := Nat.pos_of_ne_zero (show a.toNat≠0 from fun e => nz (UInt64.toNat_inj.mp e))
    obtain ⟨c,s,lt,product,_⟩ := descend h pos
    have e := sub_exact s (Nat.lt_trans lt (word_bound a))
    have small : k*a-b<a := UInt64.lt_iff_toNat_lt.mpr (by rw [e];exact lt)
    have sum := sum_check (k:=k) (a:=a) (b:=b) (c:=k*a-b) (by rw [e];exact s)
    have tests := product_check (k:=k) (a:=a) (b:=b) (c:=k*a-b) (by rw [e];exact product)
    dsimp only
    rw [yes _ _ small,yes _ _ tests.1,yes _ _ sum,yes _ _ tests.2]

theorem legal_iff (k a b : UInt64) :
    vietaLegalWord k a b=1 ↔ Legal k.toNat a.toNat b.toNat := ⟨legal_sound,legal_complete⟩

theorem phase_error (k a b : UInt64) : vietaPhaseWord k a b=0 ↔ ¬Legal k.toNat a.toNat b.toNat := by
  unfold vietaPhaseWord
  split
  next ok =>
    constructor
    · split
      next => intro h;exact False.elim ((by decide : (1:UInt64)≠0) h)
      next => intro h;exact False.elim ((by decide : (2:UInt64)≠0) h)
    · intro h
      exact False.elim (h (legal_sound ok))
  next bad => exact ⟨fun _ h => bad (legal_complete h),fun _ => rfl⟩

theorem phase_stop (k a b : UInt64) :
    vietaPhaseWord k a b=1 ↔ a.toNat=0 ∧ b.toNat*b.toNat=k.toNat := by
  unfold vietaPhaseWord
  split
  next ok =>
    split
    next z =>
      have law := legal_sound ok
      rw [z] at law
      exact ⟨fun _ => ⟨UInt64.toNat_inj.mpr z,(zero_iff _ _).mp law⟩,fun _ => rfl⟩
    next nz =>
      exact ⟨fun e => False.elim ((by decide : (2:UInt64)≠1) e),
        fun s => False.elim (nz (UInt64.toNat_inj.mp s.1))⟩
  next bad =>
    constructor
    · intro h
      exact False.elim ((by decide : (0:UInt64)≠1) h)
    · intro s
      have u := (zero_iff _ _).mpr s.2
      exact False.elim (bad (legal_complete (by rw [s.1];exact u)))

theorem phase_move (k a b : UInt64) :
    vietaPhaseWord k a b=2 ↔ Legal k.toNat a.toNat b.toNat ∧ 0<a.toNat := by
  unfold vietaPhaseWord
  split
  next ok =>
    split
    next z =>
      exact ⟨fun e => False.elim ((by decide : (1:UInt64)≠2) e),
        fun s => False.elim (Nat.ne_of_gt s.2 (UInt64.toNat_inj.mpr z))⟩
    next nz =>
      exact ⟨fun _ => ⟨legal_sound ok,Nat.pos_of_ne_zero (fun e => nz (UInt64.toNat_inj.mp e))⟩,
        fun _ => rfl⟩
  next bad =>
    exact ⟨fun e => False.elim ((by decide : (0:UInt64)≠2) e),
      fun s => False.elim (bad (legal_complete s.1))⟩

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

abbrev Pair := Nat × Nat
abbrev Words := UInt64 × UInt64

def code (k a b : Nat) : Nat :=
  if a≤b then
    if a*a+b*b=b*(k*a)+k then
      if a=0 then 1 else 2
    else 0
  else 0

def update (k : Nat) (s : Pair) : Pair :=
  if code k s.1 s.2=2 then (k*s.1-s.2,s.1) else s

def iteratePair {R : Type} (f : R → R) (s : R) : Nat → R
  | 0 => s
  | n+1 => f (iteratePair f s n)

def path (k : Nat) := iteratePair (update k)
def decodePair (s : Words) : Pair := (s.1.toNat,s.2.toNat)

def hop (k : UInt64) (s : Words) : Words :=
  let t := vietaPhaseWord k s.1 s.2
  (vietaFirstWord t k s.1 s.2,vietaSecondWord t s.1 s.2)

def run (k : UInt64) := iteratePair (hop k)

theorem code_sound {k a b : Nat} (h : code k a b=2) : Legal k a b ∧ 0<a := by
  have wrong : (0:Nat)≠2 := by decide
  unfold code at h
  split at h
  next order =>
    split at h
    next eq =>
      split at h
      next => exact False.elim ((by decide : (1:Nat)≠2) h)
      next pos => exact ⟨⟨order,eq⟩,Nat.pos_of_ne_zero pos⟩
    next => exact False.elim (wrong h)
  next => exact False.elim (wrong h)

theorem code_live {k a b : Nat} (h : Legal k a b) (ha : 0<a) : code k a b=2 := by
  unfold code
  have e : a*a+b*b=b*(k*a)+k := h.2
  rw [yes _ _ h.1,yes _ _ e,no _ _ (Nat.ne_of_gt ha)]

theorem code_invalid {k a b : Nat} (h : ¬Legal k a b) : code k a b=0 := by
  unfold code
  split
  next order =>
    split
    next eq => exact False.elim (h ⟨order,eq⟩)
    next => rfl
  next => rfl

theorem code_zero {k b : Nat} (h : Legal k 0 b) : code k 0 b=1 := by
  unfold code
  have e : 0*0+b*b=b*(k*0)+k := h.2
  rw [yes _ _ h.1,yes _ _ e]
  rfl

theorem code_correct (k a b : UInt64) :
    (vietaPhaseWord k a b).toNat=code k.toNat a.toNat b.toNat := by
  cases Decidable.em (vietaLegalWord k a b=1) with
  | inl yesLaw =>
    have law := legal_sound yesLaw
    cases Nat.eq_zero_or_pos a.toNat with
    | inl z =>
      have atZero : Legal k.toNat 0 b.toNat := by rw [←z];exact law
      rw [(phase_stop k a b).mpr ⟨z,(zero_iff _ _).mp atZero⟩,z,code_zero atZero]
      rfl
    | inr pos =>
      rw [(phase_move k a b).mpr ⟨law,pos⟩,code_live law pos]
      rfl
  | inr bad =>
    have law : ¬Legal k.toNat a.toNat b.toNat := fun c => bad (legal_complete c)
    rw [(phase_error k a b).mpr law,code_invalid law]
    rfl

theorem steady {k a b : Nat} (h : ¬code k a b=2) : update k (a,b)=(a,b) :=
  no _ _ h

theorem link {k a b : Nat} (h : Legal k a b) (ha : 0<a) :
    b+(k*a-b)=k*a ∧ k*a-b<a ∧ Legal k (k*a-b) a := by
  have back := (Nat.add_comm _ _).trans (CoinArithmetic.nsub_add (next_bound h.2 ha))
  have small := drop h ha back
  exact ⟨back,small,Nat.le_of_lt small,new_root back h.2⟩

theorem event {k a b : Nat} (h : Legal k a b) (ha : 0<a) :
    update k (a,b)=(k*a-b,a) := yes _ _ (code_live h ha)

theorem preserves {k a b : Nat} (h : Legal k a b) :
    Legal k (update k (a,b)).1 (update k (a,b)).2 := by
  cases a with
  | zero =>
    rw [steady (fun e => Nat.lt_irrefl 0 (code_sound e).2)]
    exact h
  | succ a =>
    rw [event h (Nat.succ_pos a)]
    exact (link h (Nat.succ_pos a)).2.2

theorem all_legal {k a b : Nat} (h : Legal k a b) (n : Nat) :
    Legal k (path k (a,b) n).1 (path k (a,b) n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact preserves ih

theorem path_update (k : Nat) (s : Pair) (n : Nat) :
    path k s (n+1)=update k (path k s n) := rfl

theorem path_shift (k : Nat) (s : Pair) (n : Nat) :
    path k s (n+1)=path k (update k s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path_update,ih,←path_update]

theorem path_fixed {k a b : Nat} (h : ¬code k a b=2) (n : Nat) : path k (a,b) n=(a,b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path_update,ih,steady h]

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

/- An active hop conserves the original relation, installs the previous
   left coordinate on the right, and strictly reduces the other one.
   A stopped or rejected input is latched. -/
def Conserves (k : Nat) (s t : Pair) : Prop :=
  if code k s.1 s.2=2 then
    t.2=s.1 ∧ t.1<s.1 ∧ Equation k t.1 t.2
  else t=s

theorem solve_pair {k a b c : Nat} (h : Legal k a b) (lt : c<a)
    (e : Equation k c a) : b+c=k*a := by
  have r := equation_symm e
  have u := h.2
  unfold Equation at r u
  apply recover_sum (Nat.lt_of_lt_of_le lt h.1)
  apply CoinArithmetic.nadd_cancel k
  rw [Nat.add_assoc,Nat.add_assoc,←r,←u,Nat.add_left_comm,
      Nat.add_left_comm (c*c) (a*a),Nat.add_comm (b*b) (c*c)]

theorem active_law {k a b c : Nat} (law : Conserves k (a,b) (c,a))
    (go : code k a b=2) : b+c=k*a ∧ c<a := by
  obtain ⟨h,_⟩ := code_sound go
  unfold Conserves at law
  rw [yes _ _ go] at law
  exact ⟨solve_pair h law.2.1 law.2.2,law.2.1⟩

theorem preserves_state (k : Nat) (s : Pair) : Conserves k s (update k s) := by
  obtain ⟨a,b⟩ := s
  unfold Conserves
  change (if code k a b=2 then _ else _)
  split
  next go =>
    obtain ⟨h,pos⟩ := code_sound go
    rw [event h pos]
    have v := link h pos
    exact ⟨rfl,v.2.1,v.2.2.2⟩
  next stay => exact steady stay

theorem conservation_iff (k : Nat) (s t : Pair) :
    Conserves k s t ↔ t=update k s := by
  constructor
  · intro law
    obtain ⟨a,b⟩ := s
    obtain ⟨c,d⟩ := t
    cases Decidable.em (code k a b=2) with
    | inl go =>
      have e : d=a := by
        unfold Conserves at law
        rw [yes _ _ go] at law
        exact law.1
      rw [e] at law ⊢
      have u := (active_law law go).1
      have v := code_sound go
      have f := (link v.1 v.2).1
      have eq := CoinArithmetic.nadd_cancel b ((Nat.add_comm c b).trans
        ((u.trans f.symm).trans (Nat.add_comm _ _)))
      rw [event v.1 v.2,eq]
    | inr stay =>
      unfold Conserves at law
      rw [no _ _ stay] at law
      exact law.trans (steady stay).symm
  · intro e
    rw [e]
    exact preserves_state k s

def Within (s : Pair) : Prop := s.1<width ∧ s.2<width

theorem stay_inside {k : Nat} {s t : Pair} (h : Within s) (law : Conserves k s t) :
    Within t := by
  unfold Conserves at law
  split at law
  next =>
    exact ⟨Nat.lt_trans law.2.1 h.1,Nat.lt_of_le_of_lt (Nat.le_of_eq law.1) h.1⟩
  next => rw [law];exact h

theorem forever {k : Nat} {s : Pair} (h : Within s) (n : Nat) :
    Within (path k s n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact stay_inside ih (preserves_state _ _)

theorem through_law (k : UInt64) (s : Words) (t : Pair)
    (law : Conserves k.toNat (decodePair s) t) :
    decodePair (hop k s)=t := by
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  change Conserves k.toNat (a.toNat,b.toNat) (c,d) at law
  have cap := stay_inside (show Within (a.toNat,b.toNat) from ⟨word_bound a,word_bound b⟩) law
  unfold hop decodePair
  dsimp only
  unfold vietaFirstWord vietaSecondWord
  cases Decidable.em (vietaPhaseWord k a b=2) with
  | inl move =>
    have go : code k.toNat a.toNat b.toNat=2 := (code_correct k a b).symm.trans (UInt64.toNat_inj.mpr move)
    have e : d=a.toNat := by
      unfold Conserves at law
      rw [yes _ _ go] at law
      exact law.1
    rw [e] at law ⊢
    have u := (active_law law go).1
    rw [yes _ _ move,yes _ _ move,sub_exact u cap.1]
  | inr stay =>
    have hold : ¬code k.toNat a.toNat b.toNat=2 := fun eq =>
      stay (UInt64.toNat_inj.mp ((code_correct k a b).trans eq))
    unfold Conserves at law
    rw [no _ _ hold] at law
    rw [no _ _ stay,no _ _ stay]
    exact law.symm

theorem hop_rule (k : UInt64) (s : Words) :
    decodePair (hop k s)=update k.toNat (decodePair s) :=
  through_law k s _ (preserves_state _ _)

theorem hop_iff (k : UInt64) (s : Words) (t : Pair) :
    Conserves k.toNat (decodePair s) t ↔ decodePair (hop k s)=t := by
  constructor
  · exact through_law k s t
  · intro h
    exact (conservation_iff _ _ _).mpr (h.symm.trans (hop_rule k s))

theorem all_times (k : UInt64) (s : Words) (n : Nat) :
    decodePair (run k s n)=path k.toNat (decodePair s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path_update,←ih]
    exact hop_rule k (run k s n)

theorem trace_iff (k : UInt64) (s : Words) (readout : Nat → Pair) :
    (readout 0=decodePair s ∧ ∀ n, Conserves k.toNat (readout n) (readout (n+1))) ↔
    (∀ n, readout n=decodePair (run k s n)) := by
  constructor
  · intro c n
    induction n with
    | zero => exact c.1
    | succ n ih =>
      have e := c.2 n
      rw [ih] at e
      exact ((hop_iff _ _ _).mp e).symm
  · intro correct
    refine ⟨correct 0,?_⟩
    intro n
    rw [correct n,correct (n+1)]
    exact (hop_iff k (run k s n) _).mpr rfl

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis VietaJumping

theorem square_two (n : Nat) : n^2=n*n := by
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

theorem quotient_product (a b k : Nat) :
    (a*b+1)*k=b*(k*a)+k := by
  rw [CoinArithmetic.nadd_mul,Nat.one_mul,Nat.mul_comm a b,CoinArithmetic.nmul_assoc,
      Nat.mul_comm a k]

theorem quotient_iff (k a b : Nat) : Equation k a b ↔ a^2+b^2=(a*b+1)*k := by
  rw [square_two,square_two,quotient_product]
  exact ⟨fun h => h,fun h => h⟩

theorem divides {k a b : Nat} (h : Equation k a b) : a*b+1∣a^2+b^2 :=
  ⟨k,(quotient_iff k a b).mp h⟩

theorem quotient {k a b : Nat} (h : Equation k a b) : (a^2+b^2)/(a*b+1)=k := by
  rw [(quotient_iff k a b).mp h,exactQuotient _ _ (Nat.succ_pos _)]

theorem quotient_small {k a b : Nat} (h : Legal k a b) (ha : 0<a) : k≤b := by
  obtain ⟨c,r,lt,_⟩ := descend h ha
  apply Nat.le_of_not_lt
  intro bigger
  have large := Nat.mul_le_mul_right a (show b+1≤k from bigger)
  rw [Nat.succ_mul,←r] at large
  have strict := Nat.add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_right b ha) lt
  exact Nat.not_le_of_lt strict large

theorem encode (n : Nat) (lt : n<width) : (UInt64.ofNat n).toNat=n := modSmall lt

theorem ordered_certificate {a b : UInt64} (order : a.toNat≤b.toNat) (ha : 0<a.toNat) :
    a.toNat*b.toNat+1∣a.toNat^2+b.toNat^2 ↔ ∃ k : UInt64, vietaPhaseWord k a b=2 := by
  constructor
  · intro div
    obtain ⟨k,h⟩ := div
    have e : Legal k a.toNat b.toNat := ⟨order,(quotient_iff _ _ _).mpr h⟩
    have lt := Nat.lt_of_le_of_lt (quotient_small e ha) (word_bound b)
    refine ⟨UInt64.ofNat k,(phase_move _ _ _).mpr ⟨?_,ha⟩⟩
    rw [encode k lt]
    exact e
  · intro w
    obtain ⟨k,e⟩ := w
    exact divides ((phase_move _ _ _).mp e).1.2

theorem original_inputs {a b : UInt64} (ha : 0<a.toNat) (hb : 0<b.toNat) :
    a.toNat*b.toNat+1∣a.toNat^2+b.toNat^2 ↔
      ∃ k : UInt64, vietaPhaseWord k a b=2 ∨ vietaPhaseWord k b a=2 := by
  constructor
  · intro div
    cases Nat.le_total a.toNat b.toNat with
    | inl h =>
      obtain ⟨k,g⟩ := (ordered_certificate h ha).mp div
      exact ⟨k,Or.inl g⟩
    | inr h =>
      rw [Nat.mul_comm,Nat.add_comm (a.toNat^2)] at div
      obtain ⟨k,g⟩ := (ordered_certificate h hb).mp div
      exact ⟨k,Or.inr g⟩
  · intro w
    obtain ⟨k,g⟩ := w
    cases g with
    | inl f => exact divides ((phase_move _ _ _).mp f).1.2
    | inr f => exact divides (equation_symm ((phase_move _ _ _).mp f).1.2)

theorem certificate_value {k a b : UInt64} (h : vietaPhaseWord k a b=2) :
    (a.toNat^2+b.toNat^2)/(a.toNat*b.toNat+1)=k.toNat ∧ ∃ t, k.toNat=t^2 := by
  have law := (phase_move _ _ _).mp h
  have hb := Nat.lt_of_lt_of_le law.2 law.1.1
  have old := imo1988p6 _ _ law.2 hb (divides law.1.2)
  have e := quotient law.1.2
  rw [e] at old
  exact ⟨e,old⟩

theorem perfect_square {k a b : Nat} (h : Legal k a b) : ∃ t, k=t*t := by
  obtain ⟨t,eq⟩ := vieta_conjugate_descent k a b h.1 h.2
  rw [square_two] at eq
  exact ⟨t,eq⟩

theorem large_root {k t : Nat} (two : 2≤k) (e : k=t*t) : 2≤t := by
  cases t with
  | zero =>
    rw [e] at two
    exact False.elim (Nat.not_le_of_lt (by decide : 0*0<2) two)
  | succ t =>
    cases t with
    | zero =>
      rw [e] at two
      exact False.elim (Nat.not_le_of_lt (by decide : 1*1<2) two)
    | succ t => exact Nat.succ_le_succ (Nat.succ_pos _)

theorem large_jump {k a b : Nat} (h : Legal k a b) (two : 2≤k) : 4≤k := by
  obtain ⟨t,e⟩ := perfect_square h
  have bnd := large_root two e
  rw [e]
  exact Nat.mul_le_mul bnd bnd

theorem unit_case {a b : Nat} (h : Legal 1 a b) (ha : 0<a) : a=1 ∧ b=1 := by
  have u := next_bound h.2 ha
  rw [Nat.one_mul] at u
  have eq := Nat.le_antisymm h.1 u
  have r := (root_criterion (c:=0) (by rw [Nat.add_zero,Nat.one_mul,eq])).mp h.2
  rw [Nat.mul_zero,Nat.zero_add] at r
  have le : a≤1 := Nat.le_trans (Nat.le_mul_of_pos_right a ha) (Nat.le_of_eq r.symm)
  have e := Nat.le_antisymm le ha
  exact ⟨e,eq.symm.trans e⟩

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

def rise (k : Nat) (s : Pair) : Pair := (s.2,k*s.2-s.1)

theorem sub_first {a b k : Nat} (e : a+b=k) : k-a=b := by
  apply CoinArithmetic.nadd_cancel a
  have sm := Nat.le_trans (Nat.le_add_right a b) (Nat.le_of_eq e)
  rw [CoinArithmetic.nsub_add sm,Nat.add_comm b a,e]

theorem undo {k a b : Nat} (h : Legal k a b) (ha : 0<a) :
    rise k (update k (a,b))=(a,b) := by
  have e := (link h ha).1
  have u := sub_first ((Nat.add_comm _ _).trans e)
  rw [event h ha]
  change (a,k*a-(k*a-b))=(a,b)
  rw [u]

theorem next_order {k a b : Nat} (hk : 2≤k) (ord : a≤b) :
    a+(k*b-a)=k*b ∧ b≤k*b-a := by
  have est := Nat.mul_le_mul_right b hk
  rw [Nat.two_mul] at est
  have le := Nat.le_trans (Nat.add_le_add_right ord b) est
  have reach := Nat.le_trans (Nat.le_add_right a b) le
  have e := CoinArithmetic.nsub_add reach
  refine ⟨(Nat.add_comm _ _).trans e,?_⟩
  apply CoinArithmetic.nadd_le_cancel a
  rw [e,Nat.add_comm]
  exact le

theorem rise_legal {k a b : Nat} (hk : 2≤k) (h : Legal k a b) :
    Legal k (rise k (a,b)).1 (rise k (a,b)).2 := by
  have sum := next_order hk h.1
  exact ⟨sum.2,equation_symm (new_root sum.1 (equation_symm h.2))⟩

theorem rise_back {k a b : Nat} (h : Legal k a b) (hb : 0<b)
    (balance : a+(k*b-a)=k*b) (sorted : b≤k*b-a) :
    update k (rise k (a,b))=(a,b) := by
  have new : Legal k b (k*b-a) := ⟨sorted,equation_symm (new_root balance (equation_symm h.2))⟩
  unfold rise
  dsimp only
  rw [event new hb,sub_first ((Nat.add_comm _ _).trans balance)]

/- Store the gap instead of subtracting two comparable large quantities.
   This form makes the least growing admissible family explicit. -/
def grow (k : Nat) (s : Pair) : Pair :=
  (s.1+s.2,(k-2)*(s.1+s.2)+s.2)

def expand (s : Pair) : Pair := (s.1,s.1+s.2)

def gaps (k t : Nat) := iteratePair (grow k) (0,t)

def line (k t n : Nat) := expand (gaps k t n)

theorem grow_identity (a d k : Nat) (hk : 2≤k) :
    a+((a+d)+((k-2)*(a+d)+d))=k*(a+d) := by
  calc
    _ = (a+d)+((a+d)+(k-2)*(a+d)) := by
      rw [Nat.add_comm ((k-2)*(a+d)) d,Nat.add_left_comm (a+d) d,
          ←Nat.add_assoc a d]
    _ = ((k-2)+2)*(a+d) := by
      rw [CoinArithmetic.nadd_mul,Nat.two_mul,Nat.add_comm ((k-2)*(a+d)),Nat.add_assoc (a+d) (a+d)]
    _ = _ := congrArg (·*(a+d)) (CoinArithmetic.nsub_add hk)

theorem grow_rise (k : Nat) (s : Pair) (hk : 2≤k) : expand (grow k s)=rise k (expand s) := by
  obtain ⟨a,d⟩ := s
  change (a+d,(a+d)+((k-2)*(a+d)+d))=(a+d,k*(a+d)-a)
  rw [sub_first (grow_identity a d k hk)]

theorem line_start (k t : Nat) : line k t 0=(0,t) := by
  change (0,0+t)=(0,t)
  rw [Nat.zero_add]

theorem line_next (k t n : Nat) (hk : 2≤k) : line k t (n+1)=rise k (line k t n) :=
  grow_rise k (gaps k t n) hk

theorem line_valid {k t : Nat} (two : 2≤k) (e : k=t*t) (n : Nat) :
    Legal k (line k t n).1 (line k t n).2 := by
  induction n with
  | zero =>
    rw [line_start]
    exact (zero_iff _ _).mpr e.symm
  | succ n ih =>
    rw [line_next _ _ _ two]
    exact rise_legal two ih

theorem line_positive {k t : Nat} (two : 2≤k) (e : k=t*t) (n : Nat) :
    0<(line k t n).2 := by
  induction n with
  | zero =>
    rw [line_start]
    exact Nat.lt_of_lt_of_le (by decide : 0<2) (large_root two e)
  | succ n ih =>
    have h := line_valid two e (n+1)
    apply Nat.lt_of_lt_of_le _ h.1
    rw [line_next _ _ _ two]
    exact ih

theorem line_move {k t : Nat} (two : 2≤k) (e : k=t*t) (n : Nat) :
    code k (line k t (n+1)).1 (line k t (n+1)).2=2 ∧
    update k (line k t (n+1))=line k t n := by
  have h := line_valid two e n
  have ord := next_order two h.1
  have pos := line_positive two e n
  refine ⟨code_live (line_valid two e (n+1)) ?_,?_⟩
  · rw [line_next _ _ _ two]
    exact pos
  · rw [line_next _ _ _ two]
    exact rise_back h pos ord.1 ord.2

theorem complete {k t : Nat} (two : 2≤k) (e : k=t*t) (a : Nat) :
    ∀ b, Legal k a b → ∃ n, line k t n=(a,b) := by
  induction a using Nat.strongRecOn with
  | ind a smaller =>
    intro b h
    cases Nat.eq_zero_or_pos a with
    | inl z =>
      rw [z] at h ⊢
      have u := ((zero_iff _ _).mp h).trans e
      have eq : b=t := by
        cases Nat.lt_or_ge b t with
        | inl lt =>
          have l := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt lt))
            (Nat.mul_lt_mul_of_pos_right lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
          exact False.elim (Nat.ne_of_lt l u)
        | inr high =>
          cases Nat.lt_or_eq_of_le high with
          | inl lt =>
            have l := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t (Nat.le_of_lt lt))
              (Nat.mul_lt_mul_of_pos_right lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
            exact False.elim (Nat.ne_of_lt l u.symm)
          | inr eq => exact eq.symm
      exact ⟨0,by rw [line_start,eq]⟩
    | inr pos =>
      have s := link h pos
      obtain ⟨n,hn⟩ := smaller _ s.2.1 _ s.2.2
      refine ⟨n+1,?_⟩
      rw [line_next _ _ _ two,hn,←event h pos,undo h pos]

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

/- Stage zero is the supplied pair. The terminal inspection is not
   counted as a jump. There are exactly n active transitions. -/
def Finish (k : Nat) (s : Pair) (n t : Nat) : Prop :=
  (∀ i, i<n → code k (path k s i).1 (path k s i).2=2) ∧
  path k s n=(0,t) ∧ k=t*t

theorem starting (k t : Nat) (e : k=t*t) : Finish k (0,t) 0 t :=
  ⟨fun i h => False.elim (Nat.not_lt_zero i h),rfl,e⟩

theorem prepend {k n t : Nat} {s : Pair} (active : code k s.1 s.2=2)
    (rest : Finish k (update k s) n t) : Finish k s (n+1) t := by
  refine ⟨?_,(path_shift k s n).trans rest.2.1,rest.2.2⟩
  intro i h
  cases i with
  | zero => exact active
  | succ i =>
    rw [path_shift]
    exact rest.1 _ (Nat.lt_of_succ_lt_succ h)

theorem line_finish {k t : Nat} (two : 2≤k) (e : k=t*t) (n : Nat) :
    Finish k (line k t n) n t := by
  induction n with
  | zero => rw [line_start];exact starting k t e
  | succ n ih =>
    have step := line_move two e n
    exact prepend step.1 (by rw [step.2];exact ih)

theorem first_least {k n t j : Nat} {s : Pair} (f : Finish k s n t)
    (zero : (path k s j).1=0) : n≤j := by
  apply Nat.le_of_not_lt
  intro lt
  exact Nat.ne_of_gt (code_sound (f.1 j lt)).2 zero

theorem first_unique {k n t j u : Nat} {s : Pair} (f : Finish k s n t)
    (g : Finish k s j u) : n=j ∧ t=u := by
  have eq := Nat.le_antisymm (first_least f (j:=j) (by rw [g.2.1]))
    (first_least g (j:=n) (by rw [f.2.1]))
  have p := f.2.1
  rw [eq,g.2.1] at p
  exact ⟨eq,(congrArg Prod.snd p).symm⟩

theorem generation_iff {k t n a b : Nat} (two : 2≤k) (e : k=t*t)
    (h : Legal k a b) :
    Finish k (a,b) n t ↔ line k t n=(a,b) := by
  constructor
  · intro done
    obtain ⟨j,eq⟩ := complete two e a b h
    have d := line_finish two e j
    rw [eq] at d
    rw [(first_unique done d).1,eq]
  · intro eq
    rw [←eq]
    exact line_finish two e n

theorem final_state {k n t : Nat} {s : Pair} (f : Finish k s n t) (i : Nat) (ge : n≤i) :
    path k s i=(0,t) := by
  obtain ⟨j,eq⟩ := Nat.le.dest ge
  rw [←eq]
  clear eq
  induction j with
  | zero => exact f.2.1
  | succ j ih =>
    rw [Nat.add_succ,path_update,ih,steady (fun e => Nat.lt_irrefl _ (code_sound e).2)]

theorem passed_time {k n t : Nat} {s : Pair} (f : Finish k s n t) (i : Nat) :
    (path k s i).1=0 ↔ n≤i :=
  ⟨fun e => first_least f e,fun ge => by rw [final_state f i ge]⟩

theorem zero_only {a b : Nat} (h : Legal 0 a b) : a=0 ∧ b=0 := by
  have eq : a=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun pos =>
    Nat.lt_irrefl _ (positive_coefficient h.2 pos)))
  rw [eq] at h
  have v := (zero_iff _ _).mp h
  exact ⟨eq,Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun pos =>
    Nat.not_le_of_lt (Nat.mul_pos pos pos) (Nat.le_of_eq v)))⟩

theorem one_only {a b : Nat} (h : Legal 1 a b) : (a=0 ∨ a=1) ∧ b=1 := by
  cases Nat.eq_zero_or_pos a with
  | inl z =>
    rw [z] at h
    have v := (zero_iff _ _).mp h
    have u := positive_left (Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_of_eq v.symm))
    exact ⟨Or.inl z,Nat.le_antisymm (Nat.le_trans (Nat.le_mul_of_pos_right b u)
      (Nat.le_of_eq v)) u⟩
  | inr pos => exact ⟨Or.inr (unit_case h pos).1,(unit_case h pos).2⟩

theorem small_finish {k a b : Nat} (h : Legal k a b) (low : k<2) : Finish k (a,b) a k ∧ a≤1 := by
  cases k with
  | zero =>
    have both := zero_only h
    rw [both.1,both.2]
    exact ⟨starting 0 0 rfl,by decide⟩
  | succ k =>
    have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ low))
    rw [eq] at h ⊢
    obtain ⟨choice,u⟩ := one_only h
    rw [u] at h ⊢
    cases choice with
    | inl z =>
      rw [z]
      exact ⟨starting 1 1 rfl,by decide⟩
    | inr e =>
      rw [e] at h ⊢
      refine ⟨prepend (s:=(1,1)) (code_live h (by decide)) ?_,Nat.le_refl _⟩
      rw [event h (by decide)]
      exact starting 1 1 rfl

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

theorem gaps_next (k t n : Nat) :
    gaps k t (n+1)=grow k (gaps k t n) := rfl

theorem grow_mono (k l : Nat) (s u : Pair) (scale : k-2≤l-2)
    (a : s.1≤u.1) (b : s.2≤u.2) :
    (grow k s).1≤(grow l u).1 ∧ (grow k s).2≤(grow l u).2 := by
  have sm := Nat.add_le_add a b
  exact ⟨sm,Nat.add_le_add (Nat.mul_le_mul scale sm) b⟩

theorem gaps_mono {k l t u : Nat} (scale : k-2≤l-2) (seed : t≤u) (n : Nat) :
    (gaps k t n).1≤(gaps l u n).1 ∧ (gaps k t n).2≤(gaps l u n).2 := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,seed⟩
  | succ n ih => exact grow_mono k l _ _ scale ih.1 ih.2

theorem expand_mono {k l t u : Nat} (scale : k-2≤l-2) (seed : t≤u) (n : Nat) :
    (line k t n).2≤(line l u n).2 :=
  Nat.add_le_add (gaps_mono scale seed n).1 (gaps_mono scale seed n).2

theorem growth (k t n : Nat) : (line k t n).2≤(line k t (n+1)).2 :=
  Nat.le_add_right _ _

theorem later {n m : Nat} (k t : Nat) (le : n≤m) :
    (line k t n).2≤(line k t m).2 := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (growth k t _)

theorem future_lower {n m k l t u : Nat} (two : 2≤k) (scale : k≤l) (seed : t≤u)
    (le : n≤m) : (line k t n).2≤(line l u m).2 := by
  have e : k-2≤l-2 := by
    apply CoinArithmetic.nadd_le_cancel 2
    rw [CoinArithmetic.nsub_add two,CoinArithmetic.nsub_add (Nat.le_trans two scale)]
    exact scale
  exact Nat.le_trans (later _ _ le) (expand_mono e seed _)

theorem pair33 : line 4 2 33=(4322235651404355330,16130803053326616712) := by
  have s0 : gaps 4 2 0=(0,2) := rfl
  have s1 : gaps 4 2 1=(2,6) := congrArg (grow 4) s0
  have s2 : gaps 4 2 2=(8,22) := congrArg (grow 4) s1
  have s3 : gaps 4 2 3=(30,82) := congrArg (grow 4) s2
  have s4 : gaps 4 2 4=(112,306) := congrArg (grow 4) s3
  have s5 : gaps 4 2 5=(418,1142) := congrArg (grow 4) s4
  have s6 : gaps 4 2 6=(1560,4262) := congrArg (grow 4) s5
  have s7 : gaps 4 2 7=(5822,15906) := congrArg (grow 4) s6
  have s8 : gaps 4 2 8=(21728,59362) := congrArg (grow 4) s7
  have s9 : gaps 4 2 9=(81090,221542) := congrArg (grow 4) s8
  have s10 : gaps 4 2 10=(302632,826806) := congrArg (grow 4) s9
  have s11 : gaps 4 2 11=(1129438,3085682) := congrArg (grow 4) s10
  have s12 : gaps 4 2 12=(4215120,11515922) := congrArg (grow 4) s11
  have s13 : gaps 4 2 13=(15731042,42978006) := congrArg (grow 4) s12
  have s14 : gaps 4 2 14=(58709048,160396102) := congrArg (grow 4) s13
  have s15 : gaps 4 2 15=(219105150,598606402) := congrArg (grow 4) s14
  have s16 : gaps 4 2 16=(817711552,2234029506) := congrArg (grow 4) s15
  have s17 : gaps 4 2 17=(3051741058,8337511622) := congrArg (grow 4) s16
  have s18 : gaps 4 2 18=(11389252680,31116016982) := congrArg (grow 4) s17
  have s19 : gaps 4 2 19=(42505269662,116126556306) := congrArg (grow 4) s18
  have s20 : gaps 4 2 20=(158631825968,433390208242) := congrArg (grow 4) s19
  have s21 : gaps 4 2 21=(592022034210,1617434276662) := congrArg (grow 4) s20
  have s22 : gaps 4 2 22=(2209456310872,6036346898406) := congrArg (grow 4) s21
  have s23 : gaps 4 2 23=(8245803209278,22527953316962) := congrArg (grow 4) s22
  have s24 : gaps 4 2 24=(30773756526240,84075466369442) := congrArg (grow 4) s23
  have s25 : gaps 4 2 25=(114849222895682,313773912160806) := congrArg (grow 4) s24
  have s26 : gaps 4 2 26=(428623135056488,1171020182273782) := congrArg (grow 4) s25
  have s27 : gaps 4 2 27=(1599643317330270,4370306816934322) := congrArg (grow 4) s26
  have s28 : gaps 4 2 28=(5969950134264592,16310207085463506) := congrArg (grow 4) s27
  have s29 : gaps 4 2 29=(22280157219728098,60870521524919702) := congrArg (grow 4) s28
  have s30 : gaps 4 2 30=(83150678744647800,227171879014215302) := congrArg (grow 4) s29
  have s31 : gaps 4 2 31=(310322557758863102,847816994531941506) := congrArg (grow 4) s30
  have s32 : gaps 4 2 32=(1158139552290804608,3164096099113550722) := congrArg (grow 4) s31
  have s33 : gaps 4 2 33=(4322235651404355330,11808567401922261382) := congrArg (grow 4) s32
  exact congrArg expand s33

theorem break20 : line 9 3 20=(3231846791614432107,28722980813227009680) := by
  have s0 : gaps 9 3 0=(0,3) := rfl
  have s1 : gaps 9 3 1=(3,24) := congrArg (grow 9) s0
  have s2 : gaps 9 3 2=(27,213) := congrArg (grow 9) s1
  have s3 : gaps 9 3 3=(240,1893) := congrArg (grow 9) s2
  have s4 : gaps 9 3 4=(2133,16824) := congrArg (grow 9) s3
  have s5 : gaps 9 3 5=(18957,149523) := congrArg (grow 9) s4
  have s6 : gaps 9 3 6=(168480,1328883) := congrArg (grow 9) s5
  have s7 : gaps 9 3 7=(1497363,11810424) := congrArg (grow 9) s6
  have s8 : gaps 9 3 8=(13307787,104964933) := congrArg (grow 9) s7
  have s9 : gaps 9 3 9=(118272720,932873973) := congrArg (grow 9) s8
  have s10 : gaps 9 3 10=(1051146693,8290900824) := congrArg (grow 9) s9
  have s11 : gaps 9 3 11=(9342047517,73685233443) := congrArg (grow 9) s10
  have s12 : gaps 9 3 12=(83027280960,654876200163) := congrArg (grow 9) s11
  have s13 : gaps 9 3 13=(737903481123,5820200568024) := congrArg (grow 9) s12
  have s14 : gaps 9 3 14=(6558104049147,51726928912053) := congrArg (grow 9) s13
  have s15 : gaps 9 3 15=(58285032961200,459722159640453) := congrArg (grow 9) s14
  have s16 : gaps 9 3 16=(518007192601653,4085772507852024) := congrArg (grow 9) s15
  have s17 : gaps 9 3 17=(4603779700453677,36312230411027763) := congrArg (grow 9) s16
  have s18 : gaps 9 3 18=(40916010111481440,322724301191397843) := congrArg (grow 9) s17
  have s19 : gaps 9 3 19=(363640311302879283,2868206480311552824) := congrArg (grow 9) s18
  have s20 : gaps 9 3 20=(3231846791614432107,25491134021612577573) := congrArg (grow 9) s19
  exact congrArg expand s20

theorem break34 : line 4 2 34=(16130803053326616712,60200976561902111518) := by
  rw [line_next 4 2 33 (by decide),pair33]
  rfl

theorem no34 {k t n : Nat} (two : 2≤k) (e : k=t*t) (fit : (line k t n).2<width) :
    n≤33 := by
  have root := large_root two e
  have lower : 4≤k := by rw [e];exact Nat.mul_le_mul root root
  apply Nat.le_of_not_lt
  intro hi
  have sm := Nat.lt_of_le_of_lt (future_lower (n:=34) (by decide : 2≤4) lower root hi) fit
  rw [break34] at sm
  exact Nat.not_lt_of_ge (by decide : width≤60200976561902111518) sm

theorem long_root {k t n : Nat} (two : 2≤k) (e : k=t*t)
    (fit : (line k t n).2<width) (long : 20≤n) : t=2 ∧ k=4 := by
  cases Nat.lt_or_eq_of_le (large_root two e) with
  | inr eq => rw [←eq] at e ⊢;exact ⟨rfl,e⟩
  | inl large =>
    have root : 3≤t := large
    have lower : 9≤k := by rw [e];exact Nat.mul_le_mul root root
    have sm := Nat.lt_of_le_of_lt (future_lower (by decide : 2≤9) lower root long) fit
    rw [break20] at sm
    exact False.elim (Nat.not_lt_of_ge (by decide : width≤28722980813227009680) sm)

theorem bounded_finish {k a b : Nat} (h : Legal k a b) (small : b<width) :
    ∃ n t, n≤33 ∧ Finish k (a,b) n t := by
  cases Nat.lt_or_ge k 2 with
  | inl low =>
    have f := small_finish h low
    exact ⟨a,k,Nat.le_trans f.2 (by decide : 1≤33),f.1⟩
  | inr two =>
    obtain ⟨t,e⟩ := perfect_square h
    obtain ⟨n,eq⟩ := complete two e a b h
    have fit : (line k t n).2<width := by rw [eq];exact small
    exact ⟨n,t,no34 two e fit,(generation_iff two e h).mpr eq⟩

theorem all_long {k a b n t : Nat} (h : Legal k a b) (small : b<width)
    (f : Finish k (a,b) n t) (long : 20≤n) :
    k=4 ∧ t=2 ∧ line 4 2 n=(a,b) := by
  cases Nat.lt_or_ge k 2 with
  | inl low =>
    have u := small_finish h low
    have n_eq := (first_unique f u.1).1
    rw [n_eq] at long
    exact False.elim (Nat.not_le_of_lt (by decide : 1<20) (Nat.le_trans long u.2))
  | inr two =>
    have eq := (generation_iff two f.2.2 h).mp f
    have v := long_root two f.2.2 (n:=n) (by rw [eq];exact small) long
    rw [v.1,v.2] at eq
    exact ⟨v.2,v.1,eq⟩

theorem longest_iff {k a b : Nat} (h : Legal k a b) (small : b<width) :
    (∃ t, Finish k (a,b) 33 t) ↔
      k=4 ∧ (a,b)=(4322235651404355330,16130803053326616712) := by
  constructor
  · intro w
    obtain ⟨t,f⟩ := w
    have u := all_long h small f (by decide)
    exact ⟨u.1,u.2.2.symm.trans pair33⟩
  · intro w
    rw [w.1,w.2,←pair33]
    exact ⟨2,line_finish (by decide : 2≤4) (by decide : 4=2*2) _⟩

theorem attained :
    Legal 4 4322235651404355330 16130803053326616712 ∧
    16130803053326616712<width ∧
    Finish 4 (4322235651404355330,16130803053326616712) 33 2 := by
  have e := line_valid (by decide : 2≤4) (by decide : 4=2*2) 33
  rw [pair33] at e
  refine ⟨e,by decide,?_⟩
  rw [←pair33]
  exact line_finish (by decide : 2≤4) (by decide : 4=2*2) _

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

def signal (k : UInt64) (s : Words) (i : Nat) :=
  vietaPhaseWord k (run k s i).1 (run k s i).2

def Halt (k : UInt64) (s : Words) (n t : Nat) : Prop :=
  (∀ i, i<n → signal k s i=2) ∧
  decodePair (run k s n)=(0,t) ∧ signal k s n=1

theorem signal_rule (k : UInt64) (s : Words) (i : Nat) :
    (signal k s i).toNat=code k.toNat (path k.toNat (decodePair s) i).1
      (path k.toNat (decodePair s) i).2 := by
  rw [←all_times]
  exact code_correct _ _ _

theorem halt_iff (k : UInt64) (s : Words) (n t : Nat) :
    Halt k s n t ↔ Finish k.toNat (decodePair s) n t := by
  constructor
  · intro h
    have eq := h.2.1
    have u : (run k s n).2.toNat=t := congrArg Prod.snd eq
    have last := ((phase_stop _ _ _).mp h.2.2).2
    rw [u] at last
    refine ⟨?_,(all_times k s n).symm.trans eq,last.symm⟩
    intro i hi
    rw [←signal_rule,h.1 i hi]
    rfl
  · intro f
    have eq := (all_times k s n).trans f.2.1
    have v : (run k s n).2.toNat=t := congrArg Prod.snd eq
    refine ⟨?_,eq,(phase_stop _ _ _).mpr ⟨congrArg Prod.fst eq,?_⟩⟩
    · intro i hi
      exact UInt64.toNat_inj.mp ((signal_rule k s i).trans (f.1 i hi))
    · rw [v];exact f.2.2.symm

theorem read_after {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t)
    (i : Nat) (ge : n≤i) :
    decodePair (run k s i)=(0,t) ∧ signal k s i=1 := by
  have f := (halt_iff _ _ _ _).mp h
  have eq := (all_times k s i).trans (final_state f i ge)
  have v : (run k s i).2.toNat=t := congrArg Prod.snd eq
  refine ⟨eq,(phase_stop _ _ _).mpr ⟨congrArg Prod.fst eq,?_⟩⟩
  rw [v]
  exact f.2.2.symm

theorem rejected {k a b : UInt64} (h : ¬Legal k.toNat a.toNat b.toNat) (i : Nat) :
    decodePair (run k (a,b) i)=(a.toNat,b.toNat) ∧ signal k (a,b) i=0 := by
  have hold := path_fixed (k:=k.toNat) (a:=a.toNat) (b:=b.toNat)
    (fun e => h (code_sound e).1) i
  have eq := (all_times k (a,b) i).trans hold
  refine ⟨eq,(phase_error _ _ _).mpr ?_⟩
  intro valid
  apply h
  have q : (run k (a,b) i).1.toNat=a.toNat := congrArg Prod.fst eq
  have u : (run k (a,b) i).2.toNat=b.toNat := congrArg Prod.snd eq
  rw [q,u] at valid
  exact valid

theorem clock_iff (k a b : UInt64) :
    Legal k.toNat a.toNat b.toNat ↔ ∃ n t, n≤33 ∧ Halt k (a,b) n t := by
  constructor
  · intro h
    obtain ⟨n,t,le,f⟩ := bounded_finish h (word_bound b)
    exact ⟨n,t,le,(halt_iff _ _ _ _).mpr f⟩
  · intro has
    obtain ⟨n,t,_,f⟩ := has
    cases Decidable.em (vietaLegalWord k a b=1) with
    | inl ok => exact legal_sound ok
    | inr no =>
      have bad := rejected (k:=k) (a:=a) (b:=b) (fun u => no (legal_complete u)) n
      exact False.elim ((by decide : (0:UInt64)≠1) (bad.2.symm.trans f.2.2))

theorem final_inspection (k a b : UInt64) (i : Nat) (le : 33≤i) :
    (signal k (a,b) i=1 ∧ k.toNat=(run k (a,b) i).2.toNat*(run k (a,b) i).2.toNat ∧
      Legal k.toNat a.toNat b.toNat) ∨
    (signal k (a,b) i=0 ∧ ¬Legal k.toNat a.toNat b.toNat) := by
  cases Decidable.em (vietaLegalWord k a b=1) with
  | inl e =>
    obtain ⟨n,t,hi,f⟩ := (clock_iff _ _ _).mp (legal_sound e)
    have ok := (read_after f i (Nat.le_trans hi le)).2
    exact Or.inl ⟨ok,((phase_stop _ _ _).mp ok).2.symm,legal_sound e⟩
  | inr no =>
    have bad : ¬Legal k.toNat a.toNat b.toNat := fun u => no (legal_complete u)
    exact Or.inr ⟨(rejected bad i).2,bad⟩

theorem word_maximum (k a b : UInt64) :
    (∃ t, Halt k (a,b) 33 t) ↔
      k.toNat=4 ∧ decodePair (a,b)=(4322235651404355330,16130803053326616712) := by
  constructor
  · intro w
    obtain ⟨t,h⟩ := w
    have f := (halt_iff _ _ _ _).mp h
    have hh := (clock_iff k a b).mpr ⟨33,t,Nat.le_refl _,h⟩
    exact (longest_iff hh (word_bound b)).mp ⟨t,f⟩
  · intro w
    refine ⟨2,(halt_iff _ _ _ _).mpr ?_⟩
    rw [w.1,w.2]
    exact attained.2.2

theorem at_limit : Halt 4 (4322235651404355330,16130803053326616712) 33 2 :=
  (halt_iff _ _ _ _).mpr attained.2.2

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

/- A predecessor must actually make a move. The latched copy of a
   terminal input does not count as a second predecessor. -/
def Predecessor (k a b c : Nat) : Prop :=
  Legal k b c ∧ 0<b ∧ update k (b,c)=(a,b)

theorem lift_order {k a b : Nat} (h : Legal k a b) (lt : a<b) :
    a+(k*b-a)=k*b ∧ b≤k*b-a := by
  cases k with
  | zero =>
    have e := (zero_only h).2
    exact False.elim (Nat.not_lt_zero a (Nat.lt_of_lt_of_le lt (Nat.le_of_eq e)))
  | succ k =>
    cases k with
    | zero =>
      have u := one_only h
      rw [u.2] at lt ⊢
      have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      rw [z]
      exact ⟨rfl,Nat.le_refl _⟩
    | succ k => exact next_order (Nat.succ_le_succ (Nat.succ_pos k)) h.1

theorem predecessor_iff (k a b c : Nat) :
    Predecessor k a b c ↔ Legal k a b ∧ a<b ∧ c=k*b-a := by
  constructor
  · intro l
    obtain ⟨h,pos,eq⟩ := l
    have d := link h pos
    rw [event h pos] at eq
    have u : k*b-c=a := congrArg Prod.fst eq
    rw [u] at d
    exact ⟨d.2.2,d.2.1,(sub_first ((Nat.add_comm _ _).trans d.1)).symm⟩
  · intro r
    obtain ⟨h,lt,e⟩ := r
    have u := lift_order h lt
    rw [e]
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    exact ⟨⟨u.2,equation_symm (new_root u.1 (equation_symm h.2))⟩,pos,rise_back h pos u.1 u.2⟩

theorem moving {k a b : UInt64} (go : vietaPhaseWord k a b=2) :
    (k*a-b).toNat=k.toNat*a.toNat-b.toNat := by
  have act := (phase_move _ _ _).mp go
  have u := link act.1 act.2
  exact sub_exact u.1 (Nat.lt_trans u.2.1 (word_bound a))

theorem reverse_checks (k a b : UInt64) :
    vietaCanLiftWord k a b=1 ↔ Predecessor k.toNat a.toNat b.toNat (vietaReverseWord k a b).toNat := by
  let c := vietaReverseWord k a b
  have wrong : (0:UInt64)≠1 := by decide
  change (if vietaPhaseWord k b c=2 then (if k*b-c=a then (1:UInt64) else 0) else 0)=1 ↔
    Predecessor k.toNat a.toNat b.toNat c.toNat
  split
  next go =>
    have legal := (phase_move k b c).mp go
    have eq := moving go
    split
    next back =>
      rw [back] at eq
      refine ⟨fun _ => ⟨legal.1,legal.2,?_⟩,fun _ => rfl⟩
      rw [event legal.1 legal.2,←eq]
    next no =>
      refine ⟨fun u => False.elim (wrong u),fun l => False.elim (no ?_)⟩
      have p := l.2.2
      rw [event legal.1 legal.2] at p
      exact UInt64.toNat_inj.mp (eq.trans (congrArg Prod.fst p))
  next bad =>
    exact ⟨fun u => False.elim (wrong u),fun l =>
      False.elim (bad ((phase_move k b c).mpr ⟨l.1,l.2.1⟩))⟩

theorem lift_iff (k a b : UInt64) :
    vietaCanLiftWord k a b=1 ↔
      Legal k.toNat a.toNat b.toNat ∧ a.toNat<b.toNat ∧ k.toNat*b.toNat-a.toNat<width := by
  constructor
  · intro valid
    obtain ⟨h,lt,eq⟩ := (predecessor_iff _ _ _ _).mp ((reverse_checks _ _ _).mp valid)
    exact ⟨h,lt,Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) (word_bound _)⟩
  · intro w
    obtain ⟨h,lt,fit⟩ := w
    exact (reverse_checks _ _ _).mpr ((predecessor_iff _ _ _ _).mpr
      ⟨h,lt,sub_exact (lift_order h lt).1 fit⟩)

theorem reverse_of_move {k a b : UInt64} (go : vietaPhaseWord k a b=2) :
    vietaCanLiftWord k (k*a-b) a=1 ∧ vietaReverseWord k (k*a-b) a=b := by
  obtain ⟨h,pos⟩ := (phase_move _ _ _).mp go
  have u := link h pos
  have eq := moving go
  have back : (k*a-b).toNat+b.toNat=k.toNat*a.toNat :=
    (Nat.add_comm _ _).trans ((congrArg (b.toNat+·) eq).trans u.1)
  have e := sub_first back
  have step : vietaReverseWord k (k*a-b) a=b := UInt64.toNat_inj.mp (sub_exact back (word_bound b))
  refine ⟨(lift_iff _ _ _).mpr ?_,step⟩
  rw [e,eq]
  exact ⟨u.2.2,u.2.1,word_bound b⟩

theorem cannot_extend :
    vietaCanLiftWord 4 4322235651404355330 16130803053326616712≠1 := by
  intro yes
  exact Nat.not_lt_of_ge
    (by decide : width≤4*16130803053326616712-4322235651404355330)
    (((lift_iff _ _ _).mp yes).2.2)

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis
attribute [local irreducible] vietaPhaseWord vietaCanLiftWord vietaReverseWord

def rewind (k : UInt64) (s : Words) : Words :=
  if vietaCanLiftWord k s.1 s.2=1 then (s.2,vietaReverseWord k s.1 s.2) else s

def back (k : UInt64) := iteratePair (rewind k)

theorem one_reverse {k : UInt64} {s : Words} (go : vietaPhaseWord k s.1 s.2=2) :
    vietaCanLiftWord k (hop k s).1 (hop k s).2=1 ∧ rewind k (hop k s)=s := by
  obtain ⟨a,b⟩ := s
  change vietaPhaseWord k a b=2 at go
  have t := reverse_of_move go
  have moved : hop k (a,b)=(k*a-b,a) := by
    unfold hop
    dsimp only
    unfold vietaFirstWord vietaSecondWord
    rw [yes _ _ go,yes _ _ go]
  rw [moved]
  refine ⟨t.1,?_⟩
  unfold rewind
  dsimp only
  rw [yes _ _ t.1,t.2]

theorem rewind_shift (k : UInt64) (s : Words) (n : Nat) :
    back k s (n+1)=back k (rewind k s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (rewind k) ih

theorem reverse_prefix {k : UInt64} {s : Words} (m n : Nat)
    (active : ∀ i, i<m+n → signal k s i=2) :
    back k (run k s (m+n)) n=run k s m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have go := active (m+n) (Nat.lt_succ_self _)
    have rev := (one_reverse (k:=k) (s:=run k s (m+n)) go).2
    rw [rewind_shift]
    change back k (rewind k (hop k (run k s (m+n)))) n=_
    rw [rev]
    exact ih (fun i h => active i (Nat.lt_trans h (Nat.lt_succ_self _)))

theorem signal_endpoint {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t) :
    run k s n=(0,UInt64.ofNat t) := by
  have l : (run k s n).1.toNat=0 := congrArg Prod.fst h.2.1
  have b : (run k s n).2.toNat=t := congrArg Prod.snd h.2.1
  have small := Nat.lt_of_le_of_lt (Nat.le_of_eq b.symm) (word_bound _)
  have f : (run k s n).1=0 := UInt64.toNat_inj.mp l
  have d := UInt64.toNat_inj.mp (b.trans (encode t small).symm)
  exact congr (congrArg Prod.mk f) d

theorem from_endpoint {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t) :
    back k (0,UInt64.ofNat t) n=s := by
  rw [←signal_endpoint h]
  have first := reverse_prefix (k:=k) (s:=s) 0 n (by rw [Nat.zero_add];exact h.1)
  rw [Nat.zero_add] at first
  exact first

theorem unique_origin {k : UInt64} {s u : Words} {n t : Nat} (g : Halt k s n t)
    (h : Halt k u n t) : s=u :=
  (from_endpoint g).symm.trans (from_endpoint h)

theorem lost_clock : Halt 4 (0,2) 0 2 ∧ Halt 4 (2,8) 1 2 ∧
    ((0,2) : Words)≠(2,8) := by
  refine ⟨(halt_iff _ _ _ _).mpr (starting 4 2 rfl),
    (halt_iff _ _ _ _).mpr (line_finish (by decide : 2≤4) (by decide : 4=2*2) 1),?_⟩
  intro e
  have f : (0:UInt64)=2 := congrArg Prod.fst e
  exact (by decide : (0:UInt64)≠2) f

theorem clock_range (n : Nat) : (∃ s, Halt 4 s n 2) ↔ n≤33 := by
  constructor
  · intro w
    obtain ⟨s,h⟩ := w
    have e : (4:UInt64).toNat=2*2 := rfl
    have valid : Legal 4 s.1.toNat s.2.toNat := by
      cases Nat.eq_zero_or_pos n with
      | inl z =>
        rw [z] at h
        have eq := h.2.1
        change Legal 4 (decodePair s).1 (decodePair s).2
        change decodePair s=(0,2) at eq
        rw [eq]
        exact (zero_iff _ _).mpr rfl
      | inr pos => exact ((phase_move 4 s.1 s.2).mp (h.1 0 pos)).1
    have eq := (generation_iff (by decide : 2≤4) e valid).mp ((halt_iff _ _ _ _).mp h)
    exact no34 (by decide : 2≤4) e (by rw [eq];exact word_bound _)
  · intro le
    have bound := later 4 2 le
    rw [pair33] at bound
    have b := Nat.lt_of_le_of_lt bound (by decide : 16130803053326616712<width)
    have a := Nat.lt_of_le_of_lt (line_valid (by decide : 2≤4) (by decide : 4=2*2) n).1 b
    refine ⟨(UInt64.ofNat (line 4 2 n).1,UInt64.ofNat (line 4 2 n).2),(halt_iff _ _ _ _).mpr ?_⟩
    unfold decodePair
    dsimp only
    rw [encode _ a,encode _ b]
    exact line_finish (by decide : 2≤4) (by decide : 4=2*2) n

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis
attribute [local irreducible] vietaPhaseWord vietaCanLiftWord vietaReverseWord

/- Compute the missing clock from the initial state before erasing it.
   The machine may then retain a bounded label instead of the full path. -/
def elapsed (k : UInt64) (s : Words) : Nat → Nat
  | 0 => 0
  | i+1 => if signal k s i=2 then elapsed k s i+1 else elapsed k s i

theorem elapsed_before {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t)
    (i : Nat) (le : i≤n) : elapsed k s i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [elapsed,yes _ _ (h.1 i le),ih (Nat.le_of_lt le)]

theorem elapsed_after {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t)
    (i : Nat) (le : n≤i) : elapsed k s i=n := by
  induction le with
  | refl => exact elapsed_before h n (Nat.le_refl _)
  | @step i le ih =>
    have e := (read_after h i le).2
    have ne : ¬signal k s i=2 := fun f => (by decide : (1:UInt64)≠2) (e.symm.trans f)
    rw [elapsed,no _ _ ne,ih]

theorem time_cap {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t) : n≤33 := by
  obtain ⟨a,b⟩ := s
  apply Nat.le_of_not_lt
  intro long
  have move := h.1 33 long
  cases final_inspection k a b 33 (Nat.le_refl _) with
  | inl ok => exact (by decide : (1:UInt64)≠2) (ok.1.symm.trans move)
  | inr err => exact (by decide : (0:UInt64)≠2) (err.1.symm.trans move)

theorem encoded_clock {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t) :
    elapsed k s 33=n :=
  elapsed_after h 33 (time_cap h)

theorem replay_clock {k : UInt64} {s : Words} {n t : Nat} (h : Halt k s n t) :
    back k (0,UInt64.ofNat t) (elapsed k s 33)=s := by
  rw [encoded_clock h,from_endpoint h]

def Restorable (q : Nat) : Prop :=
  ∃ save : UInt64 → Words → Nat, ∃ load : UInt64 → Nat → Nat → Words,
    ∀ k s n t, Halt k s n t → save k s<q ∧ load k t (save k s)=s

def origin (n : Nat) : Words := back 4 (0,2) n

theorem origin_finish (n : Nat) (h : n≤33) : Halt 4 (origin n) n 2 := by
  obtain ⟨s,w⟩ := (clock_range n).mpr h
  have e : origin n=s := from_endpoint w
  rw [e]
  exact w

theorem label_iff (q : Nat) : Restorable q ↔ 34≤q := by
  constructor
  · intro ability
    obtain ⟨save,load,rule⟩ := ability
    cases Nat.lt_or_ge q 34 with
    | inr ge => exact ge
    | inl lt =>
      have law (i : Nat) (hi : i≤33) := rule 4 (origin i) i 2 (origin_finish i hi)
      apply False.elim
      apply CompositeFoundation.GeneralArithmetic.pigeonhole_no_injection 33 (fun i => save 4 (origin i))
      · intro i hi
        exact Nat.lt_of_lt_of_le (law i hi).1 (Nat.le_of_lt_succ lt)
      · intro i j hi hj eq
        have u := (law i hi).2
        rw [eq,(law j hj).2] at u
        have old := origin_finish i hi
        rw [←u] at old
        exact (first_unique ((halt_iff _ _ _ _).mp old)
          ((halt_iff _ _ _ _).mp (origin_finish j hj))).1
  · intro le
    refine ⟨fun k s => elapsed k s 33,fun k t i => back k (0,UInt64.ofNat t) i,?_⟩
    intro k s n t h
    refine ⟨?_,replay_clock h⟩
    change elapsed k s 33<q
    rw [encoded_clock h]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (time_cap h)) le

theorem fixed_bits : Restorable (2^6) ∧ ¬Restorable (2^5) :=
  ⟨(label_iff _).mpr (by decide),fun h => (by decide : ¬34≤2^5) ((label_iff _).mp h)⟩

end VietaEngine
