set_option genInjectivity false
/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (3269 lines; source sha256 prefixes: ac80fed1f60360d9).
Kept: 186 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

/-! ## Part 0. Remainders by repeated subtraction (shared kit) -/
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

theorem addReduceR (x y m : Nat) (h : 0<m) : (x+(y%m))%m=(x+y)%m := by
  rw [Nat.add_comm x (y%m), addReduce _ _ _ h, Nat.add_comm]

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

theorem mulReduceR (x y m : Nat) (h : 0<m) : (x*(y%m))%m=(x*y)%m := by
  rw [Nat.mul_comm x (y%m), mulReduce _ _ _ h, Nat.mul_comm]

end WordRecoveryBasis

noncomputable section
namespace SequenceKernelSupport
private def listRecExecutable.{u,v} {α : Type u} {C : List α → Sort v} (z : C [])
    (step : (a : α) → (t : List α) → C t → C (a::t)) (xs : List α) : C xs :=
  (measure (List.length (α := α))).wf.fix (C := C) (fun l => match l with
    | [] => fun _ => z
    | a :: t => fun recur => step a t (recur t (Nat.lt_succ_self t.length))) xs

@[implemented_by listRecExecutable] private noncomputable def listRecKernel : type_of% @List.rec := @List.rec
private theorem listRecForm : @List.rec = @listRecKernel := rfl
end SequenceKernelSupport

/-! Constructive arithmetic, finite search, multiplicative orders and lattice-point bounds. -/

set_option maxHeartbeats 0

set_option maxRecDepth 16000

namespace GeneralArithmetic

def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem divisor_le_positive {d n : Nat} (hn : 0<n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact False.elim ((Nat.ne_of_gt hn) hk)
  | succ k =>
    rw [hk]
    exact Nat.le_add_left d (d*k)

-- Subtractive Euclid transports every predicate closed under positive differences.

noncomputable def bounded_decidable {P : Nat → Prop} (d : ∀ j, Decidable (P j)) (n : Nat) :
    Decidable (∀ j, j<n → P j) :=
  match n with
  | 0 => isTrue fun j h => False.elim (Nat.not_lt_zero j h)
  | k+1 =>
    match bounded_decidable d k with
    | isFalse h => isFalse fun u => h (fun j hj => u j (Nat.lt_succ_of_lt hj))
    | isTrue h => match d k with
      | isFalse v => isFalse fun u => v (u k (Nat.lt_succ_self k))
      | isTrue v => isTrue fun j hj =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | .inl lt => h j lt
        | .inr eq => eq ▸ v

private def bounded_decidableKernelExecutable : type_of% @GeneralArithmetic.bounded_decidable :=
  (show { g : type_of% @GeneralArithmetic.bounded_decidable // @Eq (type_of% @GeneralArithmetic.bounded_decidable) (@g) (@GeneralArithmetic.bounded_decidable) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.bounded_decidable Nat.brecOn Nat.brecOn.go GeneralArithmetic.bounded_decidable._f
      rfl).val
attribute [implemented_by bounded_decidableKernelExecutable] GeneralArithmetic.bounded_decidable

private noncomputable def slowDiv (p n : Nat) (hp : 0<p) : Decidable (p ∣ n) :=
  match bounded_decidable (P := fun j => n ≠ p*j) (fun _ => inferInstance) (n+1) with
  | isTrue h => isFalse fun ⟨j,hj⟩ => h j (Nat.lt_succ_of_le (by
      rw [hj]; have l := Nat.mul_le_mul_right j hp; rw [Nat.one_mul] at l; exact l)) hj
  | isFalse h => seek (n+1) h
where
  seek (k : Nat) (h : ¬ ∀ j, j<k → n≠p*j) : Decidable (p ∣ n) :=
    match k with
    | 0 => False.elim (h fun j hj => False.elim (Nat.not_lt_zero j hj))
    | k+1 => if e : n=p*k then isTrue ⟨k,e⟩ else
      seek k (fun u => h (fun j hj => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | .inl lt => u j lt | .inr eq => eq ▸ e))

private def seekKernelExecutable : type_of% @GeneralArithmetic.slowDiv.seek :=
  (show { g : type_of% @GeneralArithmetic.slowDiv.seek // @Eq (type_of% @GeneralArithmetic.slowDiv.seek) (@g) (@GeneralArithmetic.slowDiv.seek) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.slowDiv.seek Nat.brecOn Nat.brecOn.go GeneralArithmetic.slowDiv.seek._f
      rfl).val
attribute [implemented_by seekKernelExecutable] GeneralArithmetic.slowDiv.seek

private def slowDivKernelExecutable : type_of% @GeneralArithmetic.slowDiv :=
  (show { g : type_of% @GeneralArithmetic.slowDiv // @Eq (type_of% @GeneralArithmetic.slowDiv) (@g) (@GeneralArithmetic.slowDiv) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.slowDiv
      rfl).val
attribute [implemented_by slowDivKernelExecutable] GeneralArithmetic.slowDiv

-- Use a computed quotient only after checking a witness or a separating interval.

def divides_decidable (p n : Nat) : Decidable (p ∣ n) :=
  if e : n=p*(n/p) then isTrue ⟨_,e⟩ else
  if gap : p*(n/p)<n ∧ n<p*((n/p)+1) then isFalse (fun ⟨k,hk⟩ =>
    match Nat.le_total k (n/p) with
    | .inl le => (Nat.not_le_of_gt gap.1) (calc n = p*k := hk
                                           _ ≤ _ := Nat.mul_le_mul_left p le)
    | .inr le => match Nat.eq_or_lt_of_le le with
      | .inl eq => e (eq ▸ hk)
      | .inr lt => (Nat.not_le_of_gt gap.2) (calc _ ≤ p*k := Nat.mul_le_mul_left p lt
                                                _ = n := hk.symm))
  else match p with
    | 0 => isFalse fun ⟨k,hk⟩ => e (hk.trans ((Nat.zero_mul k).trans (Nat.zero_mul _).symm))
    | k+1 => slowDiv (k+1) n (Nat.succ_pos k)

def prime_decidable (p : Nat) : Decidable (Prime p) :=
  if hp : 2 ≤ p then
    let P := fun d => d ∣ p → d=1 ∨ d=p
    let inst (d : Nat) : Decidable (P d) := letI := divides_decidable d p; inferInstanceAs (Decidable (_ → _))
    match bounded_decidable inst (p+1) with
    | isTrue h => isTrue ⟨hp, fun d hd => h d (Nat.lt_succ_of_le (divisor_le_positive (Nat.lt_of_lt_of_le (by decide : 0<2) hp) hd)) hd⟩
    | isFalse h => isFalse fun u => h (fun d _ => u.2 d)
  else isFalse fun u => hp u.1

private def selected (p n : Nat) : Bool :=
  @decide (p ∣ n) (divides_decidable p n) && @decide (Prime p) (prime_decidable p)

-- At slot p use p once for the product and one once for the count.

private def factorAt (p n : Nat) := match selected p n with | true => p | false => 1

private def countAt (p n : Nat) := match selected p n with | true => 1 | false => 0

noncomputable def prefixRad (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prefixRad n k * factorAt (k+1) n

private def prefixRadKernelExecutable : type_of% @GeneralArithmetic.prefixRad :=
  (show { g : type_of% @GeneralArithmetic.prefixRad // @Eq (type_of% @GeneralArithmetic.prefixRad) (@g) (@GeneralArithmetic.prefixRad) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.prefixRad Nat.brecOn Nat.brecOn.go GeneralArithmetic.prefixRad._f
      rfl).val
attribute [implemented_by prefixRadKernelExecutable] GeneralArithmetic.prefixRad

noncomputable def prefixCount (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixCount n k + countAt (k+1) n

private def prefixCountKernelExecutable : type_of% @GeneralArithmetic.prefixCount :=
  (show { g : type_of% @GeneralArithmetic.prefixCount // @Eq (type_of% @GeneralArithmetic.prefixCount) (@g) (@GeneralArithmetic.prefixCount) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.prefixCount Nat.brecOn Nat.brecOn.go GeneralArithmetic.prefixCount._f
      rfl).val
attribute [implemented_by prefixCountKernelExecutable] GeneralArithmetic.prefixCount

private theorem yesIf {c : Prop} [d : Decidable c] (h : c) {α : Type} {a b : α} :
    (if c then a else b)=a := by cases d with | isTrue _ => rfl | isFalse v => exact False.elim (v h)

private theorem noIf {c : Prop} [d : Decidable c] (h : ¬c) {α : Type} {a b : α} :
    (if c then a else b)=b := by cases d with | isFalse _ => rfl | isTrue v => exact False.elim (h v)

-- Count prime-exponent tuples. The inclusive exponent cap E can be taken as R:
-- every prime power dividing a positive number at most R has exponent at most R.

private noncomputable def sumAt (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f s + sumAt f (s+1) k

private def sumAtKernelExecutable : type_of% @GeneralArithmetic.sumAt :=
  (show { g : type_of% @GeneralArithmetic.sumAt // @Eq (type_of% @GeneralArithmetic.sumAt) (@g) (@GeneralArithmetic.sumAt) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.sumAt Nat.brecOn Nat.brecOn.go GeneralArithmetic.sumAt._f
      rfl).val
attribute [implemented_by sumAtKernelExecutable] GeneralArithmetic.sumAt

noncomputable def tuples (R E : Nat) : List Nat → Nat → Nat
  | [], a => if a≤R then 1 else 0
  | p::ps, a => sumAt (fun e => tuples R E ps (a*p^e)) 0 (E+1)

private def tuplesKernelExecutable : type_of% @GeneralArithmetic.tuples :=
  (show { g : type_of% @GeneralArithmetic.tuples // @Eq (type_of% @GeneralArithmetic.tuples) (@g) (@GeneralArithmetic.tuples) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.tuples List.brecOn List.brecOn.go GeneralArithmetic.tuples._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by tuplesKernelExecutable] GeneralArithmetic.tuples

noncomputable def primeProduct : List Nat → Nat
  | [] => 1
  | p::ps => p * primeProduct ps

private def primeProductKernelExecutable : type_of% @GeneralArithmetic.primeProduct :=
  (show { g : type_of% @GeneralArithmetic.primeProduct // @Eq (type_of% @GeneralArithmetic.primeProduct) (@g) (@GeneralArithmetic.primeProduct) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.primeProduct List.brecOn List.brecOn.go GeneralArithmetic.primeProduct._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by primeProductKernelExecutable] GeneralArithmetic.primeProduct

-- An upper bound F(j) counts the remaining choices after spending j binary-weight units.

noncomputable def residue (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if residue n k+1=n then 0 else residue n k+1

private def residueKernelExecutable : type_of% @GeneralArithmetic.residue :=
  (show { g : type_of% @GeneralArithmetic.residue // @Eq (type_of% @GeneralArithmetic.residue) (@g) (@GeneralArithmetic.residue) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.residue Nat.brecOn Nat.brecOn.go GeneralArithmetic.residue._f
      rfl).val
attribute [implemented_by residueKernelExecutable] GeneralArithmetic.residue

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

noncomputable def CertifiedFactors : List Nat → Prop
  | [] => True
  | p::ps => Prime p ∧ CertifiedFactors ps

private def CertifiedFactorsKernelExecutable : type_of% @GeneralArithmetic.CertifiedFactors :=
  (show { g : type_of% @GeneralArithmetic.CertifiedFactors // @Eq (type_of% @GeneralArithmetic.CertifiedFactors) (@g) (@GeneralArithmetic.CertifiedFactors) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.CertifiedFactors List.brecOn List.brecOn.go GeneralArithmetic.CertifiedFactors._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by CertifiedFactorsKernelExecutable] GeneralArithmetic.CertifiedFactors

def exists_bounded_decidable (P : Nat → Prop) (dec : ∀ j, Decidable (P j)) (k : Nat) :
    Decidable (∃ j, j≤k ∧ P j) := by
  induction k with
  | zero =>
    cases dec 0 with
    | isTrue h => exact isTrue ⟨0,Nat.le_refl _,h⟩
    | isFalse h => exact isFalse (fun ⟨j,hj,hp⟩ => h ((Nat.eq_zero_of_le_zero hj) ▸ hp))
  | succ k ih =>
    cases ih with
    | isTrue h => exact isTrue (match h with | ⟨i,hi,hp⟩ => ⟨i,Nat.le_succ_of_le hi,hp⟩)
    | isFalse h =>
      cases dec (k+1) with
      | isTrue yes => exact isTrue ⟨_,Nat.le_refl _,yes⟩
      | isFalse no => exact isFalse (fun ⟨i,hi,hp⟩ => match Nat.lt_or_eq_of_le hi with
          | .inl s => h ⟨i,Nat.le_of_lt_succ s,hp⟩ | .inr e => no (e ▸ hp))

theorem pigeonhole_nat (n : Nat) (f : Nat → Nat) (bounds : ∀ i, i≤n → f i<n) :
    ∃ i, i≤n ∧ ∃ j, j≤n ∧ i≠j ∧ f i=f j := by
  let P := fun i => ∃ j, j≤n ∧ i≠j ∧ f i=f j
  let dec (i : Nat) : Decidable (P i) := exists_bounded_decidable _ (fun _ => inferInstance) n
  cases exists_bounded_decidable P dec n with
  | isTrue h => exact h
  | isFalse h =>
    exact False.elim (pigeonhole_no_injection n f bounds (fun i j hi hj eq => by
      cases Nat.decEq i j with
      | isTrue e => exact e
      | isFalse ne => exact False.elim (h ⟨i,hi,j,hj,ne,eq⟩)))

noncomputable def twos : Nat → List Nat
  | 0 => []
  | k+1 => 2 :: twos k

private def twosKernelExecutable : type_of% @GeneralArithmetic.twos :=
  (show { g : type_of% @GeneralArithmetic.twos // @Eq (type_of% @GeneralArithmetic.twos) (@g) (@GeneralArithmetic.twos) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.twos Nat.brecOn Nat.brecOn.go GeneralArithmetic.twos._f
      rfl).val
attribute [implemented_by twosKernelExecutable] GeneralArithmetic.twos

end GeneralArithmetic

end
namespace JetBalance.FiniteStep
open WordRecoveryBasis
section Capped
variable {x y z a b c r s i j m : Nat}

def clip (m x : Nat) := if x<m then x else m

theorem fits (l : x<m) : clip m x=x := by
  unfold clip;split
  next => rfl
  next h => exact False.elim (h l)
theorem enough (l : m≤x) : clip m x=m := by
  unfold clip;split
  next h => exact False.elim (Nat.not_lt_of_ge l h)
  next => rfl
theorem capped (l : x≤m) : clip m x=x := by
  cases Nat.lt_or_ge x m with
  | inl t => exact fits t
  | inr t => exact (enough t).trans (Nat.le_antisymm t l)

theorem clip_left (m x y : Nat) : clip m (clip m x + y)=clip m (x+y) := by
  cases Nat.lt_or_ge x m with
  | inl h => rw [fits h]
  | inr h =>
    rw [enough h,enough (Nat.le_add_right m y),enough (Nat.le_trans h (Nat.le_add_right x y))]

theorem clip_double (m x : Nat) : clip m (clip m x + clip m x)=clip m (x+x) := by
  rw [clip_left,Nat.add_comm,clip_left]

theorem splitRight (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem sub_exact {a b : Nat} (h : b≤a) : a=b+(a-b) :=
  ((Nat.add_comm _ _).trans (putBack h)).symm

theorem power_next (i : Nat) : 2^(i+1)=2^i+2^i := by rw [Nat.pow_succ,Nat.mul_two]

theorem lower_after {v : Nat} (g : s<v+v) (l : v≤s) : s-v<v := by
  have t := putBack l
  exact Nat.lt_of_add_lt_add_right (show s-v+v<v+v by rw [t];exact g)

abbrev maxVal : Nat := 18446744073709551615
abbrev width : Nat := 18446744073709551616
abbrev lastWord : UInt64 := 18446744073709551615

theorem wide_positive : 0<width := by decide
theorem digit_bound (x : UInt64) : x.toNat ≤ maxVal :=
  Nat.le_of_lt_succ (UInt64.toNat_lt x)

theorem natural_sub (x y : UInt64) (h : y.toNat≤x.toNat) :
    (x-y).toNat = x.toNat-y.toNat := by
  change (width-y.toNat+x.toNat)%width=_
  have l : width-y.toNat+x.toNat = x.toNat-y.toNat + width := by
    calc
      _ = width-y.toNat+(y.toNat+(x.toNat-y.toNat)) :=
        congrArg (fun r => width-y.toNat+r) (sub_exact h)
      _ = _ := by
        rw [←Nat.add_assoc,putBack (Nat.le_of_lt (UInt64.toNat_lt y)),Nat.add_comm]
  rw [l,period _ _ wide_positive,modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt x))]

def bounded (x y : UInt64) : UInt64 :=
  if y < lastWord - x then x+y else lastWord

theorem word_clip (x y : UInt64) : (bounded x y).toNat=clip maxVal (x.toNat+y.toNat) := by
  have sub : (lastWord-x).toNat=maxVal-x.toNat := natural_sub _ _ (digit_bound x)
  have e := sub_exact (digit_bound x)
  unfold bounded
  split
  next h =>
    change y.toNat<(lastWord-x).toNat at h
    rw [sub] at h
    have k := Nat.add_lt_add_left h x.toNat
    rw [←e] at k
    rw [fits k]
    exact modSmall (Nat.lt_of_lt_of_le k (show maxVal≤width by decide))
  next h =>
    have l := Nat.le_of_not_gt (show ¬y.toNat < (lastWord-x).toNat from h)
    rw [sub] at l
    have k := Nat.add_le_add_left l x.toNat
    rw [←e] at k
    rw [enough k]
    rfl
end Capped

def weight (i : Nat) := UInt64.ofNat (2^i)

def rest (r digit : UInt64) := if r < digit then r else r-digit
def push (r digit v a : UInt64) :=
    let next := bounded v v
    if r < digit then next else bounded next a

def sweep : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0,_,v,_ => v
  | i+1,r,v,a => sweep i (rest r (weight i)) (push r (weight i) v a) a

def product (q a : UInt64) := sweep 64 q 0 a

theorem pow_strict {i j : Nat} (g : i<j) : 2^i < 2^j := by
  induction g with
  | refl =>
    rw [power_next]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.succ_pos 1))
  | @step n _ ih =>
    rw [power_next n]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem weight_read {i : Nat} (h : i<64) : (weight i).toNat=2^i :=
  modSmall (pow_strict h)

theorem carry_high (v r a i : Nat) :
    (v+v+a)*2^i+r*a = v*2^(i+1)+(r+2^i)*a := by
  rw [power_next,Nat.mul_add,splitRight,splitRight,splitRight,
      Nat.add_assoc (v*_) (v*_)]
  rw [Nat.add_assoc,Nat.add_assoc,Nat.mul_comm a,Nat.add_comm (2^i*a),Nat.add_assoc]

theorem carry_low (v i : Nat) :
    (v+v)*2^i=v*2^(i+1) := by rw [power_next,Nat.mul_add,splitRight]

theorem sweep_invariant (a : UInt64) (i : Nat) (r v : UInt64) (x : Nat)
    (hx : v.toNat=clip maxVal x) (hi : i≤64) (hr : r.toNat<2^i) :
    (sweep i r v a).toNat = clip maxVal (x*2^i + r.toNat*a.toNat) := by
  induction i generalizing r v x with
  | zero =>
    have er := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    rw [sweep,hx,er,Nat.pow_zero,Nat.mul_one,Nat.zero_mul,Nat.add_zero]
  | succ i ih =>
    have k : i<64 := hi
    have d := weight_read k
    rw [power_next] at hr
    rw [sweep,rest,push]
    split
    next small =>
      have s : r.toNat<(weight i).toNat := small
      rw [d] at s
      have u : (bounded v v).toNat = clip maxVal (x+x) := by
        rw [word_clip,hx,clip_double]
      rw [ih _ _ _ u (Nat.le_of_lt k) s,carry_low]
    next large =>
      have l := Nat.le_of_not_gt (show ¬r.toNat < (weight i).toNat from large)
      have t := natural_sub r (weight i) l
      rw [d] at t l
      have b : (r-weight i).toNat < 2^i := by rw [t];exact lower_after hr l
      have u : (bounded (bounded v v) a).toNat = clip maxVal (x+x+a.toNat) := by
        rw [word_clip,word_clip,hx,clip_double,clip_left]
      rw [ih _ _ _ u (Nat.le_of_lt k) b,carry_high,t,putBack l]

theorem exact_product (q a : UInt64) :
    (product q a).toNat=clip maxVal (q.toNat*a.toNat) := by
  have b := sweep_invariant a 64 q 0 0
    (capped (Nat.zero_le _)).symm (Nat.le_refl _) (UInt64.toNat_lt _)
  rw [Nat.zero_mul,Nat.zero_add] at b
  exact b

attribute [local irreducible] product sweep

end JetBalance.FiniteStep
set_option genInjectivity false
set_option genCtorIdx false
/-!
# MathOverflow 75792: the integer complexity of `3 ^ n` is `3 n`

*Reference:* mathoverflow.net/a/75792 (H. Altman), and `complexity_three_pow` in
`Mathoverflow/75792.lean` of the `formal-conjectures` repository.

The integer complexity `‖m‖` of `m ≥ 1` is the least number of `1`s needed to write `m` using
addition, multiplication and parentheses.  As in the repository, `Reachable m c` says that `m`
can be written with exactly `c` ones.

* `cube_le_of_reachable` : if `m` can be written with `c` ones then `m ^ 3 ≤ 3 ^ c`
  (that is, `‖m‖ ≥ 3 log₃ m`, the classical lower bound);
* `complexity_three_pow` : for `n ≥ 1`, `3 ^ n` can be written with `3 n` ones and with no fewer,
  i.e. `‖3 ^ n‖ = 3 n`.

In the repository `complexity m` is the least `c` with `Reachable m c`, so the two halves of
`complexity_three_pow` are exactly the hypotheses of its lemma `Reachable.complexity_eq`.

The proof is the elementary induction: a product is harmless, a sum `m + n` with `m, n ≥ 2` is
at most the product `m n`, and for a sum `m + 1` one uses `(m + 1) ^ 3 ≤ 3 m ^ 3` (`m ≥ 3`).
-/

namespace Crystal.IntegerComplexity

/-- `Reachable m c`: `m` can be written with `c` ones using `+` and `*`. -/
inductive Reachable : Nat → Nat → Prop
  | one : Reachable 1 1
  | add {m n a b : Nat} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b : Nat} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

/-! ## Upper bound: `3 ^ n` with `3 n` ones -/

theorem reachable_three : Reachable 3 3 :=
  Reachable.add (Reachable.add Reachable.one Reachable.one) Reachable.one

theorem reachable_three_pow : ∀ n, 0 < n → Reachable (3 ^ n) (3 * n)
  | 1, _ => reachable_three
  | n + 2, _ => Reachable.mul (reachable_three_pow (n + 1) (Nat.succ_pos n)) reachable_three

/-! ## Lower bound: `m ^ 3 ≤ 3 ^ c` -/

theorem add_le_mul {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) : m + n ≤ m * n :=
  Nat.le_of_mul_le_mul_left
    (by
      rw [Nat.mul_add, Nat.two_mul (m * n)]
      exact Nat.add_le_add (Nat.mul_comm m 2 ▸ Nat.mul_le_mul_left m hn)
        (Nat.mul_le_mul_right n hm))
    (by decide : 0 < 2)

private theorem assoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add,ih]
private theorem commute (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [←assoc,Nat.mul_comm a b,assoc]
private theorem power_mul (a b k : Nat) : (a*b)^k=a^k*b^k := by
  induction k with
  | zero => rfl
  | succ k ih => change (a*b)^k*(a*b)=(a^k*a)*(b^k*b);rw [ih];simp only [-eq_self,assoc,Nat.mul_comm,commute];rfl
private theorem power_add (a i j : Nat) : a^(i+j)=a^i*a^j := by
  induction j with | zero => exact (Nat.mul_one _).symm | succ j ih => change a^(i+j)*a=_;rw [ih,assoc];rfl
private theorem iter_power (a i j : Nat) : a^(i*j)=(a^i)^j := by
  induction j with | zero => rfl | succ j ih => rw [Nat.mul_succ,power_add,ih];rfl
private theorem three_increases {i j : Nat} (h : i<j) : 3^i<3^j := by
  have step : 3^i<3^(i+1) := by
    calc 3^i < 3^i*2+3^i := Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.pow_pos (by decide : 0<3) : 0<3^i) (by decide : 0<2))
         _ = 3^(i+1) := rfl
  exact Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide) h)
/-- `(m + 1) ^ 3 ≤ 3 * m ^ 3` for `m ≥ 3`, via `3 (m + 1) ≤ 4 m` and `4 ^ 3 ≤ 3 ^ 4`. -/
theorem succ_cube_le_three_mul {m : Nat} (hm : 3 ≤ m) : (m + 1) ^ 3 ≤ 3 * m ^ 3 :=
  have h34 : 3 * (m + 1) ≤ 4 * m :=
    calc 3 * (m + 1) = 3 * m + 3 := Nat.mul_succ 3 m
      _ ≤ 3 * m + m := Nat.add_le_add_left hm _
      _ = 4 * m := (Nat.succ_mul 3 m).symm
  have key : 3 ^ 3 * (m + 1) ^ 3 ≤ 3 ^ 3 * (3 * m ^ 3) :=
    calc 3 ^ 3 * (m + 1) ^ 3 = (3 * (m + 1)) ^ 3 := (power_mul 3 (m + 1) 3).symm
      _ ≤ (4 * m) ^ 3 := Nat.pow_le_pow_left h34 3
      _ = 4 ^ 3 * m ^ 3 := power_mul 4 m 3
      _ ≤ 81 * m ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = 3 ^ 3 * (3 * m ^ 3) := assoc 27 3 (m ^ 3)
  Nat.le_of_mul_le_mul_left key (by decide)

/-- One more `1`: if `m ^ 3 ≤ 3 ^ a` then `(m + 1) ^ 3 ≤ 3 ^ (a + 1)`. -/
theorem succ_cube_le : ∀ {m a : Nat}, 1 ≤ m → 1 ≤ a → m ^ 3 ≤ 3 ^ a → (m + 1) ^ 3 ≤ 3 ^ (a + 1)
  | 1, _, _, ha, _ =>
    Nat.le_trans (by decide : (1 + 1) ^ 3 ≤ 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ha))
  | 2, 1, _, _, h => absurd h (by decide)
  | 2, a + 2, _, _, _ =>
    Nat.le_trans (by decide : (2 + 1) ^ 3 ≤ 3 ^ 3)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 3 a))
  | m + 3, a, _, _, h =>
    calc (m + 3 + 1) ^ 3 ≤ 3 * (m + 3) ^ 3 := succ_cube_le_three_mul (Nat.le_add_left 3 m)
      _ ≤ 3 * 3 ^ a := Nat.mul_le_mul_left 3 h
      _ = 3 ^ (a + 1) := (Nat.mul_comm 3 (3 ^ a)).trans (Nat.pow_succ 3 a).symm

/-- **The lower bound `‖m‖ ≥ 3 log₃ m`.**  If `m` can be written with `c` ones then
`m ^ 3 ≤ 3 ^ c` (and `m, c ≥ 1`). -/
theorem cube_le_of_reachable {m c : Nat} (h : Reachable m c) :
    1 ≤ m ∧ 1 ≤ c ∧ m ^ 3 ≤ 3 ^ c := by
  induction h with
  | one => exact ⟨Nat.le_refl 1, Nat.le_refl 1, by decide⟩
  | @mul m n a b _ _ ih1 ih2 =>
    refine ⟨Nat.mul_le_mul ih1.1 ih2.1, Nat.le_trans ih1.2.1 (Nat.le_add_right a b), ?_⟩
    rw [power_mul, power_add]
    exact Nat.mul_le_mul ih1.2.2 ih2.2.2
  | @add m n a b _ _ ih1 ih2 =>
    refine ⟨Nat.le_trans ih1.1 (Nat.le_add_right m n),
      Nat.le_trans ih1.2.1 (Nat.le_add_right a b), ?_⟩
    cases Nat.lt_or_ge n 2 with
    | inl hn =>
      have hn1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hn) ih2.1
      rw [hn1]
      exact Nat.le_trans (succ_cube_le ih1.1 ih1.2.1 ih1.2.2)
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ih2.2.1 a))
    | inr hn =>
      cases Nat.lt_or_ge m 2 with
      | inl hm =>
        have hm1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm) ih1.1
        rw [hm1, Nat.add_comm 1 n, Nat.add_comm a b]
        exact Nat.le_trans (succ_cube_le ih2.1 ih2.2.1 ih2.2.2)
          (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ih1.2.1 b))
      | inr hm =>
        refine Nat.le_trans (Nat.pow_le_pow_left (add_le_mul hm hn) 3) ?_
        rw [power_mul, power_add]
        exact Nat.mul_le_mul ih1.2.2 ih2.2.2

/-- **`‖3 ^ n‖ = 3 n`.**  For `n ≥ 1` the number `3 ^ n` can be written with `3 n` ones, and
every way of writing it uses at least `3 n` ones. -/
theorem complexity_three_pow (n : Nat) (hn : 0 < n) :
    Reachable (3 ^ n) (3 * n) ∧ ∀ c, Reachable (3 ^ n) c → 3 * n ≤ c :=
  ⟨reachable_three_pow n hn, fun c h =>
    have h3 : 3 ^ (3 * n) ≤ 3 ^ c := by
      rw [Nat.mul_comm 3 n, iter_power]
      exact (cube_le_of_reachable h).2.2
    Nat.le_of_not_lt fun hlt => Nat.not_le_of_gt (three_increases hlt) h3⟩

end Crystal.IntegerComplexity

-- Main results below
namespace Crystal.IntegerComplexity
namespace Channels
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
noncomputable section
open WordRecoveryBasis
/- The cost of an expression is the number of copies of the unit.
   We index the empty circuit separately. -/

abbrev M : Nat := 18446744073709551616
abbrev U := UInt64

def peak : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n+5 => peak (n+2)*3

theorem cycle (k : Nat) : peak (k+5)=peak (k+2)*3 := rfl

theorem spreading : ∀ k, peak (k+1)+1 ≤ peak (k+2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k+4 => by
    change peak (k+5)+1 ≤ peak (k+1+5)
    rw [cycle,cycle]
    have h := Nat.mul_le_mul_right 3 (spreading (k+1))
    rw [Nat.succ_mul] at h
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 1≤3) _) h

theorem monotone {i j : Nat} (h : i≤j) : peak i≤peak j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    cases j with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt (spreading k)

theorem grows {i j : Nat} (p : 0<i) (h : i<j) : peak i<peak j := by
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl _) p)
  | succ k => exact Nat.lt_of_lt_of_le (spreading k) (monotone h)

theorem positive (k : Nat) : 1≤peak k := monotone (Nat.zero_le k)

theorem double : ∀ k, peak k * 2 ≤ peak (k+2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | k+5 => by
    change peak (k+5)*2≤peak (k+2+5)
    rw [cycle,cycle,natMulAssoc,Nat.mul_comm 3 2,←natMulAssoc]
    exact Nat.mul_le_mul_right 3 (double (k+2))

theorem triple : ∀ k, peak k * 3 ≤ peak (k+3)
  | 0 => by decide
  | 1 => by decide
  | k+2 => Nat.le_refl _

theorem join_product (a : Nat) : ∀ b, peak a * peak b ≤ peak (a+b)
  | 0 => by rw [show peak 0=1 from rfl,Nat.mul_one];exact Nat.le_refl _
  | 1 => by
    rw [show peak 1=1 from rfl,Nat.mul_one]
    exact monotone (Nat.le_succ a)
  | 2 => double a
  | 3 => triple a
  | 4 => by
    change peak a * (2*2) ≤ peak (a+2+2)
    rw [←natMulAssoc]
    exact Nat.le_trans (Nat.mul_le_mul_right 2 (double a)) (double (a+2))
  | k+5 => by
    rw [cycle,←natMulAssoc,←Nat.add_assoc,cycle]
    exact Nat.mul_le_mul_right 3 (join_product a (k+2))

theorem join_sum {a b : Nat} (ha : 1≤a) (hb : 1≤b) : peak a + peak b ≤ peak (a+b) := by
  have one (k : Nat) (p : 1≤k) : peak k + 1 ≤ peak (k+1) := by
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ p)
    | succ k => exact spreading k
  cases Nat.eq_or_lt_of_le ha with
  | inl h => rw [← h,Nat.add_comm,Nat.add_comm 1 b];exact one b hb
  | inr a2 =>
    cases Nat.eq_or_lt_of_le hb with
    | inl h => rw [← h];exact one a ha
    | inr b2 =>
      have x : 2≤peak a := monotone a2
      have y : 2≤peak b := monotone b2
      exact Nat.le_trans (add_le_mul x y) (join_product a b)

theorem maximum {m c : Nat} (h : Reachable m c) : m≤peak c := by
  induction h with
  | one => exact Nat.le_refl _
  | @mul a b i j _ _ u v => exact Nat.le_trans (Nat.mul_le_mul u v) (join_product i j)
  | add x y u v =>
    exact Nat.le_trans (Nat.add_le_add u v)
      (join_sum (cube_le_of_reachable x).2.1 (cube_le_of_reachable y).2.1)

theorem attains : ∀ c, 0<c → Reachable (peak c) c
  | 0, h => False.elim ((Nat.lt_irrefl _) h)
  | 1, _ => Reachable.one
  | 2, _ => Reachable.add Reachable.one Reachable.one
  | 3, _ => reachable_three
  | 4, _ => Reachable.add reachable_three Reachable.one
  | k+5, _ => Reachable.mul (a:=k+2) (b:=3) (attains (k+2) (Nat.succ_pos _)) reachable_three

theorem enlarge {x c n : Nat} (s : Reachable x c) (l : c≤n) : Reachable x n := by
  induction l with
  | refl => exact s
  | step _ ih => exact (Nat.mul_one x) ▸ (Reachable.mul ih Reachable.one)

theorem budget {c : Nat} (p : 0<c) (n : Nat) :
    Reachable (peak c) n ↔ c≤n := by
  refine ⟨?_,enlarge (attains c p)⟩
  intro u
  exact Nat.le_of_not_gt fun h => (Nat.not_le_of_lt (grows (cube_le_of_reachable u).2.1 h)) (maximum u)

theorem clusters (j : Nat) : ∀ k, peak (j+2+3*k)=peak (j+2)*3^k
  | 0 => by rw [Nat.pow_zero,Nat.mul_one,Nat.mul_zero]
  | k+1 => by
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_succ,←natMulAssoc,←clusters j k]
    rw [Nat.add_right_comm j 2 (3*k)]
    exact cycle (j+3*k)

theorem third (n : Nat) : peak (3*n)=3^n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [Nat.mul_succ,Nat.add_comm, Nat.pow_succ,Nat.mul_comm (3^k)]
    exact clusters 1 k

theorem sharp_cost (n b : Nat) :
    (Reachable (2*3^n) b ↔ 3*n+2≤b) ∧
    (Reachable (4*3^n) b ↔ 3*n+4≤b) ∧
    (0<n → (Reachable (3^n) b ↔ 3*n≤b)) := by
  have two : peak (3*n+2)=2*3^n := by rw [Nat.add_comm];exact clusters 0 n
  have four : peak (3*n+4)=4*3^n := by rw [Nat.add_comm];exact clusters 2 n
  refine ⟨?_,?_,?_⟩
  · rw [←two];exact budget (Nat.succ_pos _) b
  · rw [←four];exact budget (Nat.succ_pos _) b
  · intro l;rw [←third n];exact budget (Nat.mul_pos (by decide) l) b

def AllFit (m c : Nat) := ∀ n b, b≤c → Reachable n b → n<m

theorem safe_budget {c : Nat} (l : 0<c) (m : Nat) : AllFit m c ↔ peak c<m :=
  ⟨fun h => h _ _ (Nat.le_refl _) (attains c l),
   fun u _ _ h r => Nat.lt_of_le_of_lt (Nat.le_trans (maximum r) (monotone h)) u⟩

theorem last_peak : peak 121=16210220612075905068 := by
  exact clusters 2 39

theorem first_spill : peak 122=24315330918113857602 := by
  exact clusters 0 40

theorem last_fits (c : Nat) : AllFit M c ↔ c≤121 := by
  have safe : peak 121<M := by rw [last_peak];decide
  have large : M≤peak 122 := by rw [first_spill];decide
  constructor
  · intro s
    exact Nat.le_of_not_gt fun l =>
      (Nat.not_le_of_gt (s _ _ l (attains 122 (by decide)))) large
  · exact fun h _ _ u r => Nat.lt_of_le_of_lt
      (Nat.le_trans (maximum r) (monotone (Nat.le_trans u h))) safe

theorem discard {a b k : Nat} (h : a+k≤b+k) : a≤b :=
  Nat.le_of_not_gt fun g => (Nat.not_le_of_lt (Nat.add_lt_add_right g k)) h

theorem shrink {a b k : Nat} (hk : 0<k) (h : k*a≤k*b) : a≤b :=
  Nat.le_of_not_gt fun g => (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left g hk)) h

theorem cancel {a b k : Nat} (hk : 0<k) (h : k*a=k*b) : a=b :=
  Nat.le_antisymm (shrink hk (Nat.le_of_eq h)) (shrink hk (Nat.le_of_eq h.symm))

theorem distribute (x y z : Nat) : (x+y)*z=x*z+y*z := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

theorem convex : ∀ k, peak (k+1)+peak (k+1)≤peak k+peak (k+2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | k+5 => by
    change peak (k+1+5)+peak (k+1+5)≤peak (k+5)+peak (k+2+5)
    rw [cycle,cycle,cycle,←distribute,←distribute]
    exact Nat.mul_le_mul_right _ (convex (k+2))

theorem corners {a b : Nat} (u : a≤b) :
    peak (a+1)+peak b≤peak a+peak (b+1) := by
  induction u with
  | refl => exact Nat.le_of_eq (Nat.add_comm _ _)
  | @step i _ ih =>
    apply discard (k:=peak i)
    rw [Nat.add_right_comm, Nat.add_right_comm (peak a)]
    apply Nat.le_trans (Nat.add_le_add_right ih _)
    rw [Nat.add_assoc,Nat.add_assoc (peak a) (peak i)]
    exact Nat.add_le_add_left (convex i) _

theorem sum_limit (a : Nat) : ∀ b,
    peak (a+1)+peak (b+1)≤peak (a+1+b)+1
  | 0 => Nat.le_refl _
  | b+1 => by
    have r := corners (Nat.add_le_add_right (Nat.zero_le a) (b+1))
    have step : peak (b+1+1)+peak (a+1+b)≤peak (b+1)+peak (a+1+b+1) := by
      rw [Nat.zero_add] at r
      rw [Nat.add_right_comm a 1 b]
      exact r
    apply discard (k:=peak (a+1+b))
    rw [Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_left step _)
    rw [←Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_right (sum_limit a b) _)
    change peak (a+1+b)+1+peak (a+1+b+1)≤peak (a+1+b+1)+1+peak (a+1+b)
    conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    exact Nat.le_refl _

theorem scaled_step : ∀ c, 4*peak (c+1)≤3*peak (c+2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k+4 => by
    change 4*peak (k+5)≤3*peak (k+1+5)
    rw [cycle,cycle,←natMulAssoc,←natMulAssoc]
    exact Nat.mul_le_mul_right _ (scaled_step (k+1))

theorem only_small {x c : Nat} (pos : 1≤c) (below : x≤peak c+1)
    (above : 22*peak (c+1)≤29*x) : c<13 := by
  have v : 4*peak c≤3*peak (c+1) := by
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero _ pos)
    | succ k => exact scaled_step k
  have u := Nat.le_trans (Nat.mul_le_mul_left 4 above)
               (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 29 below))
  rw [←natMulAssoc,←natMulAssoc,Nat.mul_comm 4 29,natMulAssoc 29 4,Nat.mul_succ] at u
  have z := Nat.le_trans u (Nat.mul_le_mul_left 29 (Nat.add_le_add_right v 4))
  rw [Nat.mul_add,←natMulAssoc] at z
  have r : peak (c+1)≤116 := by
    apply discard (k:=87*peak (c+1))
    rw [Nat.add_comm,Nat.add_comm 116,←Nat.succ_mul 87]
    exact z
  apply Nat.lt_of_not_ge
  intro l
  exact (by decide : ¬peak 14≤116) (Nat.le_trans (monotone (Nat.succ_le_succ l)) r)

/- The very top of the spectrum has a finite alphabet of ratios.
   The residue restriction is needed to rule out one extra value. -/
def phase : Nat → Nat
 | 0 => 0
 | 1 => 1
 | 2 => 2
 | k+3 => phase k

def Cooperation (a b : Nat) : Prop :=
  9*(peak a*peak b)=8*peak (a+b) ∨
    (peak a*peak b=peak (a+b) ∧ (phase a=1 ∨ phase b=1 → phase (a+b)=1))

theorem exchange (x y z : Nat) : x*y*z=x*z*y := by
  rw [natMulAssoc,Nat.mul_comm y z,natMulAssoc]

theorem flip {a b : Nat} (h : Cooperation a b) : Cooperation b a := by
  unfold Cooperation
  rw [Nat.add_comm b, Nat.mul_comm (peak b)]
  cases h with
  | inl l => exact Or.inl l
  | inr r => exact Or.inr ⟨r.1,fun v => r.2 (Or.symm v)⟩

theorem rotate {a b : Nat} (h : Cooperation (a+2) b) : Cooperation (a+5) b := by
  unfold Cooperation
  rw [cycle,Nat.add_right_comm a 5 b,cycle,exchange (peak (a+2)) 3 (peak b)]
  cases h with
  | inl l =>
    left
    rw [←natMulAssoc,←natMulAssoc 8,←Nat.add_right_comm a 2 b,l]
  | inr r =>
    right
    rw [←Nat.add_right_comm a 2 b,r.1]
    constructor
    · rfl
    · intro u
      change phase (a+b+2)=1
      rw [←Nat.add_right_comm a 2]
      exact r.2 u

theorem collaborate (a b : Nat) : Cooperation (a+2) (b+2) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ha =>
    induction b using Nat.strongRecOn with
    | ind b hb =>
      match a,b with
      | a+3,b => exact rotate (ha a (by exact Nat.lt_add_of_pos_right (by decide)) b)
      | a,b+3 => exact flip (rotate (flip (hb b (Nat.lt_add_of_pos_right (by decide)))))
      | 0,0 | 0,1 | 0,2 | 1,0 | 1,1 | 1,2 | 2,0 | 2,1 | 2,2 => unfold Cooperation;decide

def Ticket (k : Nat) : Prop :=
  k=162 ∨ k=144 ∨ k=135 ∨ k=128 ∨ k=126 ∨ k=123

def Near (c n : Nat) : Prop := 22*peak c≤29*n
def Crest (c n : Nat) : Prop :=
  ∃ k, Ticket k ∧ (k=123 → phase c=1) ∧ 162*n=k*peak c

theorem scores {i j r : Nat} (a : Ticket i) (b : Ticket j) (c : r=8 ∨ r=9) :
    22*(162*162*9)≤29*(i*j*r) →
    let k := (i*j*r)/1458
    (k=162 ∨ k=144 ∨ k=135 ∨ k=128 ∨ k=126 ∨ k=123) ∧
    (k=123 → r=9 ∧ (i=123 ∨ j=123)) ∧ i*j*r=1458*k := by
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases c with rfl|rfl <;> decide

theorem first_swap (x y z : Nat) : x*(y*z)=y*(x*z) := by
  rw [←natMulAssoc,Nat.mul_comm x y,natMulAssoc]

theorem mix {i j r a b x y : Nat} (u : 162*x=i*peak a) (v : 162*y=j*peak b)
    (e : 9*(peak a*peak b)=r*peak (a+b)) :
    (162*162*9)*(x*y)=i*j*r*peak (a+b) := by
  calc
    _ = (162*x)*(162*y)*9 := by
      conv => lhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
      conv => rhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
    _ = i*j*(9*(peak a*peak b)) := by
      rw [u,v]
      conv => lhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
      conv => rhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
    _ = _ := by rw [e,natMulAssoc (i*j)]

theorem extract {i j r a b x y : Nat}
    (ti : Ticket i) (tj : Ticket j) (tr : r=8 ∨ r=9)
    (u : 162*x=i*peak a) (v : 162*y=j*peak b)
    (e : 9*(peak a*peak b)=r*peak (a+b)) (g : Near (a+b) (x*y))
    (p : r=9 → i=123 ∨ j=123 → phase (a+b)=1) : Crest (a+b) (x*y) := by
  have q := mix u v e
  have large : 22*(162*162*9)≤29*(i*j*r) := by
    apply shrink (positive (a+b))
    rw [Nat.mul_comm (peak (a+b)),Nat.mul_comm (peak (a+b)),natMulAssoc 29,← q]
    rw [exchange 22, natMulAssoc 22,Nat.mul_comm (peak (a+b)),first_swap 22,first_swap 29]
    exact Nat.mul_le_mul_left _ g
  obtain ⟨z,f,h⟩ := scores ti tj tr large
  let k := (i*j*r)/1458
  refine ⟨k,z,fun t => p (f t).1 (f t).2,?_⟩
  apply cancel (by decide : 0<1458)
  rw [h] at q
  rw [←natMulAssoc,←natMulAssoc 1458 k]
  exact q

theorem distribute_high {a b x y : Nat}
    (hy : y≤peak b) (h : Near (a+b) (x*y)) : Near a x := by
  apply shrink (positive b)
  rw [Nat.mul_comm (peak b),Nat.mul_comm (peak b),natMulAssoc,natMulAssoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (join_product a b))
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy))

theorem used_twice {a b x y : Nat}
    (pa : 1≤a) (pb : 1≤b) (hx : x≤peak a) (hy : y≤peak b)
    (h : Near (a+b) (x*y)) : 2≤a := by
  cases Nat.eq_or_lt_of_le pa with
  | inr l => exact l
  | inl l =>
    subst a
    have d : x*y≤peak b := by
      have u := Nat.mul_le_mul hx hy
      rw [show peak 1=1 from rfl, Nat.one_mul] at u
      exact u
    have e : 4*peak b≤3*peak (b+1) := by
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero _ pb)
      | succ k => exact scaled_step k
    unfold Near at h
    rw [Nat.add_comm] at h
    have v := Nat.mul_le_mul_left 4 (Nat.le_trans h (Nat.mul_le_mul_left 29 d))
    rw [←natMulAssoc,first_swap 4 29] at v
    have q := Nat.le_trans v (Nat.mul_le_mul_left 29 e)
    rw [←natMulAssoc 29] at q
    exact False.elim ((Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (by decide : 29*3<4*22)
      (positive (b+1)))) q)

theorem product_class {a b x y : Nat} (ha : 2≤a) (hb : 2≤b)
    (u : Crest a x) (v : Crest b y) (g : Near (a+b) (x*y)) : Crest (a+b) (x*y) := by
  obtain ⟨i,ti,pi,hi⟩ := u
  obtain ⟨j,tj,pj,hj⟩ := v
  have rel : Cooperation a b := by
    have back {k : Nat} (h : 2≤k) : ∃ t, k=t+2 := by
      cases k with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ k =>
        cases k with
        | zero => exact False.elim ((by decide : ¬2≤1) h)
        | succ k => exact ⟨k,rfl⟩
    obtain ⟨i,ki⟩ := back ha
    obtain ⟨j,kj⟩ := back hb
    rw [ki,kj];exact collaborate _ _
  cases rel with
  | inl z => exact extract ti tj (Or.inl rfl) hi hj z g (fun h => False.elim ((by decide : 8≠9) h))
  | inr z =>
    apply extract ti tj (Or.inr rfl) hi hj (congrArg (fun t => 9*t) z.1) g
    intro _ f
    cases f with
    | inl l => exact z.2 (Or.inl (pi l))
    | inr r => exact z.2 (Or.inr (pj r))

theorem small_sums {x : Nat} : ∀ c, 0<c → c<13 → x≤peak c+1 → Near (c+1) x → Crest (c+1) x
  | 0, l, _, _, _ => False.elim ((Nat.lt_irrefl _) l)
  | 1, _, _, u, g => by
    have low : peak 1+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 2≤29*peak 1) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨162,by unfold Ticket;decide,by decide,by decide⟩
  | 2, _, _, u, g => by
    have low : peak 2+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 3≤29*peak 2) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨162,by unfold Ticket;decide,by decide,by decide⟩
  | 3, _, _, u, g => by
    have low : peak 3+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 4≤29*peak 3) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨162,by unfold Ticket;decide,by decide,by decide⟩
  | 4, _, _, u, g => by
    have low : peak 4+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 5≤29*peak 4) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨135,by unfold Ticket;decide,by decide,by decide⟩
  | 5, _, _, u, g => by
    have low : peak 5+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 6≤29*peak 5) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨126,by unfold Ticket;decide,by decide,by decide⟩
  | 6, _, _, u, g => by
    have low : peak 6+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 7≤29*peak 6) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨135,by unfold Ticket;decide,by decide,by decide⟩
  | 7, _, _, u, g => False.elim ((by decide : ¬ 22*peak 8 ≤ 29*(peak 7+1)) (Nat.le_trans g (Nat.mul_le_mul_left 29 u)))
  | 8, _, _, u, g => False.elim ((by decide : ¬ 22*peak 9 ≤ 29*(peak 8+1)) (Nat.le_trans g (Nat.mul_le_mul_left 29 u)))
  | 9, _, _, u, g => by
    have low : peak 9+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 10≤29*peak 9) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨126,by unfold Ticket;decide,by decide,by decide⟩
  | 10, _, _, u, g => False.elim ((by decide : ¬ 22*peak 11 ≤ 29*(peak 10+1)) (Nat.le_trans g (Nat.mul_le_mul_left 29 u)))
  | 11, _, _, u, g => False.elim ((by decide : ¬ 22*peak 12 ≤ 29*(peak 11+1)) (Nat.le_trans g (Nat.mul_le_mul_left 29 u)))
  | 12, _, _, u, g => by
    have low : peak 12+1≤x := Nat.lt_of_not_ge fun f =>
      (by decide : ¬22*peak 13≤29*peak 12) (Nat.le_trans g (Nat.mul_le_mul_left 29 f))
    rw [Nat.le_antisymm u low]
    exact ⟨123,by unfold Ticket;decide,by decide,by decide⟩
  | k+13, _, t, _, _ => False.elim ((Nat.not_le_of_lt t) (Nat.le_add_left _ _))

theorem sum_class {x y a b : Nat} (ha : 1≤a) (hb : 1≤b)
    (u : x≤peak a) (v : y≤peak b) (g : Near (a+b) (x+y)) : Crest (a+b) (x+y) := by
  cases a with
  | zero => exact False.elim (Nat.not_succ_le_zero _ ha)
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hb)
    | succ b =>
      have l := Nat.le_trans (Nat.add_le_add u v) (sum_limit a b)
      have p := Nat.lt_of_lt_of_le (Nat.succ_pos a) (Nat.le_add_right (a+1) b)
      exact small_sums (a+1+b) p (only_small p l g) l g

theorem spectrum {x c : Nat} (u : Reachable x c) : Near c x → Crest c x := by
  induction u with
  | one => exact fun _ => ⟨162,by unfold Ticket;decide,by decide,by decide⟩
  | add s t _ _ =>
    exact sum_class (cube_le_of_reachable s).2.1 (cube_le_of_reachable t).2.1 (maximum s) (maximum t)
  | @mul x y a b s t i j =>
    intro h
    have e : Near (b+a) (y*x) := by rw [Nat.add_comm,Nat.mul_comm y];exact h
    have p := (cube_le_of_reachable s).2.1
    have q := (cube_le_of_reachable t).2.1
    exact product_class (used_twice p q (maximum s) (maximum t) h)
      (used_twice q p (maximum t) (maximum s) e)
      (i (distribute_high (maximum t) h)) (j (distribute_high (maximum s) e)) h

def Top (c x : Nat) : Prop := Reachable x c ∧ Near c x

theorem no_waste {x c : Nat} (h : Top (c+2) x) (t : Nat) :
    Reachable x t ↔ c+2≤t := by
  refine ⟨?_,enlarge h.1⟩
  intro b
  apply Nat.le_of_not_gt
  intro l
  have v := Nat.le_trans (maximum b) (monotone (Nat.le_of_lt_succ l))
  have a := Nat.mul_le_mul_left 4 (Nat.le_trans h.2 (Nat.mul_le_mul_left 29 v))
  rw [←natMulAssoc,first_swap 4 29] at a
  have q := Nat.le_trans a (Nat.mul_le_mul_left 29 (scaled_step c))
  rw [←natMulAssoc] at q
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (by decide : 29*3<4*22) (positive _))) q

theorem copy_three {x c : Nat} (h : Reachable x c) : ∀ i, Reachable (x*3^i) (c+3*i)
  | 0 => by rw [Nat.pow_zero,Nat.mul_one,Nat.mul_zero];exact h
  | i+1 => by
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_succ,←natMulAssoc]
    exact Reachable.mul (copy_three h i) reachable_three

theorem progress {c x : Nat} (t : Top (c+2) x) (n : Nat) :
    Top (c+2+3*n) (x*3^n) := by
  refine ⟨copy_three t.1 n,?_⟩
  unfold Near
  rw [clusters,←natMulAssoc,←natMulAssoc 29]
  exact Nat.mul_le_mul_right _ t.2

theorem relabel (a i : Nat) : phase (a+3*i)=phase a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih

theorem stable_scores {a x : Nat} (i : Nat) (h : Top (a+2+3*i) x) :
    ∃ k, Ticket k ∧ (k=123 → phase (a+2)=1) ∧ 162*x=(k*peak (a+2))*3^i := by
  obtain ⟨k,d,b,c⟩ := spectrum h.1 h.2
  rw [relabel] at b
  rw [clusters,←natMulAssoc] at c
  exact ⟨k,d,b,c⟩

theorem twos (n : Nat) : Reachable (2^(n+1)) (2*(n+1)) := by
  induction n with
  | zero => exact attains 2 (by decide)
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_succ]
    exact Reachable.mul ih (Reachable.add Reachable.one Reachable.one)

theorem one_more {x c : Nat} (h : Reachable x c) : Reachable (x+1) (c+1) :=
  Reachable.add h Reachable.one

theorem seven : Reachable 7 6 := one_more (attains 5 (by decide))
theorem five : Reachable 5 5 := one_more (attains 4 (by decide))
theorem eighty_two : Reachable 82 13 := one_more (attains 12 (by decide))

def Five (k : Nat) := k=162 ∨ k=144 ∨ k=135 ∨ k=128 ∨ k=126

theorem leading_five {k : Nat} (h : Five k) : Top 14 k := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨attains 14 (by decide),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (a:=8) (b:=6) (twos 3) (attains 6 (by decide)),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (a:=5) (b:=9) five (attains 9 (by decide)),by unfold Near;decide⟩
  · exact ⟨twos 6,by unfold Near;decide⟩
  · exact ⟨Reachable.mul (a:=6) (b:=8) seven (attains 8 (by decide)),by unfold Near;decide⟩

theorem five_values (i x : Nat) : Top (14+3*i) x ↔ ∃ k, Five k ∧ x=k*3^i := by
  constructor
  · intro h
    obtain ⟨k,u,v,z⟩ := stable_scores (a:=12) i h
    have d : Five k := by
      rcases u with h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact False.elim ((by decide : phase 14≠1) (v h))
    rw [Nat.mul_comm k,natMulAssoc] at z
    exact ⟨k,d,cancel (by decide : 0<162) z⟩
  · rintro ⟨k,v,rfl⟩
    exact progress (c:=12) (leading_five v) i

def Four (k : Nat) := k=243 ∨ k=216 ∨ k=192 ∨ k=189

theorem leading_four {k : Nat} (h : Four k) : Top 15 k := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨attains 15 (by decide),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (a:=6) (b:=9) (twos 2) (attains 9 (by decide)),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (a:=12) (b:=3) (twos 5) reachable_three,by unfold Near;decide⟩
  · exact ⟨Reachable.mul (a:=6) (b:=9) seven (attains 9 (by decide)),by unfold Near;decide⟩

theorem odd_three (i : Nat) : (3^i)%2=1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.pow_succ,←mulReduce _ _ 2 (by decide),ih]

theorem odd_case (x i : Nat) (h : 162*x=(135*243)*3^i) : False := by
  have e := congrArg (fun t => t%2) h
  change (162*x)%2=(135*243*3^i)%2 at e
  rw [←mulReduce 162 _ 2 (by decide),show 162%2=0 from rfl,Nat.zero_mul,
      ←mulReduceR _ (3^i) 2 (by decide),odd_three] at e
  exact (by decide : 0%2≠(135*243*1)%2) e

theorem four_values (i x : Nat) : Top (15+3*i) x ↔ ∃ k, Four k ∧ x=k*3^i := by
  constructor
  · intro h
    obtain ⟨k,u,v,z⟩ := stable_scores (a:=13) i h
    have d (k : Nat) (f : Four k) (s : 162*x=(162*k)*3^i) : ∃ t, Four t ∧ x=t*3^i := by
      rw [natMulAssoc] at s
      exact ⟨k,f,cancel (by decide : 0<162) s⟩
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl
    · exact d 243 (by unfold Four;decide) z
    · exact d 216 (by unfold Four;decide) z
    · exact False.elim (odd_case x i z)
    · exact d 192 (by unfold Four;decide) z
    · exact d 189 (by unfold Four;decide) z
    · exact False.elim ((by decide : phase 15≠1) (v rfl))
  · rintro ⟨k,v,rfl⟩
    exact progress (c:=13) (leading_four v) i

theorem leading_six {k : Nat} (u : Ticket k) : Top 16 (k*2) := by
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨attains 16 (by decide),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (m:=32) (n:=9) (a:=10) (b:=6) (twos 4) (attains 6 (by decide)),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (m:=5) (n:=54) (a:=5) (b:=11) five (attains 11 (by decide)),by unfold Near;decide⟩
  · exact ⟨twos 7,by unfold Near;decide⟩
  · exact ⟨Reachable.mul (m:=7) (n:=36) (a:=6) (b:=10) seven (attains 10 (by decide)),by unfold Near;decide⟩
  · exact ⟨Reachable.mul (m:=82) (n:=3) (a:=13) (b:=3) eighty_two reachable_three,by unfold Near;decide⟩

theorem six_values (i x : Nat) : Top (16+3*i) x ↔ ∃ k, Ticket k ∧ x=k*2*3^i := by
  constructor
  · intro h
    obtain ⟨k,u,_,z⟩ := stable_scores (a:=14) i h
    rw [show peak (14+2)=162*2 from rfl,first_swap k,natMulAssoc 162] at z
    exact ⟨k,u,cancel (by decide : 0<162) z⟩
  · rintro ⟨k,v,rfl⟩
    exact progress (c:=14) (leading_six v) i

theorem first_five (x : Nat) :
    (M≤x ∧ ∃ c, c≤122 ∧ Reachable x c) ↔ ∃ k, Five k ∧ x=k*3^36 := by
  constructor
  · rintro ⟨g,b,l,p⟩
    have e : Top 122 x :=
      ⟨enlarge p l, Nat.le_trans (by decide : 22*peak 122≤29*M) (Nat.mul_le_mul_left 29 g)⟩
    exact (five_values 36 x).mp e
  · rintro ⟨k,v,rfl⟩
    have h : M ≤ k*3^36 := by rcases v with rfl|rfl|rfl|rfl|rfl <;> decide
    exact ⟨h,122,Nat.le_refl _,((five_values 36 _).mpr ⟨k,v,rfl⟩).1⟩

/- A clock may constrain the number of stages as well as the sum of their widths.
   Consecutive integer widths have a common supporting inequality. -/

def costLine (r i : Nat) := (r+1)^r * r^i
def unitLine (r i : Nat) := r^(r+1) * (r+1)^i

theorem toll (r i : Nat) : costLine r (i+1)=costLine r i * r := by
  unfold costLine;rw [Nat.pow_succ,natMulAssoc]

theorem allowance (r i : Nat) : unitLine r (i+1)=unitLine r i * (r+1) := by
  unfold unitLine;rw [Nat.pow_succ (r+1),natMulAssoc]

theorem right_edge (r : Nat) (_h : 0<r) : ∀ i, r≤i → i*costLine r i ≤ unitLine r i := by
  intro i l
  induction l with
  | refl =>
    unfold costLine unitLine
    rw [Nat.pow_succ]
    conv => lhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
    conv => rhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
    exact Nat.le_refl _
  | @step i li ih =>
    have e : (i+1)*r≤i*(r+1) := by
      rw [Nat.succ_mul,Nat.mul_succ];exact Nat.add_le_add_left li _
    rw [toll,allowance,←natMulAssoc,exchange (i+1)]
    apply Nat.le_trans (Nat.mul_le_mul_right _ e)
    rw [exchange i]
    exact Nat.mul_le_mul_right _ ih

theorem left_edge (r : Nat) (h : 0<r) (k : Nat) :
    ∀ i, r=i+k → i*costLine r i ≤ unitLine r i := by
  induction k with
  | zero =>
    intro i e
    exact right_edge r h i (Nat.le_of_eq e)
  | succ k ih =>
    intro i q
    have e : i+1+k=r := by rw [Nat.add_right_comm];exact q.symm
    have w : i*(r+1)≤(i+1)*r := by
      rw [Nat.succ_mul,Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq q.symm)) _
    have u := ih (i+1) e.symm
    rw [toll,allowance,←natMulAssoc,exchange (i+1)] at u
    apply shrink (Nat.succ_pos r)
    rw [Nat.mul_comm (r+1),Nat.mul_comm (r+1),exchange i]
    exact Nat.le_trans (Nat.mul_le_mul_right _ w) u

theorem tangent {r : Nat} (h : 0<r) (i : Nat) : i*costLine r i≤unitLine r i := by
  cases Nat.le_total r i with
  | inl v => exact right_edge r h i v
  | inr v =>
    obtain ⟨k,e⟩ := Nat.le.dest v
    exact left_edge r h k i e.symm

theorem exp_sum (b i j : Nat) : b^(i+j)=b^i*b^j := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
  | succ j ih =>
    rw [←Nat.add_assoc,Nat.pow_succ,ih,Nat.pow_succ b j,natMulAssoc]

theorem exp_product (b i j : Nat) : b^(i*j)=(b^i)^j := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.pow_zero,Nat.pow_zero]
  | succ j ih =>
    rw [Nat.mul_succ,exp_sum,ih,Nat.pow_succ (b^i)]

def weight (r c t : Nat) := ((r+1)^r)^t * r^c
def limit (r c t : Nat) := (r^(r+1))^t * (r+1)^c

theorem widen (r c t i : Nat) :
    weight r (c+i) (t+1)=weight r c t*costLine r i := by
  unfold weight costLine
  rw [exp_sum r c i,Nat.pow_succ ((r+1)^r)]
  conv => lhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
  conv => rhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]

theorem extend (r c t i : Nat) :
    limit r (c+i) (t+1)=limit r c t*unitLine r i := by
  unfold limit unitLine
  rw [exp_sum (r+1) c i,Nat.pow_succ (r^(r+1))]
  conv => lhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
  conv => rhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]

theorem one_more_round {r c t x : Nat} (h : 0<r)
    (u : x*weight r c t≤limit r c t) (i : Nat) :
    x*i*weight r (c+i) (t+1)≤limit r (c+i) (t+1) := by
  rw [widen,extend,←natMulAssoc,exchange x i,natMulAssoc]
  exact Nat.mul_le_mul u (tangent h i)

/- In a chain, each of the a inputs reads the last register, and each
   of the b inputs starts at the source. Both cost a single wire. -/
abbrev Commands := Nat → Nat × Nat
def widthAt (d : Commands) (t : Nat) := (d t).1+(d t).2

def spent (d : Commands) : Nat → Nat
 | 0 => 0
 | t+1 => spent d t+widthAt d t

def transfer (n : Nat) (u : Nat × Nat) := n*u.1+u.2

def pulses (seed : Nat) (d : Commands) : Nat → Nat
 | 0 => seed
 | t+1 => transfer (pulses seed d t) (d t)

def direct (d : Commands) : Nat → Nat
 | 0 => 1
 | t+1 => direct d t*widthAt d t

def Active (d : Commands) (t : Nat) := ∀ j, j<t → 1≤widthAt d j

theorem pulse_bound {x h : Nat} (u : Nat × Nat) (p : 1≤h) (v : x≤h) :
    transfer x u≤h*(u.1+u.2) := by
  unfold transfer
  rw [Nat.mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ v)
  have f := Nat.mul_le_mul_right u.2 p
  rw [Nat.one_mul] at f
  exact f

theorem width_ok (k : Nat) : k≤peak k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (spreading k)

theorem highest (d : Commands) (t : Nat) : pulses 1 d t≤peak (spent d t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ i h =>
    apply Nat.le_trans (pulse_bound (d i) (positive _) h)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (width_ok (widthAt d i)))
    exact join_product _ _

theorem all_past {d : Commands} {t : Nat} (s : Active d t) :
    1≤direct d t ∧ pulses 1 d t≤direct d t := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ i h =>
    obtain ⟨p,v⟩ := h (fun j l => s j (Nat.lt_succ_of_lt l))
    exact ⟨Nat.mul_le_mul p (s i (Nat.lt_succ_self _)),pulse_bound (d i) p v⟩

theorem service_limit (d : Commands) {r : Nat} (g : 0<r) (t : Nat) :
    direct d t*weight r (spent d t) t≤limit r (spent d t) t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ i u => exact one_more_round g u (widthAt d i)

theorem universal_limit {d : Commands} {t : Nat} (s : Active d t) {r : Nat} (h : 0<r) :
    pulses 1 d t*weight r (spent d t) t≤limit r (spent d t) t :=
  Nat.le_trans (Nat.mul_le_mul_right _ (all_past s).2) (service_limit d h t)

def Below (r t : Nat) := limit r 122 t<M*weight r 122 t

theorem previous {r : Nat} (_g : 0<r) (h : (r+1)^r≤r^(r+1)) (t : Nat)
    (u : Below r (t+1)) : Below r t := by
  unfold Below limit weight at *
  rw [Nat.pow_succ (r^(r+1)),Nat.pow_succ ((r+1)^r),
    exchange _ (r^(r+1)),exchange _ ((r+1)^r),←natMulAssoc M] at u
  apply Nat.lt_of_not_ge
  intro l
  exact (Nat.not_le_of_lt u) (Nat.mul_le_mul l h)

theorem next_bound {r : Nat} (g : 0<r) (h : r^(r+1)≤(r+1)^r) (t : Nat)
    (u : Below r t) : Below r (t+1) := by
  unfold Below limit weight at *
  rw [Nat.pow_succ (r^(r+1)),Nat.pow_succ ((r+1)^r),
    exchange _ (r^(r+1)),exchange _ ((r+1)^r),←natMulAssoc M]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos g))
    (Nat.mul_le_mul_left _ h)

theorem early (t : Nat) (h : t≤39) : Below 3 t := by
  have retreat (k i : Nat) : Below 3 (i+k) → Below 3 i := by
    induction k with
    | zero => exact fun u => u
    | succ k v => exact fun u => v (previous (by decide) (by decide) (i+k) u)
  obtain ⟨k,e⟩ := Nat.le.dest h
  apply retreat k t
  rw [e];unfold Below limit weight;decide

theorem late {t : Nat} (h : 44≤t) : Below 2 t := by
  induction h with
  | refl => unfold Below limit weight;decide
  | step _ u => exact next_bound (by decide) (by decide) _ u

theorem not_outside {d : Commands} {t : Nat} (s : Active d t)
    (b : spent d t≤122) (f : M≤pulses 1 d t) : 40≤t ∧ t≤43 := by
  have eq : spent d t=122 := by
    apply Nat.le_antisymm b
    apply Nat.le_of_not_gt
    intro l
    have z := Nat.le_trans (highest d t) (monotone (Nat.le_of_lt_succ l))
    rw [last_peak] at z
    exact (by decide : ¬ M≤16210220612075905068) (Nat.le_trans f z)
  have wall {r : Nat} (p : 0<r) (g : Below r t) : False := by
    have u := universal_limit s p
    rw [eq] at u
    exact (Nat.not_le_of_lt g) (Nat.le_trans (Nat.mul_le_mul_right _ f) u)
  exact ⟨Nat.le_of_not_gt fun e => wall (by decide : 0<3) (early t (Nat.le_of_lt_succ e)),
         Nat.le_of_not_gt fun e => wall (by decide : 0<2) (late e)⟩

def twoRates (a b k : Nat) : Commands :=
  fun i => if i<k then (a,0) else (b,0)

theorem inside_run (a b k t : Nat) (v : t≤k) :
    spent (twoRates a b k) t=a*t ∧ pulses 1 (twoRates a b k) t=a^t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t u =>
    obtain ⟨x,y⟩ := u (Nat.le_of_succ_le v)
    rw [spent,pulses,x,y]
    unfold widthAt transfer twoRates
    split
    · rw [Nat.mul_succ,Nat.pow_succ];exact ⟨rfl,rfl⟩
    · next no => exact False.elim (no v)

theorem two_runs (a b k t : Nat) :
    spent (twoRates a b k) (k+t)=a*k+b*t ∧
    pulses 1 (twoRates a b k) (k+t)=a^k*b^t := by
  induction t with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    exact inside_run _ _ _ _ (Nat.le_refl _)
  | succ t u =>
    rw [←Nat.add_assoc,spent,pulses,u.1,u.2]
    unfold widthAt transfer twoRates
    split
    · next bad => exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right k t)) bad)
    · rw [Nat.mul_succ b t,Nat.pow_succ b t]
      exact ⟨Nat.add_assoc _ _ _,natMulAssoc _ _ _⟩

theorem lit {a b : Nat} (x : 0<a) (y : 0<b) (k t : Nat) : Active (twoRates a b k) t := by
  intro i _
  unfold widthAt twoRates
  split
  · exact x
  · exact y

def SpillAt (t : Nat) : Prop :=
  ∃ d, Active d t ∧ spent d t=122 ∧ M≤pulses 1 d t

theorem example_spill {a b k n t : Nat} (x : 0<a) (y : 0<b) (v : a*k+b*n=122)
    (u : M≤a^k*b^n) (e : k+n=t) : SpillAt t := by
  subst t
  have p := two_runs a b k n
  exact ⟨_,lit x y k _,p.1.trans v,Nat.le_trans u (Nat.le_of_eq p.2.symm)⟩

theorem window (t : Nat) : SpillAt t ↔ 40≤t ∧ t≤43 := by
  constructor
  · rintro ⟨d,a,b,c⟩
    exact not_outside a (Nat.le_of_eq b) c
  · rintro ⟨a,b⟩
    cases Nat.eq_or_lt_of_le a with
    | inl z => exact example_spill (a:=3) (b:=4) (k:=38) (n:=2) (by decide) (by decide) rfl (by decide) z
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl z => exact example_spill (a:=2) (b:=3) (k:=1) (n:=40) (by decide) (by decide) rfl (by decide) z
      | inr l =>
        cases Nat.eq_or_lt_of_le l with
        | inl z => exact example_spill (a:=2) (b:=3) (k:=4) (n:=38) (by decide) (by decide) rfl (by decide) z
        | inr u => exact example_spill (a:=2) (b:=3) (k:=7) (n:=36) (by decide) (by decide) rfl (by decide) (Nat.le_antisymm u b)

theorem groups : ∀ c, 2≤c → ∃ j k, j≤2 ∧ c=j+2+3*k
  | 0, l => False.elim (Nat.not_succ_le_zero _ l)
  | 1, l => False.elim ((by decide : ¬2≤1) l)
  | 2, _ => ⟨0,0,by decide,rfl⟩
  | 3, _ => ⟨1,0,by decide,rfl⟩
  | 4, _ => ⟨2,0,by decide,rfl⟩
  | k+5, _ => by
    obtain ⟨j,i,u,v⟩ := groups (k+2) (Nat.le_add_left _ _)
    exact ⟨j,i+1,u,by rw [Nat.mul_succ,←Nat.add_assoc,←v]⟩

theorem builds (c : Nat) (pos : 0<c) :
    ∃ d t, Active d t ∧ spent d t=c ∧ pulses 1 d t=peak c := by
  cases Nat.eq_or_lt_of_le pos with
  | inl l => subst c;exact ⟨twoRates 1 1 0,1,lit (by decide) (by decide) _ _,rfl,rfl⟩
  | inr h =>
    obtain ⟨j,k,z,w⟩ := groups c h
    have low : peak (j+2)=j+2 := by
      cases Nat.eq_or_lt_of_le z with
      | inl u => rw [u];rfl
      | inr u =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with
        | inl v => rw [v];rfl
        | inr v => rw [Nat.le_antisymm (Nat.le_of_lt_succ v) (Nat.zero_le _)];rfl
    have b := two_runs (j+2) 3 1 k
    refine ⟨_,_,lit (Nat.succ_pos (j+1)) (by decide : 0<3) 1 (1+k),?_,?_⟩
    · rw [b.1,Nat.mul_one,w]
    · rw [b.2,show (j+2)^1=j+2 from Nat.one_mul (j+2),w,clusters,low]

theorem exact_source {c : Nat} (p : 0<c) (m : Nat) :
    AllFit m c ↔ ∀ d t, Active d t → spent d t≤c → pulses 1 d t<m := by
  apply (safe_budget p m).trans
  constructor
  · exact fun g d t _ l => Nat.lt_of_le_of_lt (Nat.le_trans (highest d t) (monotone l)) g
  · intro r
    obtain ⟨d,t,h,w,v⟩ := builds c p
    rw [←v];exact r d t h (Nat.le_of_eq w)

set_option genCtorIdx true in
inductive Plan where
  | one
  | sum (x y : Plan)
  | times (x y : Plan)

def value : Plan → Nat
  | .one => 1
  | .sum x y => value x + value y
  | .times x y => value x * value y

def units : Plan → Nat
  | .one => 1
  | .sum x y => units x + units y
  | .times x y => units x + units y

theorem interpreted (p : Plan) : Reachable (value p) (units p) := by
  induction p with
  | one => exact .one
  | sum _ _ a b => exact .add a b
  | times _ _ a b => exact .mul a b

theorem realize {x c : Nat} (h : Reachable x c) : ∃ p, value p=x ∧ units p=c := by
  induction h with
  | one => exact ⟨.one,rfl,rfl⟩
  | add _ _ u v =>
    obtain ⟨p,rfl,rfl⟩ := u
    obtain ⟨q,rfl,rfl⟩ := v
    exact ⟨.sum p q,rfl,rfl⟩
  | mul _ _ u v =>
    obtain ⟨p,rfl,rfl⟩ := u
    obtain ⟨q,rfl,rfl⟩ := v
    exact ⟨.times p q,rfl,rfl⟩

def Aliases (c x y : Nat) := Reachable x c ∧ Reachable y c ∧ x<y ∧ x%M=y%M
def Collides (c : Nat) := ∃ x y, Aliases c x y

def low1 : Plan := (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.times (.times (.times (.sum (.sum .one .one) .one) (.sum .one .one)) (.sum (.sum .one .one) .one)) (.sum (.times (.sum (.times (.sum .one .one) (.sum .one .one)) .one) (.sum .one .one)) .one)) .one) (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.times (.times (.sum .one .one) (.sum .one .one)) (.sum .one .one))) .one) (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.times (.times (.sum .one .one) (.sum .one .one)) (.times (.sum .one .one) (.sum .one .one))) .one) (.sum (.times (.times (.sum (.times (.times (.sum (.sum .one .one) .one) (.sum .one .one)) (.times (.sum (.sum .one .one) .one) (.sum .one .one))) .one) (.times (.sum (.times (.sum (.times (.sum .one .one) (.sum .one .one)) .one) (.sum .one .one)) .one) (.sum .one .one))) (.times (.sum (.times (.times (.times (.sum .one .one) (.sum .one .one)) (.times (.sum .one .one) (.sum .one .one))) (.times (.times (.sum .one .one) (.sum .one .one)) (.sum (.sum .one .one) .one))) .one) (.sum (.sum .one .one) .one))) .one)))))))))))) .one))))) .one)))))))

theorem realize_low1 : Reachable 231699429917005664 123 :=
  interpreted low1

def high1 : Plan := (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum (.sum .one .one) .one) .one)) (.sum (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) .one)) (.sum (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) .one))

theorem realize_high1 : Reachable 18678443503626557280 123 :=
  interpreted high1

theorem pair1 : Aliases 123 231699429917005664 18678443503626557280 :=
  ⟨realize_low1,realize_high1,by decide,by decide⟩

def low2 : Plan := (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.sum (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.sum (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.times (.sum (.sum .one .one) .one) (.sum .one .one))) .one) (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.times (.sum .one .one) (.sum .one .one)) .one) (.sum (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.sum (.times (.sum (.sum .one .one) .one) (.times (.sum (.times (.times (.sum (.times (.times (.sum (.sum .one .one) .one) (.sum .one .one)) (.sum (.sum .one .one) .one)) .one) (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one))) (.times (.times (.times (.sum (.sum .one .one) .one) (.sum .one .one)) (.sum (.sum .one .one) .one)) (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)))) .one) (.times (.sum (.times (.times (.sum (.sum .one .one) .one) (.sum .one .one)) (.sum (.sum .one .one) .one)) .one) (.sum (.sum .one .one) .one)))) .one)))))) .one)))))) .one)))))) .one)))))) .one))) .one))) .one)

theorem realize_low2 : Reachable 315085338415338509 123 :=
  interpreted low2

def high2 : Plan := (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum (.sum (.sum .one .one) .one) .one) .one)) (.sum (.sum (.sum (.sum .one .one) .one) .one) .one)) (.sum (.sum (.sum (.sum .one .one) .one) .one) .one))

theorem realize_high2 : Reachable 18761829412124890125 123 :=
  interpreted high2

theorem pair2 : Aliases 123 315085338415338509 18761829412124890125 :=
  ⟨realize_low2,realize_high2,by decide,by decide⟩

def low3 : Plan := (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.times (.times (.sum .one .one) (.sum .one .one)) (.sum (.sum .one .one) .one)) .one) (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.times (.sum .one .one) (.sum .one .one)) .one) (.times (.sum (.times (.sum .one .one) (.sum .one .one)) .one) (.sum (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.times (.sum (.sum .one .one) .one) (.sum (.times (.sum .one .one) (.times (.sum .one .one) (.times (.sum (.sum .one .one) .one) (.sum (.times (.sum (.times (.sum (.times (.times (.times (.times (.sum .one .one) (.sum .one .one)) (.sum (.sum .one .one) .one)) (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one))) (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)))) .one) (.times (.sum (.sum .one .one) .one) (.sum .one .one))) .one) (.times (.times (.sum (.sum .one .one) .one) (.sum .one .one)) (.times (.sum .one .one) (.sum .one .one)))) .one)))) .one)))))) (.sum .one .one)))))))))) .one)))))))))))))

theorem realize_low3 : Reachable 528182660133300224 123 :=
  interpreted low3

def high3 : Plan := (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum .one .one) .one)) (.sum (.sum (.sum .one .one) .one) .one)) (.sum (.sum (.sum .one .one) .one) .one)) (.sum (.sum (.sum .one .one) .one) .one)) (.sum (.sum (.sum .one .one) .one) .one)) (.sum (.sum (.sum .one .one) .one) .one)) (.sum (.times (.sum (.sum .one .one) .one) (.sum (.sum .one .one) .one)) .one))

theorem realize_high3 : Reachable 18974926733842851840 123 :=
  interpreted high3

theorem pair3 : Aliases 123 528182660133300224 18974926733842851840 :=
  ⟨realize_low3,realize_high3,by decide,by decide⟩

theorem first_ambiguity {c x y : Nat} (h : Aliases c x y) : M≤y := by
  apply Nat.le_of_not_gt
  intro l
  have t := h.2.2.2
  rw [modSmall (Nat.lt_trans h.2.2.1 l),modSmall l] at t
  exact Nat.ne_of_lt h.2.2.1 t

theorem alias_bounds (c : Nat) :
    (c≤121 → ¬Collides c) ∧ (123≤c → Collides c) := by
  constructor
  · rintro l ⟨x,y,h⟩
    exact Nat.not_lt_of_le (first_ambiguity h)
      ((last_fits c).mpr l y c (Nat.le_refl _) h.2.1)
  · intro l
    exact ⟨_,_,enlarge pair1.1 l,enlarge pair1.2.1 l,pair1.2.2⟩

theorem two_turns {x y : Nat} (l : x<y) (u : y<M+M) (v : M≤y) (e : x%M=y%M) :
    x=y-M := by
  have b : y-M<M := by
    apply Nat.lt_of_not_ge
    intro d
    have r := Nat.add_le_add_right d M
    rw [putBack v] at r
    exact Nat.not_le_of_lt u r
  have pos : 0<M := by decide
  rw [dropChunk pos v,modSmall b] at e
  have z : x<M := by
    apply Nat.lt_of_not_ge
    intro g
    have t : x-M<y-M := by
      have q : x-M+M<y-M+M := by rw [putBack g,putBack v];exact l
      exact Nat.lt_of_add_lt_add_right q
    rw [dropChunk pos g,modSmall (Nat.lt_trans t b)] at e
    exact Nat.ne_of_lt t e
  rw [modSmall z] at e
  exact e

theorem aliases_122 (x y : Nat) :
    Aliases 122 x y ↔
      (∃ k, Five k ∧ y=k*3^36) ∧ x=y-M ∧ Reachable x 122 := by
  constructor
  · intro h
    have v := first_ambiguity h
    have u : y<M+M := Nat.lt_of_le_of_lt (maximum h.2.1) (by rw [first_spill];decide)
    exact ⟨(first_five y).mp ⟨v,122,Nat.le_refl _,h.2.1⟩,
      two_turns h.2.2.1 u v h.2.2.2,h.1⟩
  · rintro ⟨g,eh,f⟩
    obtain ⟨v,b,l,p⟩ := (first_five y).mpr g
    have z : y-M<y := by
      exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (by decide : 0<M)) (putBack v)
    refine ⟨f,enlarge p l,?_,?_⟩
    · rw [eh];exact z
    · rw [eh];exact (dropChunk (by decide) v).symm

theorem five_decide :
    Collides 122 ↔ ∃ k, Five k ∧ Reachable (k*3^36-M) 122 := by
  constructor
  · rintro ⟨x,y,t⟩
    obtain ⟨⟨k,e,q⟩,d,h⟩ := (aliases_122 x y).mp t
    refine ⟨k,e,?_⟩
    rw [←q,←d];exact h
  · rintro ⟨k,e,h⟩
    exact ⟨_,_,(aliases_122 _ _).mpr ⟨⟨k,e,rfl⟩,rfl,h⟩⟩

theorem paid {r c t x : Nat} (u : x*weight r c t ≤ limit r c t)
    {b : Nat} (l : c≤b) : x*weight r b t ≤ limit r b t := by
  induction l with
  | refl => exact u
  | @step i _ ih =>
    unfold weight limit at *
    rw [Nat.pow_succ r i,Nat.pow_succ (r+1) i,←natMulAssoc (((r+1)^r)^t),←natMulAssoc x,←natMulAssoc ((r^(r+1))^t)]
    exact Nat.mul_le_mul ih (Nat.le_succ _)

theorem in_full (r k n : Nat) :
    r^k*(r+1)^n * weight r (r*k+(r+1)*n) (k+n) = limit r (r*k+(r+1)*n) (k+n) := by
  have a : (r+1)*(k+n)=k+(r*k+(r+1)*n) := by
    rw [Nat.mul_add,Nat.succ_mul r k,Nat.add_comm (r*k) k,Nat.add_assoc]
  have b : r*k+(r+1)*n=n+r*(k+n) := by
    rw [Nat.mul_add,Nat.succ_mul r n,Nat.add_comm n,Nat.add_assoc]
  unfold weight limit
  rw [←exp_product,←exp_product,a,exp_sum r k]
  conv =>
    rhs
    rhs
    rw [b,exp_sum]
  conv => lhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]
  conv => rhs; simp only [natMulAssoc,Nat.mul_comm,first_swap]

def Best (t c y : Nat) : Prop :=
  (∀ d, Active d t → spent d t≤c → pulses 1 d t≤y) ∧
  ∃ d, Active d t ∧ spent d t=c ∧ pulses 1 d t=y

theorem balanced {r : Nat} (p : 0<r) (k n : Nat) :
    Best (k+n) (r*k+(r+1)*n) (r^k*(r+1)^n) := by
  constructor
  · intro d s g
    have e := paid (universal_limit s p) g
    rw [←in_full] at e
    rw [Nat.mul_comm,Nat.mul_comm (_*_)] at e
    exact shrink (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos p)) e
  · exact ⟨_,lit p (Nat.succ_pos r) _ _,two_runs r (r+1) k n⟩

theorem partition {t c : Nat} (p : 0<t) (l : t≤c) :
    ∃ r k n : Nat, 0<r ∧ n<t ∧ t=k+n ∧ c=r*k+(r+1)*n := by
  obtain ⟨r,d⟩ := rebuild p c
  have q := modBound p c
  have rpos : 0<r := by
    cases r with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero] at d
      rw [d] at q
      exact False.elim (Nat.not_lt_of_le l q)
    | succ i => exact Nat.succ_pos _
  refine ⟨r,t-(c%t),c%t,rpos,q,(putBack (Nat.le_of_lt q)).symm,?_⟩
  rw [Nat.succ_mul,Nat.add_comm (r*(c%t)),←Nat.add_assoc,Nat.add_right_comm,
      ←Nat.mul_add,putBack (Nat.le_of_lt q),Nat.add_comm]
  exact d.symm

theorem best_at {t c : Nat} (p : 0<t) (l : t≤c) :
    ∃ r k n, 0<r ∧ n<t ∧ t=k+n ∧ c=r*k+(r+1)*n ∧ Best t c (r^k*(r+1)^n) := by
  obtain ⟨r,k,n,u,v,f,g⟩ := partition p l
  exact ⟨r,k,n,u,v,f,g,by rw [f,g];exact balanced u k n⟩

theorem tally (x : Nat) (p : 0<x) : Reachable x x := by
  induction x with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ x h =>
    cases x with
    | zero => exact .one
    | succ k => exact Reachable.add (h (Nat.succ_pos k)) .one

theorem affine {x c : Nat} (a b : Nat) (h : Reachable x c) (p : 1≤a+b) :
    Reachable (x*a+b) (c+(a+b)) := by
  cases a with
  | zero =>
    rw [Nat.zero_add] at p
    rw [Nat.mul_zero,Nat.zero_add]
    exact enlarge (tally b p) (Nat.le_add_left _ _)
  | succ a =>
    have u := Reachable.mul h (tally (a+1) (Nat.succ_pos _))
    cases b with
    | zero => exact u
    | succ b =>
      rw [←Nat.add_assoc c]
      exact Reachable.add u (tally _ (Nat.succ_pos _))

theorem routes (d : Commands) (t : Nat) (s : Active d t) (p : 0<t) :
    Reachable (pulses 1 d t) (spent d t) := by
  induction t with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ t ih =>
    cases t with
    | zero =>
      change Reachable (1*(d 0).1+(d 0).2) (0+widthAt d 0)
      rw [Nat.one_mul,Nat.zero_add]
      exact tally _ (s 0 (Nat.lt_succ_self _))
    | succ t =>
      exact affine _ _ (ih (fun j l => s j (Nat.lt_succ_of_lt l)) (Nat.succ_pos _))
        (s _ (Nat.lt_succ_self _))

def Net (x : Nat) := ∃ d t, Active d t ∧ spent d t=122 ∧ pulses 1 d t=x

theorem simple {a b k n x : Nat} (p : 0<a) (q : 0<b)
    (g : a*k+b*n=122) (l : a^k*b^n=x) : Net x :=
  ⟨_,_,lit p q k (k+n), (two_runs a b k n).1.trans g,(two_runs a b k n).2.trans l⟩

def tapped : Commands
  | 0 => (2,0)
  | 1 => (3,1)
  | 2 => (2,0)
  | _+3 => (3,0)

theorem tap_lit (t : Nat) : Active tapped t := by
  intro i _
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i => exact (by decide : 1≤3)

theorem reach_top {k : Nat} (f : Five k) : Net (k*3^36) := by
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact simple (a:=2) (k:=1) (b:=3) (n:=40) (by decide) (by decide) rfl rfl
  · exact simple (a:=2) (k:=4) (b:=3) (n:=38) (by decide) (by decide) rfl rfl
  · exact simple (a:=5) (k:=1) (b:=3) (n:=39) (by decide) (by decide) rfl rfl
  · exact simple (a:=2) (k:=7) (b:=3) (n:=36) (by decide) (by decide) rfl rfl
  · exact ⟨tapped,41,tap_lit 41,by decide,by decide⟩

theorem physical_five (x : Nat) :
    M≤x ∧ Net x ↔ ∃ k, Five k ∧ x=k*3^36 := by
  constructor
  · rintro ⟨h,d,t,s,e,v⟩
    have z : 0<t := by
      cases t with
      | zero => exact False.elim ((by decide : (0:Nat)≠122) e)
      | succ t => exact Nat.succ_pos _
    exact (first_five x).mp ⟨h,_,Nat.le_of_eq e,by rw [←v];exact routes d t s z⟩
  · rintro ⟨k,g,rfl⟩
    exact ⟨((first_five _).mpr ⟨k,g,rfl⟩).1,reach_top g⟩

open JetBalance.FiniteStep hiding weight

def mark (n : Nat) : U := if n<M then 0 else 1

def addAlarm (x y : U) : U := if lastWord-x < y then 1 else 0
def mulAlarm (x y : U) : U :=
  if x < 1 then 0 else if y < 1 then 0 else addAlarm y (product (x-1) y)

theorem clear {n : Nat} (h : n<M) : mark n=0 := by
  unfold mark;split
  · rfl
  · next l => exact False.elim (l h)

theorem raised {n : Nat} (h : M≤n) : mark n=1 := by
  unfold mark;split
  · next l => exact False.elim (Nat.not_lt_of_le h l)
  · rfl

theorem add_alarm (x y : U) : addAlarm x y=mark (x.toNat+y.toNat) := by
  have e := sub_exact (digit_bound x)
  have f : (lastWord-x).toNat=maxVal-x.toNat := natural_sub _ _ (digit_bound x)
  unfold addAlarm
  split
  next v =>
    change (lastWord-x).toNat < y.toNat at v
    rw [f] at v
    have d := Nat.add_lt_add_left v x.toNat
    rw [←e] at d
    exact (raised d).symm
  next v =>
    have u := Nat.le_of_not_gt (show ¬(lastWord-x).toNat<y.toNat from v)
    rw [f] at u
    have d := Nat.add_le_add_left u x.toNat
    rw [←e] at d
    exact (clear (Nat.lt_succ_of_le d)).symm

theorem add_capped {b : Nat} (pos : 1≤b) (a : Nat) :
    mark (b+clip maxVal a)=mark (b+a) := by
  cases Nat.le_total a maxVal with
  | inl l => rw [capped l]
  | inr l =>
    rw [enough l]
    have d : M≤b+maxVal := Nat.le_trans (by decide : M≤1+maxVal)
      (Nat.add_le_add_right pos _)
    rw [raised d,raised (Nat.le_trans d (Nat.add_le_add_left l _))]

theorem below_one {x : U} (l : x<1) : x.toNat=0 :=
  Nat.le_antisymm (Nat.le_of_lt_succ (show x.toNat<1 from l)) (Nat.zero_le _)

theorem positive_digit {x : U} (l : ¬x<1) : 1≤x.toNat :=
  Nat.le_of_not_gt (show ¬x.toNat<1 from l)

theorem mul_alarm (x y : U) : mulAlarm x y=mark (x.toNat*y.toNat) := by
  unfold mulAlarm
  split
  next u => rw [below_one u,Nat.zero_mul];rfl
  next u =>
    split
    next v => rw [below_one v,Nat.mul_zero];rfl
    next v =>
      have q : (x-1).toNat=x.toNat-1 := natural_sub x 1 (positive_digit u)
      rw [add_alarm,exact_product,q,add_capped (positive_digit v)]
      have e : y.toNat+(x.toNat-1)*y.toNat=x.toNat*y.toNat := by
        rw [Nat.add_comm,←Nat.succ_mul,Nat.succ_eq_add_one,putBack (positive_digit u)]
      rw [e]

def residue (v : Nat) : U := UInt64.ofNat v
def pack (v : Nat) : U × U := (residue v,mark v)
def flag (h : U) : U := if h<1 then 0 else 1
def valueOf (s : U × U) : Nat := s.1.toNat + (if s.2<1 then 0 else M)

theorem low_read (v : Nat) : (residue v).toNat=v%M := rfl
theorem low_bound {x : Nat} (l : x<M) : (residue x).toNat=x := modSmall l

theorem round_trip (x : U) : residue x.toNat=x :=
  UInt64.toNat_inj.mp (low_bound (UInt64.toNat_lt x))

theorem canonical (x h : U) : pack (valueOf (x,h))=(x,flag h) := by
  change pack (x.toNat+(if h<1 then 0 else M))=(x,flag h)
  unfold flag
  split
  next _ =>
    rw [Nat.add_zero]
    unfold pack
    rw [clear (UInt64.toNat_lt x),round_trip]
  next _ =>
    unfold pack
    rw [raised (Nat.le_add_left _ _)]
    have e : residue (x.toNat+M)=x := by
      apply UInt64.toNat_inj.mp
      rw [low_read,period _ _ wide_positive,modSmall (UInt64.toNat_lt x)]
    rw [e]

theorem add_residue (x y : Nat) : residue x + residue y=residue (x+y) := by
  apply UInt64.toNat_inj.mp
  change (x%M+y%M)%M=(x+y)%M
  rw [addReduce _ _ _ wide_positive,addReduceR _ _ _ wide_positive]

theorem mul_residue (x y : Nat) : residue x * residue y=residue (x*y) := by
  apply UInt64.toNat_inj.mp
  change (x%M*(y%M))%M=(x*y)%M
  rw [mulReduce _ _ _ wide_positive,mulReduceR _ _ _ wide_positive]

set_option maxHeartbeats 160000
attribute [local irreducible] JetBalance.FiniteStep.sweep JetBalance.FiniteStep.product
def either (h k w : U) : U := if h<1 then if k<1 then w else 1 else 1
theorem both_low (w : U) : either 0 0 w=w := rfl
theorem second_high (w : U) : either 0 1 w=1 := rfl
theorem first_high (k w : U) : either 1 k w=1 := rfl

def addFlag (x h y k : U) : U := either h k (addAlarm x y)

def nonzero (x : U) : U := if x<1 then 0 else 1

def levels (x h y k w : U) : U :=
  if h<1 then if k<1 then w else nonzero x
  else if k<1 then nonzero y else 1

def mulFlag (x h y k : U) : U := levels x h y k (mulAlarm x y)

theorem low_low (x y w : U) : levels x 0 y 0 w=w := rfl
theorem low_high (x y w : U) : levels x 0 y 1 w=nonzero x := rfl
theorem high_low (x y w : U) : levels x 1 y 0 w=nonzero y := rfl
theorem high_high (x y w : U) : levels x 1 y 1 w=1 := rfl

def merge (x y : U × U) : U × U :=
  (x.1+y.1,addFlag x.1 x.2 y.1 y.2)

def spread (x y : U × U) : U × U :=
  (x.1*y.1,mulFlag x.1 x.2 y.1 y.2)

theorem sensed_add (x y : Nat) :
    addFlag (residue x) (mark x) (residue y) (mark y)=mark (x+y) := by
  unfold addFlag
  cases Nat.lt_or_ge x M with
  | inl a =>
    rw [clear a]
    cases Nat.lt_or_ge y M with
    | inl b =>
      rw [clear b,both_low,add_alarm,low_bound a,low_bound b]
    | inr b => rw [raised b,second_high,raised (Nat.le_trans b (Nat.le_add_left _ _))]
  | inr a => rw [raised a,first_high,raised (Nat.le_trans a (Nat.le_add_right _ _))]

theorem larger {x y : Nat} (a : M≤x) (b : 1≤y) : M≤x*y :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one M).symm) (Nat.mul_le_mul a b)

theorem test_zero {x y : Nat} (l : x<M) (h : M≤y) :
    nonzero (residue x)=mark (y*x) := by
  unfold nonzero
  split
  next v =>
    have z := below_one v
    rw [low_bound l] at z
    rw [z,Nat.mul_zero];rfl
  next v =>
    have u := positive_digit v
    rw [low_bound l] at u
    exact (raised (larger h u)).symm

theorem sensed_mul (x y : Nat) :
    mulFlag (residue x) (mark x) (residue y) (mark y)=mark (x*y) := by
  unfold mulFlag
  cases Nat.lt_or_ge x M with
  | inl a =>
    rw [clear a]
    cases Nat.lt_or_ge y M with
    | inl b =>
      rw [clear b,low_low,mul_alarm,low_bound a,low_bound b]
    | inr b =>
      rw [raised b,low_high,Nat.mul_comm x]
      exact test_zero a b
  | inr a =>
    rw [raised a]
    cases Nat.lt_or_ge y M with
    | inl b => rw [clear b,high_low];exact test_zero b a
    | inr b => rw [raised b,high_high,raised (larger a (Nat.le_trans wide_positive b))]

theorem merge_exact (x y : Nat) : merge (pack x) (pack y)=pack (x+y) := by
  change (residue x + residue y,addFlag (residue x) (mark x) (residue y) (mark y))=_
  rw [add_residue,sensed_add];rfl

theorem spread_exact (x y : Nat) : spread (pack x) (pack y)=pack (x*y) := by
  change (residue x * residue y,mulFlag (residue x) (mark x) (residue y) (mark y))=_
  rw [mul_residue,sensed_mul];rfl

def calculate : Plan → U × U
  | .one => (1,0)
  | .sum x y => merge (calculate x) (calculate y)
  | .times x y => spread (calculate x) (calculate y)

theorem every_plan (p : Plan) : calculate p=pack (value p) := by
  induction p with
  | one => rfl
  | sum x y u v => rw [calculate,u,v,merge_exact];rfl
  | times x y u v => rw [calculate,u,v,spread_exact];rfl

theorem ready (x : U) : pack x.toNat=(x,0) := by
  unfold pack;rw [round_trip,clear (UInt64.toNat_lt _)]

def stepLow (x a b : U) : U := x*a+b
def stepFlag (x h a b : U) : U := addFlag (x*a) (mulFlag x h a 0) b 0
def step (s u : U × U) : U × U :=
  (stepLow s.1 u.1 u.2,stepFlag s.1 s.2 u.1 u.2)

def unpack (u : U × U) := (u.1.toNat,u.2.toNat)
abbrev Stream := Nat → U × U

theorem update_exact (n : Nat) (u : U × U) :
    step (pack n) u=pack (transfer n (unpack u)) := by
  change merge (spread (pack n) (u.1,0)) (u.2,0)=pack (n*u.1.toNat+u.2.toNat)
  rw [←ready,←ready,spread_exact,merge_exact]

def run (s : U × U) (d : Stream) : Nat → U × U
  | 0 => s
  | t+1 => step (run s d t) (d t)

theorem all_steps (n : Nat) (d : Stream) (t : Nat) :
    run (pack n) d t=pack (pulses n (fun i => unpack (d i)) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,pulses,ih,update_exact]

theorem all_words (x h : U) (d : Stream) (t : Nat) :
    run (x,flag h) d t=pack (pulses (valueOf (x,h)) (fun i => unpack (d i)) t) := by
  rw [←canonical];exact all_steps _ _ _

set_option maxHeartbeats 1500000

/- Every copy is an emitted event. A zero fan-out consumes the old
   batch. Injection starts at the source, independently of the batch. -/
structure Chamber (S : Type) where
  empty : S
  pulse : S
  join : S → S → S
  count : S → Nat
  vacant : count empty=0
  single : count pulse=1
  conserve : ∀ x y, count (join x y)=count x + count y

variable {S : Type}

def copies (g : Chamber S) (x : S) : Nat → S
  | 0 => g.empty
  | a+1 => g.join (copies g x a) x

def inject (g : Chamber S) (x : S) (u : Nat × Nat) :=
  g.join (copies g x u.1) (copies g g.pulse u.2)

def action (g : Chamber S) (v : S) (d : Commands) : Nat → S
  | 0 => v
  | i+1 => inject g (action g v d i) (d i)

theorem repeat_count (g : Chamber S) (x : S) (a : Nat) :
    g.count (copies g x a)=g.count x*a := by
  induction a with
  | zero => rw [copies,g.vacant,Nat.mul_zero]
  | succ a h => rw [copies,g.conserve,h,Nat.mul_succ]

theorem local_law (g : Chamber S) (x : S) (u : Nat × Nat) :
    g.count (inject g x u)=transfer (g.count x) u := by
  unfold inject transfer
  rw [g.conserve,repeat_count,repeat_count,g.single,Nat.one_mul]

theorem whole (g : Chamber S) (v : S) (d : Commands) (t : Nat) :
    g.count (action g v d t)=pulses (g.count v) d t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [action,local_law,ih,pulses]

def fired (x : Nat) (u : Nat × Nat) := x*(u.1-1)+u.2
def consumed (x : Nat) (u : Nat × Nat) := if u.1=0 then x else 0

def tolls (f : Nat → Nat × Nat → Nat) (g : Chamber S) (v : S) (d : Commands) : Nat → Nat
  | 0 => 0
  | t+1 => tolls f g v d t+f (g.count (action g v d t)) (d t)

theorem step_balance (x : Nat) (u : Nat × Nat) :
    transfer x u + consumed x u=x+fired x u := by
  obtain ⟨a,b⟩ := u
  change x*a+b+(if a=0 then x else 0)=x+(x*(a-1)+b)
  cases a with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
            exact Nat.add_comm _ _
  | succ a =>
    rw [Nat.mul_succ,Nat.succ_sub_one,Nat.add_comm (x*a),Nat.add_assoc x]
    rfl

theorem balance (g : Chamber S) (v : S) (d : Commands) (t : Nat) :
    g.count (action g v d t)+tolls consumed g v d t=g.count v+tolls fired g v d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [action,local_law,tolls,tolls,←Nat.add_assoc,Nat.add_right_comm,step_balance,
      Nat.add_right_comm,ih,Nat.add_assoc]

def account (g : Chamber S) (v : S) (d : Commands) (t n : Nat) :=
  n+tolls consumed g v d t=g.count v+tolls fired g v d t

theorem read_account (g : Chamber S) (v : S) (d : Commands) (t n : Nat) :
    account g v d t n ↔ n=g.count (action g v d t) := by
  unfold account
  rw [←balance g v d t]
  constructor
  · intro l
    exact Nat.le_antisymm (discard (Nat.le_of_eq l)) (discard (Nat.le_of_eq l.symm))
  · intro e;rw [e]

def traced (d : Stream) : Commands := fun i => unpack (d i)

theorem measured (g : Chamber S) (v : S) (d : Stream) (t n : Nat)
    (h : account g v (traced d) t n) :
    run (pack (g.count v)) d t=pack n := by
  rw [(read_account g v (traced d) t n).mp h,whole]
  exact all_steps _ _ _

theorem congruent (g : Chamber S) (v : S) (d : Stream) (t : Nat) :
    account g v (traced d) t (g.count (action g v (traced d) t)) ∧
    run (pack (g.count v)) d t=pack (g.count (action g v (traced d) t)) :=
  ⟨balance g v _ _,measured g v d t _ (balance g v _ _)⟩

theorem ok_iff (n : Nat) : (pack n).2=0 ↔ n<M := by
  change mark n=0 ↔ n<M
  constructor
  · intro u;apply Nat.lt_of_not_ge
    intro v;rw [raised v] at u;exact (by decide : (1:U)≠0) u
  · exact clear

theorem short_iff (n : Nat) : (pack n).1.toNat=n ↔ n<M := by
  constructor
  · intro e;exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (UInt64.toNat_lt _)
  · exact low_bound

theorem actual (g : Chamber S) (v : S) (d : Stream) (t : Nat) :
    ((run (pack (g.count v)) d t).2=0 ↔ g.count (action g v (traced d) t)<M) ∧
    ((run (pack (g.count v)) d t).1.toNat=g.count (action g v (traced d) t) ↔
      (run (pack (g.count v)) d t).2=0) := by
  rw [(congruent g v d t).2]
  exact ⟨ok_iff _,(short_iff _).trans (ok_iff _).symm⟩

theorem no_loss (g : Chamber S) (d : Stream) (t : Nat) (c : spent (traced d) t≤121) :
    (run (1,0) d t).2=0 ∧
    (run (1,0) d t).1.toNat=g.count (action g g.pulse (traced d) t) := by
  have v := actual g g.pulse d t
  rw [g.single] at v
  have q : g.count (action g g.pulse (traced d) t)<M := by
    rw [whole,g.single]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (highest _ _) (monotone c))
      (by rw [last_peak];decide)
  exact ⟨v.1.mpr q,v.2.mpr (v.1.mpr q)⟩

theorem bit_ready (n : Nat) : flag (mark n)=mark n := by
  cases Nat.lt_or_ge n M with
  | inl l => rw [clear l];rfl
  | inr l => rw [raised l];rfl

theorem shrink_pack (n : Nat) : pack (valueOf (pack n))=pack n := by
  unfold pack
  exact (canonical _ _).trans (by rw [bit_ready])

theorem pack_bound (s : U × U) : valueOf s<M+M := by
  unfold valueOf
  split
  next _ => exact Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.le_add_right _ _)
  next _ => exact Nat.add_lt_add_right (UInt64.toNat_lt _) M

theorem read_back {n : Nat} (h : n<M+M) : valueOf (pack n)=n := by
  change (residue n).toNat + (if mark n<1 then 0 else M)=_
  cases Nat.lt_or_ge n M with
  | inl l =>
    rw [clear l,low_bound l];rfl
  | inr l =>
    rw [raised l,low_read,dropChunk wide_positive l]
    have a : n-M<M := by
      have q : n-M+M<M+M := by rw [putBack l];exact h
      exact Nat.lt_of_add_lt_add_right q
    rw [modSmall a]
    exact putBack l

theorem large_equal {x y : Nat} (a : M≤x) (b : M≤y) (f : x%M=y%M) : pack x=pack y := by
  refine Prod.ext ?_ ?_
  · change residue x=residue y
    apply UInt64.toNat_inj.mp
    exact f
  · exact (raised a).trans (raised b).symm

theorem beyond (x : Nat) (l : M≤x) : pack (x+M)=pack x :=
  large_equal (x:=x+M) (y:=x) (Nat.le_add_left _ _) l (period x M wide_positive)

def half : Nat → Nat
 | 0 => 0
 | 1 => 0
 | n+2 => half n+1

def bit : Nat → Nat
 | 0 => 0
 | 1 => 1
 | n+2 => bit n

theorem halve : ∀ n : Nat, bit n<2 ∧ 2*half n+bit n=n
  | 0 => ⟨by decide,rfl⟩
  | 1 => ⟨by decide,rfl⟩
  | n+2 => by
    obtain ⟨l,e⟩ := halve n
    rw [bit,half,Nat.mul_succ,Nat.add_right_comm,e]
    exact ⟨l,rfl⟩

def sample (n : Nat) : Stream
  | 0 => (2,0)
  | _+1 => (residue (half n),residue (bit n))

theorem sample_two {n : Nat} (l : n<M+M) : pulses 1 (traced (sample n)) 2=n := by
  have u := halve n
  have p : half n<M := by
    apply Nat.lt_of_not_ge
    intro g
    have d := Nat.le_trans (Nat.mul_le_mul_left 2 g) (Nat.le_add_right _ (bit n))
    rw [u.2] at d
    exact Nat.not_le_of_lt l d
  change 2*(residue (half n)).toNat+(residue (bit n)).toNat=n
  rw [low_bound p,low_bound (Nat.lt_trans u.1 (by decide : 2<M))]
  exact u.2

def Observable (k : Nat) := ∃ (store : Stream → Nat → Nat) (read : Nat → U × U),
  ∀ d t, store d t<k ∧ read (store d t)=pack (pulses 1 (traced d) t)

theorem capacity (k : Nat) : Observable k ↔ M+M≤k := by
  constructor
  · rintro ⟨record,read,h⟩
    apply Nat.le_of_not_gt
    intro v
    obtain ⟨i,u,j,w,diff,e⟩ :=
      GeneralArithmetic.pigeonhole_nat k (fun n => record (sample n) 2)
        (fun n _ => (h (sample n) 2).1)
    have a := Nat.lt_of_le_of_lt u v
    have b := Nat.lt_of_le_of_lt w v
    have z := congrArg read e
    change read (record (sample i) 2)=read (record (sample j) 2) at z
    rw [(h _ _).2,(h _ _).2,sample_two a,sample_two b] at z
    apply diff
    exact (read_back a).symm.trans ((congrArg valueOf z).trans (read_back b))
  · intro l
    refine ⟨fun d t => valueOf (run (1,0) d t),pack,fun d t => ⟨Nat.lt_of_lt_of_le
      (pack_bound _) l,?_⟩⟩
    change pack (valueOf (run (pack 1) d t))=_
    rw [all_steps,shrink_pack];rfl

theorem bits (n : Nat) : Observable (2^n) ↔ 65≤n := by
  apply (capacity _).trans
  constructor
  · intro h;apply Nat.le_of_not_gt
    intro l;exact Nat.not_lt_of_le h (JetBalance.FiniteStep.pow_strict l)
  · intro h
    cases Nat.eq_or_lt_of_le h with
    | inl e => rw [←e];exact Nat.le_refl _
    | inr g => exact Nat.le_of_lt (JetBalance.FiniteStep.pow_strict g)

theorem at_most_one_turn (n : Nat) : valueOf (pack n)=n ↔ n<M+M := by
  constructor
  · intro l
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq l.symm) (pack_bound _)
  · exact read_back

theorem upper_123 : peak 123=36472996377170786403 := third 41
theorem lower_124 : peak 124=48630661836227715204 := clusters 2 40

theorem double_budget (c : Nat) : peak c<M+M ↔ c≤123 := by
  constructor
  · intro l;apply Nat.le_of_not_gt
    intro g
    have q := Nat.lt_of_le_of_lt (monotone (show 124≤c from g)) l
    rw [lower_124] at q;exact False.elim ((by decide : ¬48630661836227715204<M+M) q)
  · intro l
    exact Nat.lt_of_le_of_lt (monotone l) (by rw [upper_123];decide)

theorem exact_plan (p : Plan) : valueOf (calculate p)=value p ↔ value p<M+M := by
  rw [every_plan];exact at_most_one_turn _

theorem plan_limit (c : Nat) :
    (∀ p, units p≤c → valueOf (calculate p)=value p) ↔ c≤123 := by
  constructor
  · intro h
    cases c with
    | zero => exact Nat.zero_le _
    | succ i =>
      apply (double_budget _).mp
      obtain ⟨p,a,b⟩ := realize (attains _ (Nat.succ_pos i))
      rw [←a]
      exact (exact_plan p).mp (h p (Nat.le_of_eq b))
  · intro l p u
    exact (exact_plan p).mpr (Nat.lt_of_le_of_lt
      (Nat.le_trans (maximum (interpreted p)) (monotone u)) ((double_budget c).mpr l))

theorem bits_in_use (g : Chamber S) (d : Stream) (t : Nat) (c : spent (traced d) t≤123) :
    valueOf (run (1,0) d t)=g.count (action g g.pulse (traced d) t) := by
  have v := (congruent g g.pulse d t).2
  rw [g.single] at v
  change valueOf (run (pack 1) d t)=_
  rw [v]
  apply read_back
  rw [whole,g.single]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (highest _ _) (monotone c))
    ((double_budget 123).mpr (Nat.le_refl _))

theorem challenge_124 (g : Chamber S) :
    ∃ d t, spent (traced d) t=124 ∧
    valueOf (run (1,0) d t) ≠ g.count (action g g.pulse (traced d) t) := by
  let d : Stream := fun i => if i<1 then (4,0) else (3,0)
  have link (t : Nat) : spent (traced d) t=spent (twoRates 4 3 1) t ∧
      pulses 1 (traced d) t=pulses 1 (twoRates 4 3 1) t := by
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      have e : traced d t=twoRates 4 3 1 t := by
        unfold traced d twoRates
        split <;> rfl
      rw [spent,spent,pulses,pulses,ih.1,ih.2]
      unfold widthAt
      rw [e];exact ⟨rfl,rfl⟩
  have a := link (1+40)
  have b := two_runs 4 3 1 40
  refine ⟨d,1+40,a.1.trans b.1,?_⟩
  intro l
  have z := pack_bound (run (1,0) d (1+40))
  rw [l,whole,g.single,a.2,b.2] at z
  exact (by decide : ¬4^1*3^40<M+M) z

theorem chain_limit (g : Chamber S) (c : Nat) :
    (∀ d t, spent (traced d) t≤c →
      valueOf (run (1,0) d t)=g.count (action g g.pulse (traced d) t)) ↔ c≤123 := by
  constructor
  · intro h;apply Nat.le_of_not_gt
    intro l
    obtain ⟨d,t,u,v⟩ := challenge_124 g
    exact v (h d t (Nat.le_trans (Nat.le_of_eq u) l))
  · exact fun l d t u => bits_in_use g d t (Nat.le_trans u l)

def threes : Stream := fun _ => (3,0)

theorem triple_chain (t : Nat) :
    spent (traced threes) t=3*t ∧ pulses 1 (traced threes) t=3^t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t h =>
    rw [spent,pulses,h.1,h.2,Nat.pow_succ,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem ternary (g : Chamber S) (t : Nat) (p : 0<t) :
    let n := g.count (action g g.pulse (traced threes) t)
    let w := spent (traced threes) t
    n=3^t ∧ Reachable n w ∧ (∀ b, Reachable n b → w≤b) ∧
    run (1,0) threes t=pack n ∧ ((run (1,0) threes t).2=0 ↔ t≤40) ∧
    (valueOf (run (1,0) threes t)=n ↔ t≤41) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have s := (congruent g g.pulse threes t).2
  rw [g.single,whole,g.single,(triple_chain t).2] at s
  change run (1,0) threes t=pack (3^t) at s
  rw [whole,g.single,(triple_chain t).2,(triple_chain t).1,s]
  have z := complexity_three_pow t p
  refine ⟨rfl,z.1,z.2,rfl,(ok_iff _).trans ?_,(at_most_one_turn _).trans ?_⟩
  · constructor
    · intro l;apply Nat.le_of_not_gt
      intro v
      exact Nat.not_le_of_lt l (Nat.le_trans (by decide : M≤3^41)
        (Nat.pow_le_pow_right (by decide) v))
    · intro v
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<3) v) (by decide)
  · constructor
    · intro l;apply Nat.le_of_not_gt
      intro v
      exact Nat.not_le_of_lt l (Nat.le_trans (by decide : M+M≤3^42)
        (Nat.pow_le_pow_right (by decide) v))
    · intro v
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<3) v) (by decide)

theorem mathematical_reverse (a b : Nat) :
    (∀ x y, transfer x (a,b)=transfer y (a,b) → x=y) ↔ 0<a := by
  constructor
  · intro l
    cases a with
    | zero =>
      have q := l 0 1 (rfl)
      exact False.elim (Nat.noConfusion q)
    | succ i => exact Nat.succ_pos _
  · intro p x y u
    change x*a+b=y*a+b at u
    have d := Nat.le_antisymm (discard (Nat.le_of_eq u)) (discard (Nat.le_of_eq u.symm))
    rw [Nat.mul_comm x a,Nat.mul_comm y a] at d
    exact cancel p d

def Reversible (u : U × U) := ∀ n k,
  step (pack n) u=step (pack k) u → pack n=pack k

theorem break_step (u : U × U) {n : Nat} (a : n<M)
    (b : M≤transfer n (unpack u)) : ¬Reversible u := by
  intro l
  let v := unpack u
  have eq : transfer (n+M) v=transfer n v+v.1*M := by
    unfold transfer;rw [distribute,Nat.add_right_comm,Nat.mul_comm M]
  have same : pack (transfer (n+M) v)=pack (transfer n v) := by
    rw [eq]
    exact large_equal (Nat.le_trans b (Nat.le_add_right _ _)) b (periods _ _ _ wide_positive)
  have f := l (n+M) n (by rw [update_exact,update_exact];exact same)
  have q : (pack (n+M)).2=0 := by rw [f];exact (ok_iff n).mpr a
  exact Nat.not_lt_of_le (Nat.le_add_left _ _) ((ok_iff _).mp q)

theorem word_reverse (u : U × U) : Reversible u ↔ unpack u=(1,0) := by
  constructor
  · intro l
    obtain ⟨a,b⟩ := u
    cases Nat.eq_zero_or_pos a.toNat with
    | inl z =>
      have f := l 0 1 (by
        rw [update_exact,update_exact]
        unfold transfer unpack
        rw [z]
        rfl)
      have t := congrArg valueOf f
      rw [read_back (by decide : 0<M+M),read_back (by decide : 1<M+M)] at t
      exact False.elim (Nat.noConfusion t)
    | inr z =>
      have out : ¬M≤maxVal*a.toNat+b.toNat :=
        fun g => break_step (a,b) (n:=maxVal) (by decide) g l
      cases Nat.eq_or_lt_of_le z with
      | inl e =>
        rw [←e,Nat.mul_one] at out
        have zero : b.toNat=0 := Nat.le_antisymm
          (Nat.le_of_not_gt (fun h => out (Nat.add_le_add_left h maxVal))) (Nat.zero_le _)
        unfold unpack
        rw [←e,zero]
      | inr e =>
        have k : M≤maxVal*a.toNat := Nat.le_trans (by decide : M≤maxVal*2)
          (Nat.mul_le_mul_left maxVal e)
        exact False.elim (out (Nat.le_trans k (Nat.le_add_right _ _)))
  · intro e n k z
    rw [update_exact,update_exact,e] at z
    change pack (n*1+0)=pack (k*1+0) at z
    rw [Nat.mul_one,Nat.mul_one] at z
    exact z

end
end Channels
end Crystal.IntegerComplexity
