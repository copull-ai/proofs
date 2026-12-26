set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-!
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs
No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application.

# Tao S_6 MUB-6 Full Algebraic Closure (Standalone Zero-Axiom Lean 4.36.0 + Unboxed Kronecker C99 Kernel)

Standalone zero-axiom, zero-import Lean 4.36.0 proof crystal for Hypothesis `(H3) taoNoThird`
on Terence Tao's isolated 6x6 complex Hadamard matrix `S_6` (`OpenQuantumProblems/13`,
mutually unbiased bases in dimension 6): no third mutually unbiased basis extends `{I_6, H}` for
any `H` in the full monomial + Gamma (`id`, `conj`, `transpose`, `dagger`) equivalence orbit of
`S_6`. The statements are uniform over every `OrderedRadField R` (an ordered field with square
roots of `3` and `15`) and quantify over all vectors of `(ComplexOver R)^6`, with no
discretisation of the phase torus:
- Sections 1-7: Exact ring `O = Z[omega, v] / (omega^2 + omega + 1, v^2 - 2v + 16)`,
  unitarity `S_6^* * S_6 = 6 * I_6`, M2 sharpness witness `F_2 ⊗ F_3` permitting a certified 3-MUB
  triplet, all 90 Brierley-Weigert vectors certified pairwise distinct and unbiased to `{I_6, S_6}`,
  and all `90 x 90 = 8,100` pairs proved non-orthogonal via the unboxed zero-runtime-call `uint64_t`
  4-lane Kronecker SWAR C99 scalar kernel `kroneckerNonOrth64`.
- Sections 8-10 (`brierley_weigert_completeness`): Over every `OrderedRadField R`, every vector
  `u` in `(ComplexOver R)^6` unbiased to `{I_6, S_6}` lies in the exact projective phase orbit of
  one of the 90 Brierley-Weigert codes `codes90`, proved by exact Walsh-Hadamard collinearity
  collapse and complete algebraic case analysis (Branches 1A-i, 1A-ii, 1A-iii, 1B-ii, 1B-i).
- Section 11 (`h3_tao_orbit_no_orthogonal_pair`, `h3_tao_orbit_no_third_mub`): Full monomial and
  Gamma-orbit invariance proving that for ANY matrix `H` in the equivalence orbit of Tao's `S_6`,
  no two vectors unbiased to `{I_6, H}` are orthogonal, and no third mutually unbiased basis
  extending `{I_6, H}` exists over `ComplexOver R`.
- Section 12 (`orderedRadField_nonvacuous`, `taoS6C_in_orbit`, `h3_tao_no_third_mub_radQ`):
  Non-vacuity. The totally ordered field `Q(sqrt 3)(sqrt 5)` is constructed in this file without
  axioms (canonical rationals, then two ordered quadratic extensions) and shown to be an
  `OrderedRadField` with `s3 = sqrt 3` and `s15 = sqrt 3 * sqrt 5`; `S_6` lies in its own orbit;
  and the flagship theorem is instantiated at this explicit model.
- Scope boundary: this crystal proves `(H3) taoNoThird` for the entire equivalence orbit of Tao's
  `S_6` in the form stated here, with this file's own definitions; no equivalence with other
  formal statements of `(H3)` is proved in this file. The real numbers satisfy the
  `OrderedRadField` hypotheses in classical mathematics (`ComplexOver R` is then the field of
  complex numbers), but no real-number instance is constructed here: the in-file model is
  `Q(sqrt 3)(sqrt 5)`. The general dimension-6 MUB problem over arbitrary complex Hadamard
  families remains open.
-/

namespace TaoS6Mub

/-! ## 1. Zero-Axiom Arithmetic, List Primitives, and UInt64 Addition Readback -/

theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x + 1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem iteFalse0 {α : Type} {p : Prop} [d : Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

theorem iteTrue0 {α : Type} {p : Prop} [d : Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem andBool_true {a b : Bool} (h : (if a then b else false) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem natBeq_refl : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

theorem natBeq_true : (a b : Nat) → Nat.beq a b = true → a = b
  | 0 => fun b h => match b with | 0 => rfl | _ + 1 => Bool.noConfusion h
  | a + 1 => fun b h => match b with | 0 => Bool.noConfusion h | b' + 1 => congrArg Nat.succ (natBeq_true a b' h)

def natEq0 (a b : Nat) : Nat := match Nat.beq a b with | true => 0 | false => 1

theorem natEq0_sound {a b : Nat} (h : natEq0 a b = 0) : a = b := by
  unfold natEq0 at h
  cases hb : Nat.beq a b with
  | true => exact natBeq_true a b hb
  | false => rw [hb] at h; exact Nat.noConfusion h

theorem natEq0_ne {a b k : Nat} (h : natEq0 a b = k + 1) : a ≠ b := fun heq => by
  unfold natEq0 at h; rw [heq, natBeq_refl b] at h; exact Nat.noConfusion h

theorem natAddRightCancel : (c a b : Nat) → a + c = b + c → a = b
  | 0 => fun _ _ h => h
  | c + 1 => fun a b h => natAddRightCancel c a b (Nat.succ.inj h)

theorem natMulAdd (k a : Nat) : (b : Nat) → k * (a + b) = k * a + k * b
  | 0 => rfl
  | b + 1 => (congrArg (fun t => t + k) (natMulAdd k a b)).trans (Nat.add_assoc (k * a) (k * b) k)

theorem add4Swap (a b c d : Nat) : (a + b) + (c + d) = (a + d) + (c + b) :=
  (Nat.add_assoc a b (c + d)).trans
    ((congrArg (Nat.add a)
      (((Nat.add_assoc b c d).symm.trans (Nat.add_comm (b + c) d)).trans
        (congrArg (Nat.add d) (Nat.add_comm b c)))).trans
      (Nat.add_assoc a d (c + b)).symm)

theorem add4Inner (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  (congrArg (Nat.add (a + b)) (Nat.add_comm c d)).trans
    ((add4Swap a b d c).trans (congrArg (Nat.add (a + c)) (Nat.add_comm d b)))

theorem natAddMul (a b : Nat) : (c : Nat) → (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => (congrArg (fun t => t + (a + b)) (natAddMul a b c)).trans (add4Inner (a * c) (b * c) a b)

def W64 : Nat := 18446744073709551616

theorem u64_add_bound {a b : UInt64} {ma mb : Nat}
    (ha : a.toNat ≤ ma) (hb : b.toNat ≤ mb) (hlt : ma + mb < W64) :
    (a + b).toNat = a.toNat + b.toNat ∧ (a + b).toNat ≤ ma + mb :=
  have heq : (a + b).toNat = a.toNat + b.toNat :=
    modSmall (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) hlt)
  ⟨heq, by rw [heq]; exact Nat.add_le_add ha hb⟩

def Mem {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ Mem x ys

def listLen {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => listLen xs + 1

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then listAll p xs else false

theorem listAll_mem {α : Type} {p : α → Bool} :
    (xs : List α) → listAll p xs = true → ∀ x, Mem x xs → p x = true
  | [] => fun _ _ hm => False.elim hm
  | y :: ys => fun hall x hm =>
    have ⟨hpy, htail⟩ := andBool_true hall
    match hm with
    | Or.inl hxy => by rw [hxy]; exact hpy
    | Or.inr hmem => listAll_mem ys htail x hmem

def listAllN {α : Type} (p : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => match p x with | 0 => listAllN p xs | _ => 1

theorem listAllN_mem {α : Type} {p : α → Nat} :
    (xs : List α) → listAllN p xs = 0 → ∀ x, Mem x xs → p x = 0
  | [], _, _, hm => False.elim hm
  | y :: ys, hall, x, hm => by
    unfold listAllN at hall
    cases hpy : p y with
    | succ _ => rw [hpy] at hall; exact False.elim (Nat.noConfusion hall)
    | zero =>
      rw [hpy] at hall
      cases hm with
      | inl hxy => rw [hxy]; exact hpy
      | inr hmem => exact listAllN_mem ys hall x hmem

theorem listAll_of_listAllN {α : Type} {p : α → Bool} {q : α → Nat}
    (h : ∀ x, q x = 0 → p x = true) :
    (xs : List α) → listAllN q xs = 0 → listAll p xs = true
  | [], _ => rfl
  | y :: ys, hall => by
    unfold listAllN at hall; unfold listAll
    cases hqy : q y with
    | succ _ => rw [hqy] at hall; exact False.elim (Nat.noConfusion hall)
    | zero =>
      rw [hqy] at hall
      rw [h y hqy]
      exact listAll_of_listAllN h ys hall

def listMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: listMap f xs

theorem mem_map_iff {α β : Type} (f : α → β) :
    (xs : List α) → (y : β) → (Mem y (listMap f xs) → ∃ x, Mem x xs ∧ y = f x)
  | [] => fun _ hm => False.elim hm
  | x :: xs => fun y hm =>
    match hm with
    | Or.inl hy => ⟨x, Or.inl rfl, hy⟩
    | Or.inr htail => let ⟨x', hm', heq⟩ := mem_map_iff f xs y htail; ⟨x', Or.inr hm', heq⟩

def PairwiseRel {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | x :: xs => (∀ y, Mem y xs → R x y) ∧ PairwiseRel R xs

def listPairwiseN {α : Type} (p : α → α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => match listAllN (p x) xs with | 0 => listPairwiseN p xs | _ => 1

theorem listPairwiseN_sound {α : Type} {p : α → α → Nat} {R : α → α → Prop}
    (hp : ∀ a b, p a b = 0 → R a b) :
    (xs : List α) → listPairwiseN p xs = 0 → PairwiseRel R xs
  | [], _ => True.intro
  | y :: ys, h => by
    unfold listPairwiseN at h
    cases ha : listAllN (p y) ys with
    | succ _ => rw [ha] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [ha] at h
      exact ⟨fun z hz => hp y z (listAllN_mem ys ha z hz), listPairwiseN_sound hp ys h⟩

/-! ## 2. Pillar M1: Type-Polymorphic Star-Ring Correlation & Unbiased Clique-Exclusion Law -/

structure StarRingOps (R : Type) where
  zero : R
  add  : R → R → R
  mul  : R → R → R
  star : R → R
  eqv  : R → R → Prop

def normSqElem {R : Type} (ops : StarRingOps R) (x : R) : R := ops.mul (ops.star x) x
def corrStepGen {R : Type} (ops : StarRingOps R) (acc u w : R) : R := ops.add acc (ops.mul (ops.star u) w)

def corrRunGen {R : Type} (ops : StarRingOps R) (u w : Nat → R) : Nat → R
  | 0 => ops.zero
  | t + 1 => corrStepGen ops (corrRunGen ops u w t) (u t) (w t)

structure Vec6 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R

def vecAt {R : Type} (z : Vec6 R) : Nat → R
  | 0 => z.x0
  | n1 + 1 => match n1 with
    | 0 => z.x1
    | n2 + 1 => match n2 with
      | 0 => z.x2
      | n3 + 1 => match n3 with
        | 0 => z.x3
        | n4 + 1 => match n4 with
          | 0 => z.x4
          | _ + 1 => z.x5

def VecEqv {R : Type} (ops : StarRingOps R) (u w : Vec6 R) : Prop :=
  ops.eqv u.x0 w.x0 ∧ ops.eqv u.x1 w.x1 ∧ ops.eqv u.x2 w.x2 ∧
  ops.eqv u.x3 w.x3 ∧ ops.eqv u.x4 w.x4 ∧ ops.eqv u.x5 w.x5

def inner6 {R : Type} (ops : StarRingOps R) (u w : Vec6 R) : R :=
  corrRunGen ops (vecAt u) (vecAt w) 6

def scaleVec6 {R : Type} (ops : StarRingOps R) (s : R) (u : Vec6 R) : Vec6 R :=
  ⟨ops.mul s u.x0, ops.mul s u.x1, ops.mul s u.x2, ops.mul s u.x3, ops.mul s u.x4, ops.mul s u.x5⟩

/-- Columns c0..c5 of a 6x6 matrix over R. -/
structure Mat6 (R : Type) where
  c0 : Vec6 R
  c1 : Vec6 R
  c2 : Vec6 R
  c3 : Vec6 R
  c4 : Vec6 R
  c5 : Vec6 R

def HasFlatCoords {R : Type} (ops : StarRingOps R) (entrySq : R) (z : Vec6 R) : Prop :=
  ops.eqv (normSqElem ops z.x0) entrySq ∧ ops.eqv (normSqElem ops z.x1) entrySq ∧
  ops.eqv (normSqElem ops z.x2) entrySq ∧ ops.eqv (normSqElem ops z.x3) entrySq ∧
  ops.eqv (normSqElem ops z.x4) entrySq ∧ ops.eqv (normSqElem ops z.x5) entrySq

def IsUnbiasedToPair {R : Type} (ops : StarRingOps R) (H : Mat6 R)
    (entrySq hadSq : R) (z : Vec6 R) : Prop :=
  HasFlatCoords ops entrySq z ∧
  ops.eqv (normSqElem ops (inner6 ops H.c0 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c1 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c2 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c3 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c4 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c5 z)) hadSq

def IsOrthogonalPair {R : Type} (ops : StarRingOps R) (u w : Vec6 R) : Prop :=
  ops.eqv (inner6 ops u w) ops.zero

def IsScaledUnitaryCols {R : Type} (ops : StarRingOps R) (H : Mat6 R) (diagSq : R) : Prop :=
  ops.eqv (inner6 ops H.c0 H.c0) diagSq ∧ ops.eqv (inner6 ops H.c1 H.c1) diagSq ∧
  ops.eqv (inner6 ops H.c2 H.c2) diagSq ∧ ops.eqv (inner6 ops H.c3 H.c3) diagSq ∧
  ops.eqv (inner6 ops H.c4 H.c4) diagSq ∧ ops.eqv (inner6 ops H.c5 H.c5) diagSq ∧
  IsOrthogonalPair ops H.c0 H.c1 ∧ IsOrthogonalPair ops H.c0 H.c2 ∧
  IsOrthogonalPair ops H.c0 H.c3 ∧ IsOrthogonalPair ops H.c0 H.c4 ∧
  IsOrthogonalPair ops H.c0 H.c5 ∧ IsOrthogonalPair ops H.c1 H.c2 ∧
  IsOrthogonalPair ops H.c1 H.c3 ∧ IsOrthogonalPair ops H.c1 H.c4 ∧
  IsOrthogonalPair ops H.c1 H.c5 ∧ IsOrthogonalPair ops H.c2 H.c3 ∧
  IsOrthogonalPair ops H.c2 H.c4 ∧ IsOrthogonalPair ops H.c2 H.c5 ∧
  IsOrthogonalPair ops H.c3 H.c4 ∧ IsOrthogonalPair ops H.c3 H.c5 ∧
  IsOrthogonalPair ops H.c4 H.c5

/-- Certified 3-MUB triplet {I_6, H, K} over R with scales (entrySq, diagSq, hadSq). -/
def IsCertifiedThreeMubSystem {R : Type} (ops : StarRingOps R)
    (H K : Mat6 R) (entrySq diagSq hadSq : R) : Prop :=
  HasFlatCoords ops entrySq H.c0 ∧ HasFlatCoords ops entrySq H.c1 ∧
  HasFlatCoords ops entrySq H.c2 ∧ HasFlatCoords ops entrySq H.c3 ∧
  HasFlatCoords ops entrySq H.c4 ∧ HasFlatCoords ops entrySq H.c5 ∧
  IsScaledUnitaryCols ops H diagSq ∧ IsScaledUnitaryCols ops K diagSq ∧
  IsUnbiasedToPair ops H entrySq hadSq K.c0 ∧ IsUnbiasedToPair ops H entrySq hadSq K.c1 ∧
  IsUnbiasedToPair ops H entrySq hadSq K.c2 ∧ IsUnbiasedToPair ops H entrySq hadSq K.c3 ∧
  IsUnbiasedToPair ops H entrySq hadSq K.c4 ∧ IsUnbiasedToPair ops H entrySq hadSq K.c5

def InVarietyUpToEqv {R : Type} (ops : StarRingOps R) (variety : List (Vec6 R)) (z : Vec6 R) : Prop :=
  ∃ v, Mem v variety ∧ VecEqv ops z v

def InVarietyUpToUnitPhase {R : Type} (ops : StarRingOps R) (one : R)
    (variety : List (Vec6 R)) (z : Vec6 R) : Prop :=
  ∃ s v, ops.eqv (normSqElem ops s) one ∧ Mem v variety ∧ VecEqv ops z (scaleVec6 ops s v)

def IsThirdMubOnVariety {R : Type} (ops : StarRingOps R)
    (variety : List (Vec6 R)) (diagSq : R) (K : Mat6 R) : Prop :=
  InVarietyUpToEqv ops variety K.c0 ∧ InVarietyUpToEqv ops variety K.c1 ∧
  InVarietyUpToEqv ops variety K.c2 ∧ InVarietyUpToEqv ops variety K.c3 ∧
  InVarietyUpToEqv ops variety K.c4 ∧ InVarietyUpToEqv ops variety K.c5 ∧
  IsScaledUnitaryCols ops K diagSq

/-- M1 Master Clique-Exclusion Theorem over any StarRingOps R. -/
theorem m1_no_orthogonal_pair_up_to_eqv {R : Type} (ops : StarRingOps R)
    (eqv_trans : ∀ {a b c : R}, ops.eqv a b → ops.eqv b c → ops.eqv a c)
    (eqv_symm : ∀ {a b : R}, ops.eqv a b → ops.eqv b a)
    (inner_congr : ∀ {u1 u2 w1 w2 : Vec6 R},
      VecEqv ops u1 u2 → VecEqv ops w1 w2 → ops.eqv (inner6 ops u1 w1) (inner6 ops u2 w2))
    {variety : List (Vec6 R)}
    (hno : ∀ u, Mem u variety → ∀ w, Mem w variety → ¬ IsOrthogonalPair ops u w)
    {z0 z1 : Vec6 R}
    (hz0 : InVarietyUpToEqv ops variety z0) (hz1 : InVarietyUpToEqv ops variety z1) :
    ¬ IsOrthogonalPair ops z0 z1 := fun horth =>
  let ⟨v0, hm0, he0⟩ := hz0; let ⟨v1, hm1, he1⟩ := hz1
  hno v0 hm0 v1 hm1 (eqv_trans (eqv_symm (inner_congr he0 he1)) horth)

theorem m1_no_third_mub_on_variety {R : Type} (ops : StarRingOps R)
    (eqv_trans : ∀ {a b c : R}, ops.eqv a b → ops.eqv b c → ops.eqv a c)
    (eqv_symm : ∀ {a b : R}, ops.eqv a b → ops.eqv b a)
    (inner_congr : ∀ {u1 u2 w1 w2 : Vec6 R},
      VecEqv ops u1 u2 → VecEqv ops w1 w2 → ops.eqv (inner6 ops u1 w1) (inner6 ops u2 w2))
    {variety : List (Vec6 R)}
    (hno : ∀ u, Mem u variety → ∀ w, Mem w variety → ¬ IsOrthogonalPair ops u w)
    (diagSq : R) (K : Mat6 R) :
    ¬ IsThirdMubOnVariety ops variety diagSq K := fun hK =>
  m1_no_orthogonal_pair_up_to_eqv ops eqv_trans eqv_symm inner_congr hno
    hK.1 hK.2.1 hK.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- M1 Projective Unit-Phase Scaling Invariance over any StarRingOps R. -/
theorem m1_no_orthogonal_pair_up_to_unit_phase {R : Type} (ops : StarRingOps R) (one : R)
    (eqv_trans : ∀ {a b c : R}, ops.eqv a b → ops.eqv b c → ops.eqv a c)
    (eqv_symm : ∀ {a b : R}, ops.eqv a b → ops.eqv b a)
    (inner_congr : ∀ {u1 u2 w1 w2 : Vec6 R},
      VecEqv ops u1 u2 → VecEqv ops w1 w2 → ops.eqv (inner6 ops u1 w1) (inner6 ops u2 w2))
    (phase_cancel : ∀ {s0 s1 : R} {u w : Vec6 R},
      ops.eqv (normSqElem ops s0) one → ops.eqv (normSqElem ops s1) one →
      ops.eqv (inner6 ops (scaleVec6 ops s0 u) (scaleVec6 ops s1 w)) ops.zero →
      ops.eqv (inner6 ops u w) ops.zero)
    {variety : List (Vec6 R)}
    (hno : ∀ u, Mem u variety → ∀ w, Mem w variety → ¬ IsOrthogonalPair ops u w)
    {z0 z1 : Vec6 R}
    (hz0 : InVarietyUpToUnitPhase ops one variety z0)
    (hz1 : InVarietyUpToUnitPhase ops one variety z1) :
    ¬ IsOrthogonalPair ops z0 z1 := fun horth =>
  let ⟨_, v0, hs0, hm0, he0⟩ := hz0; let ⟨_, v1, hs1, hm1, he1⟩ := hz1
  hno v0 hm0 v1 hm1 (phase_cancel hs0 hs1 (eqv_trans (eqv_symm (inner_congr he0 he1)) horth))

/-! ### Kronecker 4-Lane Base-65536 Packing Algebra -/

def KBase : Nat := 65536
def packBias4 (la lb lc ld : Nat) : Nat := la + KBase * (lb + KBase * (lc + KBase * ld))

theorem linComb_add (M x1 q1 x2 q2 : Nat) :
    (x1 + M * q1) + (x2 + M * q2) = (x1 + x2) + M * (q1 + q2) :=
  (add4Inner x1 (M * q1) x2 (M * q2)).trans
    (congrArg (Nat.add (x1 + x2)) (natMulAdd M q1 q2).symm)

theorem packBias4_add (a1 b1 c1 d1 a2 b2 c2 d2 : Nat) :
    packBias4 a1 b1 c1 d1 + packBias4 a2 b2 c2 d2 =
    packBias4 (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) := by
  unfold packBias4
  rw [linComb_add KBase a1 _ a2 _, linComb_add KBase b1 _ b2 _, linComb_add KBase c1 _ c2 _]

/-! ## 3. Zero-Axiom Signed Arithmetic `DiffNat` and Exact Ring Z[omega, v] -/

structure DiffNat where
  pos : Nat
  neg : Nat

def diffEq (x y : DiffNat) : Prop := x.pos + y.neg = y.pos + x.neg

def diffEqN : DiffNat → DiffNat → Nat
  | ⟨ap, an⟩, ⟨bp, bn⟩ => natEq0 (ap + bn) (bp + an)

theorem diffEqN_sound : {x y : DiffNat} → diffEqN x y = 0 → diffEq x y
  | ⟨_, _⟩, ⟨_, _⟩, h => natEq0_sound h

theorem diffEqN_ne : {x y : DiffNat} → {k : Nat} → diffEqN x y = k + 1 → ¬ diffEq x y
  | ⟨_, _⟩, ⟨_, _⟩, _, h => natEq0_ne h

theorem diffEq_trans {x y z : DiffNat} (hxy : diffEq x y) (hyz : diffEq y z) : diffEq x z :=
  have h1 := add4Swap x.pos z.neg y.pos y.neg
  have h2 := (congrArg (fun t => t + (y.pos + z.neg)) hxy).trans (congrArg (Nat.add (y.pos + x.neg)) hyz)
  have h3 := (add4Swap y.pos x.neg z.pos y.neg).trans (Nat.add_comm (y.pos + y.neg) (z.pos + x.neg))
  natAddRightCancel (y.pos + y.neg) (x.pos + z.neg) (z.pos + x.neg) (h1.trans (h2.trans h3))

def dZero : DiffNat := ⟨0, 0⟩
def dPos (n : Nat) : DiffNat := ⟨n, 0⟩
def dNegLit (n : Nat) : DiffNat := ⟨0, n⟩
def dAdd (x y : DiffNat) : DiffNat := ⟨x.pos + y.pos, x.neg + y.neg⟩
def dNeg (x : DiffNat) : DiffNat := ⟨x.neg, x.pos⟩
def dSub (x y : DiffNat) : DiffNat := ⟨x.pos + y.neg, x.neg + y.pos⟩
def dScale (k : Nat) (x : DiffNat) : DiffNat := ⟨k * x.pos, k * x.neg⟩
def dMul (x y : DiffNat) : DiffNat :=
  ⟨x.pos * y.pos + x.neg * y.neg, x.pos * y.neg + x.neg * y.pos⟩

def dAddP : DiffNat → DiffNat → DiffNat
  | ⟨ap, an⟩, ⟨bp, bn⟩ => ⟨ap + bp, an + bn⟩
def dNegP : DiffNat → DiffNat
  | ⟨ap, an⟩ => ⟨an, ap⟩
def dSubP : DiffNat → DiffNat → DiffNat
  | ⟨ap, an⟩, ⟨bp, bn⟩ => ⟨ap + bn, an + bp⟩
def dScaleP (k : Nat) : DiffNat → DiffNat
  | ⟨ap, an⟩ => ⟨k * ap, k * an⟩
def dMulP : DiffNat → DiffNat → DiffNat
  | ⟨ap, an⟩, ⟨bp, bn⟩ => ⟨ap * bp + an * bn, ap * bn + an * bp⟩

theorem dAddP_eq : (x y : DiffNat) → dAddP x y = dAdd x y | ⟨_, _⟩, ⟨_, _⟩ => rfl
theorem dNegP_eq : (x : DiffNat) → dNegP x = dNeg x | ⟨_, _⟩ => rfl
theorem dSubP_eq : (x y : DiffNat) → dSubP x y = dSub x y | ⟨_, _⟩, ⟨_, _⟩ => rfl
theorem dScaleP_eq (k : Nat) : (x : DiffNat) → dScaleP k x = dScale k x | ⟨_, _⟩ => rfl
theorem dMulP_eq : (x y : DiffNat) → dMulP x y = dMul x y | ⟨_, _⟩, ⟨_, _⟩ => rfl

theorem dAdd_congr {x1 x2 y1 y2 : DiffNat} (hx : diffEq x1 x2) (hy : diffEq y1 y2) :
    diffEq (dAdd x1 y1) (dAdd x2 y2) :=
  (add4Inner x1.pos y1.pos x2.neg y2.neg).trans
    (((congrArg (fun t => t + (y1.pos + y2.neg)) hx).trans
      (congrArg (Nat.add (x2.pos + x1.neg)) hy)).trans
      (add4Inner x2.pos y2.pos x1.neg y1.neg).symm)

theorem dNeg_congr {x1 x2 : DiffNat} (hx : diffEq x1 x2) : diffEq (dNeg x1) (dNeg x2) :=
  (Nat.add_comm x1.neg x2.pos).trans (hx.symm.trans (Nat.add_comm x1.pos x2.neg))

theorem dSub_congr {x1 x2 y1 y2 : DiffNat} (hx : diffEq x1 x2) (hy : diffEq y1 y2) :
    diffEq (dSub x1 y1) (dSub x2 y2) := dAdd_congr hx (dNeg_congr hy)

theorem dScale_congr (k : Nat) {x1 x2 : DiffNat} (hx : diffEq x1 x2) :
    diffEq (dScale k x1) (dScale k x2) :=
  (natMulAdd k x1.pos x2.neg).symm.trans ((congrArg (Nat.mul k) hx).trans (natMulAdd k x2.pos x1.neg))

theorem dMul_comm (x y : DiffNat) : dMul x y = dMul y x := by
  unfold dMul
  rw [Nat.mul_comm x.pos y.pos, Nat.mul_comm x.neg y.neg,
      Nat.mul_comm x.pos y.neg, Nat.mul_comm x.neg y.pos,
      Nat.add_comm (y.neg * x.pos) (y.pos * x.neg)]

theorem dMul_congr_left (y : DiffNat) {x1 x2 : DiffNat} (hx : diffEq x1 x2) :
    diffEq (dMul x1 y) (dMul x2 y) :=
  have h1 := add4Swap (x1.pos * y.pos) (x1.neg * y.neg) (x2.pos * y.neg) (x2.neg * y.pos)
  have h2 := (congrArg (fun t => t + (x2.pos * y.neg + x1.neg * y.neg)) (natAddMul x1.pos x2.neg y.pos).symm).trans
    (congrArg (Nat.add ((x1.pos + x2.neg) * y.pos)) (natAddMul x2.pos x1.neg y.neg).symm)
  have h3 := (congrArg (fun t => t * y.pos + (x2.pos + x1.neg) * y.neg) hx).trans
    (congrArg (fun t => (x2.pos + x1.neg) * y.pos + t * y.neg) hx.symm)
  have h4 := (congrArg (fun t => t + (x1.pos + x2.neg) * y.neg) (natAddMul x2.pos x1.neg y.pos)).trans
    (congrArg (Nat.add (x2.pos * y.pos + x1.neg * y.pos)) (natAddMul x1.pos x2.neg y.neg))
  have h5 := add4Swap (x2.pos * y.pos) (x1.neg * y.pos) (x1.pos * y.neg) (x2.neg * y.neg)
  h1.trans (h2.trans (h3.trans (h4.trans h5)))

theorem dMul_congr_right (x : DiffNat) {y1 y2 : DiffNat} (hy : diffEq y1 y2) :
    diffEq (dMul x y1) (dMul x y2) := by
  rw [dMul_comm x y1, dMul_comm x y2]; exact dMul_congr_left x hy

theorem dMul_congr {x1 x2 y1 y2 : DiffNat} (hx : diffEq x1 x2) (hy : diffEq y1 y2) :
    diffEq (dMul x1 y1) (dMul x2 y2) :=
  diffEq_trans (dMul_congr_left y1 hx) (dMul_congr_right x2 hy)

/-- Exact integer ring O = Z[omega, v] / (omega^2 + omega + 1, v^2 - 2*v + 16),
    where v = 1 + i*sqrt(15). Element is a + b*omega + c*v + d*omega*v. -/
structure ZOmegaV where
  a : DiffNat
  b : DiffNat
  c : DiffNat
  d : DiffNat

def zovEq (x y : ZOmegaV) : Prop :=
  diffEq x.a y.a ∧ diffEq x.b y.b ∧ diffEq x.c y.c ∧ diffEq x.d y.d

def zovEqN : ZOmegaV → ZOmegaV → Nat
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ =>
    match diffEqN a1 a2 with
    | 0 => match diffEqN b1 b2 with
      | 0 => match diffEqN c1 c2 with
        | 0 => diffEqN d1 d2
        | _ => 1
      | _ => 1
    | _ => 1

theorem zovEqN_sound : {x y : ZOmegaV} → zovEqN x y = 0 → zovEq x y
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, h => by
    unfold zovEqN at h; dsimp only at h
    cases ha : diffEqN a1 a2 with
    | succ _ => rw [ha] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [ha] at h
      cases hb : diffEqN b1 b2 with
      | succ _ => rw [hb] at h; exact False.elim (Nat.noConfusion h)
      | zero =>
        rw [hb] at h
        cases hc : diffEqN c1 c2 with
        | succ _ => rw [hc] at h; exact False.elim (Nat.noConfusion h)
        | zero =>
          rw [hc] at h
          exact ⟨diffEqN_sound ha, diffEqN_sound hb, diffEqN_sound hc, diffEqN_sound h⟩

theorem zovEqN_ne : {x y : ZOmegaV} → {k : Nat} → zovEqN x y = k + 1 → ¬ zovEq x y
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, _, h, heq => by
    unfold zovEqN at h; dsimp only at h
    cases ha : diffEqN a1 a2 with
    | succ _ => exact diffEqN_ne ha heq.1
    | zero =>
      rw [ha] at h
      cases hb : diffEqN b1 b2 with
      | succ _ => exact diffEqN_ne hb heq.2.1
      | zero =>
        rw [hb] at h
        cases hc : diffEqN c1 c2 with
        | succ _ => exact diffEqN_ne hc heq.2.2.1
        | zero =>
          rw [hc] at h
          exact diffEqN_ne h heq.2.2.2

theorem zovEq_refl (x : ZOmegaV) : zovEq x x := ⟨rfl, rfl, rfl, rfl⟩
theorem zovEq_symm {x y : ZOmegaV} (h : zovEq x y) : zovEq y x := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem zovEq_trans {x y z : ZOmegaV} (h1 : zovEq x y) (h2 : zovEq y z) : zovEq x z :=
  ⟨diffEq_trans h1.1 h2.1, diffEq_trans h1.2.1 h2.2.1,
   diffEq_trans h1.2.2.1 h2.2.2.1, diffEq_trans h1.2.2.2 h2.2.2.2⟩

def zovZero : ZOmegaV := ⟨dZero, dZero, dZero, dZero⟩
def zovNat (n : Nat) : ZOmegaV := ⟨dPos n, dZero, dZero, dZero⟩
def zovAdd (x y : ZOmegaV) : ZOmegaV := ⟨dAdd x.a y.a, dAdd x.b y.b, dAdd x.c y.c, dAdd x.d y.d⟩
def zovDScale (s : DiffNat) (x : ZOmegaV) : ZOmegaV := ⟨dMul s x.a, dMul s x.b, dMul s x.c, dMul s x.d⟩
def zovMulW (x : ZOmegaV) : ZOmegaV := ⟨dNeg x.b, dSub x.a x.b, dNeg x.d, dSub x.c x.d⟩
def zovMulV (x : ZOmegaV) : ZOmegaV :=
  ⟨dNeg (dScale 16 x.c), dNeg (dScale 16 x.d), dAdd x.a (dScale 2 x.c), dAdd x.b (dScale 2 x.d)⟩
def zovMul (x y : ZOmegaV) : ZOmegaV :=
  zovAdd
    (zovAdd (zovDScale y.a x) (zovDScale y.b (zovMulW x)))
    (zovAdd (zovDScale y.c (zovMulV x)) (zovDScale y.d (zovMulW (zovMulV x))))
def zovConj (x : ZOmegaV) : ZOmegaV :=
  ⟨dSub (dAdd (dSub x.a x.b) (dScale 2 x.c)) (dScale 2 x.d),
   dNeg (dAdd x.b (dScale 2 x.d)), dSub x.d x.c, x.d⟩
def zovOps : StarRingOps ZOmegaV := ⟨zovZero, zovAdd, zovMul, zovConj, zovEq⟩

def zovAddP : ZOmegaV → ZOmegaV → ZOmegaV
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => ⟨dAddP a1 a2, dAddP b1 b2, dAddP c1 c2, dAddP d1 d2⟩
def zovDScaleP (s : DiffNat) : ZOmegaV → ZOmegaV
  | ⟨a, b, c, d⟩ => ⟨dMulP s a, dMulP s b, dMulP s c, dMulP s d⟩
def zovMulWP : ZOmegaV → ZOmegaV
  | ⟨a, b, c, d⟩ => ⟨dNegP b, dSubP a b, dNegP d, dSubP c d⟩
def zovMulVP : ZOmegaV → ZOmegaV
  | ⟨a, b, c, d⟩ => ⟨dNegP (dScaleP 16 c), dNegP (dScaleP 16 d), dAddP a (dScaleP 2 c), dAddP b (dScaleP 2 d)⟩
def zovMulP : ZOmegaV → ZOmegaV → ZOmegaV
  | x, ⟨ya, yb, yc, yd⟩ =>
    zovAddP
      (zovAddP (zovDScaleP ya x) (zovDScaleP yb (zovMulWP x)))
      (zovAddP (zovDScaleP yc (zovMulVP x)) (zovDScaleP yd (zovMulWP (zovMulVP x))))
def zovConjP : ZOmegaV → ZOmegaV
  | ⟨a, b, c, d⟩ =>
    ⟨dSubP (dAddP (dSubP a b) (dScaleP 2 c)) (dScaleP 2 d),
     dNegP (dAddP b (dScaleP 2 d)), dSubP d c, d⟩

theorem zovAddP_eq : (x y : ZOmegaV) → zovAddP x y = zovAdd x y
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩ => by unfold zovAddP zovAdd; dsimp only; rw [dAddP_eq, dAddP_eq, dAddP_eq, dAddP_eq]
theorem zovDScaleP_eq (s : DiffNat) : (x : ZOmegaV) → zovDScaleP s x = zovDScale s x
  | ⟨_, _, _, _⟩ => by unfold zovDScaleP zovDScale; dsimp only; rw [dMulP_eq, dMulP_eq, dMulP_eq, dMulP_eq]
theorem zovMulWP_eq : (x : ZOmegaV) → zovMulWP x = zovMulW x
  | ⟨_, _, _, _⟩ => by unfold zovMulWP zovMulW; dsimp only; rw [dNegP_eq, dSubP_eq, dNegP_eq, dSubP_eq]
theorem zovMulVP_eq : (x : ZOmegaV) → zovMulVP x = zovMulV x
  | ⟨_, _, _, _⟩ => by
    unfold zovMulVP zovMulV; dsimp only
    rw [dNegP_eq, dNegP_eq, dScaleP_eq, dScaleP_eq, dAddP_eq, dAddP_eq, dScaleP_eq, dScaleP_eq]
theorem zovMulP_eq (x : ZOmegaV) : (y : ZOmegaV) → zovMulP x y = zovMul x y
  | ⟨_, _, _, _⟩ => by
    unfold zovMulP zovMul; dsimp only
    rw [zovAddP_eq, zovAddP_eq, zovAddP_eq,
        zovDScaleP_eq, zovDScaleP_eq, zovDScaleP_eq, zovDScaleP_eq,
        zovMulWP_eq, zovMulWP_eq, zovMulVP_eq]
theorem zovConjP_eq : (x : ZOmegaV) → zovConjP x = zovConj x
  | ⟨_, _, _, _⟩ => by
    unfold zovConjP zovConj; dsimp only
    rw [dSubP_eq, dSubP_eq, dSubP_eq, dAddP_eq, dAddP_eq, dScaleP_eq, dScaleP_eq, dNegP_eq]

theorem zovAdd_congr {x1 x2 y1 y2 : ZOmegaV} (hx : zovEq x1 x2) (hy : zovEq y1 y2) :
    zovEq (zovAdd x1 y1) (zovAdd x2 y2) :=
  ⟨dAdd_congr hx.1 hy.1, dAdd_congr hx.2.1 hy.2.1, dAdd_congr hx.2.2.1 hy.2.2.1, dAdd_congr hx.2.2.2 hy.2.2.2⟩

theorem zovDScale_congr {s1 s2 : DiffNat} {x1 x2 : ZOmegaV} (hs : diffEq s1 s2) (hx : zovEq x1 x2) :
    zovEq (zovDScale s1 x1) (zovDScale s2 x2) :=
  ⟨dMul_congr hs hx.1, dMul_congr hs hx.2.1, dMul_congr hs hx.2.2.1, dMul_congr hs hx.2.2.2⟩

theorem zovMulW_congr {x1 x2 : ZOmegaV} (hx : zovEq x1 x2) : zovEq (zovMulW x1) (zovMulW x2) :=
  ⟨dNeg_congr hx.2.1, dSub_congr hx.1 hx.2.1, dNeg_congr hx.2.2.2, dSub_congr hx.2.2.1 hx.2.2.2⟩

theorem zovMulV_congr {x1 x2 : ZOmegaV} (hx : zovEq x1 x2) : zovEq (zovMulV x1) (zovMulV x2) :=
  ⟨dNeg_congr (dScale_congr 16 hx.2.2.1), dNeg_congr (dScale_congr 16 hx.2.2.2),
   dAdd_congr hx.1 (dScale_congr 2 hx.2.2.1), dAdd_congr hx.2.1 (dScale_congr 2 hx.2.2.2)⟩

theorem zovMul_congr {x1 x2 y1 y2 : ZOmegaV} (hx : zovEq x1 x2) (hy : zovEq y1 y2) :
    zovEq (zovMul x1 y1) (zovMul x2 y2) :=
  zovAdd_congr
    (zovAdd_congr (zovDScale_congr hy.1 hx) (zovDScale_congr hy.2.1 (zovMulW_congr hx)))
    (zovAdd_congr (zovDScale_congr hy.2.2.1 (zovMulV_congr hx))
                  (zovDScale_congr hy.2.2.2 (zovMulW_congr (zovMulV_congr hx))))

theorem zovConj_congr {x1 x2 : ZOmegaV} (hx : zovEq x1 x2) : zovEq (zovConj x1) (zovConj x2) :=
  ⟨dSub_congr (dAdd_congr (dSub_congr hx.1 hx.2.1) (dScale_congr 2 hx.2.2.1)) (dScale_congr 2 hx.2.2.2),
   dNeg_congr (dAdd_congr hx.2.1 (dScale_congr 2 hx.2.2.2)), dSub_congr hx.2.2.2 hx.2.2.1, hx.2.2.2⟩

theorem inner6_zov_congr {u1 u2 w1 w2 : Vec6 ZOmegaV}
    (hu : VecEqv zovOps u1 u2) (hw : VecEqv zovOps w1 w2) :
    zovEq (inner6 zovOps u1 w1) (inner6 zovOps u2 w2) :=
  zovAdd_congr (zovAdd_congr (zovAdd_congr (zovAdd_congr (zovAdd_congr
    (zovAdd_congr (zovEq_refl zovZero) (zovMul_congr (zovConj_congr hu.1) hw.1))
    (zovMul_congr (zovConj_congr hu.2.1) hw.2.1))
    (zovMul_congr (zovConj_congr hu.2.2.1) hw.2.2.1))
    (zovMul_congr (zovConj_congr hu.2.2.2.1) hw.2.2.2.1))
    (zovMul_congr (zovConj_congr hu.2.2.2.2.1) hw.2.2.2.2.1))
    (zovMul_congr (zovConj_congr hu.2.2.2.2.2) hw.2.2.2.2.2)

/-! ## 4. Pillar M2: Dimension-6 Positive 3-MUB Witness {I_6, F_2 ⊗ F_3, M_2 ⊗ M_3} over Z[omega, i] -/

structure ZOmegaI where
  a : DiffNat
  b : DiffNat
  c : DiffNat
  d : DiffNat

def zoiEq (x y : ZOmegaI) : Prop :=
  diffEq x.a y.a ∧ diffEq x.b y.b ∧ diffEq x.c y.c ∧ diffEq x.d y.d

def zoiEqN : ZOmegaI → ZOmegaI → Nat
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ =>
    match diffEqN a1 a2 with
    | 0 => match diffEqN b1 b2 with
      | 0 => match diffEqN c1 c2 with
        | 0 => diffEqN d1 d2
        | _ => 1
      | _ => 1
    | _ => 1

theorem zoiEqN_sound : {x y : ZOmegaI} → zoiEqN x y = 0 → zoiEq x y
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, h => by
    unfold zoiEqN at h; dsimp only at h
    cases ha : diffEqN a1 a2 with
    | succ _ => rw [ha] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [ha] at h
      cases hb : diffEqN b1 b2 with
      | succ _ => rw [hb] at h; exact False.elim (Nat.noConfusion h)
      | zero =>
        rw [hb] at h
        cases hc : diffEqN c1 c2 with
        | succ _ => rw [hc] at h; exact False.elim (Nat.noConfusion h)
        | zero =>
          rw [hc] at h
          exact ⟨diffEqN_sound ha, diffEqN_sound hb, diffEqN_sound hc, diffEqN_sound h⟩

def zoiZero : ZOmegaI := ⟨dZero, dZero, dZero, dZero⟩
def zoiNat (n : Nat) : ZOmegaI := ⟨dPos n, dZero, dZero, dZero⟩
def zoiAdd (x y : ZOmegaI) : ZOmegaI := ⟨dAdd x.a y.a, dAdd x.b y.b, dAdd x.c y.c, dAdd x.d y.d⟩
def zoiDScale (s : DiffNat) (x : ZOmegaI) : ZOmegaI := ⟨dMul s x.a, dMul s x.b, dMul s x.c, dMul s x.d⟩
def zoiMulW (x : ZOmegaI) : ZOmegaI := ⟨dNeg x.b, dSub x.a x.b, dNeg x.d, dSub x.c x.d⟩
def zoiMulI (x : ZOmegaI) : ZOmegaI := ⟨dNeg x.c, dNeg x.d, x.a, x.b⟩
def zoiMul (x y : ZOmegaI) : ZOmegaI :=
  zoiAdd
    (zoiAdd (zoiDScale y.a x) (zoiDScale y.b (zoiMulW x)))
    (zoiAdd (zoiDScale y.c (zoiMulI x)) (zoiDScale y.d (zoiMulW (zoiMulI x))))
def zoiConj (x : ZOmegaI) : ZOmegaI := ⟨dSub x.a x.b, dNeg x.b, dSub x.d x.c, x.d⟩
def zoiOps : StarRingOps ZOmegaI := ⟨zoiZero, zoiAdd, zoiMul, zoiConj, zoiEq⟩

def zoiOne  : ZOmegaI := ⟨dPos 1, dZero, dZero, dZero⟩
def zoiMOne : ZOmegaI := ⟨dNegLit 1, dZero, dZero, dZero⟩
def zoiW    : ZOmegaI := ⟨dZero, dPos 1, dZero, dZero⟩
def zoiMW   : ZOmegaI := ⟨dZero, dNegLit 1, dZero, dZero⟩
def zoiW2   : ZOmegaI := ⟨dNegLit 1, dNegLit 1, dZero, dZero⟩
def zoiMW2  : ZOmegaI := ⟨dPos 1, dPos 1, dZero, dZero⟩
def zoiI    : ZOmegaI := ⟨dZero, dZero, dPos 1, dZero⟩
def zoiMI   : ZOmegaI := ⟨dZero, dZero, dNegLit 1, dZero⟩
def zoiIW   : ZOmegaI := ⟨dZero, dZero, dZero, dPos 1⟩
def zoiMIW  : ZOmegaI := ⟨dZero, dZero, dZero, dNegLit 1⟩
def zoiIW2  : ZOmegaI := ⟨dZero, dZero, dNegLit 1, dNegLit 1⟩
def zoiMIW2 : ZOmegaI := ⟨dZero, dZero, dPos 1, dPos 1⟩

/-- H_FK = F_2 ⊗ F_3: Fourier-Kronecker 6x6 complex Hadamard matrix in dimension 6. -/
def fkHadamard6 : Mat6 ZOmegaI :=
  ⟨⟨zoiOne, zoiOne,  zoiOne,  zoiOne,  zoiOne,  zoiOne⟩,
   ⟨zoiOne, zoiW,    zoiW2,   zoiOne,  zoiW,    zoiW2⟩,
   ⟨zoiOne, zoiW2,   zoiW,    zoiOne,  zoiW2,   zoiW⟩,
   ⟨zoiOne, zoiOne,  zoiOne,  zoiMOne, zoiMOne, zoiMOne⟩,
   ⟨zoiOne, zoiW,    zoiW2,   zoiMOne, zoiMW,   zoiMW2⟩,
   ⟨zoiOne, zoiW2,   zoiW,    zoiMOne, zoiMW2,  zoiMW⟩⟩

/-- M_FK = M_2 ⊗ M_3: Explicit third mutually unbiased 6x6 basis in dimension 6. -/
def fkThirdBasis6 : Mat6 ZOmegaI :=
  ⟨⟨zoiOne, zoiW,   zoiW,   zoiI,  zoiIW,   zoiIW⟩,
   ⟨zoiOne, zoiW2,  zoiOne, zoiI,  zoiIW2,  zoiI⟩,
   ⟨zoiOne, zoiOne, zoiW2,  zoiI,  zoiI,    zoiIW2⟩,
   ⟨zoiOne, zoiW,   zoiW,   zoiMI, zoiMIW,  zoiMIW⟩,
   ⟨zoiOne, zoiW2,  zoiOne, zoiMI, zoiMIW2, zoiMI⟩,
   ⟨zoiOne, zoiOne, zoiW2,  zoiMI, zoiMI,   zoiMIW2⟩⟩

def checkFlatCoordsN {R : Type} (ops : StarRingOps R) (eqN : R → R → Nat)
    (entrySq : R) (z : Vec6 R) : Nat :=
  match eqN (normSqElem ops z.x0) entrySq with
  | 0 => match eqN (normSqElem ops z.x1) entrySq with
    | 0 => match eqN (normSqElem ops z.x2) entrySq with
      | 0 => match eqN (normSqElem ops z.x3) entrySq with
        | 0 => match eqN (normSqElem ops z.x4) entrySq with
          | 0 => eqN (normSqElem ops z.x5) entrySq
          | _ => 1
        | _ => 1
      | _ => 1
    | _ => 1
  | _ => 1

theorem checkFlatCoordsN_sound {R : Type} {ops : StarRingOps R} {eqN : R → R → Nat}
    (hs : ∀ a b, eqN a b = 0 → ops.eqv a b) {entrySq : R} {z : Vec6 R}
    (h : checkFlatCoordsN ops eqN entrySq z = 0) : HasFlatCoords ops entrySq z := by
  unfold checkFlatCoordsN at h
  cases h0 : eqN (normSqElem ops z.x0) entrySq with
  | succ _ => rw [h0] at h; exact False.elim (Nat.noConfusion h)
  | zero =>
    rw [h0] at h
    cases h1 : eqN (normSqElem ops z.x1) entrySq with
    | succ _ => rw [h1] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [h1] at h
      cases h2 : eqN (normSqElem ops z.x2) entrySq with
      | succ _ => rw [h2] at h; exact False.elim (Nat.noConfusion h)
      | zero =>
        rw [h2] at h
        cases h3 : eqN (normSqElem ops z.x3) entrySq with
        | succ _ => rw [h3] at h; exact False.elim (Nat.noConfusion h)
        | zero =>
          rw [h3] at h
          cases h4 : eqN (normSqElem ops z.x4) entrySq with
          | succ _ => rw [h4] at h; exact False.elim (Nat.noConfusion h)
          | zero =>
            rw [h4] at h
            exact ⟨hs _ _ h0, hs _ _ h1, hs _ _ h2, hs _ _ h3, hs _ _ h4, hs _ _ h⟩

def checkUnbiasedN {R : Type} (ops : StarRingOps R) (eqN : R → R → Nat)
    (H : Mat6 R) (entrySq hadSq : R) (z : Vec6 R) : Nat :=
  match checkFlatCoordsN ops eqN entrySq z with
  | 0 => match eqN (normSqElem ops (inner6 ops H.c0 z)) hadSq with
    | 0 => match eqN (normSqElem ops (inner6 ops H.c1 z)) hadSq with
      | 0 => match eqN (normSqElem ops (inner6 ops H.c2 z)) hadSq with
        | 0 => match eqN (normSqElem ops (inner6 ops H.c3 z)) hadSq with
          | 0 => match eqN (normSqElem ops (inner6 ops H.c4 z)) hadSq with
            | 0 => eqN (normSqElem ops (inner6 ops H.c5 z)) hadSq
            | _ => 1
          | _ => 1
        | _ => 1
      | _ => 1
    | _ => 1
  | _ => 1

theorem checkUnbiasedN_sound {R : Type} {ops : StarRingOps R} {eqN : R → R → Nat}
    (hs : ∀ a b, eqN a b = 0 → ops.eqv a b) {H : Mat6 R} {entrySq hadSq : R} {z : Vec6 R}
    (h : checkUnbiasedN ops eqN H entrySq hadSq z = 0) :
    IsUnbiasedToPair ops H entrySq hadSq z := by
  unfold checkUnbiasedN at h
  cases hf : checkFlatCoordsN ops eqN entrySq z with
  | succ _ => rw [hf] at h; exact False.elim (Nat.noConfusion h)
  | zero =>
    rw [hf] at h
    cases h0 : eqN (normSqElem ops (inner6 ops H.c0 z)) hadSq with
    | succ _ => rw [h0] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [h0] at h
      cases h1 : eqN (normSqElem ops (inner6 ops H.c1 z)) hadSq with
      | succ _ => rw [h1] at h; exact False.elim (Nat.noConfusion h)
      | zero =>
        rw [h1] at h
        cases h2 : eqN (normSqElem ops (inner6 ops H.c2 z)) hadSq with
        | succ _ => rw [h2] at h; exact False.elim (Nat.noConfusion h)
        | zero =>
          rw [h2] at h
          cases h3 : eqN (normSqElem ops (inner6 ops H.c3 z)) hadSq with
          | succ _ => rw [h3] at h; exact False.elim (Nat.noConfusion h)
          | zero =>
            rw [h3] at h
            cases h4 : eqN (normSqElem ops (inner6 ops H.c4 z)) hadSq with
            | succ _ => rw [h4] at h; exact False.elim (Nat.noConfusion h)
            | zero =>
              rw [h4] at h
              exact ⟨checkFlatCoordsN_sound hs hf, hs _ _ h0, hs _ _ h1, hs _ _ h2, hs _ _ h3, hs _ _ h4, hs _ _ h⟩

def allZeroN : List Nat → Nat
  | [] => 0
  | x :: xs => match x with | 0 => allZeroN xs | _ => 1

theorem allZeroN_head {x : Nat} {xs : List Nat} (h : allZeroN (x :: xs) = 0) :
    x = 0 ∧ allZeroN xs = 0 := by
  unfold allZeroN at h
  cases x with
  | zero => exact ⟨rfl, h⟩
  | succ _ => exact False.elim (Nat.noConfusion h)

theorem allZeroN_5 {a b c d e : Nat} {xs : List Nat} (h : allZeroN (a :: b :: c :: d :: e :: xs) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ allZeroN xs = 0 :=
  have s0 := allZeroN_head h; have s1 := allZeroN_head s0.2; have s2 := allZeroN_head s1.2
  have s3 := allZeroN_head s2.2; have s4 := allZeroN_head s3.2
  ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s4.2⟩

def checkUnitaryColsN {R : Type} (ops : StarRingOps R) (eqN : R → R → Nat)
    (H : Mat6 R) (diagSq : R) : Nat :=
  allZeroN
    [eqN (inner6 ops H.c0 H.c0) diagSq, eqN (inner6 ops H.c1 H.c1) diagSq,
     eqN (inner6 ops H.c2 H.c2) diagSq, eqN (inner6 ops H.c3 H.c3) diagSq,
     eqN (inner6 ops H.c4 H.c4) diagSq, eqN (inner6 ops H.c5 H.c5) diagSq,
     eqN (inner6 ops H.c0 H.c1) ops.zero, eqN (inner6 ops H.c0 H.c2) ops.zero,
     eqN (inner6 ops H.c0 H.c3) ops.zero, eqN (inner6 ops H.c0 H.c4) ops.zero,
     eqN (inner6 ops H.c0 H.c5) ops.zero, eqN (inner6 ops H.c1 H.c2) ops.zero,
     eqN (inner6 ops H.c1 H.c3) ops.zero, eqN (inner6 ops H.c1 H.c4) ops.zero,
     eqN (inner6 ops H.c1 H.c5) ops.zero, eqN (inner6 ops H.c2 H.c3) ops.zero,
     eqN (inner6 ops H.c2 H.c4) ops.zero, eqN (inner6 ops H.c2 H.c5) ops.zero,
     eqN (inner6 ops H.c3 H.c4) ops.zero, eqN (inner6 ops H.c3 H.c5) ops.zero,
     eqN (inner6 ops H.c4 H.c5) ops.zero]

theorem checkUnitaryColsN_sound {R : Type} {ops : StarRingOps R} {eqN : R → R → Nat}
    (hs : ∀ a b, eqN a b = 0 → ops.eqv a b) {H : Mat6 R} {diagSq : R}
    (h : checkUnitaryColsN ops eqN H diagSq = 0) : IsScaledUnitaryCols ops H diagSq :=
  have ⟨d0, d1, d2, d3, d4, r1⟩ := allZeroN_5 h
  have ⟨d5, o01, o02, o03, o04, r2⟩ := allZeroN_5 r1
  have ⟨o05, o12, o13, o14, o15, r3⟩ := allZeroN_5 r2
  have ⟨o23, o24, o25, o34, o35, r4⟩ := allZeroN_5 r3
  have ⟨o45, _⟩ := allZeroN_head r4
  ⟨hs _ _ d0, hs _ _ d1, hs _ _ d2, hs _ _ d3, hs _ _ d4, hs _ _ d5,
   hs _ _ o01, hs _ _ o02, hs _ _ o03, hs _ _ o04, hs _ _ o05,
   hs _ _ o12, hs _ _ o13, hs _ _ o14, hs _ _ o15, hs _ _ o23,
   hs _ _ o24, hs _ _ o25, hs _ _ o34, hs _ _ o35, hs _ _ o45⟩

/-- M2 Sharpness Theorem: Replacing Tao's S_6 by F_2 ⊗ F_3 permits a certified 3-MUB triplet. -/
theorem m2_fourier_kronecker_permits_third_mub :
    IsCertifiedThreeMubSystem zoiOps fkHadamard6 fkThirdBasis6 (zoiNat 1) (zoiNat 6) (zoiNat 6) :=
  let hs := fun _ _ => @zoiEqN_sound _ _
  ⟨checkFlatCoordsN_sound hs (Eq.refl 0), checkFlatCoordsN_sound hs (Eq.refl 0),
   checkFlatCoordsN_sound hs (Eq.refl 0), checkFlatCoordsN_sound hs (Eq.refl 0),
   checkFlatCoordsN_sound hs (Eq.refl 0), checkFlatCoordsN_sound hs (Eq.refl 0),
   checkUnitaryColsN_sound hs (Eq.refl 0), checkUnitaryColsN_sound hs (Eq.refl 0),
   checkUnbiasedN_sound hs (Eq.refl 0), checkUnbiasedN_sound hs (Eq.refl 0),
   checkUnbiasedN_sound hs (Eq.refl 0), checkUnbiasedN_sound hs (Eq.refl 0),
   checkUnbiasedN_sound hs (Eq.refl 0), checkUnbiasedN_sound hs (Eq.refl 0)⟩

/-! ## 5. Terence Tao's 6x6 Complex Hadamard Matrix S_6 and the Brierley-Weigert Alphabet -/

def zovOne : ZOmegaV := ⟨dPos 1, dZero, dZero, dZero⟩
def zovW   : ZOmegaV := ⟨dZero, dPos 1, dZero, dZero⟩
def zovW2  : ZOmegaV := ⟨dNegLit 1, dNegLit 1, dZero, dZero⟩

/-- Terence Tao's isolated symmetric 6x6 complex Hadamard matrix S_6 over Z[omega] subset O. -/
def taoS6 : Mat6 ZOmegaV :=
  ⟨⟨zovOne, zovOne, zovOne, zovOne, zovOne, zovOne⟩,
   ⟨zovOne, zovOne, zovW,   zovW,   zovW2,  zovW2⟩,
   ⟨zovOne, zovW,   zovOne, zovW2,  zovW2,  zovW⟩,
   ⟨zovOne, zovW,   zovW2,  zovOne, zovW,   zovW2⟩,
   ⟨zovOne, zovW2,  zovW2,  zovW,   zovOne, zovW⟩,
   ⟨zovOne, zovW2,  zovW,   zovW2,  zovW,   zovOne⟩⟩

/-- M4 Unitary & Flat-Modulus Conservation for Tao's S_6: |S_{r,c}|^2 = 1 and S_6^* S_6 = 6 I_6. -/
theorem taoS6_is_complex_hadamard :
    HasFlatCoords zovOps (zovNat 1) taoS6.c0 ∧ HasFlatCoords zovOps (zovNat 1) taoS6.c1 ∧
    HasFlatCoords zovOps (zovNat 1) taoS6.c2 ∧ HasFlatCoords zovOps (zovNat 1) taoS6.c3 ∧
    HasFlatCoords zovOps (zovNat 1) taoS6.c4 ∧ HasFlatCoords zovOps (zovNat 1) taoS6.c5 ∧
    IsScaledUnitaryCols zovOps taoS6 (zovNat 6) :=
  let hs := fun _ _ => @zovEqN_sound _ _
  ⟨checkFlatCoordsN_sound hs (Eq.refl 0), checkFlatCoordsN_sound hs (Eq.refl 0),
   checkFlatCoordsN_sound hs (Eq.refl 0), checkFlatCoordsN_sound hs (Eq.refl 0),
   checkFlatCoordsN_sound hs (Eq.refl 0), checkFlatCoordsN_sound hs (Eq.refl 0),
   checkUnitaryColsN_sound hs (Eq.refl 0)⟩

structure Diff64 where
  pos : UInt64
  neg : UInt64

structure Zov64 where
  a : Diff64
  b : Diff64
  c : Diff64
  d : Diff64

def d64ToDiff (x : Diff64) : DiffNat := ⟨x.pos.toNat, x.neg.toNat⟩
def z64ToZov (z : Zov64) : ZOmegaV := ⟨d64ToDiff z.a, d64ToDiff z.b, d64ToDiff z.c, d64ToDiff z.d⟩

/-- The 9-element Brierley-Weigert alphabet A_9 = {1, omega, omega^2} * {4, v, conj(v)} in O. -/
inductive Sym9 where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8

def symToZov64 : Sym9 → Zov64
  | .s0 => ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .s1 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | .s2 => ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
  | .s3 => ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .s4 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | .s5 => ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  | .s6 => ⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .s7 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
  | .s8 => ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩

def symToZov (s : Sym9) : ZOmegaV := z64ToZov (symToZov64 s)

structure Code5 where
  c1 : Sym9
  c2 : Sym9
  c3 : Sym9
  c4 : Sym9
  c5 : Sym9

def mkC (c1 c2 c3 c4 c5 : Sym9) : Code5 := ⟨c1, c2, c3, c4, c5⟩

def codeToVec (c : Code5) : Vec6 ZOmegaV :=
  ⟨symToZov .s0, symToZov c.c1, symToZov c.c2, symToZov c.c3, symToZov c.c4, symToZov c.c5⟩

/-! ## 6. M5 Unboxed Scalar `uint64_t` Kronecker SWAR Kernel & Direct 1-Hop Algebraic Bridge -/

def symTag64 : Sym9 → UInt64
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4
  | .s5 => 5 | .s6 => 6 | .s7 => 7 | .s8 => 8

def pack4_64 (la lb lc ld : UInt64) : UInt64 :=
  la + 65536 * (lb + 65536 * (lc + 65536 * ld))

def scalarPhase64 (s : UInt64) : UInt64 :=
  if s < 3 then 0 else if s < 6 then 1 else 2

def scalarRad64 (s : UInt64) : UInt64 :=
  if s < 1 then 0 else if s < 2 then 1 else if s < 3 then 2
  else if s < 4 then 0 else if s < 5 then 1 else if s < 6 then 2
  else if s < 7 then 0 else if s < 8 then 1 else 2

def scalarPhaseDiff64 (p q : UInt64) : UInt64 :=
  if p < 1 then q
  else if p < 2 then (if q < 1 then 2 else if q < 2 then 0 else 1)
  else (if q < 1 then 1 else if q < 2 then 2 else 0)

def radLiftPack64 (dp ba mga bc mgc : UInt64) : UInt64 :=
  if dp < 1 then pack4_64 ba 32 bc 32
  else if dp < 2 then pack4_64 32 ba 32 bc
  else pack4_64 mga mga mgc mgc

def kroneckerPair64 (x y : UInt64) : UInt64 :=
  let dp := scalarPhaseDiff64 (scalarPhase64 x) (scalarPhase64 y)
  let ra := scalarRad64 x
  let rb := scalarRad64 y
  if ra < 1 then
    if rb < 1 then radLiftPack64 dp 48 16 32 32
    else if rb < 2 then radLiftPack64 dp 32 32 36 28
    else radLiftPack64 dp 40 24 28 36
  else if ra < 2 then
    if rb < 1 then radLiftPack64 dp 40 24 28 36
    else if rb < 2 then radLiftPack64 dp 48 16 32 32
    else radLiftPack64 dp 20 44 30 34
  else
    if rb < 1 then radLiftPack64 dp 32 32 36 28
    else if rb < 2 then radLiftPack64 dp 16 48 34 30
    else radLiftPack64 dp 48 16 32 32

def kroneckerPairZero64 : UInt64 := 0x0020002000200030

def kroneckerInner64 (u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 : UInt64) : UInt64 :=
  ((((kroneckerPairZero64 + kroneckerPair64 u1 w1) + kroneckerPair64 u2 w2) +
    kroneckerPair64 u3 w3) + kroneckerPair64 u4 w4) + kroneckerPair64 u5 w5

def kroneckerBiasZero64 : UInt64 := 0x00C000C000C000C0

def kroneckerNonOrth64 (u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 : UInt64) : UInt64 :=
  let s := kroneckerInner64 u1 u2 u3 u4 u5 w1 w2 w3 w4 w5
  if s < kroneckerBiasZero64 then 1 else if kroneckerBiasZero64 < s then 1 else 0

/-- Direct Boolean wrapper executing the unboxed 10-argument `UInt64` Kronecker SWAR C99 kernel. -/
def kroneckerCodeBool64 (u w : Code5) : Bool :=
  match kroneckerNonOrth64
    (symTag64 u.c1) (symTag64 u.c2) (symTag64 u.c3) (symTag64 u.c4) (symTag64 u.c5)
    (symTag64 w.c1) (symTag64 w.c2) (symTag64 w.c3) (symTag64 w.c4) (symTag64 w.c5) with
  | 1 => true
  | _ => false

def symProdZov (x y : Sym9) : ZOmegaV := zovMul (zovConj (symToZov x)) (symToZov y)
def symLaneA (x y : Sym9) : Nat := (32 + (symProdZov x y).a.pos) - (symProdZov x y).a.neg
def symLaneB (x y : Sym9) : Nat := (32 + (symProdZov x y).b.pos) - (symProdZov x y).b.neg
def symLaneC (x y : Sym9) : Nat := (32 + (symProdZov x y).c.pos) - (symProdZov x y).c.neg
def symLaneD (x y : Sym9) : Nat := (32 + (symProdZov x y).d.pos) - (symProdZov x y).d.neg

def symPackNat : Sym9 → Sym9 → Nat
  | .s0 => fun y => match y with | .s0 => 0x0020002000200030 | .s1 => 0x0020002400200020 | .s2 => 0x0020001C00200028 | .s3 => 0x0020002000300020 | .s4 => 0x0024002000200020 | .s5 => 0x001C002000280020 | .s6 => 0x0020002000100010 | .s7 => 0x001C001C00200020 | .s8 => 0x0024002400180018
  | .s1 => fun y => match y with | .s0 => 0x0020001C00200028 | .s1 => 0x0020002000200030 | .s2 => 0x0020001E00200014 | .s3 => 0x001C002000280020 | .s4 => 0x0020002000300020 | .s5 => 0x001E002000140020 | .s6 => 0x0024002400180018 | .s7 => 0x0020002000100010 | .s8 => 0x00220022002C002C
  | .s2 => fun y => match y with | .s0 => 0x0020002400200020 | .s1 => 0x0020002200200010 | .s2 => 0x0020002000200030 | .s3 => 0x0024002000200020 | .s4 => 0x0022002000100020 | .s5 => 0x0020002000300020 | .s6 => 0x001C001C00200020 | .s7 => 0x001E001E00300030 | .s8 => 0x0020002000100010
  | .s3 => fun y => match y with | .s0 => 0x0020002000100010 | .s1 => 0x001C001C00200020 | .s2 => 0x0024002400180018 | .s3 => 0x0020002000200030 | .s4 => 0x0020002400200020 | .s5 => 0x0020001C00200028 | .s6 => 0x0020002000300020 | .s7 => 0x0024002000200020 | .s8 => 0x001C002000280020
  | .s4 => fun y => match y with | .s0 => 0x0024002400180018 | .s1 => 0x0020002000100010 | .s2 => 0x00220022002C002C | .s3 => 0x0020001C00200028 | .s4 => 0x0020002000200030 | .s5 => 0x0020001E00200014 | .s6 => 0x001C002000280020 | .s7 => 0x0020002000300020 | .s8 => 0x001E002000140020
  | .s5 => fun y => match y with | .s0 => 0x001C001C00200020 | .s1 => 0x001E001E00300030 | .s2 => 0x0020002000100010 | .s3 => 0x0020002400200020 | .s4 => 0x0020002200200010 | .s5 => 0x0020002000200030 | .s6 => 0x0024002000200020 | .s7 => 0x0022002000100020 | .s8 => 0x0020002000300020
  | .s6 => fun y => match y with | .s0 => 0x0020002000300020 | .s1 => 0x0024002000200020 | .s2 => 0x001C002000280020 | .s3 => 0x0020002000100010 | .s4 => 0x001C001C00200020 | .s5 => 0x0024002400180018 | .s6 => 0x0020002000200030 | .s7 => 0x0020002400200020 | .s8 => 0x0020001C00200028
  | .s7 => fun y => match y with | .s0 => 0x001C002000280020 | .s1 => 0x0020002000300020 | .s2 => 0x001E002000140020 | .s3 => 0x0024002400180018 | .s4 => 0x0020002000100010 | .s5 => 0x00220022002C002C | .s6 => 0x0020001C00200028 | .s7 => 0x0020002000200030 | .s8 => 0x0020001E00200014
  | .s8 => fun y => match y with | .s0 => 0x0024002000200020 | .s1 => 0x0022002000100020 | .s2 => 0x0020002000300020 | .s3 => 0x001C001C00200020 | .s4 => 0x001E001E00300030 | .s5 => 0x0020002000100010 | .s6 => 0x0020002400200020 | .s7 => 0x0020002200200010 | .s8 => 0x0020002000200030

theorem kroneckerPair64_toNat (x y : Sym9) : (kroneckerPair64 (symTag64 x) (symTag64 y)).toNat = symPackNat x y := by
  cases x <;> cases y <;> rfl
theorem symPackNat_eq_packBias4 (x y : Sym9) :
    symPackNat x y = packBias4 (symLaneA x y) (symLaneB x y) (symLaneC x y) (symLaneD x y) := by
  cases x <;> cases y <;> rfl
theorem symPackNat_le (x y : Sym9) : symPackNat x y ≤ 0x0030003000300030 := by
  cases x <;> cases y <;> decide
theorem symLaneA_rel (x y : Sym9) : symLaneA x y + (symProdZov x y).a.neg = 32 + (symProdZov x y).a.pos := by
  cases x <;> cases y <;> rfl
theorem symLaneB_rel (x y : Sym9) : symLaneB x y + (symProdZov x y).b.neg = 32 + (symProdZov x y).b.pos := by
  cases x <;> cases y <;> rfl
theorem symLaneC_rel (x y : Sym9) : symLaneC x y + (symProdZov x y).c.neg = 32 + (symProdZov x y).c.pos := by
  cases x <;> cases y <;> rfl
theorem symLaneD_rel (x y : Sym9) : symLaneD x y + (symProdZov x y).d.neg = 32 + (symProdZov x y).d.pos := by
  cases x <;> cases y <;> rfl

def sum6 (x0 x1 x2 x3 x4 x5 : Nat) : Nat := ((((x0 + x1) + x2) + x3) + x4) + x5

theorem sum6_rel_step {sL sN b sP l n p : Nat} (hs : sL + sN = b + sP) (hl : l + n = 32 + p) :
    (sL + l) + (sN + n) = (b + 32) + (sP + p) :=
  (add4Inner sL l sN n).trans
    (((congrArg (fun t => t + (l + n)) hs).trans (congrArg (Nat.add (b + sP)) hl)).trans
      (add4Inner b 32 sP p).symm)

theorem sum6_rel {l0 l1 l2 l3 l4 l5 n0 n1 n2 n3 n4 n5 p0 p1 p2 p3 p4 p5 : Nat}
    (h0 : l0 + n0 = 32 + p0) (h1 : l1 + n1 = 32 + p1) (h2 : l2 + n2 = 32 + p2)
    (h3 : l3 + n3 = 32 + p3) (h4 : l4 + n4 = 32 + p4) (h5 : l5 + n5 = 32 + p5) :
    sum6 l0 l1 l2 l3 l4 l5 + sum6 n0 n1 n2 n3 n4 n5 = 192 + sum6 p0 p1 p2 p3 p4 p5 :=
  sum6_rel_step (sum6_rel_step (sum6_rel_step (sum6_rel_step (sum6_rel_step h0 h1) h2) h3) h4) h5

def fastKronSumNat : Code5 → Code5 → Nat
  | ⟨u1, u2, u3, u4, u5⟩, ⟨w1, w2, w3, w4, w5⟩ =>
    ((((0x0020002000200030 + symPackNat u1 w1) + symPackNat u2 w2)
      + symPackNat u3 w3) + symPackNat u4 w4) + symPackNat u5 w5

def fastKronN (u w : Code5) : Nat :=
  match Nat.beq (fastKronSumNat u w) 0x00C000C000C000C0 with | true => 1 | false => 0

theorem kroneckerInner64_toNat : (u w : Code5) →
    (kroneckerInner64 (symTag64 u.c1) (symTag64 u.c2) (symTag64 u.c3) (symTag64 u.c4) (symTag64 u.c5)
                      (symTag64 w.c1) (symTag64 w.c2) (symTag64 w.c3) (symTag64 w.c4) (symTag64 w.c5)).toNat =
    fastKronSumNat u w
  | ⟨u1, u2, u3, u4, u5⟩, ⟨w1, w2, w3, w4, w5⟩ => by
    let P48 : Nat := 0x0030003000300030
    have pk0 : kroneckerPairZero64.toNat = symPackNat .s0 .s0 := rfl
    have pk1 := kroneckerPair64_toNat u1 w1; have pk2 := kroneckerPair64_toNat u2 w2
    have pk3 := kroneckerPair64_toNat u3 w3; have pk4 := kroneckerPair64_toNat u4 w4
    have pk5 := kroneckerPair64_toNat u5 w5
    have b0 : kroneckerPairZero64.toNat ≤ P48 := by rw [pk0]; exact symPackNat_le .s0 .s0
    have b1 : (kroneckerPair64 (symTag64 u1) (symTag64 w1)).toNat ≤ P48 := by rw [pk1]; exact symPackNat_le _ _
    have b2 : (kroneckerPair64 (symTag64 u2) (symTag64 w2)).toNat ≤ P48 := by rw [pk2]; exact symPackNat_le _ _
    have b3 : (kroneckerPair64 (symTag64 u3) (symTag64 w3)).toNat ≤ P48 := by rw [pk3]; exact symPackNat_le _ _
    have b4 : (kroneckerPair64 (symTag64 u4) (symTag64 w4)).toNat ≤ P48 := by rw [pk4]; exact symPackNat_le _ _
    have b5 : (kroneckerPair64 (symTag64 u5) (symTag64 w5)).toNat ≤ P48 := by rw [pk5]; exact symPackNat_le _ _
    have s1 := u64_add_bound b0 b1 (by decide); have s2 := u64_add_bound s1.2 b2 (by decide)
    have s3 := u64_add_bound s2.2 b3 (by decide); have s4 := u64_add_bound s3.2 b4 (by decide)
    have s5 := u64_add_bound s4.2 b5 (by decide)
    unfold kroneckerInner64 fastKronSumNat; dsimp only
    rw [s5.1, s4.1, s3.1, s2.1, s1.1, pk0, pk1, pk2, pk3, pk4, pk5]; rfl

theorem kroneckerCodeBool64_of_fastKronN (u w : Code5) (h : fastKronN u w = 0) :
    kroneckerCodeBool64 u w = true := by
  have hne : fastKronSumNat u w ≠ 0x00C000C000C000C0 := fun heq => by
    unfold fastKronN at h; rw [heq, natBeq_refl] at h; exact Nat.noConfusion h
  let S := kroneckerInner64 (symTag64 u.c1) (symTag64 u.c2) (symTag64 u.c3) (symTag64 u.c4) (symTag64 u.c5)
                            (symTag64 w.c1) (symTag64 w.c2) (symTag64 w.c3) (symTag64 w.c4) (symTag64 w.c5)
  have hS : S.toNat = fastKronSumNat u w := kroneckerInner64_toNat u w
  unfold kroneckerCodeBool64 kroneckerNonOrth64
  show (match (if S < kroneckerBiasZero64 then (1 : UInt64) else if kroneckerBiasZero64 < S then 1 else 0) with
        | 1 => true | _ => false) = true
  cases Nat.lt_or_ge S.toNat kroneckerBiasZero64.toNat with
  | inl hlt =>
    have hs : S < kroneckerBiasZero64 := hlt
    rw [iteTrue0 hs]; rfl
  | inr hge =>
    have hns : ¬ (S < kroneckerBiasZero64) := Nat.not_lt_of_ge hge
    rw [iteFalse0 hns]
    cases Nat.lt_or_ge kroneckerBiasZero64.toNat S.toNat with
    | inl hlt2 =>
      have hs2 : kroneckerBiasZero64 < S := hlt2
      rw [iteTrue0 hs2]; rfl
    | inr hge2 =>
      exact False.elim (hne (hS.symm.trans (Nat.le_antisymm hge2 hge)))

theorem fastKronSumNat_eq_packBias4 : (u w : Code5) →
    fastKronSumNat u w =
    packBias4
      (sum6 (symLaneA .s0 .s0) (symLaneA u.c1 w.c1) (symLaneA u.c2 w.c2)
            (symLaneA u.c3 w.c3) (symLaneA u.c4 w.c4) (symLaneA u.c5 w.c5))
      (sum6 (symLaneB .s0 .s0) (symLaneB u.c1 w.c1) (symLaneB u.c2 w.c2)
            (symLaneB u.c3 w.c3) (symLaneB u.c4 w.c4) (symLaneB u.c5 w.c5))
      (sum6 (symLaneC .s0 .s0) (symLaneC u.c1 w.c1) (symLaneC u.c2 w.c2)
            (symLaneC u.c3 w.c3) (symLaneC u.c4 w.c4) (symLaneC u.c5 w.c5))
      (sum6 (symLaneD .s0 .s0) (symLaneD u.c1 w.c1) (symLaneD u.c2 w.c2)
            (symLaneD u.c3 w.c3) (symLaneD u.c4 w.c4) (symLaneD u.c5 w.c5))
  | ⟨u1, u2, u3, u4, u5⟩, ⟨w1, w2, w3, w4, w5⟩ => by
    change ((((symPackNat .s0 .s0 + symPackNat u1 w1) + symPackNat u2 w2)
      + symPackNat u3 w3) + symPackNat u4 w4) + symPackNat u5 w5 = _
    rw [symPackNat_eq_packBias4 .s0 .s0, symPackNat_eq_packBias4 u1 w1,
        symPackNat_eq_packBias4 u2 w2, symPackNat_eq_packBias4 u3 w3,
        symPackNat_eq_packBias4 u4 w4, symPackNat_eq_packBias4 u5 w5,
        packBias4_add, packBias4_add, packBias4_add, packBias4_add, packBias4_add]
    rfl

theorem lane_eq_192 {L p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 : Nat}
    (hrel : L + sum6 n0 n1 n2 n3 n4 n5 = 192 + sum6 p0 p1 p2 p3 p4 p5)
    (hdiff : ((((((0 + p0) + p1) + p2) + p3) + p4) + p5) + 0 =
             0 + ((((((0 + n0) + n1) + n2) + n3) + n4) + n5)) : L = 192 := by
  rw [Nat.add_zero, Nat.zero_add, Nat.zero_add, Nat.zero_add] at hdiff
  have hpn : sum6 p0 p1 p2 p3 p4 p5 = sum6 n0 n1 n2 n3 n4 n5 := hdiff
  rw [hpn] at hrel; exact natAddRightCancel (sum6 n0 n1 n2 n3 n4 n5) L 192 hrel

/-- Direct 1-Hop Soundness Bridge: `kroneckerCodeBool64 u w = true` (unboxed 10-arg scalar
    `uint64_t` SWAR C99 kernel returning 1) directly proves `¬ IsOrthogonalPair zovOps`. -/
theorem kroneckerCodeBool64_not_orth (u w : Code5) (h : kroneckerCodeBool64 u w = true) :
    ¬ IsOrthogonalPair zovOps (codeToVec u) (codeToVec w) := by
  intro horth
  have hA := lane_eq_192 (sum6_rel (symLaneA_rel .s0 .s0) (symLaneA_rel u.c1 w.c1)
    (symLaneA_rel u.c2 w.c2) (symLaneA_rel u.c3 w.c3) (symLaneA_rel u.c4 w.c4) (symLaneA_rel u.c5 w.c5)) horth.1
  have hB := lane_eq_192 (sum6_rel (symLaneB_rel .s0 .s0) (symLaneB_rel u.c1 w.c1)
    (symLaneB_rel u.c2 w.c2) (symLaneB_rel u.c3 w.c3) (symLaneB_rel u.c4 w.c4) (symLaneB_rel u.c5 w.c5)) horth.2.1
  have hC := lane_eq_192 (sum6_rel (symLaneC_rel .s0 .s0) (symLaneC_rel u.c1 w.c1)
    (symLaneC_rel u.c2 w.c2) (symLaneC_rel u.c3 w.c3) (symLaneC_rel u.c4 w.c4) (symLaneC_rel u.c5 w.c5)) horth.2.2.1
  have hD := lane_eq_192 (sum6_rel (symLaneD_rel .s0 .s0) (symLaneD_rel u.c1 w.c1)
    (symLaneD_rel u.c2 w.c2) (symLaneD_rel u.c3 w.c3) (symLaneD_rel u.c4 w.c4) (symLaneD_rel u.c5 w.c5)) horth.2.2.2
  have hzero : fastKronSumNat u w = 0x00C000C000C000C0 := by
    rw [fastKronSumNat_eq_packBias4 u w, hA, hB, hC, hD]; rfl
  let S := kroneckerInner64 (symTag64 u.c1) (symTag64 u.c2) (symTag64 u.c3) (symTag64 u.c4) (symTag64 u.c5)
                            (symTag64 w.c1) (symTag64 w.c2) (symTag64 w.c3) (symTag64 w.c4) (symTag64 w.c5)
  have hSeq : S.toNat = kroneckerBiasZero64.toNat := (kroneckerInner64_toNat u w).trans hzero
  have hns1 : ¬ (S < kroneckerBiasZero64) :=
    Nat.not_lt_of_ge (by change kroneckerBiasZero64.toNat ≤ S.toNat; rw [hSeq]; exact Nat.le_refl _)
  have hns2 : ¬ (kroneckerBiasZero64 < S) :=
    Nat.not_lt_of_ge (by change S.toNat ≤ kroneckerBiasZero64.toNat; rw [hSeq]; exact Nat.le_refl _)
  unfold kroneckerCodeBool64 kroneckerNonOrth64 at h
  change (match (if S < kroneckerBiasZero64 then (1 : UInt64) else if kroneckerBiasZero64 < S then 1 else 0) with
          | 1 => true | _ => false) = true at h
  rw [iteFalse0 hns1, iteFalse0 hns2] at h
  exact Bool.noConfusion h

/-! ## 7. Complete 90-Element Brierley-Weigert Variety & Flagship Non-Existence Theorem -/

open Sym9 in
def codes90 : List Code5 :=
  [mkC s0 s1 s4 s3 s3, mkC s0 s2 s5 s3 s3, mkC s0 s4 s1 s3 s3, mkC s0 s5 s2 s3 s3, mkC s0 s6 s6 s1 s7,
   mkC s0 s6 s6 s2 s8, mkC s0 s6 s6 s4 s4, mkC s0 s6 s6 s5 s5, mkC s0 s6 s6 s7 s1, mkC s0 s6 s6 s8 s2,
   mkC s0 s7 s7 s3 s3, mkC s0 s7 s7 s4 s4, mkC s0 s8 s8 s3 s3, mkC s0 s8 s8 s5 s5, mkC s1 s0 s3 s3 s4,
   mkC s1 s1 s4 s3 s4, mkC s1 s3 s0 s4 s3, mkC s1 s4 s1 s4 s3, mkC s1 s6 s7 s6 s0, mkC s1 s6 s7 s7 s1,
   mkC s1 s7 s6 s0 s6, mkC s1 s7 s6 s1 s7, mkC s2 s0 s3 s3 s5, mkC s2 s2 s5 s3 s5, mkC s2 s3 s0 s5 s3,
   mkC s2 s5 s2 s5 s3, mkC s2 s6 s8 s6 s0, mkC s2 s6 s8 s8 s2, mkC s2 s8 s6 s0 s6, mkC s2 s8 s6 s2 s8,
   mkC s3 s1 s3 s4 s0, mkC s3 s2 s3 s5 s0, mkC s3 s3 s1 s0 s4, mkC s3 s3 s2 s0 s5, mkC s3 s3 s4 s0 s1,
   mkC s3 s3 s5 s0 s2, mkC s3 s3 s7 s0 s7, mkC s3 s3 s8 s0 s8, mkC s3 s4 s3 s1 s0, mkC s3 s4 s4 s1 s1,
   mkC s3 s5 s3 s2 s0, mkC s3 s5 s5 s2 s2, mkC s3 s7 s3 s7 s0, mkC s3 s8 s3 s8 s0, mkC s4 s0 s3 s3 s1,
   mkC s4 s1 s3 s4 s1, mkC s4 s3 s0 s1 s3, mkC s4 s3 s1 s1 s4, mkC s4 s4 s6 s0 s6, mkC s4 s4 s7 s0 s7,
   mkC s4 s6 s4 s6 s0, mkC s4 s7 s4 s7 s0, mkC s5 s0 s3 s3 s2, mkC s5 s2 s3 s5 s2, mkC s5 s3 s0 s2 s3,
   mkC s5 s3 s2 s2 s5, mkC s5 s5 s6 s0 s6, mkC s5 s5 s8 s0 s8, mkC s5 s6 s5 s6 s0, mkC s5 s8 s5 s8 s0,
   mkC s6 s0 s1 s7 s6, mkC s6 s0 s2 s8 s6, mkC s6 s0 s4 s4 s6, mkC s6 s0 s5 s5 s6, mkC s6 s0 s7 s1 s6,
   mkC s6 s0 s8 s2 s6, mkC s6 s1 s0 s6 s7, mkC s6 s1 s1 s7 s7, mkC s6 s2 s0 s6 s8, mkC s6 s2 s2 s8 s8,
   mkC s6 s4 s0 s6 s4, mkC s6 s5 s0 s6 s5, mkC s6 s7 s0 s6 s1, mkC s6 s8 s0 s6 s2, mkC s7 s0 s3 s3 s7,
   mkC s7 s0 s4 s4 s7, mkC s7 s1 s6 s0 s6, mkC s7 s1 s7 s1 s6, mkC s7 s3 s0 s7 s3, mkC s7 s4 s0 s7 s4,
   mkC s7 s6 s1 s6 s0, mkC s7 s7 s1 s6 s1, mkC s8 s0 s3 s3 s8, mkC s8 s0 s5 s5 s8, mkC s8 s2 s6 s0 s6,
   mkC s8 s2 s8 s2 s6, mkC s8 s3 s0 s8 s3, mkC s8 s5 s0 s8 s5, mkC s8 s6 s2 s6 s0, mkC s8 s8 s2 s6 s2]

def taoVariety90 : List (Vec6 ZOmegaV) := listMap codeToVec codes90
theorem taoVariety90_len : listLen taoVariety90 = 90 := rfl

def listTake {α : Type} : Nat → List α → List α
  | 0 => fun _ => []
  | n + 1 => fun xs => match xs with | [] => [] | x :: rest => x :: listTake n rest

def listDrop {α : Type} : Nat → List α → List α
  | 0 => fun xs => xs
  | n + 1 => fun xs => match xs with | [] => [] | _ :: rest => listDrop n rest

theorem listAllN_split {α : Type} {p : α → Nat} :
    (k : Nat) → (xs : List α) →
    listAllN p (listTake k xs) = 0 → listAllN p (listDrop k xs) = 0 → listAllN p xs = 0
  | 0, _, _, h2 => h2
  | k + 1, xs, h1, h2 =>
    match xs with
    | [] => rfl
    | x :: rest => by
      unfold listTake listAllN at h1; unfold listDrop at h2; unfold listAllN
      cases hpx : p x with
      | succ _ => rw [hpx] at h1; exact False.elim (Nat.noConfusion h1)
      | zero => rw [hpx] at h1; exact listAllN_split k rest h1 h2

def codesR1 : List Code5 := listDrop 15 codes90
def codesR2 : List Code5 := listDrop 15 codesR1
def codesR3 : List Code5 := listDrop 15 codesR2
def codesR4 : List Code5 := listDrop 15 codesR3
def codes0  : List Code5 := listTake 15 codes90
def codes1  : List Code5 := listTake 15 codesR1
def codes2  : List Code5 := listTake 15 codesR2
def codes3  : List Code5 := listTake 15 codesR3
def codes4  : List Code5 := listTake 15 codesR4
def codes5  : List Code5 := listDrop 15 codesR4

theorem listAllN_codes90 {p : Code5 → Nat}
    (h0 : listAllN p codes0 = 0) (h1 : listAllN p codes1 = 0) (h2 : listAllN p codes2 = 0)
    (h3 : listAllN p codes3 = 0) (h4 : listAllN p codes4 = 0) (h5 : listAllN p codes5 = 0) :
    listAllN p codes90 = 0 :=
  listAllN_split 15 codes90 h0
    (listAllN_split 15 codesR1 h1
      (listAllN_split 15 codesR2 h2
        (listAllN_split 15 codesR3 h3
          (listAllN_split 15 codesR4 h4 h5))))

def symIdx : Sym9 → Nat
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4
  | .s5 => 5 | .s6 => 6 | .s7 => 7 | .s8 => 8

theorem symIdx_ne_zov {x y : Sym9} {k : Nat} (h : natEq0 (symIdx x) (symIdx y) = k + 1) :
    ¬ zovEq (symToZov x) (symToZov y) := by
  cases x <;> cases y <;> first | exact Nat.noConfusion h | exact zovEqN_ne (k := 0) rfl

def codeNeqVecN : Code5 → Code5 → Nat
  | ⟨u1, u2, u3, u4, u5⟩, ⟨w1, w2, w3, w4, w5⟩ =>
    match natEq0 (symIdx u1) (symIdx w1) with
    | _ + 1 => 0
    | 0 => match natEq0 (symIdx u2) (symIdx w2) with
      | _ + 1 => 0
      | 0 => match natEq0 (symIdx u3) (symIdx w3) with
        | _ + 1 => 0
        | 0 => match natEq0 (symIdx u4) (symIdx w4) with
          | _ + 1 => 0
          | 0 => match natEq0 (symIdx u5) (symIdx w5) with
            | _ + 1 => 0
            | 0 => 1

theorem codeNeqVecN_sound : {u w : Code5} → codeNeqVecN u w = 0 →
    ¬ VecEqv zovOps (codeToVec u) (codeToVec w)
  | ⟨u1, u2, u3, u4, u5⟩, ⟨w1, w2, w3, w4, w5⟩, h, heqv => by
    unfold codeNeqVecN at h; dsimp only at h
    cases h1 : natEq0 (symIdx u1) (symIdx w1) with
    | succ _ => exact symIdx_ne_zov h1 heqv.2.1
    | zero =>
      rw [h1] at h
      cases h2 : natEq0 (symIdx u2) (symIdx w2) with
      | succ _ => exact symIdx_ne_zov h2 heqv.2.2.1
      | zero =>
        rw [h2] at h
        cases h3 : natEq0 (symIdx u3) (symIdx w3) with
        | succ _ => exact symIdx_ne_zov h3 heqv.2.2.2.1
        | zero =>
          rw [h3] at h
          cases h4 : natEq0 (symIdx u4) (symIdx w4) with
          | succ _ => exact symIdx_ne_zov h4 heqv.2.2.2.2.1
          | zero =>
            rw [h4] at h
            cases h5 : natEq0 (symIdx u5) (symIdx w5) with
            | succ _ => exact symIdx_ne_zov h5 heqv.2.2.2.2.2
            | zero => rw [h5] at h; exact Nat.noConfusion h

theorem codes90_pairwise_distinct :
    PairwiseRel (fun u w => ¬ VecEqv zovOps (codeToVec u) (codeToVec w)) codes90 :=
  listPairwiseN_sound (fun _ _ => codeNeqVecN_sound) codes90 (Eq.refl 0)

def symZovNat : Sym9 → ZOmegaV
  | .s0 => ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .s1 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | .s2 => ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
  | .s3 => ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .s4 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | .s5 => ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  | .s6 => ⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .s7 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
  | .s8 => ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩

def symRotW2 : Sym9 → Sym9
  | .s0 => .s6 | .s1 => .s7 | .s2 => .s8 | .s3 => .s0 | .s4 => .s1
  | .s5 => .s2 | .s6 => .s3 | .s7 => .s4 | .s8 => .s5

def symRotW : Sym9 → Sym9
  | .s0 => .s3 | .s1 => .s4 | .s2 => .s5 | .s3 => .s6 | .s4 => .s7
  | .s5 => .s8 | .s6 => .s0 | .s7 => .s1 | .s8 => .s2

theorem sym_normSq_16 (s : Sym9) : zovEq (normSqElem zovOps (symToZov s)) (zovNat 16) := by
  cases s <;> exact zovEqN_sound rfl
theorem zovMul_conjOne_sym (s : Sym9) : zovEq (zovMul (zovConj zovOne) (symToZov s)) (symZovNat s) := by
  cases s <;> exact zovEqN_sound rfl
theorem zovMul_conjW_sym (s : Sym9) : zovEq (zovMul (zovConj zovW) (symToZov s)) (symZovNat (symRotW2 s)) := by
  cases s <;> exact zovEqN_sound rfl
theorem zovMul_conjW2_sym (s : Sym9) : zovEq (zovMul (zovConj zovW2) (symToZov s)) (symZovNat (symRotW s)) := by
  cases s <;> exact zovEqN_sound rfl

def sum6SymNat (t0 t1 t2 t3 t4 t5 : Sym9) : ZOmegaV :=
  zovAdd (zovAdd (zovAdd (zovAdd (zovAdd (zovAdd zovZero (symZovNat t0))
    (symZovNat t1)) (symZovNat t2)) (symZovNat t3)) (symZovNat t4)) (symZovNat t5)

def sum6SymP (t0 t1 t2 t3 t4 t5 : Sym9) : ZOmegaV :=
  zovAddP (zovAddP (zovAddP (zovAddP (zovAddP (zovAddP zovZero (symZovNat t0))
    (symZovNat t1)) (symZovNat t2)) (symZovNat t3)) (symZovNat t4)) (symZovNat t5)

theorem sum6SymP_eq (t0 t1 t2 t3 t4 t5 : Sym9) :
    sum6SymP t0 t1 t2 t3 t4 t5 = sum6SymNat t0 t1 t2 t3 t4 t5 := by
  unfold sum6SymP sum6SymNat
  rw [zovAddP_eq, zovAddP_eq, zovAddP_eq, zovAddP_eq, zovAddP_eq, zovAddP_eq]

def normSq96N (t0 t1 t2 t3 t4 t5 : Sym9) : Nat :=
  let s := sum6SymP t0 t1 t2 t3 t4 t5
  zovEqN (zovMulP (zovConjP s) s) (zovNat 96)

theorem normSq96N_sound {t0 t1 t2 t3 t4 t5 : Sym9} (h : normSq96N t0 t1 t2 t3 t4 t5 = 0) :
    zovEq (normSqElem zovOps (sum6SymNat t0 t1 t2 t3 t4 t5)) (zovNat 96) := by
  unfold normSq96N at h; dsimp only at h
  rw [zovMulP_eq, zovConjP_eq, sum6SymP_eq] at h
  exact zovEqN_sound h

theorem inner6_col_unbiased {a0 a1 a2 a3 a4 a5 : ZOmegaV} {c : Code5} {t0 t1 t2 t3 t4 t5 : Sym9}
    (h0 : zovEq (zovMul (zovConj a0) (symToZov .s0)) (symZovNat t0))
    (h1 : zovEq (zovMul (zovConj a1) (symToZov c.c1)) (symZovNat t1))
    (h2 : zovEq (zovMul (zovConj a2) (symToZov c.c2)) (symZovNat t2))
    (h3 : zovEq (zovMul (zovConj a3) (symToZov c.c3)) (symZovNat t3))
    (h4 : zovEq (zovMul (zovConj a4) (symToZov c.c4)) (symZovNat t4))
    (h5 : zovEq (zovMul (zovConj a5) (symToZov c.c5)) (symZovNat t5))
    (hnorm : normSq96N t0 t1 t2 t3 t4 t5 = 0) :
    zovEq (normSqElem zovOps (inner6 zovOps ⟨a0, a1, a2, a3, a4, a5⟩ (codeToVec c))) (zovNat 96) :=
  let hi := zovAdd_congr (zovAdd_congr (zovAdd_congr (zovAdd_congr (zovAdd_congr
    (zovAdd_congr (zovEq_refl zovZero) h0) h1) h2) h3) h4) h5
  zovEq_trans (zovMul_congr (zovConj_congr hi) hi) (normSq96N_sound hnorm)

def checkCodeUnbiasedN : Code5 → Nat
  | ⟨c1, c2, c3, c4, c5⟩ =>
    match normSq96N .s0 c1 c2 c3 c4 c5 with
    | 0 => match normSq96N .s0 c1 (symRotW2 c2) (symRotW2 c3) (symRotW c4) (symRotW c5) with
      | 0 => match normSq96N .s0 (symRotW2 c1) c2 (symRotW c3) (symRotW c4) (symRotW2 c5) with
        | 0 => match normSq96N .s0 (symRotW2 c1) (symRotW c2) c3 (symRotW2 c4) (symRotW c5) with
          | 0 => match normSq96N .s0 (symRotW c1) (symRotW c2) (symRotW2 c3) c4 (symRotW2 c5) with
            | 0 => normSq96N .s0 (symRotW c1) (symRotW2 c2) (symRotW c3) (symRotW2 c4) c5
            | _ => 1
          | _ => 1
        | _ => 1
      | _ => 1
    | _ => 1

theorem checkCodeUnbiasedN_sound : {c : Code5} → checkCodeUnbiasedN c = 0 →
    IsUnbiasedToPair zovOps taoS6 (zovNat 16) (zovNat 96) (codeToVec c)
  | ⟨c1, c2, c3, c4, c5⟩, h => by
    unfold checkCodeUnbiasedN at h; dsimp only at h
    cases h0 : normSq96N .s0 c1 c2 c3 c4 c5 with
    | succ _ => rw [h0] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [h0] at h
      cases h1 : normSq96N .s0 c1 (symRotW2 c2) (symRotW2 c3) (symRotW c4) (symRotW c5) with
      | succ _ => rw [h1] at h; exact False.elim (Nat.noConfusion h)
      | zero =>
        rw [h1] at h
        cases h2 : normSq96N .s0 (symRotW2 c1) c2 (symRotW c3) (symRotW c4) (symRotW2 c5) with
        | succ _ => rw [h2] at h; exact False.elim (Nat.noConfusion h)
        | zero =>
          rw [h2] at h
          cases h3 : normSq96N .s0 (symRotW2 c1) (symRotW c2) c3 (symRotW2 c4) (symRotW c5) with
          | succ _ => rw [h3] at h; exact False.elim (Nat.noConfusion h)
          | zero =>
            rw [h3] at h
            cases h4 : normSq96N .s0 (symRotW c1) (symRotW c2) (symRotW2 c3) c4 (symRotW2 c5) with
            | succ _ => rw [h4] at h; exact False.elim (Nat.noConfusion h)
            | zero =>
              rw [h4] at h
              exact ⟨⟨sym_normSq_16 .s0, sym_normSq_16 c1, sym_normSq_16 c2,
                      sym_normSq_16 c3, sym_normSq_16 c4, sym_normSq_16 c5⟩,
               inner6_col_unbiased (zovMul_conjOne_sym .s0) (zovMul_conjOne_sym c1) (zovMul_conjOne_sym c2)
                 (zovMul_conjOne_sym c3) (zovMul_conjOne_sym c4) (zovMul_conjOne_sym c5) h0,
               inner6_col_unbiased (zovMul_conjOne_sym .s0) (zovMul_conjOne_sym c1) (zovMul_conjW_sym c2)
                 (zovMul_conjW_sym c3) (zovMul_conjW2_sym c4) (zovMul_conjW2_sym c5) h1,
               inner6_col_unbiased (zovMul_conjOne_sym .s0) (zovMul_conjW_sym c1) (zovMul_conjOne_sym c2)
                 (zovMul_conjW2_sym c3) (zovMul_conjW2_sym c4) (zovMul_conjW_sym c5) h2,
               inner6_col_unbiased (zovMul_conjOne_sym .s0) (zovMul_conjW_sym c1) (zovMul_conjW2_sym c2)
                 (zovMul_conjOne_sym c3) (zovMul_conjW_sym c4) (zovMul_conjW2_sym c5) h3,
               inner6_col_unbiased (zovMul_conjOne_sym .s0) (zovMul_conjW2_sym c1) (zovMul_conjW2_sym c2)
                 (zovMul_conjW_sym c3) (zovMul_conjOne_sym c4) (zovMul_conjW_sym c5) h4,
               inner6_col_unbiased (zovMul_conjOne_sym .s0) (zovMul_conjW2_sym c1) (zovMul_conjW_sym c2)
                 (zovMul_conjW2_sym c3) (zovMul_conjW_sym c4) (zovMul_conjOne_sym c5) h⟩

theorem codes90_unbiased_0 : listAllN checkCodeUnbiasedN codes0 = 0 := Eq.refl 0
theorem codes90_unbiased_1 : listAllN checkCodeUnbiasedN codes1 = 0 := Eq.refl 0
theorem codes90_unbiased_2 : listAllN checkCodeUnbiasedN codes2 = 0 := Eq.refl 0
theorem codes90_unbiased_3 : listAllN checkCodeUnbiasedN codes3 = 0 := Eq.refl 0
theorem codes90_unbiased_4 : listAllN checkCodeUnbiasedN codes4 = 0 := Eq.refl 0
theorem codes90_unbiased_5 : listAllN checkCodeUnbiasedN codes5 = 0 := Eq.refl 0

theorem taoVariety90_all_unbiased :
    ∀ v, Mem v taoVariety90 → IsUnbiasedToPair zovOps taoS6 (zovNat 16) (zovNat 96) v := by
  intro v hv; let ⟨c, hc, heq⟩ := mem_map_iff codeToVec codes90 v hv; rw [heq]
  exact checkCodeUnbiasedN_sound
    (listAllN_mem codes90
      (listAllN_codes90 codes90_unbiased_0 codes90_unbiased_1 codes90_unbiased_2
                        codes90_unbiased_3 codes90_unbiased_4 codes90_unbiased_5) c hc)

/-- Exhaustive 90 x 90 = 8,100-pair scan running `kroneckerNonOrth64` directly (Input: 10x4b,
    Intermediate: 64b SWAR, Minimal Carry: 4x9b = 36b for N = 289^4, Output: 1b). -/
def scanAll8100Kronecker64 : Bool :=
  listAll (fun u => listAll (fun w => kroneckerCodeBool64 u w) codes90) codes90

theorem kron_0 : listAllN (fun u => listAllN (fun w => fastKronN u w) codes90) codes0 = 0 := Eq.refl 0
theorem kron_1 : listAllN (fun u => listAllN (fun w => fastKronN u w) codes90) codes1 = 0 := Eq.refl 0
theorem kron_2 : listAllN (fun u => listAllN (fun w => fastKronN u w) codes90) codes2 = 0 := Eq.refl 0
theorem kron_3 : listAllN (fun u => listAllN (fun w => fastKronN u w) codes90) codes3 = 0 := Eq.refl 0
theorem kron_4 : listAllN (fun u => listAllN (fun w => fastKronN u w) codes90) codes4 = 0 := Eq.refl 0
theorem kron_5 : listAllN (fun u => listAllN (fun w => fastKronN u w) codes90) codes5 = 0 := Eq.refl 0

theorem m5_scanAll8100Kronecker64_eq_true : scanAll8100Kronecker64 = true :=
  listAll_of_listAllN
    (fun u hu => listAll_of_listAllN (fun w hw => kroneckerCodeBool64_of_fastKronN u w hw) codes90 hu)
    codes90
    (listAllN_codes90 kron_0 kron_1 kron_2 kron_3 kron_4 kron_5)

theorem taoVariety90_no_orthogonal_pair :
    ∀ v1, Mem v1 taoVariety90 → ∀ v2, Mem v2 taoVariety90 → ¬ IsOrthogonalPair zovOps v1 v2 := by
  intro v1 hv1 v2 hv2
  let ⟨u, hu, he1⟩ := mem_map_iff codeToVec codes90 v1 hv1
  let ⟨w, hw, he2⟩ := mem_map_iff codeToVec codes90 v2 hv2
  rw [he1, he2]
  exact kroneckerCodeBool64_not_orth u w
    (listAll_mem codes90 (listAll_mem codes90 m5_scanAll8100Kronecker64_eq_true u hu) w hw)

/-- Flagship Theorem (OpenQuantumProblems/13 Hypothesis H3 `taoNoThird` Algebraic Core):
    All 90 Brierley-Weigert vectors in O^6 are unbiased to {I_6, S_6}, all 8,100 pairs are
    non-orthogonal even up to ring equivalence, and no third MUB exists on the variety. -/
theorem tao_s6_no_third_mub_on_brierley_weigert_variety :
    listLen taoVariety90 = 90 ∧
    (∀ v, Mem v taoVariety90 → IsUnbiasedToPair zovOps taoS6 (zovNat 16) (zovNat 96) v) ∧
    (∀ z0 z1 : Vec6 ZOmegaV,
      InVarietyUpToEqv zovOps taoVariety90 z0 →
      InVarietyUpToEqv zovOps taoVariety90 z1 →
      ¬ IsOrthogonalPair zovOps z0 z1) ∧
    (∀ (diagSq : ZOmegaV) (K : Mat6 ZOmegaV),
      ¬ IsThirdMubOnVariety zovOps taoVariety90 diagSq K) :=
  ⟨taoVariety90_len, taoVariety90_all_unbiased,
   fun _ _ hz0 hz1 => m1_no_orthogonal_pair_up_to_eqv zovOps zovEq_trans zovEq_symm inner6_zov_congr
     taoVariety90_no_orthogonal_pair hz0 hz1,
   fun diagSq K => m1_no_third_mub_on_variety zovOps zovEq_trans zovEq_symm inner6_zov_congr
     taoVariety90_no_orthogonal_pair diagSq K⟩

/-! ## 8. Ordered Radical Field `OrderedRadField` and Complex Extension `ComplexOver` -/

def ringNat {R : Type} (z o : R) (add : R → R → R) : Nat → R
  | 0 => z
  | 1 => o
  | n + 1 => add (ringNat z o add n) o

/-- Ordered field containing `sqrt(3)` and `sqrt(15)`, presented by an explicit positive cone `Pos`
    and the equality dichotomy `eq_zero_or_ne`, so that no proof needs excluded middle.
    Non-vacuity: Section 12 constructs the model `radFieldQ` on `Q(sqrt 3)(sqrt 5)` without axioms.
    The real numbers satisfy these hypotheses classically; that instance is not constructed here. -/
structure OrderedRadField (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  inv  : R → R
  s3   : R
  s15  : R
  Pos  : R → Prop
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  zero_add     : ∀ a, add zero a = a
  add_neg      : ∀ a, add a (neg a) = zero
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  one_mul      : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv      : ∀ {a}, a ≠ zero → mul a (inv a) = one
  s3_sq        : mul s3 s3 = ringNat zero one add 3
  s15_sq       : mul s15 s15 = ringNat zero one add 15
  pos_one      : Pos one
  not_pos_zero : ¬ Pos zero
  pos_add      : ∀ {a b}, Pos a → Pos b → Pos (add a b)
  pos_mul      : ∀ {a b}, Pos a → Pos b → Pos (mul a b)
  pos_sq       : ∀ {a}, a ≠ zero → Pos (mul a a)
  eq_zero_or_ne : ∀ a, a = zero ∨ a ≠ zero

def rNat {R : Type} (F : OrderedRadField R) (n : Nat) : R :=
  ringNat F.zero F.one F.add n

def rSub {R : Type} (F : OrderedRadField R) (a b : R) : R :=
  F.add a (F.neg b)

theorem rAdd_zero {R : Type} (F : OrderedRadField R) (a : R) : F.add a F.zero = a :=
  (F.add_comm a F.zero).trans (F.zero_add a)

theorem rNeg_add {R : Type} (F : OrderedRadField R) (a : R) : F.add (F.neg a) a = F.zero :=
  (F.add_comm (F.neg a) a).trans (F.add_neg a)

theorem rMul_one {R : Type} (F : OrderedRadField R) (a : R) : F.mul a F.one = a :=
  (F.mul_comm a F.one).trans (F.one_mul a)

theorem rRight_distrib {R : Type} (F : OrderedRadField R) (a b c : R) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm (F.add a b) c, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem rAdd_left_cancel {R : Type} (F : OrderedRadField R) {a b c : R}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, rNeg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem rAdd_right_cancel {R : Type} (F : OrderedRadField R) {a b c : R}
    (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact rAdd_left_cancel F h

theorem rMul_zero {R : Type} (F : OrderedRadField R) (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, rAdd_zero]
  exact rAdd_left_cancel F h

theorem rZero_mul {R : Type} (F : OrderedRadField R) (a : R) : F.mul F.zero a = F.zero :=
  (F.mul_comm F.zero a).trans (rMul_zero F a)

theorem rNeg_unique {R : Type} (F : OrderedRadField R) {a b : R}
    (h : F.add a b = F.zero) : b = F.neg a :=
  rAdd_left_cancel F (h.trans (F.add_neg a).symm)

theorem rNeg_zero {R : Type} (F : OrderedRadField R) : F.neg F.zero = F.zero :=
  (rNeg_unique F (F.zero_add F.zero)).symm

theorem rNeg_neg {R : Type} (F : OrderedRadField R) (a : R) : F.neg (F.neg a) = a :=
  (rNeg_unique F (rNeg_add F a)).symm

theorem rNeg_add_distrib {R : Type} (F : OrderedRadField R) (a b : R) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm; apply rNeg_unique F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), F.add_neg, rAdd_zero, F.add_neg]

theorem rMul_neg {R : Type} (F : OrderedRadField R) (a b : R) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply rNeg_unique F
  rw [← F.left_distrib, F.add_neg, rMul_zero]

theorem rNeg_mul {R : Type} (F : OrderedRadField R) (a b : R) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm (F.neg a) b, rMul_neg, F.mul_comm]

theorem rNeg_mul_neg {R : Type} (F : OrderedRadField R) (a b : R) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [rNeg_mul, rMul_neg, rNeg_neg]

theorem rSub_eq_zero_iff {R : Type} (F : OrderedRadField R) {a b : R} :
    rSub F a b = F.zero ↔ a = b :=
  ⟨fun h => rAdd_right_cancel F (by
      have h1 : F.add a (F.neg b) = F.zero := h
      rw [h1, F.add_neg]),
   fun h => by unfold rSub; rw [h, F.add_neg]⟩

theorem rEq_or_ne {R : Type} (F : OrderedRadField R) (a b : R) : a = b ∨ a ≠ b :=
  match F.eq_zero_or_ne (rSub F a b) with
  | Or.inl h => Or.inl ((rSub_eq_zero_iff F).mp h)
  | Or.inr h => Or.inr (fun heq => h ((rSub_eq_zero_iff F).mpr heq))

theorem rInv_mul {R : Type} (F : OrderedRadField R) {a : R} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one :=
  (F.mul_comm (F.inv a) a).trans (F.mul_inv ha)

theorem rMul_eq_zero {R : Type} (F : OrderedRadField R) {a b : R}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero :=
  match F.eq_zero_or_ne a with
  | Or.inl ha => Or.inl ha
  | Or.inr ha =>
    Or.inr (by
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, rInv_mul F ha, F.one_mul, rMul_zero] at h1
      exact h1)

theorem rMul_left_cancel {R : Type} (F : OrderedRadField R) {a b c : R}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, rInv_mul F ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem rMul_right_cancel {R : Type} (F : OrderedRadField R) {a b c : R}
    (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  rw [F.mul_comm a c, F.mul_comm b c] at h
  exact rMul_left_cancel F hc h

theorem rPos_ne_zero {R : Type} (F : OrderedRadField R) {a : R} (ha : F.Pos a) : a ≠ F.zero :=
  fun h => F.not_pos_zero (h ▸ ha)

theorem rPos_add_sq {R : Type} (F : OrderedRadField R) {p x : R} (hp : F.Pos p) :
    F.Pos (F.add p (F.mul x x)) :=
  match F.eq_zero_or_ne x with
  | Or.inl hx => by rw [hx, rMul_zero, rAdd_zero]; exact hp
  | Or.inr hx => F.pos_add hp (F.pos_sq hx)

theorem rSum_sq_eq_zero {R : Type} (F : OrderedRadField R) {a b : R}
    (h : F.add (F.mul a a) (F.mul b b) = F.zero) : a = F.zero ∧ b = F.zero :=
  match F.eq_zero_or_ne a with
  | Or.inl ha =>
    match F.eq_zero_or_ne b with
    | Or.inl hb => ⟨ha, hb⟩
    | Or.inr hb => by
      rw [ha, rMul_zero, F.zero_add] at h
      exact False.elim (rPos_ne_zero F (F.pos_sq hb) h)
  | Or.inr ha =>
    False.elim (rPos_ne_zero F (rPos_add_sq F (F.pos_sq ha)) h)

theorem rSq_eq_sq {R : Type} (F : OrderedRadField R) {a b : R}
    (h : F.mul a a = F.mul b b) : a = b ∨ a = F.neg b := by
  have h0 : F.mul (rSub F a b) (F.add a b) = F.zero := by
    unfold rSub
    rw [rRight_distrib, F.left_distrib, F.left_distrib, rNeg_mul, rNeg_mul,
        F.mul_comm b a, h, F.add_assoc, ← F.add_assoc (F.mul a b),
        F.add_neg, F.zero_add, F.add_neg]
  match rMul_eq_zero F h0 with
  | Or.inl h1 => exact Or.inl ((rSub_eq_zero_iff F).mp h1)
  | Or.inr h2 => exact Or.inr (rNeg_unique F ((F.add_comm b a).trans h2))

theorem rNat_succ {R : Type} (F : OrderedRadField R) :
    (n : Nat) → rNat F (n + 1) = F.add (rNat F n) F.one
  | 0 => (F.zero_add F.one).symm
  | _ + 1 => rfl

theorem rNat_add {R : Type} (F : OrderedRadField R) (a : Nat) :
    (b : Nat) → rNat F (a + b) = F.add (rNat F a) (rNat F b)
  | 0 => (rAdd_zero F (rNat F a)).symm
  | b + 1 => by
    change rNat F ((a + b) + 1) = F.add (rNat F a) (rNat F (b + 1))
    rw [rNat_succ, rNat_succ, rNat_add F a b, F.add_assoc]

theorem rNat_mul {R : Type} (F : OrderedRadField R) (a : Nat) :
    (b : Nat) → rNat F (a * b) = F.mul (rNat F a) (rNat F b)
  | 0 => (rMul_zero F (rNat F a)).symm
  | b + 1 => by
    have hmul : a * (b + 1) = a * b + a := rfl
    rw [hmul, rNat_add, rNat_succ, F.left_distrib, rMul_one, rNat_mul F a b]

theorem rNat_pos {R : Type} (F : OrderedRadField R) :
    (n : Nat) → F.Pos (rNat F (n + 1))
  | 0 => F.pos_one
  | n + 1 => by rw [rNat_succ]; exact F.pos_add (rNat_pos F n) F.pos_one

theorem rNat_succ_ne_zero {R : Type} (F : OrderedRadField R) (n : Nat) :
    rNat F (n + 1) ≠ F.zero :=
  rPos_ne_zero F (rNat_pos F n)

theorem rNat_inj {R : Type} (F : OrderedRadField R) :
    (a b : Nat) → rNat F a = rNat F b → a = b
  | 0 => fun b h => match b with
    | 0 => rfl
    | k + 1 => False.elim (rNat_succ_ne_zero F k h.symm)
  | a + 1 => fun b h => match b with
    | 0 => False.elim (rNat_succ_ne_zero F a h)
    | b' + 1 => by
      rw [rNat_succ, rNat_succ] at h
      exact congrArg Nat.succ (rNat_inj F a b' (rAdd_right_cancel F h))

/-- Complex numbers `a + b*i` over an ordered radical field `R`. -/
structure ComplexOver (R : Type) where
  re : R
  im : R

def cZero {R : Type} (F : OrderedRadField R) : ComplexOver R := ⟨F.zero, F.zero⟩
def cOne  {R : Type} (F : OrderedRadField R) : ComplexOver R := ⟨F.one, F.zero⟩
def cReal {R : Type} (F : OrderedRadField R) (x : R) : ComplexOver R := ⟨x, F.zero⟩
def cImag {R : Type} (F : OrderedRadField R) (y : R) : ComplexOver R := ⟨F.zero, y⟩
def cAdd  {R : Type} (F : OrderedRadField R) (u w : ComplexOver R) : ComplexOver R :=
  ⟨F.add u.re w.re, F.add u.im w.im⟩
def cNeg  {R : Type} (F : OrderedRadField R) (u : ComplexOver R) : ComplexOver R :=
  ⟨F.neg u.re, F.neg u.im⟩
def cSub  {R : Type} (F : OrderedRadField R) (u w : ComplexOver R) : ComplexOver R :=
  ⟨rSub F u.re w.re, rSub F u.im w.im⟩
def cScale {R : Type} (F : OrderedRadField R) (s : R) (u : ComplexOver R) : ComplexOver R :=
  ⟨F.mul s u.re, F.mul s u.im⟩
def cMul  {R : Type} (F : OrderedRadField R) (u w : ComplexOver R) : ComplexOver R :=
  ⟨rSub F (F.mul u.re w.re) (F.mul u.im w.im), F.add (F.mul u.re w.im) (F.mul u.im w.re)⟩
def cConj {R : Type} (F : OrderedRadField R) (u : ComplexOver R) : ComplexOver R :=
  ⟨u.re, F.neg u.im⟩
def cNormSq {R : Type} (F : OrderedRadField R) (u : ComplexOver R) : R :=
  F.add (F.mul u.re u.re) (F.mul u.im u.im)

def complexOps {R : Type} (F : OrderedRadField R) : StarRingOps (ComplexOver R) :=
  ⟨cZero F, cAdd F, cMul F, cConj F, Eq⟩

theorem cExt {R : Type} {u w : ComplexOver R} (hr : u.re = w.re) (hi : u.im = w.im) : u = w := by
  cases u; cases w; simp only at hr hi; rw [hr, hi]

theorem rS3_sq {R : Type} (F : OrderedRadField R) : F.mul F.s3 F.s3 = rNat F 3 := F.s3_sq
theorem rS15_sq {R : Type} (F : OrderedRadField R) : F.mul F.s15 F.s15 = rNat F 15 := F.s15_sq

theorem rS3_ne_zero {R : Type} (F : OrderedRadField R) : F.s3 ≠ F.zero := fun h =>
  rNat_succ_ne_zero F 2 (by rw [← rS3_sq F, h, rMul_zero])

theorem rS15_ne_zero {R : Type} (F : OrderedRadField R) : F.s15 ≠ F.zero := fun h =>
  rNat_succ_ne_zero F 14 (by rw [← rS15_sq F, h, rMul_zero])

theorem cNormSq_eq_elem {R : Type} (F : OrderedRadField R) (u : ComplexOver R) :
    normSqElem (complexOps F) u = cReal F (cNormSq F u) := by
  apply cExt
  · change F.add (F.mul u.re u.re) (F.neg (F.mul (F.neg u.im) u.im)) = F.add (F.mul u.re u.re) (F.mul u.im u.im)
    rw [rNeg_mul, rNeg_neg]
  · change F.add (F.mul u.re u.im) (F.mul (F.neg u.im) u.re) = F.zero
    rw [rNeg_mul, F.mul_comm u.im u.re, F.add_neg]

theorem cNormSq_eq_zero {R : Type} (F : OrderedRadField R) {u : ComplexOver R}
    (h : cNormSq F u = F.zero) : u = cZero F := by
  have ⟨hr, hi⟩ := rSum_sq_eq_zero F h
  exact cExt hr hi

theorem cNormSq_pos {R : Type} (F : OrderedRadField R) {u : ComplexOver R}
    (hu : u ≠ cZero F) : F.Pos (cNormSq F u) :=
  match F.eq_zero_or_ne u.re with
  | Or.inl hr =>
    match F.eq_zero_or_ne u.im with
    | Or.inl hi => False.elim (hu (cExt hr hi))
    | Or.inr hi => by unfold cNormSq; rw [hr, rMul_zero, F.zero_add]; exact F.pos_sq hi
  | Or.inr hr => rPos_add_sq F (F.pos_sq hr)

/-! ## 9. Polymorphic Polynomial Reflection (`PolyOps`, `PolyHom`, `Poly1`), `RadRing`, and `embedZov` -/

/-- Pure syntactic ring operations with `Nat`-valued equality (`0` = equal),
    completely independent of the target field `R` so reflected polynomial checks reduce by `rfl`. -/
structure PolyOps (A : Type) where
  z   : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  eqN : A → A → Nat

structure PolyHom {A R : Type} (ops : PolyOps A) (F : OrderedRadField R) where
  ev        : A → R
  ev_z      : ev ops.z = F.zero
  ev_add    : ∀ a b, ev (ops.add a b) = F.add (ev a) (ev b)
  ev_neg    : ∀ a, ev (ops.neg a) = F.neg (ev a)
  ev_mul    : ∀ a b, ev (ops.mul a b) = F.mul (ev a) (ev b)
  eqN_sound : ∀ a b, ops.eqN a b = 0 → ev a = ev b

def evalDiff {R : Type} (F : OrderedRadField R) (x : DiffNat) : R :=
  rSub F (rNat F x.pos) (rNat F x.neg)

theorem evalDiff_congr {R : Type} (F : OrderedRadField R) {x y : DiffNat}
    (h : diffEq x y) : evalDiff F x = evalDiff F y := by
  unfold evalDiff rSub
  have h1 : F.add (rNat F x.pos) (rNat F y.neg) = F.add (rNat F y.pos) (rNat F x.neg) := by
    rw [← rNat_add, ← rNat_add]; exact congrArg (rNat F) h
  have h2 := congrArg (fun t => F.add t (F.add (F.neg (rNat F x.neg)) (F.neg (rNat F y.neg)))) h1
  have tidy : ∀ a b c d : R,
      F.add (F.add a b) (F.add (F.neg c) (F.neg b)) = F.add a (F.neg c) := fun a b c _ => by
    rw [F.add_assoc a b, F.add_comm (F.neg c) (F.neg b), ← F.add_assoc b (F.neg b),
        F.add_neg, F.zero_add]
  have tidy2 : ∀ a b c : R,
      F.add (F.add a b) (F.add (F.neg b) (F.neg c)) = F.add a (F.neg c) := fun a b c => by
    rw [F.add_assoc a b, ← F.add_assoc b (F.neg b), F.add_neg, F.zero_add]
  rw [tidy (rNat F x.pos) (rNat F y.neg) (rNat F x.neg) (rNat F y.neg),
      tidy2 (rNat F y.pos) (rNat F x.neg) (rNat F y.neg)] at h2
  exact h2

theorem evalDiff_zero {R : Type} (F : OrderedRadField R) : evalDiff F dZero = F.zero := by
  unfold evalDiff dZero rSub rNat ringNat; rw [F.add_neg]

theorem evalDiff_add {R : Type} (F : OrderedRadField R) (x y : DiffNat) :
    evalDiff F (dAdd x y) = F.add (evalDiff F x) (evalDiff F y) := by
  unfold evalDiff dAdd rSub
  rw [rNat_add, rNat_add, rNeg_add_distrib, F.add_assoc, F.add_assoc]
  apply congrArg (F.add (rNat F x.pos))
  rw [← F.add_assoc (rNat F y.pos), F.add_comm (rNat F y.pos) (F.neg (rNat F x.neg)), F.add_assoc]

theorem evalDiff_neg {R : Type} (F : OrderedRadField R) (x : DiffNat) :
    evalDiff F (dNeg x) = F.neg (evalDiff F x) := by
  unfold evalDiff dNeg rSub
  rw [rNeg_add_distrib, rNeg_neg, F.add_comm]

theorem evalDiff_mul {R : Type} (F : OrderedRadField R) (x y : DiffNat) :
    evalDiff F (dMul x y) = F.mul (evalDiff F x) (evalDiff F y) := by
  unfold evalDiff dMul rSub
  rw [rNat_add, rNat_add, rNat_mul, rNat_mul, rNat_mul, rNat_mul,
      rNeg_add_distrib, rRight_distrib, F.left_distrib, F.left_distrib,
      rMul_neg, rNeg_mul, rNeg_mul_neg, F.add_assoc, F.add_assoc]
  apply congrArg (F.add (F.mul (rNat F x.pos) (rNat F y.pos)))
  rw [F.add_comm (F.mul (rNat F x.neg) (rNat F y.neg)), F.add_assoc,
      F.add_comm (F.neg (F.mul (rNat F x.neg) (rNat F y.pos))),
      ← F.add_assoc (F.neg (F.mul (rNat F x.pos) (rNat F y.neg)))]

theorem evalDiff_dAddP {R : Type} (F : OrderedRadField R) : (x y : DiffNat) →
    evalDiff F (dAddP x y) = F.add (evalDiff F x) (evalDiff F y)
  | ⟨ap, an⟩, ⟨bp, bn⟩ => evalDiff_add F ⟨ap, an⟩ ⟨bp, bn⟩

theorem evalDiff_dNegP {R : Type} (F : OrderedRadField R) : (x : DiffNat) →
    evalDiff F (dNegP x) = F.neg (evalDiff F x)
  | ⟨ap, an⟩ => evalDiff_neg F ⟨ap, an⟩

theorem evalDiff_dMulP {R : Type} (F : OrderedRadField R) : (x y : DiffNat) →
    evalDiff F (dMulP x y) = F.mul (evalDiff F x) (evalDiff F y)
  | ⟨ap, an⟩, ⟨bp, bn⟩ => evalDiff_mul F ⟨ap, an⟩ ⟨bp, bn⟩

def diffPOps : PolyOps DiffNat := ⟨dZero, dAddP, dNegP, dMulP, diffEqN⟩

def diffHom {R : Type} (F : OrderedRadField R) : PolyHom diffPOps F :=
  ⟨evalDiff F, evalDiff_zero F, evalDiff_dAddP F, evalDiff_dNegP F, evalDiff_dMulP F,
   fun _ _ h => evalDiff_congr F (diffEqN_sound h)⟩

/-! ### Univariate Polynomial Combinator `Poly1` (Stackable to Arbitrary Dimension) -/

def p1Add {A : Type} (ops : PolyOps A) : List A → List A → List A
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ops.add x y :: p1Add ops xs ys

def p1Neg {A : Type} (ops : PolyOps A) : List A → List A
  | [] => []
  | x :: xs => ops.neg x :: p1Neg ops xs

def p1Scale {A : Type} (ops : PolyOps A) (c : A) : List A → List A
  | [] => []
  | x :: xs => ops.mul c x :: p1Scale ops c xs

def p1Mul {A : Type} (ops : PolyOps A) : List A → List A → List A
  | [] => fun _ => []
  | x :: xs => fun ys => match ys with
    | [] => []
    | _ :: _ => p1Add ops (p1Scale ops x ys) (ops.z :: p1Mul ops xs ys)

def p1AllZeroN {A : Type} (ops : PolyOps A) : List A → Nat
  | [] => 0
  | x :: xs => match ops.eqN x ops.z with | 0 => p1AllZeroN ops xs | _ => 1

def p1EqN {A : Type} (ops : PolyOps A) : List A → List A → Nat
  | [], ys => p1AllZeroN ops ys
  | xs, [] => p1AllZeroN ops xs
  | x :: xs, y :: ys => match ops.eqN x y with | 0 => p1EqN ops xs ys | _ => 1

def p1Ops {A : Type} (ops : PolyOps A) : PolyOps (List A) :=
  ⟨[], p1Add ops, p1Neg ops, p1Mul ops, p1EqN ops⟩

def p1Eval {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) : List A → R
  | [] => F.zero
  | c :: cs => F.add (H.ev c) (F.mul x (p1Eval H x cs))

theorem p1Eval_add {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) :
    (p q : List A) → p1Eval H x (p1Add ops p q) = F.add (p1Eval H x p) (p1Eval H x q)
  | [], q => (F.zero_add (p1Eval H x q)).symm
  | a :: ps, [] => (rAdd_zero F (p1Eval H x (a :: ps))).symm
  | a :: ps, b :: qs => by
    unfold p1Add p1Eval
    rw [H.ev_add, p1Eval_add H x ps qs, F.left_distrib, F.add_assoc, F.add_assoc]
    apply congrArg (F.add (H.ev a))
    rw [← F.add_assoc (H.ev b), F.add_comm (H.ev b), F.add_assoc]

theorem p1Eval_neg {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) :
    (p : List A) → p1Eval H x (p1Neg ops p) = F.neg (p1Eval H x p)
  | [] => (rNeg_zero F).symm
  | a :: ps => by
    unfold p1Neg p1Eval
    rw [H.ev_neg, p1Eval_neg H x ps, rMul_neg, rNeg_add_distrib]

theorem p1Eval_scale {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) (c : A) :
    (p : List A) → p1Eval H x (p1Scale ops c p) = F.mul (H.ev c) (p1Eval H x p)
  | [] => (rMul_zero F (H.ev c)).symm
  | a :: ps => by
    unfold p1Scale p1Eval
    rw [H.ev_mul, p1Eval_scale H x c ps, F.left_distrib, ← F.mul_assoc,
        F.mul_comm x (H.ev c), F.mul_assoc]

theorem p1Eval_mul {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) :
    (p q : List A) → p1Eval H x (p1Mul ops p q) = F.mul (p1Eval H x p) (p1Eval H x q)
  | [] => fun q => (rZero_mul F (p1Eval H x q)).symm
  | a :: ps => fun q => match q with
    | [] => (rMul_zero F (p1Eval H x (a :: ps))).symm
    | b :: qs => by
      change p1Eval H x (p1Add ops (p1Scale ops a (b :: qs)) (ops.z :: p1Mul ops ps (b :: qs))) = _
      rw [p1Eval_add, p1Eval_scale]
      change F.add (F.mul (H.ev a) (p1Eval H x (b :: qs))) (F.add (H.ev ops.z) (F.mul x (p1Eval H x (p1Mul ops ps (b :: qs))))) =
             F.mul (F.add (H.ev a) (F.mul x (p1Eval H x ps))) (p1Eval H x (b :: qs))
      rw [H.ev_z, F.zero_add, p1Eval_mul H x ps (b :: qs), rRight_distrib, F.mul_assoc]

theorem p1AllZeroN_sound {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) :
    (p : List A) → p1AllZeroN ops p = 0 → p1Eval H x p = F.zero
  | [], _ => rfl
  | a :: ps, h => by
    unfold p1AllZeroN at h
    cases heq : ops.eqN a ops.z with
    | zero =>
      rw [heq] at h
      unfold p1Eval
      rw [H.eqN_sound a ops.z heq, H.ev_z, p1AllZeroN_sound H x ps h, rMul_zero, F.zero_add]
    | succ _ => rw [heq] at h; exact Nat.noConfusion h

theorem p1EqN_sound {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) :
    (p q : List A) → p1EqN ops p q = 0 → p1Eval H x p = p1Eval H x q
  | [], q, h => (p1AllZeroN_sound H x q h).symm
  | a :: ps, [], h => p1AllZeroN_sound H x (a :: ps) h
  | a :: ps, b :: qs, h => by
    unfold p1EqN at h
    cases heq : ops.eqN a b with
    | zero =>
      rw [heq] at h
      unfold p1Eval
      rw [H.eqN_sound a b heq, p1EqN_sound H x ps qs h]
    | succ _ => rw [heq] at h; exact Nat.noConfusion h

def poly1Hom {A R : Type} {ops : PolyOps A} {F : OrderedRadField R}
    (H : PolyHom ops F) (x : R) : PolyHom (p1Ops ops) F :=
  ⟨p1Eval H x, rfl, p1Eval_add H x, p1Eval_neg H x, p1Eval_mul H x, p1EqN_sound H x⟩

/-! ### Exact Integer Radical Ring `RadRing = Z[s3, s15]` (Basis: 1, s3, s15, s3*s15) -/

structure RadRing where
  c0 : DiffNat
  c1 : DiffNat
  c2 : DiffNat
  c3 : DiffNat

def radZero : RadRing := ⟨dZero, dZero, dZero, dZero⟩
def radNat (n : Nat) : RadRing := ⟨dPos n, dZero, dZero, dZero⟩
def radAdd : RadRing → RadRing → RadRing
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ => ⟨dAddP a0 b0, dAddP a1 b1, dAddP a2 b2, dAddP a3 b3⟩
def radNeg : RadRing → RadRing
  | ⟨a0, a1, a2, a3⟩ => ⟨dNegP a0, dNegP a1, dNegP a2, dNegP a3⟩
def radSub (x y : RadRing) : RadRing := radAdd x (radNeg y)
def radScale (k : Nat) : RadRing → RadRing
  | ⟨a0, a1, a2, a3⟩ => ⟨dScaleP k a0, dScaleP k a1, dScaleP k a2, dScaleP k a3⟩
def radMul : RadRing → RadRing → RadRing
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
  ⟨dAddP (dAddP (dMulP a0 b0) (dScaleP 3 (dMulP a1 b1)))
         (dAddP (dScaleP 15 (dMulP a2 b2)) (dScaleP 45 (dMulP a3 b3))),
   dAddP (dAddP (dMulP a0 b1) (dMulP a1 b0))
         (dAddP (dScaleP 15 (dMulP a2 b3)) (dScaleP 15 (dMulP a3 b2))),
   dAddP (dAddP (dMulP a0 b2) (dMulP a2 b0))
         (dAddP (dScaleP 3 (dMulP a1 b3)) (dScaleP 3 (dMulP a3 b1))),
   dAddP (dAddP (dMulP a0 b3) (dMulP a3 b0))
         (dAddP (dMulP a1 b2) (dMulP a2 b1))⟩

def radEqN : RadRing → RadRing → Nat
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    match diffEqN a0 b0 with
    | 0 => match diffEqN a1 b1 with
      | 0 => match diffEqN a2 b2 with
        | 0 => diffEqN a3 b3
        | _ => 1
      | _ => 1
    | _ => 1

def evalRad {R : Type} (F : OrderedRadField R) (x : RadRing) : R :=
  F.add (F.add (evalDiff F x.c0) (F.mul (evalDiff F x.c1) F.s3))
        (F.add (F.mul (evalDiff F x.c2) F.s15) (F.mul (evalDiff F x.c3) (F.mul F.s3 F.s15)))

theorem evalDiff_scale {R : Type} (F : OrderedRadField R) (k : Nat) (x : DiffNat) :
    evalDiff F (dScale k x) = F.mul (rNat F k) (evalDiff F x) := by
  unfold evalDiff dScale rSub
  rw [rNat_mul, rNat_mul, F.left_distrib, rMul_neg]

theorem evalDiff_dScaleP {R : Type} (F : OrderedRadField R) (k : Nat) : (x : DiffNat) →
    evalDiff F (dScaleP k x) = F.mul (rNat F k) (evalDiff F x)
  | ⟨ap, an⟩ => evalDiff_scale F k ⟨ap, an⟩

theorem evalRad_eqN {R : Type} (F : OrderedRadField R) {x y : RadRing}
    (h : radEqN x y = 0) : evalRad F x = evalRad F y := by
  cases x; cases y
  unfold radEqN at h; dsimp only at h
  cases h0 : diffEqN _ _ with
  | succ _ => rw [h0] at h; exact Nat.noConfusion h
  | zero =>
    rw [h0] at h
    cases h1 : diffEqN _ _ with
    | succ _ => rw [h1] at h; exact Nat.noConfusion h
    | zero =>
      rw [h1] at h
      cases h2 : diffEqN _ _ with
      | succ _ => rw [h2] at h; exact Nat.noConfusion h
      | zero =>
        rw [h2] at h
        unfold evalRad
        rw [evalDiff_congr F (diffEqN_sound h0), evalDiff_congr F (diffEqN_sound h1),
            evalDiff_congr F (diffEqN_sound h2), evalDiff_congr F (diffEqN_sound h)]

theorem evalRad_zero {R : Type} (F : OrderedRadField R) : evalRad F radZero = F.zero := by
  unfold evalRad radZero
  rw [evalDiff_zero, rZero_mul, rZero_mul, rZero_mul, F.zero_add, F.zero_add]

theorem evalRad_add {R : Type} (F : OrderedRadField R) (x y : RadRing) :
    evalRad F (radAdd x y) = F.add (evalRad F x) (evalRad F y) := by
  cases x; cases y
  unfold evalRad radAdd
  rw [evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP,
      rRight_distrib, rRight_distrib, rRight_distrib]
  have swap4 : ∀ a b c d : R,
      F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := fun a b c d => by
    rw [F.add_assoc a b, F.add_assoc a c]
    apply congrArg (F.add a)
    rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]
  rw [swap4 (evalDiff F _), swap4 (F.mul (evalDiff F _) F.s15), swap4]

theorem evalRad_neg {R : Type} (F : OrderedRadField R) (x : RadRing) :
    evalRad F (radNeg x) = F.neg (evalRad F x) := by
  cases x
  unfold evalRad radNeg
  rw [evalDiff_dNegP, evalDiff_dNegP, evalDiff_dNegP, evalDiff_dNegP,
      rNeg_mul, rNeg_mul, rNeg_mul, rNeg_add_distrib, rNeg_add_distrib, rNeg_add_distrib]

theorem evalRad_scale {R : Type} (F : OrderedRadField R) (k : Nat) (x : RadRing) :
    evalRad F (radScale k x) = F.mul (rNat F k) (evalRad F x) := by
  cases x
  unfold evalRad radScale
  rw [evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP,
      F.left_distrib, F.left_distrib, F.left_distrib,
      F.mul_assoc, F.mul_assoc, F.mul_assoc]

theorem rAdd_swap4 {R : Type} (F : OrderedRadField R) (a b c d : R) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc a b, F.add_assoc a c]; apply congrArg (F.add a)
  rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]

theorem quad_ext_mul {R : Type} (F : OrderedRadField R) {r s : R} (hs : F.mul s s = r)
    (a0 a1 b0 b1 : R) :
    F.mul (F.add a0 (F.mul a1 s)) (F.add b0 (F.mul b1 s)) =
    F.add (F.add (F.mul a0 b0) (F.mul r (F.mul a1 b1)))
          (F.mul (F.add (F.mul a0 b1) (F.mul a1 b0)) s) := by
  rw [F.left_distrib, rRight_distrib, rRight_distrib, rRight_distrib,
      ← F.mul_assoc a0 b1 s, F.mul_assoc a1 s b0, F.mul_comm s b0, ← F.mul_assoc a1 b0 s,
      F.mul_assoc a1 s (F.mul b1 s), ← F.mul_assoc s b1 s, F.mul_comm s b1, F.mul_assoc b1 s s, hs,
      ← F.mul_assoc a1 b1 r, F.mul_comm (F.mul a1 b1) r,
      F.add_comm (F.mul (F.mul a0 b1) s) (F.mul r (F.mul a1 b1)), rAdd_swap4 F,
      F.add_comm (F.mul (F.mul a1 b0) s) (F.mul (F.mul a0 b1) s)]

theorem evalRad_decomp {R : Type} (F : OrderedRadField R) (x : RadRing) :
    evalRad F x =
    F.add (F.add (evalDiff F x.c0) (F.mul (evalDiff F x.c1) F.s3))
          (F.mul (F.add (evalDiff F x.c2) (F.mul (evalDiff F x.c3) F.s3)) F.s15) := by
  unfold evalRad
  rw [rRight_distrib, F.mul_assoc (evalDiff F x.c3) F.s3 F.s15]

theorem evalRad_mul {R : Type} (F : OrderedRadField R) (x y : RadRing) :
    evalRad F (radMul x y) = F.mul (evalRad F x) (evalRad F y) := by
  cases x with | mk xc0 xc1 xc2 xc3 =>
  cases y with | mk yc0 yc1 yc2 yc3 =>
  let a0 := evalDiff F xc0; let a1 := evalDiff F xc1; let a2 := evalDiff F xc2; let a3 := evalDiff F xc3
  let b0 := evalDiff F yc0; let b1 := evalDiff F yc1; let b2 := evalDiff F yc2; let b3 := evalDiff F yc3
  have h15x3 : F.mul (rNat F 15) (F.mul (rNat F 3) (F.mul a3 b3)) = F.mul (rNat F 45) (F.mul a3 b3) := by
    rw [← F.mul_assoc, ← rNat_mul]
  rw [evalRad_decomp F ⟨xc0, xc1, xc2, xc3⟩, evalRad_decomp F ⟨yc0, yc1, yc2, yc3⟩]
  dsimp only
  rw [quad_ext_mul F (rS15_sq F),
      quad_ext_mul F (rS3_sq F), quad_ext_mul F (rS3_sq F),
      quad_ext_mul F (rS3_sq F), quad_ext_mul F (rS3_sq F),
      F.left_distrib (rNat F 15), F.left_distrib (rNat F 15),
      ← F.mul_assoc (rNat F 15) (F.add _ _) F.s3, F.left_distrib (rNat F 15), h15x3,
      rAdd_swap4 F (F.add (F.mul a0 b0) (F.mul (rNat F 3) (F.mul a1 b1))),
      rAdd_swap4 F (F.add (F.mul a0 b2) (F.mul (rNat F 3) (F.mul a1 b3))),
      ← rRight_distrib F _ _ F.s3, ← rRight_distrib F _ _ F.s3]
  rw [evalRad_decomp]
  unfold radMul; dsimp only
  rw [evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP,
      evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP,
      evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP,
      evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP,
      evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP,
      evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP,
      evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP,
      evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP,
      evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP, evalDiff_dMulP]
  have s1 : F.add (F.add (F.mul a0 b2) (F.mul a2 b0)) (F.add (F.mul (rNat F 3) (F.mul a1 b3)) (F.mul (rNat F 3) (F.mul a3 b1))) =
            F.add (F.add (F.mul a0 b2) (F.mul (rNat F 3) (F.mul a1 b3))) (F.add (F.mul a2 b0) (F.mul (rNat F 3) (F.mul a3 b1))) :=
    rAdd_swap4 F _ _ _ _
  have s2 : F.add (F.add (F.mul a0 b3) (F.mul a3 b0)) (F.add (F.mul a1 b2) (F.mul a2 b1)) =
            F.add (F.add (F.mul a0 b3) (F.mul a1 b2)) (F.add (F.mul a2 b1) (F.mul a3 b0)) := by
    rw [rAdd_swap4 F, F.add_comm (F.mul a3 b0) (F.mul a2 b1)]
  change F.add (F.add _ (F.mul _ F.s3)) (F.mul (F.add _ (F.mul _ F.s3)) F.s15) = _
  rw [s1, s2]

/-! ### Exact Embedding `embedZov : ZOmegaV → ComplexOver R` and Zero-Axiom Injectivity -/

def cW {R : Type} (F : OrderedRadField R) : ComplexOver R :=
  ⟨F.mul (F.neg F.one) (F.inv (rNat F 2)), F.mul F.s3 (F.inv (rNat F 2))⟩

def cW2 {R : Type} (F : OrderedRadField R) : ComplexOver R :=
  ⟨F.mul (F.neg F.one) (F.inv (rNat F 2)), F.mul (F.neg F.s3) (F.inv (rNat F 2))⟩

def cV {R : Type} (F : OrderedRadField R) : ComplexOver R :=
  ⟨F.one, F.s15⟩

def embedZov {R : Type} (F : OrderedRadField R) (x : ZOmegaV) : ComplexOver R :=
  cAdd F
    (cAdd F (cReal F (evalDiff F x.a)) (cScale F (evalDiff F x.b) (cW F)))
    (cAdd F (cScale F (evalDiff F x.c) (cV F)) (cScale F (evalDiff F x.d) (cMul F (cW F) (cV F))))

def embedVec6 {R : Type} (F : OrderedRadField R) (v : Vec6 ZOmegaV) : Vec6 (ComplexOver R) :=
  ⟨embedZov F v.x0, embedZov F v.x1, embedZov F v.x2,
   embedZov F v.x3, embedZov F v.x4, embedZov F v.x5⟩

def embedMat6 {R : Type} (F : OrderedRadField R) (M : Mat6 ZOmegaV) : Mat6 (ComplexOver R) :=
  ⟨embedVec6 F M.c0, embedVec6 F M.c1, embedVec6 F M.c2,
   embedVec6 F M.c3, embedVec6 F M.c4, embedVec6 F M.c5⟩

def taoS6C {R : Type} (F : OrderedRadField R) : Mat6 (ComplexOver R) :=
  embedMat6 F taoS6

/-! #### Zero-Axiom Irrationality of `sqrt(5)` via Step-5 Structural Induction -/

theorem nat_mul5_add1_ne : (a b : Nat) → 5 * a + 1 ≠ 5 * b
  | 0, 0 => fun h => Nat.noConfusion h
  | 0, b + 1 => fun h => by
    have h1 : 1 = 5 * b + 5 := h
    exact Nat.noConfusion (Nat.succ.inj h1)
  | a + 1, 0 => fun h => Nat.noConfusion h
  | a + 1, b + 1 => fun h => by
    have h1 : (5 * a + 1) + 5 = 5 * b + 5 := by
      have ha : 5 * (a + 1) + 1 = (5 * a + 1) + 5 := by
        show 5 * a + 5 + 1 = 5 * a + 1 + 5
        rw [Nat.add_assoc, Nat.add_comm 5 1, ← Nat.add_assoc]
      rw [← ha]; exact h
    exact nat_mul5_add1_ne a b (natAddRightCancel 5 _ _ h1)

theorem nat_mul5_add4_ne : (a b : Nat) → 5 * a + 4 ≠ 5 * b
  | 0, 0 => fun h => Nat.noConfusion h
  | 0, b + 1 => fun h => by
    have h1 : 4 = 5 * b + 5 := h
    have h2 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h1)))
    exact Nat.noConfusion h2
  | a + 1, 0 => fun h => Nat.noConfusion h
  | a + 1, b + 1 => fun h => by
    have h1 : (5 * a + 4) + 5 = 5 * b + 5 := by
      have ha : 5 * (a + 1) + 4 = (5 * a + 4) + 5 := by
        show 5 * a + 5 + 4 = 5 * a + 4 + 5
        rw [Nat.add_assoc, Nat.add_comm 5 4, ← Nat.add_assoc]
      rw [← ha]; exact h
    exact nat_mul5_add4_ne a b (natAddRightCancel 5 _ _ h1)

theorem nat_mod5_decomp : (n : Nat) →
    ∃ q r, n = 5 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4)
  | 0 => ⟨0, 0, rfl, Or.inl rfl⟩
  | 1 => ⟨0, 1, rfl, Or.inr (Or.inl rfl)⟩
  | 2 => ⟨0, 2, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | 3 => ⟨0, 3, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | 4 => ⟨0, 4, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  | k + 5 =>
    let ⟨q, r, heq, hr⟩ := nat_mod5_decomp k
    ⟨q + 1, r, by
      have h1 : 5 * (q + 1) + r = (5 * q + r) + 5 := by
        show 5 * q + 5 + r = 5 * q + r + 5
        rw [Nat.add_assoc, Nat.add_comm 5 r, ← Nat.add_assoc]
      rw [h1, ← heq], hr⟩

theorem nat_mul5_cancel : (a b : Nat) → 5 * a = 5 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_mul5_cancel a b (natAddRightCancel 5 _ _ h))

theorem nat_sq_div5 {m k : Nat} (h : m * m = 5 * k) : ∃ q, m = 5 * q := by
  let ⟨q, r, hm, hr⟩ := nat_mod5_decomp m
  have hsq : (5 * q + r) * (5 * q + r) = 5 * (5 * (q * q) + 2 * (q * r)) + r * r := by
    rw [natAddMul, natMulAdd, natMulAdd]
    have t1 : 5 * q * (5 * q) = 5 * (5 * (q * q)) := by
      have p : (a b c : Nat) → a * (b * c) = (a * b) * c := fun a b c => by
        induction c with
        | zero => rfl
        | succ c ih => show a * (b * c + b) = (a * b) * c + a * b; rw [natMulAdd, ih]
      rw [← p 5 q (5 * q), p q 5 q, Nat.mul_comm q 5, ← p 5 q q]
    have t2 : 5 * q * r + r * (5 * q) = 5 * (2 * (q * r)) := by
      have p : (a b c : Nat) → a * (b * c) = (a * b) * c := fun a b c => by
        induction c with
        | zero => rfl
        | succ c ih => show a * (b * c + b) = (a * b) * c + a * b; rw [natMulAdd, ih]
      rw [Nat.mul_comm r (5 * q), ← p 5 q r, ← natMulAdd 5 (q * r) (q * r)]
      have h2 : (x : Nat) → 2 * x = x + x := fun x => by
        rw [Nat.mul_comm 2 x]; show x * 1 + x = x + x
        show (0 + x) + x = x + x; rw [Nat.zero_add]
      rw [h2 (q * r)]
    rw [Nat.add_assoc, ← Nat.add_assoc (5 * q * r), t2, t1, ← Nat.add_assoc, ← natMulAdd]
  rw [hm, hsq] at h
  cases hr with
  | inl h0 => rw [h0, Nat.add_zero] at hm; exact ⟨q, hm⟩
  | inr hr1 => cases hr1 with
    | inl h1 => rw [h1] at h; exact False.elim (nat_mul5_add1_ne _ _ h)
    | inr hr2 => cases hr2 with
      | inl h2 => rw [h2] at h; exact False.elim (nat_mul5_add4_ne _ _ h)
      | inr hr3 => cases hr3 with
        | inl h3 =>
          rw [h3] at h
          have h9 : 5 * (5 * (q * q) + 2 * (q * 3)) + 3 * 3 = 5 * (5 * (q * q) + 2 * (q * 3) + 1) + 4 := by
            show _ + 9 = 5 * _ + 5 + 4; rw [Nat.add_assoc]
          rw [h9] at h; exact False.elim (nat_mul5_add4_ne _ _ h)
        | inr h4 =>
          rw [h4] at h
          have h16 : 5 * (5 * (q * q) + 2 * (q * 4)) + 4 * 4 = 5 * (5 * (q * q) + 2 * (q * 4) + 3) + 1 := by
            show _ + 16 = 5 * _ + 15 + 1; rw [Nat.add_assoc]
          rw [h16] at h; exact False.elim (nat_mul5_add1_ne _ _ h)

theorem nat_sq_eq_5_sq_aux : (b : Nat) → ∀ m n : Nat, n ≤ b → m * m = 5 * (n * n) → n = 0
  | 0 => fun _ n hle _ => match n with | 0 => rfl | _ + 1 => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ _) hle)
  | b + 1 => fun m n hle h =>
    match n with
    | 0 => rfl
    | n' + 1 =>
      let ⟨q, hq⟩ := nat_sq_div5 h
      have hq5 : 5 * (q * q) = (n' + 1) * (n' + 1) := by
        have p : (5 * q) * (5 * q) = 5 * (5 * (q * q)) := by
          have assoc : (x y z : Nat) → x * (y * z) = (x * y) * z := fun x y z => by
            induction z with
            | zero => rfl
            | succ z ih => show x * (y * z + y) = (x * y) * z + x * y; rw [natMulAdd, ih]
          rw [← assoc 5 q (5 * q), assoc q 5 q, Nat.mul_comm q 5, ← assoc 5 q q]
        rw [hq, p] at h; exact nat_mul5_cancel _ _ h
      let ⟨p, hp⟩ := nat_sq_div5 hq5.symm
      have hp5 : q * q = 5 * (p * p) := by
        have pa : (5 * p) * (5 * p) = 5 * (5 * (p * p)) := by
          have assoc : (x y z : Nat) → x * (y * z) = (x * y) * z := fun x y z => by
            induction z with
            | zero => rfl
            | succ z ih => show x * (y * z + y) = (x * y) * z + x * y; rw [natMulAdd, ih]
          rw [← assoc 5 p (5 * p), assoc p 5 p, Nat.mul_comm p 5, ← assoc 5 p p]
        rw [hp, pa] at hq5; exact nat_mul5_cancel _ _ hq5
      have hp_le : p ≤ b := by
        cases p with
        | zero => exact Nat.zero_le b
        | succ p' =>
          have hge : ∀ k : Nat, k ≤ 5 * k := fun k => by
            induction k with
            | zero => exact Nat.le_refl 0
            | succ k ih =>
              have h1 : k + 1 ≤ 5 * k + 1 := Nat.add_le_add ih (Nat.le_refl 1)
              exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_refl (5 * k)) (by decide))
          have h5lt : p' + 1 < 5 * (p' + 1) := by
            show p' + 1 < 5 * p' + 5
            exact Nat.lt_of_le_of_lt (Nat.add_le_add (hge p') (Nat.le_refl 1))
              (Nat.add_lt_add_left (by decide) (5 * p'))
          rw [← hp] at h5lt
          exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h5lt hle)
      have hp0 : p = 0 := nat_sq_eq_5_sq_aux b q p hp_le hp5
      by rw [hp0] at hp; exact False.elim (Nat.noConfusion hp)

theorem nat_sq_eq_5_sq {m n : Nat} (h : m * m = 5 * (n * n)) : m = 0 ∧ n = 0 := by
  have hn : n = 0 := nat_sq_eq_5_sq_aux n m n (Nat.le_refl n) h
  rw [hn] at h
  cases m with
  | zero => exact ⟨rfl, hn⟩
  | succ m' => exact False.elim (Nat.noConfusion h)

theorem nat_add_sub_of_le : {a b : Nat} → a ≤ b → a + (b - a) = b
  | 0, b, _ => (Nat.zero_add (b - 0)).trans (Nat.sub_zero b)
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    change (a + 1) + (b - a) = b + 1
    rw [Nat.add_comm a 1, Nat.add_assoc 1 a (b - a),
        nat_add_sub_of_le (Nat.le_of_succ_le_succ h), Nat.add_comm 1 b]

theorem diff_abs_sq (x : DiffNat) :
    ∃ n : Nat, diffEq (dMul x x) (dPos (n * n)) ∧ (n = 0 → diffEq x dZero) := by
  cases Nat.lt_or_ge x.pos x.neg with
  | inl hlt =>
    let d := x.neg - x.pos
    have hd : x.pos + d = x.neg := nat_add_sub_of_le (Nat.le_of_lt hlt)
    have hxeq : diffEq x (dNegLit d) := by
      unfold diffEq dNegLit; rw [Nat.zero_add]; exact hd
    refine ⟨d, ?_, fun hd0 => by rw [hd0] at hxeq; exact hxeq⟩
    have hm := dMul_congr hxeq hxeq
    have hnn : diffEq (dMul (dNegLit d) (dNegLit d)) (dPos (d * d)) := by
      change (0 * 0 + d * d) + 0 = d * d + (0 * d + d * 0)
      rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    exact diffEq_trans hm hnn
  | inr hge =>
    let d := x.pos - x.neg
    have hd : x.neg + d = x.pos := nat_add_sub_of_le hge
    have hxeq : diffEq x (dPos d) := by
      unfold diffEq dPos; rw [Nat.add_zero, Nat.add_comm]; exact hd.symm
    refine ⟨d, ?_, fun hd0 => by rw [hd0] at hxeq; exact hxeq⟩
    have hm := dMul_congr hxeq hxeq
    have hpp : diffEq (dMul (dPos d) (dPos d)) (dPos (d * d)) := by
      change (d * d + 0 * 0) + 0 = d * d + (d * 0 + 0 * d)
      rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact diffEq_trans hm hpp

theorem evalDiff_pos {R : Type} (F : OrderedRadField R) (n : Nat) :
    evalDiff F (dPos n) = rNat F n := by
  change F.add (rNat F n) (F.neg F.zero) = rNat F n
  rw [rNeg_zero, rAdd_zero]

theorem diff_sq_eq_5_sq {R : Type} (F : OrderedRadField R) {x y : DiffNat}
    (h : F.mul (evalDiff F x) (evalDiff F x) =
         F.mul (rNat F 5) (F.mul (evalDiff F y) (evalDiff F y))) :
    diffEq x dZero ∧ diffEq y dZero := by
  let ⟨m, hm, hm0⟩ := diff_abs_sq x
  let ⟨n, hn, hn0⟩ := diff_abs_sq y
  have hx : F.mul (evalDiff F x) (evalDiff F x) = rNat F (m * m) := by
    rw [← evalDiff_mul, evalDiff_congr F hm, evalDiff_pos]
  have hy : F.mul (evalDiff F y) (evalDiff F y) = rNat F (n * n) := by
    rw [← evalDiff_mul, evalDiff_congr F hn, evalDiff_pos]
  rw [hx, hy, ← rNat_mul] at h
  have ⟨hzm, hzn⟩ := nat_sq_eq_5_sq (rNat_inj F _ _ h)
  exact ⟨hm0 hzm, hn0 hzn⟩

theorem evalDiff_sub {R : Type} (F : OrderedRadField R) (x y : DiffNat) :
    evalDiff F (dSub x y) = F.add (evalDiff F x) (F.neg (evalDiff F y)) := by
  change evalDiff F (dAdd x (dNeg y)) = _
  rw [evalDiff_add, evalDiff_neg]

theorem rMul2_inv2 {R : Type} (F : OrderedRadField R) (u : R) :
    F.mul (rNat F 2) (F.mul u (F.inv (rNat F 2))) = u := by
  rw [← F.mul_assoc, F.mul_comm (rNat F 2) u, F.mul_assoc, F.mul_inv (rNat_succ_ne_zero F 1), rMul_one]

theorem rMul2_inv2_mul {R : Type} (F : OrderedRadField R) (u v : R) :
    F.mul (rNat F 2) (F.mul u (F.mul v (F.inv (rNat F 2)))) = F.mul u v := by
  rw [← F.mul_assoc, F.mul_comm (rNat F 2) u, F.mul_assoc, rMul2_inv2]

theorem diff_eq_zero_of_eval {R : Type} (F : OrderedRadField R) {d : DiffNat}
    (h : evalDiff F d = F.zero) : diffEq d dZero := by
  have heq : F.mul (evalDiff F d) (evalDiff F d) =
      F.mul (rNat F 5) (F.mul (evalDiff F dZero) (evalDiff F dZero)) := by
    rw [h, evalDiff_zero, rMul_zero, rMul_zero]
  exact (diff_sq_eq_5_sq F heq).1

theorem embedZov_re_d_zero {R : Type} (F : OrderedRadField R) {x : ZOmegaV}
    (hre : (embedZov F x).re = F.zero) :
    diffEq (dSub (dAdd (dSub (dScale 2 x.a) x.b) (dScale 2 x.c)) x.d) dZero ∧ diffEq x.d dZero := by
  let a := evalDiff F x.a; let b := evalDiff F x.b
  let c := evalDiff F x.c; let d := evalDiff F x.d
  let xM : DiffNat := dSub (dAdd (dSub (dScale 2 x.a) x.b) (dScale 2 x.c)) x.d
  have hre2 : F.add (evalDiff F xM) (F.neg (F.mul d (F.mul F.s3 F.s15))) = F.zero := by
    have hmul := congrArg (F.mul (rNat F 2)) hre
    rw [rMul_zero] at hmul
    change F.mul (rNat F 2)
      (F.add (F.add a (F.mul b (F.mul (F.neg F.one) (F.inv (rNat F 2)))))
             (F.add (F.mul c F.one)
                    (F.mul d (F.add (F.mul (F.mul (F.neg F.one) (F.inv (rNat F 2))) F.one)
                                    (F.neg (F.mul (F.mul F.s3 (F.inv (rNat F 2))) F.s15)))))) = F.zero at hmul
    rw [rMul_one, rMul_one, F.mul_assoc F.s3 (F.inv (rNat F 2)) F.s15,
        F.mul_comm (F.inv (rNat F 2)) F.s15, ← F.mul_assoc F.s3 F.s15,
        F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
        rMul_neg, rMul_neg, rMul2_inv2_mul, rMul2_inv2_mul, rMul2_inv2_mul,
        rMul_neg, rMul_one, rMul_neg, rMul_one] at hmul
    unfold xM
    rw [evalDiff_sub, evalDiff_add, evalDiff_sub, evalDiff_scale, evalDiff_scale]
    rw [← F.add_assoc, ← F.add_assoc] at hmul
    rw [F.add_assoc (F.add (F.mul (rNat F 2) a) (F.neg b))] at hmul
    rw [← F.add_assoc (F.add (F.mul (rNat F 2) a) (F.neg b)) (F.mul (rNat F 2) c)] at hmul
    exact hmul
  have hM_eq : evalDiff F xM = F.mul d (F.mul F.s3 F.s15) := (rSub_eq_zero_iff F).mp hre2
  have hM_sq : F.mul (evalDiff F xM) (evalDiff F xM) =
      F.mul (rNat F 5) (F.mul (evalDiff F (dScale 3 x.d)) (evalDiff F (dScale 3 x.d))) := by
    rw [hM_eq, evalDiff_scale]
    have h45 : F.mul (F.mul F.s3 F.s15) (F.mul F.s3 F.s15) = rNat F 45 := by
      have hm : F.mul (rNat F 3) (rNat F 15) = rNat F 45 := (rNat_mul F 3 15).symm
      rw [← hm, ← rS3_sq F, ← rS15_sq F, F.mul_assoc, ← F.mul_assoc F.s15 F.s3,
          F.mul_comm F.s15 F.s3, F.mul_assoc F.s3 F.s15, ← F.mul_assoc]
    have h59 : F.mul (rNat F 5) (F.mul (rNat F 3) (rNat F 3)) = rNat F 45 := by
      rw [← rNat_mul, ← rNat_mul]
    rw [F.mul_assoc d, ← F.mul_assoc (F.mul F.s3 F.s15) d, F.mul_comm (F.mul F.s3 F.s15) d,
        F.mul_assoc d, h45, ← F.mul_assoc d, F.mul_comm (F.mul d d), ← h59,
        F.mul_assoc (rNat F 5), F.mul_assoc (rNat F 3) d,
        ← F.mul_assoc d (rNat F 3), F.mul_comm d (rNat F 3), F.mul_assoc (rNat F 3) d, ← F.mul_assoc (rNat F 3)]
  have ⟨hM0, h3d0⟩ := diff_sq_eq_5_sq F hM_sq
  have hdR : evalDiff F (dScale 3 x.d) = F.zero := (evalDiff_congr F h3d0).trans (evalDiff_zero F)
  rw [evalDiff_scale] at hdR
  have hdR0 : evalDiff F x.d = F.zero := match rMul_eq_zero F hdR with
    | Or.inl h3 => False.elim (rNat_succ_ne_zero F 2 h3)
    | Or.inr hz => hz
  exact ⟨hM0, diff_eq_zero_of_eval F hdR0⟩

theorem embedZov_eq_zero {R : Type} (F : OrderedRadField R) {x : ZOmegaV}
    (h : embedZov F x = cZero F) : zovEq x zovZero := by
  have h2 : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
  have ⟨hM0, hd0⟩ := embedZov_re_d_zero F (congrArg ComplexOver.re h)
  let b := evalDiff F x.b; let c := evalDiff F x.c; let d := evalDiff F x.d
  have hdR : d = F.zero := (evalDiff_congr F hd0).trans (evalDiff_zero F)
  have him2 : F.add (F.mul b F.s3) (F.mul (evalDiff F (dScale 2 x.c)) F.s15) = F.zero := by
    have him : (embedZov F x).im = F.zero := congrArg ComplexOver.im h
    have hmul := congrArg (F.mul (rNat F 2)) him
    rw [rMul_zero] at hmul
    change F.mul (rNat F 2)
      (F.add (F.add F.zero (F.mul b (F.mul F.s3 (F.inv (rNat F 2)))))
             (F.add (F.mul c F.s15)
                    (F.mul d (F.add (F.mul (F.mul (F.neg F.one) (F.inv (rNat F 2))) F.s15)
                                    (F.mul (F.mul F.s3 (F.inv (rNat F 2))) F.one))))) = F.zero at hmul
    rw [hdR, rZero_mul, rAdd_zero, F.zero_add, F.left_distrib, rMul2_inv2_mul,
        ← F.mul_assoc (rNat F 2) c] at hmul
    rw [evalDiff_scale]; exact hmul
  have hb_sq : F.mul (evalDiff F x.b) (evalDiff F x.b) =
      F.mul (rNat F 5) (F.mul (evalDiff F (dScale 2 x.c)) (evalDiff F (dScale 2 x.c))) := by
    have hbs : F.mul b F.s3 = F.neg (F.mul (evalDiff F (dScale 2 x.c)) F.s15) :=
      rNeg_unique F ((F.add_comm _ _).trans him2)
    have hsq := congrArg (fun t => F.mul t t) hbs
    rw [rNeg_mul_neg, F.mul_assoc b, ← F.mul_assoc F.s3 b, F.mul_comm F.s3 b,
        F.mul_assoc b F.s3, rS3_sq F, ← F.mul_assoc b, F.mul_comm (F.mul b b),
        F.mul_assoc (evalDiff F (dScale 2 x.c)), ← F.mul_assoc F.s15 (evalDiff F (dScale 2 x.c)),
        F.mul_comm F.s15 (evalDiff F (dScale 2 x.c)), F.mul_assoc (evalDiff F (dScale 2 x.c)) F.s15,
        rS15_sq F, ← F.mul_assoc (evalDiff F (dScale 2 x.c)),
        F.mul_comm (F.mul (evalDiff F (dScale 2 x.c)) (evalDiff F (dScale 2 x.c)))] at hsq
    rw [rNat_mul F 3 5, F.mul_assoc] at hsq
    exact rMul_left_cancel F (rNat_succ_ne_zero F 2) hsq
  have ⟨hb0, h2c0⟩ := diff_sq_eq_5_sq F hb_sq
  have hc0 : diffEq x.c dZero := by
    have hcR : evalDiff F (dScale 2 x.c) = F.zero := (evalDiff_congr F h2c0).trans (evalDiff_zero F)
    rw [evalDiff_scale] at hcR
    exact diff_eq_zero_of_eval F (match rMul_eq_zero F hcR with | Or.inl h2z => False.elim (h2 h2z) | Or.inr hz => hz)
  have ha0 : diffEq x.a dZero := by
    have haR : evalDiff F (dSub (dAdd (dSub (dScale 2 x.a) x.b) (dScale 2 x.c)) x.d) = F.zero :=
      (evalDiff_congr F hM0).trans (evalDiff_zero F)
    rw [evalDiff_sub, evalDiff_add, evalDiff_sub, evalDiff_scale, evalDiff_scale,
        (evalDiff_congr F hb0).trans (evalDiff_zero F),
        (evalDiff_congr F hc0).trans (evalDiff_zero F),
        (evalDiff_congr F hd0).trans (evalDiff_zero F),
        rNeg_zero, rMul_zero, rAdd_zero, rAdd_zero, rAdd_zero] at haR
    exact diff_eq_zero_of_eval F (match rMul_eq_zero F haR with | Or.inl h2z => False.elim (h2 h2z) | Or.inr hz => hz)
  exact ⟨ha0, hb0, hc0, hd0⟩

/-! ### Fast Reflected Polynomial Solvers `RExpr2` (2-var) and `RExpr5` (5-var) -/

inductive RExpr5 where
  | zero
  | one
  | nat (n : Nat)
  | v0 | v1 | v2 | v3 | v4
  | add (a b : RExpr5)
  | neg (a : RExpr5)
  | mul (a b : RExpr5)

def rSubE (a b : RExpr5) : RExpr5 := .add a (.neg b)
def rNatE (n : Nat) : RExpr5 := .nat n

def evalRExpr5 {R : Type} (F : OrderedRadField R) (x0 x1 x2 x3 x4 : R) : RExpr5 → R
  | .zero => F.zero
  | .one => F.one
  | .nat n => rNat F n
  | .v0 => x0 | .v1 => x1 | .v2 => x2 | .v3 => x3 | .v4 => x4
  | .add a b => F.add (evalRExpr5 F x0 x1 x2 x3 x4 a) (evalRExpr5 F x0 x1 x2 x3 x4 b)
  | .neg a => F.neg (evalRExpr5 F x0 x1 x2 x3 x4 a)
  | .mul a b => F.mul (evalRExpr5 F x0 x1 x2 x3 x4 a) (evalRExpr5 F x0 x1 x2 x3 x4 b)

def p2Ops := p1Ops (p1Ops diffPOps)
def p5Ops := p1Ops (p1Ops (p1Ops (p1Ops (p1Ops diffPOps))))

def comp2 : RExpr5 → List (List DiffNat)
  | .zero => []
  | .one => [[dPos 1]]
  | .nat n => [[dPos n]]
  | .v0 => [[dZero, dPos 1]]
  | .v1 => [[], [dPos 1]]
  | .v2 => [] | .v3 => [] | .v4 => []
  | .add a b => p2Ops.add (comp2 a) (comp2 b)
  | .neg a => p2Ops.neg (comp2 a)
  | .mul a b => p2Ops.mul (comp2 a) (comp2 b)

theorem eval_comp2 {R : Type} (F : OrderedRadField R) (x0 x1 : R) :
    (e : RExpr5) →
    (poly1Hom (poly1Hom (diffHom F) x0) x1).ev (comp2 e) = evalRExpr5 F x0 x1 F.zero F.zero F.zero e
  | .zero => rfl
  | .one => by
    change F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero)) (F.mul x1 F.zero) = F.one
    rw [evalDiff_pos, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero]; rfl
  | .nat n => by
    change F.add (F.add (evalDiff F (dPos n)) (F.mul x0 F.zero)) (F.mul x1 F.zero) = rNat F n
    rw [evalDiff_pos, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero]
  | .v0 => by
    change F.add (F.add (evalDiff F dZero) (F.mul x0 (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero))))
                 (F.mul x1 F.zero) = x0
    rw [evalDiff_zero, evalDiff_pos, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x0
  | .v1 => by
    change F.add F.zero (F.mul x1 (F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero)) (F.mul x1 F.zero))) = x1
    rw [evalDiff_pos, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x1
  | .v2 => rfl | .v3 => rfl | .v4 => rfl
  | .add a b => by
    unfold comp2 evalRExpr5 p2Ops
    rw [(poly1Hom (poly1Hom (diffHom F) x0) x1).ev_add, eval_comp2 F x0 x1 a, eval_comp2 F x0 x1 b]
  | .neg a => by
    unfold comp2 evalRExpr5 p2Ops
    rw [(poly1Hom (poly1Hom (diffHom F) x0) x1).ev_neg, eval_comp2 F x0 x1 a]
  | .mul a b => by
    unfold comp2 evalRExpr5 p2Ops
    rw [(poly1Hom (poly1Hom (diffHom F) x0) x1).ev_mul, eval_comp2 F x0 x1 a, eval_comp2 F x0 x1 b]

theorem poly2_eq {R : Type} (F : OrderedRadField R) (x0 x1 : R) (a b : RExpr5)
    (h : p2Ops.eqN (comp2 a) (comp2 b) = 0) :
    evalRExpr5 F x0 x1 F.zero F.zero F.zero a = evalRExpr5 F x0 x1 F.zero F.zero F.zero b := by
  rw [← eval_comp2 F x0 x1 a, ← eval_comp2 F x0 x1 b]
  exact (poly1Hom (poly1Hom (diffHom F) x0) x1).eqN_sound (comp2 a) (comp2 b) h

def comp5 : RExpr5 → List (List (List (List (List DiffNat))))
  | .zero => []
  | .one => [[[[[dPos 1]]]]]
  | .nat n => [[[[[dPos n]]]]]
  | .v0 => [[[[[dZero, dPos 1]]]]]
  | .v1 => [[[[[], [dPos 1]]]]]
  | .v2 => [[[[], [[dPos 1]]]]]
  | .v3 => [[[], [[[dPos 1]]]]]
  | .v4 => [[], [[[[dPos 1]]]]]
  | .add a b => p5Ops.add (comp5 a) (comp5 b)
  | .neg a => p5Ops.neg (comp5 a)
  | .mul a b => p5Ops.mul (comp5 a) (comp5 b)

theorem eval_comp5 {R : Type} (F : OrderedRadField R) (x0 x1 x2 x3 x4 : R) :
    (e : RExpr5) →
    (poly1Hom (poly1Hom (poly1Hom (poly1Hom (poly1Hom (diffHom F) x0) x1) x2) x3) x4).ev (comp5 e) =
    evalRExpr5 F x0 x1 x2 x3 x4 e
  | .zero => rfl
  | .one => by
    change F.add (F.add (F.add (F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero))
                                      (F.mul x1 F.zero))
                               (F.mul x2 F.zero))
                        (F.mul x3 F.zero))
                 (F.mul x4 F.zero) = F.one
    rw [evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero]; rfl
  | .nat n => by
    change F.add (F.add (F.add (F.add (F.add (evalDiff F (dPos n)) (F.mul x0 F.zero))
                                      (F.mul x1 F.zero))
                               (F.mul x2 F.zero))
                        (F.mul x3 F.zero))
                 (F.mul x4 F.zero) = rNat F n
    rw [evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero]
  | .v0 => by
    change F.add (F.add (F.add (F.add (F.add (evalDiff F dZero)
                                             (F.mul x0 (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero))))
                                      (F.mul x1 F.zero))
                               (F.mul x2 F.zero))
                        (F.mul x3 F.zero))
                 (F.mul x4 F.zero) = x0
    rw [evalDiff_zero, evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x0
  | .v1 => by
    change F.add (F.add (F.add (F.add F.zero
                                      (F.mul x1 (F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero)) (F.mul x1 F.zero))))
                               (F.mul x2 F.zero))
                        (F.mul x3 F.zero))
                 (F.mul x4 F.zero) = x1
    rw [evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x1
  | .v2 => by
    change F.add (F.add (F.add F.zero
                               (F.mul x2 (F.add (F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero))
                                                       (F.mul x1 F.zero))
                                                (F.mul x2 F.zero))))
                        (F.mul x3 F.zero))
                 (F.mul x4 F.zero) = x2
    rw [evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x2
  | .v3 => by
    change F.add (F.add F.zero
                        (F.mul x3 (F.add (F.add (F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero))
                                                       (F.mul x1 F.zero))
                                                (F.mul x2 F.zero))
                                         (F.mul x3 F.zero))))
                 (F.mul x4 F.zero) = x3
    rw [evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x3
  | .v4 => by
    change F.add F.zero
                 (F.mul x4 (F.add (F.add (F.add (F.add (F.add (evalDiff F (dPos 1)) (F.mul x0 F.zero))
                                                       (F.mul x1 F.zero))
                                                (F.mul x2 F.zero))
                                         (F.mul x3 F.zero))
                                  (F.mul x4 F.zero))) = x4
    rw [evalDiff_pos, rMul_zero, rMul_zero, rMul_zero, rMul_zero, rMul_zero,
        rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero, F.zero_add]
    exact rMul_one F x4
  | .add a b => by
    unfold comp5 evalRExpr5 p5Ops
    rw [(poly1Hom (poly1Hom (poly1Hom (poly1Hom (poly1Hom (diffHom F) x0) x1) x2) x3) x4).ev_add,
        eval_comp5 F x0 x1 x2 x3 x4 a, eval_comp5 F x0 x1 x2 x3 x4 b]
  | .neg a => by
    unfold comp5 evalRExpr5 p5Ops
    rw [(poly1Hom (poly1Hom (poly1Hom (poly1Hom (poly1Hom (diffHom F) x0) x1) x2) x3) x4).ev_neg,
        eval_comp5 F x0 x1 x2 x3 x4 a]
  | .mul a b => by
    unfold comp5 evalRExpr5 p5Ops
    rw [(poly1Hom (poly1Hom (poly1Hom (poly1Hom (poly1Hom (diffHom F) x0) x1) x2) x3) x4).ev_mul,
        eval_comp5 F x0 x1 x2 x3 x4 a, eval_comp5 F x0 x1 x2 x3 x4 b]

theorem poly5_eq {R : Type} (F : OrderedRadField R) (x0 x1 x2 x3 x4 : R) (a b : RExpr5)
    (h : p5Ops.eqN (comp5 a) (comp5 b) = 0) :
    evalRExpr5 F x0 x1 x2 x3 x4 a = evalRExpr5 F x0 x1 x2 x3 x4 b := by
  rw [← eval_comp5 F x0 x1 x2 x3 x4 a, ← eval_comp5 F x0 x1 x2 x3 x4 b]
  exact (poly1Hom (poly1Hom (poly1Hom (poly1Hom (poly1Hom (diffHom F) x0) x1) x2) x3) x4).eqN_sound
    (comp5 a) (comp5 b) h

/-! ## 10. Complex Field Algebra, `embedZov` Homomorphism, and Brierley-Weigert Completeness -/

theorem cAdd_assoc {R : Type} (F : OrderedRadField R) (a b c : ComplexOver R) :
    cAdd F (cAdd F a b) c = cAdd F a (cAdd F b c) :=
  cExt (F.add_assoc a.re b.re c.re) (F.add_assoc a.im b.im c.im)

theorem cAdd_comm {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cAdd F a b = cAdd F b a :=
  cExt (F.add_comm a.re b.re) (F.add_comm a.im b.im)

theorem cZero_add {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cAdd F (cZero F) a = a :=
  cExt (F.zero_add a.re) (F.zero_add a.im)

theorem cAdd_zero {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cAdd F a (cZero F) = a :=
  cExt (rAdd_zero F a.re) (rAdd_zero F a.im)

theorem cAdd_neg {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cAdd F a (cNeg F a) = cZero F :=
  cExt (F.add_neg a.re) (F.add_neg a.im)

theorem cOne_mul {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cMul F (cOne F) a = a := by
  apply cExt
  · change F.add (F.mul F.one a.re) (F.neg (F.mul F.zero a.im)) = a.re
    rw [F.one_mul, rZero_mul, rNeg_zero, rAdd_zero]
  · change F.add (F.mul F.one a.im) (F.mul F.zero a.re) = a.im
    rw [F.one_mul, rZero_mul, rAdd_zero]

theorem cMul_comm {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cMul F a b = cMul F b a := by
  apply cExt
  · change F.add (F.mul a.re b.re) (F.neg (F.mul a.im b.im)) =
           F.add (F.mul b.re a.re) (F.neg (F.mul b.im a.im))
    rw [F.mul_comm a.re b.re, F.mul_comm a.im b.im]
  · change F.add (F.mul a.re b.im) (F.mul a.im b.re) =
           F.add (F.mul b.re a.im) (F.mul b.im a.re)
    rw [F.mul_comm a.re b.im, F.mul_comm a.im b.re, F.add_comm]

theorem cMul_one {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cMul F a (cOne F) = a := (cMul_comm F a (cOne F)).trans (cOne_mul F a)

theorem cMul_zero {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cMul F a (cZero F) = cZero F := by
  apply cExt
  · change F.add (F.mul a.re F.zero) (F.neg (F.mul a.im F.zero)) = F.zero
    rw [rMul_zero, rMul_zero, rNeg_zero, F.zero_add]
  · change F.add (F.mul a.re F.zero) (F.mul a.im F.zero) = F.zero
    rw [rMul_zero, rMul_zero, F.zero_add]

theorem cZero_mul {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cMul F (cZero F) a = cZero F := (cMul_comm F (cZero F) a).trans (cMul_zero F a)

theorem cLeft_distrib {R : Type} (F : OrderedRadField R) (a b c : ComplexOver R) :
    cMul F a (cAdd F b c) = cAdd F (cMul F a b) (cMul F a c) := by
  have sw : ∀ p q r s : R, F.add (F.add p q) (F.add r s) = F.add (F.add p r) (F.add q s) := fun p q r s => by
    rw [F.add_assoc p q, F.add_assoc p r]; apply congrArg (F.add p)
    rw [← F.add_assoc q r s, F.add_comm q r, F.add_assoc r q s]
  apply cExt
  · change F.add (F.mul a.re (F.add b.re c.re)) (F.neg (F.mul a.im (F.add b.im c.im))) =
           F.add (F.add (F.mul a.re b.re) (F.neg (F.mul a.im b.im)))
                 (F.add (F.mul a.re c.re) (F.neg (F.mul a.im c.im)))
    rw [F.left_distrib, F.left_distrib, rNeg_add_distrib, sw]
  · change F.add (F.mul a.re (F.add b.im c.im)) (F.mul a.im (F.add b.re c.re)) =
           F.add (F.add (F.mul a.re b.im) (F.mul a.im b.re))
                 (F.add (F.mul a.re c.im) (F.mul a.im c.re))
    rw [F.left_distrib, F.left_distrib, sw]

theorem cRight_distrib {R : Type} (F : OrderedRadField R) (a b c : ComplexOver R) :
    cMul F (cAdd F a b) c = cAdd F (cMul F a c) (cMul F b c) := by
  rw [cMul_comm F (cAdd F a b) c, cLeft_distrib, cMul_comm F c a, cMul_comm F c b]

theorem cMul_assoc {R : Type} (F : OrderedRadField R) (a b c : ComplexOver R) :
    cMul F (cMul F a b) c = cMul F a (cMul F b c) := by
  have sw : ∀ p q r s : R, F.add (F.add p q) (F.add r s) = F.add (F.add p r) (F.add q s) := fun p q r s => by
    rw [F.add_assoc p q, F.add_assoc p r]; apply congrArg (F.add p)
    rw [← F.add_assoc q r s, F.add_comm q r, F.add_assoc r q s]
  apply cExt
  · change F.add (F.mul (F.add (F.mul a.re b.re) (F.neg (F.mul a.im b.im))) c.re)
                 (F.neg (F.mul (F.add (F.mul a.re b.im) (F.mul a.im b.re)) c.im)) =
           F.add (F.mul a.re (F.add (F.mul b.re c.re) (F.neg (F.mul b.im c.im))))
                 (F.neg (F.mul a.im (F.add (F.mul b.re c.im) (F.mul b.im c.re))))
    rw [rRight_distrib, rRight_distrib, F.left_distrib, F.left_distrib,
        rNeg_mul, rMul_neg, rNeg_add_distrib, rNeg_add_distrib,
        F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc,
        F.add_assoc, F.add_assoc]
    apply congrArg (F.add (F.mul a.re (F.mul b.re c.re)))
    rw [← F.add_assoc (F.neg (F.mul a.im (F.mul b.im c.re))),
        F.add_comm (F.neg (F.mul a.im (F.mul b.im c.re))) (F.neg (F.mul a.re (F.mul b.im c.im))),
        F.add_assoc, F.add_comm (F.neg (F.mul a.im (F.mul b.im c.re)))]
  · change F.add (F.mul (F.add (F.mul a.re b.re) (F.neg (F.mul a.im b.im))) c.im)
                 (F.mul (F.add (F.mul a.re b.im) (F.mul a.im b.re)) c.re) =
           F.add (F.mul a.re (F.add (F.mul b.re c.im) (F.mul b.im c.re)))
                 (F.mul a.im (F.add (F.mul b.re c.re) (F.neg (F.mul b.im c.im))))
    rw [rRight_distrib, rRight_distrib, F.left_distrib, F.left_distrib,
        rNeg_mul, rMul_neg, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc,
        F.add_assoc, F.add_assoc]
    apply congrArg (F.add (F.mul a.re (F.mul b.re c.im)))
    rw [← F.add_assoc (F.neg (F.mul a.im (F.mul b.im c.im))),
        F.add_comm (F.neg (F.mul a.im (F.mul b.im c.im))),
        F.add_assoc, F.add_comm (F.neg (F.mul a.im (F.mul b.im c.im)))]

theorem cMul_neg {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cMul F a (cNeg F b) = cNeg F (cMul F a b) := by
  apply cExt
  · change F.add (F.mul a.re (F.neg b.re)) (F.neg (F.mul a.im (F.neg b.im))) =
           F.neg (F.add (F.mul a.re b.re) (F.neg (F.mul a.im b.im)))
    rw [rMul_neg, rMul_neg, rNeg_add_distrib]
  · change F.add (F.mul a.re (F.neg b.im)) (F.mul a.im (F.neg b.re)) =
           F.neg (F.add (F.mul a.re b.im) (F.mul a.im b.re))
    rw [rMul_neg, rMul_neg, rNeg_add_distrib]

theorem cNeg_mul {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cMul F (cNeg F a) b = cNeg F (cMul F a b) := by
  rw [cMul_comm, cMul_neg, cMul_comm]

theorem cConj_conj {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cConj F (cConj F a) = a := cExt rfl (rNeg_neg F a.im)

theorem cConj_add {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cConj F (cAdd F a b) = cAdd F (cConj F a) (cConj F b) :=
  cExt rfl (rNeg_add_distrib F a.im b.im)

theorem cConj_neg {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cConj F (cNeg F a) = cNeg F (cConj F a) := cExt rfl rfl

theorem cConj_mul {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cConj F (cMul F a b) = cMul F (cConj F a) (cConj F b) := by
  apply cExt
  · change F.add (F.mul a.re b.re) (F.neg (F.mul a.im b.im)) =
           F.add (F.mul a.re b.re) (F.neg (F.mul (F.neg a.im) (F.neg b.im)))
    rw [rNeg_mul_neg]
  · change F.neg (F.add (F.mul a.re b.im) (F.mul a.im b.re)) =
           F.add (F.mul a.re (F.neg b.im)) (F.mul (F.neg a.im) b.re)
    rw [rNeg_add_distrib, rMul_neg, rNeg_mul]

theorem cScale_eq_cReal_mul {R : Type} (F : OrderedRadField R) (s : R) (a : ComplexOver R) :
    cScale F s a = cMul F (cReal F s) a := by
  apply cExt
  · change F.mul s a.re = F.add (F.mul s a.re) (F.neg (F.mul F.zero a.im))
    rw [rZero_mul, rNeg_zero, rAdd_zero]
  · change F.mul s a.im = F.add (F.mul s a.im) (F.mul F.zero a.re)
    rw [rZero_mul, rAdd_zero]

theorem cReal_add {R : Type} (F : OrderedRadField R) (a b : R) :
    cReal F (F.add a b) = cAdd F (cReal F a) (cReal F b) :=
  cExt rfl (F.zero_add F.zero).symm

theorem cReal_mul {R : Type} (F : OrderedRadField R) (a b : R) :
    cReal F (F.mul a b) = cMul F (cReal F a) (cReal F b) := by
  rw [← cScale_eq_cReal_mul]; exact cExt rfl (rMul_zero F a).symm

theorem cReal_inj {R : Type} (F : OrderedRadField R) {a b : R}
    (h : cReal F a = cReal F b) : a = b := congrArg ComplexOver.re h

theorem cNormSq_mul {R : Type} (F : OrderedRadField R) (a b : ComplexOver R) :
    cNormSq F (cMul F a b) = F.mul (cNormSq F a) (cNormSq F b) := by
  apply cReal_inj F
  rw [cReal_mul, ← cNormSq_eq_elem, ← cNormSq_eq_elem, ← cNormSq_eq_elem]
  change cMul F (cConj F (cMul F a b)) (cMul F a b) =
         cMul F (cMul F (cConj F a) a) (cMul F (cConj F b) b)
  rw [cConj_mul, cMul_assoc, ← cMul_assoc F (cConj F b) a b, cMul_comm F (cConj F b) a,
      cMul_assoc F a (cConj F b) b, ← cMul_assoc]

theorem cNormSq_conj {R : Type} (F : OrderedRadField R) (a : ComplexOver R) :
    cNormSq F (cConj F a) = cNormSq F a := by
  unfold cNormSq cConj; simp only; rw [rNeg_mul_neg]

theorem cMul_eq_zero {R : Type} (F : OrderedRadField R) {a b : ComplexOver R}
    (h : cMul F a b = cZero F) : a = cZero F ∨ b = cZero F := by
  have hn : cNormSq F (cMul F a b) = F.zero := by
    rw [h]; unfold cNormSq cZero; simp only; rw [rMul_zero, F.zero_add]
  rw [cNormSq_mul] at hn
  match rMul_eq_zero F hn with
  | Or.inl ha => exact Or.inl (cNormSq_eq_zero F ha)
  | Or.inr hb => exact Or.inr (cNormSq_eq_zero F hb)

theorem cMul_left_cancel {R : Type} (F : OrderedRadField R) {a b c : ComplexOver R}
    (ha : a ≠ cZero F) (h : cMul F a b = cMul F a c) : b = c := by
  have hd : cMul F a (cSub F b c) = cZero F := by
    have hsub : cSub F b c = cAdd F b (cNeg F c) := rfl
    rw [hsub, cLeft_distrib, cMul_neg, h, cAdd_neg]
  match cMul_eq_zero F hd with
  | Or.inl ha0 => exact False.elim (ha ha0)
  | Or.inr hbc =>
    exact cExt ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.re hbc))
               ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.im hbc))

/-! ### Cube-Root & `embedZov` Star-Ring Homomorphism Properties -/

theorem cW_sq {R : Type} (F : OrderedRadField R) :
    cMul F (cW F) (cW F) = cAdd F (cNeg F (cOne F)) (cNeg F (cW F)) := by
  have h2 : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
  have h2i : F.mul (rNat F 2) (F.inv (rNat F 2)) = F.one := F.mul_inv h2
  have h4 : rNat F 4 ≠ F.zero := rNat_succ_ne_zero F 3
  have h4eq : rNat F 4 = F.mul (rNat F 2) (rNat F 2) := rNat_mul F 2 2
  have clear4 : ∀ a b : R, F.mul (rNat F 4) a = F.mul (rNat F 4) b → a = b := fun _ _ h => rMul_left_cancel F h4 h
  have c2 : ∀ u : R, F.mul (rNat F 2) (F.mul u (F.inv (rNat F 2))) = u := fun u => by
    rw [← F.mul_assoc, F.mul_comm (rNat F 2) u, F.mul_assoc, h2i, rMul_one]
  apply cExt
  · apply clear4
    change F.mul (rNat F 4)
        (F.add (F.mul (F.mul (F.neg F.one) (F.inv (rNat F 2))) (F.mul (F.neg F.one) (F.inv (rNat F 2))))
               (F.neg (F.mul (F.mul F.s3 (F.inv (rNat F 2))) (F.mul F.s3 (F.inv (rNat F 2)))))) =
      F.mul (rNat F 4) (F.add (F.neg F.one) (F.neg (F.mul (F.neg F.one) (F.inv (rNat F 2)))))
    rw [h4eq, F.left_distrib, F.left_distrib, rMul_neg, rMul_neg, rMul_neg,
        F.mul_assoc (rNat F 2) (rNat F 2), F.mul_assoc (rNat F 2) (rNat F 2),
        F.mul_assoc (rNat F 2) (rNat F 2), F.mul_assoc (rNat F 2) (rNat F 2)]
    have m22 : ∀ u v : R,
        F.mul (rNat F 2) (F.mul (rNat F 2) (F.mul (F.mul u (F.inv (rNat F 2))) (F.mul v (F.inv (rNat F 2))))) =
        F.mul u v := fun u v => by
      rw [← F.mul_assoc (rNat F 2) (F.mul u (F.inv (rNat F 2))), c2 u,
          ← F.mul_assoc (rNat F 2) u, F.mul_comm (rNat F 2) u, F.mul_assoc u, c2 v]
    rw [m22, m22, rNeg_mul_neg, F.one_mul, rS3_sq F, c2, rMul_neg, rNeg_neg, rMul_one]
    exact poly2_eq F F.one F.zero
      (rSubE .one (rNatE 3))
      (.add (.neg (.mul (rNatE 2) (rNatE 2))) (rNatE 2)) rfl
  · apply clear4
    change F.mul (rNat F 4)
        (F.add (F.mul (F.mul (F.neg F.one) (F.inv (rNat F 2))) (F.mul F.s3 (F.inv (rNat F 2))))
               (F.mul (F.mul F.s3 (F.inv (rNat F 2))) (F.mul (F.neg F.one) (F.inv (rNat F 2))))) =
      F.mul (rNat F 4) (F.add (F.neg F.zero) (F.neg (F.mul F.s3 (F.inv (rNat F 2)))))
    rw [rNeg_zero, F.zero_add, h4eq, F.left_distrib, rMul_neg,
        F.mul_assoc (rNat F 2) (rNat F 2), F.mul_assoc (rNat F 2) (rNat F 2),
        F.mul_assoc (rNat F 2) (rNat F 2)]
    have m22 : ∀ u v : R,
        F.mul (rNat F 2) (F.mul (rNat F 2) (F.mul (F.mul u (F.inv (rNat F 2))) (F.mul v (F.inv (rNat F 2))))) =
        F.mul u v := fun u v => by
      rw [← F.mul_assoc (rNat F 2) (F.mul u (F.inv (rNat F 2))), c2 u,
          ← F.mul_assoc (rNat F 2) u, F.mul_comm (rNat F 2) u, F.mul_assoc u, c2 v]
    rw [m22, m22, rNeg_mul, rMul_neg, F.one_mul, rMul_one, c2]
    exact poly2_eq F F.s3 F.zero
      (.add (.neg .v0) (.neg .v0)) (.neg (.mul (rNatE 2) .v0)) rfl

theorem cW_conj {R : Type} (F : OrderedRadField R) :
    cConj F (cW F) = cAdd F (cNeg F (cOne F)) (cNeg F (cW F)) := by
  have h2 : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
  have c2 : ∀ u : R, F.mul (rNat F 2) (F.mul u (F.inv (rNat F 2))) = u := fun u => by
    rw [← F.mul_assoc, F.mul_comm (rNat F 2) u, F.mul_assoc, F.mul_inv h2, rMul_one]
  apply cExt
  · apply rMul_left_cancel F h2
    change F.mul (rNat F 2) (F.mul (F.neg F.one) (F.inv (rNat F 2))) =
           F.mul (rNat F 2) (F.add (F.neg F.one) (F.neg (F.mul (F.neg F.one) (F.inv (rNat F 2)))))
    rw [c2, F.left_distrib, rMul_neg, rMul_neg, c2, rNeg_neg, rMul_one]
    exact poly2_eq F F.one F.zero (.neg .one) (.add (.neg (rNatE 2)) .one) rfl
  · change F.neg (F.mul F.s3 (F.inv (rNat F 2))) = F.add (F.neg F.zero) (F.neg (F.mul F.s3 (F.inv (rNat F 2))))
    rw [rNeg_zero, F.zero_add]

theorem cW2_eq_conj {R : Type} (F : OrderedRadField R) : cW2 F = cConj F (cW F) := by
  apply cExt; · rfl
  · change F.mul (F.neg F.s3) (F.inv (rNat F 2)) = F.neg (F.mul F.s3 (F.inv (rNat F 2)))
    exact rNeg_mul F F.s3 (F.inv (rNat F 2))

theorem cW_mul_cW2 {R : Type} (F : OrderedRadField R) : cMul F (cW F) (cW2 F) = cOne F := by
  rw [cW2_eq_conj, cMul_comm]
  have hn : cNormSq F (cW F) = F.one := by
    have h4 : rNat F 4 ≠ F.zero := rNat_succ_ne_zero F 3
    apply rMul_left_cancel F h4
    have h2 : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
    have c2 : ∀ u : R, F.mul (rNat F 2) (F.mul u (F.inv (rNat F 2))) = u := fun u => by
      rw [← F.mul_assoc, F.mul_comm (rNat F 2) u, F.mul_assoc, F.mul_inv h2, rMul_one]
    have m22 : ∀ u v : R,
        F.mul (rNat F 2) (F.mul (rNat F 2) (F.mul (F.mul u (F.inv (rNat F 2))) (F.mul v (F.inv (rNat F 2))))) =
        F.mul u v := fun u v => by
      rw [← F.mul_assoc (rNat F 2) (F.mul u (F.inv (rNat F 2))), c2 u,
          ← F.mul_assoc (rNat F 2) u, F.mul_comm (rNat F 2) u, F.mul_assoc u, c2 v]
    have h4eq : rNat F 4 = F.mul (rNat F 2) (rNat F 2) := rNat_mul F 2 2
    change F.mul (rNat F 4) (F.add (F.mul (F.mul (F.neg F.one) (F.inv (rNat F 2))) (F.mul (F.neg F.one) (F.inv (rNat F 2))))
                                   (F.mul (F.mul F.s3 (F.inv (rNat F 2))) (F.mul F.s3 (F.inv (rNat F 2))))) =
           F.mul (rNat F 4) F.one
    rw [h4eq, F.left_distrib, F.mul_assoc (rNat F 2) (rNat F 2), F.mul_assoc (rNat F 2) (rNat F 2),
        m22, m22, rNeg_mul_neg, F.one_mul, rS3_sq F, rMul_one]
    exact poly2_eq F F.one F.zero (.add .one (rNatE 3)) (.mul (rNatE 2) (rNatE 2)) rfl
  have he := cNormSq_eq_elem F (cW F)
  rw [hn] at he; exact he

theorem cV_sq {R : Type} (F : OrderedRadField R) :
    cMul F (cV F) (cV F) = cAdd F (cScale F (rNat F 2) (cV F)) (cNeg F (cReal F (rNat F 16))) := by
  apply cExt
  · change F.add (F.mul F.one F.one) (F.neg (F.mul F.s15 F.s15)) =
           F.add (F.mul (rNat F 2) F.one) (F.neg (rNat F 16))
    rw [F.one_mul, rMul_one, rS15_sq F]
    exact poly2_eq F F.one F.zero (rSubE .one (rNatE 15)) (rSubE (rNatE 2) (rNatE 16)) rfl
  · change F.add (F.mul F.one F.s15) (F.mul F.s15 F.one) = F.add (F.mul (rNat F 2) F.s15) (F.neg F.zero)
    rw [F.one_mul, rMul_one, rNeg_zero, rAdd_zero]
    exact poly2_eq F F.s15 F.zero (.add .v0 .v0) (.mul (rNatE 2) .v0) rfl

theorem cV_conj {R : Type} (F : OrderedRadField R) :
    cConj F (cV F) = cAdd F (cReal F (rNat F 2)) (cNeg F (cV F)) := by
  apply cExt
  · change F.one = F.add (rNat F 2) (F.neg F.one)
    exact poly2_eq F F.one F.zero .one (rSubE (rNatE 2) .one) rfl
  · change F.neg F.s15 = F.add F.zero (F.neg F.s15)
    rw [F.zero_add]

theorem cAdd_swap4 {R : Type} (F : OrderedRadField R) (p q r s : ComplexOver R) :
    cAdd F (cAdd F p q) (cAdd F r s) = cAdd F (cAdd F p r) (cAdd F q s) := by
  rw [cAdd_assoc, cAdd_assoc]; apply congrArg (cAdd F p)
  rw [← cAdd_assoc, cAdd_comm F q r, cAdd_assoc]

theorem cMul_left_comm {R : Type} (F : OrderedRadField R) (a b c : ComplexOver R) :
    cMul F a (cMul F b c) = cMul F b (cMul F a c) := by
  rw [← cMul_assoc, cMul_comm F a b, cMul_assoc]

theorem cConj_zero {R : Type} (F : OrderedRadField R) : cConj F (cZero F) = cZero F :=
  cExt rfl (rNeg_zero F)

theorem cConj_real {R : Type} (F : OrderedRadField R) (u : R) : cConj F (cReal F u) = cReal F u :=
  cExt rfl (rNeg_zero F)

theorem cConj_ne_zero {R : Type} (F : OrderedRadField R) {D : ComplexOver R}
    (hD : D ≠ cZero F) : cConj F D ≠ cZero F := fun hc =>
  hD (by have h1 := congrArg (cConj F) hc; rw [cConj_conj] at h1; exact h1.trans (cConj_zero F))

theorem cNormSq_zero {R : Type} (F : OrderedRadField R) : cNormSq F (cZero F) = F.zero := by
  unfold cNormSq cZero; simp only; rw [rMul_zero, F.zero_add]

theorem cNormSq_cW {R : Type} (F : OrderedRadField R) : cNormSq F (cW F) = F.one := by
  apply cReal_inj F; rw [← cNormSq_eq_elem]
  change cMul F (cConj F (cW F)) (cW F) = cOne F
  rw [← cW2_eq_conj, cMul_comm, cW_mul_cW2]

theorem cNormSq_cW2 {R : Type} (F : OrderedRadField R) : cNormSq F (cW2 F) = F.one := by
  rw [cW2_eq_conj, cNormSq_conj, cNormSq_cW]

theorem cW_mul_self {R : Type} (F : OrderedRadField R) : cMul F (cW F) (cW F) = cW2 F :=
  (cW_sq F).trans (cW_conj F).symm |>.trans (cW2_eq_conj F).symm

theorem cW2_mul_self {R : Type} (F : OrderedRadField R) : cMul F (cW2 F) (cW2 F) = cW F := by
  rw [cW2_eq_conj, ← cConj_mul, cW_mul_self, cW2_eq_conj, cConj_conj]

theorem cW_add_cW2 {R : Type} (F : OrderedRadField R) :
    cAdd F (cW2 F) (cW F) = cNeg F (cOne F) := by
  rw [cW2_eq_conj, cW_conj, cAdd_assoc, cAdd_comm F (cNeg F (cW F)) (cW F), cAdd_neg, cAdd_zero]

theorem cMul_conj_re_symm {R : Type} (F : OrderedRadField R) (X Y : ComplexOver R) :
    (cMul F (cConj F X) Y).re = (cMul F (cConj F Y) X).re := by
  have hc : cConj F (cMul F (cConj F Y) X) = cMul F (cConj F X) Y := by
    rw [cConj_mul, cConj_conj, cMul_comm]
  rw [← hc]; rfl

theorem cScale_mul_left {R : Type} (F : OrderedRadField R) (s : R) (A B : ComplexOver R) :
    cMul F (cScale F s A) B = cScale F s (cMul F A B) := by
  rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cMul_assoc]

theorem cScale_mul_right {R : Type} (F : OrderedRadField R) (s : R) (A B : ComplexOver R) :
    cMul F A (cScale F s B) = cScale F s (cMul F A B) := by
  rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cMul_left_comm]

theorem cScale_scale_nat {R : Type} (F : OrderedRadField R) (a b : Nat) (A : ComplexOver R) :
    cScale F (rNat F a) (cScale F (rNat F b) A) = cScale F (rNat F (a * b)) A := by
  rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, ← cMul_assoc, ← cReal_mul, rNat_mul]

theorem embedZov_zero {R : Type} (F : OrderedRadField R) : embedZov F zovZero = cZero F := by
  unfold embedZov zovZero
  rw [evalDiff_zero, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul]
  change cAdd F (cAdd F (cZero F) (cMul F (cZero F) _))
                (cAdd F (cMul F (cZero F) _) (cMul F (cZero F) _)) = cZero F
  rw [cZero_mul, cZero_mul, cZero_mul, cZero_add, cZero_add]

theorem embedZov_add {R : Type} (F : OrderedRadField R) (x y : ZOmegaV) :
    embedZov F (zovAdd x y) = cAdd F (embedZov F x) (embedZov F y) := by
  unfold embedZov zovAdd
  rw [evalDiff_add, evalDiff_add, evalDiff_add, evalDiff_add,
      cReal_add, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
      cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
      cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
      cReal_add, cReal_add, cReal_add,
      cRight_distrib, cRight_distrib, cRight_distrib,
      cAdd_swap4 F (cReal F (evalDiff F x.a)), cAdd_swap4 F (cMul F (cReal F (evalDiff F x.c)) (cV F)), cAdd_swap4]

theorem embedZov_dScale {R : Type} (F : OrderedRadField R) (s : DiffNat) (x : ZOmegaV) :
    embedZov F (zovDScale s x) = cScale F (evalDiff F s) (embedZov F x) := by
  unfold embedZov zovDScale
  rw [evalDiff_mul, evalDiff_mul, evalDiff_mul, evalDiff_mul,
      cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
      cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
      cReal_mul, cReal_mul, cReal_mul, cReal_mul,
      cMul_assoc, cMul_assoc, cMul_assoc,
      cLeft_distrib, cLeft_distrib, cLeft_distrib]

theorem cNeg_neg {R : Type} (F : OrderedRadField R) (u : ComplexOver R) :
    cNeg F (cNeg F u) = u := cExt (rNeg_neg F u.re) (rNeg_neg F u.im)

theorem cNeg_add_distrib {R : Type} (F : OrderedRadField R) (u v : ComplexOver R) :
    cNeg F (cAdd F u v) = cAdd F (cNeg F u) (cNeg F v) :=
  cExt (rNeg_add_distrib F u.re v.re) (rNeg_add_distrib F u.im v.im)

theorem cReal_neg {R : Type} (F : OrderedRadField R) (u : R) :
    cReal F (F.neg u) = cNeg F (cReal F u) := cExt rfl (rNeg_zero F).symm

theorem embedZov_unfold {R : Type} (F : OrderedRadField R) (x : ZOmegaV) :
    embedZov F x =
    cAdd F (cAdd F (cReal F (evalDiff F x.a)) (cMul F (cReal F (evalDiff F x.b)) (cW F)))
           (cAdd F (cMul F (cReal F (evalDiff F x.c)) (cV F))
                   (cMul F (cReal F (evalDiff F x.d)) (cMul F (cW F) (cV F)))) := by
  unfold embedZov
  rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul]

theorem embedZov_mulW {R : Type} (F : OrderedRadField R) (x : ZOmegaV) :
    embedZov F (zovMulW x) = cMul F (embedZov F x) (cW F) := by
  let A := cReal F (evalDiff F x.a); let B := cReal F (evalDiff F x.b)
  let C := cReal F (evalDiff F x.c); let D := cReal F (evalDiff F x.d)
  let W := cW F; let V := cV F
  rw [embedZov_unfold F (zovMulW x), embedZov_unfold F x]
  change cAdd F (cAdd F (cReal F (evalDiff F (dNeg x.b)))
                        (cMul F (cReal F (evalDiff F (dSub x.a x.b))) W))
                (cAdd F (cMul F (cReal F (evalDiff F (dNeg x.d))) V)
                        (cMul F (cReal F (evalDiff F (dSub x.c x.d))) (cMul F W V))) =
         cMul F (cAdd F (cAdd F A (cMul F B W)) (cAdd F (cMul F C V) (cMul F D (cMul F W V)))) W
  rw [evalDiff_neg, evalDiff_sub, evalDiff_neg, evalDiff_sub,
      cReal_neg, cReal_neg, cReal_add, cReal_add, cReal_neg, cReal_neg,
      cRight_distrib, cRight_distrib, cRight_distrib, cRight_distrib, cRight_distrib,
      cNeg_mul, cNeg_mul, cNeg_mul,
      cMul_assoc F B W W, cW_sq, cLeft_distrib, cMul_neg, cMul_neg, cMul_one,
      cMul_assoc F C V W, cMul_comm F V W,
      cMul_assoc F D (cMul F W V) W, cMul_assoc F W V W, cMul_comm F V W,
      ← cMul_assoc F W W V, cW_sq, cRight_distrib, cNeg_mul, cNeg_mul, cOne_mul,
      cLeft_distrib, cMul_neg, cMul_neg]
  have hL : cAdd F (cNeg F B) (cAdd F (cMul F A W) (cNeg F (cMul F B W))) =
      cAdd F (cMul F A W) (cAdd F (cNeg F B) (cNeg F (cMul F B W))) := by
    rw [← cAdd_assoc, cAdd_comm F (cNeg F B) (cMul F A W), cAdd_assoc]
  have hR : cAdd F (cNeg F (cMul F D V)) (cAdd F (cMul F C (cMul F W V)) (cNeg F (cMul F D (cMul F W V)))) =
      cAdd F (cMul F C (cMul F W V)) (cAdd F (cNeg F (cMul F D V)) (cNeg F (cMul F D (cMul F W V)))) := by
    rw [← cAdd_assoc, cAdd_comm F (cNeg F (cMul F D V)) (cMul F C (cMul F W V)), cAdd_assoc]
  exact congr (congrArg (cAdd F) hL) hR

theorem embedZov_mulV {R : Type} (F : OrderedRadField R) (x : ZOmegaV) :
    embedZov F (zovMulV x) = cMul F (embedZov F x) (cV F) := by
  let A := cReal F (evalDiff F x.a); let B := cReal F (evalDiff F x.b)
  let C := cReal F (evalDiff F x.c); let D := cReal F (evalDiff F x.d)
  let W := cW F; let V := cV F; let C2 := cReal F (rNat F 2); let C16 := cReal F (rNat F 16)
  rw [embedZov_unfold F (zovMulV x), embedZov_unfold F x]
  have hr : cMul F (cAdd F (cAdd F A (cMul F B W)) (cAdd F (cMul F C V) (cMul F D (cMul F W V)))) V =
      cAdd F (cAdd F (cMul F A V) (cMul F B (cMul F W V)))
             (cAdd F (cAdd F (cMul F (cMul F C2 C) V) (cNeg F (cMul F C16 C)))
                     (cAdd F (cMul F (cMul F C2 D) (cMul F W V)) (cNeg F (cMul F (cMul F C16 D) W)))) := by
    rw [cRight_distrib, cRight_distrib, cRight_distrib,
        cMul_assoc F B W V,
        cMul_assoc F C V V, cV_sq, cScale_eq_cReal_mul, cLeft_distrib, cMul_neg,
        ← cMul_assoc F C C2 V, cMul_comm F C C2, cMul_comm F C C16,
        cMul_assoc F D (cMul F W V) V, cMul_assoc F W V V, cV_sq, cScale_eq_cReal_mul,
        cLeft_distrib, cMul_neg, cLeft_distrib, cMul_neg,
        ← cMul_assoc F W C2 V, cMul_comm F W C2, cMul_assoc F C2 W V,
        ← cMul_assoc F D C2 (cMul F W V), cMul_comm F D C2,
        cMul_comm F W C16, ← cMul_assoc F D C16 W, cMul_comm F D C16]
  change cAdd F (cAdd F (cReal F (evalDiff F (dNeg (dScale 16 x.c))))
                        (cMul F (cReal F (evalDiff F (dNeg (dScale 16 x.d)))) W))
                (cAdd F (cMul F (cReal F (evalDiff F (dAdd x.a (dScale 2 x.c)))) V)
                        (cMul F (cReal F (evalDiff F (dAdd x.b (dScale 2 x.d)))) (cMul F W V))) =
         cMul F (cAdd F (cAdd F A (cMul F B W)) (cAdd F (cMul F C V) (cMul F D (cMul F W V)))) V
  rw [hr, evalDiff_neg, evalDiff_scale, evalDiff_neg, evalDiff_scale,
      evalDiff_add, evalDiff_scale, evalDiff_add, evalDiff_scale,
      cReal_neg, cReal_neg, cReal_mul, cReal_mul, cReal_add, cReal_add, cReal_mul, cReal_mul,
      cRight_distrib, cRight_distrib, cNeg_mul]
  change cAdd F (cAdd F (cNeg F (cMul F C16 C)) (cNeg F (cMul F (cMul F C16 D) W)))
                (cAdd F (cAdd F (cMul F A V) (cMul F (cMul F C2 C) V))
                        (cAdd F (cMul F B (cMul F W V)) (cMul F (cMul F C2 D) (cMul F W V)))) = _
  rw [cAdd_swap4 F (cMul F A V) (cMul F (cMul F C2 C) V),
      cAdd_comm F (cAdd F (cNeg F (cMul F C16 C)) _),
      cAdd_assoc F (cAdd F (cMul F A V) _),
      cAdd_swap4 F (cMul F (cMul F C2 C) V) (cMul F (cMul F C2 D) (cMul F W V))]

theorem embedZov_mul {R : Type} (F : OrderedRadField R) (x y : ZOmegaV) :
    embedZov F (zovMul x y) = cMul F (embedZov F x) (embedZov F y) := by
  unfold zovMul
  rw [embedZov_add, embedZov_add, embedZov_add,
      embedZov_dScale, embedZov_dScale, embedZov_dScale, embedZov_dScale,
      embedZov_mulW, embedZov_mulV, embedZov_mulW, embedZov_mulV,
      cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul]
  have hr : cMul F (embedZov F x) (embedZov F y) =
      cAdd F (cAdd F (cMul F (embedZov F x) (cReal F (evalDiff F y.a)))
                     (cMul F (embedZov F x) (cMul F (cReal F (evalDiff F y.b)) (cW F))))
             (cAdd F (cMul F (embedZov F x) (cMul F (cReal F (evalDiff F y.c)) (cV F)))
                     (cMul F (embedZov F x) (cMul F (cReal F (evalDiff F y.d)) (cMul F (cW F) (cV F))))) := by
    rw [embedZov_unfold F y, cLeft_distrib, cLeft_distrib, cLeft_distrib]
  rw [hr,
      cMul_comm F (cReal F (evalDiff F y.a)),
      cMul_comm F (cReal F (evalDiff F y.b)), cMul_assoc F (embedZov F x) (cW F),
      cMul_comm F (cW F) (cReal F (evalDiff F y.b)),
      cMul_comm F (cReal F (evalDiff F y.c)), cMul_assoc F (embedZov F x) (cV F),
      cMul_comm F (cV F) (cReal F (evalDiff F y.c)),
      cMul_comm F (cReal F (evalDiff F y.d)),
      cMul_assoc F (embedZov F x) (cV F) (cW F), cMul_comm F (cV F) (cW F),
      cMul_assoc F (embedZov F x) (cMul F (cW F) (cV F)),
      cMul_comm F (cMul F (cW F) (cV F)) (cReal F (evalDiff F y.d))]

theorem embedZov_conj_rhs {R : Type} (F : OrderedRadField R) (a b c d : R) :
    let A := cReal F a; let B := cReal F b; let C := cReal F c; let D := cReal F d
    let W := cW F; let V := cV F; let C2 := cReal F (rNat F 2)
    cConj F (cAdd F (cAdd F A (cMul F B W)) (cAdd F (cMul F C V) (cMul F D (cMul F W V)))) =
    cAdd F (cAdd F A (cAdd F (cNeg F B) (cNeg F (cMul F B W))))
           (cAdd F (cAdd F (cMul F C2 C) (cNeg F (cMul F C V)))
                   (cAdd F (cAdd F (cNeg F (cMul F C2 D)) (cNeg F (cMul F (cMul F C2 D) W)))
                           (cAdd F (cMul F D V) (cMul F D (cMul F W V))))) := by
  let A := cReal F a; let B := cReal F b; let C := cReal F c; let D := cReal F d
  let W := cW F; let V := cV F; let C2 := cReal F (rNat F 2)
  dsimp only
  rw [cConj_add, cConj_add, cConj_add, cConj_mul, cConj_mul, cConj_mul, cConj_mul,
      cConj_real, cConj_real, cConj_real, cConj_real, cW_conj, cV_conj]
  have h1 : cMul F (cAdd F (cNeg F (cOne F)) (cNeg F W)) (cAdd F C2 (cNeg F V)) =
      cAdd F (cAdd F (cNeg F C2) (cNeg F (cMul F C2 W))) (cAdd F V (cMul F W V)) := by
    rw [cLeft_distrib, cRight_distrib, cRight_distrib,
        cNeg_mul, cNeg_mul, cNeg_mul, cNeg_mul, cOne_mul, cMul_neg, cMul_neg,
        cNeg_neg, cNeg_neg, cOne_mul, cMul_comm F W C2]
  rw [h1, cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib,
      cMul_neg, cMul_neg, cMul_neg, cMul_neg, cMul_neg, cMul_one,
      cMul_comm F C C2, cMul_comm F D C2, ← cMul_assoc F D C2 W, cMul_comm F D C2]

theorem embedZov_conj {R : Type} (F : OrderedRadField R) (x : ZOmegaV) :
    embedZov F (zovConj x) = cConj F (embedZov F x) := by
  let A := cReal F (evalDiff F x.a); let B := cReal F (evalDiff F x.b)
  let C := cReal F (evalDiff F x.c); let D := cReal F (evalDiff F x.d)
  let W := cW F; let V := cV F; let C2 := cReal F (rNat F 2)
  rw [embedZov_unfold F (zovConj x), embedZov_unfold F x]
  change cAdd F (cAdd F (cReal F (evalDiff F (dSub (dAdd (dSub x.a x.b) (dScale 2 x.c)) (dScale 2 x.d))))
                        (cMul F (cReal F (evalDiff F (dNeg (dAdd x.b (dScale 2 x.d))))) W))
                (cAdd F (cMul F (cReal F (evalDiff F (dSub x.d x.c))) V)
                        (cMul F D (cMul F W V))) =
         cConj F (cAdd F (cAdd F A (cMul F B W)) (cAdd F (cMul F C V) (cMul F D (cMul F W V))))
  rw [embedZov_conj_rhs, evalDiff_sub, evalDiff_add, evalDiff_sub, evalDiff_scale, evalDiff_scale,
      evalDiff_neg, evalDiff_add, evalDiff_scale, evalDiff_sub,
      cReal_add, cReal_add, cReal_add, cReal_neg, cReal_neg, cReal_neg,
      cReal_mul, cReal_mul, cReal_add, cReal_mul, cReal_add, cReal_neg,
      cNeg_add_distrib, cRight_distrib, cRight_distrib, cNeg_mul, cNeg_mul, cNeg_mul]
  change cAdd F (cAdd F (cAdd F (cAdd F (cAdd F A (cNeg F B)) (cMul F C2 C)) (cNeg F (cMul F C2 D)))
                        (cAdd F (cNeg F (cMul F B W)) (cNeg F (cMul F (cMul F C2 D) W))))
                (cAdd F (cAdd F (cMul F D V) (cNeg F (cMul F C V))) (cMul F D (cMul F W V))) = _
  rw [← cAdd_assoc F A (cNeg F B) (cNeg F (cMul F B W)),
      cAdd_swap4 F (cMul F C2 C) (cNeg F (cMul F C V))
         (cAdd F (cNeg F (cMul F C2 D)) (cNeg F (cMul F (cMul F C2 D) W)))
         (cAdd F (cMul F D V) (cMul F D (cMul F W V))),
      cAdd_swap4 F (cAdd F A (cNeg F B)) (cNeg F (cMul F B W)),
      ← cAdd_assoc F (cAdd F A (cNeg F B)) (cMul F C2 C) (cAdd F (cNeg F (cMul F C2 D)) _),
      ← cAdd_assoc F (cAdd F (cAdd F A (cNeg F B)) (cMul F C2 C)) (cNeg F (cMul F C2 D)),
      cAdd_swap4 F (cAdd F (cAdd F (cAdd F A (cNeg F B)) (cMul F C2 C)) (cNeg F (cMul F C2 D)))
         (cNeg F (cMul F (cMul F C2 D) W)),
      ← cAdd_assoc F (cAdd F (cAdd F (cAdd F A (cNeg F B)) (cMul F C2 C)) (cNeg F (cMul F C2 D)))
                     (cNeg F (cMul F B W)) (cNeg F (cMul F (cMul F C2 D) W)),
      cAdd_assoc F (cAdd F (cAdd F (cAdd F (cAdd F A (cNeg F B)) (cMul F C2 C)) (cNeg F (cMul F C2 D)))
                           (cNeg F (cMul F B W)))
                   (cNeg F (cMul F (cMul F C2 D) W)),
      cAdd_comm F (cMul F D V) (cNeg F (cMul F C V)),
      cAdd_assoc F (cNeg F (cMul F C V)) (cMul F D V) (cMul F D (cMul F W V))]

theorem embedZov_inner6 {R : Type} (F : OrderedRadField R) (u w : Vec6 ZOmegaV) :
    embedZov F (inner6 zovOps u w) = inner6 (complexOps F) (embedVec6 F u) (embedVec6 F w) := by
  change embedZov F (zovAdd (zovAdd (zovAdd (zovAdd (zovAdd (zovAdd zovZero
    (zovMul (zovConj u.x0) w.x0)) (zovMul (zovConj u.x1) w.x1))
    (zovMul (zovConj u.x2) w.x2)) (zovMul (zovConj u.x3) w.x3))
    (zovMul (zovConj u.x4) w.x4)) (zovMul (zovConj u.x5) w.x5)) = _
  rw [embedZov_add, embedZov_add, embedZov_add, embedZov_add, embedZov_add, embedZov_add,
      embedZov_zero, embedZov_mul, embedZov_mul, embedZov_mul, embedZov_mul, embedZov_mul, embedZov_mul,
      embedZov_conj, embedZov_conj, embedZov_conj, embedZov_conj, embedZov_conj, embedZov_conj]
  rfl

/-! ### Walsh-Hadamard & Collinearity Reduction to the Symmetric Collapse System -/

theorem cNormSq_add {R : Type} (F : OrderedRadField R) (u w : ComplexOver R) :
    cNormSq F (cAdd F u w) =
    F.add (F.add (cNormSq F u) (cNormSq F w)) (F.mul (rNat F 2) (cMul F (cConj F u) w).re) := by
  change F.add (F.mul (F.add u.re w.re) (F.add u.re w.re)) (F.mul (F.add u.im w.im) (F.add u.im w.im)) =
         F.add (F.add (F.add (F.mul u.re u.re) (F.mul u.im u.im)) (F.add (F.mul w.re w.re) (F.mul w.im w.im)))
               (F.mul (rNat F 2) (F.add (F.mul u.re w.re) (F.neg (F.mul (F.neg u.im) w.im))))
  rw [rNeg_mul, rNeg_neg]
  exact poly5_eq F u.re u.im w.re w.im F.zero
    (.add (.mul (.add .v0 .v2) (.add .v0 .v2)) (.mul (.add .v1 .v3) (.add .v1 .v3)))
    (.add (.add (.add (.mul .v0 .v0) (.mul .v1 .v1)) (.add (.mul .v2 .v2) (.mul .v3 .v3)))
          (.mul (rNatE 2) (.add (.mul .v0 .v2) (.mul .v1 .v3)))) rfl

theorem cNormSq_sub {R : Type} (F : OrderedRadField R) (u w : ComplexOver R) :
    cNormSq F (cSub F u w) =
    F.add (F.add (cNormSq F u) (cNormSq F w)) (F.neg (F.mul (rNat F 2) (cMul F (cConj F u) w).re)) := by
  have hsub : cSub F u w = cAdd F u (cNeg F w) := rfl
  rw [hsub, cNormSq_add, cMul_neg]
  have hn : cNormSq F (cNeg F w) = cNormSq F w := by
    unfold cNormSq cNeg; simp only; rw [rNeg_mul_neg, rNeg_mul_neg]
  rw [hn]
  have hr : (cNeg F (cMul F (cConj F u) w)).re = F.neg (cMul F (cConj F u) w).re := rfl
  rw [hr, rMul_neg]

/-- 4-term Walsh-Hadamard real-part cancellation law (reused 3 times for WH0, WH1, WH2). -/
theorem wh4_re_zero {R : Type} (F : OrderedRadField R) {M a b c : ComplexOver R} {s : R}
    (h0 : cNormSq F (cAdd F (cAdd F M a) (cAdd F b c)) = s)
    (h1 : cNormSq F (cSub F (cAdd F M a) (cAdd F b c)) = s)
    (h2 : cNormSq F (cAdd F (cSub F M a) (cSub F b c)) = s)
    (h3 : cNormSq F (cSub F (cSub F M a) (cSub F b c)) = s) :
    F.add (cMul F (cConj F M) a).re (cMul F (cConj F b) c).re = F.zero := by
  have hp1 : F.add (cNormSq F (cAdd F (cAdd F M a) (cAdd F b c)))
                   (cNormSq F (cSub F (cAdd F M a) (cAdd F b c))) =
      F.mul (rNat F 2) (F.add (cNormSq F (cAdd F M a)) (cNormSq F (cAdd F b c))) := by
    rw [cNormSq_add, cNormSq_sub]
    exact poly5_eq F (cNormSq F (cAdd F M a)) (cNormSq F (cAdd F b c))
      (F.mul (rNat F 2) (cMul F (cConj F (cAdd F M a)) (cAdd F b c)).re) F.zero F.zero
      (.add (.add (.add .v0 .v1) .v2) (.add (.add .v0 .v1) (.neg .v2)))
      (.mul (rNatE 2) (.add .v0 .v1)) rfl
  have hp2 : F.add (cNormSq F (cAdd F (cSub F M a) (cSub F b c)))
                   (cNormSq F (cSub F (cSub F M a) (cSub F b c))) =
      F.mul (rNat F 2) (F.add (cNormSq F (cSub F M a)) (cNormSq F (cSub F b c))) := by
    rw [cNormSq_add F (cSub F M a) (cSub F b c), cNormSq_sub F (cSub F M a) (cSub F b c)]
    exact poly5_eq F (cNormSq F (cSub F M a)) (cNormSq F (cSub F b c))
      (F.mul (rNat F 2) (cMul F (cConj F (cSub F M a)) (cSub F b c)).re) F.zero F.zero
      (.add (.add (.add .v0 .v1) .v2) (.add (.add .v0 .v1) (.neg .v2)))
      (.mul (rNatE 2) (.add .v0 .v1)) rfl
  rw [h0, h1] at hp1; rw [h2, h3] at hp2
  have heq : F.add (cNormSq F (cAdd F M a)) (cNormSq F (cAdd F b c)) =
             F.add (cNormSq F (cSub F M a)) (cNormSq F (cSub F b c)) :=
    rMul_left_cancel F (rNat_succ_ne_zero F 1) (hp1.symm.trans hp2)
  rw [cNormSq_add, cNormSq_add, cNormSq_sub, cNormSq_sub] at heq
  have hzero : rSub F
      (F.add (F.add (F.add (cNormSq F M) (cNormSq F a)) (F.mul (rNat F 2) (cMul F (cConj F M) a).re))
             (F.add (F.add (cNormSq F b) (cNormSq F c)) (F.mul (rNat F 2) (cMul F (cConj F b) c).re)))
      (F.add (F.add (F.add (cNormSq F M) (cNormSq F a)) (F.neg (F.mul (rNat F 2) (cMul F (cConj F M) a).re)))
             (F.add (F.add (cNormSq F b) (cNormSq F c)) (F.neg (F.mul (rNat F 2) (cMul F (cConj F b) c).re)))) =
      F.zero := (rSub_eq_zero_iff F).mpr heq
  have h4 : F.mul (rNat F 4) (F.add (cMul F (cConj F M) a).re (cMul F (cConj F b) c).re) = F.zero := by
    rw [← hzero]
    exact poly5_eq F (F.add (cNormSq F M) (cNormSq F a)) (F.add (cNormSq F b) (cNormSq F c))
      (cMul F (cConj F M) a).re (cMul F (cConj F b) c).re F.zero
      (.mul (rNatE 4) (.add .v2 .v3))
      (rSubE (.add (.add .v0 (.mul (rNatE 2) .v2)) (.add .v1 (.mul (rNatE 2) .v3)))
             (.add (.add .v0 (.neg (.mul (rNatE 2) .v2))) (.add .v1 (.neg (.mul (rNatE 2) .v3))))) rfl
  match rMul_eq_zero F h4 with
  | Or.inl hz => exact False.elim (rNat_succ_ne_zero F 3 hz)
  | Or.inr hz => exact hz

/-- Pair Fourier decomposition (reused 3 times for pairs (0,1), (2,3), (4,5)). -/
theorem pair_split {R : Type} (F : OrderedRadField R) (u v : ComplexOver R) :
    let h2 := F.inv (rNat F 2)
    let S := cAdd F u v
    let d := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u v)
    cAdd F (cMul F (cW2 F) u) (cMul F (cW F) v) = cAdd F (cScale F (F.neg h2) S) d ∧
    cAdd F (cMul F (cW F) u) (cMul F (cW2 F) v) = cSub F (cScale F (F.neg h2) S) d := by
  intro h2 S d
  have cW_def : cW F = cAdd F (cReal F (F.neg h2)) (cImag F (F.mul F.s3 h2)) := by
    apply cExt
    · change F.mul (F.neg F.one) h2 = F.add (F.neg h2) F.zero
      rw [rNeg_mul, F.one_mul, rAdd_zero]
    · change F.mul F.s3 h2 = F.add F.zero (F.mul F.s3 h2); rw [F.zero_add]
  have cW2_def : cW2 F = cAdd F (cReal F (F.neg h2)) (cImag F (F.neg (F.mul F.s3 h2))) := by
    apply cExt
    · change F.mul (F.neg F.one) h2 = F.add (F.neg h2) F.zero
      rw [rNeg_mul, F.one_mul, rAdd_zero]
    · change F.mul (F.neg F.s3) h2 = F.add F.zero (F.neg (F.mul F.s3 h2))
      rw [rNeg_mul, F.zero_add]
  have negIm : cImag F (F.neg (F.mul F.s3 h2)) = cNeg F (cImag F (F.mul F.s3 h2)) :=
    cExt (rNeg_zero F).symm rfl
  constructor
  · change cAdd F (cMul F (cW2 F) u) (cMul F (cW F) v) =
           cAdd F (cScale F (F.neg h2) (cAdd F u v)) (cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cAdd F u (cNeg F v)))
    rw [cW_def, cW2_def, cRight_distrib, cRight_distrib,
        cScale_eq_cReal_mul, cLeft_distrib, cLeft_distrib, cMul_neg, negIm, cNeg_mul, cNeg_mul, cNeg_neg]
    have sw : ∀ p q r s : ComplexOver R,
        cAdd F (cAdd F p q) (cAdd F r s) = cAdd F (cAdd F p r) (cAdd F q s) := fun p q r s => by
      rw [cAdd_assoc, cAdd_assoc]; apply congrArg (cAdd F p)
      rw [← cAdd_assoc, cAdd_comm F q r, cAdd_assoc]
    rw [sw]
  · change cAdd F (cMul F (cW F) u) (cMul F (cW2 F) v) =
           cAdd F (cScale F (F.neg h2) (cAdd F u v)) (cNeg F (cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cAdd F u (cNeg F v))))
    rw [cW_def, cW2_def, cRight_distrib, cRight_distrib,
        cScale_eq_cReal_mul, cLeft_distrib, cLeft_distrib, cMul_neg, negIm, cNeg_mul, cNeg_mul, cNeg_neg,
        cNeg_add_distrib, cNeg_neg]
    have sw : ∀ p q r s : ComplexOver R,
        cAdd F (cAdd F p q) (cAdd F r s) = cAdd F (cAdd F p r) (cAdd F q s) := fun p q r s => by
      rw [cAdd_assoc, cAdd_assoc]; apply congrArg (cAdd F p)
      rw [← cAdd_assoc, cAdd_comm F q r, cAdd_assoc]
    rw [sw]

/-- Pair unit-circle orthogonality, norm conservation `3|S|^2 + 4|d|^2 = 12`, and linear recovery. -/
theorem pair_ortho_norm {R : Type} (F : OrderedRadField R) {u v : ComplexOver R}
    (hu : cNormSq F u = F.one) (hv : cNormSq F v = F.one) :
    let h2 := F.inv (rNat F 2)
    let S := cAdd F u v
    let d := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u v)
    (cMul F (cConj F S) d).im = F.zero ∧
    F.add (F.mul (rNat F 3) (cNormSq F S)) (F.mul (rNat F 4) (cNormSq F d)) = rNat F 12 ∧
    cScale F (F.mul (rNat F 2) F.s3) u = cAdd F (cScale F F.s3 S) (cMul F (cImag F (rNat F 2)) d) ∧
    cScale F (F.mul (rNat F 2) F.s3) v = cSub F (cScale F F.s3 S) (cMul F (cImag F (rNat F 2)) d) := by
  intro h2 S d
  have h2ne : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
  have h2i : F.mul (rNat F 2) h2 = F.one := F.mul_inv h2ne
  have c2 : ∀ x : R, F.mul (rNat F 2) (F.mul x h2) = x := fun x => by
    rw [← F.mul_assoc, F.mul_comm (rNat F 2) x, F.mul_assoc, h2i, rMul_one]
  -- 1) (S^* (u - v)).re = |u|^2 - |v|^2 = 0, so (S^* d).im = -(s3/2) * (S^* (u-v)).re = 0!
  have hre0 : (cMul F (cConj F S) (cSub F u v)).re = F.zero := by
    have heq : (cMul F (cConj F S) (cSub F u v)).re = rSub F (cNormSq F u) (cNormSq F v) := by
      change F.add (F.mul (F.add u.re v.re) (F.add u.re (F.neg v.re)))
                   (F.neg (F.mul (F.neg (F.add u.im v.im)) (F.add u.im (F.neg v.im)))) =
             F.add (F.add (F.mul u.re u.re) (F.mul u.im u.im))
                   (F.neg (F.add (F.mul v.re v.re) (F.mul v.im v.im)))
      exact poly5_eq F u.re u.im v.re v.im F.zero
        (.add (.mul (.add .v0 .v2) (rSubE .v0 .v2))
              (.neg (.mul (.neg (.add .v1 .v3)) (rSubE .v1 .v3))))
        (rSubE (.add (.mul .v0 .v0) (.mul .v1 .v1)) (.add (.mul .v2 .v2) (.mul .v3 .v3))) rfl
    rw [heq, hu, hv]; exact (rSub_eq_zero_iff F).mpr rfl
  have him0 : (cMul F (cConj F S) d).im = F.zero := by
    have hmul : cMul F (cConj F S) d =
        cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cMul F (cConj F S) (cSub F u v)) := by
      unfold d; rw [← cMul_assoc, cMul_comm F (cConj F S), cMul_assoc]
    rw [hmul]
    change F.add (F.mul F.zero (cMul F (cConj F S) (cSub F u v)).im)
                 (F.mul (F.neg (F.mul F.s3 h2)) (cMul F (cConj F S) (cSub F u v)).re) = F.zero
    rw [rZero_mul, hre0, rMul_zero, F.zero_add]
  -- 2) 4*|d|^2 = 3*|u-v|^2, and |u+v|^2 + |u-v|^2 = 2(|u|^2 + |v|^2) = 4, so 3|S|^2 + 4|d|^2 = 12!
  have hd4 : F.mul (rNat F 4) (cNormSq F d) = F.mul (rNat F 3) (cNormSq F (cSub F u v)) := by
    unfold d; rw [cNormSq_mul, ← F.mul_assoc]
    have hns : F.mul (rNat F 4) (cNormSq F (cImag F (F.neg (F.mul F.s3 h2)))) = rNat F 3 := by
      change F.mul (rNat F 4) (F.add (F.mul F.zero F.zero) (F.mul (F.neg (F.mul F.s3 h2)) (F.neg (F.mul F.s3 h2)))) = rNat F 3
      rw [rMul_zero, F.zero_add, rNeg_mul_neg]
      have h4eq : rNat F 4 = F.mul (rNat F 2) (rNat F 2) := rNat_mul F 2 2
      rw [h4eq, F.mul_assoc (rNat F 2) (rNat F 2), ← F.mul_assoc (rNat F 2) (F.mul F.s3 h2),
          c2 F.s3, ← F.mul_assoc (rNat F 2) F.s3, F.mul_comm (rNat F 2) F.s3, F.mul_assoc F.s3,
          c2 F.s3, rS3_sq F]
    rw [hns]
  have hpar : F.add (cNormSq F S) (cNormSq F (cSub F u v)) = rNat F 4 := by
    unfold S; rw [cNormSq_add, cNormSq_sub, hu, hv]
    exact poly2_eq F (cMul F (cConj F u) v).re F.zero
      (.add (.add (.add .one .one) (.mul (rNatE 2) .v0)) (.add (.add .one .one) (.neg (.mul (rNatE 2) .v0))))
      (rNatE 4) rfl
  have hnorm : F.add (F.mul (rNat F 3) (cNormSq F S)) (F.mul (rNat F 4) (cNormSq F d)) = rNat F 12 := by
    rw [hd4, ← F.left_distrib, hpar, ← rNat_mul]
  -- 3) 2*i*d = s3*(u - v), giving recovery of u and v!
  have hid : cMul F (cImag F (rNat F 2)) d = cScale F F.s3 (cSub F u v) := by
    unfold d; rw [← cMul_assoc, cScale_eq_cReal_mul]
    have hsc : cMul F (cImag F (rNat F 2)) (cImag F (F.neg (F.mul F.s3 h2))) = cReal F F.s3 := by
      apply cExt
      · change F.add (F.mul F.zero F.zero) (F.neg (F.mul (rNat F 2) (F.neg (F.mul F.s3 h2)))) = F.s3
        rw [rMul_zero, F.zero_add, rMul_neg, rNeg_neg, c2 F.s3]
      · change F.add (F.mul F.zero (F.neg (F.mul F.s3 h2))) (F.mul (rNat F 2) F.zero) = F.zero
        rw [rZero_mul, rMul_zero, F.zero_add]
    rw [hsc]
  have hrecU : cScale F (F.mul (rNat F 2) F.s3) u = cAdd F (cScale F F.s3 S) (cMul F (cImag F (rNat F 2)) d) := by
    rw [hid]; unfold S
    apply cExt
    · change F.mul (F.mul (rNat F 2) F.s3) u.re =
             F.add (F.mul F.s3 (F.add u.re v.re)) (F.mul F.s3 (F.add u.re (F.neg v.re)))
      exact poly5_eq F F.s3 u.re v.re F.zero F.zero
        (.mul (.mul (rNatE 2) .v0) .v1) (.add (.mul .v0 (.add .v1 .v2)) (.mul .v0 (rSubE .v1 .v2))) rfl
    · change F.mul (F.mul (rNat F 2) F.s3) u.im =
             F.add (F.mul F.s3 (F.add u.im v.im)) (F.mul F.s3 (F.add u.im (F.neg v.im)))
      exact poly5_eq F F.s3 u.im v.im F.zero F.zero
        (.mul (.mul (rNatE 2) .v0) .v1) (.add (.mul .v0 (.add .v1 .v2)) (.mul .v0 (rSubE .v1 .v2))) rfl
  have hrecV : cScale F (F.mul (rNat F 2) F.s3) v = cSub F (cScale F F.s3 S) (cMul F (cImag F (rNat F 2)) d) := by
    rw [hid]; unfold S
    apply cExt
    · change F.mul (F.mul (rNat F 2) F.s3) v.re =
             F.add (F.mul F.s3 (F.add u.re v.re)) (F.neg (F.mul F.s3 (F.add u.re (F.neg v.re))))
      exact poly5_eq F F.s3 u.re v.re F.zero F.zero
        (.mul (.mul (rNatE 2) .v0) .v2) (rSubE (.mul .v0 (.add .v1 .v2)) (.mul .v0 (rSubE .v1 .v2))) rfl
    · change F.mul (F.mul (rNat F 2) F.s3) v.im =
             F.add (F.mul F.s3 (F.add u.im v.im)) (F.neg (F.mul F.s3 (F.add u.im (F.neg v.im))))
      exact poly5_eq F F.s3 u.im v.im F.zero F.zero
        (.mul (.mul (rNatE 2) .v0) .v2) (rSubE (.mul .v0 (.add .v1 .v2)) (.mul .v0 (rSubE .v1 .v2))) rfl
  exact ⟨him0, hnorm, hrecU, hrecV⟩

theorem cNormSq_triple {R : Type} (F : OrderedRadField R) (A B C : ComplexOver R) :
    cNormSq F (cAdd F (cAdd F A B) C) =
    F.add (F.add (F.add (cNormSq F A) (cNormSq F B)) (cNormSq F C))
          (F.mul (rNat F 2) (F.add (F.add (cMul F (cConj F A) B).re (cMul F (cConj F B) C).re)
                                   (cMul F (cConj F C) A).re)) := by
  rw [cNormSq_add, cNormSq_add, cConj_add, cRight_distrib]
  have hre_add : ∀ x y : ComplexOver R, (cAdd F x y).re = F.add x.re y.re := fun _ _ => rfl
  rw [hre_add, cMul_conj_re_symm F A C,
      F.add_comm (cMul F (cConj F C) A).re (cMul F (cConj F B) C).re,
      F.add_assoc (cMul F (cConj F A) B).re (cMul F (cConj F B) C).re (cMul F (cConj F C) A).re]
  exact poly5_eq F (cNormSq F A) (cNormSq F B) (cNormSq F C)
    (cMul F (cConj F A) B).re (F.add (cMul F (cConj F B) C).re (cMul F (cConj F C) A).re)
    (.add (.add (.add (.add .v0 .v1) (.mul (rNatE 2) .v3)) .v2) (.mul (rNatE 2) .v4))
    (.add (.add (.add .v0 .v1) .v2) (.mul (rNatE 2) (.add .v3 .v4))) rfl

theorem cW2_sub_cW {R : Type} (F : OrderedRadField R) :
    cSub F (cW2 F) (cW F) = cImag F (F.neg F.s3) := by
  apply cExt
  · change F.add (F.mul (F.neg F.one) (F.inv (rNat F 2))) (F.neg (F.mul (F.neg F.one) (F.inv (rNat F 2)))) = F.zero
    exact F.add_neg _
  · apply rMul_left_cancel F (rNat_succ_ne_zero F 1)
    change F.mul (rNat F 2) (F.add (F.mul (F.neg F.s3) (F.inv (rNat F 2)))
                                   (F.neg (F.mul F.s3 (F.inv (rNat F 2))))) =
           F.mul (rNat F 2) (F.neg F.s3)
    rw [F.left_distrib, rNeg_mul, rMul_neg, rMul_neg, rMul2_inv2]
    exact poly2_eq F F.s3 F.zero (.add (.neg .v0) (.neg .v0)) (.neg (.mul (rNatE 2) .v0)) rfl

theorem collin_L0_expand {R : Type} (F : OrderedRadField R) (S0 S1 S2 : ComplexOver R) :
    let Q := cAdd F (cAdd F (cMul F (cConj F S0) S1) (cMul F (cConj F S1) S2)) (cMul F (cConj F S2) S0)
    let N := F.add (F.add (cNormSq F S0) (cNormSq F S1)) (cNormSq F S2)
    cNormSq F (cAdd F (cAdd F S0 (cMul F (cW2 F) S1)) (cMul F (cW F) S2)) =
    F.add N (F.mul (rNat F 2) (cMul F (cW2 F) Q).re) := by
  let Q := cAdd F (cAdd F (cMul F (cConj F S0) S1) (cMul F (cConj F S1) S2)) (cMul F (cConj F S2) S0)
  rw [cNormSq_triple, cNormSq_mul, cNormSq_mul, cNormSq_cW, cNormSq_cW2, F.one_mul, F.one_mul,
      cConj_mul, cConj_mul, cW2_eq_conj, cConj_conj]
  have t1 : cMul F (cConj F S0) (cMul F (cConj F (cW F)) S1) =
      cMul F (cConj F (cW F)) (cMul F (cConj F S0) S1) := cMul_left_comm F _ _ _
  have t2 : cMul F (cMul F (cW F) (cConj F S1)) (cMul F (cW F) S2) =
      cMul F (cConj F (cW F)) (cMul F (cConj F S1) S2) := by
    rw [cMul_assoc F (cW F), cMul_left_comm F (cConj F S1) (cW F),
        ← cMul_assoc F (cW F) (cW F), cW_mul_self, cW2_eq_conj]
  rw [t1, t2, cMul_assoc F (cConj F (cW F)) (cConj F S2) S0]
  have hre : F.add (F.add (cMul F (cConj F (cW F)) (cMul F (cConj F S0) S1)).re
                          (cMul F (cConj F (cW F)) (cMul F (cConj F S1) S2)).re)
                   (cMul F (cConj F (cW F)) (cMul F (cConj F S2) S0)).re =
             (cMul F (cW2 F) Q).re := by
    rw [cW2_eq_conj]; unfold Q; rw [cLeft_distrib, cLeft_distrib]; rfl
  rw [hre, ← cW2_eq_conj]

theorem collin_L1_expand {R : Type} (F : OrderedRadField R) (S0 S1 S2 : ComplexOver R) :
    let Q := cAdd F (cAdd F (cMul F (cConj F S0) S1) (cMul F (cConj F S1) S2)) (cMul F (cConj F S2) S0)
    let N := F.add (F.add (cNormSq F S0) (cNormSq F S1)) (cNormSq F S2)
    cNormSq F (cAdd F (cAdd F S0 (cMul F (cW F) S1)) (cMul F (cW2 F) S2)) =
    F.add N (F.mul (rNat F 2) (cMul F (cW F) Q).re) := by
  let Q := cAdd F (cAdd F (cMul F (cConj F S0) S1) (cMul F (cConj F S1) S2)) (cMul F (cConj F S2) S0)
  rw [cNormSq_triple, cNormSq_mul, cNormSq_mul, cNormSq_cW, cNormSq_cW2, F.one_mul, F.one_mul,
      cConj_mul, cConj_mul, cW2_eq_conj, cConj_conj]
  have t1 : cMul F (cConj F S0) (cMul F (cW F) S1) =
      cMul F (cW F) (cMul F (cConj F S0) S1) := cMul_left_comm F _ _ _
  have t2 : cMul F (cMul F (cConj F (cW F)) (cConj F S1)) (cMul F (cConj F (cW F)) S2) =
      cMul F (cW F) (cMul F (cConj F S1) S2) := by
    rw [cMul_assoc F (cConj F (cW F)), cMul_left_comm F (cConj F S1) (cConj F (cW F)),
        ← cMul_assoc F (cConj F (cW F)) (cConj F (cW F)), ← cW2_eq_conj, cW2_mul_self]
  rw [t1, t2, cMul_assoc F (cW F) (cConj F S2) S0]
  have hre : F.add (F.add (cMul F (cW F) (cMul F (cConj F S0) S1)).re
                          (cMul F (cW F) (cMul F (cConj F S1) S2)).re)
                   (cMul F (cW F) (cMul F (cConj F S2) S0)).re =
             (cMul F (cW F) Q).re := by
    unfold Q; rw [cLeft_distrib, cLeft_distrib]; rfl
  rw [hre]

theorem collin_im_eq {R : Type} (F : OrderedRadField R) (S0 S1 S2 : ComplexOver R) :
    (cMul F (cConj F (cSub F S1 S0)) (cSub F S2 S0)).im =
    (cAdd F (cAdd F (cMul F (cConj F S0) S1) (cMul F (cConj F S1) S2)) (cMul F (cConj F S2) S0)).im := by
  have hs1 : cSub F S1 S0 = cAdd F S1 (cNeg F S0) := rfl
  have hs2 : cSub F S2 S0 = cAdd F S2 (cNeg F S0) := rfl
  rw [hs1, hs2, cConj_add, cConj_neg, cRight_distrib, cLeft_distrib, cLeft_distrib,
      cMul_neg, cMul_neg, cNeg_mul, cNeg_mul, cNeg_neg]
  have h00 : (cMul F (cConj F S0) S0).im = F.zero := congrArg ComplexOver.im (cNormSq_eq_elem F S0)
  have hswap : ∀ X Y : ComplexOver R, (cNeg F (cMul F (cConj F X) Y)).im = (cMul F (cConj F Y) X).im := fun X Y => by
    have hc : cConj F (cMul F (cConj F Y) X) = cMul F (cConj F X) Y := by rw [cConj_mul, cConj_conj, cMul_comm]
    rw [← hc]; change F.neg (F.neg _) = _; exact rNeg_neg F _
  change F.add (F.add (cMul F (cConj F S1) S2).im (cNeg F (cMul F (cConj F S1) S0)).im)
               (F.add (cNeg F (cMul F (cConj F S0) S2)).im (cMul F (cConj F S0) S0).im) =
         F.add (F.add (cMul F (cConj F S0) S1).im (cMul F (cConj F S1) S2).im) (cMul F (cConj F S2) S0).im
  rw [h00, hswap S1 S0, hswap S0 S2, rAdd_zero, F.add_comm (cMul F (cConj F S1) S2).im]

/-- Exact L0 / L1 cube-root identities yielding collinearity and `E_L01`. -/
theorem collin_and_L01 {R : Type} (F : OrderedRadField R) {S0 S1 S2 : ComplexOver R}
    (hL0 : cNormSq F (cAdd F (cAdd F S0 (cMul F (cW2 F) S1)) (cMul F (cW F) S2)) = rNat F 6)
    (hL1 : cNormSq F (cAdd F (cAdd F S0 (cMul F (cW F) S1)) (cMul F (cW2 F) S2)) = rNat F 6) :
    (cMul F (cConj F (cSub F S1 S0)) (cSub F S2 S0)).im = F.zero ∧
    rSub F (F.add (F.add (cNormSq F S0) (cNormSq F S1)) (cNormSq F S2))
           (F.add (F.add (cMul F (cConj F S0) S1).re (cMul F (cConj F S1) S2).re)
                  (cMul F (cConj F S2) S0).re) = rNat F 6 := by
  let Q := cAdd F (cAdd F (cMul F (cConj F S0) S1) (cMul F (cConj F S1) S2)) (cMul F (cConj F S2) S0)
  let N := F.add (F.add (cNormSq F S0) (cNormSq F S1)) (cNormSq F S2)
  have hL0' : F.add N (F.mul (rNat F 2) (cMul F (cW2 F) Q).re) = rNat F 6 := (collin_L0_expand F S0 S1 S2).symm.trans hL0
  have hL1' : F.add N (F.mul (rNat F 2) (cMul F (cW F) Q).re) = rNat F 6 := (collin_L1_expand F S0 S1 S2).symm.trans hL1
  have hdiff : (cMul F (cSub F (cW2 F) (cW F)) Q).re = F.zero := by
    have h1 := rMul_left_cancel F (rNat_succ_ne_zero F 1) (rAdd_left_cancel F (hL0'.trans hL1'.symm))
    have hsub : cSub F (cW2 F) (cW F) = cAdd F (cW2 F) (cNeg F (cW F)) := rfl
    rw [hsub, cRight_distrib, cNeg_mul]; exact (rSub_eq_zero_iff F).mpr h1
  rw [cW2_sub_cW] at hdiff
  have hQim : Q.im = F.zero := by
    change F.add (F.mul F.zero Q.re) (F.neg (F.mul (F.neg F.s3) Q.im)) = F.zero at hdiff
    rw [rZero_mul, F.zero_add, rNeg_mul, rNeg_neg] at hdiff
    exact match rMul_eq_zero F hdiff with | Or.inl hs3 => False.elim (rS3_ne_zero F hs3) | Or.inr hq => hq
  have hsum : F.add (F.add N (F.mul (rNat F 2) (cMul F (cW2 F) Q).re))
                    (F.add N (F.mul (rNat F 2) (cMul F (cW F) Q).re)) = rNat F 12 := by
    rw [hL0', hL1', ← rNat_add]
  have hre_sum : F.add (cMul F (cW2 F) Q).re (cMul F (cW F) Q).re = F.neg Q.re := by
    change (cAdd F (cMul F (cW2 F) Q) (cMul F (cW F) Q)).re = F.neg Q.re
    rw [← cRight_distrib, cW_add_cW2, cNeg_mul, cOne_mul]; rfl
  have h2nq : F.mul (rNat F 2) (rSub F N Q.re) = F.mul (rNat F 2) (rNat F 6) := by
    rw [← rNat_mul F 2 6, ← hsum]
    have hlin : F.add (F.add N (F.mul (rNat F 2) (cMul F (cW2 F) Q).re))
                      (F.add N (F.mul (rNat F 2) (cMul F (cW F) Q).re)) =
        F.mul (rNat F 2) (F.add N (F.add (cMul F (cW2 F) Q).re (cMul F (cW F) Q).re)) :=
      poly5_eq F N (cMul F (cW2 F) Q).re (cMul F (cW F) Q).re F.zero F.zero
        (.add (.add .v0 (.mul (rNatE 2) .v1)) (.add .v0 (.mul (rNatE 2) .v2)))
        (.mul (rNatE 2) (.add .v0 (.add .v1 .v2))) rfl
    rw [hlin, hre_sum]; rfl
  exact ⟨(collin_im_eq F S0 S1 S2).trans hQim, rMul_left_cancel F (rNat_succ_ne_zero F 1) h2nq⟩

/-! ### Reduction from Unbiased Vectors of Tao's `S_6` to the Symmetric Collapse System -/

/-- The S_3-symmetric real algebraic system governing ALL unbiased vectors of Tao's S_6. -/
structure CollapseSys {R : Type} (F : OrderedRadField R)
    (Delta h a0 a1 a2 τ0 τ1 τ2 : R) : Prop where
  hDelta : F.Pos Delta
  hNZ0   : F.add (F.mul a0 a0) (F.mul h h) ≠ F.zero
  hNZ1   : F.add (F.mul a1 a1) (F.mul h h) ≠ F.zero
  hNZ2   : F.add (F.mul a2 a2) (F.mul h h) ≠ F.zero
  hL01   : rSub F (F.mul (F.add (F.add a0 a1) a2) (F.add (F.add a0 a1) a2))
                  (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))) =
           F.mul (rNat F 6) Delta
  hN0    : F.mul (F.add F.one (F.mul τ0 τ0)) (F.add (F.mul a0 a0) (F.mul h h)) = F.mul (rNat F 4) Delta
  hN1    : F.mul (F.add F.one (F.mul τ1 τ1)) (F.add (F.mul a1 a1) (F.mul h h)) = F.mul (rNat F 4) Delta
  hN2    : F.mul (F.add F.one (F.mul τ2 τ2)) (F.add (F.mul a2 a2) (F.mul h h)) = F.mul (rNat F 4) Delta
  hWH0   : F.mul τ0 (F.add (F.mul (F.add (F.add a0 a1) a2) a0) (F.mul (rNat F 3) (F.mul h h))) =
           F.mul F.s3 (F.mul (F.mul τ1 τ2) (F.add (F.mul a1 a2) (F.mul h h)))
  hWH1   : F.mul τ1 (F.add (F.mul (F.add (F.add a0 a1) a2) a1) (F.mul (rNat F 3) (F.mul h h))) =
           F.mul F.s3 (F.mul (F.mul τ2 τ0) (F.add (F.mul a2 a0) (F.mul h h)))
  hWH2   : F.mul τ2 (F.add (F.mul (F.add (F.add a0 a1) a2) a2) (F.mul (rNat F 3) (F.mul h h))) =
           F.mul F.s3 (F.mul (F.mul τ0 τ1) (F.add (F.mul a0 a1) (F.mul h h)))

theorem collapseSys_swap01 {R : Type} {F : OrderedRadField R} {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2) :
    CollapseSys F Delta h a1 a0 a2 τ1 τ0 τ2 := by
  have he1 : F.add (F.add a1 a0) a2 = F.add (F.add a0 a1) a2 := by rw [F.add_comm a1 a0]
  have he2 : F.add (F.add (F.mul a1 a0) (F.mul a0 a2)) (F.mul a2 a1) =
             F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0) := by
    rw [F.mul_comm a1 a0, F.mul_comm a0 a2, F.mul_comm a2 a1, F.add_assoc, F.add_assoc,
        F.add_comm (F.mul a2 a0) (F.mul a1 a2)]
  refine ⟨S.hDelta, S.hNZ1, S.hNZ0, S.hNZ2, ?_, S.hN1, S.hN0, S.hN2, ?_, ?_, ?_⟩
  · rw [he1, he2]; exact S.hL01
  · rw [he1, F.mul_comm τ0 τ2, F.mul_comm a0 a2]; exact S.hWH1
  · rw [he1, F.mul_comm τ2 τ1, F.mul_comm a2 a1]; exact S.hWH0
  · rw [he1, F.mul_comm τ1 τ0, F.mul_comm a1 a0]; exact S.hWH2

theorem collapseSys_swap12 {R : Type} {F : OrderedRadField R} {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2) :
    CollapseSys F Delta h a0 a2 a1 τ0 τ2 τ1 := by
  have he1 : F.add (F.add a0 a2) a1 = F.add (F.add a0 a1) a2 := by
    rw [F.add_assoc, F.add_comm a2 a1, ← F.add_assoc]
  have he2 : F.add (F.add (F.mul a0 a2) (F.mul a2 a1)) (F.mul a1 a0) =
             F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0) := by
    rw [F.mul_comm a0 a2, F.mul_comm a2 a1, F.mul_comm a1 a0,
        F.add_comm (F.add (F.mul a2 a0) (F.mul a1 a2)),
        F.add_assoc (F.mul a0 a1), F.add_comm (F.mul a2 a0) (F.mul a1 a2), ← F.add_assoc]
  refine ⟨S.hDelta, S.hNZ0, S.hNZ2, S.hNZ1, ?_, S.hN0, S.hN2, S.hN1, ?_, ?_, ?_⟩
  · rw [he1, he2]; exact S.hL01
  · rw [he1, F.mul_comm τ2 τ1, F.mul_comm a2 a1]; exact S.hWH0
  · rw [he1, F.mul_comm τ1 τ0, F.mul_comm a1 a0]; exact S.hWH2
  · rw [he1, F.mul_comm τ0 τ2, F.mul_comm a0 a2]; exact S.hWH1

/-- Case 0: If any of the three pair-sums `S_k` vanishes, no unbiased vector exists. -/
theorem case_zero_S0_impossible {R : Type} (F : OrderedRadField R)
    {Delta a1 a2 u x1 x2 : R} (hDelta : F.Pos Delta)
    (hL01 : rSub F (F.add (F.mul a1 a1) (F.mul a2 a2)) (F.mul a1 a2) = F.mul (rNat F 6) Delta)
    (hN1  : F.add (F.mul (rNat F 3) (F.mul a1 a1)) (F.mul (rNat F 4) (F.mul x1 x1)) = F.mul (rNat F 12) Delta)
    (hN2  : F.add (F.mul (rNat F 3) (F.mul a2 a2)) (F.mul (rNat F 4) (F.mul x2 x2)) = F.mul (rNat F 12) Delta)
    (hW0  : F.mul (F.add a1 a2) u = F.mul (rNat F 2) (F.mul x1 x2))
    (hW1  : F.mul (F.add a1 a2) x1 = F.mul (rNat F 2) (F.mul u x2))
    (hW2  : F.mul (F.add a1 a2) x2 = F.mul (rNat F 2) (F.mul u x1)) : False := by
  -- Helper: 3*a^2 + 4*x^2 = 12*Delta forbids a^2 = 6*Delta (since 6*Delta + 4*x^2 = 0 contradicts Pos Delta).
  have no6 : ∀ a x : R,
      F.add (F.mul (rNat F 3) (F.mul a a)) (F.mul (rNat F 4) (F.mul x x)) = F.mul (rNat F 12) Delta →
      F.mul a a ≠ F.mul (rNat F 6) Delta := fun a x hN h6 => by
    have h0 : F.add (F.mul (rNat F 6) Delta) (F.mul (F.mul (rNat F 2) x) (F.mul (rNat F 2) x)) = F.zero := by
      have hs : rSub F (F.add (F.mul (rNat F 3) (F.mul a a)) (F.mul (rNat F 4) (F.mul x x)))
                       (F.mul (rNat F 12) Delta) = F.zero := (rSub_eq_zero_iff F).mpr hN
      rw [h6] at hs
      rw [← hs]
      exact poly5_eq F Delta x F.zero F.zero F.zero
        (.add (.mul (rNatE 6) .v0) (.mul (.mul (rNatE 2) .v1) (.mul (rNatE 2) .v1)))
        (rSubE (.add (.mul (rNatE 3) (.mul (rNatE 6) .v0)) (.mul (rNatE 4) (.mul .v1 .v1)))
               (.mul (rNatE 12) .v0)) rfl
    exact rPos_ne_zero F (rPos_add_sq F (F.pos_mul (rNat_pos F 5) hDelta)) h0
  -- From hW1 +- hW2:
  have hplus : F.mul (rSub F (F.add a1 a2) (F.mul (rNat F 2) u)) (F.add x1 x2) = F.zero := by
    have hs : rSub F (F.add (F.mul (F.add a1 a2) x1) (F.mul (F.add a1 a2) x2))
                     (F.add (F.mul (rNat F 2) (F.mul u x2)) (F.mul (rNat F 2) (F.mul u x1))) = F.zero := by
      rw [hW1, hW2]; exact (rSub_eq_zero_iff F).mpr rfl
    rw [← hs]
    exact poly5_eq F (F.add a1 a2) u x1 x2 F.zero
      (.mul (rSubE .v0 (.mul (rNatE 2) .v1)) (.add .v2 .v3))
      (rSubE (.add (.mul .v0 .v2) (.mul .v0 .v3))
             (.add (.mul (rNatE 2) (.mul .v1 .v3)) (.mul (rNatE 2) (.mul .v1 .v2)))) rfl
  have hminus : F.mul (F.add (F.add a1 a2) (F.mul (rNat F 2) u)) (rSub F x1 x2) = F.zero := by
    have hs : rSub F (rSub F (F.mul (F.add a1 a2) x1) (F.mul (F.add a1 a2) x2))
                     (rSub F (F.mul (rNat F 2) (F.mul u x2)) (F.mul (rNat F 2) (F.mul u x1))) = F.zero := by
      rw [hW1, hW2]; exact (rSub_eq_zero_iff F).mpr rfl
    rw [← hs]
    exact poly5_eq F (F.add a1 a2) u x1 x2 F.zero
      (.mul (.add .v0 (.mul (rNatE 2) .v1)) (rSubE .v2 .v3))
      (rSubE (rSubE (.mul .v0 .v2) (.mul .v0 .v3))
             (rSubE (.mul (rNatE 2) (.mul .v1 .v3)) (.mul (rNatE 2) (.mul .v1 .v2)))) rfl
  -- Helper: if x1^2 = x2^2, then a1^2 = a2^2, so a1 = a2 (gives a1^2=6D) or a1 = -a2 (gives 3a1^2=6D => x1^2=3/2 D & a1+a2=0 => hW0 fails!).
  have eq_xsq_false : F.mul x1 x1 = F.mul x2 x2 → False := fun hxsq => by
    have hasq : F.mul a1 a1 = F.mul a2 a2 := by
      have h3 : F.mul (rNat F 3) (F.mul a1 a1) = F.mul (rNat F 3) (F.mul a2 a2) :=
        rAdd_right_cancel F (by rw [hN1, hxsq]; exact hN2.symm)
      exact rMul_left_cancel F (rNat_succ_ne_zero F 2) h3
    match rSq_eq_sq F hasq with
    | Or.inl haeq =>
      have h6 : F.mul a1 a1 = F.mul (rNat F 6) Delta := by
        rw [haeq] at hL01
        have hp : rSub F (F.add (F.mul a2 a2) (F.mul a2 a2)) (F.mul a2 a2) = F.mul a2 a2 :=
          poly2_eq F (F.mul a2 a2) F.zero (rSubE (.add .v0 .v0) .v0) .v0 rfl
        rw [hp] at hL01; rw [haeq]; exact hL01
      exact no6 a1 x1 hN1 h6
    | Or.inr haopp =>
      have hsum0 : F.add a1 a2 = F.zero := by rw [haopp]; exact rNeg_add F a2
      have h3a : F.mul (rNat F 3) (F.mul a2 a2) = F.mul (rNat F 6) Delta := by
        rw [haopp] at hL01
        have hp : rSub F (F.add (F.mul (F.neg a2) (F.neg a2)) (F.mul a2 a2)) (F.mul (F.neg a2) a2) =
                  F.mul (rNat F 3) (F.mul a2 a2) :=
          poly2_eq F a2 F.zero
            (rSubE (.add (.mul (.neg .v0) (.neg .v0)) (.mul .v0 .v0)) (.mul (.neg .v0) .v0))
            (.mul (rNatE 3) (.mul .v0 .v0)) rfl
        rw [hp] at hL01; exact hL01
      rw [h3a] at hN2
      have h4x : F.mul (rNat F 4) (F.mul x2 x2) = F.mul (rNat F 6) Delta := by
        have h12 : F.mul (rNat F 12) Delta = F.add (F.mul (rNat F 6) Delta) (F.mul (rNat F 6) Delta) :=
          poly2_eq F Delta F.zero (.mul (rNatE 12) .v0) (.add (.mul (rNatE 6) .v0) (.mul (rNatE 6) .v0)) rfl
        rw [h12] at hN2; exact rAdd_left_cancel F hN2
      rw [hsum0, rZero_mul] at hW0
      match rMul_eq_zero F hW0.symm with
      | Or.inl h2z => exact rNat_succ_ne_zero F 1 h2z
      | Or.inr hxx =>
        match rMul_eq_zero F hxx with
        | Or.inl hx1 =>
          rw [hx1, rMul_zero] at hxsq; rw [← hxsq, rMul_zero] at h4x
          exact rPos_ne_zero F (F.pos_mul (rNat_pos F 5) hDelta) h4x.symm
        | Or.inr hx2 =>
          rw [hx2, rMul_zero, rMul_zero] at h4x
          exact rPos_ne_zero F (F.pos_mul (rNat_pos F 5) hDelta) h4x.symm
  -- Split on `hplus` and `hminus`:
  match rMul_eq_zero F hplus with
  | Or.inr hxp =>
    have hxneg : x1 = F.neg x2 := rNeg_unique F ((F.add_comm x2 x1).trans hxp)
    exact eq_xsq_false (by rw [hxneg, rNeg_mul_neg])
  | Or.inl hp1 =>
    match rMul_eq_zero F hminus with
    | Or.inr hxm =>
      have hxeq : x1 = x2 := (rSub_eq_zero_iff F).mp hxm
      exact eq_xsq_false (by rw [hxeq])
    | Or.inl hm1 =>
      -- Both (a1+a2) - 2u = 0 and (a1+a2) + 2u = 0 => a1+a2 = 0 and u = 0!
      have h2s : F.mul (rNat F 2) (F.add a1 a2) = F.zero := by
        have hadd : F.add (rSub F (F.add a1 a2) (F.mul (rNat F 2) u))
                          (F.add (F.add a1 a2) (F.mul (rNat F 2) u)) = F.zero := by
          rw [hp1, hm1, F.zero_add]
        rw [← hadd]
        exact poly2_eq F (F.add a1 a2) u
          (.mul (rNatE 2) .v0) (.add (rSubE .v0 (.mul (rNatE 2) .v1)) (.add .v0 (.mul (rNatE 2) .v1))) rfl
      have hs0 : F.add a1 a2 = F.zero := match rMul_eq_zero F h2s with
        | Or.inl h2 => False.elim (rNat_succ_ne_zero F 1 h2)
        | Or.inr h => h
      have haopp : a1 = F.neg a2 := rNeg_unique F ((F.add_comm a2 a1).trans hs0)
      rw [hs0, rZero_mul] at hW0
      match rMul_eq_zero F hW0.symm with
      | Or.inl h2 => exact rNat_succ_ne_zero F 1 h2
      | Or.inr hxx =>
        have h3a : F.mul (rNat F 3) (F.mul a2 a2) = F.mul (rNat F 6) Delta := by
          rw [haopp] at hL01
          have hp : rSub F (F.add (F.mul (F.neg a2) (F.neg a2)) (F.mul a2 a2)) (F.mul (F.neg a2) a2) =
                    F.mul (rNat F 3) (F.mul a2 a2) :=
            poly2_eq F a2 F.zero
              (rSubE (.add (.mul (.neg .v0) (.neg .v0)) (.mul .v0 .v0)) (.mul (.neg .v0) .v0))
              (.mul (rNatE 3) (.mul .v0 .v0)) rfl
          rw [hp] at hL01; exact hL01
        match rMul_eq_zero F hxx with
        | Or.inl hx1 =>
          rw [hx1, rMul_zero, rMul_zero, rAdd_zero, haopp, rNeg_mul_neg, h3a] at hN1
          have h60 : F.mul (rNat F 6) Delta = F.zero := by
            have h12 : F.mul (rNat F 12) Delta = F.add (F.mul (rNat F 6) Delta) (F.mul (rNat F 6) Delta) :=
              poly2_eq F Delta F.zero (.mul (rNatE 12) .v0) (.add (.mul (rNatE 6) .v0) (.mul (rNatE 6) .v0)) rfl
            rw [h12] at hN1
            exact rAdd_left_cancel F ((rAdd_zero F (F.mul (rNat F 6) Delta)).trans hN1).symm
          exact rPos_ne_zero F (F.pos_mul (rNat_pos F 5) hDelta) h60
        | Or.inr hx2 =>
          rw [hx2, rMul_zero, rMul_zero, rAdd_zero, h3a] at hN2
          have h60 : F.mul (rNat F 6) Delta = F.zero := by
            have h12 : F.mul (rNat F 12) Delta = F.add (F.mul (rNat F 6) Delta) (F.mul (rNat F 6) Delta) :=
              poly2_eq F Delta F.zero (.mul (rNatE 12) .v0) (.add (.mul (rNatE 6) .v0) (.mul (rNatE 6) .v0)) rfl
            rw [h12] at hN2
            exact rAdd_left_cancel F ((rAdd_zero F (F.mul (rNat F 6) Delta)).trans hN2).symm
          exact rPos_ne_zero F (F.pos_mul (rNat_pos F 5) hDelta) h60

/-! ### Full Reduction from Any Unbiased Vector `z` of Tao's `S_6` to `CollapseSys` -/

theorem embedZov_zovOne {R : Type} (F : OrderedRadField R) : embedZov F zovOne = cOne F := by
  rw [embedZov_unfold]; unfold zovOne
  have hr0 : cReal F F.zero = cZero F := rfl
  have hr1 : cReal F (rNat F 1) = cOne F := rfl
  rw [evalDiff_pos, evalDiff_zero, hr0, hr1, cZero_mul, cZero_mul, cZero_mul, cAdd_zero, cAdd_zero, cAdd_zero]

theorem embedZov_zovW {R : Type} (F : OrderedRadField R) : embedZov F zovW = cW F := by
  rw [embedZov_unfold]; unfold zovW
  have hr0 : cReal F F.zero = cZero F := rfl
  have hr1 : cReal F (rNat F 1) = cOne F := rfl
  rw [evalDiff_pos, evalDiff_zero, hr0, hr1, cOne_mul, cZero_mul, cZero_mul, cZero_add, cAdd_zero, cAdd_zero]

theorem embedZov_zovW2 {R : Type} (F : OrderedRadField R) : embedZov F zovW2 = cW2 F := by
  rw [embedZov_unfold]; unfold zovW2
  have hn1 : evalDiff F (dNegLit 1) = F.neg F.one := by
    change F.add F.zero (F.neg F.one) = F.neg F.one; exact F.zero_add _
  have hr0 : cReal F F.zero = cZero F := rfl
  have hr1 : cReal F F.one = cOne F := rfl
  rw [hn1, evalDiff_zero, cReal_neg, hr0, hr1, cNeg_mul, cOne_mul, cZero_mul, cZero_mul, cAdd_zero, cAdd_zero,
      cW2_eq_conj, cW_conj]

theorem taoS6_sum6_pairs {R : Type} (F : OrderedRadField R) (p0 p1 p2 p3 p4 p5 : ComplexOver R) :
    cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) p0) p1) p2) p3) p4) p5 =
    cAdd F (cAdd F (cAdd F p0 p1) (cAdd F p3 p2)) (cAdd F p5 p4) := by
  rw [cZero_add, cAdd_assoc F (cAdd F p0 p1) p2 p3, cAdd_comm F p2 p3,
      cAdd_assoc F (cAdd F (cAdd F p0 p1) (cAdd F p3 p2)) p4 p5, cAdd_comm F p4 p5]

theorem taoS6_combine_wh {R : Type} (F : OrderedRadField R) (a0 b0 a1 b1 a2 b2 : ComplexOver R) :
    cAdd F (cAdd F (cAdd F a0 b0) (cAdd F a1 b1)) (cAdd F a2 b2) =
    cAdd F (cAdd F (cAdd F (cAdd F a0 a1) a2) b0) (cAdd F b1 b2) := by
  rw [cAdd_swap4 F a0 b0 a1 b1, cAdd_swap4 F (cAdd F a0 a1) (cAdd F b0 b1) a2 b2,
      cAdd_assoc F b0 b1 b2, ← cAdd_assoc F (cAdd F (cAdd F a0 a1) a2) b0 (cAdd F b1 b2)]

theorem taoS6_L0_L1_norms {R : Type} (F : OrderedRadField R) {z : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F F.one) (cReal F (rNat F 6)) z) :
    let S0 := cAdd F z.x0 z.x1
    let S1 := cAdd F (cMul F (cW F) z.x3) (cMul F (cW F) z.x2)
    let S2 := cAdd F (cMul F (cW2 F) z.x5) (cMul F (cW2 F) z.x4)
    cNormSq F (cAdd F (cAdd F S0 (cMul F (cW2 F) S1)) (cMul F (cW F) S2)) = rNat F 6 ∧
    cNormSq F (cAdd F (cAdd F S0 (cMul F (cW F) S1)) (cMul F (cW2 F) S2)) = rNat F 6 := by
  have h1c : cConj F (embedZov F zovOne) = cOne F := by rw [embedZov_zovOne]; exact cConj_real F F.one
  have hwc : cConj F (embedZov F zovW) = cW2 F := by rw [embedZov_zovW, cW2_eq_conj]
  have hw2c : cConj F (embedZov F zovW2) = cW F := by rw [embedZov_zovW2, cW2_eq_conj, cConj_conj]
  have nL0 : cNormSq F (inner6 (complexOps F) (taoS6C F).c0 z) = rNat F 6 :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.1)
  have nL1 : cNormSq F (inner6 (complexOps F) (taoS6C F).c1 z) = rNat F 6 :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.1)
  have eqL0 : inner6 (complexOps F) (taoS6C F).c0 z =
      cAdd F (cAdd F (cAdd F z.x0 z.x1) (cMul F (cW2 F) (cAdd F (cMul F (cW F) z.x3) (cMul F (cW F) z.x2))))
             (cMul F (cW F) (cAdd F (cMul F (cW2 F) z.x5) (cMul F (cW2 F) z.x4))) := by
    change cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
      (cMul F (cConj F (embedZov F zovOne)) z.x0)) (cMul F (cConj F (embedZov F zovOne)) z.x1))
      (cMul F (cConj F (embedZov F zovOne)) z.x2)) (cMul F (cConj F (embedZov F zovOne)) z.x3))
      (cMul F (cConj F (embedZov F zovOne)) z.x4)) (cMul F (cConj F (embedZov F zovOne)) z.x5) = _
    rw [h1c, cOne_mul, cOne_mul, cOne_mul, cOne_mul, cOne_mul, cOne_mul, taoS6_sum6_pairs,
        cLeft_distrib, cLeft_distrib, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc,
        cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul, cOne_mul, cOne_mul, cOne_mul]
  have eqL1 : inner6 (complexOps F) (taoS6C F).c1 z =
      cAdd F (cAdd F (cAdd F z.x0 z.x1) (cMul F (cW F) (cAdd F (cMul F (cW F) z.x3) (cMul F (cW F) z.x2))))
             (cMul F (cW2 F) (cAdd F (cMul F (cW2 F) z.x5) (cMul F (cW2 F) z.x4))) := by
    change cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
      (cMul F (cConj F (embedZov F zovOne)) z.x0)) (cMul F (cConj F (embedZov F zovOne)) z.x1))
      (cMul F (cConj F (embedZov F zovW)) z.x2)) (cMul F (cConj F (embedZov F zovW)) z.x3))
      (cMul F (cConj F (embedZov F zovW2)) z.x4)) (cMul F (cConj F (embedZov F zovW2)) z.x5) = _
    rw [h1c, hwc, hw2c, cOne_mul, cOne_mul, taoS6_sum6_pairs,
        cLeft_distrib, cLeft_distrib, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc,
        cW_mul_self, cW2_mul_self]
  rw [eqL0] at nL0; rw [eqL1] at nL1
  exact ⟨nL0, nL1⟩

theorem taoS6_wh01_norms {R : Type} (F : OrderedRadField R) {z : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F F.one) (cReal F (rNat F 6)) z) :
    let u0 := z.x0; let v0 := z.x1
    let u1 := cMul F (cW F) z.x3; let v1 := cMul F (cW F) z.x2
    let u2 := cMul F (cW2 F) z.x5; let v2 := cMul F (cW2 F) z.x4
    let h2 := F.inv (rNat F 2)
    let S0 := cAdd F u0 v0; let d0 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u0 v0)
    let S1 := cAdd F u1 v1; let d1 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u1 v1)
    let S2 := cAdd F u2 v2; let d2 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u2 v2)
    let M1 := cScale F (F.neg h2) (cAdd F (cAdd F S0 S1) S2)
    cNormSq F (cAdd F (cAdd F M1 d0) (cAdd F d1 d2)) = rNat F 6 ∧
    cNormSq F (cSub F (cAdd F M1 d0) (cAdd F d1 d2)) = rNat F 6 := by
  let u0 := z.x0; let v0 := z.x1
  let u1 := cMul F (cW F) z.x3; let v1 := cMul F (cW F) z.x2
  let u2 := cMul F (cW2 F) z.x5; let v2 := cMul F (cW2 F) z.x4
  let h2 := F.inv (rNat F 2)
  let S0 := cAdd F u0 v0; let d0 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u0 v0)
  let S1 := cAdd F u1 v1; let d1 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u1 v1)
  let S2 := cAdd F u2 v2; let d2 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u2 v2)
  let M1 := cScale F (F.neg h2) (cAdd F (cAdd F S0 S1) S2)
  have h1c : cConj F (embedZov F zovOne) = cOne F := by rw [embedZov_zovOne]; exact cConj_real F F.one
  have hwc : cConj F (embedZov F zovW) = cW2 F := by rw [embedZov_zovW, cW2_eq_conj]
  have hw2c : cConj F (embedZov F zovW2) = cW F := by rw [embedZov_zovW2, cW2_eq_conj, cConj_conj]
  have nL2 : cNormSq F (inner6 (complexOps F) (taoS6C F).c2 z) = rNat F 6 :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.1)
  have nL3 : cNormSq F (inner6 (complexOps F) (taoS6C F).c3 z) = rNat F 6 :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.1)
  have ps0 := pair_split F u0 v0; have ps1 := pair_split F u1 v1; have ps2 := pair_split F u2 v2
  have hM1_eq : cAdd F (cAdd F (cScale F (F.neg h2) S0) (cScale F (F.neg h2) S1)) (cScale F (F.neg h2) S2) = M1 := by
    unfold M1; rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
                   ← cLeft_distrib, ← cLeft_distrib]
  constructor
  · have heq : cMul F (cW2 F) (inner6 (complexOps F) (taoS6C F).c2 z) = cAdd F (cAdd F M1 d0) (cAdd F d1 d2) := by
      change cMul F (cW2 F) (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
        (cMul F (cConj F (embedZov F zovOne)) z.x0)) (cMul F (cConj F (embedZov F zovW)) z.x1))
        (cMul F (cConj F (embedZov F zovOne)) z.x2)) (cMul F (cConj F (embedZov F zovW2)) z.x3))
        (cMul F (cConj F (embedZov F zovW2)) z.x4)) (cMul F (cConj F (embedZov F zovW)) z.x5)) = _
      rw [h1c, hwc, hw2c, cOne_mul, cOne_mul, taoS6_sum6_pairs,
          cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib,
          ← cMul_assoc, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc,
          cW2_mul_self, cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul, cOne_mul]
      have h2' : cAdd F z.x3 (cMul F (cW2 F) z.x2) = cAdd F (cScale F (F.neg h2) S1) d1 := by
        have hp := ps1.1; unfold u1 v1 at hp
        rw [← cMul_assoc, ← cMul_assoc, cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul, cW_mul_self] at hp; exact hp
      have h3' : cAdd F (cMul F (cW F) z.x5) z.x4 = cAdd F (cScale F (F.neg h2) S2) d2 := by
        have hp := ps2.1; unfold u2 v2 at hp
        rw [← cMul_assoc, ← cMul_assoc, cW2_mul_self, cW_mul_cW2, cOne_mul] at hp; exact hp
      rw [ps0.1, h2', h3', taoS6_combine_wh, hM1_eq]
    rw [← heq, cNormSq_mul, cNormSq_cW2, F.one_mul, nL2]
  · have heq : cMul F (cW2 F) (inner6 (complexOps F) (taoS6C F).c3 z) = cSub F (cAdd F M1 d0) (cAdd F d1 d2) := by
      change cMul F (cW2 F) (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
        (cMul F (cConj F (embedZov F zovOne)) z.x0)) (cMul F (cConj F (embedZov F zovW)) z.x1))
        (cMul F (cConj F (embedZov F zovW2)) z.x2)) (cMul F (cConj F (embedZov F zovOne)) z.x3))
        (cMul F (cConj F (embedZov F zovW)) z.x4)) (cMul F (cConj F (embedZov F zovW2)) z.x5)) = _
      rw [h1c, hwc, hw2c, cOne_mul, cOne_mul, taoS6_sum6_pairs,
          cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib,
          ← cMul_assoc, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc,
          cW2_mul_self, cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul, cOne_mul]
      have h2' : cAdd F (cMul F (cW2 F) z.x3) z.x2 = cSub F (cScale F (F.neg h2) S1) d1 := by
        have hp := ps1.2; unfold u1 v1 at hp
        rw [← cMul_assoc, ← cMul_assoc, cW_mul_self, cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul] at hp; exact hp
      have h3' : cAdd F z.x5 (cMul F (cW F) z.x4) = cSub F (cScale F (F.neg h2) S2) d2 := by
        have hp := ps2.2; unfold u2 v2 at hp
        rw [← cMul_assoc, ← cMul_assoc, cW_mul_cW2, cOne_mul, cW2_mul_self] at hp; exact hp
      rw [ps0.1, h2', h3']
      change cAdd F (cAdd F (cAdd F (cScale F (F.neg h2) S0) d0) (cAdd F (cScale F (F.neg h2) S1) (cNeg F d1)))
                    (cAdd F (cScale F (F.neg h2) S2) (cNeg F d2)) =
             cAdd F (cAdd F M1 d0) (cNeg F (cAdd F d1 d2))
      rw [taoS6_combine_wh, hM1_eq, cNeg_add_distrib]
    rw [← heq, cNormSq_mul, cNormSq_cW2, F.one_mul, nL3]

theorem taoS6_wh23_norms {R : Type} (F : OrderedRadField R) {z : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F F.one) (cReal F (rNat F 6)) z) :
    let u0 := z.x0; let v0 := z.x1
    let u1 := cMul F (cW F) z.x3; let v1 := cMul F (cW F) z.x2
    let u2 := cMul F (cW2 F) z.x5; let v2 := cMul F (cW2 F) z.x4
    let h2 := F.inv (rNat F 2)
    let S0 := cAdd F u0 v0; let d0 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u0 v0)
    let S1 := cAdd F u1 v1; let d1 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u1 v1)
    let S2 := cAdd F u2 v2; let d2 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u2 v2)
    let M1 := cScale F (F.neg h2) (cAdd F (cAdd F S0 S1) S2)
    cNormSq F (cAdd F (cSub F M1 d0) (cSub F d1 d2)) = rNat F 6 ∧
    cNormSq F (cSub F (cSub F M1 d0) (cSub F d1 d2)) = rNat F 6 := by
  let u0 := z.x0; let v0 := z.x1
  let u1 := cMul F (cW F) z.x3; let v1 := cMul F (cW F) z.x2
  let u2 := cMul F (cW2 F) z.x5; let v2 := cMul F (cW2 F) z.x4
  let h2 := F.inv (rNat F 2)
  let S0 := cAdd F u0 v0; let d0 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u0 v0)
  let S1 := cAdd F u1 v1; let d1 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u1 v1)
  let S2 := cAdd F u2 v2; let d2 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u2 v2)
  let M1 := cScale F (F.neg h2) (cAdd F (cAdd F S0 S1) S2)
  have h1c : cConj F (embedZov F zovOne) = cOne F := by rw [embedZov_zovOne]; exact cConj_real F F.one
  have hwc : cConj F (embedZov F zovW) = cW2 F := by rw [embedZov_zovW, cW2_eq_conj]
  have hw2c : cConj F (embedZov F zovW2) = cW F := by rw [embedZov_zovW2, cW2_eq_conj, cConj_conj]
  have nL4 : cNormSq F (inner6 (complexOps F) (taoS6C F).c4 z) = rNat F 6 :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.2.1)
  have nL5 : cNormSq F (inner6 (complexOps F) (taoS6C F).c5 z) = rNat F 6 :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.2.2)
  have ps0 := pair_split F u0 v0; have ps1 := pair_split F u1 v1; have ps2 := pair_split F u2 v2
  have hM1_eq : cAdd F (cAdd F (cScale F (F.neg h2) S0) (cScale F (F.neg h2) S1)) (cScale F (F.neg h2) S2) = M1 := by
    unfold M1; rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
                   ← cLeft_distrib, ← cLeft_distrib]
  constructor
  · have heq : cMul F (cW F) (inner6 (complexOps F) (taoS6C F).c4 z) = cAdd F (cSub F M1 d0) (cSub F d1 d2) := by
      change cMul F (cW F) (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
        (cMul F (cConj F (embedZov F zovOne)) z.x0)) (cMul F (cConj F (embedZov F zovW2)) z.x1))
        (cMul F (cConj F (embedZov F zovW2)) z.x2)) (cMul F (cConj F (embedZov F zovW)) z.x3))
        (cMul F (cConj F (embedZov F zovOne)) z.x4)) (cMul F (cConj F (embedZov F zovW)) z.x5)) = _
      rw [h1c, hwc, hw2c, cOne_mul, cOne_mul, taoS6_sum6_pairs,
          cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib,
          ← cMul_assoc, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc,
          cW_mul_self, cW_mul_cW2, cOne_mul, cOne_mul]
      have h2' : cAdd F z.x3 (cMul F (cW2 F) z.x2) = cAdd F (cScale F (F.neg h2) S1) d1 := by
        have hp := ps1.1; unfold u1 v1 at hp
        rw [← cMul_assoc, ← cMul_assoc, cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul, cW_mul_self] at hp; exact hp
      have h3' : cAdd F z.x5 (cMul F (cW F) z.x4) = cSub F (cScale F (F.neg h2) S2) d2 := by
        have hp := ps2.2; unfold u2 v2 at hp
        rw [← cMul_assoc, ← cMul_assoc, cW_mul_cW2, cOne_mul, cW2_mul_self] at hp; exact hp
      rw [ps0.2, h2', h3']
      change cAdd F (cAdd F (cAdd F (cScale F (F.neg h2) S0) (cNeg F d0)) (cAdd F (cScale F (F.neg h2) S1) d1))
                    (cAdd F (cScale F (F.neg h2) S2) (cNeg F d2)) =
             cAdd F (cAdd F M1 (cNeg F d0)) (cAdd F d1 (cNeg F d2))
      rw [taoS6_combine_wh, hM1_eq]
    rw [← heq, cNormSq_mul, cNormSq_cW, F.one_mul, nL4]
  · have heq : cMul F (cW F) (inner6 (complexOps F) (taoS6C F).c5 z) = cSub F (cSub F M1 d0) (cSub F d1 d2) := by
      change cMul F (cW F) (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
        (cMul F (cConj F (embedZov F zovOne)) z.x0)) (cMul F (cConj F (embedZov F zovW2)) z.x1))
        (cMul F (cConj F (embedZov F zovW)) z.x2)) (cMul F (cConj F (embedZov F zovW2)) z.x3))
        (cMul F (cConj F (embedZov F zovW)) z.x4)) (cMul F (cConj F (embedZov F zovOne)) z.x5)) = _
      rw [h1c, hwc, hw2c, cOne_mul, cOne_mul, taoS6_sum6_pairs,
          cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib, cLeft_distrib,
          ← cMul_assoc, ← cMul_assoc, ← cMul_assoc, ← cMul_assoc,
          cW_mul_self, cW_mul_cW2, cOne_mul, cOne_mul]
      have h2' : cAdd F (cMul F (cW2 F) z.x3) z.x2 = cSub F (cScale F (F.neg h2) S1) d1 := by
        have hp := ps1.2; unfold u1 v1 at hp
        rw [← cMul_assoc, ← cMul_assoc, cW_mul_self, cMul_comm F (cW2 F) (cW F), cW_mul_cW2, cOne_mul] at hp; exact hp
      have h3' : cAdd F (cMul F (cW F) z.x5) z.x4 = cAdd F (cScale F (F.neg h2) S2) d2 := by
        have hp := ps2.1; unfold u2 v2 at hp
        rw [← cMul_assoc, ← cMul_assoc, cW2_mul_self, cW_mul_cW2, cOne_mul] at hp; exact hp
      rw [ps0.2, h2', h3']
      change cAdd F (cAdd F (cAdd F (cScale F (F.neg h2) S0) (cNeg F d0)) (cAdd F (cScale F (F.neg h2) S1) (cNeg F d1)))
                    (cAdd F (cScale F (F.neg h2) S2) d2) =
             cAdd F (cAdd F M1 (cNeg F d0)) (cNeg F (cAdd F d1 (cNeg F d2)))
      rw [taoS6_combine_wh, hM1_eq, cNeg_add_distrib, cNeg_neg]
    rw [← heq, cNormSq_mul, cNormSq_cW, F.one_mul, nL5]

theorem wh4_all_three {R : Type} (F : OrderedRadField R) {Ssum d0 d1 d2 : ComplexOver R} {s : R}
    (nWH0 : cNormSq F (cAdd F (cAdd F (cScale F (F.neg (F.inv (rNat F 2))) Ssum) d0) (cAdd F d1 d2)) = s)
    (nWH1 : cNormSq F (cSub F (cAdd F (cScale F (F.neg (F.inv (rNat F 2))) Ssum) d0) (cAdd F d1 d2)) = s)
    (nWH2 : cNormSq F (cAdd F (cSub F (cScale F (F.neg (F.inv (rNat F 2))) Ssum) d0) (cSub F d1 d2)) = s)
    (nWH3 : cNormSq F (cSub F (cSub F (cScale F (F.neg (F.inv (rNat F 2))) Ssum) d0) (cSub F d1 d2)) = s) :
    (cMul F (cConj F Ssum) d0).re = F.mul (rNat F 2) (cMul F (cConj F d1) d2).re ∧
    (cMul F (cConj F Ssum) d1).re = F.mul (rNat F 2) (cMul F (cConj F d0) d2).re ∧
    (cMul F (cConj F Ssum) d2).re = F.mul (rNat F 2) (cMul F (cConj F d0) d1).re := by
  let h2 := F.inv (rNat F 2)
  let M1 := cScale F (F.neg h2) Ssum
  have wh0 := wh4_re_zero F nWH0 nWH1 nWH2 nWH3
  have wh1 : F.add (cMul F (cConj F M1) d1).re (cMul F (cConj F d0) d2).re = F.zero := by
    have e0 : cAdd F (cAdd F M1 d1) (cAdd F d0 d2) = cAdd F (cAdd F M1 d0) (cAdd F d1 d2) := cAdd_swap4 F M1 d1 d0 d2
    have e1 : cSub F (cAdd F M1 d1) (cAdd F d0 d2) = cAdd F (cSub F M1 d0) (cSub F d1 d2) := by
      change cAdd F (cAdd F M1 d1) (cNeg F (cAdd F d0 d2)) = cAdd F (cAdd F M1 (cNeg F d0)) (cAdd F d1 (cNeg F d2))
      rw [cNeg_add_distrib, cAdd_swap4]
    have e2 : cAdd F (cSub F M1 d1) (cSub F d0 d2) = cSub F (cAdd F M1 d0) (cAdd F d1 d2) := by
      change cAdd F (cAdd F M1 (cNeg F d1)) (cAdd F d0 (cNeg F d2)) = cAdd F (cAdd F M1 d0) (cNeg F (cAdd F d1 d2))
      rw [cNeg_add_distrib, cAdd_swap4]
    have e3 : cSub F (cSub F M1 d1) (cSub F d0 d2) = cSub F (cSub F M1 d0) (cSub F d1 d2) := by
      change cAdd F (cAdd F M1 (cNeg F d1)) (cNeg F (cAdd F d0 (cNeg F d2))) =
             cAdd F (cAdd F M1 (cNeg F d0)) (cNeg F (cAdd F d1 (cNeg F d2)))
      rw [cNeg_add_distrib, cNeg_add_distrib, cNeg_neg, cAdd_swap4]
    exact wh4_re_zero F (e0.symm ▸ nWH0) (e1.symm ▸ nWH2) (e2.symm ▸ nWH1) (e3.symm ▸ nWH3)
  have wh2 : F.add (cMul F (cConj F M1) d2).re (cMul F (cConj F d0) d1).re = F.zero := by
    have e0 : cAdd F (cAdd F M1 d2) (cAdd F d0 d1) = cAdd F (cAdd F M1 d0) (cAdd F d1 d2) := by
      rw [cAdd_swap4 F M1 d2 d0 d1, cAdd_comm F d2 d1]
    have e1 : cSub F (cAdd F M1 d2) (cAdd F d0 d1) = cSub F (cSub F M1 d0) (cSub F d1 d2) := by
      change cAdd F (cAdd F M1 d2) (cNeg F (cAdd F d0 d1)) =
             cAdd F (cAdd F M1 (cNeg F d0)) (cNeg F (cAdd F d1 (cNeg F d2)))
      rw [cNeg_add_distrib, cNeg_add_distrib, cNeg_neg, cAdd_swap4, cAdd_comm F d2 (cNeg F d1)]
    have e2 : cAdd F (cSub F M1 d2) (cSub F d0 d1) = cSub F (cAdd F M1 d0) (cAdd F d1 d2) := by
      change cAdd F (cAdd F M1 (cNeg F d2)) (cAdd F d0 (cNeg F d1)) = cAdd F (cAdd F M1 d0) (cNeg F (cAdd F d1 d2))
      rw [cNeg_add_distrib, cAdd_swap4, cAdd_comm F (cNeg F d2) (cNeg F d1)]
    have e3 : cSub F (cSub F M1 d2) (cSub F d0 d1) = cAdd F (cSub F M1 d0) (cSub F d1 d2) := by
      change cAdd F (cAdd F M1 (cNeg F d2)) (cNeg F (cAdd F d0 (cNeg F d1))) =
             cAdd F (cAdd F M1 (cNeg F d0)) (cAdd F d1 (cNeg F d2))
      rw [cNeg_add_distrib, cNeg_neg, cAdd_swap4, cAdd_comm F (cNeg F d2) d1]
    exact wh4_re_zero F (e0.symm ▸ nWH0) (e1.symm ▸ nWH3) (e2.symm ▸ nWH1) (e3.symm ▸ nWH2)
  have wh_clean : ∀ a b c : ComplexOver R,
      F.add (cMul F (cConj F M1) a).re (cMul F (cConj F b) c).re = F.zero →
      (cMul F (cConj F Ssum) a).re = F.mul (rNat F 2) (cMul F (cConj F b) c).re := fun a b c h => by
    have hM1 : cConj F M1 = cScale F (F.neg h2) (cConj F Ssum) :=
      cExt rfl (by change F.neg (F.mul (F.neg h2) Ssum.im) = F.mul (F.neg h2) (F.neg Ssum.im); rw [rMul_neg])
    rw [hM1, cScale_mul_left] at h
    change F.add (F.mul (F.neg h2) (cMul F (cConj F Ssum) a).re) (cMul F (cConj F b) c).re = F.zero at h
    have hm := congrArg (F.mul (rNat F 2)) h
    rw [rMul_zero, F.left_distrib, ← F.mul_assoc, rMul_neg, F.mul_inv (rNat_succ_ne_zero F 1), rNeg_mul, F.one_mul] at hm
    exact (rSub_eq_zero_iff F).mp ((F.add_comm _ _).trans hm) |>.symm
  exact ⟨wh_clean d0 d1 d2 wh0, wh_clean d1 d0 d2 wh1, wh_clean d2 d0 d1 wh2⟩

theorem collin_exists_dir {R : Type} (F : OrderedRadField R) {S0 S1 S2 : ComplexOver R}
    (nL0 : cNormSq F (cAdd F (cAdd F S0 (cMul F (cW2 F) S1)) (cMul F (cW F) S2)) = rNat F 6)
    (hCol : (cMul F (cConj F (cSub F S1 S0)) (cSub F S2 S0)).im = F.zero) :
    ∃ D : ComplexOver R, D ≠ cZero F ∧
      (cMul F (cConj F D) S1).im = (cMul F (cConj F D) S0).im ∧
      (cMul F (cConj F D) S2).im = (cMul F (cConj F D) S0).im := by
  have eq_or_neC : ∀ a b : ComplexOver R, a = b ∨ a ≠ b := fun a b =>
    match rEq_or_ne F a.re b.re, rEq_or_ne F a.im b.im with
    | Or.inl hr, Or.inl hi => Or.inl (cExt hr hi)
    | Or.inr hr, _ => Or.inr (fun he => hr (congrArg ComplexOver.re he))
    | _, Or.inr hi => Or.inr (fun he => hi (congrArg ComplexOver.im he))
  have sub_im : ∀ X Y : ComplexOver R, (cMul F (cConj F X) (cSub F Y S0)).im = F.zero →
      (cMul F (cConj F X) Y).im = (cMul F (cConj F X) S0).im := fun X Y h => by
    have hsub : cSub F Y S0 = cAdd F Y (cNeg F S0) := rfl
    rw [hsub, cLeft_distrib, cMul_neg] at h; exact (rSub_eq_zero_iff F).mp h
  match eq_or_neC S1 S0 with
  | Or.inr hne =>
    refine ⟨cSub F S1 S0, fun hz => hne (cExt ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.re hz))
                                            ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.im hz))),
            sub_im _ _ (congrArg ComplexOver.im (cNormSq_eq_elem F (cSub F S1 S0))), sub_im _ _ hCol⟩
  | Or.inl h10 =>
    match eq_or_neC S2 S0 with
    | Or.inl h20 =>
      rw [h10, h20] at nL0
      have hwsum : cAdd F (cAdd F (cOne F) (cW2 F)) (cW F) = cZero F := by
        rw [cAdd_assoc, cW_add_cW2, cAdd_neg]
      have hL0z : cAdd F (cAdd F S0 (cMul F (cW2 F) S0)) (cMul F (cW F) S0) = cZero F := by
        have h1 : cAdd F (cAdd F S0 (cMul F (cW2 F) S0)) (cMul F (cW F) S0) =
            cMul F (cAdd F (cAdd F (cOne F) (cW2 F)) (cW F)) S0 := by
          rw [cRight_distrib, cRight_distrib, cOne_mul]
        rw [h1, hwsum, cZero_mul]
      rw [hL0z, cNormSq_zero] at nL0
      exact False.elim (rNat_succ_ne_zero F 5 nL0.symm)
    | Or.inr hne =>
      refine ⟨cSub F S2 S0, fun hz => hne (cExt ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.re hz))
                                              ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.im hz))),
              by rw [h10], sub_im _ _ (congrArg ComplexOver.im (cNormSq_eq_elem F (cSub F S2 S0)))⟩

theorem collapse_scale_ip {R : Type} (F : OrderedRadField R) (D X Y : ComplexOver R) :
    cMul F (cConj F (cMul F (cConj F D) X)) (cMul F (cConj F D) Y) =
    cScale F (cNormSq F D) (cMul F (cConj F X) Y) := by
  rw [cConj_mul, cConj_conj, cScale_eq_cReal_mul, ← cNormSq_eq_elem,
      cMul_assoc F D (cConj F X), cMul_left_comm F (cConj F X) (cConj F D) Y,
      ← cMul_assoc F D (cConj F D), cMul_comm F D (cConj F D)]
  rfl

theorem collapse_L01_rot {R : Type} (F : OrderedRadField R) {D S0 S1 S2 : ComplexOver R} {a0 a1 a2 h : R}
    (hL01 : rSub F (F.add (F.add (cNormSq F S0) (cNormSq F S1)) (cNormSq F S2))
                   (F.add (F.add (cMul F (cConj F S0) S1).re (cMul F (cConj F S1) S2).re)
                          (cMul F (cConj F S2) S0).re) = rNat F 6)
    (hR0 : cMul F (cConj F D) S0 = ⟨a0, h⟩) (hR1 : cMul F (cConj F D) S1 = ⟨a1, h⟩)
    (hR2 : cMul F (cConj F D) S2 = ⟨a2, h⟩) :
    rSub F (F.mul (F.add (F.add a0 a1) a2) (F.add (F.add a0 a1) a2))
           (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))) =
    F.mul (rNat F 6) (cNormSq F D) := by
  let Delta := cNormSq F D
  have hmul := congrArg (F.mul Delta) hL01
  have h0 : rSub F (F.add (F.add (cNormSq F ⟨a0, h⟩) (cNormSq F ⟨a1, h⟩)) (cNormSq F ⟨a2, h⟩))
                   (F.add (F.add (cMul F (cConj F ⟨a0, h⟩) ⟨a1, h⟩).re (cMul F (cConj F ⟨a1, h⟩) ⟨a2, h⟩).re)
                          (cMul F (cConj F ⟨a2, h⟩) ⟨a0, h⟩).re) = F.mul (rNat F 6) Delta := by
    rw [F.mul_comm Delta (rNat F 6)] at hmul; rw [← hmul, ← hR0, ← hR1, ← hR2]
    rw [cNormSq_mul, cNormSq_mul, cNormSq_mul, cNormSq_conj,
        collapse_scale_ip F D S0 S1, collapse_scale_ip F D S1 S2, collapse_scale_ip F D S2 S0]
    change rSub F (F.add (F.add (F.mul Delta (cNormSq F S0)) (F.mul Delta (cNormSq F S1))) (F.mul Delta (cNormSq F S2)))
                  (F.add (F.add (F.mul Delta (cMul F (cConj F S0) S1).re) (F.mul Delta (cMul F (cConj F S1) S2).re))
                         (F.mul Delta (cMul F (cConj F S2) S0).re)) = _
    unfold rSub; rw [← F.left_distrib, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
                     ← rMul_neg, ← F.left_distrib]
  rw [← h0]
  change rSub F (F.mul (F.add (F.add a0 a1) a2) (F.add (F.add a0 a1) a2))
                (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))) =
         rSub F (F.add (F.add (F.add (F.mul a0 a0) (F.mul h h)) (F.add (F.mul a1 a1) (F.mul h h)))
                       (F.add (F.mul a2 a2) (F.mul h h)))
                (F.add (F.add (F.add (F.mul a0 a1) (F.neg (F.mul (F.neg h) h)))
                              (F.add (F.mul a1 a2) (F.neg (F.mul (F.neg h) h))))
                       (F.add (F.mul a2 a0) (F.neg (F.mul (F.neg h) h))))
  exact poly5_eq F a0 a1 a2 h F.zero
    (rSubE (.mul (.add (.add .v0 .v1) .v2) (.add (.add .v0 .v1) .v2))
           (.mul (rNatE 3) (.add (.add (.mul .v0 .v1) (.mul .v1 .v2)) (.mul .v2 .v0))))
    (rSubE (.add (.add (.add (.mul .v0 .v0) (.mul .v3 .v3)) (.add (.mul .v1 .v1) (.mul .v3 .v3)))
                 (.add (.mul .v2 .v2) (.mul .v3 .v3)))
           (.add (.add (.add (.mul .v0 .v1) (.neg (.mul (.neg .v3) .v3)))
                       (.add (.mul .v1 .v2) (.neg (.mul (.neg .v3) .v3))))
                 (.add (.mul .v2 .v0) (.neg (.mul (.neg .v3) .v3))))) rfl

theorem collapse_kill_R_aux {R : Type} (F : OrderedRadField R) {Delta b : R} {Q : ComplexOver R}
    (hDelta : F.Pos Delta) (hb6 : F.mul b b = F.mul (rNat F 6) Delta)
    (hN : F.add (F.mul (rNat F 3) (F.add (F.mul b b) (F.mul F.zero F.zero))) (F.mul (rNat F 4) (cNormSq F Q)) = F.mul (rNat F 12) Delta) :
    False := by
  rw [rMul_zero, rAdd_zero, hb6] at hN
  have hpos : F.Pos (F.add (F.add (F.mul (rNat F 6) Delta) (F.mul (F.mul (rNat F 2) Q.re) (F.mul (rNat F 2) Q.re)))
                           (F.mul (F.mul (rNat F 2) Q.im) (F.mul (rNat F 2) Q.im))) :=
    rPos_add_sq F (rPos_add_sq F (F.pos_mul (rNat_pos F 5) hDelta))
  have hz0 : F.add (F.add (F.mul (rNat F 6) Delta) (F.mul (F.mul (rNat F 2) Q.re) (F.mul (rNat F 2) Q.re)))
                   (F.mul (F.mul (rNat F 2) Q.im) (F.mul (rNat F 2) Q.im)) = F.zero := by
    rw [← (rSub_eq_zero_iff F).mpr hN]
    exact poly5_eq F Delta Q.re Q.im F.zero F.zero
      (.add (.add (.mul (rNatE 6) .v0) (.mul (.mul (rNatE 2) .v1) (.mul (rNatE 2) .v1)))
            (.mul (.mul (rNatE 2) .v2) (.mul (rNatE 2) .v2)))
      (rSubE (.add (.mul (rNatE 3) (.mul (rNatE 6) .v0))
                   (.mul (rNatE 4) (.add (.mul .v1 .v1) (.mul .v2 .v2))))
             (.mul (rNatE 12) .v0)) rfl
  exact rPos_ne_zero F hpos hz0

theorem collapse_kill_R {R : Type} (F : OrderedRadField R) {Delta h b0 b1 b2 : R} {Q0 Q1 Q2 : ComplexOver R}
    (hDelta : F.Pos Delta)
    (hL : rSub F (F.mul (F.add (F.add b0 b1) b2) (F.add (F.add b0 b1) b2))
                 (F.mul (rNat F 3) (F.add (F.add (F.mul b0 b1) (F.mul b1 b2)) (F.mul b2 b0))) = F.mul (rNat F 6) Delta)
    (h1 : F.add (F.mul (rNat F 3) (F.add (F.mul b1 b1) (F.mul h h))) (F.mul (rNat F 4) (cNormSq F Q1)) = F.mul (rNat F 12) Delta)
    (h2 : F.add (F.mul (rNat F 3) (F.add (F.mul b2 b2) (F.mul h h))) (F.mul (rNat F 4) (cNormSq F Q2)) = F.mul (rNat F 12) Delta)
    (hi1 : (cMul F (cConj F ⟨b1, h⟩) Q1).im = F.zero)
    (hi2 : (cMul F (cConj F ⟨b2, h⟩) Q2).im = F.zero)
    (hw0 : (cMul F (cConj F (cAdd F (cAdd F ⟨b0, h⟩ ⟨b1, h⟩) ⟨b2, h⟩)) Q0).re = F.mul (rNat F 2) (cMul F (cConj F Q1) Q2).re)
    (hw1 : (cMul F (cConj F (cAdd F (cAdd F ⟨b0, h⟩ ⟨b1, h⟩) ⟨b2, h⟩)) Q1).re = F.mul (rNat F 2) (cMul F (cConj F Q0) Q2).re)
    (hw2 : (cMul F (cConj F (cAdd F (cAdd F ⟨b0, h⟩ ⟨b1, h⟩) ⟨b2, h⟩)) Q2).re = F.mul (rNat F 2) (cMul F (cConj F Q0) Q1).re) :
    F.add (F.mul b0 b0) (F.mul h h) ≠ F.zero := fun hz => by
  have ⟨hb0, hh0⟩ := rSum_sq_eq_zero F hz
  rw [hb0] at hL hw0 hw1 hw2; rw [hh0] at h1 h2 hi1 hi2 hw0 hw1 hw2
  have hL' : rSub F (F.add (F.mul b1 b1) (F.mul b2 b2)) (F.mul b1 b2) = F.mul (rNat F 6) Delta := by
    rw [← hL]
    exact poly2_eq F b1 b2
      (rSubE (.add (.mul .v0 .v0) (.mul .v1 .v1)) (.mul .v0 .v1))
      (rSubE (.mul (.add (.add .zero .v0) .v1) (.add (.add .zero .v0) .v1))
             (.mul (rNatE 3) (.add (.add (.mul .zero .v0) (.mul .v0 .v1)) (.mul .v1 .zero)))) rfl
  have hb1_ne : b1 ≠ F.zero := fun h0 => by
    rw [h0, rMul_zero, F.zero_add, rZero_mul] at hL'
    unfold rSub at hL'; rw [rNeg_zero, rAdd_zero] at hL'
    exact collapse_kill_R_aux F hDelta hL' h2
  have hb2_ne : b2 ≠ F.zero := fun h0 => by
    rw [h0, rMul_zero, rAdd_zero, rMul_zero] at hL'
    unfold rSub at hL'; rw [rNeg_zero, rAdd_zero] at hL'
    exact collapse_kill_R_aux F hDelta hL' h1
  have hq1im : Q1.im = F.zero := by
    change F.add (F.mul b1 Q1.im) (F.mul (F.neg F.zero) Q1.re) = F.zero at hi1
    rw [rNeg_zero, rZero_mul, rAdd_zero] at hi1
    exact match rMul_eq_zero F hi1 with | Or.inl h => False.elim (hb1_ne h) | Or.inr h => h
  have hq2im : Q2.im = F.zero := by
    change F.add (F.mul b2 Q2.im) (F.mul (F.neg F.zero) Q2.re) = F.zero at hi2
    rw [rNeg_zero, rZero_mul, rAdd_zero] at hi2
    exact match rMul_eq_zero F hi2 with | Or.inl h => False.elim (hb2_ne h) | Or.inr h => h
  have hN1' : F.add (F.mul (rNat F 3) (F.mul b1 b1)) (F.mul (rNat F 4) (F.mul Q1.re Q1.re)) = F.mul (rNat F 12) Delta := by
    unfold cNormSq at h1; rw [hq1im, rMul_zero, rAdd_zero, rAdd_zero] at h1; exact h1
  have hN2' : F.add (F.mul (rNat F 3) (F.mul b2 b2)) (F.mul (rNat F 4) (F.mul Q2.re Q2.re)) = F.mul (rNat F 12) Delta := by
    unfold cNormSq at h2; rw [hq2im, rMul_zero, rAdd_zero, rAdd_zero] at h2; exact h2
  have hW0' : F.mul (F.add b1 b2) Q0.re = F.mul (rNat F 2) (F.mul Q1.re Q2.re) := by
    change F.add (F.mul (F.add (F.add F.zero b1) b2) Q0.re)
                 (F.neg (F.mul (F.neg (F.add (F.add F.zero F.zero) F.zero)) Q0.im)) =
           F.mul (rNat F 2) (F.add (F.mul Q1.re Q2.re) (F.neg (F.mul (F.neg Q1.im) Q2.im))) at hw0
    rw [F.zero_add, F.zero_add, F.zero_add, rNeg_zero, rZero_mul, rNeg_zero, rAdd_zero,
        hq1im, rNeg_zero, rZero_mul, rNeg_zero, rAdd_zero] at hw0; exact hw0
  have hW1' : F.mul (F.add b1 b2) Q1.re = F.mul (rNat F 2) (F.mul Q0.re Q2.re) := by
    change F.add (F.mul (F.add (F.add F.zero b1) b2) Q1.re)
                 (F.neg (F.mul (F.neg (F.add (F.add F.zero F.zero) F.zero)) Q1.im)) =
           F.mul (rNat F 2) (F.add (F.mul Q0.re Q2.re) (F.neg (F.mul (F.neg Q0.im) Q2.im))) at hw1
    rw [F.zero_add, F.zero_add, F.zero_add, rNeg_zero, rZero_mul, rNeg_zero, rAdd_zero,
        hq2im, rMul_zero, rNeg_zero, rAdd_zero] at hw1; exact hw1
  have hW2' : F.mul (F.add b1 b2) Q2.re = F.mul (rNat F 2) (F.mul Q0.re Q1.re) := by
    change F.add (F.mul (F.add (F.add F.zero b1) b2) Q2.re)
                 (F.neg (F.mul (F.neg (F.add (F.add F.zero F.zero) F.zero)) Q2.im)) =
           F.mul (rNat F 2) (F.add (F.mul Q0.re Q1.re) (F.neg (F.mul (F.neg Q0.im) Q1.im))) at hw2
    rw [F.zero_add, F.zero_add, F.zero_add, rNeg_zero, rZero_mul, rNeg_zero, rAdd_zero,
        hq1im, rMul_zero, rNeg_zero, rAdd_zero] at hw2; exact hw2
  exact case_zero_S0_impossible F hDelta hL' hN1' hN2' hW0' hW1' hW2'

theorem collapse_extract_tau {R : Type} (F : OrderedRadField R) {Delta h ak : R} {Kk : ComplexOver R}
    (hnz : F.add (F.mul ak ak) (F.mul h h) ≠ F.zero)
    (him : (cMul F (cConj F ⟨ak, h⟩) Kk).im = F.zero)
    (hkn : F.add (F.mul (rNat F 3) (F.add (F.mul ak ak) (F.mul h h))) (F.mul (rNat F 4) (cNormSq F Kk)) = F.mul (rNat F 12) Delta) :
    ∃ τk : R,
      Kk = cScale F (F.mul (F.mul F.s3 (F.inv (rNat F 2))) τk) ⟨ak, h⟩ ∧
      F.mul (F.add F.one (F.mul τk τk)) (F.add (F.mul ak ak) (F.mul h h)) = F.mul (rNat F 4) Delta := by
  let h2 := F.inv (rNat F 2)
  let rk := (cMul F (cConj F ⟨ak, h⟩) Kk).re
  let tk := F.mul rk (F.inv (F.add (F.mul ak ak) (F.mul h h)))
  let τk := F.mul (F.mul (rNat F 2) F.s3) (F.mul tk (F.inv (rNat F 3)))
  have htk_eq : F.mul (F.mul F.s3 h2) τk = tk := by
    unfold τk
    rw [← F.mul_assoc, F.mul_assoc F.s3 h2 (F.mul (rNat F 2) F.s3),
        ← F.mul_assoc h2 (rNat F 2) F.s3, F.mul_comm h2 (rNat F 2), F.mul_inv (rNat_succ_ne_zero F 1), F.one_mul,
        rS3_sq F, F.mul_comm tk (F.inv (rNat F 3)),
        ← F.mul_assoc (rNat F 3) (F.inv (rNat F 3)) tk, F.mul_inv (rNat_succ_ne_zero F 2), F.one_mul]
  have hKk : Kk = cScale F tk ⟨ak, h⟩ := by
    have hRc : cConj F ⟨ak, h⟩ ≠ cZero F := fun hc =>
      hnz (by change cNormSq F ⟨ak, h⟩ = F.zero; rw [← cNormSq_conj F ⟨ak, h⟩, hc]; exact cNormSq_zero F)
    apply cMul_left_cancel F hRc
    have hnsq : cMul F (cConj F ⟨ak, h⟩) ⟨ak, h⟩ = cReal F (F.add (F.mul ak ak) (F.mul h h)) :=
      cNormSq_eq_elem F ⟨ak, h⟩
    rw [cScale_mul_right, cScale_eq_cReal_mul, hnsq, ← cReal_mul]
    apply cExt
    · change rk = F.mul tk (F.add (F.mul ak ak) (F.mul h h))
      unfold tk; rw [F.mul_assoc, rInv_mul F hnz, rMul_one]
    · exact him
  have hKk' : Kk = cScale F (F.mul (F.mul F.s3 h2) τk) ⟨ak, h⟩ := by rw [htk_eq]; exact hKk
  have hN : F.mul (F.add F.one (F.mul τk τk)) (F.add (F.mul ak ak) (F.mul h h)) = F.mul (rNat F 4) Delta := by
    rw [hKk', cScale_eq_cReal_mul, cNormSq_mul] at hkn
    have h4s : F.mul (rNat F 4) (cNormSq F (cReal F (F.mul (F.mul F.s3 h2) τk))) = F.mul (rNat F 3) (F.mul τk τk) := by
      change F.mul (rNat F 4) (F.add (F.mul (F.mul (F.mul F.s3 h2) τk) (F.mul (F.mul F.s3 h2) τk)) (F.mul F.zero F.zero)) = _
      rw [rMul_zero, rAdd_zero]
      have hfac : F.mul (rNat F 4) (F.mul (F.mul (F.mul F.s3 h2) τk) (F.mul (F.mul F.s3 h2) τk)) =
          F.mul (F.mul (F.mul (rNat F 2) (F.mul F.s3 h2)) (F.mul (rNat F 2) (F.mul F.s3 h2))) (F.mul τk τk) :=
        poly2_eq F (F.mul F.s3 h2) τk
          (.mul (rNatE 4) (.mul (.mul .v0 .v1) (.mul .v0 .v1)))
          (.mul (.mul (.mul (rNatE 2) .v0) (.mul (rNatE 2) .v0)) (.mul .v1 .v1)) rfl
      rw [hfac, rMul2_inv2, rS3_sq F]
    rw [← F.mul_assoc, h4s] at hkn
    have hcn : cNormSq F ⟨ak, h⟩ = F.add (F.mul ak ak) (F.mul h h) := rfl
    rw [hcn] at hkn
    have h12 : F.mul (rNat F 12) Delta = F.mul (rNat F 3) (F.mul (rNat F 4) Delta) := by rw [← F.mul_assoc, ← rNat_mul]
    rw [h12, F.mul_assoc (rNat F 3) (F.mul τk τk)] at hkn
    have h3f : F.mul (rNat F 3) (F.mul (F.add F.one (F.mul τk τk)) (F.add (F.mul ak ak) (F.mul h h))) =
               F.mul (rNat F 3) (F.mul (rNat F 4) Delta) := by
      rw [rRight_distrib, F.one_mul, F.left_distrib]; exact hkn
    exact rMul_left_cancel F (rNat_succ_ne_zero F 2) h3f
  exact ⟨τk, hKk', hN⟩

theorem collapse_wh_tau {R : Type} (F : OrderedRadField R) {h a0 a1 a2 ak ai aj τk τi τj : R}
    (hw : (cMul F (cConj F (cAdd F (cAdd F ⟨a0, h⟩ ⟨a1, h⟩) ⟨a2, h⟩))
                  (cScale F (F.mul (F.mul F.s3 (F.inv (rNat F 2))) τk) ⟨ak, h⟩)).re =
          F.mul (rNat F 2) (cMul F (cConj F (cScale F (F.mul (F.mul F.s3 (F.inv (rNat F 2))) τi) ⟨ai, h⟩))
                                   (cScale F (F.mul (F.mul F.s3 (F.inv (rNat F 2))) τj) ⟨aj, h⟩)).re) :
    F.mul τk (F.add (F.mul (F.add (F.add a0 a1) a2) ak) (F.mul (rNat F 3) (F.mul h h))) =
    F.mul F.s3 (F.mul (F.mul τi τj) (F.add (F.mul ai aj) (F.mul h h))) := by
  let h2 := F.inv (rNat F 2)
  have hmul := congrArg (F.mul (rNat F 2)) hw
  have hlhs : F.mul (rNat F 2)
      (cMul F (cConj F (cAdd F (cAdd F ⟨a0, h⟩ ⟨a1, h⟩) ⟨a2, h⟩))
              (cScale F (F.mul (F.mul F.s3 h2) τk) ⟨ak, h⟩)).re =
      F.mul F.s3 (F.mul τk (F.add (F.mul (F.add (F.add a0 a1) a2) ak) (F.mul (rNat F 3) (F.mul h h)))) := by
    change F.mul (rNat F 2)
      (F.add (F.mul (F.add (F.add a0 a1) a2) (F.mul (F.mul (F.mul F.s3 h2) τk) ak))
             (F.neg (F.mul (F.neg (F.add (F.add h h) h)) (F.mul (F.mul (F.mul F.s3 h2) τk) h)))) = _
    have h3h : F.add (F.add h h) h = F.mul (rNat F 3) h :=
      poly2_eq F h F.zero (.add (.add .v0 .v0) .v0) (.mul (rNatE 3) .v0) rfl
    rw [h3h, rNeg_mul, rNeg_neg]
    have hfac : F.mul (rNat F 2)
        (F.add (F.mul (F.add (F.add a0 a1) a2) (F.mul (F.mul (F.mul F.s3 h2) τk) ak))
               (F.mul (F.mul (rNat F 3) h) (F.mul (F.mul (F.mul F.s3 h2) τk) h))) =
        F.mul (F.mul (rNat F 2) (F.mul F.s3 h2))
              (F.mul τk (F.add (F.mul (F.add (F.add a0 a1) a2) ak) (F.mul (rNat F 3) (F.mul h h)))) :=
      poly5_eq F (F.add (F.add a0 a1) a2) ak h (F.mul F.s3 h2) τk
        (.mul (rNatE 2) (.add (.mul .v0 (.mul (.mul .v3 .v4) .v1))
                              (.mul (.mul (rNatE 3) .v2) (.mul (.mul .v3 .v4) .v2))))
        (.mul (.mul (rNatE 2) .v3) (.mul .v4 (.add (.mul .v0 .v1) (.mul (rNatE 3) (.mul .v2 .v2))))) rfl
    rw [hfac, rMul2_inv2]
  have hrhs : F.mul (rNat F 2)
      (F.mul (rNat F 2) (cMul F (cConj F (cScale F (F.mul (F.mul F.s3 h2) τi) ⟨ai, h⟩))
                                (cScale F (F.mul (F.mul F.s3 h2) τj) ⟨aj, h⟩)).re) =
      F.mul F.s3 (F.mul F.s3 (F.mul (F.mul τi τj) (F.add (F.mul ai aj) (F.mul h h)))) := by
    change F.mul (rNat F 2) (F.mul (rNat F 2)
      (F.add (F.mul (F.mul (F.mul (F.mul F.s3 h2) τi) ai) (F.mul (F.mul (F.mul F.s3 h2) τj) aj))
             (F.neg (F.mul (F.neg (F.mul (F.mul (F.mul F.s3 h2) τi) h)) (F.mul (F.mul (F.mul F.s3 h2) τj) h))))) = _
    have t1 : F.mul (F.mul (F.mul (F.mul F.s3 h2) τi) ai) (F.mul (F.mul (F.mul F.s3 h2) τj) aj) =
        F.mul (F.mul (F.mul F.s3 h2) (F.mul F.s3 h2)) (F.mul (F.mul τi τj) (F.mul ai aj)) :=
      poly5_eq F (F.mul F.s3 h2) τi τj ai aj
        (.mul (.mul (.mul .v0 .v1) .v3) (.mul (.mul .v0 .v2) .v4))
        (.mul (.mul .v0 .v0) (.mul (.mul .v1 .v2) (.mul .v3 .v4))) rfl
    have t2 : F.neg (F.mul (F.neg (F.mul (F.mul (F.mul F.s3 h2) τi) h)) (F.mul (F.mul (F.mul F.s3 h2) τj) h)) =
        F.mul (F.mul (F.mul F.s3 h2) (F.mul F.s3 h2)) (F.mul (F.mul τi τj) (F.mul h h)) :=
      poly5_eq F (F.mul F.s3 h2) τi τj h F.zero
        (.neg (.mul (.neg (.mul (.mul .v0 .v1) .v3)) (.mul (.mul .v0 .v2) .v3)))
        (.mul (.mul .v0 .v0) (.mul (.mul .v1 .v2) (.mul .v3 .v3))) rfl
    rw [t1, t2]
    have hfac : F.mul (rNat F 2) (F.mul (rNat F 2)
        (F.add (F.mul (F.mul (F.mul F.s3 h2) (F.mul F.s3 h2)) (F.mul (F.mul τi τj) (F.mul ai aj)))
               (F.mul (F.mul (F.mul F.s3 h2) (F.mul F.s3 h2)) (F.mul (F.mul τi τj) (F.mul h h))))) =
        F.mul (F.mul (rNat F 2) (F.mul F.s3 h2))
              (F.mul (F.mul (rNat F 2) (F.mul F.s3 h2))
                     (F.mul (F.mul τi τj) (F.add (F.mul ai aj) (F.mul h h)))) :=
      poly5_eq F (F.mul F.s3 h2) (F.mul τi τj) (F.mul ai aj) (F.mul h h) F.zero
        (.mul (rNatE 2) (.mul (rNatE 2) (.add (.mul (.mul .v0 .v0) (.mul .v1 .v2))
                                              (.mul (.mul .v0 .v0) (.mul .v1 .v3)))))
        (.mul (.mul (rNatE 2) .v0) (.mul (.mul (rNatE 2) .v0) (.mul .v1 (.add .v2 .v3)))) rfl
    rw [hfac, rMul2_inv2]
  rw [hlhs, hrhs] at hmul
  exact rMul_left_cancel F (rS3_ne_zero F) hmul

theorem collapse_rec_pair {R : Type} (F : OrderedRadField R) {D uu vv : ComplexOver R} {h ak τk : R}
    (hSk : cMul F (cConj F D) (cAdd F uu vv) = ⟨ak, h⟩)
    (hKk : cMul F (cConj F D) (cMul F (cImag F (F.neg (F.mul F.s3 (F.inv (rNat F 2))))) (cSub F uu vv)) =
      cScale F (F.mul (F.mul F.s3 (F.inv (rNat F 2))) τk) ⟨ak, h⟩)
    (hru : cScale F (F.mul (rNat F 2) F.s3) uu =
      cAdd F (cScale F F.s3 (cAdd F uu vv))
             (cMul F (cImag F (rNat F 2)) (cMul F (cImag F (F.neg (F.mul F.s3 (F.inv (rNat F 2))))) (cSub F uu vv))))
    (hrv : cScale F (F.mul (rNat F 2) F.s3) vv =
      cSub F (cScale F F.s3 (cAdd F uu vv))
             (cMul F (cImag F (rNat F 2)) (cMul F (cImag F (F.neg (F.mul F.s3 (F.inv (rNat F 2))))) (cSub F uu vv)))) :
    cScale F (rNat F 2) (cMul F (cConj F D) uu) = cMul F ⟨F.one, τk⟩ ⟨ak, h⟩ ∧
    cScale F (rNat F 2) (cMul F (cConj F D) vv) = cMul F ⟨F.one, F.neg τk⟩ ⟨ak, h⟩ := by
  let h2 := F.inv (rNat F 2)
  have cancelS3 : ∀ X Y : ComplexOver R, cScale F F.s3 X = cScale F F.s3 Y → X = Y := fun X Y he =>
    cExt (rMul_left_cancel F (rS3_ne_zero F) (congrArg ComplexOver.re he))
         (rMul_left_cancel F (rS3_ne_zero F) (congrArg ComplexOver.im he))
  have him2 : cMul F (cImag F (rNat F 2)) (cScale F (F.mul (F.mul F.s3 h2) τk) ⟨ak, h⟩) =
      cScale F F.s3 (cMul F (cImag F τk) ⟨ak, h⟩) := by
    apply cExt
    · change F.add (F.mul F.zero _) (F.neg (F.mul (rNat F 2) (F.mul (F.mul (F.mul F.s3 h2) τk) h))) =
             F.mul F.s3 (F.add (F.mul F.zero ak) (F.neg (F.mul τk h)))
      rw [rZero_mul, F.zero_add, rZero_mul, F.zero_add, rMul_neg,
          ← F.mul_assoc (rNat F 2), ← F.mul_assoc (rNat F 2), rMul2_inv2, F.mul_assoc]
    · change F.add (F.mul F.zero _) (F.mul (rNat F 2) (F.mul (F.mul (F.mul F.s3 h2) τk) ak)) =
             F.mul F.s3 (F.add (F.mul F.zero h) (F.mul τk ak))
      rw [rZero_mul, F.zero_add, rZero_mul, F.zero_add,
          ← F.mul_assoc (rNat F 2), ← F.mul_assoc (rNat F 2), rMul2_inv2, F.mul_assoc]
  have hsplit : ∀ (t : R), cAdd F ⟨ak, h⟩ (cMul F (cImag F t) ⟨ak, h⟩) = cMul F ⟨F.one, t⟩ ⟨ak, h⟩ := fun t => by
    have h1 : ⟨F.one, t⟩ = cAdd F (cOne F) (cImag F t) := cExt (rAdd_zero F F.one).symm (F.zero_add t).symm
    rw [h1, cRight_distrib, cOne_mul]
  have hL : ∀ X : ComplexOver R, cScale F F.s3 (cScale F (rNat F 2) X) = cScale F (F.mul (rNat F 2) F.s3) X := fun X => by
    rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, ← cMul_assoc, ← cReal_mul, F.mul_comm F.s3]
  constructor
  · apply cancelS3
    have hmul := congrArg (cMul F (cConj F D)) hru
    rw [cScale_mul_right, cLeft_distrib, cScale_mul_right, hSk, cMul_left_comm, hKk, him2] at hmul
    rw [hL, hmul, ← hsplit τk, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, ← cLeft_distrib]
  · apply cancelS3
    have hmul := congrArg (cMul F (cConj F D)) hrv
    have hsub_c : ∀ X Y : ComplexOver R, cSub F X Y = cAdd F X (cNeg F Y) := fun _ _ => rfl
    rw [hsub_c, cScale_mul_right, cLeft_distrib, cMul_neg, cScale_mul_right, hSk, cMul_left_comm, hKk, him2] at hmul
    have hnegI : cNeg F (cMul F (cImag F τk) ⟨ak, h⟩) = cMul F (cImag F (F.neg τk)) ⟨ak, h⟩ := by
      rw [← cNeg_mul]; apply congrArg (fun x => cMul F x ⟨ak, h⟩); exact cExt (rNeg_zero F) rfl
    rw [hL, hmul, ← hsplit (F.neg τk), cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul,
        ← cMul_neg, hnegI, ← cLeft_distrib]

/-- Any unit-modulus vector `z` unbiased to `{I_6, S_6}` yields a nonzero rotation `D` and
    a solution `(Delta, h, a0, a1, a2, τ0, τ1, τ2)` of `CollapseSys` from which `z` recovers linearly. -/
theorem unbiased_unit_to_collapseSys {R : Type} (F : OrderedRadField R) {z : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F F.one) (cReal F (rNat F 6)) z) :
    ∃ (D : ComplexOver R) (Delta h a0 a1 a2 τ0 τ1 τ2 : R),
      D ≠ cZero F ∧ Delta = cNormSq F D ∧
      CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2 ∧
      cScale F (rNat F 2) (cMul F (cConj F D) z.x0) = cMul F ⟨F.one, τ0⟩ ⟨a0, h⟩ ∧
      cScale F (rNat F 2) (cMul F (cConj F D) z.x1) = cMul F ⟨F.one, F.neg τ0⟩ ⟨a0, h⟩ ∧
      cScale F (rNat F 2) (cMul F (cConj F D) z.x2) = cMul F (cW2 F) (cMul F ⟨F.one, F.neg τ1⟩ ⟨a1, h⟩) ∧
      cScale F (rNat F 2) (cMul F (cConj F D) z.x3) = cMul F (cW2 F) (cMul F ⟨F.one, τ1⟩ ⟨a1, h⟩) ∧
      cScale F (rNat F 2) (cMul F (cConj F D) z.x4) = cMul F (cW F) (cMul F ⟨F.one, F.neg τ2⟩ ⟨a2, h⟩) ∧
      cScale F (rNat F 2) (cMul F (cConj F D) z.x5) = cMul F (cW F) (cMul F ⟨F.one, τ2⟩ ⟨a2, h⟩) := by
  have hz0 : cNormSq F z.x0 = F.one := cReal_inj F ((cNormSq_eq_elem F z.x0).symm.trans hu.1.1)
  have hz1 : cNormSq F z.x1 = F.one := cReal_inj F ((cNormSq_eq_elem F z.x1).symm.trans hu.1.2.1)
  have hz2 : cNormSq F z.x2 = F.one := cReal_inj F ((cNormSq_eq_elem F z.x2).symm.trans hu.1.2.2.1)
  have hz3 : cNormSq F z.x3 = F.one := cReal_inj F ((cNormSq_eq_elem F z.x3).symm.trans hu.1.2.2.2.1)
  have hz4 : cNormSq F z.x4 = F.one := cReal_inj F ((cNormSq_eq_elem F z.x4).symm.trans hu.1.2.2.2.2.1)
  have hz5 : cNormSq F z.x5 = F.one := cReal_inj F ((cNormSq_eq_elem F z.x5).symm.trans hu.1.2.2.2.2.2)
  let u0 := z.x0; let v0 := z.x1
  let u1 := cMul F (cW F) z.x3; let v1 := cMul F (cW F) z.x2
  let u2 := cMul F (cW2 F) z.x5; let v2 := cMul F (cW2 F) z.x4
  let h2 := F.inv (rNat F 2)
  let S0 := cAdd F u0 v0; let d0 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u0 v0)
  let S1 := cAdd F u1 v1; let d1 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u1 v1)
  let S2 := cAdd F u2 v2; let d2 := cMul F (cImag F (F.neg (F.mul F.s3 h2))) (cSub F u2 v2)
  have hu1n : cNormSq F u1 = F.one := by unfold u1; rw [cNormSq_mul, cNormSq_cW, hz3, F.one_mul]
  have hv1n : cNormSq F v1 = F.one := by unfold v1; rw [cNormSq_mul, cNormSq_cW, hz2, F.one_mul]
  have hu2n : cNormSq F u2 = F.one := by unfold u2; rw [cNormSq_mul, cNormSq_cW2, hz5, F.one_mul]
  have hv2n : cNormSq F v2 = F.one := by unfold v2; rw [cNormSq_mul, cNormSq_cW2, hz4, F.one_mul]
  have po0 := pair_ortho_norm F hz0 hz1
  have po1 := pair_ortho_norm F hu1n hv1n
  have po2 := pair_ortho_norm F hu2n hv2n
  have ⟨nL0, nL1⟩ := taoS6_L0_L1_norms F hu
  have ⟨hCol, hL01⟩ := collin_and_L01 F nL0 nL1
  have ⟨nWH0, nWH1⟩ := taoS6_wh01_norms F hu
  have ⟨nWH2, nWH3⟩ := taoS6_wh23_norms F hu
  have ⟨hW0, hW1, hW2⟩ := wh4_all_three F nWH0 nWH1 nWH2 nWH3
  let ⟨D, hDne, hIm1, hIm2⟩ := collin_exists_dir F nL0 hCol
  let Delta := cNormSq F D
  have hDelta : F.Pos Delta := cNormSq_pos F hDne
  let a0 := (cMul F (cConj F D) S0).re; let a1 := (cMul F (cConj F D) S1).re; let a2 := (cMul F (cConj F D) S2).re
  let h := (cMul F (cConj F D) S0).im
  have hR0 : cMul F (cConj F D) S0 = ⟨a0, h⟩ := rfl
  have hR1 : cMul F (cConj F D) S1 = ⟨a1, h⟩ := cExt rfl hIm1
  have hR2 : cMul F (cConj F D) S2 = ⟨a2, h⟩ := cExt rfl hIm2
  have hK0im : (cMul F (cConj F ⟨a0, h⟩) (cMul F (cConj F D) d0)).im = F.zero := by
    rw [← hR0, collapse_scale_ip]; change F.mul Delta (cMul F (cConj F S0) d0).im = F.zero; rw [po0.1, rMul_zero]
  have hK1im : (cMul F (cConj F ⟨a1, h⟩) (cMul F (cConj F D) d1)).im = F.zero := by
    rw [← hR1, collapse_scale_ip]; change F.mul Delta (cMul F (cConj F S1) d1).im = F.zero; rw [po1.1, rMul_zero]
  have hK2im : (cMul F (cConj F ⟨a2, h⟩) (cMul F (cConj F D) d2)).im = F.zero := by
    rw [← hR2, collapse_scale_ip]; change F.mul Delta (cMul F (cConj F S2) d2).im = F.zero; rw [po2.1, rMul_zero]
  have hKN : ∀ (ak : R) (Sk dk : ComplexOver R), cMul F (cConj F D) Sk = ⟨ak, h⟩ →
      F.add (F.mul (rNat F 3) (cNormSq F Sk)) (F.mul (rNat F 4) (cNormSq F dk)) = rNat F 12 →
      F.add (F.mul (rNat F 3) (F.add (F.mul ak ak) (F.mul h h))) (F.mul (rNat F 4) (cNormSq F (cMul F (cConj F D) dk))) = F.mul (rNat F 12) Delta :=
    fun ak Sk dk hRk hpo => by
      change F.add (F.mul (rNat F 3) (cNormSq F ⟨ak, h⟩)) _ = _
      rw [← hRk, cNormSq_mul, cNormSq_mul, cNormSq_conj, F.mul_comm Delta (cNormSq F Sk),
          F.mul_comm Delta (cNormSq F dk), ← F.mul_assoc, ← F.mul_assoc, ← rRight_distrib, hpo]
  have hKN0 := hKN a0 S0 d0 hR0 po0.2.1
  have hKN1 := hKN a1 S1 d1 hR1 po1.2.1
  have hKN2 := hKN a2 S2 d2 hR2 po2.2.1
  have hRsum : cMul F (cConj F D) (cAdd F (cAdd F S0 S1) S2) = cAdd F (cAdd F ⟨a0, h⟩ ⟨a1, h⟩) ⟨a2, h⟩ := by
    rw [cLeft_distrib, cLeft_distrib, hR0, hR1, hR2]
  have hKW : ∀ (dk di dj : ComplexOver R),
      (cMul F (cConj F (cAdd F (cAdd F S0 S1) S2)) dk).re = F.mul (rNat F 2) (cMul F (cConj F di) dj).re →
      (cMul F (cConj F (cAdd F (cAdd F ⟨a0, h⟩ ⟨a1, h⟩) ⟨a2, h⟩)) (cMul F (cConj F D) dk)).re =
      F.mul (rNat F 2) (cMul F (cConj F (cMul F (cConj F D) di)) (cMul F (cConj F D) dj)).re := fun dk di dj hW => by
    rw [← hRsum, collapse_scale_ip, collapse_scale_ip]
    change F.mul Delta (cMul F (cConj F (cAdd F (cAdd F S0 S1) S2)) dk).re =
           F.mul (rNat F 2) (F.mul Delta (cMul F (cConj F di) dj).re)
    rw [hW, ← F.mul_assoc, F.mul_comm Delta (rNat F 2), F.mul_assoc]
  have hKW0 := hKW d0 d1 d2 hW0; have hKW1 := hKW d1 d0 d2 hW1; have hKW2 := hKW d2 d0 d1 hW2
  have hL01_rot := collapse_L01_rot F hL01 hR0 hR1 hR2
  have hNZ0 : F.add (F.mul a0 a0) (F.mul h h) ≠ F.zero :=
    collapse_kill_R F hDelta hL01_rot hKN1 hKN2 hK1im hK2im hKW0 hKW1 hKW2
  have hNZ1 : F.add (F.mul a1 a1) (F.mul h h) ≠ F.zero := by
    have hL1' := collapse_L01_rot F (by rw [F.add_comm (cNormSq F S1) (cNormSq F S0)]; rw [← hL01]; exact congrArg (rSub F _) (by
      rw [cMul_conj_re_symm F S1 S0, cMul_conj_re_symm F S0 S2, cMul_conj_re_symm F S2 S1,
          F.add_assoc, F.add_comm (cMul F (cConj F S2) S0).re, ← F.add_assoc])) hR1 hR0 hR2
    have hsum_sw : cAdd F (cAdd F ⟨a1, h⟩ ⟨a0, h⟩) ⟨a2, h⟩ = cAdd F (cAdd F ⟨a0, h⟩ ⟨a1, h⟩) ⟨a2, h⟩ := by
      rw [cAdd_comm F ⟨a1, h⟩ ⟨a0, h⟩]
    rw [← hsum_sw] at hKW0 hKW1 hKW2
    exact collapse_kill_R F hDelta hL1' hKN0 hKN2 hK0im hK2im hKW1 hKW0
      (by rw [cMul_conj_re_symm F (cMul F (cConj F D) d1) (cMul F (cConj F D) d0)]; exact hKW2)
  have hNZ2 : F.add (F.mul a2 a2) (F.mul h h) ≠ F.zero := by
    have hL2' : rSub F (F.mul (F.add (F.add a2 a0) a1) (F.add (F.add a2 a0) a1))
                       (F.mul (rNat F 3) (F.add (F.add (F.mul a2 a0) (F.mul a0 a1)) (F.mul a1 a2))) = F.mul (rNat F 6) Delta := by
      rw [← hL01_rot]
      exact poly5_eq F a0 a1 a2 F.zero F.zero
        (rSubE (.mul (.add (.add .v2 .v0) .v1) (.add (.add .v2 .v0) .v1))
               (.mul (rNatE 3) (.add (.add (.mul .v2 .v0) (.mul .v0 .v1)) (.mul .v1 .v2))))
        (rSubE (.mul (.add (.add .v0 .v1) .v2) (.add (.add .v0 .v1) .v2))
               (.mul (rNatE 3) (.add (.add (.mul .v0 .v1) (.mul .v1 .v2)) (.mul .v2 .v0)))) rfl
    have hsum_sw : cAdd F (cAdd F ⟨a2, h⟩ ⟨a0, h⟩) ⟨a1, h⟩ = cAdd F (cAdd F ⟨a0, h⟩ ⟨a1, h⟩) ⟨a2, h⟩ := by
      rw [cAdd_comm F ⟨a2, h⟩ ⟨a0, h⟩, cAdd_assoc, cAdd_comm F ⟨a2, h⟩ ⟨a1, h⟩, ← cAdd_assoc]
    rw [← hsum_sw] at hKW0 hKW1 hKW2
    exact collapse_kill_R F hDelta hL2' hKN0 hKN1 hK0im hK1im hKW2
      (by rw [cMul_conj_re_symm F (cMul F (cConj F D) d2) (cMul F (cConj F D) d1)]; exact hKW0)
      (by rw [cMul_conj_re_symm F (cMul F (cConj F D) d2) (cMul F (cConj F D) d0)]; exact hKW1)
  let ⟨τ0, hK0, hN0⟩ := collapse_extract_tau F hNZ0 hK0im hKN0
  let ⟨τ1, hK1, hN1⟩ := collapse_extract_tau F hNZ1 hK1im hKN1
  let ⟨τ2, hK2, hN2⟩ := collapse_extract_tau F hNZ2 hK2im hKN2
  rw [hK0, hK1, hK2] at hKW0 hKW1 hKW2
  have hWH0 := collapse_wh_tau F hKW0
  have hWH1 := collapse_wh_tau F hKW1
  have hWH2 := collapse_wh_tau F hKW2
  rw [F.mul_comm τ0 τ2, F.mul_comm a0 a2] at hWH1
  have ⟨hrz0, hrz1⟩ := collapse_rec_pair F hR0 hK0 po0.2.2.1 po0.2.2.2
  have ⟨hrz3w, hrz2w⟩ := collapse_rec_pair F hR1 hK1 po1.2.2.1 po1.2.2.2
  have ⟨hrz5w, hrz4w⟩ := collapse_rec_pair F hR2 hK2 po2.2.2.1 po2.2.2.2
  have unrot : ∀ (W1 W2 X Y : ComplexOver R), cMul F W1 W2 = cOne F →
      cScale F (rNat F 2) (cMul F (cConj F D) (cMul F W2 X)) = Y →
      cScale F (rNat F 2) (cMul F (cConj F D) X) = cMul F W1 Y := fun W1 W2 X Y hw h => by
    rw [← h, cScale_mul_right, cMul_left_comm F W1 (cConj F D), ← cMul_assoc F W1 W2 X, hw, cOne_mul]
  exact ⟨D, Delta, h, a0, a1, a2, τ0, τ1, τ2, hDne, rfl,
    ⟨hDelta, hNZ0, hNZ1, hNZ2, hL01_rot, hN0, hN1, hN2, hWH0, hWH1, hWH2⟩,
    hrz0, hrz1,
    unrot (cW2 F) (cW F) z.x2 _ ((cMul_comm F (cW2 F) (cW F)).trans (cW_mul_cW2 F)) hrz2w,
    unrot (cW2 F) (cW F) z.x3 _ ((cMul_comm F (cW2 F) (cW F)).trans (cW_mul_cW2 F)) hrz3w,
    unrot (cW F) (cW2 F) z.x4 _ (cW_mul_cW2 F) hrz4w,
    unrot (cW F) (cW2 F) z.x5 _ (cW_mul_cW2 F) hrz5w⟩

/-! ### Exact Integer `RadC = Z[s3, s15][i]` Checker and `S_3`-Closed `ValidS3` Bridge -/

def rS3  : RadRing := ⟨dZero, dPos 1, dZero, dZero⟩
def rS15 : RadRing := ⟨dZero, dZero, dPos 1, dZero⟩

theorem evalRad_rS3 {R : Type} (F : OrderedRadField R) : evalRad F rS3 = F.s3 := by
  unfold evalRad rS3
  rw [evalDiff_zero, evalDiff_pos, rZero_mul, rZero_mul, F.zero_add, rAdd_zero, rAdd_zero]
  exact F.one_mul F.s3

theorem evalRad_rS15 {R : Type} (F : OrderedRadField R) : evalRad F rS15 = F.s15 := by
  unfold evalRad rS15
  rw [evalDiff_zero, evalDiff_pos, rZero_mul, rZero_mul, F.zero_add, F.zero_add, rAdd_zero]
  exact F.one_mul F.s15

theorem evalRad_nat {R : Type} (F : OrderedRadField R) (n : Nat) : evalRad F (radNat n) = rNat F n := by
  unfold evalRad radNat
  rw [evalDiff_pos, evalDiff_zero, rZero_mul, rZero_mul, rZero_mul, rAdd_zero, rAdd_zero, rAdd_zero]

def radMulS3 : RadRing → RadRing
  | ⟨a0, a1, a2, a3⟩ => ⟨dScaleP 3 a1, a0, dScaleP 3 a3, a2⟩

def radMulS15 : RadRing → RadRing
  | ⟨a0, a1, a2, a3⟩ => ⟨dScaleP 15 a2, dScaleP 15 a3, a0, a1⟩

theorem evalRad_mulS3 {R : Type} (F : OrderedRadField R) (x : RadRing) :
    evalRad F (radMulS3 x) = F.mul (evalRad F x) F.s3 := by
  cases x with | mk a0 a1 a2 a3 =>
  unfold evalRad radMulS3; dsimp only
  rw [evalDiff_dScaleP, evalDiff_dScaleP, rRight_distrib, rRight_distrib, rRight_distrib,
      F.mul_assoc (evalDiff F a1), rS3_sq, F.mul_comm (evalDiff F a1) (rNat F 3),
      F.mul_assoc (evalDiff F a2), F.mul_assoc (evalDiff F a3),
      F.mul_comm F.s3 F.s15, F.mul_assoc F.s15 F.s3 F.s3, rS3_sq,
      F.mul_comm F.s15 (rNat F 3), ← F.mul_assoc (evalDiff F a3),
      F.mul_comm (evalDiff F a3) (rNat F 3), F.mul_assoc (rNat F 3),
      F.mul_comm F.s15 F.s3, F.add_comm (F.mul (rNat F 3) (evalDiff F a1)),
      F.add_comm (F.mul (rNat F 3) (F.mul (evalDiff F a3) F.s15))]

theorem evalRad_mulS15 {R : Type} (F : OrderedRadField R) (x : RadRing) :
    evalRad F (radMulS15 x) = F.mul (evalRad F x) F.s15 := by
  cases x with | mk a0 a1 a2 a3 =>
  unfold evalRad radMulS15; dsimp only
  rw [evalDiff_dScaleP, evalDiff_dScaleP, rRight_distrib, rRight_distrib, rRight_distrib,
      F.mul_assoc (evalDiff F a1), F.mul_assoc (evalDiff F a2), rS15_sq,
      F.mul_comm (evalDiff F a2) (rNat F 15),
      F.mul_assoc (evalDiff F a3), F.mul_assoc F.s3 F.s15 F.s15, rS15_sq,
      F.mul_comm F.s3 (rNat F 15), ← F.mul_assoc (evalDiff F a3),
      F.mul_comm (evalDiff F a3) (rNat F 15), F.mul_assoc (rNat F 15),
      F.add_comm (F.add (F.mul (evalDiff F a0) F.s15) (F.mul (evalDiff F a1) (F.mul F.s3 F.s15)))]

def radCScale (k : Nat) : ComplexOver RadRing → ComplexOver RadRing
  | ⟨ur, ui⟩ => ⟨radScale k ur, radScale k ui⟩

def radCMul2W : ComplexOver RadRing → ComplexOver RadRing
  | ⟨ur, ui⟩ => ⟨radNeg (radAdd ur (radMulS3 ui)), radSub (radMulS3 ur) ui⟩

def radCMul2W2 : ComplexOver RadRing → ComplexOver RadRing
  | ⟨ur, ui⟩ => ⟨radSub (radMulS3 ui) ur, radNeg (radAdd (radMulS3 ur) ui)⟩

def radCMulV : ComplexOver RadRing → ComplexOver RadRing
  | ⟨ur, ui⟩ => ⟨radSub ur (radMulS15 ui), radAdd (radMulS15 ur) ui⟩

def radCMulVBar : ComplexOver RadRing → ComplexOver RadRing
  | ⟨ur, ui⟩ => ⟨radAdd ur (radMulS15 ui), radSub ui (radMulS15 ur)⟩

def radCMul5tq (t q : RadRing) : ComplexOver RadRing :=
  ⟨radScale 5 (radSub q t), radAdd (radNat 25) (radMul t q)⟩

def radCEqN : ComplexOver RadRing → ComplexOver RadRing → Nat
  | ⟨ur, ui⟩, ⟨vr, vi⟩ =>
    match radEqN ur vr with
    | 0 => radEqN ui vi
    | _ => 1

def evalRadC {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) : ComplexOver R :=
  ⟨evalRad F u.re, evalRad F u.im⟩

theorem evalRadC_scale {R : Type} (F : OrderedRadField R) (k : Nat) (u : ComplexOver RadRing) :
    evalRadC F (radCScale k u) = cScale F (rNat F k) (evalRadC F u) := by
  cases u; exact cExt (evalRad_scale F k _) (evalRad_scale F k _)

theorem evalRadC_eqN {R : Type} (F : OrderedRadField R) {u v : ComplexOver RadRing}
    (h : radCEqN u v = 0) : evalRadC F u = evalRadC F v := by
  cases u; cases v
  unfold radCEqN at h; dsimp only at h
  cases hr : radEqN _ _ with
  | succ _ => rw [hr] at h; exact Nat.noConfusion h
  | zero =>
    rw [hr] at h
    exact cExt (evalRad_eqN F hr) (evalRad_eqN F h)

theorem evalRadC_mul2One {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCScale 2 u) = cMul F (cScale F (rNat F 2) (cOne F)) (evalRadC F u) := by
  rw [evalRadC_scale, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cMul_one]

theorem evalRadC_mul2W {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCMul2W u) = cMul F (cScale F (rNat F 2) (cW F)) (evalRadC F u) := by
  cases u with | mk ur ui =>
  have h2ne : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
  have c2 : ∀ x : R, F.mul (rNat F 2) (F.mul x (F.inv (rNat F 2))) = x := fun x => by
    rw [← F.mul_assoc, F.mul_comm (rNat F 2) x, F.mul_assoc, F.mul_inv h2ne, rMul_one]
  apply cExt
  · change evalRad F (radNeg (radAdd ur (radMulS3 ui))) =
           rSub F (F.mul (F.mul (rNat F 2) (F.mul (F.neg F.one) (F.inv (rNat F 2)))) (evalRad F ur))
                  (F.mul (F.mul (rNat F 2) (F.mul F.s3 (F.inv (rNat F 2)))) (evalRad F ui))
    rw [c2, c2, evalRad_neg, evalRad_add, evalRad_mulS3, rNeg_add_distrib, rNeg_mul, F.one_mul, F.mul_comm F.s3]; rfl
  · change evalRad F (radSub (radMulS3 ur) ui) =
           F.add (F.mul (F.mul (rNat F 2) (F.mul (F.neg F.one) (F.inv (rNat F 2)))) (evalRad F ui))
                 (F.mul (F.mul (rNat F 2) (F.mul F.s3 (F.inv (rNat F 2)))) (evalRad F ur))
    unfold radSub
    rw [c2, c2, evalRad_add, evalRad_neg, evalRad_mulS3, rNeg_mul, F.one_mul, F.mul_comm F.s3, F.add_comm]

theorem evalRadC_mul2W2 {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCMul2W2 u) = cMul F (cScale F (rNat F 2) (cW2 F)) (evalRadC F u) := by
  cases u with | mk ur ui =>
  have h2ne : rNat F 2 ≠ F.zero := rNat_succ_ne_zero F 1
  have c2 : ∀ x : R, F.mul (rNat F 2) (F.mul x (F.inv (rNat F 2))) = x := fun x => by
    rw [← F.mul_assoc, F.mul_comm (rNat F 2) x, F.mul_assoc, F.mul_inv h2ne, rMul_one]
  apply cExt
  · change evalRad F (radSub (radMulS3 ui) ur) =
           rSub F (F.mul (F.mul (rNat F 2) (F.mul (F.neg F.one) (F.inv (rNat F 2)))) (evalRad F ur))
                  (F.mul (F.mul (rNat F 2) (F.mul (F.neg F.s3) (F.inv (rNat F 2)))) (evalRad F ui))
    unfold radSub rSub
    rw [c2, c2, evalRad_add, evalRad_neg, evalRad_mulS3, rNeg_mul, F.one_mul, rNeg_mul, rNeg_neg,
        F.mul_comm F.s3, F.add_comm]
  · change evalRad F (radNeg (radAdd (radMulS3 ur) ui)) =
           F.add (F.mul (F.mul (rNat F 2) (F.mul (F.neg F.one) (F.inv (rNat F 2)))) (evalRad F ui))
                 (F.mul (F.mul (rNat F 2) (F.mul (F.neg F.s3) (F.inv (rNat F 2)))) (evalRad F ur))
    rw [c2, c2, evalRad_neg, evalRad_add, evalRad_mulS3, rNeg_add_distrib, rNeg_mul, F.one_mul,
        rNeg_mul, F.mul_comm F.s3, F.add_comm]

theorem evalRadC_mulV {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCMulV u) = cMul F (cV F) (evalRadC F u) := by
  cases u with | mk ur ui =>
  apply cExt
  · change evalRad F (radSub ur (radMulS15 ui)) =
           rSub F (F.mul F.one (evalRad F ur)) (F.mul F.s15 (evalRad F ui))
    unfold radSub rSub
    rw [evalRad_add, evalRad_neg, evalRad_mulS15, F.one_mul, F.mul_comm F.s15]
  · change evalRad F (radAdd (radMulS15 ur) ui) =
           F.add (F.mul F.one (evalRad F ui)) (F.mul F.s15 (evalRad F ur))
    rw [evalRad_add, evalRad_mulS15, F.one_mul, F.mul_comm F.s15, F.add_comm]

theorem evalRadC_mulVBar {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCMulVBar u) = cMul F (cSub F (cReal F (rNat F 2)) (cV F)) (evalRadC F u) := by
  cases u with | mk ur ui =>
  have h2m1 : rSub F (rNat F 2) F.one = F.one := by
    change F.add (F.add F.one F.one) (F.neg F.one) = F.one
    rw [F.add_assoc, F.add_neg, rAdd_zero]
  have h0m : rSub F F.zero F.s15 = F.neg F.s15 := F.zero_add (F.neg F.s15)
  apply cExt
  · change evalRad F (radAdd ur (radMulS15 ui)) =
           rSub F (F.mul (rSub F (rNat F 2) F.one) (evalRad F ur)) (F.mul (rSub F F.zero F.s15) (evalRad F ui))
    unfold rSub
    rw [show F.add (rNat F 2) (F.neg F.one) = F.one from h2m1,
        show F.add F.zero (F.neg F.s15) = F.neg F.s15 from h0m,
        evalRad_add, evalRad_mulS15, F.one_mul, rNeg_mul, rNeg_neg, F.mul_comm F.s15]
  · change evalRad F (radSub ui (radMulS15 ur)) =
           F.add (F.mul (rSub F (rNat F 2) F.one) (evalRad F ui)) (F.mul (rSub F F.zero F.s15) (evalRad F ur))
    unfold radSub
    rw [h2m1, h0m, evalRad_add, evalRad_neg, evalRad_mulS15, F.one_mul, rNeg_mul, F.mul_comm F.s15]

theorem evalRadC_mul5tq {R : Type} (F : OrderedRadField R) (t q : RadRing) :
    evalRadC F (radCMul5tq t q) = cMul F ⟨rNat F 5, evalRad F t⟩ ⟨evalRad F q, rNat F 5⟩ := by
  apply cExt
  · change evalRad F (radScale 5 (radSub q t)) =
           rSub F (F.mul (rNat F 5) (evalRad F q)) (F.mul (evalRad F t) (rNat F 5))
    unfold radSub rSub
    rw [evalRad_scale, evalRad_add, evalRad_neg, F.left_distrib, rMul_neg, F.mul_comm (evalRad F t)]
  · change evalRad F (radAdd (radNat 25) (radMul t q)) =
           F.add (F.mul (rNat F 5) (rNat F 5)) (F.mul (evalRad F t) (evalRad F q))
    rw [evalRad_add, evalRad_nat, evalRad_mul, ← rNat_mul]

def radCMulSym (u : ComplexOver RadRing) : Sym9 → ComplexOver RadRing
  | .s0 => radCScale 8 u
  | .s1 => radCScale 2 (radCMulV u)
  | .s2 => radCScale 2 (radCMulVBar u)
  | .s3 => radCScale 4 (radCMul2W u)
  | .s4 => radCMul2W (radCMulV u)
  | .s5 => radCMul2W (radCMulVBar u)
  | .s6 => radCScale 4 (radCMul2W2 u)
  | .s7 => radCMul2W2 (radCMulV u)
  | .s8 => radCMul2W2 (radCMulVBar u)

theorem evalRadC_mulSym_02 {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCScale 8 u) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s0))) ∧
    evalRadC F (radCScale 2 (radCMulV u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s1))) ∧
    evalRadC F (radCScale 2 (radCMulVBar u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s2))) := by
  have h0 : evalDiff F ⟨0, 0⟩ = F.zero := evalDiff_zero F
  have hp : ∀ n : Nat, evalDiff F ⟨n, 0⟩ = rNat F n := fun n => evalDiff_pos F n
  have hn : ∀ n : Nat, evalDiff F ⟨0, n⟩ = F.neg (rNat F n) := fun n => by
    change F.add F.zero (F.neg (rNat F n)) = F.neg (rNat F n); exact F.zero_add _
  have hr0 : cReal F F.zero = cZero F := rfl
  have hr1 : cReal F (rNat F 1) = cOne F := rfl
  refine ⟨?_, ?_, ?_⟩
  · change evalRadC F (radCScale 8 u) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩))
    rw [embedZov_unfold, hp 4, h0, hr0, cZero_mul, cZero_mul, cZero_mul, cAdd_zero, cAdd_zero, cAdd_zero,
        evalRadC_scale, cScale_eq_cReal_mul, cScale_eq_cReal_mul, ← cReal_mul, ← rNat_mul, cMul_comm]
  · change evalRadC F (radCScale 2 (radCMulV u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩))
    rw [embedZov_unfold, hp 1, h0, hr0, hr1, cZero_mul, cOne_mul, cZero_mul,
        cAdd_zero, cAdd_zero, cZero_add, evalRadC_scale, evalRadC_mulV, cMul_comm, cScale_mul_right]
  · change evalRadC F (radCScale 2 (radCMulVBar u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩))
    rw [embedZov_unfold, hp 2, hn 1, h0, hr0, cReal_neg, hr1, cNeg_mul, cOne_mul, cZero_mul, cZero_mul,
        cAdd_zero, cAdd_zero, evalRadC_scale, evalRadC_mulVBar, cMul_comm, cScale_mul_right]; rfl

theorem evalRadC_mulSym_35 {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCScale 4 (radCMul2W u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s3))) ∧
    evalRadC F (radCMul2W (radCMulV u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s4))) ∧
    evalRadC F (radCMul2W (radCMulVBar u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s5))) := by
  have h0 : evalDiff F ⟨0, 0⟩ = F.zero := evalDiff_zero F
  have hp : ∀ n : Nat, evalDiff F ⟨n, 0⟩ = rNat F n := fun n => evalDiff_pos F n
  have hn : ∀ n : Nat, evalDiff F ⟨0, n⟩ = F.neg (rNat F n) := fun n => by
    change F.add F.zero (F.neg (rNat F n)) = F.neg (rNat F n); exact F.zero_add _
  have hr0 : cReal F F.zero = cZero F := rfl
  have hr1 : cReal F (rNat F 1) = cOne F := rfl
  refine ⟨?_, ?_, ?_⟩
  · change evalRadC F (radCScale 4 (radCMul2W u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩))
    rw [embedZov_unfold, hp 4, h0, hr0, cZero_mul, cZero_mul, cZero_add, cAdd_zero, cAdd_zero,
        evalRadC_scale, evalRadC_mul2W, cScale_mul_left, cScale_scale_nat, cMul_comm, cScale_mul_right,
        ← cScale_eq_cReal_mul, cScale_mul_right, cScale_scale_nat]
  · change evalRadC F (radCMul2W (radCMulV u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩))
    rw [embedZov_unfold, hp 1, h0, hr0, hr1, cZero_mul, cZero_mul, cOne_mul,
        cAdd_zero, cZero_add, cZero_add, evalRadC_mul2W, evalRadC_mulV, ← cMul_assoc, cScale_mul_left, cMul_comm]
  · change evalRadC F (radCMul2W (radCMulVBar u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩))
    rw [embedZov_unfold, hp 2, hn 1, h0, hr0, cReal_neg, hr1, cNeg_mul, cOne_mul, cZero_mul,
        cZero_add, cZero_add, evalRadC_mul2W, evalRadC_mulVBar, ← cMul_assoc, cScale_mul_left, cMul_comm]
    apply congrArg (cMul F (evalRadC F u)); apply congrArg (cScale F (rNat F 2))
    have hsub_c : cSub F (cReal F (rNat F 2)) (cV F) = cAdd F (cReal F (rNat F 2)) (cNeg F (cV F)) := rfl
    rw [hsub_c, cLeft_distrib, cMul_neg, cMul_comm F (cW F) (cReal F (rNat F 2))]

theorem evalRadC_mulSym_68 {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) :
    evalRadC F (radCScale 4 (radCMul2W2 u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s6))) ∧
    evalRadC F (radCMul2W2 (radCMulV u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s7))) ∧
    evalRadC F (radCMul2W2 (radCMulVBar u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov .s8))) := by
  have h0 : evalDiff F ⟨0, 0⟩ = F.zero := evalDiff_zero F
  have hp : ∀ n : Nat, evalDiff F ⟨n, 0⟩ = rNat F n := fun n => evalDiff_pos F n
  have hn : ∀ n : Nat, evalDiff F ⟨0, n⟩ = F.neg (rNat F n) := fun n => by
    change F.add F.zero (F.neg (rNat F n)) = F.neg (rNat F n); exact F.zero_add _
  have hr0 : cReal F F.zero = cZero F := rfl
  have hr1 : cReal F (rNat F 1) = cOne F := rfl
  have hW_plus : cAdd F (cNeg F (cOne F)) (cNeg F (cW F)) = cW2 F := (cW_conj F).symm.trans (cW2_eq_conj F).symm
  refine ⟨?_, ?_, ?_⟩
  · change evalRadC F (radCScale 4 (radCMul2W2 u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩))
    rw [embedZov_unfold, hn 4, h0, hr0, cZero_mul, cZero_mul, cAdd_zero, cAdd_zero,
        cReal_neg, cNeg_mul, evalRadC_scale, evalRadC_mul2W2, cScale_mul_left, cScale_scale_nat,
        cMul_comm, ← cScale_mul_right]
    apply congrArg (cMul F (evalRadC F u))
    rw [← hW_plus, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cLeft_distrib, cLeft_distrib,
        cMul_neg, cMul_neg, cMul_neg, cMul_neg, cMul_one]
    have h8 : cMul F (cReal F (rNat F 2)) (cReal F (rNat F 4)) = cReal F (rNat F (4 * 2)) := by
      rw [← cReal_mul, ← rNat_mul F 2 4]
    rw [h8, ← cMul_assoc, h8]
  · change evalRadC F (radCMul2W2 (radCMulV u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩))
    rw [embedZov_unfold, hn 1, h0, hr0, cReal_neg, hr1, cZero_mul, cAdd_zero, cZero_add,
        cNeg_mul, cNeg_mul, cOne_mul, cOne_mul, evalRadC_mul2W2, evalRadC_mulV, ← cMul_assoc, cScale_mul_left, cMul_comm]
    apply congrArg (cMul F (evalRadC F u)); apply congrArg (cScale F (rNat F 2))
    rw [← hW_plus, cRight_distrib, cNeg_mul, cNeg_mul, cOne_mul]
  · change evalRadC F (radCMul2W2 (radCMulVBar u)) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩))
    rw [embedZov_unfold, hn 2, hp 1, hr1, cReal_neg, cNeg_mul, cOne_mul, cOne_mul,
        evalRadC_mul2W2, evalRadC_mulVBar, ← cMul_assoc, cScale_mul_left, cMul_comm]
    apply congrArg (cMul F (evalRadC F u)); apply congrArg (cScale F (rNat F 2))
    have hsub_c : cSub F (cReal F (rNat F 2)) (cV F) = cAdd F (cReal F (rNat F 2)) (cNeg F (cV F)) := rfl
    rw [← hW_plus, hsub_c, cRight_distrib, cLeft_distrib, cLeft_distrib, cMul_neg, cMul_neg,
        cNeg_mul, cNeg_mul, cNeg_mul, cNeg_mul, cNeg_neg, cNeg_neg, cOne_mul, cOne_mul,
        cMul_comm F (cW F) (cReal F (rNat F 2)), cAdd_swap4]

theorem evalRadC_mulSym {R : Type} (F : OrderedRadField R) (u : ComplexOver RadRing) (s : Sym9) :
    evalRadC F (radCMulSym u s) = cMul F (evalRadC F u) (cScale F (rNat F 2) (embedZov F (symToZov s))) :=
  match s with
  | .s0 => (evalRadC_mulSym_02 F u).1
  | .s1 => (evalRadC_mulSym_02 F u).2.1
  | .s2 => (evalRadC_mulSym_02 F u).2.2
  | .s3 => (evalRadC_mulSym_35 F u).1
  | .s4 => (evalRadC_mulSym_35 F u).2.1
  | .s5 => (evalRadC_mulSym_35 F u).2.2
  | .s6 => (evalRadC_mulSym_68 F u).1
  | .s7 => (evalRadC_mulSym_68 F u).2.1
  | .s8 => (evalRadC_mulSym_68 F u).2.2

/-- Radical 6-tuple `(5*q0, 5*q1, 5*q2, 5*τ0, 5*τ1, 5*τ2)` in `RadRing`. -/
structure RadTuple6 where
  q0 : RadRing
  q1 : RadRing
  q2 : RadRing
  t0 : RadRing
  t1 : RadRing
  t2 : RadRing

def rtSwap01 : RadTuple6 → RadTuple6
  | ⟨q0, q1, q2, t0, t1, t2⟩ => ⟨q1, q0, q2, t1, t0, t2⟩
def rtSwap12 : RadTuple6 → RadTuple6
  | ⟨q0, q1, q2, t0, t1, t2⟩ => ⟨q0, q2, q1, t0, t2, t1⟩

def MatchesRadTuple {R : Type} (F : OrderedRadField R) (h a0 a1 a2 τ0 τ1 τ2 : R) (rt : RadTuple6) : Prop :=
  h ≠ F.zero ∧
  F.mul (rNat F 5) a0 = F.mul (evalRad F rt.q0) h ∧
  F.mul (rNat F 5) a1 = F.mul (evalRad F rt.q1) h ∧
  F.mul (rNat F 5) a2 = F.mul (evalRad F rt.q2) h ∧
  F.mul (rNat F 5) τ0 = evalRad F rt.t0 ∧
  F.mul (rNat F 5) τ1 = evalRad F rt.t1 ∧
  F.mul (rNat F 5) τ2 = evalRad F rt.t2

theorem matchesRadTuple_swap01 {R : Type} {F : OrderedRadField R} {h a0 a1 a2 τ0 τ1 τ2 : R} {rt : RadTuple6}
    (m : MatchesRadTuple F h a1 a0 a2 τ1 τ0 τ2 rt) :
    MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 (rtSwap01 rt) :=
  ⟨m.1, m.2.2.1, m.2.1, m.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.2⟩

theorem matchesRadTuple_swap12 {R : Type} {F : OrderedRadField R} {h a0 a1 a2 τ0 τ1 τ2 : R} {rt : RadTuple6}
    (m : MatchesRadTuple F h a0 a2 a1 τ0 τ2 τ1 rt) :
    MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 (rtSwap12 rt) :=
  ⟨m.1, m.2.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.2, m.2.2.2.2.2.1⟩

/-- Exact `50 * zhat_j` in `ComplexOver RadRing` (zero nested `radMul`s!). -/
def zhat50Rad : RadTuple6 → Vec6 (ComplexOver RadRing)
  | ⟨q0, q1, q2, t0, t1, t2⟩ =>
    ⟨radCScale 2 (radCMul5tq t0 q0),
     radCScale 2 (radCMul5tq (radNeg t0) q0),
     radCMul2W2  (radCMul5tq (radNeg t1) q1),
     radCMul2W2  (radCMul5tq t1 q1),
     radCMul2W   (radCMul5tq (radNeg t2) q2),
     radCMul2W   (radCMul5tq t2 q2)⟩

/-- Direct `O(1)` check that `8 * zh_j = zh_0 * sym2Rad (c_j)` for all `j = 1..5`. -/
def checkCodeDirect : Vec6 (ComplexOver RadRing) → Code5 → Nat
  | ⟨z0, z1, z2, z3, z4, z5⟩, ⟨c1, c2, c3, c4, c5⟩ =>
    match radCEqN (radCScale 8 z1) (radCMulSym z0 c1) with
    | 0 => match radCEqN (radCScale 8 z2) (radCMulSym z0 c2) with
      | 0 => match radCEqN (radCScale 8 z3) (radCMulSym z0 c3) with
        | 0 => match radCEqN (radCScale 8 z4) (radCMulSym z0 c4) with
          | 0 => radCEqN (radCScale 8 z5) (radCMulSym z0 c5)
          | _ => 1
        | _ => 1
      | _ => 1
    | _ => 1

def checkNthCode (zh : Vec6 (ComplexOver RadRing)) : Nat → List Code5 → Nat
  | _, [] => 1
  | 0, c :: _ => checkCodeDirect zh c
  | n + 1, _ :: cs => checkNthCode zh n cs

theorem checkNthCode_sound (zh : Vec6 (ComplexOver RadRing)) :
    (n : Nat) → (cs : List Code5) → checkNthCode zh n cs = 0 →
    ∃ c : Code5, Mem c cs ∧ checkCodeDirect zh c = 0
  | 0, [], h => False.elim (Nat.noConfusion h)
  | _ + 1, [], h => False.elim (Nat.noConfusion h)
  | 0, c :: _, h => ⟨c, Or.inl rfl, h⟩
  | n + 1, _ :: cs, h =>
    let ⟨c, hm, hok⟩ := checkNthCode_sound zh n cs h
    ⟨c, Or.inr hm, hok⟩

def MatchesSomeCode90 (rt : RadTuple6) : Prop :=
  ∃ c : Code5, Mem c codes90 ∧ checkCodeDirect (zhat50Rad rt) c = 0

theorem checkCodeDirect_sound : (zh : Vec6 (ComplexOver RadRing)) → (c : Code5) →
    checkCodeDirect zh c = 0 →
    radCEqN (radCScale 8 zh.x1) (radCMulSym zh.x0 c.c1) = 0 ∧
    radCEqN (radCScale 8 zh.x2) (radCMulSym zh.x0 c.c2) = 0 ∧
    radCEqN (radCScale 8 zh.x3) (radCMulSym zh.x0 c.c3) = 0 ∧
    radCEqN (radCScale 8 zh.x4) (radCMulSym zh.x0 c.c4) = 0 ∧
    radCEqN (radCScale 8 zh.x5) (radCMulSym zh.x0 c.c5) = 0
  | ⟨z0, z1, z2, z3, z4, z5⟩, ⟨k1, k2, k3, k4, k5⟩, hok => by
    unfold checkCodeDirect at hok; dsimp only at hok
    cases h1 : radCEqN (radCScale 8 z1) (radCMulSym z0 k1) with
    | succ _ => rw [h1] at hok; exact False.elim (Nat.noConfusion hok)
    | zero =>
      rw [h1] at hok
      cases h2 : radCEqN (radCScale 8 z2) (radCMulSym z0 k2) with
      | succ _ => rw [h2] at hok; exact False.elim (Nat.noConfusion hok)
      | zero =>
        rw [h2] at hok
        cases h3 : radCEqN (radCScale 8 z3) (radCMulSym z0 k3) with
        | succ _ => rw [h3] at hok; exact False.elim (Nat.noConfusion hok)
        | zero =>
          rw [h3] at hok
          cases h4 : radCEqN (radCScale 8 z4) (radCMulSym z0 k4) with
          | succ _ => rw [h4] at hok; exact False.elim (Nat.noConfusion hok)
          | zero =>
            rw [h4] at hok
            exact ⟨rfl, rfl, rfl, rfl, hok⟩

theorem matchesSomeCode90_sound {R : Type} (F : OrderedRadField R) {rt : RadTuple6}
    (h : MatchesSomeCode90 rt) :
    ∃ c : Code5, Mem c codes90 ∧
      let zh := zhat50Rad rt
      cScale F (rNat F 8) (evalRadC F zh.x1) = cMul F (evalRadC F zh.x0) (cScale F (rNat F 2) (embedZov F (symToZov c.c1))) ∧
      cScale F (rNat F 8) (evalRadC F zh.x2) = cMul F (evalRadC F zh.x0) (cScale F (rNat F 2) (embedZov F (symToZov c.c2))) ∧
      cScale F (rNat F 8) (evalRadC F zh.x3) = cMul F (evalRadC F zh.x0) (cScale F (rNat F 2) (embedZov F (symToZov c.c3))) ∧
      cScale F (rNat F 8) (evalRadC F zh.x4) = cMul F (evalRadC F zh.x0) (cScale F (rNat F 2) (embedZov F (symToZov c.c4))) ∧
      cScale F (rNat F 8) (evalRadC F zh.x5) = cMul F (evalRadC F zh.x0) (cScale F (rNat F 2) (embedZov F (symToZov c.c5))) := by
  let ⟨c, hmem, hok⟩ := h
  have ⟨h1, h2, h3, h4, h5⟩ := checkCodeDirect_sound (zhat50Rad rt) c hok
  have mkEq : ∀ (zj : ComplexOver RadRing) (s : Sym9),
      radCEqN (radCScale 8 zj) (radCMulSym (zhat50Rad rt).x0 s) = 0 →
      cScale F (rNat F 8) (evalRadC F zj) =
      cMul F (evalRadC F (zhat50Rad rt).x0) (cScale F (rNat F 2) (embedZov F (symToZov s))) := fun zj s he => by
    have hev := evalRadC_eqN F he
    rw [evalRadC_scale, evalRadC_mulSym] at hev
    exact hev
  exact ⟨c, hmem, mkEq _ c.c1 h1, mkEq _ c.c2 h2, mkEq _ c.c3 h3, mkEq _ c.c4 h4, mkEq _ c.c5 h5⟩

/-- `S_3`-closed validity predicate: all 6 permutations of `rt` match `codes90`. -/
def ValidS3 (rt : RadTuple6) : Prop :=
  MatchesSomeCode90 rt ∧
  MatchesSomeCode90 (rtSwap01 rt) ∧
  MatchesSomeCode90 (rtSwap12 rt) ∧
  MatchesSomeCode90 (rtSwap01 (rtSwap12 rt)) ∧
  MatchesSomeCode90 (rtSwap12 (rtSwap01 rt)) ∧
  MatchesSomeCode90 (rtSwap01 (rtSwap12 (rtSwap01 rt)))

def checkS3Idx (rt : RadTuple6) (n0 n1 n2 n3 n4 n5 : Nat) : Nat :=
  match checkNthCode (zhat50Rad rt) n0 codes90 with
  | 0 => match checkNthCode (zhat50Rad (rtSwap01 rt)) n1 codes90 with
    | 0 => match checkNthCode (zhat50Rad (rtSwap12 rt)) n2 codes90 with
      | 0 => match checkNthCode (zhat50Rad (rtSwap01 (rtSwap12 rt))) n3 codes90 with
        | 0 => match checkNthCode (zhat50Rad (rtSwap12 (rtSwap01 rt))) n4 codes90 with
          | 0 => checkNthCode (zhat50Rad (rtSwap01 (rtSwap12 (rtSwap01 rt)))) n5 codes90
          | _ => 1
        | _ => 1
      | _ => 1
    | _ => 1
  | _ => 1

theorem validS3_of_idx {rt : RadTuple6} (n0 n1 n2 n3 n4 n5 : Nat)
    (h : checkS3Idx rt n0 n1 n2 n3 n4 n5 = 0) : ValidS3 rt := by
  unfold checkS3Idx at h
  cases h0 : checkNthCode (zhat50Rad rt) n0 codes90 with
  | succ _ => rw [h0] at h; exact False.elim (Nat.noConfusion h)
  | zero =>
    rw [h0] at h
    cases h1 : checkNthCode (zhat50Rad (rtSwap01 rt)) n1 codes90 with
    | succ _ => rw [h1] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [h1] at h
      cases h2 : checkNthCode (zhat50Rad (rtSwap12 rt)) n2 codes90 with
      | succ _ => rw [h2] at h; exact False.elim (Nat.noConfusion h)
      | zero =>
        rw [h2] at h
        cases h3 : checkNthCode (zhat50Rad (rtSwap01 (rtSwap12 rt))) n3 codes90 with
        | succ _ => rw [h3] at h; exact False.elim (Nat.noConfusion h)
        | zero =>
          rw [h3] at h
          cases h4 : checkNthCode (zhat50Rad (rtSwap12 (rtSwap01 rt))) n4 codes90 with
          | succ _ => rw [h4] at h; exact False.elim (Nat.noConfusion h)
          | zero =>
            rw [h4] at h
            exact ⟨checkNthCode_sound _ n0 codes90 h0,
                   checkNthCode_sound _ n1 codes90 h1,
                   checkNthCode_sound _ n2 codes90 h2,
                   checkNthCode_sound _ n3 codes90 h3,
                   checkNthCode_sound _ n4 codes90 h4,
                   checkNthCode_sound _ n5 codes90 h⟩

def checkS3Idx3 (rt : RadTuple6) (n0 n2 n3 : Nat) : Nat :=
  match checkNthCode (zhat50Rad rt) n0 codes90 with
  | 0 => match checkNthCode (zhat50Rad (rtSwap12 rt)) n2 codes90 with
    | 0 => checkNthCode (zhat50Rad (rtSwap01 (rtSwap12 rt))) n3 codes90
    | _ => 1
  | _ => 1

theorem validS3_of_idx3 {rt : RadTuple6} (hsym : rtSwap01 rt = rt) (n0 n2 n3 : Nat)
    (h : checkS3Idx3 rt n0 n2 n3 = 0) : ValidS3 rt := by
  unfold checkS3Idx3 at h
  cases h0 : checkNthCode (zhat50Rad rt) n0 codes90 with
  | succ _ => rw [h0] at h; exact False.elim (Nat.noConfusion h)
  | zero =>
    rw [h0] at h
    cases h2 : checkNthCode (zhat50Rad (rtSwap12 rt)) n2 codes90 with
    | succ _ => rw [h2] at h; exact False.elim (Nat.noConfusion h)
    | zero =>
      rw [h2] at h
      have m0 := checkNthCode_sound _ n0 codes90 h0
      have m2 := checkNthCode_sound _ n2 codes90 h2
      have m3 := checkNthCode_sound _ n3 codes90 h
      exact ⟨m0, hsym.symm ▸ m0, m2, m3, hsym.symm ▸ m2, hsym.symm ▸ m3⟩

theorem validS3_swap01 {rt : RadTuple6} (v : ValidS3 rt) : ValidS3 (rtSwap01 rt) :=
  ⟨v.2.1, v.1, v.2.2.2.2.1, v.2.2.2.2.2, v.2.2.1, v.2.2.2.1⟩

theorem validS3_swap12 {rt : RadTuple6} (v : ValidS3 rt) : ValidS3 (rtSwap12 rt) :=
  ⟨v.2.2.1, v.2.2.2.1, v.1, v.2.1, v.2.2.2.2.2, v.2.2.2.2.1⟩

/-- Top-level `O(1)` witness certificates for all 22 canonical `S_3`-orbits (= all 90 codes). -/
theorem cert_1A1_pos : ValidS3 ⟨rS15, rS15, radNeg rS15, radZero, radZero, radZero⟩ :=
  validS3_of_idx3 rfl 6 10 13 (Eq.refl 0)
theorem cert_1A1_neg : ValidS3 ⟨radNeg rS15, radNeg rS15, rS15, radZero, radZero, radZero⟩ :=
  validS3_of_idx3 rfl 7 12 11 (Eq.refl 0)

theorem cert_1A2_tt : ValidS3 ⟨radNeg (radScale 3 rS15), radNeg (radScale 3 rS15), rS15, radZero, radZero, radScale 5 rS3⟩ :=
  validS3_of_idx3 rfl 8 0 69 (Eq.refl 0)
theorem cert_1A2_tf : ValidS3 ⟨radNeg (radScale 3 rS15), radNeg (radScale 3 rS15), rS15, radZero, radZero, radNeg (radScale 5 rS3)⟩ :=
  validS3_of_idx3 rfl 4 2 41 (Eq.refl 0)
theorem cert_1A2_ft : ValidS3 ⟨radScale 3 rS15, radScale 3 rS15, radNeg rS15, radZero, radZero, radScale 5 rS3⟩ :=
  validS3_of_idx3 rfl 9 1 67 (Eq.refl 0)
theorem cert_1A2_ff : ValidS3 ⟨radScale 3 rS15, radScale 3 rS15, radNeg rS15, radZero, radZero, radNeg (radScale 5 rS3)⟩ :=
  validS3_of_idx3 rfl 5 3 39 (Eq.refl 0)

def mk1B2Tuple (bA b0 b1 : Bool) : RadTuple6 :=
  ⟨match bA with | true => radNeg (radScale 5 rS15) | false => radScale 5 rS15,
   match bA with | true => radNeg (radScale 5 rS15) | false => radScale 5 rS15,
   match bA with | true => radScale 3 rS15 | false => radNeg (radScale 3 rS15),
   match b0 with | true => rS15 | false => radNeg rS15,
   match b1 with | true => rS15 | false => radNeg rS15,
   match b0 with
   | true => match b1 with | true => radNeg (radScale 5 rS3) | false => radScale 5 rS3
   | false => match b1 with | true => radScale 5 rS3 | false => radNeg (radScale 5 rS3)⟩

theorem cert_1B2_fff : ValidS3 (mk1B2Tuple false false false) := validS3_of_idx3 rfl 20 16 38 (Eq.refl 0)
theorem cert_1B2_fft : ValidS3 (mk1B2Tuple false false true)  := validS3_of_idx 18 27 14 66 23 60 (Eq.refl 0)
theorem cert_1B2_ftf : ValidS3 (mk1B2Tuple false true false)  := validS3_swap01 cert_1B2_fft
theorem cert_1B2_ftt : ValidS3 (mk1B2Tuple false true true)   := validS3_of_idx3 rfl 29 25 34 (Eq.refl 0)
theorem cert_1B2_tff : ValidS3 (mk1B2Tuple true false false)  := validS3_of_idx3 rfl 21 17 35 (Eq.refl 0)
theorem cert_1B2_tft : ValidS3 (mk1B2Tuple true false true)   := validS3_of_idx 19 26 15 61 22 68 (Eq.refl 0)
theorem cert_1B2_ttf : ValidS3 (mk1B2Tuple true true false)   := validS3_swap01 cert_1B2_tft
theorem cert_1B2_ttt : ValidS3 (mk1B2Tuple true true true)    := validS3_of_idx3 rfl 28 24 40 (Eq.refl 0)

theorem cert_1B2 : (bA b0 b1 : Bool) → ValidS3 (mk1B2Tuple bA b0 b1)
  | false, false, false => cert_1B2_fff
  | false, false, true  => cert_1B2_fft
  | false, true,  false => cert_1B2_ftf
  | false, true,  true  => cert_1B2_ftt
  | true,  false, false => cert_1B2_tff
  | true,  false, true  => cert_1B2_tft
  | true,  true,  false => cert_1B2_ttf
  | true,  true,  true  => cert_1B2_ttt

def mk1B1Tuple (bE b0 b1 : Bool) : RadTuple6 :=
  let e1 := match bE with | true => radScale 5 rS15 | false => radNeg (radScale 5 rS15)
  let r0 := radNeg e1
  let r1 := radAdd e1 (radScale 10 rS3)
  let r2 := radSub e1 (radScale 10 rS3)
  let t0 := match b0 with | true => radScale 5 rS3 | false => radNeg (radScale 5 rS3)
  let t1 := match b1 with | true => r2 | false => radNeg r2
  let t2 := match b0 with
            | true => match b1 with | true => radNeg r1 | false => r1
            | false => match b1 with | true => r1 | false => radNeg r1
  ⟨r0, r1, r2, t0, t1, t2⟩

theorem cert_1B1_fff : ValidS3 (mk1B1Tuple false false false) := validS3_of_idx 42 46 30 78 48 76 (Eq.refl 0)
theorem cert_1B1_fft : ValidS3 (mk1B1Tuple false false true)  := validS3_of_idx 36 85 32 59 87 53 (Eq.refl 0)
theorem cert_1B1_ftf : ValidS3 (mk1B1Tuple false true false)  := validS3_of_idx 70 44 64 57 50 55 (Eq.refl 0)
theorem cert_1B1_ftt : ValidS3 (mk1B1Tuple false true true)   := validS3_of_idx 62 89 72 74 83 80 (Eq.refl 0)
theorem cert_1B1_tff : ValidS3 (mk1B1Tuple true false false)  := validS3_of_idx 43 54 31 86 56 84 (Eq.refl 0)
theorem cert_1B1_tft : ValidS3 (mk1B1Tuple true false true)   := validS3_of_idx 37 77 33 51 79 45 (Eq.refl 0)
theorem cert_1B1_ttf : ValidS3 (mk1B1Tuple true true false)   := validS3_of_idx 71 52 65 49 58 47 (Eq.refl 0)
theorem cert_1B1_ttt : ValidS3 (mk1B1Tuple true true true)    := validS3_of_idx 63 81 73 82 75 88 (Eq.refl 0)

theorem cert_1B1 : (bE b0 b1 : Bool) → ValidS3 (mk1B1Tuple bE b0 b1)
  | false, false, false => cert_1B1_fff
  | false, false, true  => cert_1B1_fft
  | false, true,  false => cert_1B1_ftf
  | false, true,  true  => cert_1B1_ftt
  | true,  false, false => cert_1B1_tff
  | true,  false, true  => cert_1B1_tft
  | true,  true,  false => cert_1B1_ttf
  | true,  true,  true  => cert_1B1_ttt

/-! ### Exact Algebraic Classification of `CollapseSys`: Branches 1A-i, 1A-ii, 1A-iii, 1B-ii, 1B-i -/

theorem rSum_sq_pos {R : Type} (F : OrderedRadField R) {a b : R}
    (hnz : F.add (F.mul a a) (F.mul b b) ≠ F.zero) : F.Pos (F.add (F.mul a a) (F.mul b b)) :=
  match F.eq_zero_or_ne a with
  | Or.inr ha => rPos_add_sq F (F.pos_sq ha)
  | Or.inl ha =>
    match F.eq_zero_or_ne b with
    | Or.inl hb => False.elim (hnz (by rw [ha, hb, rMul_zero, F.zero_add]))
    | Or.inr hb => by rw [ha, rMul_zero, F.zero_add]; exact F.pos_sq hb

/-- Branch 1A-i (canonical): `τ0 = τ1 = τ2 = 0`, `a0 = a1`, `a2 = -a0` (2 canonical × 3 = 6 roots). -/
theorem solve_1A1_canon {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 F.zero F.zero F.zero)
    (ha1 : a1 = a0) (ha2 : a2 = F.neg a0) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 F.zero F.zero F.zero rt ∧ ValidS3 rt := by
  have hL := S.hL01; rw [ha1, ha2] at hL
  have h4a : F.mul (rNat F 4) (F.mul a0 a0) = F.mul (rNat F 6) Delta := by
    rw [← hL]
    exact poly2_eq F a0 F.zero
      (.mul (rNatE 4) (.mul .v0 .v0))
      (rSubE (.mul (.add (.add .v0 .v0) (.neg .v0)) (.add (.add .v0 .v0) (.neg .v0)))
             (.mul (rNatE 3) (.add (.add (.mul .v0 .v0) (.mul .v0 (.neg .v0))) (.mul (.neg .v0) .v0)))) rfl
  have hN0 := S.hN0; rw [rMul_zero, rAdd_zero, F.one_mul] at hN0
  -- 3*(a0^2 + h^2) = 12*Delta = 8*a0^2 => 5*a0^2 = 3*h^2 => (5*a0)^2 = (s15*h)^2!
  have h5sq : F.mul (F.mul (rNat F 5) a0) (F.mul (rNat F 5) a0) = F.mul (F.mul F.s15 h) (F.mul F.s15 h) := by
    have h12 : F.mul (rNat F 3) (F.add (F.mul a0 a0) (F.mul h h)) = F.mul (rNat F 8) (F.mul a0 a0) := by
      rw [hN0]
      have h2m := congrArg (F.mul (rNat F 2)) h4a
      have h1 : F.mul (rNat F 2) (F.mul (rNat F 4) (F.mul a0 a0)) = F.mul (rNat F 8) (F.mul a0 a0) :=
        poly2_eq F a0 F.zero (.mul (rNatE 2) (.mul (rNatE 4) (.mul .v0 .v0))) (.mul (rNatE 8) (.mul .v0 .v0)) rfl
      have h2 : F.mul (rNat F 2) (F.mul (rNat F 6) Delta) = F.mul (rNat F 3) (F.mul (rNat F 4) Delta) :=
        poly2_eq F Delta F.zero (.mul (rNatE 2) (.mul (rNatE 6) .v0)) (.mul (rNatE 3) (.mul (rNatE 4) .v0)) rfl
      rw [h1, h2] at h2m; exact h2m.symm
    have hs : rSub F (F.mul (rNat F 8) (F.mul a0 a0)) (F.mul (rNat F 3) (F.add (F.mul a0 a0) (F.mul h h))) = F.zero :=
      (rSub_eq_zero_iff F).mpr h12.symm
    have h53 : F.mul (rNat F 5) (F.mul a0 a0) = F.mul (rNat F 3) (F.mul h h) := by
      apply (rSub_eq_zero_iff F).mp; rw [← hs]
      exact poly2_eq F a0 h
        (rSubE (.mul (rNatE 5) (.mul .v0 .v0)) (.mul (rNatE 3) (.mul .v1 .v1)))
        (rSubE (.mul (rNatE 8) (.mul .v0 .v0)) (.mul (rNatE 3) (.add (.mul .v0 .v0) (.mul .v1 .v1)))) rfl
    have hm5 := congrArg (F.mul (rNat F 5)) h53
    have hl : F.mul (F.mul (rNat F 5) a0) (F.mul (rNat F 5) a0) = F.mul (rNat F 5) (F.mul (rNat F 5) (F.mul a0 a0)) :=
      poly2_eq F a0 F.zero (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 5) (.mul .v0 .v0))) rfl
    have hr : F.mul (F.mul F.s15 h) (F.mul F.s15 h) = F.mul (rNat F 5) (F.mul (rNat F 3) (F.mul h h)) := by
      have hp : F.mul (F.mul F.s15 h) (F.mul F.s15 h) = F.mul (F.mul F.s15 F.s15) (F.mul h h) :=
        poly2_eq F F.s15 h (.mul (.mul .v0 .v1) (.mul .v0 .v1)) (.mul (.mul .v0 .v0) (.mul .v1 .v1)) rfl
      rw [hp, rS15_sq F]
      exact poly2_eq F h F.zero (.mul (rNatE 15) (.mul .v0 .v0)) (.mul (rNatE 5) (.mul (rNatE 3) (.mul .v0 .v0))) rfl
    rw [hl, hm5, ← hr]
  have hhne : h ≠ F.zero := fun hh => by
    rw [hh, rMul_zero, rMul_zero] at h5sq
    have h5a0 : F.mul (rNat F 5) a0 = F.zero := match rMul_eq_zero F h5sq with | Or.inl x => x | Or.inr x => x
    have ha0 : a0 = F.zero := match rMul_eq_zero F h5a0 with
      | Or.inl h5 => False.elim (rNat_succ_ne_zero F 4 h5)
      | Or.inr ha => ha
    exact S.hNZ0 (by rw [ha0, hh, rMul_zero, F.zero_add])
  match rSq_eq_sq F h5sq with
  | Or.inl hp =>
    refine ⟨⟨rS15, rS15, radNeg rS15, radZero, radZero, radZero⟩, ?_, cert_1A1_pos⟩
    refine ⟨hhne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [evalRad_rS15]; exact hp
    · rw [ha1, evalRad_rS15]; exact hp
    · rw [ha2, rMul_neg, evalRad_neg, evalRad_rS15, rNeg_mul, hp]
    · rw [evalRad_zero, rMul_zero]
    · rw [evalRad_zero, rMul_zero]
    · rw [evalRad_zero, rMul_zero]
  | Or.inr hm =>
    refine ⟨⟨radNeg rS15, radNeg rS15, rS15, radZero, radZero, radZero⟩, ?_, cert_1A1_neg⟩
    refine ⟨hhne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [evalRad_neg, evalRad_rS15, rNeg_mul]; exact hm
    · rw [ha1, evalRad_neg, evalRad_rS15, rNeg_mul]; exact hm
    · rw [ha2, rMul_neg, evalRad_rS15, hm, rNeg_neg]
    · rw [evalRad_zero, rMul_zero]
    · rw [evalRad_zero, rMul_zero]
    · rw [evalRad_zero, rMul_zero]

/-- Branch 1A-i (all 3 positions): `τ0 = τ1 = τ2 = 0`. -/
theorem solve_1A1 {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 F.zero F.zero F.zero) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 F.zero F.zero F.zero rt ∧ ValidS3 rt := by
  have hN0 := S.hN0; have hN1 := S.hN1; have hN2 := S.hN2
  rw [rMul_zero, rAdd_zero, F.one_mul] at hN0 hN1 hN2
  have hsq1 : F.mul a1 a1 = F.mul a0 a0 := rAdd_right_cancel F (hN1.trans hN0.symm)
  have hsq2 : F.mul a2 a2 = F.mul a0 a0 := rAdd_right_cancel F (hN2.trans hN0.symm)
  match rSq_eq_sq F hsq1, rSq_eq_sq F hsq2 with
  | Or.inl h1, Or.inl h2 =>
    have hL := S.hL01; rw [h1, h2] at hL
    have hz : F.mul (rNat F 6) Delta = F.zero := by
      rw [← hL]
      exact poly2_eq F a0 F.zero
        (rSubE (.mul (.add (.add .v0 .v0) .v0) (.add (.add .v0 .v0) .v0))
               (.mul (rNatE 3) (.add (.add (.mul .v0 .v0) (.mul .v0 .v0)) (.mul .v0 .v0)))) .zero rfl
    exact False.elim (rPos_ne_zero F (F.pos_mul (rNat_pos F 5) S.hDelta) hz)
  | Or.inl h1, Or.inr h2 => exact solve_1A1_canon F S h1 h2
  | Or.inr h1, Or.inl h2 =>
    let ⟨rt, hm, hv⟩ := solve_1A1_canon F (collapseSys_swap12 S) h2 h1
    exact ⟨rtSwap12 rt, matchesRadTuple_swap12 hm, validS3_swap12 hv⟩
  | Or.inr h1, Or.inr h2 =>
    have h21 : a2 = a1 := h2.trans h1.symm
    have h01 : a0 = F.neg a1 := by rw [h1, rNeg_neg]
    let ⟨rt, hm, hv⟩ := solve_1A1_canon F (collapseSys_swap12 (collapseSys_swap01 S)) h21 h01
    exact ⟨rtSwap01 (rtSwap12 rt), matchesRadTuple_swap01 (matchesRadTuple_swap12 hm),
           validS3_swap01 (validS3_swap12 hv)⟩

theorem branch1A2_eqs {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 F.zero F.zero τ2) (hτ2 : τ2 ≠ F.zero) :
    let u := rSub F a2 a0
    a1 = a0 ∧ F.mul u u = F.mul (rNat F 6) Delta ∧
    F.mul (rNat F 4) a0 = F.neg (F.mul (rNat F 3) u) ∧
    F.mul (rNat F 4) a2 = u ∧
    F.mul (rNat F 5) (F.mul u u) = F.mul (rNat F 48) (F.mul h h) := by
  have hN0 := S.hN0; have hN1 := S.hN1
  rw [rMul_zero, rAdd_zero, F.one_mul] at hN0 hN1
  have hsq1 : F.mul a1 a1 = F.mul a0 a0 := rAdd_right_cancel F (hN1.trans hN0.symm)
  have hW2 := S.hWH2; rw [rMul_zero, rZero_mul, rMul_zero] at hW2
  have he1a2 : F.add (F.mul (F.add (F.add a0 a1) a2) a2) (F.mul (rNat F 3) (F.mul h h)) = F.zero :=
    match rMul_eq_zero F hW2 with | Or.inl h => False.elim (hτ2 h) | Or.inr h => h
  have ha1 : a1 = a0 := match rSq_eq_sq F hsq1 with
    | Or.inl heq => heq
    | Or.inr hneg => by
      rw [hneg, F.add_neg, F.zero_add] at he1a2
      have hp1 : F.Pos (F.add (F.add (F.add (F.mul a2 a2) (F.mul h h)) (F.mul h h)) (F.mul h h)) :=
        rPos_add_sq F (rPos_add_sq F (rSum_sq_pos F S.hNZ2))
      have hz : F.add (F.add (F.add (F.mul a2 a2) (F.mul h h)) (F.mul h h)) (F.mul h h) = F.zero := by
        rw [← he1a2]
        exact poly2_eq F a2 h
          (.add (.add (.add (.mul .v0 .v0) (.mul .v1 .v1)) (.mul .v1 .v1)) (.mul .v1 .v1))
          (.add (.mul .v0 .v0) (.mul (rNatE 3) (.mul .v1 .v1))) rfl
      exact False.elim (rPos_ne_zero F hp1 hz)
  let a := a0; let b := a2; let u := rSub F b a
  have hb_eq : b = F.add a u := by
    unfold u rSub; rw [F.add_comm b (F.neg a), ← F.add_assoc, F.add_neg, F.zero_add]
  have hu2 : F.mul u u = F.mul (rNat F 6) Delta := by
    have hL := S.hL01; rw [ha1] at hL; rw [← hL]
    exact poly2_eq F a b
      (.mul (rSubE .v1 .v0) (rSubE .v1 .v0))
      (rSubE (.mul (.add (.add .v0 .v0) .v1) (.add (.add .v0 .v0) .v1))
             (.mul (rNatE 3) (.add (.add (.mul .v0 .v0) (.mul .v0 .v1)) (.mul .v1 .v0)))) rfl
  have hune : u ≠ F.zero := fun hu0 =>
    rPos_ne_zero F (F.pos_mul (rNat_pos F 5) S.hDelta) (by rw [← hu2, hu0, rMul_zero])
  have h3aH : F.mul (rNat F 3) (F.add (F.mul a a) (F.mul h h)) = F.mul (rNat F 2) (F.mul u u) := by
    rw [hN0, hu2]
    exact poly2_eq F Delta F.zero (.mul (rNatE 3) (.mul (rNatE 4) .v0)) (.mul (rNatE 2) (.mul (rNatE 6) .v0)) rfl
  have h4a3u : F.add (F.mul (rNat F 4) a) (F.mul (rNat F 3) u) = F.zero := by
    have hprod : F.mul u (F.add (F.mul (rNat F 4) a) (F.mul (rNat F 3) u)) = F.zero := by
      have h0 : rSub F (F.add (F.mul (F.add (F.add a a) (F.add a u)) (F.add a u)) (F.mul (rNat F 3) (F.mul h h)))
                       (rSub F (F.mul (rNat F 3) (F.add (F.mul a a) (F.mul h h))) (F.mul (rNat F 2) (F.mul u u))) = F.zero := by
        have he := he1a2; rw [ha1] at he; change F.add (F.mul (F.add (F.add a a) b) b) (F.mul (rNat F 3) (F.mul h h)) = F.zero at he
        rw [← hb_eq, he, (rSub_eq_zero_iff F).mpr h3aH]; unfold rSub; rw [rNeg_zero, F.zero_add]
      rw [← h0]
      exact poly5_eq F a u h F.zero F.zero
        (.mul .v1 (.add (.mul (rNatE 4) .v0) (.mul (rNatE 3) .v1)))
        (rSubE (.add (.mul (.add (.add .v0 .v0) (.add .v0 .v1)) (.add .v0 .v1)) (.mul (rNatE 3) (.mul .v2 .v2)))
               (rSubE (.mul (rNatE 3) (.add (.mul .v0 .v0) (.mul .v2 .v2))) (.mul (rNatE 2) (.mul .v1 .v1)))) rfl
    exact match rMul_eq_zero F hprod with | Or.inl hu => False.elim (hune hu) | Or.inr h => h
  have h4a : F.mul (rNat F 4) a = F.neg (F.mul (rNat F 3) u) := rNeg_unique F ((F.add_comm _ _).trans h4a3u)
  have h4b : F.mul (rNat F 4) b = u := by
    rw [hb_eq, F.left_distrib, h4a]
    exact poly2_eq F u F.zero (.add (.neg (.mul (rNatE 3) .v0)) (.mul (rNatE 4) .v0)) .v0 rfl
  have h5u2 : F.mul (rNat F 5) (F.mul u u) = F.mul (rNat F 48) (F.mul h h) := by
    have hm := congrArg (F.mul (rNat F 16)) h3aH
    have h4asq : F.mul (rNat F 16) (F.mul a a) = F.mul (rNat F 9) (F.mul u u) := by
      have hs := congrArg (fun x => F.mul x x) h4a
      have hl : F.mul (F.mul (rNat F 4) a) (F.mul (rNat F 4) a) = F.mul (rNat F 16) (F.mul a a) :=
        poly2_eq F a F.zero (.mul (.mul (rNatE 4) .v0) (.mul (rNatE 4) .v0)) (.mul (rNatE 16) (.mul .v0 .v0)) rfl
      have hr : F.mul (F.neg (F.mul (rNat F 3) u)) (F.neg (F.mul (rNat F 3) u)) = F.mul (rNat F 9) (F.mul u u) :=
        poly2_eq F u F.zero (.mul (.neg (.mul (rNatE 3) .v0)) (.neg (.mul (rNatE 3) .v0))) (.mul (rNatE 9) (.mul .v0 .v0)) rfl
      rw [hl, hr] at hs; exact hs
    have hsub0 : rSub F (F.mul (rNat F 16) (F.mul (rNat F 2) (F.mul u u)))
                        (F.mul (rNat F 16) (F.mul (rNat F 3) (F.add (F.mul a a) (F.mul h h)))) = F.zero :=
      (rSub_eq_zero_iff F).mpr hm.symm
    have h16e : F.mul (rNat F 16) (F.mul (rNat F 3) (F.add (F.mul a a) (F.mul h h))) =
        F.add (F.mul (rNat F 3) (F.mul (rNat F 16) (F.mul a a))) (F.mul (rNat F 48) (F.mul h h)) :=
      poly2_eq F (F.mul a a) (F.mul h h)
        (.mul (rNatE 16) (.mul (rNatE 3) (.add .v0 .v1)))
        (.add (.mul (rNatE 3) (.mul (rNatE 16) .v0)) (.mul (rNatE 48) .v1)) rfl
    rw [h16e, h4asq] at hsub0
    apply (rSub_eq_zero_iff F).mp; rw [← hsub0]
    exact poly2_eq F (F.mul u u) (F.mul h h)
      (rSubE (.mul (rNatE 5) .v0) (.mul (rNatE 48) .v1))
      (rSubE (.mul (rNatE 16) (.mul (rNatE 2) .v0)) (.add (.mul (rNatE 3) (.mul (rNatE 9) .v0)) (.mul (rNatE 48) .v1))) rfl
  exact ⟨ha1, hu2, h4a, h4b, h5u2⟩

/-- Branch 1A-ii (canonical): `τ0 = τ1 = 0`, `τ2 ≠ 0` (4 canonical × 3 = 12 roots). -/
theorem solve_1A2_canon {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 F.zero F.zero τ2) (hτ2 : τ2 ≠ F.zero) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 F.zero F.zero τ2 rt ∧ ValidS3 rt := by
  let a := a0; let b := a2; let u := rSub F b a
  have ⟨ha1, hu2, h4a, h4b, h5u2⟩ := branch1A2_eqs F S hτ2
  have hune : u ≠ F.zero := fun hu0 =>
    rPos_ne_zero F (F.pos_mul (rNat_pos F 5) S.hDelta) (by change F.mul u u = F.mul (rNat F 6) Delta at hu2; rw [← hu2, hu0, rMul_zero])
  have hhne : h ≠ F.zero := fun hh => by
    rw [hh, rMul_zero, rMul_zero] at h5u2
    exact hune (match rMul_eq_zero F h5u2 with
      | Or.inl h5 => False.elim (rNat_succ_ne_zero F 4 h5)
      | Or.inr hu2z => match rMul_eq_zero F hu2z with | Or.inl x => x | Or.inr x => x)
  have h5usq : F.mul (F.mul (rNat F 5) u) (F.mul (rNat F 5) u) =
      F.mul (F.mul (rNat F 4) (F.mul F.s15 h)) (F.mul (rNat F 4) (F.mul F.s15 h)) := by
    have hm := congrArg (F.mul (rNat F 5)) h5u2
    have hl : F.mul (F.mul (rNat F 5) u) (F.mul (rNat F 5) u) = F.mul (rNat F 5) (F.mul (rNat F 5) (F.mul u u)) :=
      poly2_eq F u F.zero (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 5) (.mul .v0 .v0))) rfl
    have hr : F.mul (F.mul (rNat F 4) (F.mul F.s15 h)) (F.mul (rNat F 4) (F.mul F.s15 h)) =
        F.mul (rNat F 5) (F.mul (rNat F 48) (F.mul h h)) := by
      have hp : F.mul (F.mul (rNat F 4) (F.mul F.s15 h)) (F.mul (rNat F 4) (F.mul F.s15 h)) =
          F.mul (rNat F 16) (F.mul (F.mul F.s15 F.s15) (F.mul h h)) :=
        poly2_eq F F.s15 h (.mul (.mul (rNatE 4) (.mul .v0 .v1)) (.mul (rNatE 4) (.mul .v0 .v1)))
          (.mul (rNatE 16) (.mul (.mul .v0 .v0) (.mul .v1 .v1))) rfl
      rw [hp, rS15_sq F]
      exact poly2_eq F h F.zero (.mul (rNatE 16) (.mul (rNatE 15) (.mul .v0 .v0)))
        (.mul (rNatE 5) (.mul (rNatE 48) (.mul .v0 .v0))) rfl
    rw [hl, hm, ← hr]
  have hbH : F.add (F.mul b b) (F.mul h h) = Delta := by
    have h16b : F.mul (rNat F 16) (F.mul b b) = F.mul u u := by
      have hs := congrArg (fun x => F.mul x x) h4b
      have hl : F.mul (F.mul (rNat F 4) b) (F.mul (rNat F 4) b) = F.mul (rNat F 16) (F.mul b b) :=
        poly2_eq F b F.zero (.mul (.mul (rNatE 4) .v0) (.mul (rNatE 4) .v0)) (.mul (rNatE 16) (.mul .v0 .v0)) rfl
      rw [hl] at hs; exact hs
    have h48 : F.mul (rNat F 48) (F.add (F.mul b b) (F.mul h h)) = F.mul (rNat F 48) Delta := by
      have hp : F.mul (rNat F 48) (F.add (F.mul b b) (F.mul h h)) =
          F.add (F.mul (rNat F 3) (F.mul (rNat F 16) (F.mul b b))) (F.mul (rNat F 48) (F.mul h h)) :=
        poly2_eq F (F.mul b b) (F.mul h h)
          (.mul (rNatE 48) (.add .v0 .v1)) (.add (.mul (rNatE 3) (.mul (rNatE 16) .v0)) (.mul (rNatE 48) .v1)) rfl
      rw [hp, h16b, ← h5u2]
      have h8u : F.add (F.mul (rNat F 3) (F.mul u u)) (F.mul (rNat F 5) (F.mul u u)) = F.mul (rNat F 8) (F.mul u u) :=
        poly2_eq F (F.mul u u) F.zero (.add (.mul (rNatE 3) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 8) .v0) rfl
      rw [h8u, hu2]
      exact poly2_eq F Delta F.zero (.mul (rNatE 8) (.mul (rNatE 6) .v0)) (.mul (rNatE 48) .v0) rfl
    exact rMul_left_cancel F (rNat_succ_ne_zero F 47) h48
  have hτ2sq : F.mul τ2 τ2 = F.mul F.s3 F.s3 := by
    have hN2 := S.hN2; rw [hbH] at hN2
    have h1t := rMul_right_cancel F (rPos_ne_zero F S.hDelta) hN2
    rw [rS3_sq F]
    have h4 : rNat F 4 = F.add F.one (rNat F 3) := poly2_eq F F.zero F.zero (rNatE 4) (.add .one (rNatE 3)) rfl
    rw [h4] at h1t; exact rAdd_left_cancel F h1t
  have h4ne : rNat F 4 ≠ F.zero := rNat_succ_ne_zero F 3
  have mkAb : ∀ (X : R), F.mul (rNat F 5) u = F.mul (rNat F 4) X →
      F.mul (rNat F 5) a = F.neg (F.mul (rNat F 3) X) ∧ F.mul (rNat F 5) b = X := fun X h5u => by
    constructor
    · apply rMul_left_cancel F h4ne
      have h1 : F.mul (rNat F 4) (F.mul (rNat F 5) a) = F.mul (rNat F 5) (F.mul (rNat F 4) a) :=
        poly2_eq F a F.zero (.mul (rNatE 4) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 4) .v0)) rfl
      have h2 : F.mul (rNat F 5) (F.mul (rNat F 3) u) = F.mul (rNat F 3) (F.mul (rNat F 5) u) :=
        poly2_eq F u F.zero (.mul (rNatE 5) (.mul (rNatE 3) .v0)) (.mul (rNatE 3) (.mul (rNatE 5) .v0)) rfl
      rw [h1, h4a, rMul_neg, h2, h5u]
      exact poly2_eq F X F.zero (.neg (.mul (rNatE 3) (.mul (rNatE 4) .v0))) (.mul (rNatE 4) (.neg (.mul (rNatE 3) .v0))) rfl
    · apply rMul_left_cancel F h4ne
      have h1 : F.mul (rNat F 4) (F.mul (rNat F 5) b) = F.mul (rNat F 5) (F.mul (rNat F 4) b) :=
        poly2_eq F b F.zero (.mul (rNatE 4) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 4) .v0)) rfl
      rw [h1, h4b, h5u]
  have dispatch : ∀ (bU bT : Bool),
      F.mul (rNat F 5) u = (match bU with | true => F.mul (rNat F 4) (F.mul F.s15 h) | false => F.neg (F.mul (rNat F 4) (F.mul F.s15 h))) →
      τ2 = (match bT with | true => F.s3 | false => F.neg F.s3) →
      ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 F.zero F.zero τ2 rt ∧ ValidS3 rt := fun bU bT hup htp => by
    let qA := match bU with | true => radNeg (radScale 3 rS15) | false => radScale 3 rS15
    let qB := match bU with | true => rS15 | false => radNeg rS15
    let t2R := match bT with | true => radScale 5 rS3 | false => radNeg (radScale 5 rS3)
    have hcert : ValidS3 ⟨qA, qA, qB, radZero, radZero, t2R⟩ := by
      cases bU <;> cases bT
      · exact cert_1A2_ff
      · exact cert_1A2_ft
      · exact cert_1A2_tf
      · exact cert_1A2_tt
    have h5ab : F.mul (rNat F 5) a = F.mul (evalRad F qA) h ∧ F.mul (rNat F 5) b = F.mul (evalRad F qB) h := by
      cases bU
      · have hup' : F.mul (rNat F 5) u = F.mul (rNat F 4) (F.neg (F.mul F.s15 h)) := by rw [rMul_neg]; exact hup
        have ⟨h5a, h5b⟩ := mkAb _ hup'
        rw [rMul_neg, rNeg_neg] at h5a
        exact ⟨by unfold qA; dsimp only; rw [evalRad_scale, evalRad_rS15, F.mul_assoc]; exact h5a,
               by unfold qB; dsimp only; rw [evalRad_neg, evalRad_rS15, rNeg_mul]; exact h5b⟩
      · have ⟨h5a, h5b⟩ := mkAb _ hup
        exact ⟨by unfold qA; dsimp only; rw [evalRad_neg, evalRad_scale, evalRad_rS15, rNeg_mul, F.mul_assoc]; exact h5a,
               by unfold qB; dsimp only; rw [evalRad_rS15]; exact h5b⟩
    have h5t2 : F.mul (rNat F 5) τ2 = evalRad F t2R := by
      rw [htp]; cases bT
      · unfold t2R; dsimp only; rw [evalRad_neg, evalRad_scale, evalRad_rS3, rMul_neg]
      · unfold t2R; dsimp only; rw [evalRad_scale, evalRad_rS3]
    exact ⟨⟨qA, qA, qB, radZero, radZero, t2R⟩,
      ⟨hhne, h5ab.1, by rw [ha1]; exact h5ab.1, h5ab.2, by rw [evalRad_zero, rMul_zero], by rw [evalRad_zero, rMul_zero], h5t2⟩, hcert⟩
  match rSq_eq_sq F h5usq, rSq_eq_sq F hτ2sq with
  | Or.inl hup, Or.inl htp => exact dispatch true true hup htp
  | Or.inl hup, Or.inr htm => exact dispatch true false hup htm
  | Or.inr hum, Or.inl htp => exact dispatch false true hum htp
  | Or.inr hum, Or.inr htm => exact dispatch false false hum htm

/-- Branch 1A-iii: `τ0 = 0`, `τ1 ≠ 0`, `τ2 ≠ 0` is impossible. -/
theorem solve_1A3_impossible {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 F.zero τ1 τ2) (hτ1 : τ1 ≠ F.zero) (hτ2 : τ2 ≠ F.zero) : False := by
  have hW0 := S.hWH0; rw [rZero_mul] at hW0
  have ha12 : F.add (F.mul a1 a2) (F.mul h h) = F.zero :=
    match rMul_eq_zero F hW0.symm with
    | Or.inl hs => False.elim (rS3_ne_zero F hs)
    | Or.inr hr => match rMul_eq_zero F hr with
      | Or.inl ht => match rMul_eq_zero F ht with | Or.inl h1 => False.elim (hτ1 h1) | Or.inr h2 => False.elim (hτ2 h2)
      | Or.inr h => h
  have hW1 := S.hWH1; rw [rMul_zero, rZero_mul, rMul_zero] at hW1
  have hW2 := S.hWH2; rw [rZero_mul, rZero_mul, rMul_zero] at hW2
  let e1 := F.add (F.add a0 a1) a2
  have he1 : F.add (F.mul e1 a1) (F.mul (rNat F 3) (F.mul h h)) = F.zero :=
    match rMul_eq_zero F hW1 with | Or.inl h => False.elim (hτ1 h) | Or.inr h => h
  have he2 : F.add (F.mul e1 a2) (F.mul (rNat F 3) (F.mul h h)) = F.zero :=
    match rMul_eq_zero F hW2 with | Or.inl h => False.elim (hτ2 h) | Or.inr h => h
  have hdiff : F.mul e1 (rSub F a1 a2) = F.zero := by
    have h0 : rSub F (F.add (F.mul e1 a1) (F.mul (rNat F 3) (F.mul h h)))
                     (F.add (F.mul e1 a2) (F.mul (rNat F 3) (F.mul h h))) = F.zero := by
      rw [he1, he2]; unfold rSub; rw [rNeg_zero, F.zero_add]
    rw [← h0]
    exact poly5_eq F e1 a1 a2 h F.zero
      (.mul .v0 (rSubE .v1 .v2))
      (rSubE (.add (.mul .v0 .v1) (.mul (rNatE 3) (.mul .v3 .v3)))
             (.add (.mul .v0 .v2) (.mul (rNatE 3) (.mul .v3 .v3)))) rfl
  match rMul_eq_zero F hdiff with
  | Or.inl he0 =>
    rw [he0, rZero_mul, F.zero_add] at he1
    have hh0 : h = F.zero := match rMul_eq_zero F he1 with
      | Or.inl h3 => False.elim (rNat_succ_ne_zero F 2 h3)
      | Or.inr hh => match rMul_eq_zero F hh with | Or.inl x => x | Or.inr x => x
    rw [hh0, rMul_zero, rAdd_zero] at ha12
    match rMul_eq_zero F ha12 with
    | Or.inl ha1 => exact S.hNZ1 (by rw [ha1, hh0, rMul_zero, F.zero_add])
    | Or.inr ha2 => exact S.hNZ2 (by rw [ha2, hh0, rMul_zero, F.zero_add])
  | Or.inr hd0 =>
    have haeq : a1 = a2 := (rSub_eq_zero_iff F).mp hd0
    rw [← haeq] at ha12
    exact S.hNZ1 ha12

/-- Top-level polynomial expressions for Branch 1B-ii `(w, L)` resultant elimination. -/
def b2_w2   : RExpr5 := .mul .v0 .v0
def b2_w3   : RExpr5 := .mul b2_w2 .v0
def b2_w4   : RExpr5 := .mul b2_w2 b2_w2
def b2_eF1  : RExpr5 := .add (.mul (rNatE 6) (.mul .v0 (.add (.mul (rNatE 3) .v0) .one))) (.mul (rNatE 3) .v1)
def b2_eF2  : RExpr5 := .add (.mul (rNatE 6) (.mul (.add .v0 .one) (.add (.mul (rNatE 3) .v0) .one))) (.mul (rNatE 3) .v1)
def b2_eabL : RExpr5 := .add (.mul (rNatE 6) (.mul .v0 (.add .v0 .one))) .v1
def b2_ea2L : RExpr5 := .add (.mul (rNatE 6) (.mul .v0 .v0)) .v1
def b2_eb2L : RExpr5 := .add (.mul (rNatE 6) (.mul (.add .v0 .one) (.add .v0 .one))) .v1
def b2_eAraw : RExpr5 := rSubE (.mul b2_eF1 b2_eF2) (.mul b2_eabL (rSubE (rNatE 12) (.mul (rNatE 3) b2_ea2L)))
def b2_eBraw : RExpr5 := rSubE (.mul (.add (.mul (rNatE 3) (.mul b2_eabL b2_eabL)) (.mul b2_eF1 b2_eF1)) b2_eb2L)
                               (.mul (rNatE 12) (.mul b2_eabL b2_eabL))
def b2_eA   : RExpr5 := .add (.add (.mul (rNatE 2) (.mul .v1 .v1))
                                   (.mul (.add (.add (.mul (rNatE 24) b2_w2) (.mul (rNatE 18) .v0)) .one) .v1))
                             (rSubE (.add (.add (.mul (rNatE 72) b2_w4) (.mul (rNatE 108) b2_w3)) (.mul (rNatE 30) b2_w2)) (.mul (rNatE 6) .v0))
def b2_ep1  : RExpr5 := .add (.add (.mul (rNatE 4) b2_w2) (.mul (rNatE 8) .v0)) .one
def b2_ep0  : RExpr5 := rSubE (.add (.add (.mul (rNatE 24) b2_w4) (.mul (rNatE 32) b2_w3)) (.mul (rNatE 2) b2_w2)) (.mul (rNatE 6) .v0)
def b2_eR2  : RExpr5 := .add (.mul b2_ep1 .v1) b2_ep0
def b2_ecof : RExpr5 := .add (.add (.add (.mul (rNatE 4) .v1) (.mul (rNatE 24) b2_w2)) (.mul (rNatE 36) .v0)) (rNatE 18)
def b2_ea1  : RExpr5 := .add (.add (.mul (rNatE 24) b2_w2) (.mul (rNatE 18) .v0)) .one
def b2_eQ   : RExpr5 := rSubE (.add (.mul (rNatE 2) (.mul b2_ep1 .v1)) (.mul b2_ea1 b2_ep1)) (.mul (rNatE 2) b2_ep0)
def b2_eEw  : RExpr5 := .mul (rNatE 32) (.mul b2_w2 (.mul (.add .v0 .one)
  (.mul (.add (.mul (rNatE 8) .v0) (rNatE 5))
        (.add (.add (.mul (rNatE 8) b2_w2) (.mul (rNatE 4) .v0)) .one))))

theorem b2_id_A   : p2Ops.eqN (comp2 (.mul (rNatE 6) b2_eA)) (comp2 b2_eAraw) = 0 := Eq.refl 0
theorem b2_id_R2  : p2Ops.eqN (comp2 (.mul (.neg (rNatE 108)) b2_eR2))
                              (comp2 (rSubE (.mul (rNatE 4) b2_eBraw) (.mul b2_ecof b2_eAraw))) = 0 := Eq.refl 0
theorem b2_id_Ew  : p2Ops.eqN (comp2 b2_eEw) (comp2 (rSubE (.mul (.mul b2_ep1 b2_ep1) b2_eA) (.mul b2_eQ b2_eR2))) = 0 := Eq.refl 0

theorem branch1B2_elim_wL {R : Type} (F : OrderedRadField R) {w L : R}
    (hAraw : evalRExpr5 F w L F.zero F.zero F.zero b2_eAraw = F.zero)
    (hBraw : evalRExpr5 F w L F.zero F.zero F.zero b2_eBraw = F.zero)
    (hwne : w ≠ F.zero) (hw1ne : F.add w F.one ≠ F.zero) :
    F.mul (rNat F 8) w = F.neg (rNat F 5) ∧ F.mul (rNat F 32) L = rNat F 5 := by
  have hA0 : evalRExpr5 F w L F.zero F.zero F.zero b2_eA = F.zero := by
    have h6A : F.mul (rNat F 6) (evalRExpr5 F w L F.zero F.zero F.zero b2_eA) = F.zero :=
      (poly2_eq F w L (.mul (rNatE 6) b2_eA) b2_eAraw b2_id_A).trans hAraw
    exact match rMul_eq_zero F h6A with | Or.inl h => False.elim (rNat_succ_ne_zero F 5 h) | Or.inr h => h
  have hR20 : evalRExpr5 F w L F.zero F.zero F.zero b2_eR2 = F.zero := by
    have h108 : F.mul (F.neg (rNat F 108)) (evalRExpr5 F w L F.zero F.zero F.zero b2_eR2) = F.zero := by
      have heq := poly2_eq F w L (.mul (.neg (rNatE 108)) b2_eR2)
        (rSubE (.mul (rNatE 4) b2_eBraw) (.mul b2_ecof b2_eAraw)) b2_id_R2
      change evalRExpr5 F w L F.zero F.zero F.zero (.mul (.neg (rNatE 108)) b2_eR2) = F.zero
      rw [heq]; change rSub F (F.mul (rNat F 4) (evalRExpr5 F w L F.zero F.zero F.zero b2_eBraw))
                              (F.mul (evalRExpr5 F w L F.zero F.zero F.zero b2_ecof)
                                     (evalRExpr5 F w L F.zero F.zero F.zero b2_eAraw)) = F.zero
      rw [hBraw, hAraw, rMul_zero, rMul_zero]; unfold rSub; rw [rNeg_zero, F.zero_add]
    exact match rMul_eq_zero F h108 with
      | Or.inl h => False.elim (rNat_succ_ne_zero F 107 (by rw [← rNeg_neg F (rNat F 108), h, rNeg_zero]))
      | Or.inr h => h
  have hEw : evalRExpr5 F w L F.zero F.zero F.zero b2_eEw = F.zero := by
    rw [poly2_eq F w L b2_eEw (rSubE (.mul (.mul b2_ep1 b2_ep1) b2_eA) (.mul b2_eQ b2_eR2)) b2_id_Ew]
    change rSub F (F.mul (evalRExpr5 F w L F.zero F.zero F.zero (.mul b2_ep1 b2_ep1)) (evalRExpr5 F w L F.zero F.zero F.zero b2_eA))
                  (F.mul (evalRExpr5 F w L F.zero F.zero F.zero b2_eQ) (evalRExpr5 F w L F.zero F.zero F.zero b2_eR2)) = F.zero
    rw [hA0, hR20, rMul_zero, rMul_zero]; unfold rSub; rw [rNeg_zero, F.zero_add]
  have hqne : F.add (F.add (F.mul (rNat F 8) (F.mul w w)) (F.mul (rNat F 4) w)) F.one ≠ F.zero := fun hq => by
    have hp : F.Pos (F.add F.one (F.mul (F.add (F.mul (rNat F 4) w) F.one) (F.add (F.mul (rNat F 4) w) F.one))) :=
      rPos_add_sq F F.pos_one
    have hz : F.add F.one (F.mul (F.add (F.mul (rNat F 4) w) F.one) (F.add (F.mul (rNat F 4) w) F.one)) = F.zero := by
      have hm := congrArg (F.mul (rNat F 2)) hq; rw [rMul_zero] at hm; rw [← hm]
      exact poly2_eq F w F.zero
        (.add .one (.mul (.add (.mul (rNatE 4) .v0) .one) (.add (.mul (rNatE 4) .v0) .one)))
        (.mul (rNatE 2) (.add (.add (.mul (rNatE 8) (.mul .v0 .v0)) (.mul (rNatE 4) .v0)) .one)) rfl
    exact rPos_ne_zero F hp hz
  have h8w5 : F.add (F.mul (rNat F 8) w) (rNat F 5) = F.zero :=
    match rMul_eq_zero F hEw with
    | Or.inl h32 => False.elim (rNat_succ_ne_zero F 31 h32)
    | Or.inr r1 => match rMul_eq_zero F r1 with
      | Or.inl hw2 => False.elim (hwne (match rMul_eq_zero F hw2 with | Or.inl x => x | Or.inr x => x))
      | Or.inr r2 => match rMul_eq_zero F r2 with
        | Or.inl h1 => False.elim (hw1ne h1)
        | Or.inr r3 => match rMul_eq_zero F r3 with
          | Or.inl h => h
          | Or.inr hq => False.elim (hqne hq)
  have h8w : F.mul (rNat F 8) w = F.neg (rNat F 5) := rNeg_unique F ((F.add_comm _ _).trans h8w5)
  have h32L : F.mul (rNat F 32) L = rNat F 5 := by
    have h4096 : F.mul (F.neg (rNat F 312)) (rSub F (F.mul (rNat F 32) L) (rNat F 5)) = F.zero := by
      have h0 := congrArg (F.mul (rNat F 4096)) hR20; rw [rMul_zero] at h0
      have hsub : evalRExpr5 F w L F.zero F.zero F.zero (.mul (rNatE 4096) b2_eR2) =
          F.add (F.mul (rNat F 64) (F.mul (F.add (F.add (F.mul (rNat F 4) (F.mul (F.mul (rNat F 8) w) (F.mul (rNat F 8) w)))
                                                        (F.mul (rNat F 64) (F.mul (rNat F 8) w)))
                                                 (rNat F 64)) L))
                (rSub F (F.add (F.add (F.mul (rNat F 24) (F.mul (F.mul (F.mul (rNat F 8) w) (F.mul (rNat F 8) w))
                                                                (F.mul (F.mul (rNat F 8) w) (F.mul (rNat F 8) w))))
                                      (F.mul (rNat F 256) (F.mul (F.mul (F.mul (rNat F 8) w) (F.mul (rNat F 8) w))
                                                                 (F.mul (rNat F 8) w))))
                               (F.mul (rNat F 128) (F.mul (F.mul (rNat F 8) w) (F.mul (rNat F 8) w))))
                        (F.mul (rNat F 3072) (F.mul (rNat F 8) w))) :=
        poly2_eq F w L (.mul (rNatE 4096) b2_eR2)
          (.add (.mul (rNatE 64) (.mul (.add (.add (.mul (rNatE 4) (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v0)))
                                                   (.mul (rNatE 64) (.mul (rNatE 8) .v0))) (rNatE 64)) .v1))
                (rSubE (.add (.add (.mul (rNatE 24) (.mul (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v0))
                                                          (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v0))))
                                   (.mul (rNatE 256) (.mul (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v0))
                                                            (.mul (rNatE 8) .v0))))
                             (.mul (rNatE 128) (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v0))))
                       (.mul (rNatE 3072) (.mul (rNatE 8) .v0)))) rfl
      change evalRExpr5 F w L F.zero F.zero F.zero (.mul (rNatE 4096) b2_eR2) = F.zero at h0
      rw [hsub, h8w] at h0; rw [← h0]
      exact poly2_eq F L F.zero
        (.mul (.neg (rNatE 312)) (rSubE (.mul (rNatE 32) .v0) (rNatE 5)))
        (.add (.mul (rNatE 64) (.mul (.add (.add (.mul (rNatE 4) (.mul (.neg (rNatE 5)) (.neg (rNatE 5))))
                                                 (.mul (rNatE 64) (.neg (rNatE 5)))) (rNatE 64)) .v0))
              (rSubE (.add (.add (.mul (rNatE 24) (.mul (.mul (.neg (rNatE 5)) (.neg (rNatE 5)))
                                                        (.mul (.neg (rNatE 5)) (.neg (rNatE 5)))))
                                 (.mul (rNatE 256) (.mul (.mul (.neg (rNatE 5)) (.neg (rNatE 5))) (.neg (rNatE 5)))))
                           (.mul (rNatE 128) (.mul (.neg (rNatE 5)) (.neg (rNatE 5)))))
                     (.mul (rNatE 3072) (.neg (rNatE 5))))) rfl
    exact match rMul_eq_zero F h4096 with
      | Or.inl h => False.elim (rNat_succ_ne_zero F 311 (by rw [← rNeg_neg F (rNat F 312), h, rNeg_zero]))
      | Or.inr h => (rSub_eq_zero_iff F).mp h
  exact ⟨h8w, h32L⟩

theorem branch1B2_extract_t {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2)
    (hτ0 : τ0 ≠ F.zero) (hτ2 : τ2 ≠ F.zero) (ha1 : a1 = a0) :
    let H := F.mul h h; let e1 := F.add (F.add a0 a0) a2
    F.mul τ1 τ1 = F.mul τ0 τ0 ∧
    ∃ t : R, t ≠ F.zero ∧ F.mul t t = F.mul τ2 τ2 ∧
      F.add (F.mul e1 a0) (F.mul (rNat F 3) H) = F.mul F.s3 (F.mul t (F.add (F.mul a0 a2) H)) ∧
      F.mul t (F.add (F.mul e1 a2) (F.mul (rNat F 3) H)) =
        F.mul F.s3 (rSub F (F.mul (rNat F 4) Delta) (F.add (F.mul a0 a0) H)) := by
  let H := F.mul h h
  have hτ01sq : F.mul τ1 τ1 = F.mul τ0 τ0 := by
    have hN1 := S.hN1; rw [ha1] at hN1
    exact rAdd_left_cancel F (rMul_right_cancel F S.hNZ0 (hN1.trans S.hN0.symm))
  have hτ0sqH : F.mul (F.mul τ0 τ0) (F.add (F.mul a0 a0) H) = rSub F (F.mul (rNat F 4) Delta) (F.add (F.mul a0 a0) H) := by
    have h0 := S.hN0; rw [rRight_distrib, F.one_mul] at h0
    apply (rSub_eq_zero_iff F).mp; rw [← (rSub_eq_zero_iff F).mpr h0]
    exact poly5_eq F (F.add (F.mul a0 a0) H) (F.mul (F.mul τ0 τ0) (F.add (F.mul a0 a0) H)) (F.mul (rNat F 4) Delta) F.zero F.zero
      (rSubE .v1 (rSubE .v2 .v0)) (rSubE (.add .v0 .v1) .v2) rfl
  refine ⟨hτ01sq, ?_⟩
  match rSq_eq_sq F hτ01sq with
  | Or.inl h10 =>
    refine ⟨τ2, hτ2, rfl, ?_, ?_⟩
    · have hW0 := S.hWH0; rw [ha1, h10] at hW0
      have hr : F.mul F.s3 (F.mul (F.mul τ0 τ2) (F.add (F.mul a0 a2) H)) =
          F.mul τ0 (F.mul F.s3 (F.mul τ2 (F.add (F.mul a0 a2) H))) :=
        poly5_eq F F.s3 τ0 τ2 (F.add (F.mul a0 a2) H) F.zero
          (.mul .v0 (.mul (.mul .v1 .v2) .v3)) (.mul .v1 (.mul .v0 (.mul .v2 .v3))) rfl
      rw [hr] at hW0; exact rMul_left_cancel F hτ0 hW0
    · have hW2 := S.hWH2; rw [ha1, h10, hτ0sqH] at hW2; exact hW2
  | Or.inr h10 =>
    refine ⟨F.neg τ2, fun hnt => hτ2 (by rw [← rNeg_neg F τ2, hnt, rNeg_zero]), rNeg_mul_neg F τ2 τ2, ?_, ?_⟩
    · have hW0 := S.hWH0; rw [ha1, h10] at hW0
      have hr : F.mul F.s3 (F.mul (F.mul (F.neg τ0) τ2) (F.add (F.mul a0 a2) H)) =
          F.mul τ0 (F.mul F.s3 (F.mul (F.neg τ2) (F.add (F.mul a0 a2) H))) :=
        poly5_eq F F.s3 τ0 τ2 (F.add (F.mul a0 a2) H) F.zero
          (.mul .v0 (.mul (.mul (.neg .v1) .v2) .v3)) (.mul .v1 (.mul .v0 (.mul (.neg .v2) .v3))) rfl
      rw [hr] at hW0; exact rMul_left_cancel F hτ0 hW0
    · have hW2 := S.hWH2; rw [ha1, h10, rMul_neg, rNeg_mul, rMul_neg, hτ0sqH] at hW2
      rw [rNeg_mul, hW2, rNeg_neg]

theorem branch1B2_no6 {R : Type} (F : OrderedRadField R) {Delta h x τ : R}
    (hDelta : F.Pos Delta)
    (hN : F.mul (F.add F.one (F.mul τ τ)) (F.add (F.mul x x) (F.mul h h)) = F.mul (rNat F 4) Delta) :
    F.mul x x ≠ F.mul (rNat F 6) Delta := fun h6 => by
  have hpos : F.Pos (F.add (F.add (F.mul (rNat F 2) Delta) (F.mul h h))
                           (F.mul (F.mul τ τ) (F.add (F.mul (rNat F 6) Delta) (F.mul h h)))) := by
    have hp1 : F.Pos (F.add (F.mul (rNat F 2) Delta) (F.mul h h)) := rPos_add_sq F (F.pos_mul (rNat_pos F 1) hDelta)
    match F.eq_zero_or_ne τ with
    | Or.inl h0 => rw [h0, rMul_zero, rZero_mul, rAdd_zero]; exact hp1
    | Or.inr hne => exact F.pos_add hp1 (F.pos_mul (F.pos_sq hne) (rPos_add_sq F (F.pos_mul (rNat_pos F 5) hDelta)))
  have hz : F.add (F.add (F.mul (rNat F 2) Delta) (F.mul h h))
                  (F.mul (F.mul τ τ) (F.add (F.mul (rNat F 6) Delta) (F.mul h h))) = F.zero := by
    rw [h6] at hN; rw [← (rSub_eq_zero_iff F).mpr hN]
    exact poly5_eq F Delta h τ F.zero F.zero
      (.add (.add (.mul (rNatE 2) .v0) (.mul .v1 .v1)) (.mul (.mul .v2 .v2) (.add (.mul (rNatE 6) .v0) (.mul .v1 .v1))))
      (rSubE (.mul (.add .one (.mul .v2 .v2)) (.add (.mul (rNatE 6) .v0) (.mul .v1 .v1))) (.mul (rNatE 4) .v0)) rfl
  exact rPos_ne_zero F hpos hz

theorem branch1B2_solve_wL {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 t : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2) (ha1 : a1 = a0)
    (htne : t ≠ F.zero) (ht2 : F.mul t t = F.mul τ2 τ2)
    (hEq1 : F.add (F.mul (F.add (F.add a0 a0) a2) a0) (F.mul (rNat F 3) (F.mul h h)) =
            F.mul F.s3 (F.mul t (F.add (F.mul a0 a2) (F.mul h h))))
    (hEq2 : F.mul t (F.add (F.mul (F.add (F.add a0 a0) a2) a2) (F.mul (rNat F 3) (F.mul h h))) =
            F.mul F.s3 (rSub F (F.mul (rNat F 4) Delta) (F.add (F.mul a0 a0) (F.mul h h)))) :
    let u := rSub F a2 a0; let H := F.mul h h
    F.mul u u = F.mul (rNat F 6) Delta ∧
    F.mul (rNat F 8) a0 = F.neg (F.mul (rNat F 5) u) ∧
    F.mul (rNat F 8) a2 = F.mul (rNat F 3) u ∧
    F.mul (rNat F 32) H = F.mul (rNat F 5) Delta := by
  let a := a0; let b := a2; let H := F.mul h h; let u := rSub F b a
  have hDne : Delta ≠ F.zero := rPos_ne_zero F S.hDelta
  have hb_eq : b = F.add a u := by unfold u rSub; rw [F.add_comm b (F.neg a), ← F.add_assoc, F.add_neg, F.zero_add]
  have hu2 : F.mul u u = F.mul (rNat F 6) Delta := by
    have hL := S.hL01; rw [ha1] at hL; rw [← hL]
    exact poly2_eq F a b (.mul (rSubE .v1 .v0) (rSubE .v1 .v0))
      (rSubE (.mul (.add (.add .v0 .v0) .v1) (.add (.add .v0 .v0) .v1))
             (.mul (rNatE 3) (.add (.add (.mul .v0 .v0) (.mul .v0 .v1)) (.mul .v1 .v0)))) rfl
  have hune : u ≠ F.zero := fun hu0 => rPos_ne_zero F (F.pos_mul (rNat_pos F 5) S.hDelta) (by rw [← hu2, hu0, rMul_zero])
  let w := F.mul a (F.inv u); let L := F.mul H (F.inv Delta)
  have ha_wu : a = F.mul w u := by unfold w; rw [F.mul_assoc, rInv_mul F hune, rMul_one]
  have hb_wu : b = F.mul (F.add w F.one) u := by rw [hb_eq, ha_wu, rRight_distrib, F.one_mul]
  have hH_LD : H = F.mul L Delta := by unfold L; rw [F.mul_assoc, rInv_mul F hDne, rMul_one]
  let F1  := F.add (F.mul (rNat F 6) (F.mul w (F.add (F.mul (rNat F 3) w) F.one))) (F.mul (rNat F 3) L)
  let F2  := F.add (F.mul (rNat F 6) (F.mul (F.add w F.one) (F.add (F.mul (rNat F 3) w) F.one))) (F.mul (rNat F 3) L)
  let abL := F.add (F.mul (rNat F 6) (F.mul w (F.add w F.one))) L
  let a2L := F.add (F.mul (rNat F 6) (F.mul w w)) L
  let b2L := F.add (F.mul (rNat F 6) (F.mul (F.add w F.one) (F.add w F.one))) L
  have scaleQuad : ∀ (p q c : R), F.add (F.mul (F.mul p u) (F.mul q u)) (F.mul c H) =
      F.mul Delta (F.add (F.mul (rNat F 6) (F.mul p q)) (F.mul c L)) := fun p q c => by
    rw [hH_LD]
    have hp1 : F.mul (F.mul p u) (F.mul q u) = F.mul (F.mul p q) (F.mul u u) :=
      poly5_eq F p q u F.zero F.zero (.mul (.mul .v0 .v2) (.mul .v1 .v2)) (.mul (.mul .v0 .v1) (.mul .v2 .v2)) rfl
    rw [hp1, hu2]
    exact poly5_eq F (F.mul p q) c L Delta F.zero
      (.add (.mul .v0 (.mul (rNatE 6) .v3)) (.mul .v1 (.mul .v2 .v3)))
      (.mul .v3 (.add (.mul (rNatE 6) .v0) (.mul .v1 .v2))) rfl
  have he1_wu : F.add (F.add a a) b = F.mul (F.add (F.mul (rNat F 3) w) F.one) u := by
    rw [ha_wu, hb_wu]
    exact poly2_eq F w u (.add (.add (.mul .v0 .v1) (.mul .v0 .v1)) (.mul (.add .v0 .one) .v1))
      (.mul (.add (.mul (rNatE 3) .v0) .one) .v1) rfl
  have hF1 : F.add (F.mul (F.add (F.add a a) b) a) (F.mul (rNat F 3) H) = F.mul Delta F1 := by
    rw [he1_wu, ha_wu, scaleQuad]; unfold F1; rw [F.mul_comm w]
  have hF2 : F.add (F.mul (F.add (F.add a a) b) b) (F.mul (rNat F 3) H) = F.mul Delta F2 := by
    rw [he1_wu, hb_wu, scaleQuad]; unfold F2; rw [F.mul_comm (F.add w F.one)]
  have habL : F.add (F.mul a b) H = F.mul Delta abL := by
    have h := scaleQuad w (F.add w F.one) F.one; rw [F.one_mul, F.one_mul] at h; rw [ha_wu, hb_wu]; exact h
  have ha2L : F.add (F.mul a a) H = F.mul Delta a2L := by
    have h := scaleQuad w w F.one; rw [F.one_mul, F.one_mul] at h; rw [ha_wu]; exact h
  have hb2L : F.add (F.mul b b) H = F.mul Delta b2L := by
    have h := scaleQuad (F.add w F.one) (F.add w F.one) F.one; rw [F.one_mul, F.one_mul] at h; rw [hb_wu]; exact h
  have hAraw : rSub F (F.mul F1 F2) (F.mul abL (rSub F (rNat F 12) (F.mul (rNat F 3) a2L))) = F.zero := by
    have hm : F.mul (F.add (F.mul (F.add (F.add a a) b) a) (F.mul (rNat F 3) H))
                    (F.mul t (F.add (F.mul (F.add (F.add a a) b) b) (F.mul (rNat F 3) H))) =
              F.mul (F.mul F.s3 (F.mul t (F.add (F.mul a b) H)))
                    (F.mul F.s3 (rSub F (F.mul (rNat F 4) Delta) (F.add (F.mul a a) H))) := by rw [hEq1, hEq2]
    rw [hF1, hF2, habL, ha2L] at hm
    have hl : F.mul (F.mul Delta F1) (F.mul t (F.mul Delta F2)) = F.mul t (F.mul (F.mul Delta Delta) (F.mul F1 F2)) :=
      poly5_eq F Delta t F1 F2 F.zero (.mul (.mul .v0 .v2) (.mul .v1 (.mul .v0 .v3)))
        (.mul .v1 (.mul (.mul .v0 .v0) (.mul .v2 .v3))) rfl
    have hr : F.mul (F.mul F.s3 (F.mul t (F.mul Delta abL))) (F.mul F.s3 (rSub F (F.mul (rNat F 4) Delta) (F.mul Delta a2L))) =
        F.mul t (F.mul (F.mul Delta Delta) (F.mul abL (rSub F (rNat F 12) (F.mul (rNat F 3) a2L)))) := by
      have hp : F.mul (F.mul F.s3 (F.mul t (F.mul Delta abL))) (F.mul F.s3 (rSub F (F.mul (rNat F 4) Delta) (F.mul Delta a2L))) =
          F.mul (F.mul F.s3 F.s3) (F.mul t (F.mul (F.mul Delta Delta) (F.mul abL (rSub F (rNat F 4) a2L)))) :=
        poly5_eq F F.s3 t Delta abL a2L
          (.mul (.mul .v0 (.mul .v1 (.mul .v2 .v3))) (.mul .v0 (rSubE (.mul (rNatE 4) .v2) (.mul .v2 .v4))))
          (.mul (.mul .v0 .v0) (.mul .v1 (.mul (.mul .v2 .v2) (.mul .v3 (rSubE (rNatE 4) .v4))))) rfl
      rw [hp, rS3_sq F]
      exact poly5_eq F t Delta abL a2L F.zero
        (.mul (rNatE 3) (.mul .v0 (.mul (.mul .v1 .v1) (.mul .v2 (rSubE (rNatE 4) .v3)))))
        (.mul .v0 (.mul (.mul .v1 .v1) (.mul .v2 (rSubE (rNatE 12) (.mul (rNatE 3) .v3))))) rfl
    rw [hl, hr] at hm
    have hD2ne : F.mul Delta Delta ≠ F.zero := fun h0 => match rMul_eq_zero F h0 with | Or.inl x => hDne x | Or.inr x => hDne x
    exact (rSub_eq_zero_iff F).mpr (rMul_left_cancel F hD2ne (rMul_left_cancel F htne hm))
  have hBraw : rSub F (F.mul (F.add (F.mul (rNat F 3) (F.mul abL abL)) (F.mul F1 F1)) b2L)
                      (F.mul (rNat F 12) (F.mul abL abL)) = F.zero := by
    have hsq := congrArg (fun x => F.mul (F.mul x x) (F.add (F.mul b b) H)) hEq1
    have ht2b : F.mul (F.mul t t) (F.add (F.mul b b) H) = rSub F (F.mul (rNat F 4) Delta) (F.add (F.mul b b) H) := by
      have hN2 := S.hN2; rw [rRight_distrib, F.one_mul, ← ht2] at hN2
      apply (rSub_eq_zero_iff F).mp; rw [← (rSub_eq_zero_iff F).mpr hN2]
      exact poly5_eq F (F.add (F.mul b b) H) (F.mul (F.mul t t) (F.add (F.mul b b) H)) (F.mul (rNat F 4) Delta) F.zero F.zero
        (rSubE .v1 (rSubE .v2 .v0)) (rSubE (.add .v0 .v1) .v2) rfl
    have hr1 : F.mul (F.mul (F.mul F.s3 (F.mul t (F.add (F.mul a b) H)))
                            (F.mul F.s3 (F.mul t (F.add (F.mul a b) H)))) (F.add (F.mul b b) H) =
        F.mul (F.mul F.s3 F.s3) (F.mul (F.mul (F.add (F.mul a b) H) (F.add (F.mul a b) H))
                                       (F.mul (F.mul t t) (F.add (F.mul b b) H))) :=
      poly5_eq F F.s3 t (F.add (F.mul a b) H) (F.add (F.mul b b) H) F.zero
        (.mul (.mul (.mul .v0 (.mul .v1 .v2)) (.mul .v0 (.mul .v1 .v2))) .v3)
        (.mul (.mul .v0 .v0) (.mul (.mul .v2 .v2) (.mul (.mul .v1 .v1) .v3))) rfl
    rw [hr1, rS3_sq F, ht2b, hF1, habL, hb2L] at hsq
    have hD3 : F.mul (F.mul Delta (F.mul Delta Delta))
        (rSub F (F.mul (F.add (F.mul (rNat F 3) (F.mul abL abL)) (F.mul F1 F1)) b2L)
                (F.mul (rNat F 12) (F.mul abL abL))) = F.zero := by
      rw [← (rSub_eq_zero_iff F).mpr hsq]
      exact poly5_eq F Delta F1 abL b2L F.zero
        (.mul (.mul .v0 (.mul .v0 .v0)) (rSubE (.mul (.add (.mul (rNatE 3) (.mul .v2 .v2)) (.mul .v1 .v1)) .v3)
                                               (.mul (rNatE 12) (.mul .v2 .v2))))
        (rSubE (.mul (.mul (.mul .v0 .v1) (.mul .v0 .v1)) (.mul .v0 .v3))
               (.mul (rNatE 3) (.mul (.mul (.mul .v0 .v2) (.mul .v0 .v2)) (rSubE (.mul (rNatE 4) .v0) (.mul .v0 .v3))))) rfl
    have hD3ne : F.mul Delta (F.mul Delta Delta) ≠ F.zero := fun h0 =>
      match rMul_eq_zero F h0 with | Or.inl x => hDne x | Or.inr x => match rMul_eq_zero F x with | Or.inl y => hDne y | Or.inr y => hDne y
    exact match rMul_eq_zero F hD3 with | Or.inl h => False.elim (hD3ne h) | Or.inr h => h
  have hwne : w ≠ F.zero := fun hw0 =>
    branch1B2_no6 F S.hDelta S.hN2 (by change F.mul b b = _; rw [hb_wu, hw0, F.zero_add, F.one_mul]; exact hu2)
  have hw1ne : F.add w F.one ≠ F.zero := fun hw1 => by
    have hw_m1 : w = F.neg F.one := rNeg_unique F ((F.add_comm _ _).trans hw1)
    exact branch1B2_no6 F S.hDelta S.hN0 (by change F.mul a a = _; rw [ha_wu, hw_m1, rNeg_mul, F.one_mul, rNeg_mul_neg]; exact hu2)
  have ⟨h8w, h32L⟩ := branch1B2_elim_wL F hAraw hBraw hwne hw1ne
  have h8a : F.mul (rNat F 8) a = F.neg (F.mul (rNat F 5) u) := by rw [ha_wu, ← F.mul_assoc, h8w, rNeg_mul]
  have h8b : F.mul (rNat F 8) b = F.mul (rNat F 3) u := by
    rw [hb_eq, F.left_distrib, h8a]
    exact poly2_eq F u F.zero (.add (.neg (.mul (rNatE 5) .v0)) (.mul (rNatE 8) .v0)) (.mul (rNatE 3) .v0) rfl
  exact ⟨hu2, h8a, h8b, by change F.mul (rNat F 32) H = _; rw [hH_LD, ← F.mul_assoc, h32L]⟩

theorem branch1B2_wh_sgn {R : Type} (F : OrderedRadField R) {h a0 a2 τ0 τ1 τ2 : R}
    (hhne : h ≠ F.zero)
    (h8a : F.mul (rNat F 8) a0 = F.neg (F.mul (rNat F 5) (rSub F a2 a0)))
    (h8b : F.mul (rNat F 8) a2 = F.mul (rNat F 3) (rSub F a2 a0))
    (h5usq : F.mul (F.mul (rNat F 5) (rSub F a2 a0)) (F.mul (rNat F 5) (rSub F a2 a0)) =
             F.mul (F.mul (rNat F 8) (F.mul F.s15 h)) (F.mul (rNat F 8) (F.mul F.s15 h)))
    (ha2_15H : F.mul a0 a0 = F.mul (rNat F 15) (F.mul h h))
    (hW0 : F.mul τ0 (F.add (F.mul (F.add (F.add a0 a0) a2) a0) (F.mul (rNat F 3) (F.mul h h))) =
           F.mul F.s3 (F.mul (F.mul τ1 τ2) (F.add (F.mul a0 a2) (F.mul h h)))) :
    F.mul (rNat F 3) (F.mul (rNat F 5) τ0) = F.neg (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2)) := by
  let u := rSub F a2 a0; let H := F.mul h h
  have hHne : H ≠ F.zero := fun h0 => match rMul_eq_zero F h0 with | Or.inl x => hhne x | Or.inr x => hhne x
  have h25ab : F.mul (rNat F 25) (F.mul a0 a2) = F.neg (F.mul (rNat F 225) H) := by
    have hp : F.mul (rNat F 64) (F.mul (rNat F 25) (F.mul a0 a2)) =
        F.mul (rNat F 25) (F.mul (F.mul (rNat F 8) a0) (F.mul (rNat F 8) a2)) :=
      poly2_eq F a0 a2 (.mul (rNatE 64) (.mul (rNatE 25) (.mul .v0 .v1)))
        (.mul (rNatE 25) (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v1))) rfl
    have h64 : F.mul (rNat F 64) (F.mul (rNat F 25) (F.mul a0 a2)) = F.mul (rNat F 64) (F.neg (F.mul (rNat F 225) H)) := by
      rw [hp, h8a, h8b]
      have hr : F.mul (rNat F 25) (F.mul (F.neg (F.mul (rNat F 5) u)) (F.mul (rNat F 3) u)) =
          F.neg (F.mul (rNat F 15) (F.mul (F.mul (rNat F 5) u) (F.mul (rNat F 5) u))) :=
        poly2_eq F u F.zero (.mul (rNatE 25) (.mul (.neg (.mul (rNatE 5) .v0)) (.mul (rNatE 3) .v0)))
          (.neg (.mul (rNatE 15) (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)))) rfl
      rw [hr, h5usq]
      have hr2 : F.mul (F.mul (rNat F 8) (F.mul F.s15 h)) (F.mul (rNat F 8) (F.mul F.s15 h)) =
          F.mul (rNat F 64) (F.mul (F.mul F.s15 F.s15) H) :=
        poly2_eq F F.s15 h (.mul (.mul (rNatE 8) (.mul .v0 .v1)) (.mul (rNatE 8) (.mul .v0 .v1)))
          (.mul (rNatE 64) (.mul (.mul .v0 .v0) (.mul .v1 .v1))) rfl
      rw [hr2, rS15_sq F]
      exact poly2_eq F H F.zero (.neg (.mul (rNatE 15) (.mul (rNatE 64) (.mul (rNatE 15) .v0))))
        (.mul (rNatE 64) (.neg (.mul (rNatE 225) .v0))) rfl
    exact rMul_left_cancel F (rNat_succ_ne_zero F 63) h64
  have hm125 := congrArg (F.mul (rNat F 125)) hW0
  have hl : F.mul (rNat F 125) (F.mul τ0 (F.add (F.mul (F.add (F.add a0 a0) a2) a0) (F.mul (rNat F 3) H))) =
      F.mul (F.mul (rNat F 5) τ0) (F.add (F.add (F.mul (rNat F 50) (F.mul a0 a0)) (F.mul (rNat F 25) (F.mul a0 a2)))
                                         (F.mul (rNat F 75) H)) :=
    poly5_eq F τ0 a0 a2 H F.zero
      (.mul (rNatE 125) (.mul .v0 (.add (.mul (.add (.add .v1 .v1) .v2) .v1) (.mul (rNatE 3) .v3))))
      (.mul (.mul (rNatE 5) .v0) (.add (.add (.mul (rNatE 50) (.mul .v1 .v1)) (.mul (rNatE 25) (.mul .v1 .v2)))
                                       (.mul (rNatE 75) .v3))) rfl
  have hr : F.mul (rNat F 125) (F.mul F.s3 (F.mul (F.mul τ1 τ2) (F.add (F.mul a0 a2) H))) =
      F.mul (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2)) (F.add (F.mul (rNat F 25) (F.mul a0 a2)) (F.mul (rNat F 25) H)) :=
    poly5_eq F F.s3 τ1 τ2 (F.mul a0 a2) H
      (.mul (rNatE 125) (.mul .v0 (.mul (.mul .v1 .v2) (.add .v3 .v4))))
      (.mul (.mul .v0 (.mul (.mul (rNatE 5) .v1) .v2)) (.add (.mul (rNatE 25) .v3) (.mul (rNatE 25) .v4))) rfl
  rw [hl, hr, ha2_15H, h25ab] at hm125
  have h600 : F.add (F.add (F.mul (rNat F 50) (F.mul (rNat F 15) H)) (F.neg (F.mul (rNat F 225) H))) (F.mul (rNat F 75) H) =
      F.mul (rNat F 200) (F.mul (rNat F 3) H) :=
    poly2_eq F H F.zero (.add (.add (.mul (rNatE 50) (.mul (rNatE 15) .v0)) (.neg (.mul (rNatE 225) .v0))) (.mul (rNatE 75) .v0))
      (.mul (rNatE 200) (.mul (rNatE 3) .v0)) rfl
  have hm200 : F.add (F.neg (F.mul (rNat F 225) H)) (F.mul (rNat F 25) H) = F.neg (F.mul (rNat F 200) H) :=
    poly2_eq F H F.zero (.add (.neg (.mul (rNatE 225) .v0)) (.mul (rNatE 25) .v0)) (.neg (.mul (rNatE 200) .v0)) rfl
  rw [h600, hm200] at hm125
  have h200Hne : F.mul (rNat F 200) H ≠ F.zero := fun h0 =>
    match rMul_eq_zero F h0 with | Or.inl x => rNat_succ_ne_zero F 199 x | Or.inr x => hHne x
  have hfin : F.mul (F.mul (rNat F 200) H) (F.mul (rNat F 3) (F.mul (rNat F 5) τ0)) =
      F.mul (F.mul (rNat F 200) H) (F.neg (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2))) := by
    have hl' : F.mul (F.mul (rNat F 200) H) (F.mul (rNat F 3) (F.mul (rNat F 5) τ0)) =
        F.mul (F.mul (rNat F 5) τ0) (F.mul (rNat F 200) (F.mul (rNat F 3) H)) :=
      poly2_eq F (F.mul (rNat F 5) τ0) H (.mul (.mul (rNatE 200) .v1) (.mul (rNatE 3) .v0))
        (.mul .v0 (.mul (rNatE 200) (.mul (rNatE 3) .v1))) rfl
    have hr' : F.mul (F.mul (rNat F 200) H) (F.neg (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2))) =
        F.mul (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2)) (F.neg (F.mul (rNat F 200) H)) :=
      poly2_eq F (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2)) H
        (.mul (.mul (rNatE 200) .v1) (.neg .v0)) (.mul .v0 (.neg (.mul (rNatE 200) .v1))) rfl
    rw [hl', hr']; exact hm125
  exact rMul_left_cancel F h200Hne hfin

theorem branch1B2_get_t2 {R : Type} (F : OrderedRadField R) {τ0 τ1 τ2 : R}
    (hWH_sgn : F.mul (rNat F 3) (F.mul (rNat F 5) τ0) = F.neg (F.mul F.s3 (F.mul (F.mul (rNat F 5) τ1) τ2)))
    (bA b0 b1 : Bool)
    (h0 : F.mul (rNat F 5) τ0 = (match b0 with | true => F.s15 | false => F.neg F.s15))
    (h1 : F.mul (rNat F 5) τ1 = (match b1 with | true => F.s15 | false => F.neg F.s15)) :
    F.mul (rNat F 5) τ2 = evalRad F (mk1B2Tuple bA b0 b1).t2 := by
  have h3s15 : F.mul (rNat F 3) F.s15 ≠ F.zero := fun hz =>
    match rMul_eq_zero F hz with | Or.inl x => rNat_succ_ne_zero F 2 x | Or.inr x => rS15_ne_zero F x
  have solve_pos : ∀ x : R, F.mul (rNat F 3) F.s15 = F.mul F.s3 (F.mul F.s15 x) → x = F.s3 := fun x hx => by
    have h3 := congrArg (F.mul F.s3) hx
    have hl : F.mul F.s3 (F.mul (rNat F 3) F.s15) = F.mul (F.mul (rNat F 3) F.s15) F.s3 :=
      poly2_eq F F.s3 F.s15 (.mul .v0 (.mul (rNatE 3) .v1)) (.mul (.mul (rNatE 3) .v1) .v0) rfl
    have hr : F.mul F.s3 (F.mul F.s3 (F.mul F.s15 x)) = F.mul (F.mul (rNat F 3) F.s15) x := by
      have hp : F.mul F.s3 (F.mul F.s3 (F.mul F.s15 x)) = F.mul (F.mul F.s3 F.s3) (F.mul F.s15 x) :=
        poly5_eq F F.s3 F.s15 x F.zero F.zero (.mul .v0 (.mul .v0 (.mul .v1 .v2))) (.mul (.mul .v0 .v0) (.mul .v1 .v2)) rfl
      rw [hp, rS3_sq F, ← F.mul_assoc]
    rw [hl, hr] at h3; exact (rMul_left_cancel F h3s15 h3).symm
  have hwh := hWH_sgn; rw [h0, h1] at hwh
  cases b0 <;> cases b1 <;> unfold mk1B2Tuple <;> dsimp only
  · rw [rMul_neg, rNeg_mul, rMul_neg, rNeg_neg] at hwh
    have hn : F.mul (rNat F 3) F.s15 = F.mul F.s3 (F.mul F.s15 (F.neg τ2)) := by
      have h := congrArg F.neg hwh; rw [rNeg_neg, ← rMul_neg, ← rMul_neg] at h; exact h
    have ht : τ2 = F.neg F.s3 := by have h := congrArg F.neg (solve_pos (F.neg τ2) hn); rw [rNeg_neg] at h; exact h
    rw [ht, evalRad_neg, evalRad_scale, evalRad_rS3, rMul_neg]
  · rw [rMul_neg] at hwh
    have hn : F.mul (rNat F 3) F.s15 = F.mul F.s3 (F.mul F.s15 τ2) := by
      have h := congrArg F.neg hwh; rw [rNeg_neg, rNeg_neg] at h; exact h
    rw [solve_pos τ2 hn, evalRad_scale, evalRad_rS3]
  · rw [rNeg_mul, rMul_neg, rNeg_neg] at hwh
    rw [solve_pos τ2 hwh, evalRad_scale, evalRad_rS3]
  · have hn : F.mul (rNat F 3) F.s15 = F.mul F.s3 (F.mul F.s15 (F.neg τ2)) := by
      rw [← rMul_neg, ← rMul_neg] at hwh; exact hwh
    have ht : τ2 = F.neg F.s3 := by have h := congrArg F.neg (solve_pos (F.neg τ2) hn); rw [rNeg_neg] at h; exact h
    rw [ht, evalRad_neg, evalRad_scale, evalRad_rS3, rMul_neg]

/-- Branch 1B-ii (canonical): `τ0, τ1, τ2 ≠ 0`, `a0 = a1` (8 canonical × 3 = 24 roots). -/
theorem solve_1B2_canon {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2)
    (hτ0 : τ0 ≠ F.zero) (hτ2 : τ2 ≠ F.zero) (ha1 : a1 = a0) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt := by
  let a := a0; let b := a2; let H := F.mul h h; let u := rSub F b a
  let ⟨hτ01sq, t, htne, ht2, hEq1, hEq2⟩ := branch1B2_extract_t F S hτ0 hτ2 ha1
  have ⟨hu2, h8a, h8b, h32H⟩ := branch1B2_solve_wL F S ha1 htne ht2 hEq1 hEq2
  have hhne : h ≠ F.zero := fun hh => by
    have h0 : F.mul (rNat F 5) Delta = F.zero := by rw [← h32H, hh, rMul_zero, rMul_zero]
    exact rPos_ne_zero F (F.pos_mul (rNat_pos F 4) S.hDelta) h0
  have hHne : H ≠ F.zero := fun h0 => match rMul_eq_zero F h0 with | Or.inl x => hhne x | Or.inr x => hhne x
  have h5usq : F.mul (F.mul (rNat F 5) u) (F.mul (rNat F 5) u) =
      F.mul (F.mul (rNat F 8) (F.mul F.s15 h)) (F.mul (rNat F 8) (F.mul F.s15 h)) := by
    have hl : F.mul (F.mul (rNat F 5) u) (F.mul (rNat F 5) u) = F.mul (rNat F 30) (F.mul (rNat F 5) Delta) := by
      have hp : F.mul (F.mul (rNat F 5) u) (F.mul (rNat F 5) u) = F.mul (rNat F 25) (F.mul u u) :=
        poly2_eq F u F.zero (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 25) (.mul .v0 .v0)) rfl
      rw [hp, hu2]
      exact poly2_eq F Delta F.zero (.mul (rNatE 25) (.mul (rNatE 6) .v0)) (.mul (rNatE 30) (.mul (rNatE 5) .v0)) rfl
    rw [hl, ← h32H]
    have hr : F.mul (F.mul (rNat F 8) (F.mul F.s15 h)) (F.mul (rNat F 8) (F.mul F.s15 h)) =
        F.mul (rNat F 64) (F.mul (F.mul F.s15 F.s15) H) :=
      poly2_eq F F.s15 h (.mul (.mul (rNatE 8) (.mul .v0 .v1)) (.mul (rNatE 8) (.mul .v0 .v1)))
        (.mul (rNatE 64) (.mul (.mul .v0 .v0) (.mul .v1 .v1))) rfl
    rw [hr, rS15_sq F]
    exact poly2_eq F H F.zero (.mul (rNatE 30) (.mul (rNatE 32) .v0)) (.mul (rNatE 64) (.mul (rNatE 15) .v0)) rfl
  have ha2_15H : F.mul a a = F.mul (rNat F 15) H := by
    have hs := congrArg (fun x => F.mul x x) h8a
    have hl : F.mul (F.mul (rNat F 8) a) (F.mul (rNat F 8) a) = F.mul (rNat F 64) (F.mul a a) :=
      poly2_eq F a F.zero (.mul (.mul (rNatE 8) .v0) (.mul (rNatE 8) .v0)) (.mul (rNatE 64) (.mul .v0 .v0)) rfl
    rw [hl, rNeg_mul_neg, h5usq] at hs
    have hr : F.mul (F.mul (rNat F 8) (F.mul F.s15 h)) (F.mul (rNat F 8) (F.mul F.s15 h)) =
        F.mul (rNat F 64) (F.mul (rNat F 15) H) := by
      have hp : F.mul (F.mul (rNat F 8) (F.mul F.s15 h)) (F.mul (rNat F 8) (F.mul F.s15 h)) =
          F.mul (rNat F 64) (F.mul (F.mul F.s15 F.s15) H) :=
        poly2_eq F F.s15 h (.mul (.mul (rNatE 8) (.mul .v0 .v1)) (.mul (rNatE 8) (.mul .v0 .v1)))
          (.mul (rNatE 64) (.mul (.mul .v0 .v0) (.mul .v1 .v1))) rfl
      rw [hp, rS15_sq F]
    rw [hr] at hs; exact rMul_left_cancel F (rNat_succ_ne_zero F 63) hs
  have h5τ0sq : F.mul (F.mul (rNat F 5) τ0) (F.mul (rNat F 5) τ0) = F.mul F.s15 F.s15 := by
    have hN0 := S.hN0; rw [ha2_15H] at hN0
    have h16 : F.add (F.mul (rNat F 15) H) H = F.mul (rNat F 16) H :=
      poly2_eq F H F.zero (.add (.mul (rNatE 15) .v0) .v0) (.mul (rNatE 16) .v0) rfl
    rw [h16] at hN0
    have hm5 := congrArg (F.mul (rNat F 5)) hN0
    have hl : F.mul (rNat F 5) (F.mul (F.add F.one (F.mul τ0 τ0)) (F.mul (rNat F 16) H)) =
        F.mul (F.mul (rNat F 16) H) (F.add (rNat F 5) (F.mul (rNat F 5) (F.mul τ0 τ0))) :=
      poly5_eq F τ0 H F.zero F.zero F.zero
        (.mul (rNatE 5) (.mul (.add .one (.mul .v0 .v0)) (.mul (rNatE 16) .v1)))
        (.mul (.mul (rNatE 16) .v1) (.add (rNatE 5) (.mul (rNatE 5) (.mul .v0 .v0)))) rfl
    have hr : F.mul (rNat F 5) (F.mul (rNat F 4) Delta) = F.mul (F.mul (rNat F 16) H) (rNat F 8) := by
      have hp : F.mul (rNat F 5) (F.mul (rNat F 4) Delta) = F.mul (rNat F 4) (F.mul (rNat F 5) Delta) :=
        poly2_eq F Delta F.zero (.mul (rNatE 5) (.mul (rNatE 4) .v0)) (.mul (rNatE 4) (.mul (rNatE 5) .v0)) rfl
      rw [hp, ← h32H]
      exact poly2_eq F H F.zero (.mul (rNatE 4) (.mul (rNatE 32) .v0)) (.mul (.mul (rNatE 16) .v0) (rNatE 8)) rfl
    rw [hl, hr] at hm5
    have h16Hne : F.mul (rNat F 16) H ≠ F.zero := fun h0 =>
      match rMul_eq_zero F h0 with | Or.inl x => rNat_succ_ne_zero F 15 x | Or.inr x => hHne x
    have h5t := rMul_left_cancel F h16Hne hm5
    have h8 : rNat F 8 = F.add (rNat F 5) (rNat F 3) := poly2_eq F F.zero F.zero (rNatE 8) (.add (rNatE 5) (rNatE 3)) rfl
    rw [h8] at h5t; have h5sq3 := rAdd_left_cancel F h5t
    rw [rS15_sq F]
    have hl2 : F.mul (F.mul (rNat F 5) τ0) (F.mul (rNat F 5) τ0) = F.mul (rNat F 5) (F.mul (rNat F 5) (F.mul τ0 τ0)) :=
      poly2_eq F τ0 F.zero (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 5) (.mul .v0 .v0))) rfl
    rw [hl2, h5sq3]; exact (rNat_mul F 5 3).symm
  have h5τ1sq : F.mul (F.mul (rNat F 5) τ1) (F.mul (rNat F 5) τ1) = F.mul F.s15 F.s15 := by
    have hl : F.mul (F.mul (rNat F 5) τ1) (F.mul (rNat F 5) τ1) = F.mul (rNat F 25) (F.mul τ1 τ1) :=
      poly2_eq F τ1 F.zero (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 25) (.mul .v0 .v0)) rfl
    have hl0 : F.mul (F.mul (rNat F 5) τ0) (F.mul (rNat F 5) τ0) = F.mul (rNat F 25) (F.mul τ0 τ0) :=
      poly2_eq F τ0 F.zero (.mul (.mul (rNatE 5) .v0) (.mul (rNatE 5) .v0)) (.mul (rNatE 25) (.mul .v0 .v0)) rfl
    rw [hl, hτ01sq, ← hl0]; exact h5τ0sq
  have hWH_sgn := branch1B2_wh_sgn F hhne h8a h8b h5usq ha2_15H (by have h := S.hWH0; rw [ha1] at h; exact h)
  have h8ne : rNat F 8 ≠ F.zero := rNat_succ_ne_zero F 7
  have mkAb : ∀ (X : R), F.mul (rNat F 5) u = F.mul (rNat F 8) X →
      F.mul (rNat F 5) a = F.neg (F.mul (rNat F 5) X) ∧ F.mul (rNat F 5) b = F.mul (rNat F 3) X := fun X h5u => by
    constructor
    · apply rMul_left_cancel F h8ne
      have h1 : F.mul (rNat F 8) (F.mul (rNat F 5) a) = F.mul (rNat F 5) (F.mul (rNat F 8) a) :=
        poly2_eq F a F.zero (.mul (rNatE 8) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 8) .v0)) rfl
      rw [h1, h8a, rMul_neg, h5u]
      exact poly2_eq F X F.zero (.neg (.mul (rNatE 5) (.mul (rNatE 8) .v0))) (.mul (rNatE 8) (.neg (.mul (rNatE 5) .v0))) rfl
    · apply rMul_left_cancel F h8ne
      have h1 : F.mul (rNat F 8) (F.mul (rNat F 5) b) = F.mul (rNat F 5) (F.mul (rNat F 8) b) :=
        poly2_eq F b F.zero (.mul (rNatE 8) (.mul (rNatE 5) .v0)) (.mul (rNatE 5) (.mul (rNatE 8) .v0)) rfl
      have h2 : F.mul (rNat F 5) (F.mul (rNat F 3) u) = F.mul (rNat F 3) (F.mul (rNat F 5) u) :=
        poly2_eq F u F.zero (.mul (rNatE 5) (.mul (rNatE 3) .v0)) (.mul (rNatE 3) (.mul (rNatE 5) .v0)) rfl
      rw [h1, h8b, h2, h5u]
      exact poly2_eq F X F.zero (.mul (rNatE 3) (.mul (rNatE 8) .v0)) (.mul (rNatE 8) (.mul (rNatE 3) .v0)) rfl
  have mkTuple : ∀ (bA b0 b1 : Bool),
      F.mul (rNat F 5) u = (match bA with | true => F.mul (rNat F 8) (F.mul F.s15 h) | false => F.neg (F.mul (rNat F 8) (F.mul F.s15 h))) →
      F.mul (rNat F 5) τ0 = (match b0 with | true => F.s15 | false => F.neg F.s15) →
      F.mul (rNat F 5) τ1 = (match b1 with | true => F.s15 | false => F.neg F.s15) →
      ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt := fun bA b0 b1 hu h0 h1 => by
    have h5a : F.mul (rNat F 5) a = F.mul (evalRad F (mk1B2Tuple bA b0 b1).q0) h := by
      cases bA
      · have hu' : F.mul (rNat F 5) u = F.mul (rNat F 8) (F.neg (F.mul F.s15 h)) := by rw [rMul_neg]; exact hu
        have h5 := (mkAb _ hu').1; rw [rMul_neg, rNeg_neg] at h5
        change F.mul (rNat F 5) a = F.mul (evalRad F (radScale 5 rS15)) h
        rw [evalRad_scale, evalRad_rS15, F.mul_assoc]; exact h5
      · have h5 := (mkAb _ hu).1
        change F.mul (rNat F 5) a = F.mul (evalRad F (radNeg (radScale 5 rS15))) h
        rw [evalRad_neg, evalRad_scale, evalRad_rS15, rNeg_mul, F.mul_assoc]; exact h5
    have h5b : F.mul (rNat F 5) b = F.mul (evalRad F (mk1B2Tuple bA b0 b1).q2) h := by
      cases bA
      · have hu' : F.mul (rNat F 5) u = F.mul (rNat F 8) (F.neg (F.mul F.s15 h)) := by rw [rMul_neg]; exact hu
        have h5 := (mkAb _ hu').2; rw [rMul_neg] at h5
        change F.mul (rNat F 5) b = F.mul (evalRad F (radNeg (radScale 3 rS15))) h
        rw [evalRad_neg, evalRad_scale, evalRad_rS15, rNeg_mul, F.mul_assoc]; exact h5
      · have h5 := (mkAb _ hu).2
        change F.mul (rNat F 5) b = F.mul (evalRad F (radScale 3 rS15)) h
        rw [evalRad_scale, evalRad_rS15, F.mul_assoc]; exact h5
    refine ⟨mk1B2Tuple bA b0 b1, ⟨hhne, h5a, by rw [ha1]; exact h5a, h5b, ?_, ?_, branch1B2_get_t2 F hWH_sgn bA b0 b1 h0 h1⟩, cert_1B2 bA b0 b1⟩
    · cases b0
      · change F.mul (rNat F 5) τ0 = evalRad F (radNeg rS15); rw [evalRad_neg, evalRad_rS15]; exact h0
      · change F.mul (rNat F 5) τ0 = evalRad F rS15; rw [evalRad_rS15]; exact h0
    · cases b1
      · change F.mul (rNat F 5) τ1 = evalRad F (radNeg rS15); rw [evalRad_neg, evalRad_rS15]; exact h1
      · change F.mul (rNat F 5) τ1 = evalRad F rS15; rw [evalRad_rS15]; exact h1
  match rSq_eq_sq F h5usq, rSq_eq_sq F h5τ0sq, rSq_eq_sq F h5τ1sq with
  | Or.inl hu, Or.inl h0, Or.inl h1 => exact mkTuple true true true hu h0 h1
  | Or.inl hu, Or.inl h0, Or.inr h1 => exact mkTuple true true false hu h0 h1
  | Or.inl hu, Or.inr h0, Or.inl h1 => exact mkTuple true false true hu h0 h1
  | Or.inl hu, Or.inr h0, Or.inr h1 => exact mkTuple true false false hu h0 h1
  | Or.inr hu, Or.inl h0, Or.inl h1 => exact mkTuple false true true hu h0 h1
  | Or.inr hu, Or.inl h0, Or.inr h1 => exact mkTuple false true false hu h0 h1
  | Or.inr hu, Or.inr h0, Or.inl h1 => exact mkTuple false false true hu h0 h1
  | Or.inr hu, Or.inr h0, Or.inr h1 => exact mkTuple false false false hu h0 h1

/-! ### Branch 1B-i: All `τ_k ≠ 0` and Pairwise Distinct `a0, a1, a2` (8 Canonical × 6 = 48 Roots) -/

-- v0 = x, v1 = e1, v2 = e3, v3 = H, v4 = Delta
def b1_vs    : RExpr5 := rSubE .v1 .v0
def b1_v3e2  : RExpr5 := rSubE (.mul .v1 .v1) (.mul (rNatE 6) .v4)
def b1_v3p   : RExpr5 := .add (rSubE b1_v3e2 (.mul (rNatE 3) (.mul .v1 .v0))) (.mul (rNatE 3) (.mul .v0 .v0))
def b1_eLHS3 : RExpr5 := .mul (.add (.mul .v0 .v0) .v3)
  (.add (.add (.mul (.mul .v1 .v1) b1_v3p) (.mul (rNatE 9) (.mul .v1 (.mul .v3 b1_vs)))) (.mul (rNatE 27) (.mul .v3 .v3)))
def b1_eRHS3 : RExpr5 := .mul (.mul (rNatE 3) (rSubE (rSubE (.mul (rNatE 4) .v4) (.mul .v0 .v0)) .v3))
  (.add (.add (.mul (.mul .v0 .v0) b1_v3p) (.mul (rNatE 3) (.mul .v0 (.mul .v3 b1_vs)))) (.mul (rNatE 3) (.mul .v3 .v3)))
def b1_eP3   : RExpr5 := rSubE b1_eLHS3 b1_eRHS3
def b1_eC3   : RExpr5 := rSubE (.add (rSubE (.mul (rNatE 3) (.mul .v0 (.mul .v0 .v0))) (.mul (rNatE 3) (.mul .v1 (.mul .v0 .v0)))) (.mul b1_v3e2 .v0)) (.mul (rNatE 3) .v2)
def b1_eQ3   : RExpr5 := .add (rSubE (rSubE (.add (.mul (rNatE 3) (.mul .v0 (.mul .v0 .v0))) (.mul .v0 (.mul .v1 .v1))) (.mul (rNatE 12) (.mul .v0 .v4))) (.mul (rNatE 3) (.mul .v1 .v3))) (.mul (rNatE 3) .v2)
def b1_eR2   : RExpr5 := .add (.add (.add (.mul (rNatE 6) (.mul (.mul .v1 .v1) .v3)) (.mul (rNatE 9) (.mul .v1 .v2))) (.mul (rNatE 27) (.mul .v3 .v3))) (.mul (rNatE 18) (.mul .v3 .v4))
def b1_eR1   : RExpr5 := .mul (.neg (rNatE 18)) (.mul .v4 (.add .v2 (.mul (rNatE 3) (.mul .v1 .v3))))
def b1_eR0   : RExpr5 := rSubE (.add (.add (rSubE (rSubE (.add (.mul (.mul (.mul .v1 .v1) (.mul .v1 .v1)) .v3) (.mul (rNatE 9) (.mul (.mul .v1 .v1) (.mul .v3 .v3)))) (.mul (rNatE 6) (.mul (.mul .v1 .v1) (.mul .v3 .v4)))) (.mul (rNatE 9) (.mul .v1 (.mul .v2 .v3)))) (.mul (rNatE 9) (.mul .v2 .v2))) (.mul (rNatE 36) (.mul .v3 (.mul .v3 .v3)))) (.mul (rNatE 36) (.mul (.mul .v3 .v3) .v4))

theorem b1_id_P3 : p5Ops.eqN (comp5 b1_eP3)
    (comp5 (.add (.mul b1_eQ3 b1_eC3) (.add (.add (.mul b1_eR2 (.mul .v0 .v0)) (.mul b1_eR1 .v0)) b1_eR0))) = 0 := Eq.refl 0

-- 3-var identity (v0 = e1, v1 = H, v2 = Delta):
-- 49 * R0(e1, -3*e1*H, H, D) = H * (E*(7*e1^2 + 828*H - 36*D) + 72*(16*H - D)*(8*H + 3*D))
def b1_e3sub : RExpr5 := .neg (.mul (rNatE 3) (.mul .v0 .v1))
def b1_eR0sub : RExpr5 :=
  rSubE (.add (.add (rSubE (rSubE (.add (.mul (.mul (.mul .v0 .v0) (.mul .v0 .v0)) .v1)
                                        (.mul (rNatE 9) (.mul (.mul .v0 .v0) (.mul .v1 .v1))))
                                 (.mul (rNatE 6) (.mul (.mul .v0 .v0) (.mul .v1 .v2))))
                           (.mul (rNatE 9) (.mul .v0 (.mul b1_e3sub .v1))))
                    (.mul (rNatE 9) (.mul b1_e3sub b1_e3sub)))
              (.mul (rNatE 36) (.mul .v1 (.mul .v1 .v1))))
        (.mul (rNatE 36) (.mul (.mul .v1 .v1) .v2))
def b1_eE : RExpr5 := rSubE (rSubE (.mul (rNatE 7) (.mul .v0 .v0)) (.mul (rNatE 9) .v1)) (.mul (rNatE 6) .v2)
def b1_eR0fac : RExpr5 := .mul .v1 (.add (.mul b1_eE (rSubE (.add (.mul (rNatE 7) (.mul .v0 .v0)) (.mul (rNatE 828) .v1)) (.mul (rNatE 36) .v2)))
  (.mul (rNatE 72) (.mul (rSubE (.mul (rNatE 16) .v1) .v2) (.add (.mul (rNatE 8) .v1) (.mul (rNatE 3) .v2)))))

theorem b1_id_R0 : p5Ops.eqN (comp5 (.mul (rNatE 49) b1_eR0sub)) (comp5 b1_eR0fac) = 0 := Eq.refl 0

theorem quad_three_roots_zero {R : Type} (F : OrderedRadField R) {a0 a1 a2 R2 R1 R0 : R}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hr0 : F.add (F.add (F.mul R2 (F.mul a0 a0)) (F.mul R1 a0)) R0 = F.zero)
    (hr1 : F.add (F.add (F.mul R2 (F.mul a1 a1)) (F.mul R1 a1)) R0 = F.zero)
    (hr2 : F.add (F.add (F.mul R2 (F.mul a2 a2)) (F.mul R1 a2)) R0 = F.zero) :
    R2 = F.zero ∧ R1 = F.zero ∧ R0 = F.zero := by
  have sub_root : ∀ x y : R, x ≠ y →
      F.add (F.add (F.mul R2 (F.mul x x)) (F.mul R1 x)) R0 = F.zero →
      F.add (F.add (F.mul R2 (F.mul y y)) (F.mul R1 y)) R0 = F.zero →
      F.add (F.mul R2 (F.add x y)) R1 = F.zero := fun x y hxy hx hy => by
    have hdiff : F.mul (rSub F x y) (F.add (F.mul R2 (F.add x y)) R1) = F.zero := by
      have h0 : rSub F (F.add (F.add (F.mul R2 (F.mul x x)) (F.mul R1 x)) R0)
                       (F.add (F.add (F.mul R2 (F.mul y y)) (F.mul R1 y)) R0) = F.zero := by
        rw [hx, hy]; unfold rSub; rw [rNeg_zero, F.zero_add]
      rw [← h0]
      exact poly5_eq F x y R2 R1 R0
        (.mul (rSubE .v0 .v1) (.add (.mul .v2 (.add .v0 .v1)) .v3))
        (rSubE (.add (.add (.mul .v2 (.mul .v0 .v0)) (.mul .v3 .v0)) .v4)
               (.add (.add (.mul .v2 (.mul .v1 .v1)) (.mul .v3 .v1)) .v4)) rfl
    exact match rMul_eq_zero F hdiff with
      | Or.inl hs => False.elim (hxy ((rSub_eq_zero_iff F).mp hs))
      | Or.inr hr => hr
  have hl01 := sub_root a0 a1 h01 hr0 hr1
  have hl02 := sub_root a0 a2 h02 hr0 hr2
  have hR2 : R2 = F.zero := by
    have hprod : F.mul R2 (rSub F a1 a2) = F.zero := by
      have h0 : rSub F (F.add (F.mul R2 (F.add a0 a1)) R1) (F.add (F.mul R2 (F.add a0 a2)) R1) = F.zero := by
        rw [hl01, hl02]; unfold rSub; rw [rNeg_zero, F.zero_add]
      rw [← h0]
      exact poly5_eq F a0 a1 a2 R2 R1 (.mul .v3 (rSubE .v1 .v2))
        (rSubE (.add (.mul .v3 (.add .v0 .v1)) .v4) (.add (.mul .v3 (.add .v0 .v2)) .v4)) rfl
    exact match rMul_eq_zero F hprod with
      | Or.inl h => h
      | Or.inr hs => False.elim (h12 ((rSub_eq_zero_iff F).mp hs))
  have hR1 : R1 = F.zero := by rw [hR2, rZero_mul, F.zero_add] at hl01; exact hl01
  have hR0 : R0 = F.zero := by rw [hR2, hR1, rZero_mul, rZero_mul, F.zero_add, F.zero_add] at hr0; exact hr0
  exact ⟨hR2, hR1, hR0⟩

theorem branch1B1_mulW {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2) (hτ1 : τ1 ≠ F.zero) (hτ2 : τ2 ≠ F.zero) :
    let e1 := F.add (F.add a0 a1) a2; let H := F.mul h h
    F.mul (F.add (F.mul e1 a1) (F.mul (rNat F 3) H)) (F.add (F.mul e1 a2) (F.mul (rNat F 3) H)) =
    F.mul (rNat F 3) (F.mul (F.mul τ0 τ0) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H))) := by
  let e1 := F.add (F.add a0 a1) a2; let H := F.mul h h
  have hm : F.mul (F.mul τ1 (F.add (F.mul e1 a1) (F.mul (rNat F 3) H)))
                  (F.mul τ2 (F.add (F.mul e1 a2) (F.mul (rNat F 3) H))) =
            F.mul (F.mul F.s3 (F.mul (F.mul τ2 τ0) (F.add (F.mul a2 a0) H)))
                  (F.mul F.s3 (F.mul (F.mul τ0 τ1) (F.add (F.mul a0 a1) H))) := by rw [S.hWH1, S.hWH2]
  have hl : F.mul (F.mul τ1 (F.add (F.mul e1 a1) (F.mul (rNat F 3) H)))
                  (F.mul τ2 (F.add (F.mul e1 a2) (F.mul (rNat F 3) H))) =
            F.mul (F.mul τ1 τ2) (F.mul (F.add (F.mul e1 a1) (F.mul (rNat F 3) H))
                                       (F.add (F.mul e1 a2) (F.mul (rNat F 3) H))) :=
    poly5_eq F τ1 τ2 (F.add (F.mul e1 a1) (F.mul (rNat F 3) H)) (F.add (F.mul e1 a2) (F.mul (rNat F 3) H)) F.zero
      (.mul (.mul .v0 .v2) (.mul .v1 .v3)) (.mul (.mul .v0 .v1) (.mul .v2 .v3)) rfl
  have hr : F.mul (F.mul F.s3 (F.mul (F.mul τ2 τ0) (F.add (F.mul a2 a0) H)))
                  (F.mul F.s3 (F.mul (F.mul τ0 τ1) (F.add (F.mul a0 a1) H))) =
            F.mul (F.mul τ1 τ2) (F.mul (rNat F 3) (F.mul (F.mul τ0 τ0)
              (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H)))) := by
    have h1 : F.mul (F.mul F.s3 (F.mul (F.mul τ2 τ0) (F.add (F.mul a2 a0) H)))
                    (F.mul F.s3 (F.mul (F.mul τ0 τ1) (F.add (F.mul a0 a1) H))) =
              F.mul (F.mul F.s3 F.s3) (F.mul (F.mul (F.mul τ2 τ0) (F.mul τ0 τ1))
                (F.mul (F.add (F.mul a2 a0) H) (F.add (F.mul a0 a1) H))) :=
      poly5_eq F F.s3 (F.mul τ2 τ0) (F.mul τ0 τ1) (F.add (F.mul a2 a0) H) (F.add (F.mul a0 a1) H)
        (.mul (.mul .v0 (.mul .v1 .v3)) (.mul .v0 (.mul .v2 .v4)))
        (.mul (.mul .v0 .v0) (.mul (.mul .v1 .v2) (.mul .v3 .v4))) rfl
    have h2 : F.mul (F.mul τ2 τ0) (F.mul τ0 τ1) = F.mul (F.mul τ1 τ2) (F.mul τ0 τ0) :=
      poly5_eq F τ0 τ1 τ2 F.zero F.zero (.mul (.mul .v2 .v0) (.mul .v0 .v1)) (.mul (.mul .v1 .v2) (.mul .v0 .v0)) rfl
    rw [h1, h2, rS3_sq F, F.mul_comm a2 a0, F.mul_comm (F.add (F.mul a0 a2) H) (F.add (F.mul a0 a1) H)]
    exact poly5_eq F (F.mul τ1 τ2) (F.mul τ0 τ0) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H)) F.zero F.zero
      (.mul (rNatE 3) (.mul (.mul .v0 .v1) .v2)) (.mul .v0 (.mul (rNatE 3) (.mul .v1 .v2))) rfl
  rw [hl, hr] at hm
  have hτ12ne : F.mul τ1 τ2 ≠ F.zero := fun h0 => match rMul_eq_zero F h0 with | Or.inl x => hτ1 x | Or.inr x => hτ2 x
  exact rMul_left_cancel F hτ12ne hm

/-- In Branch 1B-i, the quadratic remainder `R2*x^2 + R1*x + R0` vanishes at `x = a0`. -/
theorem branch1B1_rem_vanish {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2) (hτ1 : τ1 ≠ F.zero) (hτ2 : τ2 ≠ F.zero) :
    let e1 := F.add (F.add a0 a1) a2
    let e3 := F.mul (F.mul a0 a1) a2
    let H  := F.mul h h
    F.add (F.add (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR2) (F.mul a0 a0))
                 (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR1) a0))
          (evalRExpr5 F a0 e1 e3 H Delta b1_eR0) = F.zero := by
  let e1 := F.add (F.add a0 a1) a2; let e3 := F.mul (F.mul a0 a1) a2; let H := F.mul h h
  have hmulW := branch1B1_mulW F S hτ1 hτ2
  -- Step 2: Multiply by 3*(a0^2 + H) and substitute τ0^2*(a0^2+H) = 4*Delta - a0^2 - H,
  -- a1 + a2 = e1 - a0, and 3*a1*a2 = (e1^2 - 6*Delta) - 3*e1*a0 + 3*a0^2!
  have hτ0sqH : F.mul (F.mul τ0 τ0) (F.add (F.mul a0 a0) H) =
      rSub F (rSub F (F.mul (rNat F 4) Delta) (F.mul a0 a0)) H := by
    have h0 := S.hN0; rw [rRight_distrib, F.one_mul] at h0
    apply (rSub_eq_zero_iff F).mp
    have hs : rSub F (F.add (F.add (F.mul a0 a0) H) (F.mul (F.mul τ0 τ0) (F.add (F.mul a0 a0) H)))
                     (F.mul (rNat F 4) Delta) = F.zero := (rSub_eq_zero_iff F).mpr h0
    rw [← hs]
    exact poly5_eq F (F.mul a0 a0) H (F.mul (F.mul τ0 τ0) (F.add (F.mul a0 a0) H)) (F.mul (rNat F 4) Delta) F.zero
      (rSubE .v2 (rSubE (rSubE .v3 .v0) .v1)) (rSubE (.add (.add .v0 .v1) .v2) .v3) rfl
  have hs_eq : F.add a1 a2 = rSub F e1 a0 :=
    poly5_eq F a0 a1 a2 F.zero F.zero (.add .v1 .v2) (rSubE (.add (.add .v0 .v1) .v2) .v0) rfl
  have h3e2 : F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0)) =
      rSub F (F.mul e1 e1) (F.mul (rNat F 6) Delta) := by
    have hs : rSub F (F.mul e1 e1) (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))) =
        F.mul (rNat F 6) Delta := S.hL01
    apply (rSub_eq_zero_iff F).mp
    have h0 : F.neg (rSub F (rSub F (F.mul e1 e1) (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))))
                            (F.mul (rNat F 6) Delta)) = F.zero := by
      rw [(rSub_eq_zero_iff F).mpr hs, rNeg_zero]
    rw [← h0]
    exact poly5_eq F (F.mul e1 e1) (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0)))
      (F.mul (rNat F 6) Delta) F.zero F.zero
      (rSubE .v1 (rSubE .v0 .v2)) (.neg (rSubE (rSubE .v0 .v1) .v2)) rfl
  have h3p : F.mul (rNat F 3) (F.mul a1 a2) =
      F.add (rSub F (rSub F (F.mul e1 e1) (F.mul (rNat F 6) Delta)) (F.mul (rNat F 3) (F.mul e1 a0)))
            (F.mul (rNat F 3) (F.mul a0 a0)) := by
    rw [← h3e2]
    exact poly5_eq F a0 a1 a2 F.zero F.zero
      (.mul (rNatE 3) (.mul .v1 .v2))
      (.add (rSubE (.mul (rNatE 3) (.add (.add (.mul .v0 .v1) (.mul .v1 .v2)) (.mul .v2 .v0)))
                   (.mul (rNatE 3) (.mul (.add (.add .v0 .v1) .v2) .v0)))
            (.mul (rNatE 3) (.mul .v0 .v0))) rfl
  have hP3 : evalRExpr5 F a0 e1 e3 H Delta b1_eP3 = F.zero := by
    have hm := congrArg (F.mul (F.mul (rNat F 3) (F.add (F.mul a0 a0) H))) hmulW
    have hl : F.mul (F.mul (rNat F 3) (F.add (F.mul a0 a0) H))
                    (F.mul (F.add (F.mul e1 a1) (F.mul (rNat F 3) H)) (F.add (F.mul e1 a2) (F.mul (rNat F 3) H))) =
              evalRExpr5 F a0 e1 e3 H Delta b1_eLHS3 := by
      have hexp : F.mul (F.mul (rNat F 3) (F.add (F.mul a0 a0) H))
                        (F.mul (F.add (F.mul e1 a1) (F.mul (rNat F 3) H)) (F.add (F.mul e1 a2) (F.mul (rNat F 3) H))) =
                  F.mul (F.add (F.mul a0 a0) H)
                        (F.add (F.add (F.mul (F.mul e1 e1) (F.mul (rNat F 3) (F.mul a1 a2)))
                                      (F.mul (rNat F 9) (F.mul e1 (F.mul H (F.add a1 a2)))))
                               (F.mul (rNat F 27) (F.mul H H))) :=
        poly5_eq F (F.add (F.mul a0 a0) H) e1 a1 a2 H
          (.mul (.mul (rNatE 3) .v0) (.mul (.add (.mul .v1 .v2) (.mul (rNatE 3) .v4)) (.add (.mul .v1 .v3) (.mul (rNatE 3) .v4))))
          (.mul .v0 (.add (.add (.mul (.mul .v1 .v1) (.mul (rNatE 3) (.mul .v2 .v3)))
                                (.mul (rNatE 9) (.mul .v1 (.mul .v4 (.add .v2 .v3)))))
                          (.mul (rNatE 27) (.mul .v4 .v4)))) rfl
      rw [hexp, hs_eq, h3p]; rfl
    have hr : F.mul (F.mul (rNat F 3) (F.add (F.mul a0 a0) H))
                    (F.mul (rNat F 3) (F.mul (F.mul τ0 τ0) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H)))) =
              evalRExpr5 F a0 e1 e3 H Delta b1_eRHS3 := by
      have h1 : F.mul (F.mul (rNat F 3) (F.add (F.mul a0 a0) H))
                      (F.mul (rNat F 3) (F.mul (F.mul τ0 τ0) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H)))) =
                F.mul (F.mul (rNat F 3) (F.mul (F.mul τ0 τ0) (F.add (F.mul a0 a0) H)))
                      (F.mul (rNat F 3) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H))) :=
        poly5_eq F (F.add (F.mul a0 a0) H) (F.mul τ0 τ0) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H)) F.zero F.zero
          (.mul (.mul (rNatE 3) .v0) (.mul (rNatE 3) (.mul .v1 .v2)))
          (.mul (.mul (rNatE 3) (.mul .v1 .v0)) (.mul (rNatE 3) .v2)) rfl
      have h2 : F.mul (rNat F 3) (F.mul (F.add (F.mul a0 a1) H) (F.add (F.mul a0 a2) H)) =
          F.add (F.add (F.mul (F.mul a0 a0) (F.mul (rNat F 3) (F.mul a1 a2)))
                       (F.mul (rNat F 3) (F.mul a0 (F.mul H (F.add a1 a2)))))
                (F.mul (rNat F 3) (F.mul H H)) :=
        poly5_eq F a0 a1 a2 H F.zero
          (.mul (rNatE 3) (.mul (.add (.mul .v0 .v1) .v3) (.add (.mul .v0 .v2) .v3)))
          (.add (.add (.mul (.mul .v0 .v0) (.mul (rNatE 3) (.mul .v1 .v2)))
                      (.mul (rNatE 3) (.mul .v0 (.mul .v3 (.add .v1 .v2)))))
                (.mul (rNatE 3) (.mul .v3 .v3))) rfl
      rw [h1, hτ0sqH, h2, hs_eq, h3p]; rfl
    rw [hl, hr] at hm
    exact (rSub_eq_zero_iff F).mpr hm
  have hC3 : evalRExpr5 F a0 e1 e3 H Delta b1_eC3 = F.zero := by
    change rSub F (F.add (rSub F (F.mul (rNat F 3) (F.mul a0 (F.mul a0 a0)))
                                 (F.mul (rNat F 3) (F.mul e1 (F.mul a0 a0))))
                         (F.mul (rSub F (F.mul e1 e1) (F.mul (rNat F 6) Delta)) a0))
                  (F.mul (rNat F 3) e3) = F.zero
    rw [← h3e2]
    exact poly5_eq F a0 a1 a2 F.zero F.zero
      (rSubE (.add (rSubE (.mul (rNatE 3) (.mul .v0 (.mul .v0 .v0)))
                          (.mul (rNatE 3) (.mul (.add (.add .v0 .v1) .v2) (.mul .v0 .v0))))
                   (.mul (.mul (rNatE 3) (.add (.add (.mul .v0 .v1) (.mul .v1 .v2)) (.mul .v2 .v0))) .v0))
             (.mul (rNatE 3) (.mul (.mul .v0 .v1) .v2))) .zero rfl
  have hid := poly5_eq F a0 e1 e3 H Delta b1_eP3
    (.add (.mul b1_eQ3 b1_eC3) (.add (.add (.mul b1_eR2 (.mul .v0 .v0)) (.mul b1_eR1 .v0)) b1_eR0)) b1_id_P3
  rw [hP3] at hid
  change F.zero = F.add (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eQ3) (evalRExpr5 F a0 e1 e3 H Delta b1_eC3))
                        (F.add (F.add (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR2) (F.mul a0 a0))
                                      (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR1) a0))
                               (evalRExpr5 F a0 e1 e3 H Delta b1_eR0)) at hid
  rw [hC3, rMul_zero, F.zero_add] at hid
  exact hid.symm

/-- Solve `R2 = R1 = R0 = 0` in Branch 1B-i for `Delta = 16*h^2`, `e3 = -3*e1*h^2`, `e1 = ±s15*h`. -/
theorem branch1B1_solve_e1_H {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 : R}
    (hDelta : F.Pos Delta)
    (hNZ0 : F.add (F.mul a0 a0) (F.mul h h) ≠ F.zero)
    (hNZ1 : F.add (F.mul a1 a1) (F.mul h h) ≠ F.zero)
    (hNZ2 : F.add (F.mul a2 a2) (F.mul h h) ≠ F.zero)
    (hR2 : evalRExpr5 F a0 (F.add (F.add a0 a1) a2) (F.mul (F.mul a0 a1) a2) (F.mul h h) Delta b1_eR2 = F.zero)
    (hR1 : evalRExpr5 F a0 (F.add (F.add a0 a1) a2) (F.mul (F.mul a0 a1) a2) (F.mul h h) Delta b1_eR1 = F.zero)
    (hR0 : evalRExpr5 F a0 (F.add (F.add a0 a1) a2) (F.mul (F.mul a0 a1) a2) (F.mul h h) Delta b1_eR0 = F.zero) :
    let e1 := F.add (F.add a0 a1) a2
    let e3 := F.mul (F.mul a0 a1) a2
    let H  := F.mul h h
    h ≠ F.zero ∧ Delta = F.mul (rNat F 16) H ∧ e3 = F.neg (F.mul (rNat F 3) (F.mul e1 H)) ∧
    (e1 = F.mul F.s15 h ∨ e1 = F.neg (F.mul F.s15 h)) := by
  let e1 := F.add (F.add a0 a1) a2
  let e3 := F.mul (F.mul a0 a1) a2
  let H  := F.mul h h
  have hDne : Delta ≠ F.zero := rPos_ne_zero F hDelta
  have he3_add : F.add e3 (F.mul (rNat F 3) (F.mul e1 H)) = F.zero := by
    change F.mul (F.neg (rNat F 18)) (F.mul Delta (F.add e3 (F.mul (rNat F 3) (F.mul e1 H)))) = F.zero at hR1
    exact match rMul_eq_zero F hR1 with
      | Or.inl h18 => False.elim (rNat_succ_ne_zero F 17 (by rw [← rNeg_neg F (rNat F 18), h18, rNeg_zero]))
      | Or.inr r => match rMul_eq_zero F r with | Or.inl hd => False.elim (hDne hd) | Or.inr h => h
  have he3 : e3 = F.neg (F.mul (rNat F 3) (F.mul e1 H)) := rNeg_unique F ((F.add_comm _ _).trans he3_add)
  have hhne : h ≠ F.zero := fun hh => by
    have hH0 : H = F.zero := by unfold H; rw [hh, rMul_zero]
    have he30 : e3 = F.zero := by rw [he3, hH0, rMul_zero, rMul_zero, rNeg_zero]
    match rMul_eq_zero F he30 with
    | Or.inl h01 => match rMul_eq_zero F h01 with
      | Or.inl ha0 => exact hNZ0 (by rw [ha0, hh, rMul_zero, F.zero_add])
      | Or.inr ha1 => exact hNZ1 (by rw [ha1, hh, rMul_zero, F.zero_add])
    | Or.inr ha2 => exact hNZ2 (by rw [ha2, hh, rMul_zero, F.zero_add])
  have hHne : H ≠ F.zero := fun h0 => match rMul_eq_zero F h0 with | Or.inl x => hhne x | Or.inr x => hhne x
  -- Plug e3 = -3*e1*H into R2 = 0 => -3*H*(7*e1^2 - 9*H - 6*Delta) = 0 => E = 0!
  have hE0 : rSub F (rSub F (F.mul (rNat F 7) (F.mul e1 e1)) (F.mul (rNat F 9) H)) (F.mul (rNat F 6) Delta) = F.zero := by
    have h3H : F.mul (F.neg (rNat F 3)) (F.mul H (rSub F (rSub F (F.mul (rNat F 7) (F.mul e1 e1)) (F.mul (rNat F 9) H)) (F.mul (rNat F 6) Delta))) = F.zero := by
      change F.add (F.add (F.add (F.mul (rNat F 6) (F.mul (F.mul e1 e1) H)) (F.mul (rNat F 9) (F.mul e1 e3)))
                          (F.mul (rNat F 27) (F.mul H H))) (F.mul (rNat F 18) (F.mul H Delta)) = F.zero at hR2
      rw [he3] at hR2; rw [← hR2]
      exact poly5_eq F e1 H Delta F.zero F.zero
        (.mul (.neg (rNatE 3)) (.mul .v1 (rSubE (rSubE (.mul (rNatE 7) (.mul .v0 .v0)) (.mul (rNatE 9) .v1)) (.mul (rNatE 6) .v2))))
        (.add (.add (.add (.mul (rNatE 6) (.mul (.mul .v0 .v0) .v1))
                          (.mul (rNatE 9) (.mul .v0 (.neg (.mul (rNatE 3) (.mul .v0 .v1))))))
                    (.mul (rNatE 27) (.mul .v1 .v1)))
              (.mul (rNatE 18) (.mul .v1 .v2))) rfl
    exact match rMul_eq_zero F h3H with
      | Or.inl h3 => False.elim (rNat_succ_ne_zero F 2 (by rw [← rNeg_neg F (rNat F 3), h3, rNeg_zero]))
      | Or.inr r => match rMul_eq_zero F r with | Or.inl hH => False.elim (hHne hH) | Or.inr h => h
  -- Plug e3 = -3*e1*H and E = 0 into 49*R0 = H*(E*(...) + 72*(16*H - Delta)*(8*H + 3*Delta)) = 0!
  have hD16 : Delta = F.mul (rNat F 16) H := by
    have h49 : evalRExpr5 F e1 H Delta F.zero F.zero (.mul (rNatE 49) b1_eR0sub) = F.zero := by
      have h0 : evalRExpr5 F e1 H Delta F.zero F.zero b1_eR0sub = F.zero := by
        have hr : evalRExpr5 F a0 e1 e3 H Delta b1_eR0 = F.zero := hR0
        change rSub F (F.add (F.add (rSub F (rSub F (F.add (F.mul (F.mul (F.mul e1 e1) (F.mul e1 e1)) H)
                                                          (F.mul (rNat F 9) (F.mul (F.mul e1 e1) (F.mul H H))))
                                                   (F.mul (rNat F 6) (F.mul (F.mul e1 e1) (F.mul H Delta))))
                                            (F.mul (rNat F 9) (F.mul e1 (F.mul e3 H))))
                                    (F.mul (rNat F 9) (F.mul e3 e3)))
                             (F.mul (rNat F 36) (F.mul H (F.mul H H))))
                      (F.mul (rNat F 36) (F.mul (F.mul H H) Delta)) = F.zero at hr
        rw [he3] at hr; exact hr
      change F.mul (rNat F 49) (evalRExpr5 F e1 H Delta F.zero F.zero b1_eR0sub) = F.zero
      rw [h0, rMul_zero]
    rw [poly5_eq F e1 H Delta F.zero F.zero (.mul (rNatE 49) b1_eR0sub) b1_eR0fac b1_id_R0] at h49
    change F.mul H (F.add (F.mul (rSub F (rSub F (F.mul (rNat F 7) (F.mul e1 e1)) (F.mul (rNat F 9) H)) (F.mul (rNat F 6) Delta)) _)
                          (F.mul (rNat F 72) (F.mul (rSub F (F.mul (rNat F 16) H) Delta)
                                                    (F.add (F.mul (rNat F 8) H) (F.mul (rNat F 3) Delta))))) = F.zero at h49
    rw [hE0, rZero_mul, F.zero_add] at h49
    have hpos : F.Pos (F.add (F.mul (rNat F 8) H) (F.mul (rNat F 3) Delta)) :=
      F.pos_add (F.pos_mul (rNat_pos F 7) (F.pos_sq hhne)) (F.pos_mul (rNat_pos F 2) hDelta)
    have h16 : rSub F (F.mul (rNat F 16) H) Delta = F.zero :=
      match rMul_eq_zero F h49 with
      | Or.inl hH => False.elim (hHne hH)
      | Or.inr r1 => match rMul_eq_zero F r1 with
        | Or.inl h72 => False.elim (rNat_succ_ne_zero F 71 h72)
        | Or.inr r2 => match rMul_eq_zero F r2 with
          | Or.inl h => h
          | Or.inr hp => False.elim (rPos_ne_zero F hpos hp)
    exact ((rSub_eq_zero_iff F).mp h16).symm
  -- Plug Delta = 16*H into 7*e1^2 - 9*H - 6*Delta = 0 => e1^2 = 15*H = (s15*h)^2!
  have he1sq : F.mul e1 e1 = F.mul (F.mul F.s15 h) (F.mul F.s15 h) := by
    rw [hD16] at hE0
    have h7 : F.mul (rNat F 7) (F.mul e1 e1) = F.mul (rNat F 7) (F.mul (rNat F 15) H) := by
      apply (rSub_eq_zero_iff F).mp; rw [← hE0]
      exact poly2_eq F (F.mul e1 e1) H
        (rSubE (.mul (rNatE 7) .v0) (.mul (rNatE 7) (.mul (rNatE 15) .v1)))
        (rSubE (rSubE (.mul (rNatE 7) .v0) (.mul (rNatE 9) .v1)) (.mul (rNatE 6) (.mul (rNatE 16) .v1))) rfl
    have he15 := rMul_left_cancel F (rNat_succ_ne_zero F 6) h7
    rw [he15]
    have hp : F.mul (F.mul F.s15 h) (F.mul F.s15 h) = F.mul (F.mul F.s15 F.s15) H :=
      poly2_eq F F.s15 h (.mul (.mul .v0 .v1) (.mul .v0 .v1)) (.mul (.mul .v0 .v0) (.mul .v1 .v1)) rfl
    rw [hp, rS15_sq F]
  exact ⟨hhne, hD16, he3, rSq_eq_sq F he1sq⟩

def pickSgn {R : Type} (F : OrderedRadField R) (b : Bool) (x : R) : R :=
  match b with | true => x | false => F.neg x

def xorBool (b0 b1 : Bool) : Bool :=
  match b0 with | true => (match b1 with | true => false | false => true) | false => b1

theorem pickSgn_s15_sq {R : Type} (F : OrderedRadField R) (bE : Bool) (h : R) :
    F.mul (pickSgn F bE (F.mul F.s15 h)) (pickSgn F bE (F.mul F.s15 h)) = F.mul (rNat F 15) (F.mul h h) := by
  have hsq : F.mul (pickSgn F bE (F.mul F.s15 h)) (pickSgn F bE (F.mul F.s15 h)) =
      F.mul (F.mul F.s15 h) (F.mul F.s15 h) := by cases bE; exact rNeg_mul_neg F _ _; rfl
  rw [hsq]
  have hp : F.mul (F.mul F.s15 h) (F.mul F.s15 h) = F.mul (F.mul F.s15 F.s15) (F.mul h h) :=
    poly2_eq F F.s15 h (.mul (.mul .v0 .v1) (.mul .v0 .v1)) (.mul (.mul .v0 .v0) (.mul .v1 .v1)) rfl
  rw [hp, rS15_sq F]

theorem branch1B1_tau_sqs {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2)
    (bE : Bool) (hhne : h ≠ F.zero) (hD16 : Delta = F.mul (rNat F 16) (F.mul h h))
    (ha0 : a0 = F.neg (pickSgn F bE (F.mul F.s15 h)))
    (ha1 : a1 = F.add (pickSgn F bE (F.mul F.s15 h)) (F.mul (rNat F 2) (F.mul F.s3 h)))
    (ha2 : a2 = rSub F (pickSgn F bE (F.mul F.s15 h)) (F.mul (rNat F 2) (F.mul F.s3 h))) :
    let H := F.mul h h
    F.mul a1 a2 = F.mul (rNat F 3) H ∧
    F.mul τ0 τ0 = F.mul F.s3 F.s3 ∧
    F.mul (F.mul h τ1) (F.mul h τ1) = F.mul a2 a2 ∧
    F.neg (F.mul (rNat F 3) (F.mul τ0 H)) = F.mul F.s3 (F.mul (F.mul h τ1) (F.mul h τ2)) := by
  let H := F.mul h h; let e1v := pickSgn F bE (F.mul F.s15 h)
  have hHne : H ≠ F.zero := fun h0 => match rMul_eq_zero F h0 with | Or.inl x => hhne x | Or.inr x => hhne x
  have he1sq := pickSgn_s15_sq F bE h
  have he1sum : F.add (F.add a0 a1) a2 = e1v := by
    rw [ha0, ha1, ha2]
    exact poly2_eq F e1v (F.mul (rNat F 2) (F.mul F.s3 h))
      (.add (.add (.neg .v0) (.add .v0 .v1)) (rSubE .v0 .v1)) .v0 rfl
  have hτ0sq : F.mul τ0 τ0 = F.mul F.s3 F.s3 := by
    have ha0H : F.add (F.mul a0 a0) H = Delta := by
      rw [ha0, rNeg_mul_neg, he1sq, hD16]
      exact poly2_eq F H F.zero (.add (.mul (rNatE 15) .v0) .v0) (.mul (rNatE 16) .v0) rfl
    have hN0 := S.hN0; rw [ha0H] at hN0
    have h1t := rMul_right_cancel F (rPos_ne_zero F S.hDelta) hN0
    rw [rS3_sq F]
    have h4 : rNat F 4 = F.add F.one (rNat F 3) := poly2_eq F F.zero F.zero (rNatE 4) (.add .one (rNatE 3)) rfl
    rw [h4] at h1t; exact rAdd_left_cancel F h1t
  have hprod12 : F.mul (F.add (F.mul a1 a1) H) (F.add (F.mul a2 a2) H) = F.mul (F.mul (rNat F 4) Delta) H := by
    have hp1 : F.add (F.mul a1 a1) H = F.add (F.mul (rNat F 28) H) (F.mul (rNat F 4) (F.mul e1v (F.mul F.s3 h))) := by
      rw [ha1]
      have hx : F.add (F.mul (F.add e1v (F.mul (rNat F 2) (F.mul F.s3 h)))
                             (F.add e1v (F.mul (rNat F 2) (F.mul F.s3 h)))) H =
                F.add (F.add (F.add (F.mul e1v e1v) (F.mul (rNat F 4) (F.mul (F.mul F.s3 F.s3) H))) H)
                      (F.mul (rNat F 4) (F.mul e1v (F.mul F.s3 h))) :=
        poly5_eq F e1v F.s3 h F.zero F.zero
          (.add (.mul (.add .v0 (.mul (rNatE 2) (.mul .v1 .v2))) (.add .v0 (.mul (rNatE 2) (.mul .v1 .v2)))) (.mul .v2 .v2))
          (.add (.add (.add (.mul .v0 .v0) (.mul (rNatE 4) (.mul (.mul .v1 .v1) (.mul .v2 .v2)))) (.mul .v2 .v2))
                (.mul (rNatE 4) (.mul .v0 (.mul .v1 .v2)))) rfl
      rw [hx, he1sq, rS3_sq F]; apply congrArg (fun x => F.add x _)
      exact poly2_eq F H F.zero (.add (.add (.mul (rNatE 15) .v0) (.mul (rNatE 4) (.mul (rNatE 3) .v0))) .v0) (.mul (rNatE 28) .v0) rfl
    have hp2 : F.add (F.mul a2 a2) H = rSub F (F.mul (rNat F 28) H) (F.mul (rNat F 4) (F.mul e1v (F.mul F.s3 h))) := by
      rw [ha2]
      have hx : F.add (F.mul (rSub F e1v (F.mul (rNat F 2) (F.mul F.s3 h)))
                             (rSub F e1v (F.mul (rNat F 2) (F.mul F.s3 h)))) H =
                rSub F (F.add (F.add (F.mul e1v e1v) (F.mul (rNat F 4) (F.mul (F.mul F.s3 F.s3) H))) H)
                       (F.mul (rNat F 4) (F.mul e1v (F.mul F.s3 h))) :=
        poly5_eq F e1v F.s3 h F.zero F.zero
          (.add (.mul (rSubE .v0 (.mul (rNatE 2) (.mul .v1 .v2))) (rSubE .v0 (.mul (rNatE 2) (.mul .v1 .v2)))) (.mul .v2 .v2))
          (rSubE (.add (.add (.mul .v0 .v0) (.mul (rNatE 4) (.mul (.mul .v1 .v1) (.mul .v2 .v2)))) (.mul .v2 .v2))
                 (.mul (rNatE 4) (.mul .v0 (.mul .v1 .v2)))) rfl
      rw [hx, he1sq, rS3_sq F]; apply congrArg (fun x => rSub F x _)
      exact poly2_eq F H F.zero (.add (.add (.mul (rNatE 15) .v0) (.mul (rNatE 4) (.mul (rNatE 3) .v0))) .v0) (.mul (rNatE 28) .v0) rfl
    rw [hp1, hp2, hD16]
    have hdiff : F.mul (F.add (F.mul (rNat F 28) H) (F.mul (rNat F 4) (F.mul e1v (F.mul F.s3 h))))
                       (rSub F (F.mul (rNat F 28) H) (F.mul (rNat F 4) (F.mul e1v (F.mul F.s3 h)))) =
                 rSub F (F.mul (rNat F 784) (F.mul H H))
                        (F.mul (rNat F 16) (F.mul (F.mul e1v e1v) (F.mul (F.mul F.s3 F.s3) H))) :=
      poly5_eq F H e1v F.s3 h F.zero
        (.mul (.add (.mul (rNatE 28) .v0) (.mul (rNatE 4) (.mul .v1 (.mul .v2 .v3))))
              (rSubE (.mul (rNatE 28) .v0) (.mul (rNatE 4) (.mul .v1 (.mul .v2 .v3)))))
        (rSubE (.mul (rNatE 784) (.mul .v0 .v0))
               (.mul (rNatE 16) (.mul (.mul .v1 .v1) (.mul (.mul .v2 .v2) (.mul .v3 .v3))))) rfl
    rw [hdiff, he1sq, rS3_sq F]
    exact poly2_eq F H F.zero
      (rSubE (.mul (rNatE 784) (.mul .v0 .v0)) (.mul (rNatE 16) (.mul (.mul (rNatE 15) .v0) (.mul (rNatE 3) .v0))))
      (.mul (.mul (rNatE 4) (.mul (rNatE 16) .v0)) .v0) rfl
  have hτ1sq : F.mul (F.mul h τ1) (F.mul h τ1) = F.mul a2 a2 := by
    have hN1 := congrArg (fun x => F.mul x H) S.hN1
    have hl : F.mul (F.mul (F.add F.one (F.mul τ1 τ1)) (F.add (F.mul a1 a1) H)) H =
        F.mul (F.add (F.mul a1 a1) H) (F.add (F.mul (F.mul h τ1) (F.mul h τ1)) H) :=
      poly5_eq F h τ1 (F.add (F.mul a1 a1) H) F.zero F.zero
        (.mul (.mul (.add .one (.mul .v1 .v1)) .v2) (.mul .v0 .v0))
        (.mul .v2 (.add (.mul (.mul .v0 .v1) (.mul .v0 .v1)) (.mul .v0 .v0))) rfl
    rw [hl, ← hprod12] at hN1; exact rAdd_right_cancel F (rMul_left_cancel F S.hNZ1 hN1)
  have ha1a2 : F.mul a1 a2 = F.mul (rNat F 3) H := by
    rw [ha1, ha2]
    have hx : F.mul (F.add e1v (F.mul (rNat F 2) (F.mul F.s3 h))) (rSub F e1v (F.mul (rNat F 2) (F.mul F.s3 h))) =
        rSub F (F.mul e1v e1v) (F.mul (rNat F 4) (F.mul (F.mul F.s3 F.s3) H)) :=
      poly5_eq F e1v F.s3 h F.zero F.zero
        (.mul (.add .v0 (.mul (rNatE 2) (.mul .v1 .v2))) (rSubE .v0 (.mul (rNatE 2) (.mul .v1 .v2))))
        (rSubE (.mul .v0 .v0) (.mul (rNatE 4) (.mul (.mul .v1 .v1) (.mul .v2 .v2)))) rfl
    rw [hx, he1sq, rS3_sq F]
    exact poly2_eq F H F.zero (rSubE (.mul (rNatE 15) .v0) (.mul (rNatE 4) (.mul (rNatE 3) .v0))) (.mul (rNatE 3) .v0) rfl
  have hWH_rel : F.neg (F.mul (rNat F 3) (F.mul τ0 H)) = F.mul F.s3 (F.mul (F.mul h τ1) (F.mul h τ2)) := by
    have hW0 := congrArg (F.mul H) S.hWH0
    have hl : F.mul H (F.mul τ0 (F.add (F.mul (F.add (F.add a0 a1) a2) a0) (F.mul (rNat F 3) H))) =
        F.mul (F.mul (rNat F 4) H) (F.neg (F.mul (rNat F 3) (F.mul τ0 H))) := by
      rw [he1sum, ha0, rMul_neg, he1sq]
      exact poly2_eq F H τ0
        (.mul .v0 (.mul .v1 (.add (.neg (.mul (rNatE 15) .v0)) (.mul (rNatE 3) .v0))))
        (.mul (.mul (rNatE 4) .v0) (.neg (.mul (rNatE 3) (.mul .v1 .v0)))) rfl
    have hr : F.mul H (F.mul F.s3 (F.mul (F.mul τ1 τ2) (F.add (F.mul a1 a2) H))) =
        F.mul (F.mul (rNat F 4) H) (F.mul F.s3 (F.mul (F.mul h τ1) (F.mul h τ2))) := by
      rw [ha1a2]
      exact poly5_eq F h τ1 τ2 F.s3 F.zero
        (.mul (.mul .v0 .v0) (.mul .v3 (.mul (.mul .v1 .v2) (.add (.mul (rNatE 3) (.mul .v0 .v0)) (.mul .v0 .v0)))))
        (.mul (.mul (rNatE 4) (.mul .v0 .v0)) (.mul .v3 (.mul (.mul .v0 .v1) (.mul .v0 .v2)))) rfl
    rw [hl, hr] at hW0
    have h4Hne : F.mul (rNat F 4) H ≠ F.zero := fun h0 =>
      match rMul_eq_zero F h0 with | Or.inl x => rNat_succ_ne_zero F 3 x | Or.inr x => hHne x
    exact rMul_left_cancel F h4Hne hW0
  exact ⟨ha1a2, hτ0sq, hτ1sq, hWH_rel⟩

theorem branch1B1_tau2_sgn {R : Type} (F : OrderedRadField R) {h a1 a2 τ0 τ1 τ2 : R}
    (hhne : h ≠ F.zero) (ha1a2 : F.mul a1 a2 = F.mul (rNat F 3) (F.mul h h))
    (hWH_rel : F.neg (F.mul (rNat F 3) (F.mul τ0 (F.mul h h))) = F.mul F.s3 (F.mul (F.mul h τ1) (F.mul h τ2)))
    (b0 b1 : Bool) (ht0 : τ0 = pickSgn F b0 F.s3) (ht1 : F.mul h τ1 = pickSgn F b1 a2) :
    F.mul h τ2 = pickSgn F (xorBool b0 b1) a1 := by
  let H := F.mul h h
  have ha2ne : a2 ≠ F.zero := fun h2 => by
    rw [h2, rMul_zero] at ha1a2
    exact rPos_ne_zero F (F.pos_mul (rNat_pos F 2) (F.pos_sq hhne)) ha1a2.symm
  have hwh := hWH_rel; rw [ht0, ht1] at hwh
  have h3H : F.mul (rNat F 3) H = F.mul a2 a1 := ha1a2.symm.trans (F.mul_comm a1 a2)
  have cancel_s3a2 : ∀ X Y : R, F.mul F.s3 (F.mul a2 X) = F.mul F.s3 (F.mul a2 Y) → X = Y := fun X Y he =>
    rMul_left_cancel F ha2ne (rMul_left_cancel F (rS3_ne_zero F) he)
  have hcomm3 : F.mul (rNat F 3) (F.mul F.s3 H) = F.mul F.s3 (F.mul (rNat F 3) H) :=
    poly2_eq F F.s3 H (.mul (rNatE 3) (.mul .v0 .v1)) (.mul .v0 (.mul (rNatE 3) .v1)) rfl
  cases b0 <;> cases b1 <;> unfold pickSgn at hwh ⊢ <;> unfold xorBool <;> dsimp only at hwh ⊢
  · apply cancel_s3a2
    rw [rNeg_mul, rMul_neg, rNeg_neg, rNeg_mul, rMul_neg] at hwh
    have h1 : F.mul F.s3 (F.mul a2 (F.neg a1)) = F.neg (F.mul (rNat F 3) (F.mul F.s3 H)) := by
      rw [rMul_neg, rMul_neg, ← h3H, hcomm3]
    have hneg := congrArg F.neg hwh; rw [rNeg_neg] at hneg; rw [h1, hneg]
  · apply cancel_s3a2; rw [rNeg_mul, rMul_neg, rNeg_neg] at hwh; rw [← h3H, ← hcomm3, hwh]
  · apply cancel_s3a2; rw [rNeg_mul, rMul_neg] at hwh
    have hneg := congrArg F.neg hwh; rw [rNeg_neg, rNeg_neg] at hneg; rw [← h3H, ← hcomm3, hneg]
  · apply cancel_s3a2
    have h1 : F.mul F.s3 (F.mul a2 (F.neg a1)) = F.neg (F.mul (rNat F 3) (F.mul F.s3 H)) := by
      rw [rMul_neg, rMul_neg, ← h3H, hcomm3]
    rw [h1, hwh]

/-- Branch 1B-i canonical root order `(a0, a1, a2) = (-e1, e1 + 2*s3*h, e1 - 2*s3*h)`. -/
theorem branch1B1_canon_tau {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2)
    (bE : Bool) (hhne : h ≠ F.zero) (hD16 : Delta = F.mul (rNat F 16) (F.mul h h))
    (ha0 : a0 = F.neg (pickSgn F bE (F.mul F.s15 h)))
    (ha1 : a1 = F.add (pickSgn F bE (F.mul F.s15 h)) (F.mul (rNat F 2) (F.mul F.s3 h)))
    (ha2 : a2 = rSub F (pickSgn F bE (F.mul F.s15 h)) (F.mul (rNat F 2) (F.mul F.s3 h))) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt := by
  have ⟨ha1a2, hτ0sq, hτ1sq, hWH_rel⟩ := branch1B1_tau_sqs F S bE hhne hD16 ha0 ha1 ha2
  let e1v := pickSgn F bE (F.mul F.s15 h)
  let e1R := match bE with | true => radScale 5 rS15 | false => radNeg (radScale 5 rS15)
  have h5e1 : F.mul (rNat F 5) e1v = F.mul (evalRad F e1R) h := by
    cases bE
    · change F.mul (rNat F 5) (F.neg (F.mul F.s15 h)) = F.mul (evalRad F (radNeg (radScale 5 rS15))) h
      rw [evalRad_neg, evalRad_scale, evalRad_rS15, rMul_neg, rNeg_mul, F.mul_assoc]
    · change F.mul (rNat F 5) (F.mul F.s15 h) = F.mul (evalRad F (radScale 5 rS15)) h
      rw [evalRad_scale, evalRad_rS15, F.mul_assoc]
  have h5a0 : F.mul (rNat F 5) a0 = F.mul (evalRad F (radNeg e1R)) h := by
    rw [ha0, rMul_neg, evalRad_neg, rNeg_mul, h5e1]
  have h5a1 : F.mul (rNat F 5) a1 = F.mul (evalRad F (radAdd e1R (radScale 10 rS3))) h := by
    rw [ha1, F.left_distrib, h5e1, evalRad_add, evalRad_scale, evalRad_rS3, rRight_distrib]
    apply congrArg (F.add _)
    exact poly2_eq F F.s3 h (.mul (rNatE 5) (.mul (rNatE 2) (.mul .v0 .v1))) (.mul (.mul (rNatE 10) .v0) .v1) rfl
  have h5a2 : F.mul (rNat F 5) a2 = F.mul (evalRad F (radSub e1R (radScale 10 rS3))) h := by
    rw [ha2]; unfold rSub radSub
    rw [F.left_distrib, rMul_neg, h5e1, evalRad_add, evalRad_neg, evalRad_scale, evalRad_rS3, rRight_distrib, rNeg_mul]
    apply congrArg (F.add _)
    exact congrArg F.neg (poly2_eq F F.s3 h (.mul (rNatE 5) (.mul (rNatE 2) (.mul .v0 .v1))) (.mul (.mul (rNatE 10) .v0) .v1) rfl)
  have mkB1 : ∀ (b0 b1 : Bool), τ0 = pickSgn F b0 F.s3 → F.mul h τ1 = pickSgn F b1 a2 →
      ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt := fun b0 b1 ht0 ht1 => by
    have ht2 := branch1B1_tau2_sgn F hhne ha1a2 hWH_rel b0 b1 ht0 ht1
    refine ⟨mk1B1Tuple bE b0 b1, ⟨hhne, h5a0, h5a1, h5a2, ?_, ?_, ?_⟩, cert_1B1 bE b0 b1⟩
    · rw [ht0]; cases b0
      · change F.mul (rNat F 5) (F.neg F.s3) = evalRad F (radNeg (radScale 5 rS3))
        rw [evalRad_neg, evalRad_scale, evalRad_rS3, rMul_neg]
      · change F.mul (rNat F 5) F.s3 = evalRad F (radScale 5 rS3)
        rw [evalRad_scale, evalRad_rS3]
    · apply rMul_right_cancel F hhne
      have hl : F.mul (F.mul (rNat F 5) τ1) h = F.mul (rNat F 5) (F.mul h τ1) :=
        poly2_eq F τ1 h (.mul (.mul (rNatE 5) .v0) .v1) (.mul (rNatE 5) (.mul .v1 .v0)) rfl
      rw [hl, ht1]; cases b1
      · change F.mul (rNat F 5) (F.neg a2) = F.mul (evalRad F (radNeg (radSub e1R (radScale 10 rS3)))) h
        rw [rMul_neg, evalRad_neg, rNeg_mul, h5a2]
      · exact h5a2
    · apply rMul_right_cancel F hhne
      have hl : F.mul (F.mul (rNat F 5) τ2) h = F.mul (rNat F 5) (F.mul h τ2) :=
        poly2_eq F τ2 h (.mul (.mul (rNatE 5) .v0) .v1) (.mul (rNatE 5) (.mul .v1 .v0)) rfl
      rw [hl, ht2]; cases b0 <;> cases b1
      · change F.mul (rNat F 5) (F.neg a1) = F.mul (evalRad F (radNeg (radAdd e1R (radScale 10 rS3)))) h
        rw [rMul_neg, evalRad_neg, rNeg_mul, h5a1]
      · exact h5a1
      · exact h5a1
      · change F.mul (rNat F 5) (F.neg a1) = F.mul (evalRad F (radNeg (radAdd e1R (radScale 10 rS3)))) h
        rw [rMul_neg, evalRad_neg, rNeg_mul, h5a1]
  match rSq_eq_sq F hτ0sq, rSq_eq_sq F hτ1sq with
  | Or.inl h0, Or.inl h1 => exact mkB1 true true h0 h1
  | Or.inl h0, Or.inr h1 => exact mkB1 true false h0 h1
  | Or.inr h0, Or.inl h1 => exact mkB1 false true h0 h1
  | Or.inr h0, Or.inr h1 => exact mkB1 false false h0 h1

theorem branch1B1_root_mem {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 : R}
    (bE : Bool) (hD16 : Delta = F.mul (rNat F 16) (F.mul h h))
    (hL01 : rSub F (F.mul (F.add (F.add a0 a1) a2) (F.add (F.add a0 a1) a2))
                   (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))) = F.mul (rNat F 6) Delta)
    (he3_eq : F.mul (F.mul a0 a1) a2 = F.neg (F.mul (rNat F 3) (F.mul (F.add (F.add a0 a1) a2) (F.mul h h))))
    (he1b : F.add (F.add a0 a1) a2 = pickSgn F bE (F.mul F.s15 h)) (x : R)
    (hx : F.mul (rNat F 3) (F.mul (rSub F x a0) (F.mul (rSub F x a1) (rSub F x a2))) = F.zero) :
    let e1v := pickSgn F bE (F.mul F.s15 h)
    x = F.neg e1v ∨ x = F.add e1v (F.mul (rNat F 2) (F.mul F.s3 h)) ∨ x = rSub F e1v (F.mul (rNat F 2) (F.mul F.s3 h)) := by
  let H := F.mul h h; let e1v := pickSgn F bE (F.mul F.s15 h)
  let r0 := F.neg e1v; let r1 := F.add e1v (F.mul (rNat F 2) (F.mul F.s3 h)); let r2 := rSub F e1v (F.mul (rNat F 2) (F.mul F.s3 h))
  have he1sq := pickSgn_s15_sq F bE h
  have h3e2 : F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0)) = F.neg (F.mul (rNat F 81) H) := by
    rw [he1b, he1sq, hD16] at hL01
    apply (rSub_eq_zero_iff F).mp
    have hs : F.neg (rSub F (rSub F (F.mul (rNat F 15) H) (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))))
                            (F.mul (rNat F 6) (F.mul (rNat F 16) H))) = F.zero := by rw [(rSub_eq_zero_iff F).mpr hL01, rNeg_zero]
    rw [← hs]
    exact poly2_eq F H (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0)))
      (rSubE .v1 (.neg (.mul (rNatE 81) .v0)))
      (.neg (rSubE (rSubE (.mul (rNatE 15) .v0) .v1) (.mul (rNatE 6) (.mul (rNatE 16) .v0)))) rfl
  have hcubic : F.mul (rNat F 3) (F.mul (rSub F x r0) (F.mul (rSub F x r1) (rSub F x r2))) = F.zero := by
    have h1 : F.mul (rNat F 3) (F.mul (rSub F x a0) (F.mul (rSub F x a1) (rSub F x a2))) =
        rSub F (F.add (rSub F (F.mul (rNat F 3) (F.mul x (F.mul x x)))
                              (F.mul (rNat F 3) (F.mul (F.add (F.add a0 a1) a2) (F.mul x x))))
                      (F.mul (F.mul (rNat F 3) (F.add (F.add (F.mul a0 a1) (F.mul a1 a2)) (F.mul a2 a0))) x))
               (F.mul (rNat F 3) (F.mul (F.mul a0 a1) a2)) :=
      poly5_eq F x a0 a1 a2 F.zero
        (.mul (rNatE 3) (.mul (rSubE .v0 .v1) (.mul (rSubE .v0 .v2) (rSubE .v0 .v3))))
        (rSubE (.add (rSubE (.mul (rNatE 3) (.mul .v0 (.mul .v0 .v0)))
                            (.mul (rNatE 3) (.mul (.add (.add .v1 .v2) .v3) (.mul .v0 .v0))))
                     (.mul (.mul (rNatE 3) (.add (.add (.mul .v1 .v2) (.mul .v2 .v3)) (.mul .v3 .v1))) .v0))
               (.mul (rNatE 3) (.mul (.mul .v1 .v2) .v3))) rfl
    rw [h1, he3_eq, he1b, h3e2] at hx; rw [← hx]
    have h2 : F.mul (rNat F 3) (F.mul (rSub F x r0) (F.mul (rSub F x r1) (rSub F x r2))) =
        F.mul (rNat F 3)
          (F.add (F.add (rSub F (F.mul x (F.mul x x)) (F.mul e1v (F.mul x x)))
                        (F.mul (rSub F (F.neg (F.mul e1v e1v)) (F.mul (rNat F 4) (F.mul (F.mul F.s3 F.s3) H))) x))
                 (F.mul e1v (rSub F (F.mul e1v e1v) (F.mul (rNat F 4) (F.mul (F.mul F.s3 F.s3) H))))) :=
      poly5_eq F x e1v F.s3 h F.zero
        (.mul (rNatE 3) (.mul (rSubE .v0 (.neg .v1))
                              (.mul (rSubE .v0 (.add .v1 (.mul (rNatE 2) (.mul .v2 .v3))))
                                    (rSubE .v0 (rSubE .v1 (.mul (rNatE 2) (.mul .v2 .v3)))))))
        (.mul (rNatE 3)
          (.add (.add (rSubE (.mul .v0 (.mul .v0 .v0)) (.mul .v1 (.mul .v0 .v0)))
                      (.mul (rSubE (.neg (.mul .v1 .v1)) (.mul (rNatE 4) (.mul (.mul .v2 .v2) (.mul .v3 .v3)))) .v0))
                (.mul .v1 (rSubE (.mul .v1 .v1) (.mul (rNatE 4) (.mul (.mul .v2 .v2) (.mul .v3 .v3))))))) rfl
    rw [h2, he1sq, rS3_sq F]
    exact poly5_eq F x e1v H F.zero F.zero
      (.mul (rNatE 3)
        (.add (.add (rSubE (.mul .v0 (.mul .v0 .v0)) (.mul .v1 (.mul .v0 .v0)))
                    (.mul (rSubE (.neg (.mul (rNatE 15) .v2)) (.mul (rNatE 4) (.mul (rNatE 3) .v2))) .v0))
              (.mul .v1 (rSubE (.mul (rNatE 15) .v2) (.mul (rNatE 4) (.mul (rNatE 3) .v2))))))
      (rSubE (.add (rSubE (.mul (rNatE 3) (.mul .v0 (.mul .v0 .v0))) (.mul (rNatE 3) (.mul .v1 (.mul .v0 .v0))))
                   (.mul (.neg (.mul (rNatE 81) .v2)) .v0))
             (.mul (rNatE 3) (.neg (.mul (rNatE 3) (.mul .v1 .v2))))) rfl
  exact match rMul_eq_zero F hcubic with
    | Or.inl h3 => False.elim (rNat_succ_ne_zero F 2 h3)
    | Or.inr p1 => match rMul_eq_zero F p1 with
      | Or.inl h0 => Or.inl ((rSub_eq_zero_iff F).mp h0)
      | Or.inr p2 => match rMul_eq_zero F p2 with
        | Or.inl h1 => Or.inr (Or.inl ((rSub_eq_zero_iff F).mp h1))
        | Or.inr h2 => Or.inr (Or.inr ((rSub_eq_zero_iff F).mp h2))

/-- Branch 1B-i (all 6 root permutations): `τ0, τ1, τ2 ≠ 0` and `a0, a1, a2` pairwise distinct. -/
theorem solve_1B1 {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2)
    (hτ0 : τ0 ≠ F.zero) (hτ1 : τ1 ≠ F.zero) (hτ2 : τ2 ≠ F.zero)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt := by
  let e1 := F.add (F.add a0 a1) a2; let e3 := F.mul (F.mul a0 a1) a2; let H := F.mul h h
  have he1_01 : F.add (F.add a1 a0) a2 = e1 := by unfold e1; rw [F.add_comm a1 a0]
  have he3_01 : F.mul (F.mul a1 a0) a2 = e3 := by unfold e3; rw [F.mul_comm a1 a0]
  have he1_20 : F.add (F.add a2 a0) a1 = e1 := by
    unfold e1; rw [F.add_comm a2 a0, F.add_assoc a0 a2 a1, F.add_comm a2 a1, ← F.add_assoc]
  have he3_20 : F.mul (F.mul a2 a0) a1 = e3 := by
    unfold e3; rw [F.mul_comm a2 a0, F.mul_assoc a0 a2 a1, F.mul_comm a2 a1, ← F.mul_assoc]
  have hr0 := branch1B1_rem_vanish F S hτ1 hτ2
  have hr1 : F.add (F.add (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR2) (F.mul a1 a1))
                          (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR1) a1))
                   (evalRExpr5 F a0 e1 e3 H Delta b1_eR0) = F.zero := by
    have h1 := branch1B1_rem_vanish F (collapseSys_swap01 S) hτ0 hτ2; rw [he1_01, he3_01] at h1; exact h1
  have hr2 : F.add (F.add (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR2) (F.mul a2 a2))
                          (F.mul (evalRExpr5 F a0 e1 e3 H Delta b1_eR1) a2))
                   (evalRExpr5 F a0 e1 e3 H Delta b1_eR0) = F.zero := by
    have h2 := branch1B1_rem_vanish F (collapseSys_swap01 (collapseSys_swap12 S)) hτ0 hτ1; rw [he1_20, he3_20] at h2; exact h2
  have ⟨hR2, hR1, hR0⟩ := quad_three_roots_zero F h01 h02 h12 hr0 hr1 hr2
  have ⟨hhne, hD16, he3_eq, he1_or⟩ := branch1B1_solve_e1_H F S.hDelta S.hNZ0 S.hNZ1 S.hNZ2 hR2 hR1 hR0
  have dispatch_bE : ∀ (bE : Bool), e1 = pickSgn F bE (F.mul F.s15 h) →
      ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt := fun bE he1b => by
    have hm0 := branch1B1_root_mem F bE hD16 S.hL01 he3_eq he1b a0 (by
      have hz : rSub F a0 a0 = F.zero := F.add_neg a0; rw [hz, rZero_mul, rMul_zero])
    have hm1 := branch1B1_root_mem F bE hD16 S.hL01 he3_eq he1b a1 (by
      have hz : rSub F a1 a1 = F.zero := F.add_neg a1; rw [hz, rZero_mul, rMul_zero, rMul_zero])
    have hm2 := branch1B1_root_mem F bE hD16 S.hL01 he3_eq he1b a2 (by
      have hz : rSub F a2 a2 = F.zero := F.add_neg a2; rw [hz, rMul_zero, rMul_zero, rMul_zero])
    match hm0, hm1, hm2 with
    | Or.inl p0, Or.inr (Or.inl p1), Or.inr (Or.inr p2) => exact branch1B1_canon_tau F S bE hhne hD16 p0 p1 p2
    | Or.inl p0, Or.inr (Or.inr p1), Or.inr (Or.inl p2) =>
      let ⟨rt, hm, hv⟩ := branch1B1_canon_tau F (collapseSys_swap12 S) bE hhne hD16 p0 p2 p1
      exact ⟨rtSwap12 rt, matchesRadTuple_swap12 hm, validS3_swap12 hv⟩
    | Or.inr (Or.inl p0), Or.inl p1, Or.inr (Or.inr p2) =>
      let ⟨rt, hm, hv⟩ := branch1B1_canon_tau F (collapseSys_swap01 S) bE hhne hD16 p1 p0 p2
      exact ⟨rtSwap01 rt, matchesRadTuple_swap01 hm, validS3_swap01 hv⟩
    | Or.inr (Or.inl p0), Or.inr (Or.inr p1), Or.inl p2 =>
      let ⟨rt, hm, hv⟩ := branch1B1_canon_tau F (collapseSys_swap01 (collapseSys_swap12 S)) bE hhne hD16 p2 p0 p1
      exact ⟨rtSwap12 (rtSwap01 rt), matchesRadTuple_swap12 (matchesRadTuple_swap01 hm), validS3_swap12 (validS3_swap01 hv)⟩
    | Or.inr (Or.inr p0), Or.inl p1, Or.inr (Or.inl p2) =>
      let ⟨rt, hm, hv⟩ := branch1B1_canon_tau F (collapseSys_swap12 (collapseSys_swap01 S)) bE hhne hD16 p1 p2 p0
      exact ⟨rtSwap01 (rtSwap12 rt), matchesRadTuple_swap01 (matchesRadTuple_swap12 hm), validS3_swap01 (validS3_swap12 hv)⟩
    | Or.inr (Or.inr p0), Or.inr (Or.inl p1), Or.inl p2 =>
      let ⟨rt, hm, hv⟩ := branch1B1_canon_tau F (collapseSys_swap01 (collapseSys_swap12 (collapseSys_swap01 S))) bE hhne hD16 p2 p1 p0
      exact ⟨rtSwap01 (rtSwap12 (rtSwap01 rt)), matchesRadTuple_swap01 (matchesRadTuple_swap12 (matchesRadTuple_swap01 hm)),
             validS3_swap01 (validS3_swap12 (validS3_swap01 hv))⟩
    | Or.inl p0, Or.inl p1, _ => exact False.elim (h01 (p0.trans p1.symm))
    | Or.inl p0, _, Or.inl p2 => exact False.elim (h02 (p0.trans p2.symm))
    | _, Or.inl p1, Or.inl p2 => exact False.elim (h12 (p1.trans p2.symm))
    | Or.inr (Or.inl p0), Or.inr (Or.inl p1), _ => exact False.elim (h01 (p0.trans p1.symm))
    | Or.inr (Or.inl p0), _, Or.inr (Or.inl p2) => exact False.elim (h02 (p0.trans p2.symm))
    | _, Or.inr (Or.inl p1), Or.inr (Or.inl p2) => exact False.elim (h12 (p1.trans p2.symm))
    | Or.inr (Or.inr p0), Or.inr (Or.inr p1), _ => exact False.elim (h01 (p0.trans p1.symm))
    | Or.inr (Or.inr p0), _, Or.inr (Or.inr p2) => exact False.elim (h02 (p0.trans p2.symm))
    | _, Or.inr (Or.inr p1), Or.inr (Or.inr p2) => exact False.elim (h12 (p1.trans p2.symm))
  match he1_or with
  | Or.inl hp => exact dispatch_bE true hp
  | Or.inr hm => exact dispatch_bE false hm

/-- Complete classification of `CollapseSys`: every solution matches a `ValidS3` radical tuple. -/
theorem solve_collapseSys {R : Type} (F : OrderedRadField R) {Delta h a0 a1 a2 τ0 τ1 τ2 : R}
    (S : CollapseSys F Delta h a0 a1 a2 τ0 τ1 τ2) :
    ∃ rt : RadTuple6, MatchesRadTuple F h a0 a1 a2 τ0 τ1 τ2 rt ∧ ValidS3 rt :=
  match F.eq_zero_or_ne τ0, F.eq_zero_or_ne τ1, F.eq_zero_or_ne τ2 with
  | Or.inl h0, Or.inl h1, Or.inl h2 => by
    rw [h0, h1, h2] at S ⊢; exact solve_1A1 F S
  | Or.inl h0, Or.inl h1, Or.inr h2 => by
    rw [h0, h1] at S ⊢; exact solve_1A2_canon F S h2
  | Or.inl h0, Or.inr h1, Or.inl h2 => by
    rw [h0, h2] at S ⊢
    let ⟨rt, hm, hv⟩ := solve_1A2_canon F (collapseSys_swap12 S) h1
    exact ⟨rtSwap12 rt, matchesRadTuple_swap12 hm, validS3_swap12 hv⟩
  | Or.inr h0, Or.inl h1, Or.inl h2 => by
    rw [h1, h2] at S ⊢
    let ⟨rt, hm, hv⟩ := solve_1A2_canon F (collapseSys_swap12 (collapseSys_swap01 S)) h0
    exact ⟨rtSwap01 (rtSwap12 rt), matchesRadTuple_swap01 (matchesRadTuple_swap12 hm),
           validS3_swap01 (validS3_swap12 hv)⟩
  | Or.inl h0, Or.inr h1, Or.inr h2 => by
    rw [h0] at S; exact False.elim (solve_1A3_impossible F S h1 h2)
  | Or.inr h0, Or.inl h1, Or.inr h2 => by
    rw [h1] at S; exact False.elim (solve_1A3_impossible F (collapseSys_swap01 S) h0 h2)
  | Or.inr h0, Or.inr h1, Or.inl h2 => by
    rw [h2] at S; exact False.elim (solve_1A3_impossible F (collapseSys_swap01 (collapseSys_swap12 S)) h0 h1)
  | Or.inr h0, Or.inr h1, Or.inr h2 =>
    match rEq_or_ne F a0 a1 with
    | Or.inl h01 => solve_1B2_canon F S h0 h2 h01.symm
    | Or.inr h01 =>
      match rEq_or_ne F a0 a2 with
      | Or.inl h02 =>
        let ⟨rt, hm, hv⟩ := solve_1B2_canon F (collapseSys_swap12 S) h0 h1 h02.symm
        ⟨rtSwap12 rt, matchesRadTuple_swap12 hm, validS3_swap12 hv⟩
      | Or.inr h02 =>
        match rEq_or_ne F a1 a2 with
        | Or.inl h12 =>
          let ⟨rt, hm, hv⟩ := solve_1B2_canon F (collapseSys_swap12 (collapseSys_swap01 S)) h1 h0 h12.symm
          ⟨rtSwap01 (rtSwap12 rt), matchesRadTuple_swap01 (matchesRadTuple_swap12 hm),
           validS3_swap01 (validS3_swap12 hv)⟩
        | Or.inr h12 => solve_1B1 F S h0 h1 h2 h01 h02 h12

/-! ### Flagship Theorem: `brierley_weigert_completeness` (Full Continuous Completeness on `S_6`) -/

/-- Unit-modulus completeness: every unit vector unbiased to `{I_6, S_6}` lies in the phase orbit of `codes90`. -/
theorem bw_bridge_core {R : Type} (F : OrderedRadField R) {D W zj : ComplexOver R}
    {rot : ComplexOver RadRing → ComplexOver RadRing} {h ak τk : R} {qR tR : RadRing}
    (hW : ∀ u, evalRadC F (rot u) = cMul F (cScale F (rNat F 2) W) (evalRadC F u))
    (hq : F.mul (rNat F 5) ak = F.mul (evalRad F qR) h)
    (ht : F.mul (rNat F 5) τk = evalRad F tR)
    (hrec : cScale F (rNat F 2) (cMul F (cConj F D) zj) = cMul F W (cMul F ⟨F.one, τk⟩ ⟨ak, h⟩)) :
    cScale F (rNat F 100) (cMul F (cConj F D) zj) = cScale F h (evalRadC F (rot (radCMul5tq tR qR))) := by
  have h50 := congrArg (cScale F (rNat F 50)) hrec
  rw [cScale_scale_nat] at h50
  change cScale F (rNat F 100) (cMul F (cConj F D) zj) = _ at h50
  rw [h50, hW, evalRadC_mul5tq]
  have htC : (⟨rNat F 5, evalRad F tR⟩ : ComplexOver R) = cScale F (rNat F 5) ⟨F.one, τk⟩ :=
    cExt (by change rNat F 5 = F.mul (rNat F 5) F.one; rw [rMul_one]) ht.symm
  have hqC : cScale F h ⟨evalRad F qR, rNat F 5⟩ = cScale F (rNat F 5) ⟨ak, h⟩ :=
    cExt (by change F.mul h (evalRad F qR) = F.mul (rNat F 5) ak; rw [F.mul_comm, hq]) (F.mul_comm h (rNat F 5))
  rw [htC, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul]
  have hpull : cMul F (cReal F h) (cMul F (cMul F (cReal F (rNat F 2)) W)
                 (cMul F (cMul F (cReal F (rNat F 5)) ⟨F.one, τk⟩) ⟨evalRad F qR, rNat F 5⟩)) =
               cMul F (cMul F (cReal F (rNat F 2)) (cReal F (rNat F 5)))
                 (cMul F W (cMul F ⟨F.one, τk⟩ (cScale F h ⟨evalRad F qR, rNat F 5⟩))) := by
    rw [cScale_eq_cReal_mul, cMul_left_comm F (cReal F h) (cMul F (cReal F (rNat F 2)) W),
        cMul_assoc F (cReal F (rNat F 2)) W, cMul_left_comm F (cReal F h) (cMul F (cReal F (rNat F 5)) ⟨F.one, τk⟩),
        cMul_assoc F (cReal F (rNat F 5)) ⟨F.one, τk⟩, cMul_left_comm F W (cReal F (rNat F 5)),
        ← cMul_assoc F (cReal F (rNat F 2)) (cReal F (rNat F 5))]
  rw [hpull, hqC, cScale_eq_cReal_mul, cMul_left_comm F ⟨F.one, τk⟩ (cReal F (rNat F 5)),
      cMul_left_comm F W (cReal F (rNat F 5)), ← cMul_assoc F (cMul F (cReal F (rNat F 2)) (cReal F (rNat F 5))),
      ← cReal_mul, ← cReal_mul, ← rNat_mul, ← rNat_mul]

theorem bw_finish_coord {R : Type} (F : OrderedRadField R) {D z0 zj : ComplexOver R} {h : R}
    {zh0 zhj : ComplexOver RadRing} {s : Sym9}
    (hDne : D ≠ cZero F)
    (hb0 : cScale F (rNat F 100) (cMul F (cConj F D) z0) = cScale F h (evalRadC F zh0))
    (hbj : cScale F (rNat F 100) (cMul F (cConj F D) zj) = cScale F h (evalRadC F zhj))
    (hcj : cScale F (rNat F 8) (evalRadC F zhj) =
           cMul F (evalRadC F zh0) (cScale F (rNat F 2) (embedZov F (symToZov s)))) :
    cMul F (cReal F (rNat F 4)) zj = cMul F z0 (embedZov F (symToZov s)) := by
  have hmul := congrArg (cScale F h) hcj
  have hs8 : cScale F h (cScale F (rNat F 8) (evalRadC F zhj)) = cScale F (rNat F 8) (cScale F h (evalRadC F zhj)) := by
    rw [cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cScale_eq_cReal_mul, cMul_left_comm]
  rw [hs8, ← cScale_mul_left, ← hbj, ← hb0] at hmul
  have hL : cScale F (rNat F 8) (cScale F (rNat F 100) (cMul F (cConj F D) zj)) =
      cMul F (cReal F (rNat F 200)) (cMul F (cConj F D) (cMul F (cReal F (rNat F 4)) zj)) := by
    rw [cScale_scale_nat, cScale_eq_cReal_mul, cMul_left_comm F (cConj F D) (cReal F (rNat F 4)),
        ← cMul_assoc F (cReal F (rNat F 200)), ← cReal_mul, ← rNat_mul]
  have hR : cMul F (cScale F (rNat F 100) (cMul F (cConj F D) z0)) (cScale F (rNat F 2) (embedZov F (symToZov s))) =
      cMul F (cReal F (rNat F 200)) (cMul F (cConj F D) (cMul F z0 (embedZov F (symToZov s)))) := by
    rw [cScale_mul_left, cScale_mul_right, cScale_scale_nat, cScale_eq_cReal_mul, cMul_assoc]
  rw [hL, hR] at hmul
  exact cMul_left_cancel F (cConj_ne_zero F hDne)
    (cMul_left_cancel F (fun hc => rNat_succ_ne_zero F 199 (congrArg ComplexOver.re hc)) hmul)

theorem brierley_weigert_completeness_unit {R : Type} (F : OrderedRadField R) {z : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F F.one) (cReal F (rNat F 6)) z) :
    ∃ c : Code5, Mem c codes90 ∧
      scaleVec6 (complexOps F) (cReal F (rNat F 4)) z =
      scaleVec6 (complexOps F) z.x0 (embedVec6 F (codeToVec c)) := by
  let ⟨D, Delta, h, a0, a1, a2, τ0, τ1, τ2, hDne, _, hSys,
       hz0, hz1, hz2, hz3, hz4, hz5⟩ := unbiased_unit_to_collapseSys F hu
  let ⟨rt, hM, hV⟩ := solve_collapseSys F hSys
  let ⟨c, hmem, hc1, hc2, hc3, hc4, hc5⟩ := matchesSomeCode90_sound F hV.1
  have b0 := bw_bridge_core F (evalRadC_mul2One F) hM.2.1 hM.2.2.2.2.1 (by rw [cOne_mul]; exact hz0)
  have b1 := bw_bridge_core F (evalRadC_mul2One F) hM.2.1 (by rw [rMul_neg, evalRad_neg, hM.2.2.2.2.1]) (by rw [cOne_mul]; exact hz1)
  have b2 := bw_bridge_core F (evalRadC_mul2W2 F) hM.2.2.1 (by rw [rMul_neg, evalRad_neg, hM.2.2.2.2.2.1]) hz2
  have b3 := bw_bridge_core F (evalRadC_mul2W2 F) hM.2.2.1 hM.2.2.2.2.2.1 hz3
  have b4 := bw_bridge_core F (evalRadC_mul2W F) hM.2.2.2.1 (by rw [rMul_neg, evalRad_neg, hM.2.2.2.2.2.2]) hz4
  have b5 := bw_bridge_core F (evalRadC_mul2W F) hM.2.2.2.1 hM.2.2.2.2.2.2 hz5
  have h0eq : cMul F (cReal F (rNat F 4)) z.x0 = cMul F z.x0 (embedZov F (symToZov .s0)) := by
    have h4 : embedZov F (symToZov .s0) = cReal F (rNat F 4) := by
      change embedZov F ⟨dPos 4, dZero, dZero, dZero⟩ = _
      rw [embedZov_unfold]; have hr0 : cReal F F.zero = cZero F := rfl
      rw [evalDiff_pos, evalDiff_zero, hr0, cZero_mul, cZero_mul, cZero_mul, cAdd_zero, cAdd_zero, cAdd_zero]
    rw [h4, cMul_comm]
  refine ⟨c, hmem, ?_⟩
  change Vec6.mk (cMul F (cReal F (rNat F 4)) z.x0) (cMul F (cReal F (rNat F 4)) z.x1)
                 (cMul F (cReal F (rNat F 4)) z.x2) (cMul F (cReal F (rNat F 4)) z.x3)
                 (cMul F (cReal F (rNat F 4)) z.x4) (cMul F (cReal F (rNat F 4)) z.x5) =
         Vec6.mk (cMul F z.x0 (embedZov F (symToZov .s0))) (cMul F z.x0 (embedZov F (symToZov c.c1)))
                 (cMul F z.x0 (embedZov F (symToZov c.c2))) (cMul F z.x0 (embedZov F (symToZov c.c3)))
                 (cMul F z.x0 (embedZov F (symToZov c.c4))) (cMul F z.x0 (embedZov F (symToZov c.c5)))
  rw [h0eq, bw_finish_coord F hDne b0 b1 hc1, bw_finish_coord F hDne b0 b2 hc2,
            bw_finish_coord F hDne b0 b3 hc3, bw_finish_coord F hDne b0 b4 hc4,
            bw_finish_coord F hDne b0 b5 hc5]

theorem bw_scale_unbiased {R : Type} (F : OrderedRadField R) {d : R} (hd : F.Pos d) {u : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) u) :
    let lam := cScale F (F.inv d) (cConj F u.x0)
    cMul F u.x0 lam = cOne F ∧
    IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F F.one) (cReal F (rNat F 6)) (scaleVec6 (complexOps F) lam u) := by
  have hdne : d ≠ F.zero := rPos_ne_zero F hd
  have hu0n : cNormSq F u.x0 = d := cReal_inj F ((cNormSq_eq_elem F u.x0).symm.trans hu.1.1)
  let lam := cScale F (F.inv d) (cConj F u.x0)
  have hlamN : cNormSq F lam = F.inv d := by
    unfold lam; rw [cScale_eq_cReal_mul, cNormSq_mul, cNormSq_conj, hu0n]
    change F.mul (F.add (F.mul (F.inv d) (F.inv d)) (F.mul F.zero F.zero)) d = F.inv d
    rw [rMul_zero, rAdd_zero, F.mul_assoc, rInv_mul F hdne, rMul_one]
  have hlamU0 : cMul F u.x0 lam = cOne F := by
    have hns : cMul F (cConj F u.x0) u.x0 = cReal F d := (cNormSq_eq_elem F u.x0).trans (congrArg (cReal F) hu0n)
    unfold lam; rw [cScale_mul_right, cScale_eq_cReal_mul, cMul_comm F u.x0 (cConj F u.x0), hns, ← cReal_mul, rInv_mul F hdne]; rfl
  let z := scaleVec6 (complexOps F) lam u
  have norm_scale : ∀ x : ComplexOver R, cNormSq F x = d → normSqElem (complexOps F) (cMul F lam x) = cReal F F.one :=
    fun x hx => by rw [cNormSq_eq_elem, cNormSq_mul, hlamN, hx, rInv_mul F hdne]
  have col_scale : ∀ col : Vec6 (ComplexOver R),
      normSqElem (complexOps F) (inner6 (complexOps F) col u) = cReal F (F.mul (rNat F 6) d) →
      normSqElem (complexOps F) (inner6 (complexOps F) col z) = cReal F (rNat F 6) := fun col hc => by
    have hin : inner6 (complexOps F) col z = cMul F lam (inner6 (complexOps F) col u) := by
      change cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
        (cMul F (cConj F col.x0) (cMul F lam u.x0))) (cMul F (cConj F col.x1) (cMul F lam u.x1)))
        (cMul F (cConj F col.x2) (cMul F lam u.x2))) (cMul F (cConj F col.x3) (cMul F lam u.x3)))
        (cMul F (cConj F col.x4) (cMul F lam u.x4))) (cMul F (cConj F col.x5) (cMul F lam u.x5)) =
        cMul F lam (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F)
        (cMul F (cConj F col.x0) u.x0)) (cMul F (cConj F col.x1) u.x1))
        (cMul F (cConj F col.x2) u.x2)) (cMul F (cConj F col.x3) u.x3))
        (cMul F (cConj F col.x4) u.x4)) (cMul F (cConj F col.x5) u.x5))
      rw [cMul_left_comm F (cConj F col.x0), cMul_left_comm F (cConj F col.x1), cMul_left_comm F (cConj F col.x2),
          cMul_left_comm F (cConj F col.x3), cMul_left_comm F (cConj F col.x4), cMul_left_comm F (cConj F col.x5),
          cZero_add, cZero_add, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib]
    rw [hin, cNormSq_eq_elem, cNormSq_mul, hlamN, cReal_inj F ((cNormSq_eq_elem F _).symm.trans hc),
        F.mul_comm (F.inv d), F.mul_assoc, F.mul_inv hdne, rMul_one]
  exact ⟨hlamU0,
    ⟨norm_scale u.x0 (cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.1.1)),
     norm_scale u.x1 (cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.1.2.1)),
     norm_scale u.x2 (cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.1.2.2.1)),
     norm_scale u.x3 (cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.1.2.2.2.1)),
     norm_scale u.x4 (cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.1.2.2.2.2.1)),
     norm_scale u.x5 (cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.1.2.2.2.2.2))⟩,
    ⟨col_scale _ hu.2.1, col_scale _ hu.2.2.1, col_scale _ hu.2.2.2.1,
     col_scale _ hu.2.2.2.2.1, col_scale _ hu.2.2.2.2.2.1, col_scale _ hu.2.2.2.2.2.2⟩⟩

/-- **Flagship Algebraic Completeness Theorem (Brierley–Weigert Variety Exhaustion)**:
    Over every `OrderedRadField R` (in-file model: `radFieldQ`, Section 12) and every positive
    scale `d` (the common squared modulus of the entries of `u`), EVERY vector
    `u ∈ (ComplexOver R)^6` unbiased to `{I_6, S_6}` belongs to the complex phase-orbit of one of
    the 90 Brierley–Weigert vectors in `codes90`: `4 * u = u.x0 * embedVec6 (codeToVec c)`. -/
theorem brierley_weigert_completeness {R : Type} (F : OrderedRadField R)
    {d : R} (hd : F.Pos d) {u : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (taoS6C F)
            (cReal F d) (cReal F (F.mul (rNat F 6) d)) u) :
    ∃ c : Code5, Mem c codes90 ∧
      scaleVec6 (complexOps F) (cReal F (rNat F 4)) u =
      scaleVec6 (complexOps F) u.x0 (embedVec6 F (codeToVec c)) := by
  let lam := cScale F (F.inv d) (cConj F u.x0)
  let z := scaleVec6 (complexOps F) lam u
  have ⟨hlamU0, hz⟩ := bw_scale_unbiased F hd hu
  let ⟨c, hmem, hsc⟩ := brierley_weigert_completeness_unit F hz
  have hz0_one : z.x0 = cOne F := (cMul_comm F lam u.x0).trans hlamU0
  have lift_c : ∀ (uj ej : ComplexOver R),
      cMul F (cReal F (rNat F 4)) (cMul F lam uj) = cMul F z.x0 ej →
      cMul F (cReal F (rNat F 4)) uj = cMul F u.x0 ej := fun uj ej h => by
    rw [hz0_one, cOne_mul] at h
    have hm := congrArg (cMul F u.x0) h
    rw [cMul_left_comm F u.x0 (cReal F (rNat F 4)), ← cMul_assoc F u.x0 lam, hlamU0, cOne_mul] at hm
    exact hm
  refine ⟨c, hmem, ?_⟩
  change Vec6.mk (cMul F (cReal F (rNat F 4)) u.x0) (cMul F (cReal F (rNat F 4)) u.x1)
                 (cMul F (cReal F (rNat F 4)) u.x2) (cMul F (cReal F (rNat F 4)) u.x3)
                 (cMul F (cReal F (rNat F 4)) u.x4) (cMul F (cReal F (rNat F 4)) u.x5) =
         Vec6.mk (cMul F u.x0 (embedZov F (codeToVec c).x0)) (cMul F u.x0 (embedZov F (codeToVec c).x1))
                 (cMul F u.x0 (embedZov F (codeToVec c).x2)) (cMul F u.x0 (embedZov F (codeToVec c).x3))
                 (cMul F u.x0 (embedZov F (codeToVec c).x4)) (cMul F u.x0 (embedZov F (codeToVec c).x5))
  rw [lift_c u.x0 _ (congrArg Vec6.x0 hsc), lift_c u.x1 _ (congrArg Vec6.x1 hsc),
      lift_c u.x2 _ (congrArg Vec6.x2 hsc), lift_c u.x3 _ (congrArg Vec6.x3 hsc),
      lift_c u.x4 _ (congrArg Vec6.x4 hsc), lift_c u.x5 _ (congrArg Vec6.x5 hsc)]
  rfl

/-! ## 11. Full Monomial & Gamma-Orbit Closure of Hypothesis `(H3) taoNoThird` -/

inductive Fin6 where
  | f0 | f1 | f2 | f3 | f4 | f5

inductive GammaOp where
  | id | conj | trans | dagger

structure Perm6 where
  fwd       : Fin6 → Fin6
  inv       : Fin6 → Fin6
  left_inv  : ∀ i, inv (fwd i) = i
  right_inv : ∀ i, fwd (inv i) = i

def vecAt6 {α : Type} (v : Vec6 α) : Fin6 → α
  | .f0 => v.x0 | .f1 => v.x1 | .f2 => v.x2
  | .f3 => v.x3 | .f4 => v.x4 | .f5 => v.x5

def vecOfFn6 {α : Type} (f : Fin6 → α) : Vec6 α :=
  ⟨f .f0, f .f1, f .f2, f .f3, f .f4, f .f5⟩

def matCol6 {α : Type} (M : Mat6 α) : Fin6 → Vec6 α
  | .f0 => M.c0 | .f1 => M.c1 | .f2 => M.c2
  | .f3 => M.c3 | .f4 => M.c4 | .f5 => M.c5

def matAt6 {α : Type} (M : Mat6 α) (r c : Fin6) : α :=
  vecAt6 (matCol6 M c) r

def fin6Eq : Fin6 → Fin6 → Bool
  | .f0, .f0 => true | .f1, .f1 => true | .f2, .f2 => true
  | .f3, .f3 => true | .f4, .f4 => true | .f5, .f5 => true
  | _, _ => false

theorem fin6Eq_true : (i j : Fin6) → fin6Eq i j = true → i = j
  | .f0, .f0, _ => rfl | .f1, .f1, _ => rfl | .f2, .f2, _ => rfl
  | .f3, .f3, _ => rfl | .f4, .f4, _ => rfl | .f5, .f5, _ => rfl
  | .f0, .f1, h | .f0, .f2, h | .f0, .f3, h | .f0, .f4, h | .f0, .f5, h
  | .f1, .f0, h | .f1, .f2, h | .f1, .f3, h | .f1, .f4, h | .f1, .f5, h
  | .f2, .f0, h | .f2, .f1, h | .f2, .f3, h | .f2, .f4, h | .f2, .f5, h
  | .f3, .f0, h | .f3, .f1, h | .f3, .f2, h | .f3, .f4, h | .f3, .f5, h
  | .f4, .f0, h | .f4, .f1, h | .f4, .f2, h | .f4, .f3, h | .f4, .f5, h
  | .f5, .f0, h | .f5, .f1, h | .f5, .f2, h | .f5, .f3, h | .f5, .f4, h => Bool.noConfusion h

theorem fin6Eq_refl : (i : Fin6) → fin6Eq i i = true
  | .f0 => rfl | .f1 => rfl | .f2 => rfl | .f3 => rfl | .f4 => rfl | .f5 => rfl

theorem vecAt6_vecOfFn6 {α : Type} (f : Fin6 → α) (k : Fin6) : vecAt6 (vecOfFn6 f) k = f k := by
  cases k <;> rfl

def sum6C {R : Type} (F : OrderedRadField R) (f : Fin6 → ComplexOver R) : ComplexOver R :=
  cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) (f .f0)) (f .f1)) (f .f2)) (f .f3)) (f .f4)) (f .f5)

theorem sum6C_congr {R : Type} (F : OrderedRadField R) {f g : Fin6 → ComplexOver R}
    (h : ∀ i, f i = g i) : sum6C F f = sum6C F g := by
  unfold sum6C; rw [h .f0, h .f1, h .f2, h .f3, h .f4, h .f5]

theorem sum6C_add {R : Type} (F : OrderedRadField R) (f g : Fin6 → ComplexOver R) :
    sum6C F (fun i => cAdd F (f i) (g i)) = cAdd F (sum6C F f) (sum6C F g) := by
  unfold sum6C; simp only; rw [cZero_add, cZero_add, cZero_add]
  symm
  rw [cAdd_swap4 F _ (f .f5) _ (g .f5), cAdd_swap4 F _ (f .f4) _ (g .f4), cAdd_swap4 F _ (f .f3) _ (g .f3),
      cAdd_swap4 F _ (f .f2) _ (g .f2), cAdd_swap4 F (f .f0) (f .f1) (g .f0) (g .f1)]

theorem sum6C_scale {R : Type} (F : OrderedRadField R) (c : ComplexOver R) (f : Fin6 → ComplexOver R) :
    sum6C F (fun i => cMul F c (f i)) = cMul F c (sum6C F f) := by
  unfold sum6C; simp only; rw [cZero_add, cZero_add, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib]

theorem sum6C_conj {R : Type} (F : OrderedRadField R) (f : Fin6 → ComplexOver R) :
    sum6C F (fun i => cConj F (f i)) = cConj F (sum6C F f) := by
  unfold sum6C; simp only; rw [cZero_add, cZero_add, ← cConj_add, ← cConj_add, ← cConj_add, ← cConj_add, ← cConj_add]

theorem sum6C_comm {R : Type} (F : OrderedRadField R) (g : Fin6 → Fin6 → ComplexOver R) :
    sum6C F (fun i => sum6C F (fun k => g i k)) = sum6C F (fun k => sum6C F (fun i => g i k)) := by
  change cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) (sum6C F (g .f0))) (sum6C F (g .f1)))
                                (sum6C F (g .f2))) (sum6C F (g .f3))) (sum6C F (g .f4))) (sum6C F (g .f5)) =
         sum6C F (fun k => sum6C F (fun i => g i k))
  rw [cZero_add, ← sum6C_add, ← sum6C_add, ← sum6C_add, ← sum6C_add, ← sum6C_add]
  exact sum6C_congr F (fun k => by unfold sum6C; simp only; rw [cZero_add])

def delta6C {R : Type} (F : OrderedRadField R) (i j : Fin6) (v : ComplexOver R) : ComplexOver R :=
  match fin6Eq i j with | true => v | false => cZero F

theorem sum6C_delta_right {R : Type} (F : OrderedRadField R) (i : Fin6) (v : ComplexOver R) :
    sum6C F (fun k => delta6C F i k v) = v := by
  cases i
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cZero_add]

theorem sum6C_delta_left {R : Type} (F : OrderedRadField R) (k : Fin6) (v : ComplexOver R) :
    sum6C F (fun i => delta6C F i k v) = v := by
  cases k
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; simp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cZero_add]

theorem sum6C_perm6 {R : Type} (F : OrderedRadField R) (p : Perm6) (f : Fin6 → ComplexOver R) :
    sum6C F (fun i => f (p.fwd i)) = sum6C F f := by
  have hL : ∀ i : Fin6, f (p.fwd i) = sum6C F (fun k => delta6C F (p.fwd i) k (f k)) := fun i => by
    have hs : sum6C F (fun k => delta6C F (p.fwd i) k (f k)) = sum6C F (fun k => delta6C F (p.fwd i) k (f (p.fwd i))) :=
      sum6C_congr F (fun k => by
        unfold delta6C
        cases hb : fin6Eq (p.fwd i) k with
        | false => rfl
        | true => rw [fin6Eq_true _ _ hb])
    rw [hs, sum6C_delta_right]
  have hdp : ∀ i k : Fin6, delta6C F (p.fwd i) k (f k) = delta6C F i (p.inv k) (f k) := fun i k => by
    unfold delta6C
    cases h1 : fin6Eq (p.fwd i) k with
    | true =>
      have heq : i = p.inv k := by rw [← p.left_inv i, fin6Eq_true _ _ h1]
      rw [heq, fin6Eq_refl]
    | false =>
      cases h2 : fin6Eq i (p.inv k) with
      | false => rfl
      | true =>
        have heq : p.fwd i = k := by rw [fin6Eq_true _ _ h2, p.right_inv]
        rw [heq, fin6Eq_refl] at h1; exact Bool.noConfusion h1
  have step1 : sum6C F (fun i => f (p.fwd i)) = sum6C F (fun i => sum6C F (fun k => delta6C F (p.fwd i) k (f k))) :=
    sum6C_congr F hL
  have step2 : sum6C F (fun k => sum6C F (fun i => delta6C F (p.fwd i) k (f k))) =
      sum6C F (fun k => sum6C F (fun i => delta6C F i (p.inv k) (f k))) :=
    sum6C_congr F (fun k => sum6C_congr F (fun i => hdp i k))
  have step3 : sum6C F (fun k => sum6C F (fun i => delta6C F i (p.inv k) (f k))) = sum6C F f :=
    sum6C_congr F (fun k => sum6C_delta_left F (p.inv k) (f k))
  rw [step1, sum6C_comm, step2, step3]

theorem taoS6C_symm {R : Type} (F : OrderedRadField R) (r c : Fin6) :
    matAt6 (taoS6C F) r c = matAt6 (taoS6C F) c r := by
  cases r <;> cases c <;> rfl

def gammaEntry {R : Type} (F : OrderedRadField R) (g : GammaOp) (M : Mat6 (ComplexOver R)) (r c : Fin6) : ComplexOver R :=
  match g with
  | .id     => matAt6 M r c
  | .conj   => cConj F (matAt6 M r c)
  | .trans  => matAt6 M c r
  | .dagger => cConj F (matAt6 M c r)

/-- Full Monomial & Gamma-Equivalence Orbit of Terence Tao's `S_6`:
    `H = D_1 · P_1 · S_6^γ · P_2 · D_2` with `γ ∈ {id, conj, T, †}`, `P_1, P_2 ∈ S_6`, and unit-modulus diagonals `D_1, D_2`. -/
def InTaoOrbit {R : Type} (F : OrderedRadField R) (H : Mat6 (ComplexOver R)) : Prop :=
  ∃ (g : GammaOp) (p1 p2 : Perm6) (d1 d2 : Vec6 (ComplexOver R)),
    HasFlatCoords (complexOps F) (cReal F F.one) d1 ∧
    HasFlatCoords (complexOps F) (cReal F F.one) d2 ∧
    ∀ r c : Fin6, matAt6 H r c =
      cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (taoS6C F) (p1.fwd r) (p2.fwd c)) (vecAt6 d2 c))

theorem inner6_eq_sum6C {R : Type} (F : OrderedRadField R) (u w : Vec6 (ComplexOver R)) :
    inner6 (complexOps F) u w = sum6C F (fun r => cMul F (cConj F (vecAt6 u r)) (vecAt6 w r)) := rfl

theorem flat_at6 {R : Type} (F : OrderedRadField R) {d : R} {v : Vec6 (ComplexOver R)}
    (hf : HasFlatCoords (complexOps F) (cReal F d) v) (i : Fin6) : cNormSq F (vecAt6 v i) = d := by
  cases i
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.2.2.2)

theorem unbiased_col_at6 {R : Type} (F : OrderedRadField R) {H : Mat6 (ComplexOver R)} {d s : R} {u : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F s) u) (c : Fin6) :
    cNormSq F (inner6 (complexOps F) (matCol6 H c) u) = s := by
  cases c
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.2.2)

def pullVec {R : Type} (F : OrderedRadField R) (g : GammaOp) (p1 : Perm6)
    (d1 v : Vec6 (ComplexOver R)) : Vec6 (ComplexOver R) :=
  vecOfFn6 (fun k =>
    let raw := cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k))
    match g with
    | .id | .trans => raw
    | .conj | .dagger => cConj F raw)

theorem pullVec_at {R : Type} (F : OrderedRadField R) (g : GammaOp) (p1 : Perm6)
    (d1 v : Vec6 (ComplexOver R)) (k : Fin6) :
    vecAt6 (pullVec F g p1 d1 v) k =
    match g with
    | .id | .trans => cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k))
    | .conj | .dagger => cConj F (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k))) :=
  vecAt6_vecOfFn6 _ k

theorem pullVec_unbiased {R : Type} (F : OrderedRadField R) {H : Mat6 (ComplexOver R)}
    {g : GammaOp} {p1 p2 : Perm6} {d1 d2 v : Vec6 (ComplexOver R)} {d : R}
    (hd1 : HasFlatCoords (complexOps F) (cReal F F.one) d1)
    (hd2 : HasFlatCoords (complexOps F) (cReal F F.one) d2)
    (hH : ∀ r c : Fin6, matAt6 H r c = cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (taoS6C F) (p1.fwd r) (p2.fwd c)) (vecAt6 d2 c)))
    (hv : IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F (F.mul (rNat F 6) d)) v) :
    IsUnbiasedToPair (complexOps F) (taoS6C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) (pullVec F g p1 d1 v) := by
  have hflat_k : ∀ k : Fin6, normSqElem (complexOps F) (vecAt6 (pullVec F g p1 d1 v) k) = cReal F d := fun k => by
    rw [cNormSq_eq_elem]; apply congrArg (cReal F); rw [pullVec_at]
    have hraw : cNormSq F (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k))) = d := by
      rw [cNormSq_mul, cNormSq_conj, flat_at6 F hd1 (p1.inv k), flat_at6 F hv.1 (p1.inv k), F.one_mul]
    cases g
    · exact hraw
    · rw [cNormSq_conj]; exact hraw
    · exact hraw
    · rw [cNormSq_conj]; exact hraw
  have hcol_j : ∀ j : Fin6, normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 (taoS6C F) j) (pullVec F g p1 d1 v)) =
      cReal F (F.mul (rNat F 6) d) := fun j => by
    rw [cNormSq_eq_elem]; apply congrArg (cReal F)
    let c := p2.inv j
    have hHc := unbiased_col_at6 F hv c; rw [inner6_eq_sum6C] at hHc
    have hterm : ∀ r : Fin6,
        cMul F (cConj F (matAt6 H r c)) (vecAt6 v r) =
        cMul F (cConj F (vecAt6 d2 c))
          (cMul F (cConj F (gammaEntry F g (taoS6C F) (p1.fwd r) j))
                  (cMul F (cConj F (vecAt6 d1 r)) (vecAt6 v r))) := fun r => by
      rw [hH r c, p2.right_inv, cConj_mul, cConj_mul, cMul_assoc F (cConj F (vecAt6 d1 r)),
          cMul_comm F (cConj F (gammaEntry F g (taoS6C F) (p1.fwd r) j)) (cConj F (vecAt6 d2 c)),
          cMul_assoc F (cConj F (vecAt6 d2 c)), cMul_left_comm F (cConj F (vecAt6 d1 r)) (cConj F (vecAt6 d2 c)),
          cMul_left_comm F (cConj F (vecAt6 d1 r)) (cConj F (gammaEntry F g (taoS6C F) (p1.fwd r) j))]
    have hsum1 : sum6C F (fun r => cMul F (cConj F (matAt6 H r c)) (vecAt6 v r)) =
        cMul F (cConj F (vecAt6 d2 c))
          (sum6C F (fun k => cMul F (cConj F (gammaEntry F g (taoS6C F) k j))
                                    (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k))))) := by
      rw [sum6C_congr F hterm, sum6C_scale]; apply congrArg (cMul F (cConj F (vecAt6 d2 c)))
      have hp := sum6C_perm6 F p1 (fun k => cMul F (cConj F (gammaEntry F g (taoS6C F) k j))
                                                  (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k))))
      rw [← hp]; exact sum6C_congr F (fun r => by rw [p1.left_inv])
    change cNormSq F (sum6C F (fun r => cMul F (cConj F (matAt6 H r c)) (vecAt6 v r))) = _ at hHc
    rw [hsum1, cNormSq_mul, cNormSq_conj, flat_at6 F hd2 c, F.one_mul] at hHc
    rw [inner6_eq_sum6C]
    cases g
    · rw [sum6C_congr F (fun k => by rw [pullVec_at])]; exact hHc
    · have heq : sum6C F (fun k => cMul F (cConj F (gammaEntry F .conj (taoS6C F) k j))
                                          (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k)))) =
          cConj F (sum6C F (fun k => cMul F (cConj F (matAt6 (taoS6C F) k j)) (vecAt6 (pullVec F .conj p1 d1 v) k))) := by
        rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at]; unfold gammaEntry; rw [cConj_mul, cConj_conj, cConj_conj])
      rw [heq, cNormSq_conj] at hHc; exact hHc
    · have hsym : sum6C F (fun k => cMul F (cConj F (gammaEntry F .trans (taoS6C F) k j))
                                           (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k)))) =
          sum6C F (fun k => cMul F (cConj F (matAt6 (taoS6C F) k j)) (vecAt6 (pullVec F .trans p1 d1 v) k)) :=
        sum6C_congr F (fun k => by rw [pullVec_at]; unfold gammaEntry; rw [taoS6C_symm F j k])
      rw [hsym] at hHc; exact hHc
    · have heq : sum6C F (fun k => cMul F (cConj F (gammaEntry F .dagger (taoS6C F) k j))
                                          (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 v (p1.inv k)))) =
          cConj F (sum6C F (fun k => cMul F (cConj F (matAt6 (taoS6C F) k j)) (vecAt6 (pullVec F .dagger p1 d1 v) k))) := by
        rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at]; unfold gammaEntry; rw [taoS6C_symm F j k, cConj_mul, cConj_conj, cConj_conj])
      rw [heq, cNormSq_conj] at hHc; exact hHc
  exact ⟨⟨hflat_k .f0, hflat_k .f1, hflat_k .f2, hflat_k .f3, hflat_k .f4, hflat_k .f5⟩,
         ⟨hcol_j .f0, hcol_j .f1, hcol_j .f2, hcol_j .f3, hcol_j .f4, hcol_j .f5⟩⟩

theorem pullVec_inner6_zero {R : Type} (F : OrderedRadField R) (g : GammaOp) (p1 : Perm6)
    {d1 u w : Vec6 (ComplexOver R)}
    (hd1 : HasFlatCoords (complexOps F) (cReal F F.one) d1)
    (horth0 : inner6 (complexOps F) u w = cZero F) :
    inner6 (complexOps F) (pullVec F g p1 d1 u) (pullVec F g p1 d1 w) = cZero F := by
  have hraw_ip : sum6C F (fun k => cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 u (p1.inv k))))
                                          (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 w (p1.inv k)))) =
      inner6 (complexOps F) u w := by
    have ht : ∀ k : Fin6,
        cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 u (p1.inv k))))
               (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 w (p1.inv k))) =
        cMul F (cConj F (vecAt6 u (p1.inv k))) (vecAt6 w (p1.inv k)) := fun k => by
      have hd1n : cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 d1 (p1.inv k)) = cOne F :=
        (cNormSq_eq_elem F _).trans (congrArg (cReal F) (flat_at6 F hd1 (p1.inv k)))
      rw [cConj_mul, cConj_conj, cMul_assoc F (vecAt6 d1 (p1.inv k)),
          cMul_left_comm F (cConj F (vecAt6 u (p1.inv k))) (cConj F (vecAt6 d1 (p1.inv k))),
          ← cMul_assoc F (vecAt6 d1 (p1.inv k)) (cConj F (vecAt6 d1 (p1.inv k))),
          cMul_comm F (vecAt6 d1 (p1.inv k)) (cConj F (vecAt6 d1 (p1.inv k))), hd1n, cOne_mul]
    rw [sum6C_congr F ht, inner6_eq_sum6C]
    have hp := sum6C_perm6 F p1 (fun k => cMul F (cConj F (vecAt6 u (p1.inv k))) (vecAt6 w (p1.inv k)))
    rw [← hp]; exact sum6C_congr F (fun r => by rw [p1.left_inv])
  rw [inner6_eq_sum6C]
  cases g
  · rw [sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at])]; exact hraw_ip.trans horth0
  · have hc : sum6C F (fun k => cMul F (cConj F (vecAt6 (pullVec F .conj p1 d1 u) k)) (vecAt6 (pullVec F .conj p1 d1 w) k)) =
        cConj F (sum6C F (fun k => cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 u (p1.inv k))))
                                          (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 w (p1.inv k))))) := by
      rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at]; dsimp only; rw [← cConj_mul])
    rw [hc, hraw_ip, horth0, cConj_zero]
  · rw [sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at])]; exact hraw_ip.trans horth0
  · have hc : sum6C F (fun k => cMul F (cConj F (vecAt6 (pullVec F .dagger p1 d1 u) k)) (vecAt6 (pullVec F .dagger p1 d1 w) k)) =
        cConj F (sum6C F (fun k => cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 u (p1.inv k))))
                                          (cMul F (cConj F (vecAt6 d1 (p1.inv k))) (vecAt6 w (p1.inv k))))) := by
      rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at]; dsimp only; rw [← cConj_mul])
    rw [hc, hraw_ip, horth0, cConj_zero]

theorem inner6_scaleVec6 {R : Type} (F : OrderedRadField R) (s1 s2 : ComplexOver R) (x y : Vec6 (ComplexOver R)) :
    inner6 (complexOps F) (scaleVec6 (complexOps F) s1 x) (scaleVec6 (complexOps F) s2 y) =
    cMul F (cMul F (cConj F s1) s2) (inner6 (complexOps F) x y) := by
  rw [inner6_eq_sum6C, inner6_eq_sum6C, ← sum6C_scale]
  have ht : ∀ A B : ComplexOver R,
      cMul F (cConj F (cMul F s1 A)) (cMul F s2 B) = cMul F (cMul F (cConj F s1) s2) (cMul F (cConj F A) B) := fun A B => by
    rw [cConj_mul, cMul_assoc F (cConj F s1), cMul_left_comm F (cConj F A) s2, ← cMul_assoc F (cConj F s1) s2]
  exact sum6C_congr F (fun k => by cases k <;> exact ht _ _)

theorem mem_listMap {α β : Type} (f : α → β) {x : α} {l : List α} (hm : Mem x l) : Mem (f x) (listMap f l) := by
  induction l with
  | nil => exact False.elim hm
  | cons a t ih => cases hm with
    | inl he => exact Or.inl (congrArg f he)
    | inr ht => exact Or.inr (ih ht)

/-- **Flagship `(H3) taoNoThird` Pairwise Non-Orthogonality on the Full Monomial-Gamma Orbit of `S_6`**:
    Over every `OrderedRadField R` (in-file model: `radFieldQ`, Section 12), for ANY matrix `H` in
    the monomial + `Γ = {id, conj, T, †}` equivalence orbit of Tao's `S_6` and every positive scale
    `d` (the common squared modulus of the entries of `u` and `w`), NO two vectors unbiased to
    `{I_6, H}` are orthogonal. -/
theorem h3_tao_orbit_no_orthogonal_pair {R : Type} (F : OrderedRadField R)
    {H : Mat6 (ComplexOver R)} (hOrb : InTaoOrbit F H)
    {d : R} (hd : F.Pos d) {u w : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F (F.mul (rNat F 6) d)) u)
    (hw : IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F (F.mul (rNat F 6) d)) w)
    (horth : IsOrthogonalPair (complexOps F) u w) : False := by
  let ⟨g, p1, p2, d1, d2, hd1, hd2, hH⟩ := hOrb
  let u' := pullVec F g p1 d1 u
  let w' := pullVec F g p1 d1 w
  have hu' := pullVec_unbiased F hd1 hd2 hH hu
  have hw' := pullVec_unbiased F hd1 hd2 hH hw
  have horth' := pullVec_inner6_zero F g p1 hd1 horth
  let ⟨c1, hm1, hs1⟩ := brierley_weigert_completeness F hd hu'
  let ⟨c2, hm2, hs2⟩ := brierley_weigert_completeness F hd hw'
  have hprod0 : cMul F (cMul F (cConj F u'.x0) w'.x0)
      (embedZov F (inner6 zovOps (codeToVec c1) (codeToVec c2))) = cZero F := by
    rw [embedZov_inner6, ← inner6_scaleVec6, ← hs1, ← hs2, inner6_scaleVec6, horth', cMul_zero]
  have hu0ne : cConj F u'.x0 ≠ cZero F := cConj_ne_zero F (fun h0 =>
    rPos_ne_zero F hd ((flat_at6 F hu'.1 .f0).symm.trans (by change cNormSq F u'.x0 = F.zero; rw [h0]; exact cNormSq_zero F)))
  have hw0ne : w'.x0 ≠ cZero F := fun h0 =>
    rPos_ne_zero F hd ((flat_at6 F hw'.1 .f0).symm.trans (by change cNormSq F w'.x0 = F.zero; rw [h0]; exact cNormSq_zero F))
  have hem0 : embedZov F (inner6 zovOps (codeToVec c1) (codeToVec c2)) = cZero F :=
    match cMul_eq_zero F hprod0 with
    | Or.inl hp => match cMul_eq_zero F hp with
      | Or.inl h1 => False.elim (hu0ne h1)
      | Or.inr h2 => False.elim (hw0ne h2)
    | Or.inr h => h
  exact taoVariety90_no_orthogonal_pair (codeToVec c1) (mem_listMap codeToVec hm1)
    (codeToVec c2) (mem_listMap codeToVec hm2) (embedZov_eq_zero F hem0)

/-- **Flagship `(H3) taoNoThird` Theorem**:
    Over every `OrderedRadField R` (in-file model: `radFieldQ`, Section 12), for ANY matrix `H` in
    the full monomial + `Γ = {id, conj, T, †}` equivalence orbit of Tao's `S_6`, NO third mutually
    unbiased basis `M` extending `{I_6, H}` exists. The parameter `d` is the squared modulus
    required of the entries of both `H` and `M`; orbit matrices have unit-modulus entries, so the
    hypothesis can only hold at `d = 1` (`h3_tao_no_third_mub_radQ` is the unit-scale instance over
    the explicit model), and `d` is kept only for uniformity with `h3_tao_orbit_no_orthogonal_pair`. -/
theorem h3_tao_orbit_no_third_mub {R : Type} (F : OrderedRadField R)
    {H : Mat6 (ComplexOver R)} (hOrb : InTaoOrbit F H)
    {d : R} (hd : F.Pos d) (M : Mat6 (ComplexOver R)) :
    ¬ IsCertifiedThreeMubSystem (complexOps F) H M
        (cReal F d) (cReal F (F.mul (rNat F 6) d)) (cReal F (F.mul (rNat F 6) d)) := fun hsys =>
  h3_tao_orbit_no_orthogonal_pair F hOrb hd hsys.2.2.2.2.2.2.2.2.1 hsys.2.2.2.2.2.2.2.2.2.1 hsys.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1

/-! ## 12. Non-Vacuity of `OrderedRadField`: the Explicit Totally Ordered Field `Q(sqrt 3)(sqrt 5)` -/

/-! ### Reflective commutative-semiring normaliser (sparse monomial lists, `rfl`-checked) -/

structure SemiLaws (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  mul  : A → A → A
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  zero_add     : ∀ a, add zero a = a
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  one_mul      : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_zero     : ∀ a, mul a zero = zero

theorem slAdd_zero {A : Type} (S : SemiLaws A) (a : A) : S.add a S.zero = a :=
  (S.add_comm a S.zero).trans (S.zero_add a)

theorem slMul_one {A : Type} (S : SemiLaws A) (a : A) : S.mul a S.one = a :=
  (S.mul_comm a S.one).trans (S.one_mul a)

theorem slZero_mul {A : Type} (S : SemiLaws A) (a : A) : S.mul S.zero a = S.zero :=
  (S.mul_comm S.zero a).trans (S.mul_zero a)

theorem slRight_distrib {A : Type} (S : SemiLaws A) (a b c : A) :
    S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm (S.add a b) c, S.left_distrib, S.mul_comm c a, S.mul_comm c b]

theorem slAdd_left_comm {A : Type} (S : SemiLaws A) (a b c : A) :
    S.add a (S.add b c) = S.add b (S.add a c) := by
  rw [← S.add_assoc, S.add_comm a b, S.add_assoc]

theorem slMul_left_comm {A : Type} (S : SemiLaws A) (a b c : A) :
    S.mul a (S.mul b c) = S.mul b (S.mul a c) := by
  rw [← S.mul_assoc, S.mul_comm a b, S.mul_assoc]

theorem slMul4 {A : Type} (S : SemiLaws A) (a b c d : A) :
    S.mul (S.mul a b) (S.mul c d) = S.mul (S.mul a c) (S.mul b d) := by
  rw [S.mul_assoc a b, S.mul_assoc a c, slMul_left_comm S b c d]

def slNat {A : Type} (S : SemiLaws A) (n : Nat) : A := ringNat S.zero S.one S.add n

theorem slNat_succ {A : Type} (S : SemiLaws A) : (n : Nat) → slNat S (n + 1) = S.add (slNat S n) S.one
  | 0 => (S.zero_add S.one).symm
  | _ + 1 => rfl

theorem slNat_add {A : Type} (S : SemiLaws A) (a : Nat) :
    (b : Nat) → slNat S (a + b) = S.add (slNat S a) (slNat S b)
  | 0 => (slAdd_zero S (slNat S a)).symm
  | b + 1 => by
    change slNat S ((a + b) + 1) = S.add (slNat S a) (slNat S (b + 1))
    rw [slNat_succ, slNat_succ, slNat_add S a b, S.add_assoc]

theorem slNat_mul {A : Type} (S : SemiLaws A) (a : Nat) :
    (b : Nat) → slNat S (a * b) = S.mul (slNat S a) (slNat S b)
  | 0 => (S.mul_zero (slNat S a)).symm
  | b + 1 => by
    have hmul : a * (b + 1) = a * b + a := rfl
    rw [hmul, slNat_add, slNat_succ, S.left_distrib, slMul_one, slNat_mul S a b]

inductive PExpr where
  | var (i : Nat)
  | nat (n : Nat)
  | add (a b : PExpr)
  | mul (a b : PExpr)

def envGet {A : Type} (dflt : A) : List A → Nat → A
  | [] => fun _ => dflt
  | x :: xs => fun i => match i with
    | 0 => x
    | k + 1 => envGet dflt xs k

def pEval {A : Type} (S : SemiLaws A) (env : Nat → A) : PExpr → A
  | .var i => env i
  | .nat n => slNat S n
  | .add a b => S.add (pEval S env a) (pEval S env b)
  | .mul a b => S.mul (pEval S env a) (pEval S env b)

def insVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => match Nat.ble v w with
    | true => v :: w :: ws
    | false => w :: insVar v ws

def mulVars : List Nat → List Nat → List Nat
  | [], ws => ws
  | v :: vs, ws => insVar v (mulVars vs ws)

def varsEval {A : Type} (S : SemiLaws A) (env : Nat → A) : List Nat → A
  | [] => S.one
  | v :: vs => S.mul (env v) (varsEval S env vs)

theorem varsEval_ins {A : Type} (S : SemiLaws A) (env : Nat → A) (v : Nat) :
    (ws : List Nat) → varsEval S env (insVar v ws) = S.mul (env v) (varsEval S env ws)
  | [] => rfl
  | w :: ws => by
    unfold insVar
    cases Nat.ble v w with
    | true => rfl
    | false =>
      change S.mul (env w) (varsEval S env (insVar v ws)) = S.mul (env v) (S.mul (env w) (varsEval S env ws))
      rw [varsEval_ins S env v ws, slMul_left_comm]

theorem varsEval_mul {A : Type} (S : SemiLaws A) (env : Nat → A) :
    (vs ws : List Nat) → varsEval S env (mulVars vs ws) = S.mul (varsEval S env vs) (varsEval S env ws)
  | [], ws => (S.one_mul (varsEval S env ws)).symm
  | v :: vs, ws => by
    change varsEval S env (insVar v (mulVars vs ws)) = S.mul (S.mul (env v) (varsEval S env vs)) (varsEval S env ws)
    rw [varsEval_ins, varsEval_mul S env vs ws, S.mul_assoc]

def eqVars : List Nat → List Nat → Bool
  | [] => fun ws => match ws with
    | [] => true
    | _ :: _ => false
  | v :: vs => fun ws => match ws with
    | [] => false
    | w :: ws' => match Nat.beq v w with
      | true => eqVars vs ws'
      | false => false

theorem eqVars_true : (vs ws : List Nat) → eqVars vs ws = true → vs = ws
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | v :: vs, w :: ws, h => by
    change (match Nat.beq v w with | true => eqVars vs ws | false => false) = true at h
    cases hb : Nat.beq v w with
    | false => rw [hb] at h; exact Bool.noConfusion h
    | true =>
      rw [hb] at h
      rw [natBeq_true v w hb, eqVars_true vs ws h]

def ltVars : List Nat → List Nat → Bool
  | [] => fun ws => match ws with
    | [] => false
    | _ :: _ => true
  | v :: vs => fun ws => match ws with
    | [] => false
    | w :: ws' => match Nat.ble (v + 1) w with
      | true => true
      | false => match Nat.beq v w with
        | true => ltVars vs ws'
        | false => false

def insMono (c : Nat) (vs : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [(c, vs)]
  | (d, ws) :: rest => match eqVars vs ws with
    | true => (c + d, ws) :: rest
    | false => match ltVars vs ws with
      | true => (c, vs) :: (d, ws) :: rest
      | false => (d, ws) :: insMono c vs rest

def monoEval {A : Type} (S : SemiLaws A) (env : Nat → A) (c : Nat) (vs : List Nat) : A :=
  S.mul (slNat S c) (varsEval S env vs)

def polyEval {A : Type} (S : SemiLaws A) (env : Nat → A) : List (Nat × List Nat) → A
  | [] => S.zero
  | (c, vs) :: rest => S.add (monoEval S env c vs) (polyEval S env rest)

theorem polyEval_ins {A : Type} (S : SemiLaws A) (env : Nat → A) (c : Nat) (vs : List Nat) :
    (p : List (Nat × List Nat)) →
    polyEval S env (insMono c vs p) = S.add (monoEval S env c vs) (polyEval S env p)
  | [] => rfl
  | (d, ws) :: rest => by
    unfold insMono
    cases he : eqVars vs ws with
    | true =>
      have hv : vs = ws := eqVars_true vs ws he
      change S.add (monoEval S env (c + d) ws) (polyEval S env rest) =
             S.add (monoEval S env c vs) (S.add (monoEval S env d ws) (polyEval S env rest))
      unfold monoEval
      rw [hv, slNat_add, slRight_distrib, S.add_assoc]
    | false =>
      cases ltVars vs ws with
      | true => rfl
      | false =>
        change S.add (monoEval S env d ws) (polyEval S env (insMono c vs rest)) =
               S.add (monoEval S env c vs) (S.add (monoEval S env d ws) (polyEval S env rest))
        rw [polyEval_ins S env c vs rest, slAdd_left_comm]

def polyAdd : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], q => q
  | (c, vs) :: rest, q => insMono c vs (polyAdd rest q)

theorem polyEval_add {A : Type} (S : SemiLaws A) (env : Nat → A) :
    (p q : List (Nat × List Nat)) →
    polyEval S env (polyAdd p q) = S.add (polyEval S env p) (polyEval S env q)
  | [], q => (S.zero_add (polyEval S env q)).symm
  | (c, vs) :: rest, q => by
    change polyEval S env (insMono c vs (polyAdd rest q)) =
           S.add (S.add (monoEval S env c vs) (polyEval S env rest)) (polyEval S env q)
    rw [polyEval_ins, polyEval_add S env rest q, S.add_assoc]

def mulMonoPoly (c : Nat) (vs : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (d, ws) :: rest => insMono (c * d) (mulVars vs ws) (mulMonoPoly c vs rest)

theorem polyEval_mulMono {A : Type} (S : SemiLaws A) (env : Nat → A) (c : Nat) (vs : List Nat) :
    (q : List (Nat × List Nat)) →
    polyEval S env (mulMonoPoly c vs q) = S.mul (monoEval S env c vs) (polyEval S env q)
  | [] => (S.mul_zero (monoEval S env c vs)).symm
  | (d, ws) :: rest => by
    change polyEval S env (insMono (c * d) (mulVars vs ws) (mulMonoPoly c vs rest)) =
           S.mul (monoEval S env c vs) (S.add (monoEval S env d ws) (polyEval S env rest))
    rw [polyEval_ins, polyEval_mulMono S env c vs rest, S.left_distrib]
    unfold monoEval
    rw [slNat_mul, varsEval_mul,
        slMul4 S (slNat S c) (slNat S d) (varsEval S env vs) (varsEval S env ws)]

def polyMul : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _ => []
  | (c, vs) :: rest, q => polyAdd (mulMonoPoly c vs q) (polyMul rest q)

theorem polyEval_mul {A : Type} (S : SemiLaws A) (env : Nat → A) :
    (p q : List (Nat × List Nat)) →
    polyEval S env (polyMul p q) = S.mul (polyEval S env p) (polyEval S env q)
  | [], q => (slZero_mul S (polyEval S env q)).symm
  | (c, vs) :: rest, q => by
    change polyEval S env (polyAdd (mulMonoPoly c vs q) (polyMul rest q)) =
           S.mul (S.add (monoEval S env c vs) (polyEval S env rest)) (polyEval S env q)
    rw [polyEval_add, polyEval_mulMono, polyEval_mul S env rest q, slRight_distrib]

def pNorm : PExpr → List (Nat × List Nat)
  | .var i => [(1, [i])]
  | .nat n => match n with
    | 0 => []
    | k + 1 => [(k + 1, [])]
  | .add a b => polyAdd (pNorm a) (pNorm b)
  | .mul a b => polyMul (pNorm a) (pNorm b)

theorem pNorm_sound {A : Type} (S : SemiLaws A) (env : Nat → A) :
    (e : PExpr) → polyEval S env (pNorm e) = pEval S env e
  | .var i => by
    change S.add (S.mul (slNat S 1) (S.mul (env i) S.one)) S.zero = env i
    rw [slAdd_zero, slMul_one]
    exact S.one_mul (env i)
  | .nat 0 => rfl
  | .nat (k + 1) => by
    change S.add (S.mul (slNat S (k + 1)) S.one) S.zero = slNat S (k + 1)
    rw [slAdd_zero, slMul_one]
  | .add a b => by
    change polyEval S env (polyAdd (pNorm a) (pNorm b)) = S.add (pEval S env a) (pEval S env b)
    rw [polyEval_add, pNorm_sound S env a, pNorm_sound S env b]
  | .mul a b => by
    change polyEval S env (polyMul (pNorm a) (pNorm b)) = S.mul (pEval S env a) (pEval S env b)
    rw [polyEval_mul, pNorm_sound S env a, pNorm_sound S env b]

/-- Two semiring expressions with the same normal form evaluate to the same value. -/
theorem semi_eq {A : Type} (S : SemiLaws A) (env : Nat → A) (a b : PExpr)
    (h : pNorm a = pNorm b) : pEval S env a = pEval S env b := by
  rw [← pNorm_sound S env a, ← pNorm_sound S env b, h]

theorem natMulAssoc (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (fun t => t + a * b) (natMulAssoc a b c)).trans (natMulAdd a (b * c) b).symm

def natLaws : SemiLaws Nat :=
  ⟨0, 1, Nat.add, Nat.mul, Nat.add_assoc, Nat.add_comm, Nat.zero_add, natMulAssoc, Nat.mul_comm,
   Nat.one_mul, natMulAdd, Nat.mul_zero⟩

/-! ### Raw fractions `(p - m) / (d + 1)` over `Nat` and their reflected polynomial laws -/

structure AOps (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  mul  : A → A → A
  neg  : A → A

def natOps : AOps Nat := ⟨0, 1, Nat.add, Nat.mul, fun x => x⟩
def pOps : AOps PExpr := ⟨.nat 0, .nat 1, .add, .mul, fun x => x⟩

structure Raw (A : Type) where
  p : A
  m : A
  d : A

def rawDen {A : Type} (O : AOps A) (x : Raw A) : A := O.add x.d O.one

def rawAdd {A : Type} (O : AOps A) (x y : Raw A) : Raw A :=
  ⟨O.add (O.mul x.p (rawDen O y)) (O.mul y.p (rawDen O x)),
   O.add (O.mul x.m (rawDen O y)) (O.mul y.m (rawDen O x)),
   O.add (O.add (O.mul x.d y.d) x.d) y.d⟩

def rawNeg {A : Type} (x : Raw A) : Raw A := ⟨x.m, x.p, x.d⟩

def rawMul {A : Type} (O : AOps A) (x y : Raw A) : Raw A :=
  ⟨O.add (O.mul x.p y.p) (O.mul x.m y.m),
   O.add (O.mul x.p y.m) (O.mul x.m y.p),
   O.add (O.add (O.mul x.d y.d) x.d) y.d⟩

def rawL {A : Type} (O : AOps A) (x y : Raw A) : A :=
  O.add (O.mul x.p (rawDen O y)) (O.mul y.m (rawDen O x))

def rawR {A : Type} (O : AOps A) (x y : Raw A) : A :=
  O.add (O.mul y.p (rawDen O x)) (O.mul x.m (rawDen O y))

/-- Equality of the represented rationals by cross-multiplication. -/
def qEqv (x y : Raw Nat) : Prop := rawL natOps x y = rawR natOps x y

def vX : Raw PExpr := ⟨.var 0, .var 1, .var 2⟩
def vY : Raw PExpr := ⟨.var 3, .var 4, .var 5⟩
def vZ : Raw PExpr := ⟨.var 6, .var 7, .var 8⟩

def env3 (x y z : Raw Nat) : Nat → Nat :=
  envGet 0 [x.p, x.m, x.d, y.p, y.m, y.d, z.p, z.m, z.d]

def raw0 : Raw Nat := ⟨0, 0, 0⟩
def raw1 : Raw Nat := ⟨1, 0, 0⟩
def pRaw0 : Raw PExpr := ⟨.nat 0, .nat 0, .nat 0⟩
def pRaw1 : Raw PExpr := ⟨.nat 1, .nat 0, .nat 0⟩

theorem raw_add_assoc (x y z : Raw Nat) :
    qEqv (rawAdd natOps (rawAdd natOps x y) z) (rawAdd natOps x (rawAdd natOps y z)) :=
  semi_eq natLaws (env3 x y z)
    (rawL pOps (rawAdd pOps (rawAdd pOps vX vY) vZ) (rawAdd pOps vX (rawAdd pOps vY vZ)))
    (rawR pOps (rawAdd pOps (rawAdd pOps vX vY) vZ) (rawAdd pOps vX (rawAdd pOps vY vZ))) rfl

theorem raw_add_comm (x y : Raw Nat) : qEqv (rawAdd natOps x y) (rawAdd natOps y x) :=
  semi_eq natLaws (env3 x y raw0)
    (rawL pOps (rawAdd pOps vX vY) (rawAdd pOps vY vX))
    (rawR pOps (rawAdd pOps vX vY) (rawAdd pOps vY vX)) rfl

theorem raw_zero_add (x : Raw Nat) : qEqv (rawAdd natOps raw0 x) x :=
  semi_eq natLaws (env3 x raw0 raw0)
    (rawL pOps (rawAdd pOps pRaw0 vX) vX) (rawR pOps (rawAdd pOps pRaw0 vX) vX) rfl

theorem raw_add_neg (x : Raw Nat) : qEqv (rawAdd natOps x (rawNeg x)) raw0 :=
  semi_eq natLaws (env3 x raw0 raw0)
    (rawL pOps (rawAdd pOps vX (rawNeg vX)) pRaw0) (rawR pOps (rawAdd pOps vX (rawNeg vX)) pRaw0) rfl

theorem raw_mul_assoc (x y z : Raw Nat) :
    qEqv (rawMul natOps (rawMul natOps x y) z) (rawMul natOps x (rawMul natOps y z)) :=
  semi_eq natLaws (env3 x y z)
    (rawL pOps (rawMul pOps (rawMul pOps vX vY) vZ) (rawMul pOps vX (rawMul pOps vY vZ)))
    (rawR pOps (rawMul pOps (rawMul pOps vX vY) vZ) (rawMul pOps vX (rawMul pOps vY vZ))) rfl

theorem raw_mul_comm (x y : Raw Nat) : qEqv (rawMul natOps x y) (rawMul natOps y x) :=
  semi_eq natLaws (env3 x y raw0)
    (rawL pOps (rawMul pOps vX vY) (rawMul pOps vY vX))
    (rawR pOps (rawMul pOps vX vY) (rawMul pOps vY vX)) rfl

theorem raw_one_mul (x : Raw Nat) : qEqv (rawMul natOps raw1 x) x :=
  semi_eq natLaws (env3 x raw0 raw0)
    (rawL pOps (rawMul pOps pRaw1 vX) vX) (rawR pOps (rawMul pOps pRaw1 vX) vX) rfl

theorem raw_left_distrib (x y z : Raw Nat) :
    qEqv (rawMul natOps x (rawAdd natOps y z))
         (rawAdd natOps (rawMul natOps x y) (rawMul natOps x z)) :=
  semi_eq natLaws (env3 x y z)
    (rawL pOps (rawMul pOps vX (rawAdd pOps vY vZ)) (rawAdd pOps (rawMul pOps vX vY) (rawMul pOps vX vZ)))
    (rawR pOps (rawMul pOps vX (rawAdd pOps vY vZ)) (rawAdd pOps (rawMul pOps vX vY) (rawMul pOps vX vZ))) rfl


/-! ### Equivalence, congruence and order of raw fractions -/

theorem qEqv_refl (x : Raw Nat) : qEqv x x := rfl

theorem qEqv_symm {x y : Raw Nat} (h : qEqv x y) : qEqv y x := Eq.symm h

def transC {A : Type} (O : AOps A) (x y z : Raw A) : A :=
  O.add (O.mul (O.mul y.m (rawDen O x)) (rawDen O z)) (O.mul (O.mul y.p (rawDen O z)) (rawDen O x))

theorem qEqv_trans {x y z : Raw Nat} (h1 : qEqv x y) (h2 : qEqv y z) : qEqv x z := by
  have i1 : Nat.add (Nat.mul (rawL natOps x y) (rawDen natOps z)) (Nat.mul (rawL natOps y z) (rawDen natOps x)) =
      Nat.add (Nat.mul (rawL natOps x z) (rawDen natOps y)) (transC natOps x y z) :=
    semi_eq natLaws (env3 x y z)
      (.add (.mul (rawL pOps vX vY) (rawDen pOps vZ)) (.mul (rawL pOps vY vZ) (rawDen pOps vX)))
      (.add (.mul (rawL pOps vX vZ) (rawDen pOps vY)) (transC pOps vX vY vZ)) rfl
  have i2 : Nat.add (Nat.mul (rawR natOps x y) (rawDen natOps z)) (Nat.mul (rawR natOps y z) (rawDen natOps x)) =
      Nat.add (Nat.mul (rawR natOps x z) (rawDen natOps y)) (transC natOps x y z) :=
    semi_eq natLaws (env3 x y z)
      (.add (.mul (rawR pOps vX vY) (rawDen pOps vZ)) (.mul (rawR pOps vY vZ) (rawDen pOps vX)))
      (.add (.mul (rawR pOps vX vZ) (rawDen pOps vY)) (transC pOps vX vY vZ)) rfl
  have e1 : rawL natOps x y = rawR natOps x y := h1
  have e2 : rawL natOps y z = rawR natOps y z := h2
  rw [e1, e2] at i1
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos y.d) (natAddRightCancel _ _ _ (i1.symm.trans i2))

def vW : Raw PExpr := ⟨.var 9, .var 10, .var 11⟩

def env4 (x y z w : Raw Nat) : Nat → Nat :=
  envGet 0 [x.p, x.m, x.d, y.p, y.m, y.d, z.p, z.m, z.d, w.p, w.m, w.d]

theorem raw_add_congr {x y x' y' : Raw Nat} (hx : qEqv x x') (hy : qEqv y y') :
    qEqv (rawAdd natOps x y) (rawAdd natOps x' y') := by
  have i1 : rawL natOps (rawAdd natOps x y) (rawAdd natOps x' y') =
      Nat.add (Nat.mul (rawL natOps x x') (Nat.mul (rawDen natOps y) (rawDen natOps y')))
              (Nat.mul (rawL natOps y y') (Nat.mul (rawDen natOps x) (rawDen natOps x'))) :=
    semi_eq natLaws (env4 x y x' y')
      (rawL pOps (rawAdd pOps vX vY) (rawAdd pOps vZ vW))
      (.add (.mul (rawL pOps vX vZ) (.mul (rawDen pOps vY) (rawDen pOps vW)))
            (.mul (rawL pOps vY vW) (.mul (rawDen pOps vX) (rawDen pOps vZ)))) rfl
  have i2 : rawR natOps (rawAdd natOps x y) (rawAdd natOps x' y') =
      Nat.add (Nat.mul (rawR natOps x x') (Nat.mul (rawDen natOps y) (rawDen natOps y')))
              (Nat.mul (rawR natOps y y') (Nat.mul (rawDen natOps x) (rawDen natOps x'))) :=
    semi_eq natLaws (env4 x y x' y')
      (rawR pOps (rawAdd pOps vX vY) (rawAdd pOps vZ vW))
      (.add (.mul (rawR pOps vX vZ) (.mul (rawDen pOps vY) (rawDen pOps vW)))
            (.mul (rawR pOps vY vW) (.mul (rawDen pOps vX) (rawDen pOps vZ)))) rfl
  have e1 : rawL natOps x x' = rawR natOps x x' := hx
  have e2 : rawL natOps y y' = rawR natOps y y' := hy
  rw [e1, e2] at i1
  exact i1.trans i2.symm

theorem raw_mul_congr_left {x x' : Raw Nat} (y : Raw Nat) (hx : qEqv x x') :
    qEqv (rawMul natOps x y) (rawMul natOps x' y) := by
  have i1 : rawL natOps (rawMul natOps x y) (rawMul natOps x' y) =
      Nat.add (Nat.mul (Nat.mul y.p (rawDen natOps y)) (rawL natOps x x'))
              (Nat.mul (Nat.mul y.m (rawDen natOps y)) (rawR natOps x x')) :=
    semi_eq natLaws (env3 x y x')
      (rawL pOps (rawMul pOps vX vY) (rawMul pOps vZ vY))
      (.add (.mul (.mul vY.p (rawDen pOps vY)) (rawL pOps vX vZ))
            (.mul (.mul vY.m (rawDen pOps vY)) (rawR pOps vX vZ))) rfl
  have i2 : rawR natOps (rawMul natOps x y) (rawMul natOps x' y) =
      Nat.add (Nat.mul (Nat.mul y.p (rawDen natOps y)) (rawR natOps x x'))
              (Nat.mul (Nat.mul y.m (rawDen natOps y)) (rawL natOps x x')) :=
    semi_eq natLaws (env3 x y x')
      (rawR pOps (rawMul pOps vX vY) (rawMul pOps vZ vY))
      (.add (.mul (.mul vY.p (rawDen pOps vY)) (rawR pOps vX vZ))
            (.mul (.mul vY.m (rawDen pOps vY)) (rawL pOps vX vZ))) rfl
  have e1 : rawL natOps x x' = rawR natOps x x' := hx
  rw [e1] at i1 i2
  exact i1.trans i2.symm

theorem raw_mul_congr {x y x' y' : Raw Nat} (hx : qEqv x x') (hy : qEqv y y') :
    qEqv (rawMul natOps x y) (rawMul natOps x' y') :=
  qEqv_trans (raw_mul_congr_left y hx)
    (qEqv_trans (raw_mul_comm x' y)
      (qEqv_trans (raw_mul_congr_left x' hy) (raw_mul_comm y' x')))

def qPos (x : Raw Nat) : Prop := x.m < x.p

theorem qPos_congr {x y : Raw Nat} (h : qEqv x y) (hx : qPos x) : qPos y := by
  cases Nat.lt_or_ge y.m y.p with
  | inl hlt => exact hlt
  | inr hge =>
    have e : x.p * (y.d + 1) + y.m * (x.d + 1) = y.p * (x.d + 1) + x.m * (y.d + 1) := h
    have h1 : y.p * (x.d + 1) ≤ y.m * (x.d + 1) := Nat.mul_le_mul_right (x.d + 1) hge
    have h2 : x.m * (y.d + 1) < x.p * (y.d + 1) := Nat.mul_lt_mul_of_pos_right hx (Nat.succ_pos y.d)
    have h3 : y.p * (x.d + 1) + x.m * (y.d + 1) < y.m * (x.d + 1) + x.p * (y.d + 1) :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) (Nat.add_lt_add_left h2 _)
    rw [Nat.add_comm (y.m * (x.d + 1)), e] at h3
    exact False.elim (Nat.lt_irrefl _ h3)

theorem raw_pos_add {x y : Raw Nat} (hx : qPos x) (hy : qPos y) : qPos (rawAdd natOps x y) :=
  Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hx (Nat.succ_pos y.d))
    (Nat.mul_lt_mul_of_pos_right hy (Nat.succ_pos x.d))

theorem raw_pos_mul {x y : Raw Nat} (hx : qPos x) (hy : qPos y) : qPos (rawMul natOps x y) := by
  cases x with
  | mk p m d =>
    cases y with
    | mk p' m' d' =>
      have ⟨a, ha⟩ := Nat.le.dest hx
      have ⟨b, hb⟩ := Nat.le.dest hy
      have ha' : m + 1 + a = p := ha
      have hb' : m' + 1 + b = p' := hb
      subst ha'
      subst hb'
      have id1 : (m + 1 + a) * (m' + 1 + b) + m * m' =
          ((m + 1 + a) * m' + m * (m' + 1 + b)) + (a + 1) * (b + 1) :=
        semi_eq natLaws (envGet 0 [m, a, m', b])
          (.add (.mul (.add (.add (.var 0) (.nat 1)) (.var 1)) (.add (.add (.var 2) (.nat 1)) (.var 3)))
                (.mul (.var 0) (.var 2)))
          (.add (.add (.mul (.add (.add (.var 0) (.nat 1)) (.var 1)) (.var 2))
                      (.mul (.var 0) (.add (.add (.var 2) (.nat 1)) (.var 3))))
                (.mul (.add (.var 1) (.nat 1)) (.add (.var 3) (.nat 1)))) rfl
      show (m + 1 + a) * m' + m * (m' + 1 + b) < (m + 1 + a) * (m' + 1 + b) + m * m'
      rw [id1]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))

theorem natSubEq {a b k : Nat} (h : a + k = b) : b - a = k := by
  have h1 : a + (b - a) = b := nat_add_sub_of_le (Nat.le.intro h)
  have h2 : (b - a) + a = k + a := by rw [Nat.add_comm (b - a) a, Nat.add_comm k a, h1, h]
  exact natAddRightCancel a _ _ h2

def rawInv (x : Raw Nat) : Raw Nat :=
  if x.m < x.p then ⟨x.d + 1, 0, x.p - x.m - 1⟩
  else if x.p < x.m then ⟨0, x.d + 1, x.m - x.p - 1⟩
  else ⟨0, 0, 0⟩

theorem raw_mul_inv {x : Raw Nat} (h : x.p ≠ x.m) : qEqv (rawMul natOps x (rawInv x)) raw1 := by
  cases x with
  | mk p m d =>
    have hne : p ≠ m := h
    cases Nat.lt_trichotomy m p with
    | inl hlt =>
      have ⟨j, hj⟩ := Nat.le.dest hlt
      have hj' : m + 1 + j = p := hj
      subst hj'
      have hlt' : m < m + 1 + j := hlt
      have hs : m + 1 + j - m - 1 = j := by
        rw [natSubEq (Nat.add_assoc m 1 j).symm, natSubEq (rfl : 1 + j = 1 + j)]
      show qEqv (rawMul natOps ⟨m + 1 + j, m, d⟩
        (if m < m + 1 + j then ⟨d + 1, 0, m + 1 + j - m - 1⟩
         else if m + 1 + j < m then ⟨0, d + 1, m - (m + 1 + j) - 1⟩ else ⟨0, 0, 0⟩)) raw1
      rw [iteTrue0 hlt', hs]
      exact semi_eq natLaws (envGet 0 [m, j, d])
        (rawL pOps (rawMul pOps ⟨.add (.add (.var 0) (.nat 1)) (.var 1), .var 0, .var 2⟩
                                ⟨.add (.var 2) (.nat 1), .nat 0, .var 1⟩) pRaw1)
        (rawR pOps (rawMul pOps ⟨.add (.add (.var 0) (.nat 1)) (.var 1), .var 0, .var 2⟩
                                ⟨.add (.var 2) (.nat 1), .nat 0, .var 1⟩) pRaw1) rfl
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq.symm)
      | inr hgt =>
        have ⟨j, hj⟩ := Nat.le.dest hgt
        have hj' : p + 1 + j = m := hj
        subst hj'
        have hgt' : p < p + 1 + j := hgt
        have hs : p + 1 + j - p - 1 = j := by
          rw [natSubEq (Nat.add_assoc p 1 j).symm, natSubEq (rfl : 1 + j = 1 + j)]
        show qEqv (rawMul natOps ⟨p, p + 1 + j, d⟩
          (if p + 1 + j < p then ⟨d + 1, 0, p - (p + 1 + j) - 1⟩
           else if p < p + 1 + j then ⟨0, d + 1, p + 1 + j - p - 1⟩ else ⟨0, 0, 0⟩)) raw1
        rw [iteFalse0 (Nat.lt_asymm hgt'), iteTrue0 hgt', hs]
        exact semi_eq natLaws (envGet 0 [p, j, d])
          (rawL pOps (rawMul pOps ⟨.var 0, .add (.add (.var 0) (.nat 1)) (.var 1), .var 2⟩
                                  ⟨.nat 0, .add (.var 2) (.nat 1), .var 1⟩) pRaw1)
          (rawR pOps (rawMul pOps ⟨.var 0, .add (.add (.var 0) (.nat 1)) (.var 1), .var 2⟩
                                  ⟨.nat 0, .add (.var 2) (.nat 1), .var 1⟩) pRaw1) rfl

/-! ### Canonical representatives: subtractive Stern–Brocot reduction (no `gcd`, no division) -/

def sbReduce : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (1, 1)
  | f + 1, n, d =>
    if n = d then (1, 1)
    else if n < d then
      match sbReduce f n (d - n) with
      | (a, b) => (a, b + a)
    else
      match sbReduce f (n - d) d with
      | (a, b) => (a + b, b)

theorem sbReduce_diag : (f n : Nat) → sbReduce f n n = (1, 1)
  | 0, _ => rfl
  | f + 1, n => by
    unfold sbReduce
    exact iteTrue0 rfl _ _

theorem natSubPos {a b : Nat} (h : a < b) : 0 < b - a :=
  Nat.pos_of_ne_zero (fun h0 => by
    have hk := nat_add_sub_of_le (Nat.le_of_lt h)
    rw [h0] at hk
    have hab : a = b := hk
    exact Nat.ne_of_lt h hab)

theorem natLeOfAddLe {n d f : Nat} (hn : 0 < n) (h : n + d ≤ f + 3) : d ≤ f + 2 := by
  have h1 : 1 + d ≤ n + d := Nat.add_le_add_right hn d
  have h2 : d + 1 ≤ f + 3 := Nat.add_comm 1 d ▸ Nat.le_trans h1 h
  exact Nat.le_of_succ_le_succ h2

theorem sbReduce_sound : (f n d : Nat) → 0 < n → 0 < d → n + d ≤ f + 2 →
    0 < (sbReduce f n d).1 ∧ 0 < (sbReduce f n d).2 ∧
    (sbReduce f n d).1 * d = n * (sbReduce f n d).2
  | 0, n, d, hn, hd, hf => by
    have hn1 : n = 1 :=
      Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hd n) hf)) hn
    have hd1 : d = 1 := by
      have h1 : 1 + d ≤ 0 + 2 := Nat.le_trans (Nat.add_le_add_right hn d) hf
      rw [Nat.add_comm 1 d] at h1
      exact Nat.le_antisymm (Nat.le_of_succ_le_succ h1) hd
    subst hn1
    subst hd1
    exact ⟨Nat.succ_pos 0, Nat.succ_pos 0, rfl⟩
  | f + 1, n, d, hn, hd, hf => by
    unfold sbReduce
    cases Nat.decEq n d with
    | isTrue h =>
      rw [iteTrue0 h]
      exact ⟨Nat.succ_pos 0, Nat.succ_pos 0, by rw [h, Nat.one_mul, Nat.mul_one]⟩
    | isFalse h =>
      rw [iteFalse0 h]
      cases Nat.lt_or_ge n d with
      | inl hlt =>
        rw [iteTrue0 hlt]
        have hk : n + (d - n) = d := nat_add_sub_of_le (Nat.le_of_lt hlt)
        have ih := sbReduce_sound f n (d - n) hn (natSubPos hlt)
          (by rw [hk]; exact natLeOfAddLe hn hf)
        cases hr : sbReduce f n (d - n) with
        | mk a b =>
          rw [hr] at ih
          have h3 : a * (d - n) = n * b := ih.2.2
          have e1 : a * n + a * (d - n) = a * d := by rw [← Nat.mul_add, hk]
          refine ⟨ih.1, Nat.lt_of_lt_of_le ih.2.1 (Nat.le_add_right b a), ?_⟩
          show a * d = n * (b + a)
          rw [← e1, h3, Nat.mul_add n b a, Nat.mul_comm a n]
          exact Nat.add_comm _ _
      | inr hge =>
        rw [iteFalse0 (Nat.not_lt_of_ge hge)]
        have hdn : d < n := Nat.lt_of_le_of_ne hge (fun e => h e.symm)
        have hk : d + (n - d) = n := nat_add_sub_of_le hge
        have ih := sbReduce_sound f (n - d) d (natSubPos hdn) hd
          (by rw [Nat.add_comm, hk]; exact natLeOfAddLe hd (Nat.add_comm n d ▸ hf))
        cases hr : sbReduce f (n - d) d with
        | mk a b =>
          rw [hr] at ih
          have h3 : a * d = (n - d) * b := ih.2.2
          refine ⟨Nat.lt_of_lt_of_le ih.1 (Nat.le_add_right a b), ih.2.1, ?_⟩
          show (a + b) * d = n * b
          rw [natAddMul, h3, Nat.mul_comm b d, ← natAddMul, Nat.add_comm (n - d) d, hk]

theorem sbCross {n d n' d' k k' : Nat} (h : n * d' = n' * d) (hk : n + k = d) (hk' : n' + k' = d') :
    n * k' = n' * k := by
  rw [← hk, ← hk', Nat.mul_add, Nat.mul_add, Nat.mul_comm n' n] at h
  exact natAddRightCancel (n * n') _ _
    (by rw [Nat.add_comm (n * k'), Nat.add_comm (n' * k)]; exact h)

theorem sbLt {n d n' d' : Nat} (h : n * d' = n' * d) (hn' : 0 < n') (hlt : n < d) : n' < d' := by
  cases Nat.lt_or_ge n' d' with
  | inl h1 => exact h1
  | inr h1 =>
    have h2 : n * d' ≤ n * n' := Nat.mul_le_mul_left n h1
    have h3 : n' * n < n' * d := Nat.mul_lt_mul_of_pos_left hlt hn'
    have h4 : n * d' < n' * d := Nat.lt_of_le_of_lt h2 (Nat.mul_comm n n' ▸ h3)
    rw [h] at h4
    exact False.elim (Nat.lt_irrefl _ h4)

theorem sbReduce_canon : (f f' n d n' d' : Nat) → 0 < n → 0 < d → 0 < n' → 0 < d' →
    n + d ≤ f + 2 → n' + d' ≤ f' + 2 → n * d' = n' * d → sbReduce f n d = sbReduce f' n' d'
  | 0, f', n, d, n', d', hn, hd, _, _, hf, _, h => by
    have hn1 : n = 1 :=
      Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hd n) hf)) hn
    have hd1 : d = 1 := by
      have h1 : 1 + d ≤ 0 + 2 := Nat.le_trans (Nat.add_le_add_right hn d) hf
      rw [Nat.add_comm 1 d] at h1
      exact Nat.le_antisymm (Nat.le_of_succ_le_succ h1) hd
    subst hn1
    subst hd1
    rw [Nat.one_mul, Nat.mul_one] at h
    rw [h, sbReduce_diag f' n']
    rfl
  | f + 1, f', n, d, n', d', hn, hd, hn', hd', hf, hf', h => by
    cases Nat.lt_trichotomy n d with
    | inl hlt =>
      have hlt' : n' < d' := sbLt h hn' hlt
      cases f' with
      | zero =>
        have h3 : 1 + 2 ≤ 0 + 2 :=
          Nat.le_trans (Nat.add_le_add hn' (Nat.le_trans (Nat.succ_le_succ hn') (Nat.succ_le_of_lt hlt'))) hf'
        exact absurd h3 (by decide)
      | succ g =>
        have hk : n + (d - n) = d := nat_add_sub_of_le (Nat.le_of_lt hlt)
        have hk' : n' + (d' - n') = d' := nat_add_sub_of_le (Nat.le_of_lt hlt')
        have ih := sbReduce_canon f g n (d - n) n' (d' - n') hn (natSubPos hlt) hn' (natSubPos hlt')
          (by rw [hk]; exact natLeOfAddLe hn hf) (by rw [hk']; exact natLeOfAddLe hn' hf')
          (sbCross h hk hk')
        unfold sbReduce
        rw [iteFalse0 (Nat.ne_of_lt hlt), iteTrue0 hlt, iteFalse0 (Nat.ne_of_lt hlt'), iteTrue0 hlt', ih]
    | inr hrest =>
      cases hrest with
      | inl heq =>
        subst heq
        have he : d' = n' := Nat.eq_of_mul_eq_mul_left hn (h.trans (Nat.mul_comm n' n))
        rw [he, sbReduce_diag, sbReduce_diag]
      | inr hgt =>
        have h' : d * n' = d' * n := (Nat.mul_comm d n').trans (h.symm.trans (Nat.mul_comm n d'))
        have hgt' : d' < n' := sbLt h' hd' hgt
        cases f' with
        | zero =>
          have h3 : 1 + 2 ≤ 0 + 2 :=
            Nat.le_trans (Nat.add_le_add hd' (Nat.le_trans (Nat.succ_le_succ hd') (Nat.succ_le_of_lt hgt')))
              (Nat.add_comm n' d' ▸ hf')
          exact absurd h3 (by decide)
        | succ g =>
          have hk : d + (n - d) = n := nat_add_sub_of_le (Nat.le_of_lt hgt)
          have hk' : d' + (n' - d') = n' := nat_add_sub_of_le (Nat.le_of_lt hgt')
          have hx : (n - d) * d' = (n' - d') * d :=
            (Nat.mul_comm (n - d) d').trans ((sbCross h' hk hk').symm.trans (Nat.mul_comm d (n' - d')))
          have ih := sbReduce_canon f g (n - d) d (n' - d') d' (natSubPos hgt) hd (natSubPos hgt') hd'
            (by rw [Nat.add_comm, hk]; exact natLeOfAddLe hd (Nat.add_comm n d ▸ hf))
            (by rw [Nat.add_comm, hk']; exact natLeOfAddLe hd' (Nat.add_comm n' d' ▸ hf'))
            hx
          unfold sbReduce
          rw [iteFalse0 (Nat.ne_of_gt hgt), iteFalse0 (Nat.lt_asymm hgt),
              iteFalse0 (Nat.ne_of_gt hgt'), iteFalse0 (Nat.lt_asymm hgt'), ih]

def qNormPMD (p m d : Nat) : Raw Nat :=
  if p = m then ⟨0, 0, 0⟩
  else if m < p then
    match sbReduce (p + d) (p - m) (d + 1) with
    | (a, b) => ⟨a, 0, b - 1⟩
  else
    match sbReduce (m + d) (m - p) (d + 1) with
    | (a, b) => ⟨0, a, b - 1⟩

/-- Canonical representative of a raw fraction: sign-normalised and in lowest terms. -/
def qNormRaw (x : Raw Nat) : Raw Nat := qNormPMD x.p x.m x.d

theorem sbFuel (p m d : Nat) : (p - m) + (d + 1) ≤ (p + d) + 2 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.sub_le p m) (d + 1)) (Nat.le_succ (p + d + 1))

theorem sbFuelAdd (m k d : Nat) : k + (d + 1) ≤ (m + k + d) + 2 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left k m) (d + 1)) (Nat.le_succ (m + k + d + 1))

theorem qNorm_eqv (x : Raw Nat) : qEqv (qNormRaw x) x := by
  cases x with
  | mk p m d =>
    show qEqv (qNormPMD p m d) ⟨p, m, d⟩
    unfold qNormPMD
    cases Nat.lt_trichotomy m p with
    | inl hlt =>
      rw [iteFalse0 (Nat.ne_of_gt hlt), iteTrue0 hlt]
      have hk : m + (p - m) = p := nat_add_sub_of_le (Nat.le_of_lt hlt)
      have hs := sbReduce_sound (p + d) (p - m) (d + 1) (natSubPos hlt) (Nat.succ_pos d) (sbFuel p m d)
      cases hr : sbReduce (p + d) (p - m) (d + 1) with
      | mk a b =>
        rw [hr] at hs
        have hb : b - 1 + 1 = b := (Nat.add_comm (b - 1) 1).trans (nat_add_sub_of_le hs.2.1)
        have h3 : a * (d + 1) = (p - m) * b := hs.2.2
        show a * (d + 1) + m * (b - 1 + 1) = p * (b - 1 + 1) + 0 * (d + 1)
        rw [hb, h3, Nat.zero_mul, Nat.add_zero, ← natAddMul, Nat.add_comm (p - m) m, hk]
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [iteTrue0 heq.symm]
        show 0 * (d + 1) + m * (0 + 1) = p * (0 + 1) + 0 * (d + 1)
        rw [heq]
        exact Nat.add_comm _ _
      | inr hgt =>
        rw [iteFalse0 (Nat.ne_of_lt hgt), iteFalse0 (Nat.lt_asymm hgt)]
        have hk : p + (m - p) = m := nat_add_sub_of_le (Nat.le_of_lt hgt)
        have hs := sbReduce_sound (m + d) (m - p) (d + 1) (natSubPos hgt) (Nat.succ_pos d) (sbFuel m p d)
        cases hr : sbReduce (m + d) (m - p) (d + 1) with
        | mk a b =>
          rw [hr] at hs
          have hb : b - 1 + 1 = b := (Nat.add_comm (b - 1) 1).trans (nat_add_sub_of_le hs.2.1)
          have h3 : a * (d + 1) = (m - p) * b := hs.2.2
          show 0 * (d + 1) + m * (b - 1 + 1) = p * (b - 1 + 1) + a * (d + 1)
          rw [hb, h3, Nat.zero_mul, Nat.zero_add, ← natAddMul, hk]

theorem qNorm_canon {x y : Raw Nat} (h : qEqv x y) : qNormRaw x = qNormRaw y := by
  cases x with
  | mk p m d =>
    cases y with
    | mk p' m' d' =>
      have e : p * (d' + 1) + m' * (d + 1) = p' * (d + 1) + m * (d' + 1) := h
      show qNormPMD p m d = qNormPMD p' m' d'
      unfold qNormPMD
      cases Nat.lt_trichotomy m p with
      | inl hlt =>
        have ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
        subst hk
        have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0] at hlt; exact Nat.lt_irrefl m hlt)
        rw [natAddMul, Nat.add_assoc, Nat.add_comm (m * (d' + 1))] at e
        have star : k * (d' + 1) + m' * (d + 1) = p' * (d + 1) := natAddRightCancel (m * (d' + 1)) _ _ e
        have hlt' : m' < p' := by
          cases Nat.lt_or_ge m' p' with
          | inl h1 => exact h1
          | inr h1 =>
            have h2 : p' * (d + 1) ≤ m' * (d + 1) := Nat.mul_le_mul_right (d + 1) h1
            have h3 : m' * (d + 1) < k * (d' + 1) + m' * (d + 1) :=
              Nat.lt_add_of_pos_left (Nat.mul_pos hkpos (Nat.succ_pos d'))
            rw [star] at h3
            exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 h2))
        have ⟨k', hk'⟩ := Nat.le.dest (Nat.le_of_lt hlt')
        subst hk'
        rw [natAddMul, Nat.add_comm (m' * (d + 1)) (k' * (d + 1))] at star
        have hx : k * (d' + 1) = k' * (d + 1) := natAddRightCancel (m' * (d + 1)) _ _ star
        have hk'pos : 0 < k' := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0] at hlt'; exact Nat.lt_irrefl m' hlt')
        have hs1 : m + k - m = k := natSubEq rfl
        have hs2 : m' + k' - m' = k' := natSubEq rfl
        rw [iteFalse0 (Nat.ne_of_gt hlt), iteTrue0 hlt, iteFalse0 (Nat.ne_of_gt hlt'), iteTrue0 hlt', hs1, hs2,
            sbReduce_canon (m + k + d) (m' + k' + d') k (d + 1) k' (d' + 1) hkpos (Nat.succ_pos d)
              hk'pos (Nat.succ_pos d') (sbFuelAdd m k d) (sbFuelAdd m' k' d') hx]
      | inr hrest =>
        cases hrest with
        | inl heq =>
          subst heq
          have e2 : m' * (d + 1) + m * (d' + 1) = p' * (d + 1) + m * (d' + 1) :=
            (Nat.add_comm _ _).trans e
          have e3 : m' = p' :=
            Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (natAddRightCancel (m * (d' + 1)) _ _ e2)
          rw [iteTrue0 rfl, iteTrue0 e3.symm]
        | inr hgt =>
          have ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hgt)
          subst hk
          have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by
            rw [h0] at hgt; exact Nat.lt_irrefl p hgt)
          rw [natAddMul, ← Nat.add_assoc, Nat.add_comm (p * (d' + 1)) (m' * (d + 1)),
              Nat.add_comm (p' * (d + 1)) (p * (d' + 1)), Nat.add_assoc (p * (d' + 1)),
              Nat.add_comm (p * (d' + 1)) (p' * (d + 1) + k * (d' + 1))] at e
          have star : m' * (d + 1) = p' * (d + 1) + k * (d' + 1) := natAddRightCancel (p * (d' + 1)) _ _ e
          have hgt' : p' < m' := by
            cases Nat.lt_or_ge p' m' with
            | inl h1 => exact h1
            | inr h1 =>
              have h2 : m' * (d + 1) ≤ p' * (d + 1) := Nat.mul_le_mul_right (d + 1) h1
              have h3 : p' * (d + 1) < p' * (d + 1) + k * (d' + 1) :=
                Nat.lt_add_of_pos_right (Nat.mul_pos hkpos (Nat.succ_pos d'))
              rw [← star] at h3
              exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 h2))
          have ⟨k', hk'⟩ := Nat.le.dest (Nat.le_of_lt hgt')
          subst hk'
          rw [natAddMul, Nat.add_comm (p' * (d + 1)) (k' * (d + 1)),
              Nat.add_comm (p' * (d + 1)) (k * (d' + 1))] at star
          have hx : k * (d' + 1) = k' * (d + 1) := (natAddRightCancel (p' * (d + 1)) _ _ star).symm
          have hk'pos : 0 < k' := Nat.pos_of_ne_zero (fun h0 => by
            rw [h0] at hgt'; exact Nat.lt_irrefl p' hgt')
          have hs1 : p + k - p = k := natSubEq rfl
          have hs2 : p' + k' - p' = k' := natSubEq rfl
          rw [iteFalse0 (Nat.ne_of_lt hgt), iteFalse0 (Nat.lt_asymm hgt),
              iteFalse0 (Nat.ne_of_lt hgt'), iteFalse0 (Nat.lt_asymm hgt'), hs1, hs2,
              sbReduce_canon (p + k + d) (p' + k' + d') k (d + 1) k' (d' + 1) hkpos (Nat.succ_pos d)
                hk'pos (Nat.succ_pos d') (sbFuelAdd p k d) (sbFuelAdd p' k' d') hx]

theorem qNorm_idem (x : Raw Nat) : qNormRaw (qNormRaw x) = qNormRaw x :=
  qNorm_canon (qNorm_eqv x)

/-! ### The canonical totally ordered field of rationals `Qc` -/

abbrev Qc : Type := { x : Raw Nat // qNormRaw x = x }

def qcOf (x : Raw Nat) : Qc := ⟨qNormRaw x, qNorm_idem x⟩

theorem qcOf_congr {x y : Raw Nat} (h : qEqv x y) : qcOf x = qcOf y := Subtype.ext (qNorm_canon h)

theorem qcOf_val (a : Qc) : qcOf a.1 = a := Subtype.ext a.2

theorem qEqv_of_qcOf_eq {x y : Raw Nat} (h : qcOf x = qcOf y) : qEqv x y := by
  have hv : qNormRaw x = qNormRaw y := congrArg Subtype.val h
  have h2 : qEqv (qNormRaw x) y := by rw [hv]; exact qNorm_eqv y
  exact qEqv_trans (qEqv_symm (qNorm_eqv x)) h2

theorem qNorm_zero_of_eq {x : Raw Nat} (h : x.p = x.m) : qNormRaw x = raw0 := by
  cases x with
  | mk p m d =>
    have h' : p = m := h
    show qNormPMD p m d = raw0
    unfold qNormPMD
    rw [iteTrue0 h']
    rfl

def qcZero : Qc := qcOf raw0
def qcOne : Qc := qcOf raw1
def qcAdd (a b : Qc) : Qc := qcOf (rawAdd natOps a.1 b.1)
def qcNeg (a : Qc) : Qc := qcOf (rawNeg a.1)
def qcMul (a b : Qc) : Qc := qcOf (rawMul natOps a.1 b.1)
def qcInv (a : Qc) : Qc := qcOf (rawInv a.1)
def qcPos (a : Qc) : Prop := qPos a.1

theorem qc_add_assoc (a b c : Qc) : qcAdd (qcAdd a b) c = qcAdd a (qcAdd b c) :=
  qcOf_congr (qEqv_trans (raw_add_congr (qNorm_eqv (rawAdd natOps a.1 b.1)) (qEqv_refl c.1))
    (qEqv_trans (raw_add_assoc a.1 b.1 c.1)
      (raw_add_congr (qEqv_refl a.1) (qEqv_symm (qNorm_eqv (rawAdd natOps b.1 c.1))))))

theorem qc_add_comm (a b : Qc) : qcAdd a b = qcAdd b a := qcOf_congr (raw_add_comm a.1 b.1)

theorem qc_zero_add (a : Qc) : qcAdd qcZero a = a :=
  (qcOf_congr (qEqv_trans (raw_add_congr (qNorm_eqv raw0) (qEqv_refl a.1)) (raw_zero_add a.1))).trans
    (qcOf_val a)

theorem qc_add_neg (a : Qc) : qcAdd a (qcNeg a) = qcZero :=
  qcOf_congr (qEqv_trans (raw_add_congr (qEqv_refl a.1) (qNorm_eqv (rawNeg a.1))) (raw_add_neg a.1))

theorem qc_mul_assoc (a b c : Qc) : qcMul (qcMul a b) c = qcMul a (qcMul b c) :=
  qcOf_congr (qEqv_trans (raw_mul_congr (qNorm_eqv (rawMul natOps a.1 b.1)) (qEqv_refl c.1))
    (qEqv_trans (raw_mul_assoc a.1 b.1 c.1)
      (raw_mul_congr (qEqv_refl a.1) (qEqv_symm (qNorm_eqv (rawMul natOps b.1 c.1))))))

theorem qc_mul_comm (a b : Qc) : qcMul a b = qcMul b a := qcOf_congr (raw_mul_comm a.1 b.1)

theorem qc_one_mul (a : Qc) : qcMul qcOne a = a :=
  (qcOf_congr (qEqv_trans (raw_mul_congr (qNorm_eqv raw1) (qEqv_refl a.1)) (raw_one_mul a.1))).trans
    (qcOf_val a)

theorem qc_left_distrib (a b c : Qc) : qcMul a (qcAdd b c) = qcAdd (qcMul a b) (qcMul a c) :=
  qcOf_congr (qEqv_trans (raw_mul_congr (qEqv_refl a.1) (qNorm_eqv (rawAdd natOps b.1 c.1)))
    (qEqv_trans (raw_left_distrib a.1 b.1 c.1)
      (raw_add_congr (qEqv_symm (qNorm_eqv (rawMul natOps a.1 b.1)))
                     (qEqv_symm (qNorm_eqv (rawMul natOps a.1 c.1))))))

theorem qc_eq_zero_of_raw {a : Qc} (h : a.1.p = a.1.m) : a = qcZero :=
  Subtype.ext ((a.2.symm.trans (qNorm_zero_of_eq h)).trans (qNorm_zero_of_eq (x := raw0) rfl).symm)

theorem qc_mul_inv {a : Qc} (h : a ≠ qcZero) : qcMul a (qcInv a) = qcOne :=
  qcOf_congr (qEqv_trans (raw_mul_congr (qEqv_refl a.1) (qNorm_eqv (rawInv a.1)))
    (raw_mul_inv (fun he => h (qc_eq_zero_of_raw he))))

theorem qc_pos_one : qcPos qcOne := qPos_congr (qEqv_symm (qNorm_eqv raw1)) (Nat.succ_pos 0)

theorem qc_not_pos_zero : ¬ qcPos qcZero :=
  fun h => Nat.lt_irrefl 0 (qPos_congr (qNorm_eqv raw0) h)

theorem qc_pos_add {a b : Qc} (ha : qcPos a) (hb : qcPos b) : qcPos (qcAdd a b) :=
  qPos_congr (qEqv_symm (qNorm_eqv (rawAdd natOps a.1 b.1))) (raw_pos_add ha hb)

theorem qc_pos_mul {a b : Qc} (ha : qcPos a) (hb : qcPos b) : qcPos (qcMul a b) :=
  qPos_congr (qEqv_symm (qNorm_eqv (rawMul natOps a.1 b.1))) (raw_pos_mul ha hb)

theorem qc_trichotomy (a : Qc) : a = qcZero ∨ qcPos a ∨ qcPos (qcNeg a) :=
  match Nat.lt_trichotomy a.1.m a.1.p with
  | Or.inl hlt => Or.inr (Or.inl hlt)
  | Or.inr (Or.inl heq) => Or.inl (qc_eq_zero_of_raw heq.symm)
  | Or.inr (Or.inr hgt) => Or.inr (Or.inr (qPos_congr (qEqv_symm (qNorm_eqv (rawNeg a.1))) hgt))

/-! ### Totally ordered fields presented by a positive cone -/

/-- A totally ordered field: commutative field laws, a positive cone closed under `+` and `*`,
    and trichotomy `a = 0 ∨ 0 < a ∨ 0 < -a`. -/
structure OrdField (K : Type) where
  zero : K
  one  : K
  add  : K → K → K
  neg  : K → K
  mul  : K → K → K
  inv  : K → K
  Pos  : K → Prop
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  zero_add     : ∀ a, add zero a = a
  add_neg      : ∀ a, add a (neg a) = zero
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  one_mul      : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv      : ∀ {a}, a ≠ zero → mul a (inv a) = one
  pos_one      : Pos one
  not_pos_zero : ¬ Pos zero
  pos_add      : ∀ {a b}, Pos a → Pos b → Pos (add a b)
  pos_mul      : ∀ {a b}, Pos a → Pos b → Pos (mul a b)
  trichotomy   : ∀ a, a = zero ∨ Pos a ∨ Pos (neg a)

def qcField : OrdField Qc where
  zero := qcZero
  one := qcOne
  add := qcAdd
  neg := qcNeg
  mul := qcMul
  inv := qcInv
  Pos := qcPos
  add_assoc := qc_add_assoc
  add_comm := qc_add_comm
  zero_add := qc_zero_add
  add_neg := qc_add_neg
  mul_assoc := qc_mul_assoc
  mul_comm := qc_mul_comm
  one_mul := qc_one_mul
  left_distrib := qc_left_distrib
  mul_inv := fun h => qc_mul_inv h
  pos_one := qc_pos_one
  not_pos_zero := qc_not_pos_zero
  pos_add := fun ha hb => qc_pos_add ha hb
  pos_mul := fun ha hb => qc_pos_mul ha hb
  trichotomy := qc_trichotomy

/-! ### Ordered-field lemma library and reflective ring identities -/

def ofSub {K : Type} (F : OrdField K) (a b : K) : K := F.add a (F.neg b)

def ofNat {K : Type} (F : OrdField K) (n : Nat) : K := ringNat F.zero F.one F.add n

theorem ofAdd_zero {K : Type} (F : OrdField K) (a : K) : F.add a F.zero = a :=
  (F.add_comm a F.zero).trans (F.zero_add a)

theorem ofNeg_add {K : Type} (F : OrdField K) (a : K) : F.add (F.neg a) a = F.zero :=
  (F.add_comm (F.neg a) a).trans (F.add_neg a)

theorem ofRight_distrib {K : Type} (F : OrdField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm (F.add a b) c, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem ofAdd_left_cancel {K : Type} (F : OrdField K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, ofNeg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem ofAdd_right_cancel {K : Type} (F : OrdField K) {a b c : K}
    (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact ofAdd_left_cancel F h

theorem ofMul_zero {K : Type} (F : OrdField K) (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, ofAdd_zero]
  exact ofAdd_left_cancel F h

theorem ofZero_mul {K : Type} (F : OrdField K) (a : K) : F.mul F.zero a = F.zero :=
  (F.mul_comm F.zero a).trans (ofMul_zero F a)

theorem ofNeg_unique {K : Type} (F : OrdField K) {a b : K}
    (h : F.add a b = F.zero) : b = F.neg a :=
  ofAdd_left_cancel F (h.trans (F.add_neg a).symm)

theorem ofNeg_zero {K : Type} (F : OrdField K) : F.neg F.zero = F.zero :=
  (ofNeg_unique F (F.zero_add F.zero)).symm

theorem ofNeg_neg {K : Type} (F : OrdField K) (a : K) : F.neg (F.neg a) = a :=
  (ofNeg_unique F (ofNeg_add F a)).symm

theorem ofNeg_add_distrib {K : Type} (F : OrdField K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm; apply ofNeg_unique F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), F.add_neg, ofAdd_zero, F.add_neg]

theorem ofMul_neg {K : Type} (F : OrdField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply ofNeg_unique F
  rw [← F.left_distrib, F.add_neg, ofMul_zero]

theorem ofNeg_mul {K : Type} (F : OrdField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm (F.neg a) b, ofMul_neg, F.mul_comm]

theorem ofNeg_mul_neg {K : Type} (F : OrdField K) (a b : K) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [ofNeg_mul, ofMul_neg, ofNeg_neg]

theorem ofSub_eq_zero {K : Type} (F : OrdField K) {a b : K} (h : ofSub F a b = F.zero) : a = b :=
  ofAdd_right_cancel F (h.trans (F.add_neg b).symm)

theorem ofAdd4 {K : Type} (F : OrdField K) (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc a b, F.add_assoc a c]
  apply congrArg (F.add a)
  rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]

def ofSemi {K : Type} (F : OrdField K) : SemiLaws K :=
  ⟨F.zero, F.one, F.add, F.mul, F.add_assoc, F.add_comm, F.zero_add, F.mul_assoc, F.mul_comm,
   F.one_mul, F.left_distrib, ofMul_zero F⟩

theorem ofSub_add {K : Type} (F : OrdField K) (a b c d : K) :
    F.add (ofSub F a b) (ofSub F c d) = ofSub F (F.add a c) (F.add b d) := by
  unfold ofSub
  rw [ofNeg_add_distrib, ofAdd4]

theorem ofSub_neg {K : Type} (F : OrdField K) (a b : K) : F.neg (ofSub F a b) = ofSub F b a := by
  unfold ofSub
  rw [ofNeg_add_distrib, ofNeg_neg, F.add_comm]

theorem ofSub_mul {K : Type} (F : OrdField K) (a b c d : K) :
    F.mul (ofSub F a b) (ofSub F c d) =
    ofSub F (F.add (F.mul a c) (F.mul b d)) (F.add (F.mul a d) (F.mul b c)) := by
  unfold ofSub
  rw [ofRight_distrib, F.left_distrib, F.left_distrib, ofMul_neg, ofNeg_mul, ofNeg_mul_neg,
      ofNeg_add_distrib, F.add_comm (F.neg (F.mul b c)) (F.mul b d),
      ofAdd4 F (F.mul a c) (F.neg (F.mul a d)) (F.mul b d) (F.neg (F.mul b c))]

theorem ofSub_congr {K : Type} (F : OrdField K) {p n p' n' : K}
    (h : F.add p n' = F.add p' n) : ofSub F p n = ofSub F p' n' := by
  apply ofAdd_right_cancel F (c := F.add n n')
  have e1 : F.add (ofSub F p n) (F.add n n') = F.add p n' := by
    unfold ofSub
    rw [F.add_assoc, ← F.add_assoc (F.neg n), ofNeg_add, F.zero_add]
  have e2 : F.add (ofSub F p' n') (F.add n n') = F.add p' n := by
    unfold ofSub
    rw [F.add_assoc, F.add_comm n n', ← F.add_assoc (F.neg n'), ofNeg_add, F.zero_add]
  rw [e1, e2, h]

inductive RExpr where
  | var (i : Nat)
  | nat (n : Nat)
  | add (a b : RExpr)
  | mul (a b : RExpr)
  | neg (a : RExpr)

def rOps : AOps RExpr := ⟨.nat 0, .nat 1, .add, .mul, .neg⟩

def ofOps {K : Type} (F : OrdField K) : AOps K := ⟨F.zero, F.one, F.add, F.mul, F.neg⟩

def rEval {K : Type} (F : OrdField K) (env : Nat → K) : RExpr → K
  | .var i => env i
  | .nat n => ofNat F n
  | .add a b => F.add (rEval F env a) (rEval F env b)
  | .mul a b => F.mul (rEval F env a) (rEval F env b)
  | .neg a => F.neg (rEval F env a)

/-- Positive and negative parts of a ring expression as semiring expressions. -/
def rSplit : RExpr → PExpr × PExpr
  | .var i => (.var i, .nat 0)
  | .nat n => (.nat n, .nat 0)
  | .add a b => (.add (rSplit a).1 (rSplit b).1, .add (rSplit a).2 (rSplit b).2)
  | .mul a b => (.add (.mul (rSplit a).1 (rSplit b).1) (.mul (rSplit a).2 (rSplit b).2),
                 .add (.mul (rSplit a).1 (rSplit b).2) (.mul (rSplit a).2 (rSplit b).1))
  | .neg a => ((rSplit a).2, (rSplit a).1)

theorem rSplit_sound {K : Type} (F : OrdField K) (env : Nat → K) :
    (e : RExpr) → rEval F env e =
      ofSub F (pEval (ofSemi F) env (rSplit e).1) (pEval (ofSemi F) env (rSplit e).2)
  | .var i => by
    change env i = F.add (env i) (F.neg F.zero)
    rw [ofNeg_zero, ofAdd_zero]
  | .nat n => by
    change ofNat F n = F.add (ofNat F n) (F.neg F.zero)
    rw [ofNeg_zero, ofAdd_zero]
  | .add a b => by
    change F.add (rEval F env a) (rEval F env b) =
      ofSub F (F.add (pEval (ofSemi F) env (rSplit a).1) (pEval (ofSemi F) env (rSplit b).1))
              (F.add (pEval (ofSemi F) env (rSplit a).2) (pEval (ofSemi F) env (rSplit b).2))
    rw [rSplit_sound F env a, rSplit_sound F env b, ofSub_add]
  | .mul a b => by
    change F.mul (rEval F env a) (rEval F env b) =
      ofSub F (F.add (F.mul (pEval (ofSemi F) env (rSplit a).1) (pEval (ofSemi F) env (rSplit b).1))
                     (F.mul (pEval (ofSemi F) env (rSplit a).2) (pEval (ofSemi F) env (rSplit b).2)))
              (F.add (F.mul (pEval (ofSemi F) env (rSplit a).1) (pEval (ofSemi F) env (rSplit b).2))
                     (F.mul (pEval (ofSemi F) env (rSplit a).2) (pEval (ofSemi F) env (rSplit b).1)))
    rw [rSplit_sound F env a, rSplit_sound F env b, ofSub_mul]
  | .neg a => by
    change F.neg (rEval F env a) =
      ofSub F (pEval (ofSemi F) env (rSplit a).2) (pEval (ofSemi F) env (rSplit a).1)
    rw [rSplit_sound F env a, ofSub_neg]

/-- Two ring expressions agree as soon as `a⁺ + b⁻` and `b⁺ + a⁻` have the same semiring normal form. -/
theorem ring_eq {K : Type} (F : OrdField K) (env : Nat → K) (a b : RExpr)
    (h : pNorm (.add (rSplit a).1 (rSplit b).2) = pNorm (.add (rSplit b).1 (rSplit a).2)) :
    rEval F env a = rEval F env b := by
  rw [rSplit_sound F env a, rSplit_sound F env b]
  exact ofSub_congr F (semi_eq (ofSemi F) env _ _ h)

theorem ofPos_ne_zero {K : Type} (F : OrdField K) {a : K} (h : F.Pos a) : a ≠ F.zero :=
  fun e => F.not_pos_zero (e ▸ h)

theorem ofNot_pos_neg {K : Type} (F : OrdField K) {a : K} (h : F.Pos a) (hn : F.Pos (F.neg a)) : False :=
  F.not_pos_zero (F.add_neg a ▸ F.pos_add h hn)

theorem ofPos_sq {K : Type} (F : OrdField K) {a : K} (h : a ≠ F.zero) : F.Pos (F.mul a a) :=
  match F.trichotomy a with
  | Or.inl h0 => False.elim (h h0)
  | Or.inr (Or.inl hp) => F.pos_mul hp hp
  | Or.inr (Or.inr hn) => ofNeg_mul_neg F a a ▸ F.pos_mul hn hn

theorem ofEq_zero_or_ne {K : Type} (F : OrdField K) (a : K) : a = F.zero ∨ a ≠ F.zero :=
  match F.trichotomy a with
  | Or.inl h0 => Or.inl h0
  | Or.inr (Or.inl hp) => Or.inr (ofPos_ne_zero F hp)
  | Or.inr (Or.inr hn) => Or.inr (fun e => F.not_pos_zero (by
      rw [e, ofNeg_zero] at hn; exact hn))

theorem ofInv_mul {K : Type} (F : OrdField K) {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one :=
  (F.mul_comm (F.inv a) a).trans (F.mul_inv ha)

theorem ofMul_eq_zero {K : Type} (F : OrdField K) {a b : K}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero :=
  match ofEq_zero_or_ne F a with
  | Or.inl ha => Or.inl ha
  | Or.inr ha =>
    Or.inr (by
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, ofInv_mul F ha, F.one_mul, ofMul_zero] at h1
      exact h1)

theorem ofMul_left_cancel {K : Type} (F : OrdField K) {a b c : K}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, ofInv_mul F ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem ofInv_ne_zero {K : Type} (F : OrdField K) {a : K} (ha : a ≠ F.zero) : F.inv a ≠ F.zero :=
  fun e => ofPos_ne_zero F F.pos_one (by
    have h := F.mul_inv ha
    rw [e, ofMul_zero] at h
    exact h.symm)

theorem ofPos_inv {K : Type} (F : OrdField K) {a : K} (h : F.Pos a) : F.Pos (F.inv a) := by
  have hne := ofPos_ne_zero F h
  have hp := F.pos_mul h (ofPos_sq F (ofInv_ne_zero F hne))
  rw [← F.mul_assoc, F.mul_inv hne, F.one_mul] at hp
  exact hp

theorem ofPos_of_mul_pos {K : Type} (F : OrdField K) {a b : K}
    (hab : F.Pos (F.mul a b)) (ha : F.Pos a) : F.Pos b := by
  have hp := F.pos_mul (ofPos_inv F ha) hab
  rw [← F.mul_assoc, ofInv_mul F (ofPos_ne_zero F ha), F.one_mul] at hp
  exact hp

/-- If `u * v` and `u + v` are both positive then `u` is positive. -/
theorem ofPos_of_mul_add {K : Type} (F : OrdField K) {u v : K}
    (hm : F.Pos (F.mul u v)) (hs : F.Pos (F.add u v)) : F.Pos u :=
  match F.trichotomy u with
  | Or.inl h0 => False.elim (F.not_pos_zero (by
      rw [h0, ofZero_mul] at hm; exact hm))
  | Or.inr (Or.inl hp) => hp
  | Or.inr (Or.inr hn) => False.elim (by
      have hnv : F.Pos (F.neg v) := ofPos_of_mul_pos F (by rw [ofNeg_mul_neg]; exact hm) hn
      have hsum := F.pos_add hn hnv
      rw [← ofNeg_add_distrib] at hsum
      exact ofNot_pos_neg F hs hsum)

theorem ofSq_eq_sq {K : Type} (F : OrdField K) {a b : K}
    (h : F.mul a a = F.mul b b) : a = b ∨ a = F.neg b := by
  have h0 : F.mul (ofSub F a b) (F.add a b) = F.zero := by
    unfold ofSub
    rw [ofRight_distrib, F.left_distrib, F.left_distrib, ofNeg_mul, ofNeg_mul,
        F.mul_comm b a, h, F.add_assoc, ← F.add_assoc (F.mul a b),
        F.add_neg, F.zero_add, F.add_neg]
  match ofMul_eq_zero F h0 with
  | Or.inl h1 => exact Or.inl (ofSub_eq_zero F h1)
  | Or.inr h2 => exact Or.inr (ofNeg_unique F ((F.add_comm b a).trans h2))

/-! ### Quadratic extension `K(sqrt e)` of a totally ordered field by a positive non-square `e` -/

theorem pairExt {A B : Type} {a c : A} {b d : B} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  rw [h1, h2]

def qdAdd {A : Type} (O : AOps A) (x y : A × A) : A × A := (O.add x.1 y.1, O.add x.2 y.2)

def qdNeg {A : Type} (O : AOps A) (x : A × A) : A × A := (O.neg x.1, O.neg x.2)

/-- `(p + q sqrt e) (r + s sqrt e) = (p r + e q s) + (p s + q r) sqrt e`. -/
def qdMul {A : Type} (O : AOps A) (e : A) (x y : A × A) : A × A :=
  (O.add (O.mul x.1 y.1) (O.mul e (O.mul x.2 y.2)), O.add (O.mul x.1 y.2) (O.mul x.2 y.1))

/-- The norm `p^2 - e q^2` of `p + q sqrt e`. -/
def qdNorm {A : Type} (O : AOps A) (e : A) (x : A × A) : A :=
  O.add (O.mul x.1 x.1) (O.neg (O.mul e (O.mul x.2 x.2)))

def qdV1 {A : Type} (O : AOps A) (e : A) (x y : A × A) : A :=
  O.add (O.mul x.1 y.1) (O.neg (O.mul e (O.mul x.2 y.2)))

def qdV2 {A : Type} (O : AOps A) (x y : A × A) : A :=
  O.add (O.mul x.1 y.2) (O.neg (O.mul x.2 y.1))

def qdW1 {A : Type} (O : AOps A) (e : A) (x y : A × A) : A :=
  O.add (O.mul e (O.mul x.2 y.2)) (O.neg (O.mul x.1 y.1))

def qdInv {K : Type} (F : OrdField K) (e : K) (x : K × K) : K × K :=
  (F.mul x.1 (F.inv (qdNorm (ofOps F) e x)), F.mul (F.neg x.2) (F.inv (qdNorm (ofOps F) e x)))

/-- Positivity in `K(sqrt e)` with `sqrt e > 0`: both conjugates positive, or the norm negative and
    the `sqrt e` coefficient positive. -/
def qdPos {K : Type} (F : OrdField K) (e : K) (x : K × K) : Prop :=
  (F.Pos (qdNorm (ofOps F) e x) ∧ F.Pos x.1) ∨ (F.Pos (F.neg (qdNorm (ofOps F) e x)) ∧ F.Pos x.2)

def rE : RExpr := .var 0
def rX : RExpr × RExpr := (.var 1, .var 2)
def rY : RExpr × RExpr := (.var 3, .var 4)
def rZ : RExpr × RExpr := (.var 5, .var 6)

def envQ {K : Type} (F : OrdField K) (e : K) (x y z : K × K) : Nat → K :=
  envGet F.zero [e, x.1, x.2, y.1, y.2, z.1, z.2]

theorem qd_mul_comm {K : Type} (F : OrdField K) (e : K) (x y : K × K) :
    qdMul (ofOps F) e x y = qdMul (ofOps F) e y x :=
  pairExt (ring_eq F (envQ F e x y x) (qdMul rOps rE rX rY).1 (qdMul rOps rE rY rX).1 rfl)
          (ring_eq F (envQ F e x y x) (qdMul rOps rE rX rY).2 (qdMul rOps rE rY rX).2 rfl)

theorem qd_mul_assoc {K : Type} (F : OrdField K) (e : K) (x y z : K × K) :
    qdMul (ofOps F) e (qdMul (ofOps F) e x y) z = qdMul (ofOps F) e x (qdMul (ofOps F) e y z) :=
  pairExt
    (ring_eq F (envQ F e x y z) (qdMul rOps rE (qdMul rOps rE rX rY) rZ).1
      (qdMul rOps rE rX (qdMul rOps rE rY rZ)).1 rfl)
    (ring_eq F (envQ F e x y z) (qdMul rOps rE (qdMul rOps rE rX rY) rZ).2
      (qdMul rOps rE rX (qdMul rOps rE rY rZ)).2 rfl)

theorem qd_one_mul {K : Type} (F : OrdField K) (e : K) (x : K × K) :
    qdMul (ofOps F) e (F.one, F.zero) x = x :=
  pairExt (ring_eq F (envQ F e x x x) (qdMul rOps rE (.nat 1, .nat 0) rX).1 rX.1 rfl)
          (ring_eq F (envQ F e x x x) (qdMul rOps rE (.nat 1, .nat 0) rX).2 rX.2 rfl)

theorem qd_left_distrib {K : Type} (F : OrdField K) (e : K) (x y z : K × K) :
    qdMul (ofOps F) e x (qdAdd (ofOps F) y z) =
    qdAdd (ofOps F) (qdMul (ofOps F) e x y) (qdMul (ofOps F) e x z) :=
  pairExt
    (ring_eq F (envQ F e x y z) (qdMul rOps rE rX (qdAdd rOps rY rZ)).1
      (qdAdd rOps (qdMul rOps rE rX rY) (qdMul rOps rE rX rZ)).1 rfl)
    (ring_eq F (envQ F e x y z) (qdMul rOps rE rX (qdAdd rOps rY rZ)).2
      (qdAdd rOps (qdMul rOps rE rX rY) (qdMul rOps rE rX rZ)).2 rfl)

theorem qdNorm_mul {K : Type} (F : OrdField K) (e : K) (x y : K × K) :
    qdNorm (ofOps F) e (qdMul (ofOps F) e x y) =
    F.mul (qdNorm (ofOps F) e x) (qdNorm (ofOps F) e y) :=
  ring_eq F (envQ F e x y x) (qdNorm rOps rE (qdMul rOps rE rX rY))
    (.mul (qdNorm rOps rE rX) (qdNorm rOps rE rY)) rfl

theorem qdNorm_neg {K : Type} (F : OrdField K) (e : K) (x : K × K) :
    qdNorm (ofOps F) e (qdNeg (ofOps F) x) = qdNorm (ofOps F) e x :=
  ring_eq F (envQ F e x x x) (qdNorm rOps rE (qdNeg rOps rX)) (qdNorm rOps rE rX) rfl

/-- Anisotropy of the norm form: this is exactly where `e` being a non-square is used. -/
theorem qdNorm_eq_zero {K : Type} (F : OrdField K) (e : K)
    (hns : ∀ a b : K, F.mul a a = F.mul e (F.mul b b) → b = F.zero)
    {x : K × K} (h : qdNorm (ofOps F) e x = F.zero) : x = (F.zero, F.zero) := by
  have h1 : F.mul x.1 x.1 = F.mul e (F.mul x.2 x.2) := ofSub_eq_zero F h
  have hq : x.2 = F.zero := hns x.1 x.2 h1
  rw [hq, ofMul_zero, ofMul_zero] at h1
  exact pairExt ((ofMul_eq_zero F h1).elim id id) hq

theorem qd_mul_inv {K : Type} (F : OrdField K) (e : K)
    (hns : ∀ a b : K, F.mul a a = F.mul e (F.mul b b) → b = F.zero)
    {x : K × K} (hx : x ≠ (F.zero, F.zero)) :
    qdMul (ofOps F) e x (qdInv F e x) = (F.one, F.zero) := by
  have hN : qdNorm (ofOps F) e x ≠ F.zero := fun h => hx (qdNorm_eq_zero F e hns h)
  have c1 : (qdMul (ofOps F) e x (qdInv F e x)).1 =
      F.mul (qdNorm (ofOps F) e x) (F.inv (qdNorm (ofOps F) e x)) :=
    ring_eq F (envGet F.zero [e, x.1, x.2, F.inv (qdNorm (ofOps F) e x)])
      (qdMul rOps rE rX (.mul rX.1 (.var 3), .mul (.neg rX.2) (.var 3))).1
      (.mul (qdNorm rOps rE rX) (.var 3)) rfl
  have c2 : (qdMul (ofOps F) e x (qdInv F e x)).2 = F.zero :=
    ring_eq F (envGet F.zero [e, x.1, x.2, F.inv (qdNorm (ofOps F) e x)])
      (qdMul rOps rE rX (.mul rX.1 (.var 3), .mul (.neg rX.2) (.var 3))).2 (.nat 0) rfl
  exact pairExt (c1.trans (F.mul_inv hN)) c2

theorem qdNorm_inv {K : Type} (F : OrdField K) (e : K) {x : K × K}
    (hN : qdNorm (ofOps F) e x ≠ F.zero) :
    qdNorm (ofOps F) e (qdInv F e x) = F.inv (qdNorm (ofOps F) e x) := by
  have c : qdNorm (ofOps F) e (qdInv F e x) =
      F.mul (qdNorm (ofOps F) e x)
        (F.mul (F.inv (qdNorm (ofOps F) e x)) (F.inv (qdNorm (ofOps F) e x))) :=
    ring_eq F (envGet F.zero [e, x.1, x.2, F.inv (qdNorm (ofOps F) e x)])
      (qdNorm rOps rE (.mul rX.1 (.var 3), .mul (.neg rX.2) (.var 3)))
      (.mul (qdNorm rOps rE rX) (.mul (.var 3) (.var 3))) rfl
  rw [c, ← F.mul_assoc, F.mul_inv hN, F.one_mul]

theorem qd_not_pos_zero {K : Type} (F : OrdField K) (e : K) : ¬ qdPos F e (F.zero, F.zero) :=
  fun h => match h with
  | Or.inl h1 => F.not_pos_zero h1.2
  | Or.inr h2 => F.not_pos_zero h2.2

theorem qd_pos_one {K : Type} (F : OrdField K) (e : K) : qdPos F e (F.one, F.zero) :=
  Or.inl ⟨by
    show F.Pos (F.add (F.mul F.one F.one) (F.neg (F.mul e (F.mul F.zero F.zero))))
    rw [F.one_mul, ofMul_zero, ofMul_zero, ofNeg_zero, ofAdd_zero]
    exact F.pos_one, F.pos_one⟩

theorem qdPos_I_I {K : Type} (F : OrdField K) (e : K) (he : F.Pos e) {x y : K × K}
    (hx : F.Pos (qdNorm (ofOps F) e x) ∧ F.Pos x.1)
    (hy : F.Pos (qdNorm (ofOps F) e y) ∧ F.Pos y.1) :
    qdPos F e (qdMul (ofOps F) e x y) := by
  refine Or.inl ⟨by rw [qdNorm_mul]; exact F.pos_mul hx.1 hy.1, ?_⟩
  show F.Pos (F.add (F.mul x.1 y.1) (F.mul e (F.mul x.2 y.2)))
  cases ofEq_zero_or_ne F x.2 with
  | inl hq =>
    rw [hq, ofZero_mul, ofMul_zero, ofAdd_zero]
    exact F.pos_mul hx.2 hy.2
  | inr hq =>
    have hm : F.mul (qdMul (ofOps F) e x y).1 (qdV1 (ofOps F) e x y) =
        F.add (F.mul (qdNorm (ofOps F) e x) (F.mul y.1 y.1))
              (F.mul (F.mul e (F.mul x.2 x.2)) (qdNorm (ofOps F) e y)) :=
      ring_eq F (envQ F e x y x) (.mul (qdMul rOps rE rX rY).1 (qdV1 rOps rE rX rY))
        (.add (.mul (qdNorm rOps rE rX) (.mul rY.1 rY.1))
              (.mul (.mul rE (.mul rX.2 rX.2)) (qdNorm rOps rE rY))) rfl
    have hs : F.add (qdMul (ofOps F) e x y).1 (qdV1 (ofOps F) e x y) =
        F.add (F.mul x.1 y.1) (F.mul x.1 y.1) :=
      ring_eq F (envQ F e x y x) (.add (qdMul rOps rE rX rY).1 (qdV1 rOps rE rX rY))
        (.add (.mul rX.1 rY.1) (.mul rX.1 rY.1)) rfl
    exact ofPos_of_mul_add F
      (hm ▸ F.pos_add (F.pos_mul hx.1 (ofPos_sq F (ofPos_ne_zero F hy.2)))
                      (F.pos_mul (F.pos_mul he (ofPos_sq F hq)) hy.1))
      (hs ▸ F.pos_add (F.pos_mul hx.2 hy.2) (F.pos_mul hx.2 hy.2))

theorem qdPos_I_II {K : Type} (F : OrdField K) (e : K) (he : F.Pos e) {x y : K × K}
    (hx : F.Pos (qdNorm (ofOps F) e x) ∧ F.Pos x.1)
    (hy : F.Pos (F.neg (qdNorm (ofOps F) e y)) ∧ F.Pos y.2) :
    qdPos F e (qdMul (ofOps F) e x y) := by
  refine Or.inr ⟨by rw [qdNorm_mul, ← ofMul_neg]; exact F.pos_mul hx.1 hy.1, ?_⟩
  show F.Pos (F.add (F.mul x.1 y.2) (F.mul x.2 y.1))
  cases ofEq_zero_or_ne F x.2 with
  | inl hq =>
    rw [hq, ofZero_mul, ofAdd_zero]
    exact F.pos_mul hx.2 hy.2
  | inr hq =>
    have hm : F.mul e (F.mul (qdMul (ofOps F) e x y).2 (qdV2 (ofOps F) x y)) =
        F.add (F.mul (qdNorm (ofOps F) e x) (F.mul e (F.mul y.2 y.2)))
              (F.mul (F.mul e (F.mul x.2 x.2)) (F.neg (qdNorm (ofOps F) e y))) :=
      ring_eq F (envQ F e x y x) (.mul rE (.mul (qdMul rOps rE rX rY).2 (qdV2 rOps rX rY)))
        (.add (.mul (qdNorm rOps rE rX) (.mul rE (.mul rY.2 rY.2)))
              (.mul (.mul rE (.mul rX.2 rX.2)) (.neg (qdNorm rOps rE rY)))) rfl
    have hs : F.add (qdMul (ofOps F) e x y).2 (qdV2 (ofOps F) x y) =
        F.add (F.mul x.1 y.2) (F.mul x.1 y.2) :=
      ring_eq F (envQ F e x y x) (.add (qdMul rOps rE rX rY).2 (qdV2 rOps rX rY))
        (.add (.mul rX.1 rY.2) (.mul rX.1 rY.2)) rfl
    exact ofPos_of_mul_add F
      (ofPos_of_mul_pos F
        (hm ▸ F.pos_add (F.pos_mul hx.1 (F.pos_mul he (ofPos_sq F (ofPos_ne_zero F hy.2))))
                        (F.pos_mul (F.pos_mul he (ofPos_sq F hq)) hy.1)) he)
      (hs ▸ F.pos_add (F.pos_mul hx.2 hy.2) (F.pos_mul hx.2 hy.2))

theorem qdPos_II_II {K : Type} (F : OrdField K) (e : K) (he : F.Pos e) {x y : K × K}
    (hx : F.Pos (F.neg (qdNorm (ofOps F) e x)) ∧ F.Pos x.2)
    (hy : F.Pos (F.neg (qdNorm (ofOps F) e y)) ∧ F.Pos y.2) :
    qdPos F e (qdMul (ofOps F) e x y) := by
  refine Or.inl ⟨by rw [qdNorm_mul, ← ofNeg_mul_neg]; exact F.pos_mul hx.1 hy.1, ?_⟩
  show F.Pos (F.add (F.mul x.1 y.1) (F.mul e (F.mul x.2 y.2)))
  cases ofEq_zero_or_ne F x.1 with
  | inl hp =>
    rw [hp, ofZero_mul, F.zero_add]
    exact F.pos_mul he (F.pos_mul hx.2 hy.2)
  | inr hp =>
    have hm : F.mul (qdMul (ofOps F) e x y).1 (qdW1 (ofOps F) e x y) =
        F.add (F.mul (F.neg (qdNorm (ofOps F) e x)) (F.mul e (F.mul y.2 y.2)))
              (F.mul (F.mul x.1 x.1) (F.neg (qdNorm (ofOps F) e y))) :=
      ring_eq F (envQ F e x y x) (.mul (qdMul rOps rE rX rY).1 (qdW1 rOps rE rX rY))
        (.add (.mul (.neg (qdNorm rOps rE rX)) (.mul rE (.mul rY.2 rY.2)))
              (.mul (.mul rX.1 rX.1) (.neg (qdNorm rOps rE rY)))) rfl
    have hs : F.add (qdMul (ofOps F) e x y).1 (qdW1 (ofOps F) e x y) =
        F.add (F.mul e (F.mul x.2 y.2)) (F.mul e (F.mul x.2 y.2)) :=
      ring_eq F (envQ F e x y x) (.add (qdMul rOps rE rX rY).1 (qdW1 rOps rE rX rY))
        (.add (.mul rE (.mul rX.2 rY.2)) (.mul rE (.mul rX.2 rY.2))) rfl
    exact ofPos_of_mul_add F
      (hm ▸ F.pos_add (F.pos_mul hx.1 (F.pos_mul he (ofPos_sq F (ofPos_ne_zero F hy.2))))
                      (F.pos_mul (ofPos_sq F hp) hy.1))
      (hs ▸ F.pos_add (F.pos_mul he (F.pos_mul hx.2 hy.2)) (F.pos_mul he (F.pos_mul hx.2 hy.2)))

theorem qdPos_mul {K : Type} (F : OrdField K) (e : K) (he : F.Pos e) {x y : K × K}
    (hx : qdPos F e x) (hy : qdPos F e y) : qdPos F e (qdMul (ofOps F) e x y) :=
  match hx with
  | Or.inl h1 =>
    match hy with
    | Or.inl h2 => qdPos_I_I F e he h1 h2
    | Or.inr h2 => qdPos_I_II F e he h1 h2
  | Or.inr h1 =>
    match hy with
    | Or.inl h2 => qd_mul_comm F e y x ▸ qdPos_I_II F e he h2 h1
    | Or.inr h2 => qdPos_II_II F e he h1 h2

theorem qdPos_inv {K : Type} (F : OrdField K) (e : K) {x : K × K}
    (hx : qdPos F e x) : qdPos F e (qdInv F e x) :=
  match hx with
  | Or.inl h1 =>
    Or.inl ⟨by rw [qdNorm_inv F e (ofPos_ne_zero F h1.1)]; exact ofPos_inv F h1.1,
            F.pos_mul h1.2 (ofPos_inv F h1.1)⟩
  | Or.inr h2 => by
    have hne : qdNorm (ofOps F) e x ≠ F.zero := fun h0 => F.not_pos_zero (by
      have h3 := h2.1
      rw [h0, ofNeg_zero] at h3
      exact h3)
    have hnn : F.Pos (F.neg (F.inv (qdNorm (ofOps F) e x))) :=
      ofPos_of_mul_pos F (by rw [ofNeg_mul_neg, F.mul_inv hne]; exact F.pos_one) h2.1
    refine Or.inr ⟨by rw [qdNorm_inv F e hne]; exact hnn, ?_⟩
    show F.Pos (F.mul (F.neg x.2) (F.inv (qdNorm (ofOps F) e x)))
    rw [ofNeg_mul, ← ofMul_neg]
    exact F.pos_mul h2.2 hnn

theorem qdPos_one_add {K : Type} (F : OrdField K) (e : K) (he : F.Pos e)
    (hns : ∀ a b : K, F.mul a a = F.mul e (F.mul b b) → b = F.zero)
    {z : K × K} (hz : qdPos F e z) : qdPos F e (F.add F.one z.1, z.2) :=
  match hz with
  | Or.inl h1 => by
    have idI : qdNorm (ofOps F) e (F.add F.one z.1, z.2) =
        F.add (qdNorm (ofOps F) e z) (F.add (F.add z.1 z.1) F.one) :=
      ring_eq F (envQ F e z z z) (qdNorm rOps rE (.add (.nat 1) rX.1, rX.2))
        (.add (qdNorm rOps rE rX) (.add (.add rX.1 rX.1) (.nat 1))) rfl
    exact Or.inl ⟨idI ▸ F.pos_add h1.1 (F.pos_add (F.pos_add h1.2 h1.2) F.pos_one),
                  F.pos_add F.pos_one h1.2⟩
  | Or.inr h2 =>
    match F.trichotomy (qdNorm (ofOps F) e (F.add F.one z.1, z.2)) with
    | Or.inl h0 =>
      False.elim (ofPos_ne_zero F h2.2 (congrArg Prod.snd (qdNorm_eq_zero F e hns h0)))
    | Or.inr (Or.inr hneg) => Or.inr ⟨hneg, h2.2⟩
    | Or.inr (Or.inl hpos) =>
      match F.trichotomy (F.add F.one z.1) with
      | Or.inl h1 => False.elim (by
          have hpos' : F.Pos (F.add (F.mul (F.add F.one z.1) (F.add F.one z.1))
              (F.neg (F.mul e (F.mul z.2 z.2)))) := hpos
          rw [h1, ofMul_zero, F.zero_add] at hpos'
          exact ofNot_pos_neg F (F.pos_mul he (ofPos_sq F (ofPos_ne_zero F h2.2))) hpos')
      | Or.inr (Or.inl h1) => Or.inl ⟨hpos, h1⟩
      | Or.inr (Or.inr h1) => False.elim (by
          have idII : qdNorm (ofOps F) e z =
              F.add (qdNorm (ofOps F) e (F.add F.one z.1, z.2))
                    (F.add F.one (F.add (F.neg (F.add F.one z.1)) (F.neg (F.add F.one z.1)))) :=
            ring_eq F (envQ F e z z z) (qdNorm rOps rE rX)
              (.add (qdNorm rOps rE (.add (.nat 1) rX.1, rX.2))
                    (.add (.nat 1) (.add (.neg (.add (.nat 1) rX.1)) (.neg (.add (.nat 1) rX.1))))) rfl
          exact ofNot_pos_neg F
            (idII ▸ F.pos_add hpos (F.pos_add F.pos_one (F.pos_add h1 h1))) h2.1)

theorem qdPos_add {K : Type} (F : OrdField K) (e : K) (he : F.Pos e)
    (hns : ∀ a b : K, F.mul a a = F.mul e (F.mul b b) → b = F.zero)
    {x y : K × K} (hx : qdPos F e x) (hy : qdPos F e y) : qdPos F e (qdAdd (ofOps F) x y) := by
  have hx0 : x ≠ (F.zero, F.zero) := fun h0 => qd_not_pos_zero F e (h0 ▸ hx)
  have hw := qdPos_one_add F e he hns (qdPos_mul F e he hy (qdPos_inv F e hx))
  have e0 : (F.add F.one (qdMul (ofOps F) e y (qdInv F e x)).1, (qdMul (ofOps F) e y (qdInv F e x)).2) =
      qdAdd (ofOps F) (F.one, F.zero) (qdMul (ofOps F) e y (qdInv F e x)) :=
    pairExt rfl (F.zero_add _).symm
  have key : qdMul (ofOps F) e x
      (qdAdd (ofOps F) (F.one, F.zero) (qdMul (ofOps F) e y (qdInv F e x))) = qdAdd (ofOps F) x y := by
    rw [qd_left_distrib, qd_mul_comm F e x (F.one, F.zero), qd_one_mul, ← qd_mul_assoc,
        qd_mul_comm F e x y, qd_mul_assoc, qd_mul_inv F e hns hx0,
        qd_mul_comm F e y (F.one, F.zero), qd_one_mul]
  exact key ▸ qdPos_mul F e he hx (e0 ▸ hw)

theorem qd_trichotomy {K : Type} (F : OrdField K) (e : K) (he : F.Pos e)
    (hns : ∀ a b : K, F.mul a a = F.mul e (F.mul b b) → b = F.zero) (x : K × K) :
    x = (F.zero, F.zero) ∨ qdPos F e x ∨ qdPos F e (qdNeg (ofOps F) x) :=
  match F.trichotomy (qdNorm (ofOps F) e x) with
  | Or.inl h0 => Or.inl (qdNorm_eq_zero F e hns h0)
  | Or.inr (Or.inl hN) =>
    match F.trichotomy x.1 with
    | Or.inl hp => False.elim (by
        have hN' : F.Pos (F.add (F.mul x.1 x.1) (F.neg (F.mul e (F.mul x.2 x.2)))) := hN
        rw [hp, ofMul_zero, F.zero_add] at hN'
        cases ofEq_zero_or_ne F x.2 with
        | inl hq =>
          rw [hq, ofMul_zero, ofMul_zero, ofNeg_zero] at hN'
          exact F.not_pos_zero hN'
        | inr hq => exact ofNot_pos_neg F (F.pos_mul he (ofPos_sq F hq)) hN')
    | Or.inr (Or.inl hp) => Or.inr (Or.inl (Or.inl ⟨hN, hp⟩))
    | Or.inr (Or.inr hp) => Or.inr (Or.inr (Or.inl ⟨(qdNorm_neg F e x).symm ▸ hN, hp⟩))
  | Or.inr (Or.inr hN) =>
    match F.trichotomy x.2 with
    | Or.inl hq => False.elim (by
        have hN' : F.Pos (F.neg (F.add (F.mul x.1 x.1) (F.neg (F.mul e (F.mul x.2 x.2))))) := hN
        rw [hq, ofMul_zero, ofMul_zero, ofNeg_zero, ofAdd_zero] at hN'
        cases ofEq_zero_or_ne F x.1 with
        | inl hp =>
          rw [hp, ofMul_zero, ofNeg_zero] at hN'
          exact F.not_pos_zero hN'
        | inr hp => exact ofNot_pos_neg F (ofPos_sq F hp) hN')
    | Or.inr (Or.inl hq) => Or.inr (Or.inl (Or.inr ⟨hN, hq⟩))
    | Or.inr (Or.inr hq) => Or.inr (Or.inr (Or.inr ⟨(qdNorm_neg F e x).symm ▸ hN, hq⟩))

/-- The totally ordered field `K(sqrt e)` with `sqrt e > 0`. -/
def quadExt {K : Type} (F : OrdField K) (e : K) (he : F.Pos e)
    (hns : ∀ a b : K, F.mul a a = F.mul e (F.mul b b) → b = F.zero) : OrdField (K × K) where
  zero := (F.zero, F.zero)
  one := (F.one, F.zero)
  add := qdAdd (ofOps F)
  neg := qdNeg (ofOps F)
  mul := qdMul (ofOps F) e
  inv := qdInv F e
  Pos := qdPos F e
  add_assoc := fun x y z => pairExt (F.add_assoc x.1 y.1 z.1) (F.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => pairExt (F.add_comm x.1 y.1) (F.add_comm x.2 y.2)
  zero_add := fun x => pairExt (F.zero_add x.1) (F.zero_add x.2)
  add_neg := fun x => pairExt (F.add_neg x.1) (F.add_neg x.2)
  mul_assoc := qd_mul_assoc F e
  mul_comm := qd_mul_comm F e
  one_mul := qd_one_mul F e
  left_distrib := qd_left_distrib F e
  mul_inv := fun hx => qd_mul_inv F e hns hx
  pos_one := qd_pos_one F e
  not_pos_zero := qd_not_pos_zero F e
  pos_add := fun hx hy => qdPos_add F e he hns hx hy
  pos_mul := fun hx hy => qdPos_mul F e he hx hy
  trichotomy := qd_trichotomy F e he hns
/-! ### Irrationality by descent: `m^2 = k n^2` forces `n = 0` when `a^2 < k < (a + 1)^2` -/

theorem natLtOfSqLt {x y : Nat} (h : x * x < y * y) : x < y :=
  Nat.lt_of_not_ge (fun hge => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul hge hge)))

theorem natMul4 (x y : Nat) : (x * y) * (x * y) = (x * x) * (y * y) :=
  semi_eq natLaws (envGet 0 [x, y]) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl

theorem nat_nonsquare_aux (k a : Nat) (hlo : a * a < k) (hhi : k < (a + 1) * (a + 1)) :
    (b : Nat) → ∀ n m : Nat, n ≤ b → m * m = k * (n * n) → n = 0
  | 0, n, _, hle, _ => Nat.le_antisymm hle (Nat.zero_le n)
  | b + 1, n, m, hle, h => by
    cases Nat.eq_zero_or_pos n with
    | inl h0 => exact h0
    | inr hN =>
      have h1 : (a * n) * (a * n) < m * m := by
        rw [natMul4 a n, h]
        exact Nat.mul_lt_mul_of_pos_right hlo (Nat.mul_pos hN hN)
      have haN : a * n < m := natLtOfSqLt h1
      have h2 : m * m < ((a + 1) * n) * ((a + 1) * n) := by
        rw [natMul4 (a + 1) n, h]
        exact Nat.mul_lt_mul_of_pos_right hhi (Nat.mul_pos hN hN)
      have hmN : m < (a + 1) * n := natLtOfSqLt h2
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) haN
      have ⟨t, ht⟩ := Nat.le.dest (Nat.le_of_lt haN)
      have htpos : 0 < t := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at ht
        exact Nat.ne_of_lt haN ht)
      have htlt : t < n := Nat.lt_of_not_ge (fun hge => by
        rw [← ht, Nat.succ_mul] at hmN
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hmN (Nat.add_le_add_left hge _)))
      have eC : k * (k * (n * n)) = (k * n) * (k * n) :=
        semi_eq natLaws (envGet 0 [k, n]) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1))))
          (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl
      have h3 : (a * m) * (a * m) < (k * n) * (k * n) := by
        rw [natMul4 a m, ← eC, ← h]
        exact Nat.mul_lt_mul_of_pos_right hlo (Nat.mul_pos hm hm)
      have ⟨s, hs⟩ := Nat.le.dest (Nat.le_of_lt (natLtOfSqLt h3))
      have e1 : (a * m + s) * n = (a * n + t) * m := by
        rw [hs, ht, natMulAssoc]
        exact h.symm
      have iL : (a * m + s) * n = s * n + a * m * n :=
        semi_eq natLaws (envGet 0 [a, m, s, n])
          (.mul (.add (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
          (.add (.mul (.var 2) (.var 3)) (.mul (.mul (.var 0) (.var 1)) (.var 3))) rfl
      have iR : (a * n + t) * m = t * m + a * m * n :=
        semi_eq natLaws (envGet 0 [a, m, t, n])
          (.mul (.add (.mul (.var 0) (.var 3)) (.var 2)) (.var 1))
          (.add (.mul (.var 2) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.var 3))) rfl
      have star3 : s * n = t * m := natAddRightCancel (a * m * n) _ _ (iL.symm.trans (e1.trans iR))
      have e2 : (a * m + s) * m = (k * n) * (a * n + t) := by rw [hs, ht]
      have iL2 : (a * m + s) * m = s * m + a * (m * m) :=
        semi_eq natLaws (envGet 0 [a, m, s])
          (.mul (.add (.mul (.var 0) (.var 1)) (.var 2)) (.var 1))
          (.add (.mul (.var 2) (.var 1)) (.mul (.var 0) (.mul (.var 1) (.var 1)))) rfl
      have iR2 : (k * n) * (a * n + t) = k * n * t + a * (k * (n * n)) :=
        semi_eq natLaws (envGet 0 [k, n, a, t])
          (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 1)) (.var 3)))
          (.add (.mul (.mul (.var 0) (.var 1)) (.var 3))
                (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 1))))) rfl
      rw [h] at iL2
      have star6 : s * m = k * n * t :=
        natAddRightCancel (a * (k * (n * n))) _ _ (iL2.symm.trans (e2.trans iR2))
      have e3 : s * s * n = k * (t * t) * n := by
        rw [natMulAssoc s s n, star3, ← natMulAssoc s t m, Nat.mul_comm s t, natMulAssoc t s m, star6]
        exact semi_eq natLaws (envGet 0 [t, k, n])
          (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 0)))
          (.mul (.mul (.var 1) (.mul (.var 0) (.var 0))) (.var 2)) rfl
      have hss : s * s = k * (t * t) := Nat.eq_of_mul_eq_mul_right hN e3
      have ht0 : t = 0 :=
        nat_nonsquare_aux k a hlo hhi b t s (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le htlt hle)) hss
      exact absurd ht0 (Nat.ne_of_gt htpos)

theorem nat_nonsquare (k a : Nat) (hlo : a * a < k) (hhi : k < (a + 1) * (a + 1)) {m n : Nat}
    (h : m * m = k * (n * n)) : n = 0 :=
  nat_nonsquare_aux k a hlo hhi n n m (Nat.le_refl n) h

/-! ### Non-squares in `Qc` and in a quadratic extension -/

def qcNat (k : Nat) : Qc := qcOf ⟨k, 0, 0⟩

/-- The square of a raw fraction only depends on `|p - m|`. -/
theorem raw_sq_abs (x : Raw Nat) : ∃ m u : Nat,
    qEqv (rawMul natOps x x) (rawMul natOps ⟨m + u, m, x.d⟩ ⟨m + u, m, x.d⟩) ∧ (u = 0 → x.p = x.m) := by
  cases x with
  | mk p m d =>
    cases Nat.le_total m p with
    | inl hle =>
      have ⟨u, hu⟩ := Nat.le.dest hle
      subst hu
      exact ⟨m, u, qEqv_refl _, fun h0 => by rw [h0]; rfl⟩
    | inr hle =>
      have ⟨u, hu⟩ := Nat.le.dest hle
      subst hu
      exact ⟨p, u,
        semi_eq natLaws (envGet 0 [p, u, d])
          (rawL pOps (rawMul pOps ⟨.var 0, .add (.var 0) (.var 1), .var 2⟩ ⟨.var 0, .add (.var 0) (.var 1), .var 2⟩)
                     (rawMul pOps ⟨.add (.var 0) (.var 1), .var 0, .var 2⟩ ⟨.add (.var 0) (.var 1), .var 0, .var 2⟩))
          (rawR pOps (rawMul pOps ⟨.var 0, .add (.var 0) (.var 1), .var 2⟩ ⟨.var 0, .add (.var 0) (.var 1), .var 2⟩)
                     (rawMul pOps ⟨.add (.var 0) (.var 1), .var 0, .var 2⟩ ⟨.add (.var 0) (.var 1), .var 0, .var 2⟩)) rfl,
        fun h0 => by rw [h0]; rfl⟩

def nsqSq {A : Type} (O : AOps A) (u d : A) : A :=
  O.mul (O.mul u (O.add d O.one)) (O.mul u (O.add d O.one))

def nsqC {A : Type} (O : AOps A) (k m u d m' v d' : A) : A :=
  O.add (O.mul (O.add (O.mul (O.add m u) m) (O.mul m (O.add m u)))
               (O.mul (O.add d' O.one) (O.add d' O.one)))
        (O.mul (O.mul k (O.add (O.mul (O.add m' v) m') (O.mul m' (O.add m' v))))
               (O.mul (O.add d O.one) (O.add d O.one)))

def nsX : Raw PExpr := ⟨.add (.var 1) (.var 2), .var 1, .var 3⟩
def nsY : Raw PExpr := ⟨.add (.var 4) (.var 5), .var 4, .var 6⟩
def nsK : Raw PExpr := ⟨.var 0, .nat 0, .nat 0⟩

theorem raw_nonsquare_core (k a : Nat) (hlo : a * a < k) (hhi : k < (a + 1) * (a + 1))
    (m u d m' v d' : Nat)
    (h : qEqv (rawMul natOps ⟨m + u, m, d⟩ ⟨m + u, m, d⟩)
              (rawMul natOps ⟨k, 0, 0⟩ (rawMul natOps ⟨m' + v, m', d'⟩ ⟨m' + v, m', d'⟩))) : v = 0 := by
  have iL : rawL natOps (rawMul natOps ⟨m + u, m, d⟩ ⟨m + u, m, d⟩)
        (rawMul natOps ⟨k, 0, 0⟩ (rawMul natOps ⟨m' + v, m', d'⟩ ⟨m' + v, m', d'⟩)) =
      Nat.add (nsqSq natOps u d') (nsqC natOps k m u d m' v d') :=
    semi_eq natLaws (envGet 0 [k, m, u, d, m', v, d'])
      (rawL pOps (rawMul pOps nsX nsX) (rawMul pOps nsK (rawMul pOps nsY nsY)))
      (.add (nsqSq pOps (.var 2) (.var 6))
            (nsqC pOps (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) rfl
  have iR : rawR natOps (rawMul natOps ⟨m + u, m, d⟩ ⟨m + u, m, d⟩)
        (rawMul natOps ⟨k, 0, 0⟩ (rawMul natOps ⟨m' + v, m', d'⟩ ⟨m' + v, m', d'⟩)) =
      Nat.add (Nat.mul k (nsqSq natOps v d)) (nsqC natOps k m u d m' v d') :=
    semi_eq natLaws (envGet 0 [k, m, u, d, m', v, d'])
      (rawR pOps (rawMul pOps nsX nsX) (rawMul pOps nsK (rawMul pOps nsY nsY)))
      (.add (.mul (.var 0) (nsqSq pOps (.var 5) (.var 3)))
            (nsqC pOps (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) rfl
  have h2 : nsqSq natOps u d' = Nat.mul k (nsqSq natOps v d) :=
    natAddRightCancel _ _ _ (iL.symm.trans (Eq.trans h iR))
  have h3 : v * (d + 1) = 0 := nat_nonsquare k a hlo hhi (m := u * (d' + 1)) (n := v * (d + 1)) h2
  cases Nat.eq_zero_or_pos v with
  | inl h0 => exact h0
  | inr hv =>
    have hp := Nat.mul_pos hv (Nat.succ_pos d)
    rw [h3] at hp
    exact False.elim (Nat.lt_irrefl 0 hp)

theorem qc_nonsquare (k a : Nat) (hlo : a * a < k) (hhi : k < (a + 1) * (a + 1)) (x y : Qc)
    (h : qcMul x x = qcMul (qcNat k) (qcMul y y)) : y = qcZero := by
  have h1 : qEqv (rawMul natOps x.1 x.1)
      (rawMul natOps (qNormRaw ⟨k, 0, 0⟩) (qNormRaw (rawMul natOps y.1 y.1))) := qEqv_of_qcOf_eq h
  have h2 : qEqv (rawMul natOps x.1 x.1) (rawMul natOps ⟨k, 0, 0⟩ (rawMul natOps y.1 y.1)) :=
    qEqv_trans h1 (raw_mul_congr (qNorm_eqv ⟨k, 0, 0⟩) (qNorm_eqv (rawMul natOps y.1 y.1)))
  have ⟨m, u, hxu, _⟩ := raw_sq_abs x.1
  have ⟨m', v, hyv, hv0⟩ := raw_sq_abs y.1
  have h3 := qEqv_trans (qEqv_symm hxu)
    (qEqv_trans h2 (raw_mul_congr (qEqv_refl ⟨k, 0, 0⟩) hyv))
  exact qc_eq_zero_of_raw (hv0 (raw_nonsquare_core k a hlo hhi m u x.1.d m' v y.1.d h3))

theorem ofDouble_cancel {K : Type} (F : OrdField K) {u v : K} (h : F.add u u = F.add v v) : u = v := by
  have e : ∀ w : K, F.add w w = F.mul (F.add F.one F.one) w := fun w => by
    rw [ofRight_distrib, F.one_mul]
  rw [e u, e v] at h
  exact ofMul_left_cancel F (ofPos_ne_zero F (F.pos_add F.pos_one F.pos_one)) h

def env6 {K : Type} (F : OrdField K) (e1 e2 : K) (X Y : K × K) : Nat → K :=
  envGet F.zero [e1, X.1, X.2, Y.1, Y.2, e2]

/-- If neither `e2` nor `e1 * e2` is a square in `K`, then `e2` is not a square in `K(sqrt e1)`. -/
theorem quad_nonsquare {K : Type} (F : OrdField K) (e1 e2 : K) (he1 : F.Pos e1)
    (h5 : ∀ a b : K, F.mul a a = F.mul e2 (F.mul b b) → b = F.zero)
    (h15 : ∀ a b : K, F.mul a a = F.mul (F.mul e1 e2) (F.mul b b) → b = F.zero)
    (X Y : K × K)
    (h : qdMul (ofOps F) e1 X X = qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)) :
    Y = (F.zero, F.zero) := by
  have hP : (qdMul (ofOps F) e1 X X).1 =
      (qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)).1 := congrArg Prod.fst h
  have hNN : F.mul (qdNorm (ofOps F) e1 X) (qdNorm (ofOps F) e1 X) =
      F.mul (F.mul e2 (qdNorm (ofOps F) e1 Y)) (F.mul e2 (qdNorm (ofOps F) e1 Y)) := by
    have i2 : qdNorm (ofOps F) e1 (qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)) =
        F.mul (F.mul e2 (qdNorm (ofOps F) e1 Y)) (F.mul e2 (qdNorm (ofOps F) e1 Y)) :=
      ring_eq F (env6 F e1 e2 X Y)
        (qdNorm rOps rE (qdMul rOps rE (.var 5, .nat 0) (qdMul rOps rE rY rY)))
        (.mul (.mul (.var 5) (qdNorm rOps rE rY)) (.mul (.var 5) (qdNorm rOps rE rY))) rfl
    rw [← qdNorm_mul, h, i2]
  have i3 : F.add (qdNorm (ofOps F) e1 X) (qdMul (ofOps F) e1 X X).1 =
      F.add (F.mul X.1 X.1) (F.mul X.1 X.1) :=
    ring_eq F (env6 F e1 e2 X Y) (.add (qdNorm rOps rE rX) (qdMul rOps rE rX rX).1)
      (.add (.mul rX.1 rX.1) (.mul rX.1 rX.1)) rfl
  have i5 : F.add (qdMul (ofOps F) e1 X X).1 (F.neg (qdNorm (ofOps F) e1 X)) =
      F.add (F.mul e1 (F.mul X.2 X.2)) (F.mul e1 (F.mul X.2 X.2)) :=
    ring_eq F (env6 F e1 e2 X Y) (.add (qdMul rOps rE rX rX).1 (.neg (qdNorm rOps rE rX)))
      (.add (.mul rE (.mul rX.2 rX.2)) (.mul rE (.mul rX.2 rX.2))) rfl
  cases ofSq_eq_sq F hNN with
  | inl hS =>
    have i4 : F.add (F.mul e2 (qdNorm (ofOps F) e1 Y))
          (qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)).1 =
        F.add (F.mul e2 (F.mul Y.1 Y.1)) (F.mul e2 (F.mul Y.1 Y.1)) :=
      ring_eq F (env6 F e1 e2 X Y)
        (.add (.mul (.var 5) (qdNorm rOps rE rY))
              (qdMul rOps rE (.var 5, .nat 0) (qdMul rOps rE rY rY)).1)
        (.add (.mul (.var 5) (.mul rY.1 rY.1)) (.mul (.var 5) (.mul rY.1 rY.1))) rfl
    have i6 : F.add (qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)).1
          (F.neg (F.mul e2 (qdNorm (ofOps F) e1 Y))) =
        F.add (F.mul e1 (F.mul e2 (F.mul Y.2 Y.2))) (F.mul e1 (F.mul e2 (F.mul Y.2 Y.2))) :=
      ring_eq F (env6 F e1 e2 X Y)
        (.add (qdMul rOps rE (.var 5, .nat 0) (qdMul rOps rE rY rY)).1
              (.neg (.mul (.var 5) (qdNorm rOps rE rY))))
        (.add (.mul rE (.mul (.var 5) (.mul rY.2 rY.2))) (.mul rE (.mul (.var 5) (.mul rY.2 rY.2)))) rfl
    have haa : F.mul X.1 X.1 = F.mul e2 (F.mul Y.1 Y.1) :=
      ofDouble_cancel F (by rw [← i3, ← i4, hS, hP])
    have hbb : F.mul X.2 X.2 = F.mul e2 (F.mul Y.2 Y.2) :=
      ofMul_left_cancel F (ofPos_ne_zero F he1) (ofDouble_cancel F (by rw [← i5, ← i6, hS, hP]))
    exact pairExt (h5 X.1 Y.1 haa) (h5 X.2 Y.2 hbb)
  | inr hS =>
    have i4 : F.add (F.neg (F.mul e2 (qdNorm (ofOps F) e1 Y)))
          (qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)).1 =
        F.add (F.mul (F.mul e1 e2) (F.mul Y.2 Y.2)) (F.mul (F.mul e1 e2) (F.mul Y.2 Y.2)) :=
      ring_eq F (env6 F e1 e2 X Y)
        (.add (.neg (.mul (.var 5) (qdNorm rOps rE rY)))
              (qdMul rOps rE (.var 5, .nat 0) (qdMul rOps rE rY rY)).1)
        (.add (.mul (.mul rE (.var 5)) (.mul rY.2 rY.2)) (.mul (.mul rE (.var 5)) (.mul rY.2 rY.2))) rfl
    have i6 : F.add (qdMul (ofOps F) e1 (e2, F.zero) (qdMul (ofOps F) e1 Y Y)).1
          (F.neg (F.neg (F.mul e2 (qdNorm (ofOps F) e1 Y)))) =
        F.add (F.mul e2 (F.mul Y.1 Y.1)) (F.mul e2 (F.mul Y.1 Y.1)) :=
      ring_eq F (env6 F e1 e2 X Y)
        (.add (qdMul rOps rE (.var 5, .nat 0) (qdMul rOps rE rY rY)).1
              (.neg (.neg (.mul (.var 5) (qdNorm rOps rE rY)))))
        (.add (.mul (.var 5) (.mul rY.1 rY.1)) (.mul (.var 5) (.mul rY.1 rY.1))) rfl
    have haa : F.mul X.1 X.1 = F.mul (F.mul e1 e2) (F.mul Y.2 Y.2) :=
      ofDouble_cancel F (by rw [← i3, ← i4, hS, hP])
    have hbb : F.mul e1 (F.mul X.2 X.2) = F.mul e2 (F.mul Y.1 Y.1) :=
      ofDouble_cancel F (by rw [← i5, ← i6, hS, hP])
    have hcc : F.mul (F.mul e1 X.2) (F.mul e1 X.2) = F.mul (F.mul e1 e2) (F.mul Y.1 Y.1) := by
      have i7 : F.mul (F.mul e1 X.2) (F.mul e1 X.2) = F.mul e1 (F.mul e1 (F.mul X.2 X.2)) :=
        ring_eq F (env6 F e1 e2 X Y) (.mul (.mul rE rX.2) (.mul rE rX.2))
          (.mul rE (.mul rE (.mul rX.2 rX.2))) rfl
      rw [i7, hbb, F.mul_assoc]
    exact pairExt (h15 (F.mul e1 X.2) Y.1 hcc) (h15 X.1 Y.2 haa)

theorem qdPos_emb {K : Type} (F : OrdField K) (e : K) {a : K} (ha : F.Pos a) : qdPos F e (a, F.zero) :=
  Or.inl ⟨by
    show F.Pos (F.add (F.mul a a) (F.neg (F.mul e (F.mul F.zero F.zero))))
    rw [ofMul_zero, ofMul_zero, ofNeg_zero, ofAdd_zero]
    exact F.pos_mul ha ha, ha⟩

/-! ### The explicit field `Q(sqrt 3)(sqrt 5)` and the non-vacuity theorem -/

theorem qcNat_pos (k : Nat) : qcPos (qcNat (k + 1)) :=
  qPos_congr (qEqv_symm (qNorm_eqv ⟨k + 1, 0, 0⟩)) (Nat.succ_pos k)

theorem qc_three_five : qcMul (qcNat 3) (qcNat 5) = qcNat 15 :=
  qcOf_congr (qEqv_trans (raw_mul_congr (qNorm_eqv ⟨3, 0, 0⟩) (qNorm_eqv ⟨5, 0, 0⟩))
    (qEqv_refl ⟨15, 0, 0⟩))

/-- `Q(sqrt 3)` as pairs `a + b sqrt 3` of canonical rationals, ordered with `sqrt 3 > 0`. -/
def fieldQ3 : OrdField (Qc × Qc) :=
  quadExt qcField (qcNat 3) (qcNat_pos 2)
    (fun a b h => qc_nonsquare 3 1 (by decide) (by decide) a b h)

/-- `Q(sqrt 3)(sqrt 5)` as pairs `p + q sqrt 5` over `Q(sqrt 3)`, ordered with `sqrt 5 > 0`. -/
def fieldQ35 : OrdField ((Qc × Qc) × (Qc × Qc)) :=
  quadExt fieldQ3 (qcNat 5, qcZero) (qdPos_emb qcField (qcNat 3) (qcNat_pos 4))
    (fun X Y h => quad_nonsquare qcField (qcNat 3) (qcNat 5) (qcNat_pos 2)
      (fun a b h5 => qc_nonsquare 5 2 (by decide) (by decide) a b h5)
      (fun a b h15 => qc_nonsquare 15 3 (by decide) (by decide) a b (qc_three_five ▸ h15)) X Y h)

/-- Any totally ordered field with square roots of `3` and `15` is an `OrderedRadField`. -/
def radOfOrd {K : Type} (F : OrdField K) (s3 s15 : K)
    (h3 : F.mul s3 s3 = ofNat F 3) (h15 : F.mul s15 s15 = ofNat F 15) : OrderedRadField K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  inv := F.inv
  s3 := s3
  s15 := s15
  Pos := F.Pos
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_neg := F.add_neg
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  one_mul := F.one_mul
  left_distrib := F.left_distrib
  mul_inv := fun h => F.mul_inv h
  s3_sq := h3
  s15_sq := h15
  pos_one := F.pos_one
  not_pos_zero := F.not_pos_zero
  pos_add := fun ha hb => F.pos_add ha hb
  pos_mul := fun ha hb => F.pos_mul ha hb
  pos_sq := fun h => ofPos_sq F h
  eq_zero_or_ne := ofEq_zero_or_ne F

abbrev RadQ : Type := (Qc × Qc) × (Qc × Qc)

/-- The explicit model: `sqrt 3 = ((0, 1), (0, 0))` and `sqrt 15 = sqrt 3 * sqrt 5 = ((0, 0), (0, 1))`. -/
def radFieldQ : OrderedRadField RadQ :=
  radOfOrd fieldQ35 ((qcZero, qcOne), (qcZero, qcZero)) ((qcZero, qcZero), (qcZero, qcOne)) rfl rfl

/-- **Non-vacuity.** The hypotheses of `OrderedRadField` are satisfied by the explicit field
    `Q(sqrt 3)(sqrt 5)`, constructed above without any axiom. -/
theorem orderedRadField_nonvacuous : Nonempty (OrderedRadField RadQ) := ⟨radFieldQ⟩

/-- The explicit model is a genuinely (totally) ordered field. -/
theorem radFieldQ_trichotomy (a : RadQ) :
    a = radFieldQ.zero ∨ radFieldQ.Pos a ∨ radFieldQ.Pos (radFieldQ.neg a) :=
  fieldQ35.trichotomy a

/-! ### The flagship hypotheses are inhabited: `S_6` over the explicit model -/

def perm6Id : Perm6 := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def onesVec6 {R : Type} (F : OrderedRadField R) : Vec6 (ComplexOver R) :=
  ⟨cOne F, cOne F, cOne F, cOne F, cOne F, cOne F⟩

theorem vecAt6_ones {R : Type} (F : OrderedRadField R) (i : Fin6) : vecAt6 (onesVec6 F) i = cOne F := by
  cases i <;> rfl

theorem normSqElem_cOne {R : Type} (F : OrderedRadField R) :
    normSqElem (complexOps F) (cOne F) = cReal F F.one := by
  rw [cNormSq_eq_elem]
  apply congrArg (cReal F)
  show F.add (F.mul F.one F.one) (F.mul F.zero F.zero) = F.one
  rw [F.one_mul, rMul_zero, rAdd_zero]

/-- The orbit hypothesis `InTaoOrbit` is inhabited over every `OrderedRadField`:
    `S_6` itself lies in its orbit (identity permutations, unit diagonals, `γ = id`). -/
theorem taoS6C_in_orbit {R : Type} (F : OrderedRadField R) : InTaoOrbit F (taoS6C F) :=
  ⟨.id, perm6Id, perm6Id, onesVec6 F, onesVec6 F,
   ⟨normSqElem_cOne F, normSqElem_cOne F, normSqElem_cOne F,
    normSqElem_cOne F, normSqElem_cOne F, normSqElem_cOne F⟩,
   ⟨normSqElem_cOne F, normSqElem_cOne F, normSqElem_cOne F,
    normSqElem_cOne F, normSqElem_cOne F, normSqElem_cOne F⟩,
   fun r c => by
     show matAt6 (taoS6C F) r c =
       cMul F (vecAt6 (onesVec6 F) r) (cMul F (matAt6 (taoS6C F) r c) (vecAt6 (onesVec6 F) c))
     rw [vecAt6_ones, vecAt6_ones, cMul_one, cOne_mul]⟩

/-- **`(H3) taoNoThird` over the explicit field `Q(sqrt 3, sqrt 5)`.** With the field instantiated by
    the axiom-free model `radFieldQ` and the orbit hypothesis discharged by `taoS6C_in_orbit`, no
    matrix `M` over `Q(sqrt 3, sqrt 5)(i)` completes `{I_6, S_6}` to three mutually unbiased bases
    (unit scale: entries of squared modulus `1`, columns of squared norm `6`). -/
theorem h3_tao_no_third_mub_radQ (M : Mat6 (ComplexOver RadQ)) :
    ¬ IsCertifiedThreeMubSystem (complexOps radFieldQ) (taoS6C radFieldQ) M
        (cReal radFieldQ radFieldQ.one)
        (cReal radFieldQ (radFieldQ.mul (rNat radFieldQ 6) radFieldQ.one))
        (cReal radFieldQ (radFieldQ.mul (rNat radFieldQ 6) radFieldQ.one)) :=
  h3_tao_orbit_no_third_mub radFieldQ (taoS6C_in_orbit radFieldQ) radFieldQ.pos_one M

end TaoS6Mub
